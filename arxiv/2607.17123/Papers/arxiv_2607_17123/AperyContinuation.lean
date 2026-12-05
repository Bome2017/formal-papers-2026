module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
public import Papers.arxiv_2607_17123.AperyForms
public import Papers.arxiv_2607_17123.AperySeries
public import Papers.arxiv_2607_17123.RegionIBoundary

import PaperLib.Analysis.Complex.IsolatedSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Branching Values of $t(q)$ and Analytic Continuation of $H(t)$ to $B(0, (\sqrt{2}+1)^4)$

This module formalizes the branching-value classification of `tProdQ` and the single-valued
analytic continuation of Apéry's function $H(q(t))$ across the branch cut
$(-\infty, (\sqrt{2}-1)^4]$ to the open disc `Metric.ball 0 ((Real.sqrt 2 + 1) ^ 4)`,
establishing the radius lower bound for `aperyHSeriesC`:

1. **Branching values**: `isBranchingValue_tProdQ_iff` proves that the branching values of
   `tProdQ` on the unit disc are precisely `(√2 - 1)^4` and `(√2 + 1)^4`.
2. **Analytic inverse sections**: `analyticOnNhd_coe_sI` and `analyticOnNhd_coe_sII` show
   analyticity of `sI` on `{0 < w.im}` and `sII` on `{w.im < 0}`, yielding
   `analyticOnNhd_aperyH_sI` and `analyticOnNhd_aperyH_sII`.
3. **Boundary injectivity**: `tMod_halfRay_injOn`, `tMod_imagUpper_injOn`, and
   `tMod_arcTau_injOn` prove injectivity of `tMod` along the three real boundary rays of
   `regionI`.
4. **Analytic continuation and radius bound**: `aperyHCont` glues `aperyH ∘ sI` and
   `aperyH ∘ sII` across `(-∞, 0) ∪ (0, (√2-1)^4) ∪ ((√2-1)^4, (√2+1)^4)` and across the
   removable singularities at `0` and `(√2 - 1)^4`, giving `analyticOnNhd_aperyHCont` and
   `le_radius_aperyHSeriesC`.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 1–2 (branching values, lines 94–106, 398–706)
  and Section 2 (analytic continuation of $H$ to $B(0, (\sqrt{2}+1)^4)$, lines 739–742).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction Set
open Topology
open UpperHalfPlane hiding I
open scoped ContDiff ENNReal Manifold MatrixGroups NNReal PowerSeries Real

namespace Papers.arxiv_2607_17123

/-! ### 1. Branching Values of `tProdQ` -/

private lemma deriv_tMod_comp_ofComplex_eq (τ : ℍ) :
    deriv (tMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
      deriv tProdQ (Function.Periodic.qParam 1 (τ : ℂ)) *
        (Function.Periodic.qParam 1 (τ : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
  have hev : (tMod ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      (tProdQ ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    dsimp only [Function.comp_apply]
    rw [tMod_eq_tProdQ, coe_ofComplex_eq hz]
  have hq_mem : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have ht_diff : DifferentiableAt ℂ tProdQ (Function.Periodic.qParam 1 (τ : ℂ)) :=
    differentiableOn_tProdQ.differentiableAt (Metric.isOpen_ball.mem_nhds hq_mem)
  have hq_der : HasDerivAt (Function.Periodic.qParam 1)
      (Function.Periodic.qParam 1 (τ : ℂ) * (2 * ↑Real.pi * Complex.I)) (τ : ℂ) := by
    simpa using TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
  rw [hev.deriv_eq]
  change deriv (tProdQ ∘ Function.Periodic.qParam 1) (τ : ℂ) = _
  rw [deriv_comp (τ : ℂ) ht_diff hq_der.differentiableAt, hq_der.deriv]

private lemma deriv_tMod_comp_ofComplex_tauZero :
    deriv (tMod ∘ UpperHalfPlane.ofComplex) (tauZero : ℂ) = 0 := by
  let f : ℂ → ℂ := tMod ∘ UpperHalfPlane.ofComplex
  let g : ℂ → ℂ := fun z ↦ -1 / (6 * z)
  have hev : f ∘ g =ᶠ[𝓝 (tauZero : ℂ)] f := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds tauZero.im_pos] with z hz
    let ζ : ℍ := UpperHalfPlane.ofComplex z
    have hζ : (ζ : ℂ) = z := coe_ofComplex_eq hz
    have hgz : g z = (fricke6 ζ : ℂ) := by simp [g, coe_fricke6, hζ]
    simp only [Function.comp_apply, f, hgz, UpperHalfPlane.ofComplex_apply, tMod_fricke6]
    rfl
  have hz₀_ne : (tauZero : ℂ) ≠ 0 := tauZero.ne_zero
  have hg_val : g (tauZero : ℂ) = (tauZero : ℂ) := by
    have hfr := congrArg (fun τ : ℍ ↦ (τ : ℂ)) fricke6_tauZero
    simpa [g, coe_fricke6] using hfr
  have hg_der : HasDerivAt g (-1 : ℂ) (tauZero : ℂ) := by
    have hinv : HasDerivAt (fun z : ℂ ↦ (-1 / 6 : ℂ) * z⁻¹)
        ((-1 / 6 : ℂ) * (-((tauZero : ℂ) ^ 2)⁻¹)) (tauZero : ℂ) :=
      (hasDerivAt_inv hz₀_ne).const_mul (-1 / 6 : ℂ)
    have hsq : (tauZero : ℂ) ^ 2 = (-1 / 6 : ℂ) := by
      rw [coe_tauZero, div_pow, Complex.I_sq, sq_sqrt_coe (by norm_num)]; norm_num
    have hval : (-1 / 6 : ℂ) * (-((tauZero : ℂ) ^ 2)⁻¹) = -1 := by
      rw [hsq]; norm_num
    rw [hval] at hinv
    exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [g]; ring)
  have hf_at : AnalyticAt ℂ f (tauZero : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable tauZero.im_pos
  have hf_g : DifferentiableAt ℂ f (g (tauZero : ℂ)) := by
    rw [hg_val]; exact hf_at.differentiableAt
  have hcomp : deriv (f ∘ g) (tauZero : ℂ) = deriv f (tauZero : ℂ) * (-1) := by
    rw [deriv_comp (tauZero : ℂ) hf_g hg_der.differentiableAt, hg_val, hg_der.deriv]
  have hfix : deriv f (tauZero : ℂ) * (-1) = deriv f (tauZero : ℂ) := by
    rw [← hcomp, hev.deriv_eq]
  linear_combination -hfix / 2

private lemma deriv_tMod_comp_ofComplex_tauOne :
    deriv (tMod ∘ UpperHalfPlane.ofComplex) (tauOne : ℂ) = 0 := by
  let f : ℂ → ℂ := tMod ∘ UpperHalfPlane.ofComplex
  let h : ℂ → ℂ := fun z ↦ (2 * z - 1) / (6 * z - 2)
  have hev : f ∘ h =ᶠ[𝓝 (tauZero : ℂ)] fun z ↦ (f z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds tauZero.im_pos] with z hz
    let ζ : ℍ := UpperHalfPlane.ofComplex z
    have hζ : (ζ : ℂ) = z := coe_ofComplex_eq hz
    have hhz : h z = (w2Smul ζ : ℂ) := by simp [h, coe_w2Smul, hζ]
    simp only [Function.comp_apply, f, hhz, UpperHalfPlane.ofComplex_apply, tMod_w2Smul]
    rfl
  have hz₀ : (tauZero : ℂ) = Complex.I / Real.sqrt 6 := coe_tauZero
  have hden_ne : 6 * (tauZero : ℂ) - 2 ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [hz₀, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero, Complex.div_ofReal_im, Complex.I_im, sub_zero, Complex.zero_im] at him
    have : (0 : ℝ) < 6 * (1 / Real.sqrt 6) := by positivity
    linarith
  have hh_val : h (tauZero : ℂ) = (tauOne : ℂ) := by
    have hw2 := congrArg (fun τ : ℍ ↦ (τ : ℂ)) w2Smul_tauZero
    simpa [h, coe_w2Smul] using hw2
  have hh_der : HasDerivAt h (2 / (6 * (tauZero : ℂ) - 2) ^ 2) (tauZero : ℂ) := by
    have hnum : HasDerivAt (fun z : ℂ ↦ 2 * z - 1) 2 (tauZero : ℂ) := by
      simpa using (((hasDerivAt_id (tauZero : ℂ)).const_mul 2).sub_const 1)
    have hden : HasDerivAt (fun z : ℂ ↦ 6 * z - 2) 6 (tauZero : ℂ) := by
      simpa using (((hasDerivAt_id (tauZero : ℂ)).const_mul 6).sub_const 2)
    convert hnum.div hden hden_ne using 2; ring
  have hf_tau1 : AnalyticAt ℂ f (tauOne : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable tauOne.im_pos
  have hf_tau0 : AnalyticAt ℂ f (tauZero : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable tauZero.im_pos
  have hinv_der : deriv (fun z ↦ (f z)⁻¹) (tauZero : ℂ) = 0 := by
    have hf0_ne : f (tauZero : ℂ) ≠ 0 := by
      simp only [Function.comp_apply, f, UpperHalfPlane.ofComplex_apply]
      exact tMod_ne_zero tauZero
    have h1 := (hf_tau0.differentiableAt.hasDerivAt).inv hf0_ne
    rw [deriv_tMod_comp_ofComplex_tauZero] at h1
    simpa [Pi.inv_def] using h1.deriv
  have hf_h : DifferentiableAt ℂ f (h (tauZero : ℂ)) := by
    rw [hh_val]; exact hf_tau1.differentiableAt
  have hcomp : deriv f (tauOne : ℂ) * (2 / (6 * (tauZero : ℂ) - 2) ^ 2) = 0 := by
    rw [← hh_val, ← hh_der.deriv,
      ← deriv_comp (tauZero : ℂ) hf_h hh_der.differentiableAt,
      hev.deriv_eq, hinv_der]
  exact (mul_eq_zero.mp hcomp).resolve_right (div_ne_zero (by norm_num) (pow_ne_zero 2 hden_ne))

/-- `tProdQ` branches above `w` if and only if `w = (√2 - 1)^4` or `w = (√2 + 1)^4`. -/
theorem isBranchingValue_tProdQ_iff (w : ℂ) :
    IsBranchingValue tProdQ w ↔
      w = (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) ∨ w = (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) := by
  rw [isBranchingValue_def]
  have hsurj : w ∈ tProdQ '' Metric.ball (0 : ℂ) 1 := tProdQ_surj ▸ Set.mem_univ w
  simp only [hsurj, not_true_eq_false, false_or]
  have hfactor : ∀ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) * (2 * ↑Real.pi * Complex.I) ≠ 0 :=
    fun τ ↦ mul_ne_zero (Function.Periodic.qParam_ne_zero _)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  constructor
  · rintro ⟨q, hq_ball, hqw, hq_der⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · exact absurd (deriv_tProdQ_zero ▸ hq_der) one_ne_zero
    · have hq_norm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq_ball
      have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq_norm hq0
      let τ : ℍ := UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)
      have hτ : (τ : ℂ) = Function.Periodic.invQParam 1 q := coe_ofComplex_eq him
      have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := by
        rw [hτ]; exact Function.Periodic.qParam_right_inv one_ne_zero hq0
      have htτ : tMod τ = w := by rw [tMod_eq_tProdQ]; simpa [hqτ] using hqw
      have hder_zero : deriv (tMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ) = 0 := by
        rw [deriv_tMod_comp_ofComplex_eq, hqτ, hq_der, zero_mul]
      by_contra hne
      push Not at hne
      exact deriv_tMod_comp_ofComplex_ne_zero (htτ ▸ hne.1) (htτ ▸ hne.2) hder_zero
  · rintro (rfl | rfl)
    · refine ⟨Function.Periodic.qParam 1 (tauZero : ℂ), ?_, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using
          Function.Periodic.norm_qParam_lt_one one_pos tauZero.im_pos
      · rw [← tMod_eq_tProdQ tauZero, tMod_tauZero]
      · have h0 := deriv_tMod_comp_ofComplex_tauZero
        rw [deriv_tMod_comp_ofComplex_eq] at h0
        exact (mul_eq_zero.mp h0).resolve_right (hfactor tauZero)
    · refine ⟨Function.Periodic.qParam 1 (tauOne : ℂ), ?_, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using
          Function.Periodic.norm_qParam_lt_one one_pos tauOne.im_pos
      · rw [← tMod_eq_tProdQ tauOne, tMod_tauOne]
      · have h0 := deriv_tMod_comp_ofComplex_tauOne
        rw [deriv_tMod_comp_ofComplex_eq] at h0
        exact (mul_eq_zero.mp h0).resolve_right (hfactor tauOne)

/-! ### 2. Analyticity of the Inverse Sections `sI` and `sII` -/

private lemma analyticOnNhd_coe_section_aux {R : Set ℍ} {U : Set ℂ} (hR : IsOpen R)
    (hU : IsOpen U) (s : ℂ → ℍ) (hs_mem : ∀ w ∈ U, s w ∈ R)
    (hts : ∀ w ∈ U, tMod (s w) = w) (hinj : Set.InjOn tMod R)
    (hderiv : ∀ τ ∈ R, deriv (tMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (s w : ℂ)) U := by
  intro w₀ hw₀
  let τ₀ : ℍ := s w₀
  let z₀ : ℂ := (τ₀ : ℂ)
  let f : ℂ → ℂ := tMod ∘ UpperHalfPlane.ofComplex
  have hf_an : AnalyticAt ℂ f z₀ :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable τ₀.im_pos
  have hf' : deriv f z₀ ≠ 0 := hderiv τ₀ (hs_mem w₀ hw₀)
  have hfz₀ : f z₀ = w₀ := by simpa [f, z₀, UpperHalfPlane.ofComplex_apply] using hts w₀ hw₀
  let g : ℂ → ℂ := hf_an.hasStrictDerivAt.localInverse f (deriv f z₀) z₀ hf'
  have hg_an : AnalyticAt ℂ g w₀ := by
    simpa [g, hfz₀] using hf_an.analyticAt_localInverse hf'
  have hg_val : g w₀ = z₀ := by
    rw [← hfz₀]
    exact (hf_an.hasStrictDerivAt.eventually_left_inverse hf').self_of_nhds
  have hg_right : ∀ᶠ w in 𝓝 w₀, f (g w) = w := by
    simpa [g, hfz₀] using hf_an.hasStrictDerivAt.eventually_right_inverse hf'
  have hcoeR_open : IsOpen (UpperHalfPlane.coe '' R) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap R hR
  have hg_in_R : ∀ᶠ w in 𝓝 w₀, g w ∈ UpperHalfPlane.coe '' R :=
    hg_an.continuousAt.eventually_mem (hcoeR_open.mem_nhds (hg_val ▸ ⟨τ₀, hs_mem w₀ hw₀, rfl⟩))
  have hev : (fun w : ℂ ↦ (s w : ℂ)) =ᶠ[𝓝 w₀] g := by
    filter_upwards [hU.mem_nhds hw₀, hg_right, hg_in_R] with w hw hfg ⟨τ, hτR, hτg⟩
    have htw : tMod τ = w := by
      calc tMod τ = f (τ : ℂ) := by simp [f, UpperHalfPlane.ofComplex_apply]
        _ = f (g w) := by rw [hτg]
        _ = w := hfg
    have hτs : τ = s w := hinj hτR (hs_mem w hw) (htw.trans (hts w hw).symm)
    rw [← hτs, hτg]
  exact hg_an.congr hev.symm

/-- The inverse section `w ↦ (sI w : ℂ)` is complex analytic on `{w : ℂ | 0 < w.im}`. -/
theorem analyticOnNhd_coe_sI :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (sI w : ℂ)) {w : ℂ | 0 < w.im} :=
  analyticOnNhd_coe_section_aux isOpen_regionI (isOpen_lt continuous_const Complex.continuous_im)
    sI (fun _ hw ↦ sI_mem_regionI hw) (fun _ hw ↦ tMod_sI hw) tMod_injOn_regionI
    (fun _ hτ ↦ deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionI hτ)

/-- The inverse section `w ↦ (sII w : ℂ)` is complex analytic on `{w : ℂ | w.im < 0}`. -/
theorem analyticOnNhd_coe_sII :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (sII w : ℂ)) {w : ℂ | w.im < 0} :=
  analyticOnNhd_coe_section_aux isOpen_regionII (isOpen_lt Complex.continuous_im continuous_const)
    sII (fun _ hw ↦ sII_mem_regionII hw) (fun _ hw ↦ tMod_sII hw) tMod_injOn_regionII
    (fun _ hτ ↦ deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionII hτ)

/-- `w ↦ aperyH (sI w)` is complex analytic on `{w : ℂ | 0 < w.im}`. -/
theorem analyticOnNhd_aperyH_sI :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ aperyH (sI w)) {w : ℂ | 0 < w.im} := fun w hw ↦
  ((TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex aperyH_mdifferentiable
    (sI w).im_pos).comp (f := fun z ↦ (sI z : ℂ)) (analyticOnNhd_coe_sI w hw)).congr
    (Eventually.of_forall fun z ↦ by simp)

/-- `w ↦ aperyH (sII w)` is complex analytic on `{w : ℂ | w.im < 0}`. -/
theorem analyticOnNhd_aperyH_sII :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ aperyH (sII w)) {w : ℂ | w.im < 0} := fun w hw ↦
  ((TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex aperyH_mdifferentiable
    (sII w).im_pos).comp (f := fun z ↦ (sII z : ℂ)) (analyticOnNhd_coe_sII w hw)).congr
    (Eventually.of_forall fun z ↦ by simp)

/-! ### 3. Boundary Injectivity on the Three Real Rays -/

private lemma tMod_halfRay_re_eq {y : ℝ} (hy : 0 < y) :
    let r : ℝ := Real.exp (-2 * Real.pi * y)
    let f : ℕ → ℝ := fun n ↦ (1 + r ^ (6 * n + 1)) ^ 12 * (1 + r ^ (6 * n + 5)) ^ 12
    Multipliable f ∧ (tMod (halfRay y)).re = (-r) * ∏' n : ℕ, f n := by
  intro r f
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq : Function.Periodic.qParam 1 (halfRay y) = ((-r : ℝ) : ℂ) := by
    change Complex.exp (2 * ↑Real.pi * Complex.I * (halfRay y : ℂ) / 1) = _
    rw [coe_halfRay hy, div_one,
      show 2 * ↑Real.pi * Complex.I * (1 / 2 + Complex.I * (y : ℂ)) =
        ↑Real.pi * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) by
        calc _ = ↑Real.pi * Complex.I + 2 * ↑Real.pi * (y : ℂ) * Complex.I ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    dsimp only [r]; push_cast; ring
  have hodd : ∀ m : ℕ, (-r) ^ (2 * m + 1) = -(r ^ (2 * m + 1)) := fun m ↦ by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  have hf_eq : ∀ n : ℕ, f n = (1 - (-r) ^ (6 * n + 1)) ^ 12 * (1 - (-r) ^ (6 * n + 5)) ^ 12 :=
    fun n ↦ by
      have h1 : (-r) ^ (6 * n + 1) = -(r ^ (6 * n + 1)) := by
        simpa [show 2 * (3 * n) + 1 = 6 * n + 1 by ring] using hodd (3 * n)
      have h5 : (-r) ^ (6 * n + 5) = -(r ^ (6 * n + 5)) := by
        simpa [show 2 * (3 * n + 2) + 1 = 6 * n + 5 by ring] using hodd (3 * n + 2)
      simp only [f, h1, h5, sub_neg_eq_add]
  have hsum : ∀ c : ℕ, Multipliable fun n : ℕ ↦ 1 - (-r) ^ (6 * n + c) := fun c ↦
    multipliable_one_sub_of_summable (((summable_geometric_of_lt_one (pow_nonneg hr0.le 6)
      (pow_lt_one₀ hr0.le hr1 (by decide))).mul_left (r ^ c)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ le_of_eq <| by
        rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hr0, pow_add,
          mul_comm (r ^ (6 * n)) (r ^ c), pow_mul])
  have hm : Multipliable f := by
    refine (((hsum 1).pow 12).mul ((hsum 5).pow 12)).congr fun n ↦ (hf_eq n).symm
  have hprod_eq : (∏' n : ℕ, (f n : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) := by
    simpa using (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  refine ⟨hm, ?_⟩
  have hC : tMod (halfRay y) = ((-r * ∏' n : ℕ, f n : ℝ) : ℂ) := by
    rw [tMod_eq_tProdQ, hq, tProdQ_apply, Complex.ofReal_mul, ← hprod_eq]
    congr 1; exact tprod_congr fun n ↦ by rw [hf_eq n]; push_cast; ring
  rw [hC, Complex.ofReal_re]

/-- `tMod` is injective along the vertical boundary ray `halfRay` (`y > 0`). -/
theorem tMod_halfRay_injOn : Set.InjOn (fun y : ℝ ↦ tMod (halfRay y)) (Set.Ioi 0) := by
  have hlt : ∀ ⦃y₁ y₂ : ℝ⦄, 0 < y₁ → y₁ < y₂ → tMod (halfRay y₁) ≠ tMod (halfRay y₂) := by
    intro y₁ y₂ hy₁ hy₁₂ heq
    have hy₂ : 0 < y₂ := hy₁.trans hy₁₂
    set r₁ := Real.exp (-2 * Real.pi * y₁)
    set r₂ := Real.exp (-2 * Real.pi * y₂)
    set f₁ : ℕ → ℝ := fun n ↦ (1 + r₁ ^ (6 * n + 1)) ^ 12 * (1 + r₁ ^ (6 * n + 5)) ^ 12
    set f₂ : ℕ → ℝ := fun n ↦ (1 + r₂ ^ (6 * n + 1)) ^ 12 * (1 + r₂ ^ (6 * n + 5)) ^ 12
    have h1 := tMod_halfRay_re_eq hy₁
    have h2 := tMod_halfRay_re_eq hy₂
    have hr₂_pos : 0 < r₂ := Real.exp_pos _
    have hr_lt : r₂ < r₁ := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
    have hf_le : ∀ n : ℕ, 1 ≤ f₂ n ∧ f₂ n ≤ f₁ n := fun n ↦ by
      have ha : 1 ≤ 1 + r₂ ^ (6 * n + 1) := by linarith [pow_pos hr₂_pos (6 * n + 1)]
      have hb : 1 ≤ 1 + r₂ ^ (6 * n + 5) := by linarith [pow_pos hr₂_pos (6 * n + 5)]
      have hle1 : 1 + r₂ ^ (6 * n + 1) ≤ 1 + r₁ ^ (6 * n + 1) := by gcongr
      have hle5 : 1 + r₂ ^ (6 * n + 5) ≤ 1 + r₁ ^ (6 * n + 5) := by gcongr
      exact ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb),
        mul_le_mul (pow_le_pow_left₀ (by linarith) hle1 12)
          (pow_le_pow_left₀ (by linarith) hle5 12) (by positivity) (by positivity)⟩
    have hprod_ge : 1 ≤ ∏' n : ℕ, f₂ n :=
      ge_of_tendsto h2.1.hasProd.tendsto_prod_nat
        (Eventually.of_forall fun N ↦ Finset.one_le_prod₀ fun n _ ↦ (hf_le n).1)
    have hprod_le : ∏' n : ℕ, f₂ n ≤ ∏' n : ℕ, f₁ n :=
      le_of_tendsto_of_tendsto' h2.1.hasProd.tendsto_prod_nat h1.1.hasProd.tendsto_prod_nat
        fun N ↦ Finset.prod_le_prod₀ (fun n _ ↦ by linarith [(hf_le n).1]) fun n _ ↦ (hf_le n).2
    have hre := congrArg Complex.re heq
    rw [h1.2, h2.2] at hre
    nlinarith
  intro y₁ hy₁ y₂ hy₂ heq
  rcases lt_trichotomy y₁ y₂ with h | rfl | h
  · exact absurd heq (hlt hy₁ h)
  · rfl
  · exact absurd heq.symm (hlt hy₂ h)

private lemma coprime_six_of_dvd_det {a b c d : ℤ} (h6 : (6 : ℤ) ∣ c)
    (hdet : a * d - b * c = 1) : Nat.Coprime 6 a.natAbs ∧ Nat.Coprime 6 d.natAbs := by
  refine ⟨Nat.coprime_of_dvd fun p hp h6p hap ↦ ?_, Nat.coprime_of_dvd fun p hp h6p hdp ↦ ?_⟩
  · have hp1 : (p : ℤ) ∣ 1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hap) d)
      (dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr h6p) h6) b)
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp1))
  · have hp1 : (p : ℤ) ∣ 1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hdp) a)
      (dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr h6p) h6) b)
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp1))

private lemma not_dvd_of_coprime (p : ℕ) {u : ℕ} (hp6 : p ∣ 6) (hp : 1 < p)
    (hu : Nat.Coprime 6 u) : ¬ p ∣ u := fun h ↦ by
  have h1 := Nat.dvd_gcd hp6 h; rw [hu] at h1; exact absurd (Nat.dvd_one.mp h1) hp.ne'

private lemma quad_25_ge (u v : ℕ) (hu : Nat.Coprime 6 u) (hv : 1 ≤ v) :
    (25 : ℝ) ≤ (5 * (u : ℝ) - 12 * v) ^ 2 + 6 * (v : ℝ) ^ 2 := by
  have hu2 := not_dvd_of_coprime 2 (by decide) (by decide) hu
  have hu3 := not_dvd_of_coprime 3 (by decide) (by decide) hu
  exact_mod_cast show (25 : ℤ) ≤ (5 * (u : ℤ) - 12 * (v : ℤ)) ^ 2 + 6 * (v : ℤ) ^ 2 by
    rcases show v = 1 ∨ v = 2 ∨ 3 ≤ v by omega with rfl | rfl | hv3
    · rcases show u = 1 ∨ u = 5 ∨ 7 ≤ u by omega with rfl | rfl | hu7 <;>
        [norm_num; norm_num; exact_mod_cast (by
          have : (7 : ℤ) ≤ u := by exact_mod_cast hu7
          push_cast; nlinarith : (25 : ℤ) ≤ (5 * (u : ℤ) - 12 * 1) ^ 2 + 6 * 1 ^ 2)]
    · rcases show u = 1 ∨ u = 5 ∨ 7 ≤ u by omega with rfl | rfl | hu7 <;>
        [norm_num; norm_num; exact_mod_cast (by
          have : (7 : ℤ) ≤ u := by exact_mod_cast hu7
          push_cast; nlinarith : (25 : ℤ) ≤ (5 * (u : ℤ) - 12 * 2) ^ 2 + 6 * 2 ^ 2)]
    · have hv3Z : (3 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv3
      nlinarith [sq_nonneg (5 * (u : ℤ) - 12 * (v : ℤ))]

private lemma neg_natAbs_mul_le (k d : ℤ) (x : ℝ) :
    -(k.natAbs : ℝ) * (d.natAbs : ℝ) * |x| ≤ (k : ℝ) * (d : ℝ) * x := by
  have hle := neg_abs_le ((k : ℝ) * (d : ℝ) * x)
  have habs : |(k : ℝ) * (d : ℝ) * x| = (k.natAbs : ℝ) * (d.natAbs : ℝ) * |x| := by
    rw [abs_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    rfl
  linarith

private lemma im_fricke6_smul_SL (γ : SL(2, ℤ)) (τ : ℍ) :
    (fricke6 (γ • τ)).im =
      (τ : ℂ).im / (6 * Complex.normSq ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ))) := by
  have him_fr (z : ℍ) : (fricke6 z).im = (z : ℂ).im / (6 * Complex.normSq (z : ℂ)) := by
    rw [← UpperHalfPlane.coe_im, coe_fricke6, Complex.div_im, Complex.normSq_mul]
    simp [Complex.normSq_ofNat]; ring
  have hcoe : ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [algebraMap_int_eq, eq_intCast]
  have hden : Complex.normSq ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr fun h0 ↦ by
      have h := im_smul_SL γ τ; rw [h0, Complex.normSq_zero, div_zero] at h
      exact (γ • τ).im_pos.ne' h).ne'
  rw [him_fr, UpperHalfPlane.coe_im, im_smul_SL, hcoe, Complex.normSq_div]; field_simp [hden]

private lemma natAbs_cast_sq (a : ℤ) : (a.natAbs : ℝ) ^ 2 = (a : ℝ) ^ 2 := by simp

/-- `tMod` is injective along the upper imaginary ray `imagUpper` (`y > 1 / √6`). -/
theorem tMod_imagUpper_injOn :
    Set.InjOn (fun y : ℝ ↦ tMod (imagUpper y)) (Set.Ioi (1 / Real.sqrt 6)) := by
  have hle : ∀ ⦃y₁ y₂ : ℝ⦄, 1 / Real.sqrt 6 < y₁ → y₁ ≤ y₂ →
      tMod (imagUpper y₁) = tMod (imagUpper y₂) → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₁₂ heq
    have hy₁_pos : 0 < y₁ := lt_trans (by positivity) hy₁
    have hy₂_pos : 0 < y₂ := hy₁_pos.trans_le hy₁₂
    have hy₁_sq : (1 / 6 : ℝ) < y₁ ^ 2 := by
      have hsq : (1 / Real.sqrt 6) ^ 2 < y₁ ^ 2 := by
        nlinarith [show 0 ≤ 1 / Real.sqrt 6 by positivity]
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    let τ₁ := imagUpper y₁; let τ₂ := imagUpper y₂
    have hc₁ : (τ₁ : ℂ).re = 0 ∧ (τ₁ : ℂ).im = y₁ := by rw [coe_imagUpper hy₁_pos]; simp
    have hc₂ : (τ₂ : ℂ).re = 0 ∧ (τ₂ : ℂ).im = y₂ := by rw [coe_imagUpper hy₂_pos]; simp
    rcases (tMod_eq_iff_Gamma0_six τ₁ τ₂).mp heq with ⟨γ, hγ, hγeq⟩ | ⟨γ, hγ, hγeq⟩
    · have him : y₂ = y₁ / Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) := by
        have h := congrArg UpperHalfPlane.im hγeq
        rw [im_smul_SL, ← UpperHalfPlane.coe_im, hc₁.2, hc₂.2] at h
        exact h.symm
      have hden_pos : 0 < Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) := by
        by_contra h0; push Not at h0
        have heq0 : Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) = 0 :=
          le_antisymm h0 (Complex.normSq_nonneg _)
        rw [heq0, div_zero] at him; linarith
      have hden_le : Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) ≤ 1 := by
        rw [him, le_div_iff₀ hden_pos] at hy₁₂; nlinarith
      obtain ⟨k, hk_eq⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
      have hns : Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) =
          36 * (k : ℝ) ^ 2 * y₁ ^ 2 + (γ 1 1 : ℝ) ^ 2 := by
        rw [show (γ 1 0 : ℂ) = ((6 * k : ℤ) : ℂ) by exact_mod_cast hk_eq, normSq_linear, hc₁.1,
          hc₁.2, zero_pow (by decide), zero_add, mul_zero, add_zero]
        rw [natAbs_cast_sq, natAbs_cast_sq]; push_cast; ring
      by_cases hk0 : k = 0
      · have h10 : γ 1 0 = 0 := by simp [hk_eq, hk0]
        have hdet : γ 0 0 * γ 1 1 = 1 := by
          have := (by simpa only [Matrix.det_fin_two] using γ.det_coe :
            γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1)
          rwa [h10, mul_zero, sub_zero] at this
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
          { rw [hns, hk0, hd] at him; norm_num at him; exact him.symm }
      · have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast (by
            rcases Int.lt_or_lt_of_ne hk0 with h | h <;> nlinarith : (1 : ℤ) ≤ k ^ 2)
        have : (1 : ℝ) < 36 * (k : ℝ) ^ 2 * y₁ ^ 2 + (γ 1 1 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (γ 1 1 : ℝ)]
        linarith
    · have hfr : fricke6 (γ • τ₁) = τ₂ := by rw [hγeq, fricke6_fricke6]
      have him : y₂ = y₁ / (6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ))) := by
        have h := congrArg UpperHalfPlane.im hfr
        rw [im_fricke6_smul_SL, ← UpperHalfPlane.coe_im, hc₁.2, hc₂.2] at h
        exact h.symm
      have hden_pos : 0 < 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) := by
        by_contra h0; push Not at h0
        have heq0 : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) = 0 :=
          le_antisymm h0 (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
        rw [heq0, div_zero] at him; linarith
      have hden_le : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) ≤ 1 := by
        rw [him, le_div_iff₀ hden_pos] at hy₁₂; nlinarith
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.det_coe
      have hcop_a := (coprime_six_of_dvd_det (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ) hdet).1
      have ha_ne : γ 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at hcop_a
      have hasq : (1 : ℝ) ≤ (γ 0 0 : ℝ) ^ 2 := by
        exact_mod_cast (by rcases Int.lt_or_lt_of_ne ha_ne with h | h <;> nlinarith :
          (1 : ℤ) ≤ γ 0 0 ^ 2)
      have hns : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) =
          6 * (γ 0 0 : ℝ) ^ 2 * y₁ ^ 2 + 6 * (γ 0 1 : ℝ) ^ 2 := by
        rw [normSq_linear, hc₁.1, hc₁.2, zero_pow (by decide), zero_add, mul_zero, add_zero]
        rw [natAbs_cast_sq, natAbs_cast_sq]; ring
      nlinarith [sq_nonneg (γ 0 1 : ℝ)]
  intro y₁ hy₁ y₂ hy₂ heq
  rcases le_total y₁ y₂ with h | h
  · exact hle hy₁ h heq
  · exact (hle hy₂ h heq.symm).symm

private lemma cos_arcsin_one_fifth : Real.cos (Real.arcsin (1 / 5)) = 2 * Real.sqrt 6 / 5 := by
  rw [Real.cos_arcsin, show (1 : ℝ) - (1 / 5) ^ 2 = (2 / 5) ^ 2 * 6 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring

private lemma arcTau_coords {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.arcsin (1 / 5)) (Real.pi / 2)) :
    (arcTau θ : ℂ).re = Real.cos θ / Real.sqrt 6 ∧
      0 < (arcTau θ : ℂ).re ∧ (arcTau θ : ℂ).re < 2 / 5 ∧
      Complex.normSq (arcTau θ : ℂ) = 1 / 6 := by
  have harcsin_pos : 0 < Real.arcsin (1 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have h0 : 0 < θ := harcsin_pos.trans hθ.1
  have hpi : θ < Real.pi := hθ.2.trans (by linarith [Real.pi_pos])
  have heq : (arcTau θ : ℂ) = ((Real.cos θ / Real.sqrt 6 : ℝ) : ℂ) +
      Complex.I * ((Real.sin θ / Real.sqrt 6 : ℝ) : ℂ) := by
    rw [coe_arcTau h0 hpi, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    push_cast; ring
  have hre : (arcTau θ : ℂ).re = Real.cos θ / Real.sqrt 6 := by
    rw [heq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have him : (arcTau θ : ℂ).im = Real.sin θ / Real.sqrt 6 := by
    rw [heq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hns : Complex.normSq (arcTau θ : ℂ) = 1 / 6 := by
    rw [Complex.normSq_apply, ← sq, ← sq, hre, him, div_pow, div_pow, ← add_div,
      Real.cos_sq_add_sin_sq, Real.sq_sqrt (by norm_num)]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ.2⟩
  have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi harcsin_pos.le hpi.le hθ.1
  refine ⟨hre, by rw [hre]; positivity, ?_, hns⟩
  rw [hre, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith [hcos_lt, cos_arcsin_one_fifth]

/-- `tMod` is injective along the circular boundary arc `arcTau` (`arcsin(1/5) < θ < π/2`). -/
theorem tMod_arcTau_injOn :
    Set.InjOn (fun θ : ℝ ↦ tMod (arcTau θ)) (Set.Ioo (Real.arcsin (1 / 5)) (Real.pi / 2)) := by
  have harcsin_pos : 0 < Real.arcsin (1 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hle : ∀ ⦃θ₁ θ₂ : ℝ⦄, θ₁ ∈ Set.Ioo (Real.arcsin (1 / 5)) (Real.pi / 2) →
      θ₂ ∈ Set.Ioo (Real.arcsin (1 / 5)) (Real.pi / 2) →
      (arcTau θ₁).im ≤ (arcTau θ₂).im → tMod (arcTau θ₁) = tMod (arcTau θ₂) → θ₁ = θ₂ := by
    intro θ₁ θ₂ hθ₁ hθ₂ him₁₂ heq
    let τ₁ := arcTau θ₁; let τ₂ := arcTau θ₂
    have him₁_pos : 0 < (τ₁ : ℂ).im := τ₁.im_pos
    have him₂_pos : 0 < (τ₂ : ℂ).im := τ₂.im_pos
    have hc₁ := arcTau_coords hθ₁; have hc₂ := arcTau_coords hθ₂
    have hsq₁ : (τ₁ : ℂ).re ^ 2 + (τ₁ : ℂ).im ^ 2 = 1 / 6 := by
      rw [← hc₁.2.2.2, Complex.normSq_apply, ← sq, ← sq]
    have hθ_of_re : (τ₁ : ℂ).re = (τ₂ : ℂ).re → θ₁ = θ₂ := fun hre ↦ by
      rw [hc₁.1, hc₂.1] at hre
      have hcos : Real.cos θ₁ = Real.cos θ₂ :=
        div_left_inj₀ (Real.sqrt_pos.mpr (by norm_num)).ne' |>.mp hre
      have hI1 : θ₁ ∈ Set.Icc 0 Real.pi :=
        ⟨(harcsin_pos.trans hθ₁.1).le, (hθ₁.2.trans (by linarith [Real.pi_pos])).le⟩
      have hI2 : θ₂ ∈ Set.Icc 0 Real.pi :=
        ⟨(harcsin_pos.trans hθ₂.1).le, (hθ₂.2.trans (by linarith [Real.pi_pos])).le⟩
      exact Real.injOn_cos hI1 hI2 hcos
    rcases (tMod_eq_iff_Gamma0_six τ₁ τ₂).mp heq with ⟨γ, hγ, hγeq⟩ | ⟨γ, hγ, hγeq⟩
    · have him : (τ₂ : ℂ).im =
          (τ₁ : ℂ).im / Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) := by
        have h := congrArg UpperHalfPlane.im hγeq; rw [im_smul_SL] at h; exact h.symm
      have hden_pos : 0 < Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) := by
        by_contra h0; push Not at h0
        have heq0 : Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) = 0 :=
          le_antisymm h0 (Complex.normSq_nonneg _)
        rw [heq0, div_zero] at him; linarith
      have hden_le : Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) ≤ 1 := by
        have h1 : (τ₁ : ℂ).im ≤ (τ₂ : ℂ).im := him₁₂
        rw [him, le_div_iff₀ hden_pos] at h1; nlinarith
      obtain ⟨k, hk_eq⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.det_coe
      have hcop_d := (coprime_six_of_dvd_det (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ) hdet).2
      by_cases hk0 : k = 0
      · have h10 : γ 1 0 = 0 := by simp [hk_eq, hk0]
        have hdet' : γ 0 0 * γ 1 1 = 1 := by rwa [h10, mul_zero, sub_zero] at hdet
        have hre_diff : ∃ n : ℤ, (τ₂ : ℂ).re = (τ₁ : ℂ).re + n := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet' with ⟨ha, hd⟩ | ⟨ha, hd⟩
          · refine ⟨γ 0 1, ?_⟩
            have hc := congrArg (fun z : ℍ ↦ (z : ℂ).re) hγeq
            rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hc
            simpa [algebraMap_int_eq, eq_intCast, ha, h10, hd] using hc.symm
          · refine ⟨-γ 0 1, ?_⟩
            have hc := congrArg (fun z : ℍ ↦ (z : ℂ).re) hγeq
            rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hc
            have hce : (τ₂ : ℂ).re = (((-1 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) / (-1 : ℂ)).re := by
              simpa [algebraMap_int_eq, eq_intCast, ha, h10, hd] using hc.symm
            rw [div_neg, div_one] at hce; simpa [add_comm] using hce
        obtain ⟨n, hn⟩ := hre_diff
        have hnb : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
          by exact_mod_cast (by linarith : (n : ℝ) < 1)⟩
        exact hθ_of_re (by rw [hn, show n = 0 by omega, Int.cast_zero, add_zero])
      · let m : ℕ := k.natAbs; let n : ℕ := (γ 1 1).natAbs
        have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr hk0
        have hn_pos : 1 ≤ n := Int.natAbs_pos.mpr fun h0 ↦ by simp [h0] at hcop_d
        have hcross := neg_natAbs_mul_le k (γ 1 1) (τ₁ : ℂ).re
        rw [abs_of_pos hc₁.2.1] at hcross
        have hns : Complex.normSq ((γ 1 0 : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) =
            6 * (m : ℝ) ^ 2 + 12 * (k : ℝ) * (γ 1 1 : ℝ) * (τ₁ : ℂ).re + (n : ℝ) ^ 2 := by
          rw [show (γ 1 0 : ℂ) = ((6 * k : ℤ) : ℂ) by exact_mod_cast hk_eq, normSq_linear, hsq₁]
          have hna : ((6 * k : ℤ).natAbs : ℝ) = 6 * m := by
            rw [Int.natAbs_mul, show (6 : ℤ).natAbs = 6 by decide, Nat.cast_mul]; norm_cast
          rw [hna]; push_cast; ring
        have h25 := quad_25_ge n m hcop_d hm_pos
        have hmn_pos : (0 : ℝ) < 12 * (m : ℝ) * n := by positivity
        have hlt_strict : 12 * (m : ℝ) * n * (τ₁ : ℂ).re < 12 * (m : ℝ) * n * (2 / 5) :=
          mul_lt_mul_of_pos_left hc₁.2.2.1 hmn_pos
        linarith
    · have hfr : fricke6 (γ • τ₁) = τ₂ := by rw [hγeq, fricke6_fricke6]
      have him : (τ₂ : ℂ).im =
          (τ₁ : ℂ).im / (6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ))) := by
        have h := congrArg UpperHalfPlane.im hfr; rw [im_fricke6_smul_SL] at h; exact h.symm
      have hden_pos : 0 < 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) := by
        by_contra h0; push Not at h0
        have heq0 : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) = 0 :=
          le_antisymm h0 (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
        rw [heq0, div_zero] at him; linarith
      have hden_le : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) ≤ 1 := by
        have h1 : (τ₁ : ℂ).im ≤ (τ₂ : ℂ).im := him₁₂
        rw [him, le_div_iff₀ hden_pos] at h1
        exact (mul_le_iff_le_one_right τ₁.im_pos).mp h1
      obtain ⟨k, hk_eq⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.det_coe
      have hcop_a := (coprime_six_of_dvd_det (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ) hdet).1
      by_cases hb0 : γ 0 1 = 0
      · have hdet' : γ 0 0 * γ 1 1 = 1 := by rwa [hb0, zero_mul, sub_zero] at hdet
        have hmul : (τ₁ : ℂ) * starRingEnd ℂ (τ₁ : ℂ) = 1 / 6 := by
          rw [Complex.mul_conj, hc₁.2.2.2]; norm_num
        have hτ1_conj : -1 / (6 * (τ₁ : ℂ)) = -starRingEnd ℂ (τ₁ : ℂ) := by
          have hne : (6 * (τ₁ : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) τ₁.ne_zero
          rw [div_eq_iff hne]; linear_combination 6 * hmul
        have ha_ne : (γ 0 0 : ℂ) ≠ 0 :=
          Int.cast_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet'
        have hd_ne : (γ 1 1 : ℂ) ≠ 0 :=
          Int.cast_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet'
        have hadC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) = 1 := by exact_mod_cast hdet'
        have hd_sq : (γ 1 1 : ℂ) ^ 2 = 1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet' with ⟨_, h⟩ | ⟨_, h⟩ <;>
            simp [h]
        have hden_ne : (6 * (k : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 := fun h0 ↦ by
          have him0 := congrArg Complex.im h0
          rw [show (6 : ℂ) * (k : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ) =
              ((6 * k : ℝ) : ℂ) * (τ₁ : ℂ) + ((γ 1 1 : ℝ) : ℂ) by push_cast; ring] at him0
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.zero_im] at him0
          have hk0_real : (k : ℝ) = 0 := by
            rcases mul_eq_zero.mp him0 with h | h
            · linarith
            · exact absurd h him₁_pos.ne'
          have hk0' : k = 0 := Int.cast_eq_zero.mp hk0_real
          exact hd_ne (by simpa [hk0'] using h0)
        have hfr_eq : (τ₂ : ℂ) = (((-(k * γ 1 1) : ℤ) : ℝ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ) := by
          have hc := congrArg UpperHalfPlane.coe hfr.symm
          rw [coe_fricke6, UpperHalfPlane.coe_specialLinearGroup_apply] at hc
          simp only [algebraMap_int_eq, eq_intCast] at hc
          rw [hb0, hk_eq] at hc; push_cast at hc
          have hd_inv : (γ 0 0 : ℂ)⁻¹ = (γ 1 1 : ℂ) := inv_eq_of_mul_eq_one_right hadC
          rw [hc]
          calc -1 / (6 * (((γ 0 0 : ℂ) * (τ₁ : ℂ) + 0) /
                (6 * (k : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ))))
              = -(6 * (k : ℂ) * (τ₁ : ℂ) + (γ 1 1 : ℂ)) * (γ 0 0 : ℂ)⁻¹ / (6 * (τ₁ : ℂ)) := by
                rw [add_zero]; field_simp [τ₁.ne_zero, ha_ne, hden_ne]
            _ = -((k * γ 1 1 : ℤ) : ℂ) + (γ 1 1 : ℂ) ^ 2 * (-1 / (6 * (τ₁ : ℂ))) := by
                rw [hd_inv]; push_cast; field_simp [τ₁.ne_zero]; ring
            _ = (((-(k * γ 1 1) : ℤ) : ℝ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ) := by
                rw [hd_sq, one_mul, hτ1_conj]; push_cast; ring
        have hre_sum : (τ₂ : ℂ).re + (τ₁ : ℂ).re = ((-(k * γ 1 1) : ℤ) : ℝ) := by
          have := congrArg Complex.re hfr_eq
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re] at this
          linarith
        have hn01 : (0 : ℤ) < -(k * γ 1 1) ∧ -(k * γ 1 1) < 1 :=
          ⟨by exact_mod_cast (by linarith : (0 : ℝ) < ((-(k * γ 1 1) : ℤ) : ℝ)),
            by exact_mod_cast (by linarith : ((-(k * γ 1 1) : ℤ) : ℝ) < 1)⟩
        omega
      · let m : ℕ := (γ 0 0).natAbs; let n : ℕ := (γ 0 1).natAbs
        have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr fun h0 ↦ by simp [h0] at hcop_a
        have hn_pos : 1 ≤ n := Int.natAbs_pos.mpr hb0
        have hcross := neg_natAbs_mul_le (γ 0 0) (γ 0 1) (τ₁ : ℂ).re
        rw [abs_of_pos hc₁.2.1] at hcross
        have hns : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ₁ : ℂ) + (γ 0 1 : ℂ)) =
            (m : ℝ) ^ 2 + 12 * (γ 0 0 : ℝ) * (γ 0 1 : ℝ) * (τ₁ : ℂ).re + 6 * (n : ℝ) ^ 2 := by
          rw [normSq_linear, hsq₁]; dsimp only [m, n]; ring
        have h25 := quad_25_ge m n hcop_a hn_pos
        have hmn_pos : (0 : ℝ) < 12 * (m : ℝ) * n := by positivity
        have hlt_strict : 12 * (m : ℝ) * n * (τ₁ : ℂ).re < 12 * (m : ℝ) * n * (2 / 5) :=
          mul_lt_mul_of_pos_left hc₁.2.2.1 hmn_pos
        linarith
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  rcases le_total (arcTau θ₁).im (arcTau θ₂).im with h | h
  · exact hle hθ₁ hθ₂ h heq
  · exact (hle hθ₂ hθ₁ h heq.symm).symm

/-! ### 4. Analytic Continuation `aperyHCont` to `B(0, (\sqrt{2}+1)^4)` -/

/-- Single-valued analytic continuation of `w ↦ aperyH (sI w)` from `{0 < w.im}` across
the cut `(-∞, (√2 - 1)^4]` onto `Metric.ball 0 ((√2 + 1)^4)`. -/
def aperyHCont (w : ℂ) : ℂ :=
  if 0 < w.im then aperyH (sI w)
  else if w.im < 0 then aperyH (sII w)
  else if h0 : w.re = 0 then aperyHQ 0
  else if hneg : w.re < 0 then aperyH (halfRay (exists_halfRay_tMod_eq w.re hneg).choose)
  else if hI1 : w.re < (Real.sqrt 2 - 1) ^ 4 then
    aperyH (imagUpper (exists_imagUpper_tMod_eq w.re
      ⟨lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0), hI1⟩).choose)
  else if heq : w.re = (Real.sqrt 2 - 1) ^ 4 then aperyH tauZero
  else if hI2 : w.re < (Real.sqrt 2 + 1) ^ 4 then
    aperyH (arcTau (exists_arcTau_tMod_eq w.re
      ⟨lt_of_le_of_ne (not_lt.mp hI1) (Ne.symm heq), hI2⟩).choose)
  else 0

/-- Definitional equality for `aperyHCont`. -/
theorem aperyHCont_def (w : ℂ) :
    aperyHCont w =
      if 0 < w.im then aperyH (sI w)
      else if w.im < 0 then aperyH (sII w)
      else if h0 : w.re = 0 then aperyHQ 0
      else if hneg : w.re < 0 then aperyH (halfRay (exists_halfRay_tMod_eq w.re hneg).choose)
      else if hI1 : w.re < (Real.sqrt 2 - 1) ^ 4 then
        aperyH (imagUpper (exists_imagUpper_tMod_eq w.re
          ⟨lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0), hI1⟩).choose)
      else if heq : w.re = (Real.sqrt 2 - 1) ^ 4 then aperyH tauZero
      else if hI2 : w.re < (Real.sqrt 2 + 1) ^ 4 then
        aperyH (arcTau (exists_arcTau_tMod_eq w.re
          ⟨lt_of_le_of_ne (not_lt.mp hI1) (Ne.symm heq), hI2⟩).choose)
      else 0 := by rw [aperyHCont]

/-- On `{0 < w.im}`, `aperyHCont w = aperyH (sI w)`. -/
@[simp] theorem aperyHCont_of_im_pos {w : ℂ} (hw : 0 < w.im) : aperyHCont w = aperyH (sI w) := by
  rw [aperyHCont_def, ite_eq_left_iff.mpr fun h ↦ absurd hw h]

/-- On `{w.im < 0}`, `aperyHCont w = aperyH (sII w)`. -/
@[simp] theorem aperyHCont_of_im_neg {w : ℂ} (hw : w.im < 0) : aperyHCont w = aperyH (sII w) := by
  rw [aperyHCont_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hw.le),
    ite_eq_left_iff.mpr fun h ↦ absurd hw h]

/-- At `w = 0`, `aperyHCont 0 = aperyHQ 0`. -/
@[simp] theorem aperyHCont_zero : aperyHCont 0 = aperyHQ 0 := by
  rw [aperyHCont_def]; simp

private lemma t1_pos : (0 : ℝ) < (Real.sqrt 2 - 1) ^ 4 := by
  have : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  positivity

private lemma t1_lt_t2 : (Real.sqrt 2 - 1) ^ 4 < (Real.sqrt 2 + 1) ^ 4 := by
  have : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  gcongr; linarith

/-- At `w = (√2 - 1)^4`, `aperyHCont w = aperyH tauZero`. -/
theorem aperyHCont_t1 :
    aperyHCont (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) = aperyH tauZero := by
  let t₁ : ℂ := (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)
  have him : t₁.im = 0 := Complex.ofReal_im _
  have hre : t₁.re = (Real.sqrt 2 - 1) ^ 4 := Complex.ofReal_re _
  change aperyHCont t₁ = aperyH tauZero
  rw [aperyHCont_def]
  split_ifs
  all_goals first | linarith [t1_pos] | rfl

/-- Along `tMod (halfRay y)` (`y > 0`), `aperyHCont (tMod (halfRay y)) = aperyH (halfRay y)`. -/
theorem aperyHCont_tMod_halfRay {y : ℝ} (hy : 0 < y) :
    aperyHCont (tMod (halfRay y)) = aperyH (halfRay y) := by
  have hn := tMod_halfRay_neg hy
  rw [aperyHCont_def]
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · linarith
  · have hy' := (exists_halfRay_tMod_eq (tMod (halfRay y)).re h4).choose_spec
    have hreal : tMod (halfRay y) = ((tMod (halfRay y)).re : ℂ) := Complex.ext rfl hn.1
    exact congrArg aperyH (congrArg halfRay (tMod_halfRay_injOn hy'.1 hy (hy'.2.trans hreal.symm)))
  all_goals exact absurd hn.2 h4

private lemma tMod_imagUpper_mem_Ioo {y : ℝ} (hy : 1 / Real.sqrt 6 < y) :
    (tMod (imagUpper y)).im = 0 ∧
      (tMod (imagUpper y)).re ∈ Set.Ioo (0 : ℝ) ((Real.sqrt 2 - 1) ^ 4) := by
  have hy_pos : 0 < y := lt_trans (by positivity) hy
  have him0 : (tMod (imagUpper y)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← tMod_reflUHP, reflUHP_imagUpper hy_pos]
  have hq : Function.Periodic.qParam 1 (imagUpper y) =
      ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
    change Complex.exp (2 * ↑Real.pi * Complex.I * (imagUpper y : ℂ) / 1) = _
    rw [coe_imagUpper hy_pos, div_one, Complex.ofReal_exp]; congr 1
    calc 2 * ↑Real.pi * Complex.I * (Complex.I * (y : ℂ)) =
          2 * ↑Real.pi * (y : ℂ) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have hIoo := tProdQ_ofReal_mem_Ioo (Real.exp_pos (-2 * Real.pi * y))
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  rw [← hq, ← tMod_eq_tProdQ] at hIoo
  refine ⟨him0, hIoo.2.1, ?_⟩
  let g : ℝ → ℝ := fun t ↦ (tMod (imagUpper t)).re
  have hneq : g y ≠ (Real.sqrt 2 - 1) ^ 4 := fun heq ↦ by
    have htau := tauZero_unique_in_closure_regionI (imagUpper_mem_closure_regionI hy.le)
      (Complex.ext (by rw [Complex.ofReal_re]; exact heq) (by rw [him0, Complex.ofReal_im]))
    have him := congrArg (fun τ : ℍ ↦ (τ : ℂ).im) htau
    rw [coe_imagUpper hy_pos, coe_tauZero] at him; simp at him
    have h1d : (1 / Real.sqrt 6 : ℝ) = (Real.sqrt 6)⁻¹ := one_div _
    linarith
  by_contra hge; push Not at hge
  have hgt : (Real.sqrt 2 - 1) ^ 4 < g y := lt_of_le_of_ne hge hneq.symm
  have hlim : Tendsto g atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp <| tMod_tendsto_atImInfty_zero.comp <|
      (ray_tendsto_atImInfty 0).congr fun t ↦ by simp [imagUpper_apply]
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds t1_pos))
  let Y : ℝ := max (y + 1) Y0
  have hyY : y ≤ Y := le_trans (by linarith) (le_max_left _ _)
  have hcont : ContinuousOn g (Set.Icc y Y) := by
    have heq : g = fun t : ℝ ↦ (tMod (UpperHalfPlane.ofComplex (Complex.I * t))).re :=
      funext fun t ↦ by simp [g, imagUpper_apply]
    rw [heq]
    exact Complex.continuous_re.comp_continuousOn <|
      tMod_mdifferentiable.continuous.comp_continuousOn <|
        cont_ofComplex (by fun_prop) fun t ht ↦ by
          simpa [Complex.mul_im] using lt_of_lt_of_le hy_pos ht.1
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hyY hcont
    ⟨(hY0 Y (le_max_right _ _)).le, hgt.le⟩
  have ht_gt : 1 / Real.sqrt 6 < t := lt_of_lt_of_le hy ht.1
  have ht_pos : 0 < t := lt_trans (by positivity) ht_gt
  have htim0 : (tMod (imagUpper t)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← tMod_reflUHP, reflUHP_imagUpper ht_pos]
  have htau := tauZero_unique_in_closure_regionI (imagUpper_mem_closure_regionI ht_gt.le)
    (Complex.ext (by rw [Complex.ofReal_re]; exact hteq) (by rw [htim0, Complex.ofReal_im]))
  have him := congrArg (fun τ : ℍ ↦ (τ : ℂ).im) htau
  rw [coe_imagUpper ht_pos, coe_tauZero] at him; simp at him
  have h1d : (1 / Real.sqrt 6 : ℝ) = (Real.sqrt 6)⁻¹ := one_div _
  linarith

/-- Along `tMod (imagUpper y)` (`y > 1 / √6`), `aperyHCont` agrees with `aperyH (imagUpper y)`. -/
theorem aperyHCont_tMod_imagUpper {y : ℝ} (hy : 1 / Real.sqrt 6 < y) :
    aperyHCont (tMod (imagUpper y)) = aperyH (imagUpper y) := by
  have hm := tMod_imagUpper_mem_Ioo hy
  rw [aperyHCont_def]
  split_ifs with h1 h2 h3 h4 h5
  · linarith [hm.1]
  · linarith [hm.1]
  · linarith [hm.2.1]
  · linarith [hm.2.1]
  · have hy' := (exists_imagUpper_tMod_eq (tMod (imagUpper y)).re hm.2).choose_spec
    have hreal : tMod (imagUpper y) = ((tMod (imagUpper y)).re : ℂ) := Complex.ext rfl hm.1
    exact congrArg aperyH
      (congrArg imagUpper (tMod_imagUpper_injOn hy'.1 hy (hy'.2.trans hreal.symm)))
  all_goals exact absurd hm.2.2 h5

/-- Along `tMod (arcTau θ)` (`arcsin (1 / 5) < θ < π / 2`),
`aperyHCont (tMod (arcTau θ)) = aperyH (arcTau θ)`. -/
theorem aperyHCont_tMod_arcTau {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.arcsin (1 / 5)) (Real.pi / 2)) :
    aperyHCont (tMod (arcTau θ)) = aperyH (arcTau θ) := by
  have hm := tMod_arcTau_mem_Ioo hθ
  have ht1 := t1_pos
  rw [aperyHCont_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · linarith [hm.1]
  · linarith [hm.1]
  · linarith [hm.2.1]
  · linarith [hm.2.1]
  · linarith [hm.2.1]
  · linarith [hm.2.1]
  · have hθ' := (exists_arcTau_tMod_eq (tMod (arcTau θ)).re hm.2).choose_spec
    have hreal : tMod (arcTau θ) = ((tMod (arcTau θ)).re : ℂ) := Complex.ext rfl hm.1
    exact congrArg aperyH
      (congrArg arcTau (tMod_arcTau_injOn hθ'.1 hθ (hθ'.2.trans hreal.symm)))
  · exact absurd hm.2.2 h7

private lemma exists_localInverse_of_tMod_eq {τ₀ : ℍ} {x₀ : ℂ} (htx : tMod τ₀ = x₀)
    (hx1 : x₀ ≠ (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ))
    (hx2 : x₀ ≠ (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ)) :
    ∃ τLoc : ℂ → ℂ, AnalyticAt ℂ τLoc x₀ ∧ τLoc x₀ = (τ₀ : ℂ) ∧
      (∀ᶠ w in 𝓝 x₀, 0 < (τLoc w).im) ∧
      (∀ᶠ w in 𝓝 x₀, tMod (UpperHalfPlane.ofComplex (τLoc w)) = w) ∧
      AnalyticAt ℂ (fun w ↦ aperyH (UpperHalfPlane.ofComplex (τLoc w))) x₀ := by
  let f : ℂ → ℂ := tMod ∘ UpperHalfPlane.ofComplex
  have hf_an : AnalyticAt ℂ f (τ₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable τ₀.im_pos
  have hf' : deriv f (τ₀ : ℂ) ≠ 0 :=
    deriv_tMod_comp_ofComplex_ne_zero (htx.symm ▸ hx1) (htx.symm ▸ hx2)
  let τLoc : ℂ → ℂ := hf_an.hasStrictDerivAt.localInverse f (deriv f (τ₀ : ℂ)) (τ₀ : ℂ) hf'
  have hfz : f (τ₀ : ℂ) = x₀ := by simpa [f, UpperHalfPlane.ofComplex_apply] using htx
  have hτ_an : AnalyticAt ℂ τLoc x₀ := by
    simpa [τLoc, hfz] using hf_an.analyticAt_localInverse hf'
  have hτ_val : τLoc x₀ = (τ₀ : ℂ) := by
    rw [← hfz]; exact (hf_an.hasStrictDerivAt.eventually_left_inverse hf').self_of_nhds
  have hτ_right : ∀ᶠ w in 𝓝 x₀, f (τLoc w) = w := by
    simpa [τLoc, hfz] using hf_an.hasStrictDerivAt.eventually_right_inverse hf'
  have hτ_im : ∀ᶠ w in 𝓝 x₀, 0 < (τLoc w).im :=
    (Complex.continuous_im.continuousAt.comp hτ_an.continuousAt).eventually
      (isOpen_Ioi.mem_nhds (by simp [hτ_val, τ₀.im_pos]))
  have hap_an : AnalyticAt ℂ (fun w ↦ aperyH (UpperHalfPlane.ofComplex (τLoc w))) x₀ :=
    (hτ_val ▸ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex aperyH_mdifferentiable
      τ₀.im_pos).comp hτ_an
  exact ⟨τLoc, hτ_an, hτ_val, hτ_im, hτ_right, hap_an⟩

private lemma analyticAt_aperyHCont_neg_real {x : ℝ} (hx : x < 0) :
    AnalyticAt ℂ aperyHCont (x : ℂ) := by
  obtain ⟨y₀, hy₀, hty₀⟩ := exists_halfRay_tMod_eq x hx
  have ht1 := t1_pos; have ht2 := lt_trans ht1 t1_lt_t2
  have hx1 : (x : ℂ) ≠ (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith
  have hx2 : (x : ℂ) ≠ (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith
  obtain ⟨τLoc, hτ_an, hτ_val, hτ_im, hτ_right, hap_an⟩ :=
    exists_localInverse_of_tMod_eq hty₀ hx1 hx2
  have hcont : ContinuousAt τLoc (x : ℂ) := hτ_an.continuousAt
  have hz₀ : (halfRay y₀ : ℂ) = 1 / 2 + Complex.I * y₀ := coe_halfRay hy₀
  have hev_cond : ∀ᶠ w in 𝓝 (x : ℂ),
      0 < (τLoc w).re ∧ (τLoc w).re < 1 ∧
      (1 / 6 : ℝ) < Complex.normSq (τLoc w) ∧
      (1 / 144 : ℝ) < Complex.normSq (τLoc w - 5 / 12) ∧
      (1 / 6 : ℝ) < Complex.normSq (τLoc w - 1) ∧
      (1 / 144 : ℝ) < Complex.normSq (τLoc w - 1 + 5 / 12) := by
    have h1 : ∀ᶠ w in 𝓝 (x : ℂ), 0 < (τLoc w).re :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually
        (isOpen_Ioi.mem_nhds (by simp [hτ_val, hz₀]))
    have h2 : ∀ᶠ w in 𝓝 (x : ℂ), (τLoc w).re < 1 :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually
        (isOpen_Iio.mem_nhds (by simp [hτ_val, hz₀]; norm_num))
    have h3 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 6 : ℝ) < Complex.normSq (τLoc w) :=
      (Complex.continuous_normSq.continuousAt.comp hcont).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 6 : ℝ) < Complex.normSq (τLoc (x : ℂ))
          rw [hτ_val, hz₀, Complex.normSq_apply]; simp [← sq]; nlinarith))
    have h4 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 144 : ℝ) < Complex.normSq (τLoc w - 5 / 12) :=
      (Complex.continuous_normSq.continuousAt.comp (hcont.sub continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 144 : ℝ) < Complex.normSq (τLoc (x : ℂ) - 5 / 12)
          rw [hτ_val, hz₀, normSq_sub_five_twelfths]; simp; nlinarith))
    have h5 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 6 : ℝ) < Complex.normSq (τLoc w - 1) :=
      (Complex.continuous_normSq.continuousAt.comp (hcont.sub continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 6 : ℝ) < Complex.normSq (τLoc (x : ℂ) - 1)
          rw [hτ_val, hz₀, Complex.normSq_apply]; simp [← sq]; nlinarith))
    have h6 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 144 : ℝ) < Complex.normSq (τLoc w - 1 + 5 / 12) :=
      (Complex.continuous_normSq.continuousAt.comp
        ((hcont.sub continuousAt_const).add continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 144 : ℝ) < Complex.normSq (τLoc (x : ℂ) - 1 + 5 / 12)
          rw [hτ_val, hz₀, normSq_add_five_twelfths]; simp; nlinarith))
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  refine hap_an.congr ?_
  filter_upwards [hτ_im, hτ_right, hev_cond] with w him htw ⟨hre0, hre1, hns, hnsB, hns', hnsB'⟩
  let τ : ℍ := UpperHalfPlane.ofComplex (τLoc w)
  have hτcoe : (τ : ℂ) = τLoc w := coe_ofComplex_eq him
  change aperyH τ = aperyHCont w
  rcases lt_trichotomy (τLoc w).re (1 / 2) with hlt | heq | hgt
  · have hτI : τ ∈ regionI := mem_regionI_iff.mpr (by rw [hτcoe]; exact ⟨hre0, hlt, hns, hnsB⟩)
    rw [aperyHCont_of_im_pos (htw ▸ tMod_im_pos_of_mem_regionI hτI), ← htw, sI_tMod hτI]
  · have hτ_eq : τ = halfRay (τLoc w).im := UpperHalfPlane.coe_injective <| by
      rw [hτcoe, coe_halfRay him]; apply Complex.ext <;> simp [heq]
    rw [← htw]; change aperyH τ = aperyHCont (tMod τ); rw [hτ_eq, aperyHCont_tMod_halfRay him]
  · let τ' : ℍ := (-1 : ℝ) +ᵥ τ
    have hτ'coe : (τ' : ℂ) = τLoc w - 1 := by
      rw [UpperHalfPlane.coe_vadd, hτcoe]; push_cast; ring
    have hτ'II : τ' ∈ regionII := mem_regionII_iff.mpr <| by
      rw [hτ'coe]; simp only [Complex.sub_re, Complex.one_re]
      exact ⟨by linarith, by linarith, hns', hnsB'⟩
    have hτ'eq : UpperHalfPlane.ofComplex (τLoc w - 1) = τ' :=
      UpperHalfPlane.coe_injective (by rw [coe_ofComplex_eq (by simpa using him), hτ'coe])
    have ht_per : tMod τ' = w := by
      have hp := tMod_periodic (τLoc w - 1)
      simp only [Function.comp_apply, sub_add_cancel] at hp
      rw [hτ'eq] at hp
      exact hp.symm.trans htw
    have hap_per : aperyH τ' = aperyH τ := by
      have hp := aperyH_periodic (τLoc w - 1)
      simp only [Function.comp_apply, sub_add_cancel] at hp
      rw [hτ'eq] at hp
      exact hp.symm
    rw [aperyHCont_of_im_neg (ht_per ▸ tMod_im_neg_of_mem_regionII hτ'II), ← ht_per,
      sII_tMod hτ'II, hap_per]

private lemma analyticAt_aperyHCont_Ioo_zero_t1 {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) ((Real.sqrt 2 - 1) ^ 4)) : AnalyticAt ℂ aperyHCont (x : ℂ) := by
  obtain ⟨y₀, hy₀, hty₀⟩ := exists_imagUpper_tMod_eq x hx
  have hy₀_pos : 0 < y₀ := lt_trans (by positivity) hy₀
  have hx1 : (x : ℂ) ≠ (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith [hx.2]
  have hx2 : (x : ℂ) ≠ (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
    linarith [hx.2, t1_lt_t2]
  obtain ⟨τLoc, hτ_an, hτ_val, hτ_im, hτ_right, hap_an⟩ :=
    exists_localInverse_of_tMod_eq hty₀ hx1 hx2
  have hcont : ContinuousAt τLoc (x : ℂ) := hτ_an.continuousAt
  have hz₀ : (imagUpper y₀ : ℂ) = Complex.I * y₀ := coe_imagUpper hy₀_pos
  have hev_cond : ∀ᶠ w in 𝓝 (x : ℂ),
      -(1 / 2 : ℝ) < (τLoc w).re ∧ (τLoc w).re < 1 / 2 ∧
      (1 / 6 : ℝ) < Complex.normSq (τLoc w) ∧
      (1 / 144 : ℝ) < Complex.normSq (τLoc w - 5 / 12) ∧
      (1 / 144 : ℝ) < Complex.normSq (τLoc w + 5 / 12) ∧
      1 / Real.sqrt 6 < (τLoc w).im := by
    have h1 : ∀ᶠ w in 𝓝 (x : ℂ), -(1 / 2 : ℝ) < (τLoc w).re :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually
        (isOpen_Ioi.mem_nhds (by simp [hτ_val, hz₀]))
    have h2 : ∀ᶠ w in 𝓝 (x : ℂ), (τLoc w).re < 1 / 2 :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually
        (isOpen_Iio.mem_nhds (by simp [hτ_val, hz₀]))
    have h3 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 6 : ℝ) < Complex.normSq (τLoc w) :=
      (Complex.continuous_normSq.continuousAt.comp hcont).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 6 : ℝ) < Complex.normSq (τLoc (x : ℂ))
          rw [hτ_val]; exact normSq_imagUpper_gt hy₀))
    have h4 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 144 : ℝ) < Complex.normSq (τLoc w - 5 / 12) :=
      (Complex.continuous_normSq.continuousAt.comp (hcont.sub continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 144 : ℝ) < Complex.normSq (τLoc (x : ℂ) - 5 / 12)
          rw [hτ_val]; exact normSq_imagUpper_sub_five_twelfths_gt hy₀.le))
    have h5 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 144 : ℝ) < Complex.normSq (τLoc w + 5 / 12) :=
      (Complex.continuous_normSq.continuousAt.comp (hcont.add continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 144 : ℝ) < Complex.normSq (τLoc (x : ℂ) + 5 / 12)
          rw [hτ_val]; exact normSq_imagUpper_add_five_twelfths_gt hy₀.le))
    have h6 : ∀ᶠ w in 𝓝 (x : ℂ), 1 / Real.sqrt 6 < (τLoc w).im :=
      (Complex.continuous_im.continuousAt.comp hcont).eventually
        (isOpen_Ioi.mem_nhds (by simpa [Function.comp_apply, hτ_val, hz₀] using hy₀))
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  refine hap_an.congr ?_
  filter_upwards [hτ_im, hτ_right, hev_cond] with w him htw ⟨hre_l, hre_r, hns, hns1, hns2, him6⟩
  let τ : ℍ := UpperHalfPlane.ofComplex (τLoc w)
  have hτcoe : (τ : ℂ) = τLoc w := coe_ofComplex_eq him
  change aperyH τ = aperyHCont w
  rcases lt_trichotomy (τLoc w).re 0 with hlt | heq | hgt
  · have hτII : τ ∈ regionII := mem_regionII_iff.mpr (by rw [hτcoe]; exact ⟨hre_l, hlt, hns, hns2⟩)
    rw [aperyHCont_of_im_neg (htw ▸ tMod_im_neg_of_mem_regionII hτII), ← htw, sII_tMod hτII]
  · have hτ_eq : τ = imagUpper (τLoc w).im := UpperHalfPlane.coe_injective <| by
      rw [hτcoe, coe_imagUpper him]; apply Complex.ext <;> simp [heq]
    rw [← htw]; change aperyH τ = aperyHCont (tMod τ); rw [hτ_eq, aperyHCont_tMod_imagUpper him6]
  · have hτI : τ ∈ regionI := mem_regionI_iff.mpr (by rw [hτcoe]; exact ⟨hgt, hre_r, hns, hns1⟩)
    rw [aperyHCont_of_im_pos (htw ▸ tMod_im_pos_of_mem_regionI hτI), ← htw, sI_tMod hτI]

private lemma analyticAt_aperyHCont_Ioo_t1_t2 {x : ℝ}
    (hx : x ∈ Set.Ioo ((Real.sqrt 2 - 1) ^ 4) ((Real.sqrt 2 + 1) ^ 4)) :
    AnalyticAt ℂ aperyHCont (x : ℂ) := by
  obtain ⟨θ₀, hθ₀, htx₀⟩ := exists_arcTau_tMod_eq x hx
  have hx1 : (x : ℂ) ≠ (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith [hx.1]
  have hx2 : (x : ℂ) ≠ (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith [hx.2]
  obtain ⟨τLoc, hτ_an, hτ_val, hτ_im, hτ_right, hap_an⟩ :=
    exists_localInverse_of_tMod_eq htx₀ hx1 hx2
  have hcont : ContinuousAt τLoc (x : ℂ) := hτ_an.continuousAt
  have harcsin_pos : 0 < Real.arcsin (1 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have harcsin_lt : Real.arcsin (1 / 5) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have hc₀ := arcTau_coords hθ₀
  have hnsB₀ : (1 / 144 : ℝ) < Complex.normSq ((arcTau θ₀ : ℂ) - 5 / 12) := by
    rw [normSq_sub_five_twelfths]
    have hsq : (arcTau θ₀ : ℂ).re ^ 2 + (arcTau θ₀ : ℂ).im ^ 2 = 1 / 6 := by
      rw [← hc₀.2.2.2, Complex.normSq_apply, ← sq, ← sq]
    nlinarith [hc₀.2.2.1]
  have hfr₀ : (-1 : ℂ) / (6 * (arcTau θ₀ : ℂ)) = -starRingEnd ℂ (arcTau θ₀ : ℂ) := by
    have hmul : (arcTau θ₀ : ℂ) * starRingEnd ℂ (arcTau θ₀ : ℂ) = 1 / 6 := by
      rw [Complex.mul_conj, hc₀.2.2.2]; norm_num
    rw [div_eq_iff (mul_ne_zero (by norm_num) (arcTau θ₀).ne_zero)]; linear_combination 6 * hmul
  let fr : ℂ → ℂ := fun z ↦ -1 / (6 * z)
  have hfr_cont : ContinuousAt fr (arcTau θ₀ : ℂ) :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (by norm_num) (arcTau θ₀).ne_zero)
  have hev_cond : ∀ᶠ w in 𝓝 (x : ℂ),
      0 < (τLoc w).re ∧ (τLoc w).re < 2 / 5 ∧
      (1 / 144 : ℝ) < Complex.normSq (τLoc w - 5 / 12) ∧
      -(1 / 2 : ℝ) < (fr (τLoc w)).re ∧ (fr (τLoc w)).re < 0 ∧
      (1 / 144 : ℝ) < Complex.normSq (fr (τLoc w) + 5 / 12) := by
    have h1 : ∀ᶠ w in 𝓝 (x : ℂ), 0 < (τLoc w).re :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually
        (isOpen_Ioi.mem_nhds (by change 0 < (τLoc (x : ℂ)).re; rw [hτ_val]; exact hc₀.2.1))
    have h2 : ∀ᶠ w in 𝓝 (x : ℂ), (τLoc w).re < 2 / 5 :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually
        (isOpen_Iio.mem_nhds (by change (τLoc (x : ℂ)).re < 2 / 5; rw [hτ_val]; exact hc₀.2.2.1))
    have h3 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 144 : ℝ) < Complex.normSq (τLoc w - 5 / 12) :=
      (Complex.continuous_normSq.continuousAt.comp (hcont.sub continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 144 : ℝ) < Complex.normSq (τLoc (x : ℂ) - 5 / 12)
          rw [hτ_val]; exact hnsB₀))
    have h4 : ∀ᶠ w in 𝓝 (x : ℂ), -(1 / 2 : ℝ) < (fr (τLoc w)).re :=
      (Complex.continuous_re.continuousAt.comp (hfr_cont.comp_of_eq hcont hτ_val)).eventually
        (isOpen_Ioi.mem_nhds (by
          change -(1 / 2 : ℝ) < (fr (τLoc (x : ℂ))).re
          rw [hτ_val, show fr (arcTau θ₀ : ℂ) = -starRingEnd ℂ (arcTau θ₀ : ℂ) from hfr₀]
          simp only [Complex.neg_re, Complex.conj_re]; linarith [hc₀.2.2.1]))
    have h5 : ∀ᶠ w in 𝓝 (x : ℂ), (fr (τLoc w)).re < 0 :=
      (Complex.continuous_re.continuousAt.comp (hfr_cont.comp_of_eq hcont hτ_val)).eventually
        (isOpen_Iio.mem_nhds (by
          change (fr (τLoc (x : ℂ))).re < 0
          rw [hτ_val, show fr (arcTau θ₀ : ℂ) = -starRingEnd ℂ (arcTau θ₀ : ℂ) from hfr₀]
          simp only [Complex.neg_re, Complex.conj_re]; linarith [hc₀.2.1]))
    have h6 : ∀ᶠ w in 𝓝 (x : ℂ), (1 / 144 : ℝ) < Complex.normSq (fr (τLoc w) + 5 / 12) :=
      (Complex.continuous_normSq.continuousAt.comp
        ((hfr_cont.comp_of_eq hcont hτ_val).add continuousAt_const)).eventually
        (isOpen_Ioi.mem_nhds (by
          change (1 / 144 : ℝ) < Complex.normSq (fr (τLoc (x : ℂ)) + 5 / 12)
          rw [hτ_val, show fr (arcTau θ₀ : ℂ) = -starRingEnd ℂ (arcTau θ₀ : ℂ) from hfr₀,
            show -starRingEnd ℂ (arcTau θ₀ : ℂ) + 5 / 12 =
              -starRingEnd ℂ ((arcTau θ₀ : ℂ) - 5 / 12) by
              rw [show (5 / 12 : ℂ) = ((5 / 12 : ℝ) : ℂ) by norm_num, map_sub,
                Complex.conj_ofReal]; ring, Complex.normSq_neg, Complex.normSq_conj]
          exact hnsB₀))
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  refine hap_an.congr ?_
  filter_upwards [hτ_im, hτ_right, hev_cond] with w him htw
    ⟨hre0, hre25, hnsB, hfr_l, hfr_r, hnsB'⟩
  let τ : ℍ := UpperHalfPlane.ofComplex (τLoc w)
  have hτcoe : (τ : ℂ) = τLoc w := coe_ofComplex_eq him
  change aperyH τ = aperyHCont w
  rcases lt_trichotomy (Complex.normSq (τLoc w)) (1 / 6) with hlt | heq | hgt
  · let τ' : ℍ := fricke6 τ
    have hτ'coe : (τ' : ℂ) = fr (τLoc w) := by simp [τ', fr, coe_fricke6, hτcoe]
    have hns_pos : 0 < Complex.normSq (τLoc w) :=
      Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at him
    have hns' : (1 / 6 : ℝ) < Complex.normSq (fr (τLoc w)) := by
      simp only [fr, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_one,
        Complex.normSq_mul, Complex.normSq_ofNat]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hτ'II : τ' ∈ regionII :=
      mem_regionII_iff.mpr (by rw [hτ'coe]; exact ⟨hfr_l, hfr_r, hns', hnsB'⟩)
    have htw' : tMod τ' = w := by rw [← htw]; exact tMod_fricke6 τ
    rw [aperyHCont_of_im_neg (htw' ▸ tMod_im_neg_of_mem_regionII hτ'II), ← htw', sII_tMod hτ'II,
      aperyH_fricke6]
  · let c : ℝ := Real.sqrt 6 * (τLoc w).re
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < Real.cos (Real.arcsin (1 / 5)) := by
      dsimp only [c]; rw [cos_arcsin_one_fifth]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)]
    have hc_lt_one : c < 1 := lt_of_lt_of_le hc_lt (Real.cos_le_one _)
    let θ : ℝ := Real.arccos c
    have hθ_mem : θ ∈ Set.Ioo (Real.arcsin (1 / 5)) (Real.pi / 2) := by
      refine ⟨?_, ?_⟩
      · rw [← Real.arccos_cos harcsin_pos.le (by linarith [harcsin_lt])]
        exact Real.arccos_lt_arccos (by linarith) hc_lt (Real.cos_le_one _)
      · rw [← Real.arccos_zero]
        exact Real.arccos_lt_arccos (by norm_num) hc_pos hc_lt_one.le
    have h0θ : 0 < θ := harcsin_pos.trans hθ_mem.1
    have hpiθ : θ < Real.pi := hθ_mem.2.trans (by linarith [Real.pi_pos])
    have hcos_θ : Real.cos θ = c := Real.cos_arccos (by linarith) hc_lt_one.le
    have hsin_θ_sq : Real.sin θ ^ 2 = 6 * (τLoc w).im ^ 2 := by
      have hsq_ns : (τLoc w).re ^ 2 + (τLoc w).im ^ 2 = 1 / 6 := by
        rw [← heq, Complex.normSq_apply, ← sq, ← sq]
      have := Real.sin_sq_add_cos_sq θ
      rw [hcos_θ, show c ^ 2 = 6 * (τLoc w).re ^ 2 by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num)]] at this
      linarith
    have hsin_θ : Real.sin θ = Real.sqrt 6 * (τLoc w).im := by
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0θ hpiθ
      nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) him,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have hτ_eq : τ = arcTau θ := UpperHalfPlane.coe_injective <| by
      rw [hτcoe, coe_arcTau h0θ hpiθ, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
      apply Complex.ext
      · simp [Complex.add_re, Complex.mul_re, hcos_θ, c]
      · simp [Complex.add_im, Complex.mul_im, hsin_θ]
    rw [← htw]; change aperyH τ = aperyHCont (tMod τ); rw [hτ_eq, aperyHCont_tMod_arcTau hθ_mem]
  · have hτI : τ ∈ regionI :=
      mem_regionI_iff.mpr (by rw [hτcoe]; exact ⟨hre0, by linarith, hgt, hnsB⟩)
    rw [aperyHCont_of_im_pos (htw ▸ tMod_im_pos_of_mem_regionI hτI), ← htw, sI_tMod hτI]

private lemma analyticOnNhd_aperyHCont_sdiff :
    AnalyticOnNhd ℂ aperyHCont
      (Metric.ball (0 : ℂ) ((Real.sqrt 2 + 1) ^ 4) \
        {0, (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)}) := by
  intro w ⟨hw_ball, hw_nmem⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_nmem
  rcases lt_trichotomy w.im 0 with him_neg | him0 | him_pos
  · exact (analyticOnNhd_aperyH_sII w him_neg).congr <|
      Filter.eventually_of_mem
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds him_neg)
        fun z hz ↦ (aperyHCont_of_im_neg hz).symm
  · have hnorm : |w.re| < (Real.sqrt 2 + 1) ^ 4 := by
      have hw' : ‖w‖ < (Real.sqrt 2 + 1) ^ 4 := by
        simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      have hre_eq : w = (w.re : ℂ) := Complex.ext rfl him0
      rwa [hre_eq, Complex.norm_real, Real.norm_eq_abs] at hw'
    have hre_ne0 : w.re ≠ 0 := fun h ↦ hw_nmem.1 (Complex.ext h him0)
    have hre_ne1 : w.re ≠ (Real.sqrt 2 - 1) ^ 4 := fun h ↦
      hw_nmem.2 (Complex.ext (by rw [h, Complex.ofReal_re]) (by rw [him0, Complex.ofReal_im]))
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him0
    rw [hw_eq]
    rcases lt_or_gt_of_ne hre_ne0 with hneg | hpos
    · exact analyticAt_aperyHCont_neg_real hneg
    · rcases lt_or_gt_of_ne hre_ne1 with hlt1 | hgt1
      · exact analyticAt_aperyHCont_Ioo_zero_t1 ⟨hpos, hlt1⟩
      · exact analyticAt_aperyHCont_Ioo_t1_t2 ⟨hgt1, (abs_lt.mp hnorm).2⟩
  · exact (analyticOnNhd_aperyH_sI w him_pos).congr <|
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him_pos)
        fun z hz ↦ (aperyHCont_of_im_pos hz).symm

private lemma tendsto_add_I_div_nat (w : ℂ) :
    Tendsto (fun n : ℕ ↦ w + Complex.I / ((n : ℂ) + 1)) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖Complex.I / ((n : ℂ) + 1)‖) =
        fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
      ext n
      rw [norm_div, Complex.norm_I,
        show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.add h0

private lemma exists_ball_aperyHCont_eq_aperyHQ_qLocInv :
    ∃ r₁ > 0, r₁ ≤ (Real.sqrt 2 - 1) ^ 4 ∧
      AnalyticOnNhd ℂ (aperyHQ ∘ qLocInv) (Metric.ball (0 : ℂ) r₁) ∧
      Set.EqOn aperyHCont (aperyHQ ∘ qLocInv) (Metric.ball (0 : ℂ) r₁) := by
  obtain ⟨r₀, hr₀_pos, _, han_H, hball_H⟩ := exists_ball_hasSum_aperyHSeriesC
  obtain ⟨_, _, _, _, _, δ, hδ_pos, _, hleft⟩ := exists_ball_qLocInv
  obtain ⟨r', hr'_pos, hr'⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
      (qParam_sI_tendsto_zero (Metric.ball_mem_nhds 0 hδ_pos))
  let r₁ : ℝ := min r₀ (min r' ((Real.sqrt 2 - 1) ^ 4))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (lt_min hr'_pos t1_pos)
  have hr₁_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_r' : r₁ ≤ r' := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₁_t1 : r₁ ≤ (Real.sqrt 2 - 1) ^ 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have han_r₁ : AnalyticOnNhd ℂ (aperyHQ ∘ qLocInv) (Metric.ball (0 : ℂ) r₁) :=
    han_H.mono (Metric.ball_subset_ball hr₁_r₀)
  have hpos_im : ∀ w ∈ Metric.ball (0 : ℂ) r₁, 0 < w.im →
      aperyHCont w = (aperyHQ ∘ qLocInv) w := fun w hw him ↦ by
    have hq_mem : Function.Periodic.qParam 1 (sI w) ∈ Metric.ball (0 : ℂ) δ :=
      hr' ⟨Metric.ball_subset_ball hr₁_r' hw, him⟩
    have hq_eq : qLocInv w = Function.Periodic.qParam 1 (sI w) := by
      have ht : tProdQ (Function.Periodic.qParam 1 (sI w)) = w := by
        rw [← tMod_eq_tProdQ, tMod_sI him]
      exact (congrArg qLocInv ht).symm.trans (hleft _ hq_mem)
    rw [aperyHCont_of_im_pos him, Function.comp_apply, hq_eq, aperyHQ_qParam]
  have hneg_im : ∀ w ∈ Metric.ball (0 : ℂ) r₁, w.im < 0 →
      aperyHCont w = (aperyHQ ∘ qLocInv) w := fun w hw him ↦ by
    have hconj_ball : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) r₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hconj_im : 0 < (starRingEnd ℂ w).im := by simp; linarith
    have hq_mem : Function.Periodic.qParam 1 (sI (starRingEnd ℂ w)) ∈ Metric.ball (0 : ℂ) δ :=
      hr' ⟨Metric.ball_subset_ball hr₁_r' hconj_ball, hconj_im⟩
    have hq_sII : Function.Periodic.qParam 1 (sII w) ∈ Metric.ball (0 : ℂ) δ := by
      rw [sII_def, qParam_reflUHP]
      simpa [Metric.mem_ball, dist_zero_right] using hq_mem
    have hq_eq : qLocInv w = Function.Periodic.qParam 1 (sII w) := by
      have ht : tProdQ (Function.Periodic.qParam 1 (sII w)) = w := by
        rw [← tMod_eq_tProdQ, tMod_sII him]
      exact (congrArg qLocInv ht).symm.trans (hleft _ hq_sII)
    rw [aperyHCont_of_im_neg him, Function.comp_apply, hq_eq, aperyHQ_qParam]
  refine ⟨r₁, hr₁_pos, hr₁_t1, han_r₁, fun w hw ↦ ?_⟩
  rcases lt_trichotomy w.im 0 with him | him | him
  · exact hneg_im w hw him
  · rcases eq_or_ne w 0 with rfl | hw0
    · simp [qLocInv_zero]
    · have hw_sdiff : w ∈ Metric.ball (0 : ℂ) ((Real.sqrt 2 + 1) ^ 4) \
          {0, (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)} := by
        have hw_n : ‖w‖ < (Real.sqrt 2 - 1) ^ 4 :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw) hr₁_t1
        refine ⟨Metric.ball_subset_ball (hr₁_t1.trans t1_lt_t2.le) hw, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hw0, fun heq ↦ ?_⟩
        rw [heq, Complex.norm_real, Real.norm_of_nonneg t1_pos.le] at hw_n
        exact hw_n.false
      have hc1 : ContinuousAt aperyHCont w :=
        (analyticOnNhd_aperyHCont_sdiff w hw_sdiff).continuousAt
      have hc2 : ContinuousAt (aperyHQ ∘ qLocInv) w := (han_r₁ w hw).continuousAt
      let u : ℕ → ℂ := fun n ↦ w + Complex.I / ((n : ℂ) + 1)
      have hu_tend : Tendsto u atTop (𝓝 w) := tendsto_add_I_div_nat w
      have hev_eq : ∀ᶠ n in atTop, aperyHCont (u n) = (aperyHQ ∘ qLocInv) (u n) := by
        filter_upwards [hu_tend (Metric.isOpen_ball.mem_nhds hw)] with n hn
        refine hpos_im (u n) hn ?_
        simp only [u, Complex.add_im, him, zero_add]
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_im, Complex.I_im]
        positivity
      exact tendsto_nhds_unique (hc1.tendsto.comp hu_tend)
        ((hc2.tendsto.comp hu_tend).congr' (hev_eq.mono fun _ h ↦ h.symm))
  · exact hpos_im w hw him

private lemma analyticAt_aperyHCont_zero : AnalyticAt ℂ aperyHCont 0 := by
  obtain ⟨r₁, hr₁_pos, _, han_r₁, heq⟩ := exists_ball_aperyHCont_eq_aperyHQ_qLocInv
  exact (han_r₁ 0 (Metric.mem_ball_self hr₁_pos)).congr
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁_pos) fun z hz ↦ (heq hz).symm)

private lemma coeff_taylorMk_aperyHCont (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n aperyHCont 0 = aperyHSeriesC.coeff n := by
  obtain ⟨r₁, hr₁_pos, _, _, heq⟩ := exists_ball_aperyHCont_eq_aperyHQ_qLocInv
  have hev : aperyHCont =ᶠ[𝓝 (0 : ℂ)] (aperyHQ ∘ qLocInv) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁_pos) fun z hz ↦ heq hz
  rw [hev.iteratedDeriv_eq n, coeff_taylorMk_aperyHQ_comp_qLocInv]

private lemma analyticAt_aperyHCont_t1 :
    AnalyticAt ℂ aperyHCont (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ) := by
  let t₁ : ℂ := (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)
  let L : ℂ := aperyH tauZero
  let r : ℝ := min ((Real.sqrt 2 - 1) ^ 4) ((Real.sqrt 2 + 1) ^ 4 - (Real.sqrt 2 - 1) ^ 4)
  have hr_pos : 0 < r := lt_min t1_pos (sub_pos.mpr t1_lt_t2)
  have hsub : Metric.ball t₁ r \ {t₁} ⊆
      Metric.ball (0 : ℂ) ((Real.sqrt 2 + 1) ^ 4) \ {0, t₁} := fun w ⟨hw_ball, hw_ne⟩ ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    have ht1_norm : ‖t₁‖ = (Real.sqrt 2 - 1) ^ 4 := by
      dsimp only [t₁]; rw [Complex.norm_real, Real.norm_of_nonneg t1_pos.le]
    have hw_lt : ‖w‖ < (Real.sqrt 2 + 1) ^ 4 := by
      have htri : ‖w‖ ≤ ‖w - t₁‖ + ‖t₁‖ := by simpa using norm_add_le (w - t₁) t₁
      have h1 : r ≤ (Real.sqrt 2 + 1) ^ 4 - (Real.sqrt 2 - 1) ^ 4 := min_le_right _ _
      linarith
    have hw_ne0 : w ≠ 0 := fun h ↦ by
      have h1 : r ≤ (Real.sqrt 2 - 1) ^ 4 := min_le_left _ _
      rw [h, zero_sub, norm_neg, ht1_norm] at hw_ball
      linarith
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw_lt, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hw_ne0, hw_ne⟩⟩
  have hiso : Complex.HasIsolatedSingularityAt aperyHCont t₁ :=
    Complex.hasIsolatedSingularityAt_iff_exists_ball.mpr
      ⟨r, hr_pos, (analyticOnNhd_aperyHCont_sdiff.mono hsub).differentiableOn⟩
  have hI : Tendsto aperyHCont (𝓝[{w : ℂ | 0 < w.im}] t₁) (𝓝 L) := by
    have ht1 : Tendsto (fun w ↦ aperyH (sI w)) (𝓝[{w : ℂ | 0 < w.im}] t₁) (𝓝 L) :=
      aperyH_mdifferentiable.continuous.continuousAt.tendsto.comp sI_tendsto_tauZero
    exact ht1.congr' (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun w (hw : 0 < w.im) ↦ (aperyHCont_of_im_pos hw).symm))
  have hII : Tendsto aperyHCont (𝓝[{w : ℂ | w.im < 0}] t₁) (𝓝 L) := by
    have hconj : Tendsto (starRingEnd ℂ) (𝓝[{w : ℂ | w.im < 0}] t₁)
        (𝓝[{w : ℂ | 0 < w.im}] t₁) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 := (Complex.continuous_conj.tendsto t₁).mono_left
          (nhdsWithin_le_nhds (s := {w : ℂ | w.im < 0}))
        simpa only [t₁, Complex.conj_ofReal] using h0
      · exact eventually_nhdsWithin_iff.mpr
          (Eventually.of_forall fun w (hw : w.im < 0) ↦ by simp; linarith)
    have hsII_tend : Tendsto sII (𝓝[{w : ℂ | w.im < 0}] t₁) (𝓝 tauZero) := by
      have h := (continuous_reflUHP.tendsto tauZero).comp (sI_tendsto_tauZero.comp hconj)
      rw [reflUHP_tauZero] at h
      exact h.congr fun w ↦ (sII_def w).symm
    have ht2 := aperyH_mdifferentiable.continuous.continuousAt.tendsto.comp hsII_tend
    exact ht2.congr' (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun w (hw : w.im < 0) ↦ (aperyHCont_of_im_neg hw).symm))
  have htend : Tendsto aperyHCont (𝓝[≠] t₁) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
      (hI (Metric.ball_mem_nhds L (half_pos hε)))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
      (hII (Metric.ball_mem_nhds L (half_pos hε)))
    let δ : ℝ := min r (min δ₁ δ₂)
    have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hδ₁_pos hδ₂_pos)
    refine mem_nhdsWithin.mpr ⟨Metric.ball t₁ δ, Metric.isOpen_ball,
      Metric.mem_ball_self hδ_pos, fun w ⟨hw_ball, hw_ne⟩ ↦ ?_⟩
    have hw_r : w ∈ Metric.ball t₁ r := Metric.ball_subset_ball (min_le_left _ _) hw_ball
    have hw_δ₁ : w ∈ Metric.ball t₁ δ₁ :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hw_ball
    have hw_δ₂ : w ∈ Metric.ball t₁ δ₂ :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hw_ball
    rcases lt_trichotomy w.im 0 with him | him | him
    · exact lt_trans (hδ₂ ⟨hw_δ₂, him⟩) (half_lt_self hε)
    · have hc : ContinuousAt aperyHCont w :=
        (analyticOnNhd_aperyHCont_sdiff w (hsub ⟨hw_r, hw_ne⟩)).continuousAt
      let u : ℕ → ℂ := fun n ↦ w + Complex.I / ((n : ℂ) + 1)
      have hu_tend : Tendsto u atTop (𝓝 w) := tendsto_add_I_div_nat w
      have hev_le : ∀ᶠ n in atTop, dist (aperyHCont (u n)) L ≤ ε / 2 := by
        filter_upwards [hu_tend (Metric.isOpen_ball.mem_nhds hw_δ₁)] with n hn
        have hu_im : 0 < (u n).im := by
          simp only [u, Complex.add_im, him, zero_add]
          rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.div_ofReal_im, Complex.I_im]
          positivity
        exact (hδ₁ ⟨hn, hu_im⟩).le
      have hle : dist (aperyHCont w) L ≤ ε / 2 :=
        le_of_tendsto ((hc.tendsto.comp hu_tend).dist tendsto_const_nhds) hev_le
      exact lt_of_le_of_lt hle (half_lt_self hε)
    · exact lt_trans (hδ₁ ⟨hw_δ₁, him⟩) (half_lt_self hε)
  obtain ⟨g, hg_an, hfg⟩ := (Complex.isRemovableSingularityAt_iff_tendsto hiso).mpr ⟨L, htend⟩
  have hg_val : g t₁ = L := tendsto_nhds_unique
    (hg_an.continuousAt.continuousWithinAt.tendsto) (htend.congr' hfg)
  have hfg' : aperyHCont =ᶠ[𝓝 t₁] g := by
    obtain ⟨U, hU_sub, hU_open, ht₁U⟩ :=
      _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hfg)
    filter_upwards [hU_open.mem_nhds ht₁U] with z hz
    rcases eq_or_ne z t₁ with rfl | hzne
    · rw [hg_val]; exact aperyHCont_t1
    · exact hU_sub hz hzne
  exact hg_an.congr hfg'.symm

/-- `aperyHCont` is complex analytic on the entire open disc
`Metric.ball 0 ((Real.sqrt 2 + 1) ^ 4)`. -/
theorem analyticOnNhd_aperyHCont :
    AnalyticOnNhd ℂ aperyHCont (Metric.ball (0 : ℂ) ((Real.sqrt 2 + 1) ^ 4)) := fun w hw ↦ by
  by_cases hw0 : w = 0
  · exact hw0 ▸ analyticAt_aperyHCont_zero
  · by_cases hw1 : w = (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)
    · exact hw1 ▸ analyticAt_aperyHCont_t1
    · exact analyticOnNhd_aperyHCont_sdiff w ⟨hw, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hw0, hw1⟩⟩

/-- On `Metric.ball 0 ((Real.sqrt 2 + 1) ^ 4)`, `aperyHSeriesC` converges to `aperyHCont w`. -/
theorem hasSum_aperyHSeriesC_aperyHCont {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) ((Real.sqrt 2 + 1) ^ 4)) :
    HasSum (fun n : ℕ ↦ aperyHSeriesC.coeff n * w ^ n) (aperyHCont w) :=
  (PowerSeries.hasSum_taylorMk analyticOnNhd_aperyHCont hw).congr_fun fun n ↦ by
    rw [PowerSeries.coeff_mk, coeff_taylorMk_aperyHCont]

/-- The power series `aperyHSeriesC` has radius of convergence at least `(Real.sqrt 2 + 1) ^ 4`. -/
theorem le_radius_aperyHSeriesC :
    ENNReal.ofReal ((Real.sqrt 2 + 1) ^ 4) ≤ aperyHSeriesC.radius := by
  have ht2 : (0 : ℝ) < (Real.sqrt 2 + 1) ^ 4 := lt_trans t1_pos t1_lt_t2
  have hmk : (PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n aperyHCont 0) =
      aperyHSeriesC := by
    ext n; rw [PowerSeries.coeff_mk, coeff_taylorMk_aperyHCont]
  simpa [hmk] using PowerSeries.le_radius_taylorMk ht2 analyticOnNhd_aperyHCont

end Papers.arxiv_2607_17123
