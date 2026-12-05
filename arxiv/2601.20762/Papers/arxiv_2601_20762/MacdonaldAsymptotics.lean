module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2601_20762.MacdonaldSmallArg

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Small-Argument and Large-Argument Asymptotics of $K_{i\beta}(z)$

Formalizes the sharp $O(z^2)$ small-argument remainders and the two-term large-argument expansion
in Section 3 of G. Basti, D. Ferretti, and A. Teta, *A Zero-Range Model for the Efimov Effect in
the Born-Oppenheimer Approximation* (`arXiv:2601.20762v1`, Eqs. `\eqref{eq:infinityMacdonald}`,
`\eqref{eq:originMacdonald}`, and `\eqref{eq:originMacdonaldDerivative}`, lines 792–794 and 829),
under standard Lean axioms:

* `abs_mulDerivBesselKImagSmallArgRem_le_sq`, `abs_besselKImagSmallArgRem_le_sq`,
  `besselKImagSmallArgRem_isBigO_sq`, `mulDerivBesselKImagSmallArgRem_isBigO_sq`:
  $O(z^2)$ small-argument remainder bounds via $t^{-i\beta}(g(t) + i\beta f(t))$.
* `exists_besselKImag_asymptotic_large`, `besselKImag_asymptotic_large_isBigO`:
  two-term $O(z^{-2})$ large-argument expansion via $t = 2\,\mathrm{arsinh}(s/2)$ and
  half-line Gaussian moments.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped Real Topology

namespace Papers.arxiv_2601_20762

/-! ### Exact $O(z^2)$ Small-Argument Remainder Bounds -/

private lemma abs_besselKImag_le_on_Ioc {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |besselKImag β t| ≤ 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := by
  have hrem := abs_besselKImagSmallArgRem_le hβ ht
  have hsplit : besselKImag β t = besselKImagSmallArgRem β t -
      Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log (t / 2) - efimovGammaPhase β) := by
    rw [besselKImagSmallArgRem_def]; ring
  have htri := abs_sub (besselKImagSmallArgRem β t)
    (Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
      Real.sin (β * Real.log (t / 2) - efimovGammaPhase β))
  rw [← hsplit, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
  have hsin := mul_le_of_le_one_right (Real.sqrt_nonneg (Real.pi / (β * Real.sinh (Real.pi * β))))
    (Real.abs_sin_le_one (β * Real.log (t / 2) - efimovGammaPhase β))
  linarith [mul_le_of_le_one_right (div_nonneg zero_le_two hβ.le) ht.2]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) (f' : ℂ) t :=
  ((Complex.ofRealCLM.hasFDerivAt.comp t hf.hasFDerivAt).hasDerivAt).congr_deriv (by simp)

private noncomputable def smallArgComplexWeight (β t : ℝ) : ℂ :=
  (t : ℂ) ^ (-(β : ℂ) * Complex.I) *
    ((mulDerivBesselKImagSmallArgRem β t : ℂ) +
      (β : ℂ) * Complex.I * (besselKImagSmallArgRem β t : ℂ))

private lemma norm_smallArgComplexLinear_eq {β z : ℝ} (hz : 0 < z) :
    ‖(mulDerivBesselKImagSmallArgRem β z : ℂ) +
        (β : ℂ) * Complex.I * (besselKImagSmallArgRem β z : ℂ)‖ =
      ‖smallArgComplexWeight β z‖ := by
  have hcpow : ‖(z : ℂ) ^ (-(β : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]; simp
  rw [smallArgComplexWeight, norm_mul, hcpow, one_mul]

private lemma norm_smallArgComplexWeight_le {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖smallArgComplexWeight β t‖ ≤ 4 * t := by
  rw [← norm_smallArgComplexLinear_eq ht.1]
  have hg := abs_mulDerivBesselKImagSmallArgRem_le hβ ht
  have hf := abs_besselKImagSmallArgRem_le hβ ht
  have h1 := norm_add_le (mulDerivBesselKImagSmallArgRem β t : ℂ)
    ((β : ℂ) * Complex.I * (besselKImagSmallArgRem β t : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hβ.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith [mul_le_mul_of_nonneg_left hf hβ.le,
    show β * (2 / β * t) = 2 * t by field_simp [hβ.ne']]

private lemma hasDerivAt_smallArgComplexWeight {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (smallArgComplexWeight β)
      ((t : ℂ) ^ (1 - (β : ℂ) * Complex.I) * (besselKImag β t : ℂ)) t := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hr : -(β : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hβ.ne')) Complex.I_ne_zero
  have hpow := hasDerivAt_ofReal_cpow_const ht.ne' hr
  have hg := hasDerivAt_ofReal_comp (hasDerivAt_mulDerivBesselKImagSmallArgRem hβ ht)
  have hf := hasDerivAt_ofReal_comp (hasDerivAt_besselKImagSmallArgRem hβ ht)
  have hlin : HasDerivAt (fun y : ℝ ↦ (mulDerivBesselKImagSmallArgRem β y : ℂ) +
      (β : ℂ) * Complex.I * (besselKImagSmallArgRem β y : ℂ))
      (((t * besselKImag β t - (β ^ 2 / t) * besselKImagSmallArgRem β t : ℝ) : ℂ) +
        (β : ℂ) * Complex.I * ((mulDerivBesselKImagSmallArgRem β t / t : ℝ) : ℂ)) t :=
    hg.add (hf.const_mul ((β : ℂ) * Complex.I))
  refine (hpow.mul hlin).congr_deriv ?_
  rw [show (t : ℂ) ^ (-(β : ℂ) * Complex.I - 1) = (t : ℂ) ^ (-(β : ℂ) * Complex.I) / (t : ℂ) by
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one],
    show (t : ℂ) ^ (1 - (β : ℂ) * Complex.I) = (t : ℂ) * (t : ℂ) ^ (-(β : ℂ) * Complex.I) by
      rw [show (1 : ℂ) - (β : ℂ) * Complex.I = 1 + (-(β : ℂ) * Complex.I) by ring,
        Complex.cpow_add _ _ htC, Complex.cpow_one]]
  push_cast; field_simp [htC]; ring_nf; rw [Complex.I_sq]; ring

private lemma smallArgLinear_norm_le_sq {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Ioc (0 : ℝ) 1) :
    ‖(mulDerivBesselKImagSmallArgRem β z : ℂ) +
        (β : ℂ) * Complex.I * (besselKImagSmallArgRem β z : ℂ)‖ ≤
      ((2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))) / 2) * z ^ 2 := by
  rw [norm_smallArgComplexLinear_eq hz.1]
  set C₀ : ℝ := 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min (z / 2) (δ / 5)
  have hε0 : 0 < ε := lt_min (half_pos hz.1) (by positivity)
  have hεz : ε < z := (min_le_left _ _).trans_lt (half_lt_self hz.1)
  let w' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (1 - (β : ℂ) * Complex.I) * (besselKImag β t : ℂ)
  have hderiv : ∀ t ∈ uIcc ε z, HasDerivAt (smallArgComplexWeight β) (w' t) t := fun t ht ↦ by
    rw [uIcc_of_le hεz.le] at ht
    exact hasDerivAt_smallArgComplexWeight hβ (lt_of_lt_of_le hε0 ht.1)
  have hw'_cont : ContinuousOn w' (Icc ε z) := by
    refine ContinuousOn.mul (fun t ht ↦ ?_) (Complex.ofRealCLM.continuous.comp_continuousOn
      ((continuousOn_besselKImag_Ioi β).mono fun t ht ↦ lt_of_lt_of_le hε0 ht.1))
    have hr : (1 - (β : ℂ) * Complex.I) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    exact (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hε0 ht.1).ne'
      hr).continuousAt.continuousWithinAt
  have hnorm_le : ∀ t ∈ Ioc ε z, ‖w' t‖ ≤ C₀ * t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hε0 ht.1
    have hpow : ‖(t : ℂ) ^ (1 - (β : ℂ) * Complex.I)‖ = t := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]; simp
    dsimp [w']; rw [norm_mul, hpow, Complex.norm_real, Real.norm_eq_abs, mul_comm C₀ t]
    exact mul_le_mul_of_nonneg_left
      (abs_besselKImag_le_on_Ioc hβ ⟨ht_pos, ht.2.trans hz.2⟩) ht_pos.le
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ C₀ * t) volume ε z :=
    (continuous_const.mul continuous_id).intervalIntegrable ε z
  have hi :=
    intervalIntegral.norm_integral_le_of_norm_le hεz.le (Eventually.of_forall hnorm_le) hg_int
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hw'_cont.intervalIntegrable_of_Icc hεz.le),
    intervalIntegral.integral_const_mul, integral_id] at hi
  have htri := norm_add_le (smallArgComplexWeight β z - smallArgComplexWeight β ε)
    (smallArgComplexWeight β ε)
  rw [sub_add_cancel] at htri
  linarith [norm_smallArgComplexWeight_le hβ ⟨hε0, hεz.le.trans hz.2⟩,
    min_le_right (z / 2) (δ / 5),
    mul_nonneg (div_nonneg (by positivity : 0 ≤ C₀) zero_le_two) (sq_nonneg ε),
    show C₀ * ((z ^ 2 - ε ^ 2) / 2) = (C₀ / 2) * z ^ 2 - (C₀ / 2) * ε ^ 2 by ring]

/-- Exact $O(z^2)$ small-argument bound on $(0, 1]$ for `mulDerivBesselKImagSmallArgRem`
(Eq. `\eqref{eq:originMacdonaldDerivative}`). -/
theorem abs_mulDerivBesselKImagSmallArgRem_le_sq {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1, |mulDerivBesselKImagSmallArgRem β z| ≤ C * z ^ 2 := by
  set C : ℝ := (2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))) / 2
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  let Z : ℂ := (mulDerivBesselKImagSmallArgRem β z : ℂ) +
    (β : ℂ) * Complex.I * (besselKImagSmallArgRem β z : ℂ)
  calc |mulDerivBesselKImagSmallArgRem β z| = |Z.re| := by simp [Z]
    _ ≤ ‖Z‖ := Complex.abs_re_le_norm Z
    _ ≤ C * z ^ 2 := smallArgLinear_norm_le_sq hβ hz

/-- Exact $O(z^2)$ small-argument bound on $(0, 1]$ for `besselKImagSmallArgRem`
(Eq. `\eqref{eq:originMacdonald}`). -/
theorem abs_besselKImagSmallArgRem_le_sq {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1, |besselKImagSmallArgRem β z| ≤ C * z ^ 2 := by
  set C₀ : ℝ := 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
  refine ⟨C₀ / (2 * β), by positivity, fun z hz ↦ ?_⟩
  let Z : ℂ := (mulDerivBesselKImagSmallArgRem β z : ℂ) +
    (β : ℂ) * Complex.I * (besselKImagSmallArgRem β z : ℂ)
  have hmul : β * |besselKImagSmallArgRem β z| ≤ (C₀ / 2) * z ^ 2 :=
    (show β * |besselKImagSmallArgRem β z| = |Z.im| by simp [Z, abs_mul, abs_of_pos hβ]).trans_le
      ((Complex.abs_im_le_norm Z).trans (smallArgLinear_norm_le_sq hβ hz))
  exact ((div_le_div_of_nonneg_right hmul hβ.le).trans_eq' (mul_div_cancel_left₀ _ hβ.ne')).trans_eq
    (by ring)

private lemma isBigO_sq_nhdsGT_zero {f : ℝ → ℝ}
    (hf : ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1, |f z| ≤ C * z ^ 2) :
    f =O[𝓝[>] 0] fun z ↦ z ^ 2 := by
  rcases hf with ⟨C, _, hC⟩; refine IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)]; exact hC z hz

/-- Small-argument asymptotic $O(z^2)$ estimate for `besselKImagSmallArgRem` as $z \to 0^+$
(Eq. `\eqref{eq:originMacdonald}`). -/
theorem besselKImagSmallArgRem_isBigO_sq {β : ℝ} (hβ : 0 < β) :
    besselKImagSmallArgRem β =O[𝓝[>] 0] fun z ↦ z ^ 2 :=
  isBigO_sq_nhdsGT_zero (abs_besselKImagSmallArgRem_le_sq hβ)

/-- Small-argument asymptotic $O(z^2)$ estimate for `mulDerivBesselKImagSmallArgRem` as
$z \to 0^+$ (Eq. `\eqref{eq:originMacdonaldDerivative}`). -/
theorem mulDerivBesselKImagSmallArgRem_isBigO_sq {β : ℝ} (hβ : 0 < β) :
    mulDerivBesselKImagSmallArgRem β =O[𝓝[>] 0] fun z ↦ z ^ 2 :=
  isBigO_sq_nhdsGT_zero (abs_mulDerivBesselKImagSmallArgRem_le_sq hβ)

/-! ### Large-Argument Two-Term Expansion `\eqref{eq:infinityMacdonald}` -/

private lemma cosh_two_mul_eq (x : ℝ) : Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, show 2 * x = x + x by ring,
    Real.exp_add, show -(x + x) = -x + -x by ring, Real.exp_add]; ring

private noncomputable def largeArgKernel (β s : ℝ) : ℝ :=
  Real.cos (2 * β * Real.arsinh (s / 2)) / Real.sqrt (1 + s ^ 2 / 4)

private lemma abs_largeArgKernel_le_one (β s : ℝ) : |largeArgKernel β s| ≤ 1 := by
  have hden : 1 ≤ Real.sqrt (1 + s ^ 2 / 4) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg s])
  rw [largeArgKernel, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hden) (by positivity)

private lemma besselKImag_eq_exp_neg_mul_integral_largeArgKernel (β z : ℝ) :
    besselKImag β z =
      Real.exp (-z) * ∫ s in Ioi (0 : ℝ), Real.exp (-(z / 2) * s ^ 2) * largeArgKernel β s := by
  let φ : ℝ → ℝ := fun s ↦ 2 * Real.arsinh (s / 2)
  have himg : φ '' Ioi 0 = Ioi (0 : ℝ) := by
    ext t; simp only [φ, mem_image, mem_Ioi]; constructor
    · rintro ⟨s, hs, rfl⟩; exact mul_pos zero_lt_two (Real.arsinh_pos_iff.mpr (half_pos hs))
    · intro ht
      exact ⟨2 * Real.sinh (t / 2), mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (half_pos ht)),
        by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.arsinh_sinh]; ring⟩
  have hinj : InjOn φ (Ioi 0) := fun s₁ _ s₂ _ h ↦
    by linarith [Real.arsinh_injective (by dsimp [φ] at h; linarith :
      Real.arsinh (s₁ / 2) = Real.arsinh (s₂ / 2))]
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (1 / Real.sqrt (1 + s ^ 2 / 4)) (Ioi 0) s := fun s _ ↦
    (((hasDerivAt_id s).div_const 2).arsinh.const_mul 2).hasDerivWithinAt.congr_deriv (by
      simp only [id_eq, smul_eq_mul]; rw [show (s / 2) ^ 2 = s ^ 2 / 4 by ring]; ring)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t ↦ Real.exp (-z * Real.cosh t) * Real.cos (β * t))
  rw [himg] at hcov; rw [besselKImag_def, hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hcosh : Real.cosh (φ s) = 1 + s ^ 2 / 2 := by
    dsimp [φ]; rw [cosh_two_mul_eq, Real.cosh_arsinh, Real.sinh_arsinh,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + (s / 2) ^ 2)]; ring
  simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (1 + s ^ 2 / 4))]
  rw [show Real.exp (-z * Real.cosh (φ s)) = Real.exp (-z) * Real.exp (-(z / 2) * s ^ 2) by
    rw [hcosh, ← Real.exp_add]; congr 1; ring]
  dsimp [φ, largeArgKernel]
  rw [show β * (2 * Real.arsinh (s / 2)) = 2 * β * Real.arsinh (s / 2) by ring]; ring

private lemma abs_cos_sub_taylor_two_le (θ : ℝ) :
    |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 / 24 := by
  have h0 : ∀ x : ℝ, 0 ≤ x → Real.cos x - (1 - x ^ 2 / 2) ≤ x ^ 4 / 24 := by
    let g : ℝ → ℝ := fun x ↦ x ^ 4 / 24 - (Real.cos x - (1 - x ^ 2 / 2))
    have hm : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 24) (x ^ 3 / 6) x := by
        simpa [show (4 : ℝ) * x ^ 3 / 24 = x ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 x).div_const 24
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2)) (x - Real.sin x) x :=
        ((Real.hasDerivAt_cos x).sub
          (HasDerivAt.const_sub 1 ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
      rw [(show HasDerivAt g (x ^ 3 / 6 - (x - Real.sin x)) x from h1.sub h2).deriv]
      linarith [Real.sin_ge_sub_cube hx0]
    intro x hx; have h := hm self_mem_Ici hx hx
    dsimp [g] at h; norm_num [Real.cos_zero] at h; linarith
  rw [abs_of_nonneg (by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)])]
  rcases le_or_gt 0 θ with hθ | hθ
  · exact h0 θ hθ
  · have h := h0 (-θ) (by linarith)
    rwa [Real.cos_neg, show (-θ) ^ 2 = θ ^ 2 by ring, show (-θ) ^ 4 = θ ^ 4 by ring] at h

private lemma two_mul_arsinh_half_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 2 * Real.arsinh (s / 2) ∧ 2 * Real.arsinh (s / 2) ≤ s ∧
      s - 2 * Real.arsinh (s / 2) ≤ s ^ 3 / 24 := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ 2 * Real.arsinh (t / 2)) :=
    (Real.differentiable_arsinh.comp (differentiable_id.div_const 2)).const_mul 2
  have hcont := hdiff.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u - 2 * Real.arsinh (u / 2))
      (1 - 1 / Real.sqrt (1 + t ^ 2 / 4)) t := fun t ↦ by
    refine ((hasDerivAt_id t).sub (((hasDerivAt_id t).div_const 2).arsinh.const_mul 2)).congr_deriv
      ?_
    simp only [id_eq, smul_eq_mul]; rw [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]; ring
  have hm1 : MonotoneOn (fun t : ℝ ↦ t - 2 * Real.arsinh (t / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub hcont).continuousOn
      (differentiable_id.sub hdiff).differentiableOn fun t _ ↦ ?_
    rw [(hderiv t).deriv, sub_nonneg, div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
  have hm2 : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 24 - (t - 2 * Real.arsinh (t / 2))) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_pow 3).div_const 24).sub (continuous_id.sub hcont)).continuousOn
      (((differentiable_pow 3).div_const 24).sub (differentiable_id.sub hdiff)).differentiableOn
      fun t _ ↦ ?_
    have hcb : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 24) (t ^ 2 / 8) t := by
      simpa [show (3 : ℝ) * t ^ 2 / 24 = t ^ 2 / 8 by ring] using
        (hasDerivAt_pow 3 t).div_const 24
    rw [(show HasDerivAt (fun u : ℝ ↦ u ^ 3 / 24 - (u - 2 * Real.arsinh (u / 2)))
      (t ^ 2 / 8 - (1 - 1 / Real.sqrt (1 + t ^ 2 / 4))) t from hcb.sub (hderiv t)).deriv]
    set q : ℝ := Real.sqrt (1 + t ^ 2 / 4)
    have hq1 : 1 ≤ q := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
    have hqsq : q ^ 2 = 1 + t ^ 2 / 4 := Real.sq_sqrt (by positivity)
    have h1 : 1 - 1 / q = (q - 1) / q := by field_simp [(by linarith : 0 < q).ne']
    have h2 : (q - 1) / q ≤ q - 1 := div_le_self (by linarith) hq1
    nlinarith
  have h1 := hm1 self_mem_Ici hs hs; have h2 := hm2 self_mem_Ici hs hs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.arsinh_zero,
    mul_zero, sub_self] at h1 h2
  exact ⟨mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.mpr (by positivity)),
    by linarith, by linarith⟩

private lemma inv_sqrt_sub_approx_le {s : ℝ} :
    |(Real.sqrt (1 + s ^ 2 / 4))⁻¹ - (1 - s ^ 2 / 8)| ≤ (3 / 128 : ℝ) * s ^ 4 := by
  set u : ℝ := s ^ 2 / 4; set q : ℝ := Real.sqrt (1 + u)
  have hq1 : 1 ≤ q := Real.le_sqrt_of_sq_le (by linarith [show 0 ≤ u by positivity])
  have hq0 : 0 < q := by linarith
  have hqsq : q ^ 2 = 1 + u := Real.sq_sqrt (by positivity)
  have hid : q⁻¹ - (1 - s ^ 2 / 8) = (q - 1) ^ 2 * (q + 2) / (2 * q) := by
    rw [show s ^ 2 = 4 * (q ^ 2 - 1) by dsimp [u] at hqsq; linarith]; field_simp [hq0.ne']; ring
  have hnonneg : 0 ≤ q⁻¹ - (1 - s ^ 2 / 8) := by rw [hid]; positivity
  have hq_fac : (q + 2) / (2 * q) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  calc |q⁻¹ - (1 - s ^ 2 / 8)|
      = (q - 1) ^ 2 * ((q + 2) / (2 * q)) := by rw [abs_of_nonneg hnonneg, hid]; ring
    _ ≤ (u / 2) ^ 2 * (3 / 2) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) (by nlinarith : q - 1 ≤ u / 2) 2)
          hq_fac (by positivity) (by positivity)
    _ = (3 / 128 : ℝ) * s ^ 4 := by dsimp [u]; ring

private lemma largeArgKernel_sub_quad_le (β : ℝ) :
    ∃ C > 0, ∀ s ≥ 0,
      |largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2)| ≤ C * s ^ 4 := by
  let C₁ : ℝ := (β ^ 4 + β ^ 2) / 24 + (1 + β ^ 2 / 2) * (3 / 128) + β ^ 2 / 16
  let C₂ : ℝ := 2 + (4 * β ^ 2 + 1) / 8
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_right C₁ C₂), fun s hs ↦ ?_⟩
  rcases le_or_gt 1 s with hs1 | hs1
  · have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs1
    have hs24 : s ^ 2 ≤ s ^ 4 := by nlinarith [sq_nonneg s]
    have hpoly : |1 - (4 * β ^ 2 + 1) / 8 * s ^ 2| ≤ 1 + (4 * β ^ 2 + 1) / 8 * s ^ 2 :=
      abs_le.mpr ⟨by linarith [show 0 ≤ (4 * β ^ 2 + 1) / 8 * s ^ 2 by positivity],
        by linarith [show 0 ≤ (4 * β ^ 2 + 1) / 8 * s ^ 2 by positivity]⟩
    calc |largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2)|
        ≤ |largeArgKernel β s| + |1 - (4 * β ^ 2 + 1) / 8 * s ^ 2| := abs_sub _ _
      _ ≤ 2 * 1 + (4 * β ^ 2 + 1) / 8 * s ^ 2 := by linarith [abs_largeArgKernel_le_one β s, hpoly]
      _ ≤ 2 * s ^ 4 + (4 * β ^ 2 + 1) / 8 * s ^ 4 := by gcongr
      _ ≤ max C₁ C₂ * s ^ 4 :=
          (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)).trans_eq'
            (by dsimp [C₂]; ring)
  · set ψ : ℝ := 2 * Real.arsinh (s / 2)
    have ⟨hψ0, hψ_le, hψ_cub⟩ := two_mul_arsinh_half_bounds hs
    let A : ℝ := Real.cos (β * ψ); let B : ℝ := (Real.sqrt (1 + s ^ 2 / 4))⁻¹
    let A₀ : ℝ := 1 - β ^ 2 / 2 * s ^ 2; let B₀ : ℝ := 1 - s ^ 2 / 8
    have hsplit : largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2) =
        (A - A₀) * B + A₀ * (B - B₀) + (β ^ 2 / 16) * s ^ 4 := by
      dsimp [largeArgKernel, A, B, A₀, B₀, ψ]
      rw [div_eq_mul_inv, show 2 * β * Real.arsinh (s / 2) = β * (2 * Real.arsinh (s / 2)) by ring]
      ring
    have hA_diff : |A - A₀| ≤ ((β ^ 4 + β ^ 2) / 24) * s ^ 4 := by
      have hψ4 : ψ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hψ0 hψ_le 4
      have h1 : |Real.cos (β * ψ) - (1 - (β * ψ) ^ 2 / 2)| ≤ (β ^ 4 / 24) * s ^ 4 :=
        (abs_cos_sub_taylor_two_le (β * ψ)).trans
          (by rw [show (β * ψ) ^ 4 / 24 = (β ^ 4 / 24) * ψ ^ 4 by ring]; gcongr)
      have h2 : |s ^ 2 - ψ ^ 2| ≤ s ^ 4 / 12 := by
        rw [abs_of_nonneg (by nlinarith : 0 ≤ s ^ 2 - ψ ^ 2),
          show s ^ 2 - ψ ^ 2 = (s - ψ) * (s + ψ) by ring]
        exact (mul_le_mul hψ_cub (by linarith : s + ψ ≤ 2 * s) (by positivity)
          (by positivity)).trans_eq (by ring)
      have hA_eq : A - A₀ = (Real.cos (β * ψ) - (1 - (β * ψ) ^ 2 / 2)) +
          (β ^ 2 / 2) * (s ^ 2 - ψ ^ 2) := by dsimp [A, A₀]; ring
      have ha := abs_add_le (Real.cos (β * ψ) - (1 - (β * ψ) ^ 2 / 2))
        ((β ^ 2 / 2) * (s ^ 2 - ψ ^ 2))
      rw [← hA_eq, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg β) zero_le_two)] at ha
      linarith [mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg β) zero_le_two)]
    have hB_bound : |B| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg s]))
    have hA₀_bound : |A₀| ≤ 1 + β ^ 2 / 2 := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      dsimp only [A₀]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg β], by nlinarith [sq_nonneg β]⟩
    rw [hsplit]
    have hBd := inv_sqrt_sub_approx_le (s := s)
    calc |(A - A₀) * B + A₀ * (B - B₀) + (β ^ 2 / 16) * s ^ 4|
        ≤ |A - A₀| * |B| + |A₀| * |B - B₀| + (β ^ 2 / 16) * s ^ 4 := by
          linarith [abs_add_le ((A - A₀) * B + A₀ * (B - B₀)) ((β ^ 2 / 16) * s ^ 4),
            abs_add_le ((A - A₀) * B) (A₀ * (B - B₀)), abs_mul (A - A₀) B, abs_mul A₀ (B - B₀),
            abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 16) * s ^ 4)]
      _ ≤ (((β ^ 4 + β ^ 2) / 24) * s ^ 4) * 1 + (1 + β ^ 2 / 2) * ((3 / 128 : ℝ) * s ^ 4) +
            (β ^ 2 / 16) * s ^ 4 := by gcongr
      _ ≤ max C₁ C₂ * s ^ 4 :=
          (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)).trans_eq'
            (by dsimp [C₁]; ring)

private lemma sq_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    s ^ 2 * Real.exp (-a * s ^ 2) ≤ (2 / a) * Real.exp (-(a / 2) * s ^ 2) := by
  have h1 : (a / 2) * s ^ 2 ≤ Real.exp ((a / 2) * s ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * s ^ 2)]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a * s ^ 2)).le
  rw [← Real.exp_add, show -a * s ^ 2 + (a / 2) * s ^ 2 = -(a / 2) * s ^ 2 by ring] at h2
  exact (mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two ha.le)).trans_eq'
    (by field_simp [ha.ne'])

private lemma pow_four_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    s ^ 4 * Real.exp (-a * s ^ 2) ≤ (16 / a ^ 2) * Real.exp (-(a / 2) * s ^ 2) := by
  have h1 : (a / 4) * s ^ 2 ≤ Real.exp ((a / 4) * s ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 4) * s ^ 2)]
  have h1sq : ((a / 4) * s ^ 2) ^ 2 ≤ Real.exp ((a / 2) * s ^ 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * ((a / 4) * s ^ 2) = (a / 2) * s ^ 2 by
      push_cast; ring] at hsq
  have h2 := mul_le_mul_of_nonneg_left h1sq (Real.exp_pos (-a * s ^ 2)).le
  rw [← Real.exp_add, show -a * s ^ 2 + (a / 2) * s ^ 2 = -(a / 2) * s ^ 2 by ring] at h2
  exact (mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num) (sq_nonneg a))).trans_eq'
    (by field_simp [ha.ne']; ring)

private lemma integrableOn_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-a * s ^ 2)) (Ioi 0) :=
  ((integrable_exp_neg_mul_sq (half_pos ha)).integrableOn.const_mul (2 / a)).mono' (by fun_prop)
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sq_mul_exp_neg_mul_sq_le ha s)

private lemma integrableOn_pow_four_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ 4 * Real.exp (-a * s ^ 2)) (Ioi 0) :=
  ((integrable_exp_neg_mul_sq (half_pos ha)).integrableOn.const_mul (16 / a ^ 2)).mono'
    (by fun_prop) (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_four_mul_exp_neg_mul_sq_le ha s)

private lemma tendsto_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-a * s)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
      fun s ↦ by simp [neg_mul]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact Real.exp_le_exp.mpr (by nlinarith [ha.le, hs, show s ≤ s ^ 2 by nlinarith])

private lemma gaussian_moment_zero_Ioi {z : ℝ} (hz : 0 < z) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(z / 2) * s ^ 2) = Real.sqrt (Real.pi / (2 * z)) := by
  rw [integral_gaussian_Ioi,
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.pi / (z / 2)) / 2),
    Real.sqrt_inj (by positivity) (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hz.ne']

private lemma gaussian_moment_two_Ioi {z : ℝ} (hz : 0 < z) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-(z / 2) * s ^ 2) =
      Real.sqrt (Real.pi / (2 * z)) / z := by
  have ha : 0 < z / 2 := half_pos hz
  let F : ℝ → ℝ := fun s ↦ s * Real.exp (-(z / 2) * s ^ 2)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F
      (Real.exp (-(z / 2) * s ^ 2) - z * (s ^ 2 * Real.exp (-(z / 2) * s ^ 2))) s := fun s _ ↦
    ((hasDerivAt_id s).mul ((hasDerivAt_pow 2 s).const_mul (-(z / 2))).exp).congr_deriv
      (by simp only [id_eq]; ring)
  have hint0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(z / 2) * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint2 := integrableOn_sq_mul_exp_neg_mul_sq ha
  have htop : Tendsto F atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_sq_atTop (half_pos ha)).const_mul (2 / (z / 2))
    rw [mul_zero] at hlim
    exact squeeze_zero'
      (eventually_ge_atTop 0 |>.mono fun s hs ↦ mul_nonneg hs (Real.exp_pos _).le)
      (eventually_ge_atTop 1 |>.mono fun s hs ↦ (mul_le_mul_of_nonneg_right (by nlinarith)
        (Real.exp_pos _).le).trans (sq_mul_exp_neg_mul_sq_le ha s)) hlim
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint0.sub (hint2.const_mul z)) htop
  rw [show F 0 = 0 by simp [F], sub_zero, integral_sub hint0 (hint2.const_mul z),
    integral_const_mul, gaussian_moment_zero_Ioi hz] at hftc
  exact (eq_div_iff hz.ne').mpr (by linarith)

private lemma gaussian_moment_four_Ioi {z : ℝ} (hz : 0 < z) :
    ∫ s in Ioi (0 : ℝ), s ^ 4 * Real.exp (-(z / 2) * s ^ 2) =
      3 * Real.sqrt (Real.pi / (2 * z)) / z ^ 2 := by
  have ha : 0 < z / 2 := half_pos hz
  let F : ℝ → ℝ := fun s ↦ s ^ 3 * Real.exp (-(z / 2) * s ^ 2)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (3 * (s ^ 2 * Real.exp (-(z / 2) * s ^ 2)) -
      z * (s ^ 4 * Real.exp (-(z / 2) * s ^ 2))) s := fun s _ ↦
    ((hasDerivAt_pow 3 s).mul ((hasDerivAt_pow 2 s).const_mul (-(z / 2))).exp).congr_deriv
      (by ring)
  have hint2 := integrableOn_sq_mul_exp_neg_mul_sq ha
  have hint4 := integrableOn_pow_four_mul_exp_neg_mul_sq ha
  have htop : Tendsto F atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_sq_atTop (half_pos ha)).const_mul (16 / (z / 2) ^ 2)
    rw [mul_zero] at hlim
    refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun s hs ↦
        mul_nonneg (pow_nonneg hs 3) (Real.exp_pos _).le)
      (eventually_ge_atTop 1 |>.mono fun s hs ↦ (mul_le_mul_of_nonneg_right
        (((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq' (mul_one _)).trans_eq
          (by ring)) (Real.exp_pos _).le).trans (pow_four_mul_exp_neg_mul_sq_le ha s)) hlim
  have hftc :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((hint2.const_mul 3).sub (hint4.const_mul z)) htop
  rw [show F 0 = 0 by simp [F], sub_zero, integral_sub (hint2.const_mul 3) (hint4.const_mul z),
    integral_const_mul, integral_const_mul, gaussian_moment_two_Ioi hz] at hftc
  have hmul : z * ∫ s in Ioi (0 : ℝ), s ^ 4 * Real.exp (-(z / 2) * s ^ 2) =
      3 * (Real.sqrt (Real.pi / (2 * z)) / z) := by linarith
  exact (eq_div_iff (pow_ne_zero 2 hz.ne')).mpr (by
    calc (∫ s in Ioi (0 : ℝ), s ^ 4 * Real.exp (-(z / 2) * s ^ 2)) * z ^ 2
        = (z * ∫ s in Ioi (0 : ℝ), s ^ 4 * Real.exp (-(z / 2) * s ^ 2)) * z := by ring
      _ = 3 * Real.sqrt (Real.pi / (2 * z)) := by rw [hmul]; field_simp [hz.ne'])

/-- Quantitative two-term large-argument asymptotic expansion for $K_{i\beta}(z)$ on $[1, \infty)$
(Eq. `\eqref{eq:infinityMacdonald}`):
$\big|K_{i\beta}(z) - \sqrt{\frac{\pi}{2z}}\,e^{-z}\big(1 - \frac{4\beta^2 + 1}{8z}\big)\big| \le
C \frac{\sqrt{\pi/(2z)}\,e^{-z}}{z^2}$. -/
theorem exists_besselKImag_asymptotic_large (β : ℝ) :
    ∃ C > 0, ∀ z ≥ 1,
      |besselKImag β z - Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) *
          (1 - (4 * β ^ 2 + 1) / (8 * z))| ≤
        C * (Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) / z ^ 2) := by
  rcases largeArgKernel_sub_quad_le β with ⟨C_Φ, hC_Φ, hΦ⟩
  refine ⟨3 * C_Φ, by positivity, fun z hz1 ↦ ?_⟩
  have hz : 0 < z := zero_lt_one.trans_le hz1; have ha : 0 < z / 2 := half_pos hz
  have hint0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(z / 2) * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint2 := integrableOn_sq_mul_exp_neg_mul_sq ha
  have hint_ker : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(z / 2) * s ^ 2) * largeArgKernel β s) (Ioi 0) := by
    have hcont : Continuous (largeArgKernel β) := (Real.continuous_cos.comp
      (continuous_const.mul (Real.continuous_arsinh.comp (continuous_id.div_const 2)))).div
      ((continuous_const.add ((continuous_pow 2).div_const 4)).sqrt)
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    refine hint0.mono' (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))).mul hcont).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_largeArgKernel_le_one β s)
  have hfun : (fun s : ℝ ↦ Real.exp (-(z / 2) * s ^ 2) * (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2)) =
      fun s ↦ Real.exp (-(z / 2) * s ^ 2) -
        ((4 * β ^ 2 + 1) / 8) * (s ^ 2 * Real.exp (-(z / 2) * s ^ 2)) := by ext s; ring
  have hint_quad : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(z / 2) * s ^ 2) * (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2)) (Ioi 0) :=
    hfun ▸ hint0.sub (hint2.const_mul _)
  have hquad_val : ∫ s in Ioi (0 : ℝ),
      Real.exp (-(z / 2) * s ^ 2) * (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2) =
      Real.sqrt (Real.pi / (2 * z)) * (1 - (4 * β ^ 2 + 1) / (8 * z)) := by
    rw [hfun, integral_sub hint0 (hint2.const_mul _), integral_const_mul,
      gaussian_moment_zero_Ioi hz, gaussian_moment_two_Ioi hz]; field_simp [hz.ne']
  have hsub_eq : besselKImag β z - Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) *
        (1 - (4 * β ^ 2 + 1) / (8 * z)) =
      Real.exp (-z) * ∫ s in Ioi (0 : ℝ), Real.exp (-(z / 2) * s ^ 2) *
        (largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2)) := by
    rw [besselKImag_eq_exp_neg_mul_integral_largeArgKernel β z,
      show Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * (1 - (4 * β ^ 2 + 1) / (8 * z)) =
        Real.exp (-z) * (Real.sqrt (Real.pi / (2 * z)) * (1 - (4 * β ^ 2 + 1) / (8 * z))) by
        ring, ← hquad_val, ← mul_sub, ← integral_sub hint_ker hint_quad]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hsub_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsub_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(z / 2) * s ^ 2) *
      (largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2))) (Ioi 0) :=
    (hint_ker.sub hint_quad).congr_fun (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have herr : |∫ s in Ioi (0 : ℝ), Real.exp (-(z / 2) * s ^ 2) *
      (largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2))| ≤
      3 * C_Φ * (Real.sqrt (Real.pi / (2 * z)) / z ^ 2) := by
    calc |∫ s in Ioi (0 : ℝ), Real.exp (-(z / 2) * s ^ 2) *
            (largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2))|
        ≤ ∫ s in Ioi (0 : ℝ), |Real.exp (-(z / 2) * s ^ 2) *
            (largeArgKernel β s - (1 - (4 * β ^ 2 + 1) / 8 * s ^ 2))| := by
          simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), C_Φ * (s ^ 4 * Real.exp (-(z / 2) * s ^ 2)) := by
          refine setIntegral_mono_on hsub_int.abs
            ((integrableOn_pow_four_mul_exp_neg_mul_sq ha).const_mul C_Φ)
            measurableSet_Ioi fun s hs ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left (hΦ s hs.le) (Real.exp_pos _).le).trans_eq (by ring)
      _ = 3 * C_Φ * (Real.sqrt (Real.pi / (2 * z)) / z ^ 2) := by
          rw [integral_const_mul, gaussian_moment_four_Ioi hz]; ring
  exact (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le).trans_eq (by ring)

/-- Two-term large-argument asymptotic expansion for $K_{i\beta}(z)$ as $z \to +\infty$
(Eq. `\eqref{eq:infinityMacdonald}`):
$e^z \sqrt{\frac{2z}{\pi}} K_{i\beta}(z) - \big(1 - \frac{4\beta^2 + 1}{8z}\big) = O(z^{-2})$. -/
theorem besselKImag_asymptotic_large_isBigO (β : ℝ) :
    (fun z ↦ Real.exp z * Real.sqrt (2 * z / Real.pi) * besselKImag β z -
        (1 - (4 * β ^ 2 + 1) / (8 * z))) =O[atTop]
      fun z ↦ z ^ (-2 : ℤ) := by
  rcases exists_besselKImag_asymptotic_large β with ⟨C, _, hC⟩
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
  have hz : 0 < z := by linarith
  let S := Real.exp z * Real.sqrt (2 * z / Real.pi)
  let P := Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z)
  let q := 1 - (4 * β ^ 2 + 1) / (8 * z)
  have hscale : S * P = 1 := by
    calc S * P = (Real.exp z * Real.exp (-z)) *
        (Real.sqrt (2 * z / Real.pi) * Real.sqrt (Real.pi / (2 * z))) := by dsimp [S, P]; ring
      _ = 1 * Real.sqrt ((2 * z / Real.pi) * (Real.pi / (2 * z))) := by
        rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero z), Real.sqrt_mul (by positivity)]
      _ = 1 := by rw [one_mul, show (2 * z / Real.pi) * (Real.pi / (2 * z)) = 1 by
        field_simp [hz.ne', Real.pi_ne_zero], Real.sqrt_one]
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hz2 : ‖z ^ (-2 : ℤ)‖ = (z ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hz.le _),
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [Real.norm_eq_abs, hz2, show S * besselKImag β z - q = S * (besselKImag β z - P * q) by
    linear_combination q * hscale, abs_mul, abs_of_nonneg hS]
  exact (mul_le_mul_of_nonneg_left (hC z hz1) hS).trans_eq (by
    rw [show S * (C * (P / z ^ 2)) = C * ((S * P) / z ^ 2) by ring, hscale, one_div])

end Papers.arxiv_2601_20762

end
