module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.TimeDiffAndPoincare
public import Papers.arxiv_2610_07598.ExpModeInfra

import Papers.arxiv_2610_07598.FourierModes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Nonzero-Mode Temperature Linear Balances and Energy Inequality (Lemma 4.1)

Proof of Lemma 4.1 (`\eqref{4.2}`–`\eqref{4.5}`), the pointwise linear mode inequality
`\eqref{4.6}`–`\eqref{4.9}`, and the time-weighted nonzero-mode temperature energy balance
`\eqref{4.10}` / `\eqref{4.45}` on `D ∈ {ℝ, [0, ∞), [-1, 1]}` for Nangao Zhang, *Stability
threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`,
`arXiv:2610.07598v1`, Section 4, `\label{l4.1}`), under standard Lean axioms.

Main results: `modeThetaEnergy_eq_4_2`..`modeThetaEnergy_eq_4_5`, `modeThetaConvectiveTerm1`..`5`,
`modeThetaConvectiveRhs`, `modeThetaEnergyDeriv`, `modeThetaEnergy_linear_le`,
`hasDerivWithinAt_nonzeroThetaEnergy`, `nonzeroThetaEnergy_linear_balance_of_rhs`,
`nonzeroThetaEnergy_linear_balance`, and `nonzeroThetaEnergy_linear_balance_split`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Internal Vertical IBP and `TimeDiffL2` Calculus Helpers -/

private theorem timeDiffL2_const_mul {D : VerticalDomain} {f : ℝ → ℝ → ℂ} (c : ℂ)
    (hf : TimeDiffL2 D f) : TimeDiffL2 D (fun t y ↦ c * f t y) where
  diffAt_t t ht y := (hf.diffAt_t t ht y).const_mul c
  memLp_g t ht := (hf.memLp_g t ht).const_mul c
  memLp_dt t ht := by
    rw [show (fun y ↦ deriv (fun s ↦ c * f s y) t) = fun y ↦ c * deriv (fun s ↦ f s y) t from
      funext fun y ↦ ((hf.diffAt_t t ht y).hasDerivAt.const_mul c).deriv]
    exact (hf.memLp_dt t ht).const_mul c
  dominated_loc t ht := by
    obtain ⟨ε, hε, B, hB, hdom⟩ := hf.dominated_loc t ht
    refine ⟨ε, hε, fun y ↦ ‖c‖ * B y, hB.const_mul ‖c‖, fun s hs ↦
      ⟨fun y ↦ ((hdom s hs).1 y).const_mul c, fun y hy ↦ ?_⟩⟩
    have hbd := (hdom s hs).2 y hy
    rw [norm_mul, (((hdom s hs).1 y).hasDerivAt.const_mul c).deriv, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left hbd.1 (norm_nonneg c),
      mul_le_mul_of_nonneg_left hbd.2 (norm_nonneg c)⟩

private theorem modeLap_eq_sub (k : ℤ) (g : ℝ → ℂ) :
    modeLap k g = fun y ↦ dyyFun g y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y :=
  funext fun y ↦ by rw [modeLap_apply]; push_cast; rfl

private theorem memLp_modeLap {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) : MemLp (modeLap k g) 2 D.measure := by
  rw [modeLap_eq_sub]; exact reg.memLp_dyy.sub (reg.memLp_g.const_mul _)

private theorem memLp_I_mul_y2 {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) 2 D.measure :=
  (reg.memLp_y2_g.const_mul (Complex.I * (k : ℂ))).ae_eq (ae_of_all _ fun y ↦ by ring)

private theorem yInnerRe_dyyFun_I_mul_y_sq {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D (dyyFun g) (fun y ↦ Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) =
      -2 * yInnerRe D (dyFun g) (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) := by
  let F : ℝ → ℝ := fun y ↦
    (dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y)).re
  have hnegI_re : ∀ r : ℝ, ((-Complex.I) * (r : ℂ)).re = 0 := fun r ↦ by simp
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      ((dyyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y)).re +
        2 * (dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * (y : ℂ) * g y)).re) y := by
    intro y
    have hdy_y : HasDerivAt (dyFun g) (dyyFun g y) y := by
      rw [← dyFun_dyFun g, dyFun_apply]; exact (reg.diff_dy y).hasDerivAt
    have hz2_y : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (y : ℂ)) y := by
      rw [show (fun z : ℝ ↦ (z : ℂ) ^ 2) = ⇑Complex.ofRealCLM ∘ fun z : ℝ ↦ z ^ 2 by ext z; simp]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pow 2 y)).congr_deriv
        (by simp)
    have hprod_y : HasDerivAt (fun z : ℝ ↦ Complex.I * (k : ℂ) * ((z : ℂ) ^ 2) * g z)
        (Complex.I * (k : ℂ) * (2 * (y : ℂ) * g y + ((y : ℂ) ^ 2) * dyFun g y)) y :=
      ((((hz2_y.mul (reg.diff_g y).hasDerivAt).const_mul (Complex.I * (k : ℂ)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp only [Pi.mul_apply]; ring)).congr_deriv (by rw [dyFun_apply]))
    have hconj_y : HasDerivAt
        (fun z : ℝ ↦ starRingEnd ℂ (Complex.I * (k : ℂ) * ((z : ℂ) ^ 2) * g z))
        (starRingEnd ℂ (Complex.I * (k : ℂ) *
          (2 * (y : ℂ) * g y + ((y : ℂ) ^ 2) * dyFun g y))) y :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hprod_y
    have hskew :
        (dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * dyFun g y)).re = 0 := by
      have hn : dyFun g y * starRingEnd ℂ (dyFun g y) = ((‖dyFun g y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; norm_cast
      have h0 : dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * dyFun g y) =
          (-Complex.I) * (((k : ℝ) * y ^ 2 * ‖dyFun g y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [map_mul, Complex.conj_I, map_intCast, map_pow, Complex.conj_ofReal]
        rw [show dyFun g y * (-Complex.I * (k : ℂ) * (y : ℂ) ^ 2 * starRingEnd ℂ (dyFun g y)) =
          (-Complex.I) * ((k : ℂ) * (y : ℂ) ^ 2 * (dyFun g y * starRingEnd ℂ (dyFun g y))) by
            ring, hn]; push_cast; ring
      rw [h0]; exact hnegI_re _
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hdy_y.mul hconj_y)).congr_deriv ?_
    have halg : dyyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) +
          dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) *
            (2 * (y : ℂ) * g y + ((y : ℂ) ^ 2) * dyFun g y)) =
        dyyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) +
          2 * (dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * (y : ℂ) * g y)) +
          dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * dyFun g y) := by
      simp only [mul_add, map_add, map_mul, Complex.conj_ofNat]; ring
    rw [Complex.reCLM_apply, halg, Complex.add_re, Complex.add_re, hskew, add_zero]
    simp [dyFun_apply]; ring
  have hderiv_eq : deriv F = fun y : ℝ ↦
      (dyyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y)).re +
        2 * (dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * (y : ℂ) * g y)).re :=
    funext fun y ↦ (hF_deriv y).deriv
  have hiky_g : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) 2 D.measure :=
    (reg.memLp_y_g.const_mul (Complex.I * (k : ℂ))).ae_eq (ae_of_all _ fun y ↦ by ring)
  have hpF := integrable_mul_conj_of_memLp reg.memLp_dy (memLp_I_mul_y2 (k := k) reg)
  have hp1 := integrable_mul_conj_of_memLp reg.memLp_dyy (memLp_I_mul_y2 (k := k) reg)
  have hp2 := integrable_mul_conj_of_memLp reg.memLp_dy hiky_g
  have hint1 : Integrable (fun y : ℝ ↦ (dyyFun g y *
      starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y)).re) D.measure :=
    Complex.reCLM.integrable_comp hp1
  have hint2 : Integrable (fun y : ℝ ↦ 2 * (dyFun g y *
      starRingEnd ℂ (Complex.I * (k : ℂ) * (y : ℂ) * g y)).re) D.measure :=
    (Complex.reCLM.integrable_comp hp2).const_mul 2
  have hzero : ∫ y, deriv F y ∂D.measure = 0 := integral_deriv_eq_zero_of_bdry
    (fun y ↦ (hF_deriv y).differentiableAt) (Complex.reCLM.integrable_comp hpF)
    (hderiv_eq ▸ hint1.add hint2) fun y hy ↦ by simp [F, reg.bdry_zero y hy]
  have hre1 : (∫ y, (dyyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) *
      g y)).re ∂D.measure) = yInnerRe D (dyyFun g) (fun y ↦ Complex.I * (k : ℂ) *
      ((y : ℂ) ^ 2) * g y) := by
    rw [yInnerRe_apply, yInner_def]; exact Complex.reCLM.integral_comp_comm hp1
  have hre2 : (∫ y, (dyFun g y * starRingEnd ℂ (Complex.I * (k : ℂ) * (y : ℂ) * g y)).re
      ∂D.measure) = yInnerRe D (dyFun g) (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) := by
    rw [yInnerRe_apply, yInner_def]; exact Complex.reCLM.integral_comp_comm hp2
  simp_rw [hderiv_eq] at hzero
  rw [integral_add hint1 hint2, integral_const_mul, hre1, hre2] at hzero; linarith

private theorem yInnerRe_dyyFun_modeLap {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D (dyyFun g) (modeLap k g) = modeGradSq D k (dyFun g) := by
  have h2 : yInnerRe D (dyyFun g) (fun y ↦ (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y) =
      -(k : ℝ) ^ 2 * yNormSq D (dyFun g) := by
    rw [yInnerRe_const_mul_right, ← dyFun_dyFun g,
      yInnerRe_dyFun_left reg.diff_dy reg.diff_g reg.memLp_dy reg.memLp_g
        (dyFun_dyFun g ▸ reg.memLp_dyy) reg.memLp_dy (fun y hy ↦ Or.inr (reg.bdry_zero y hy)),
      yInnerRe_self_eq_yNormSq]; ring
  rw [modeLap_eq_sub, yInnerRe_sub_right reg.memLp_dyy reg.memLp_dyy (reg.memLp_g.const_mul _),
    yInnerRe_self_eq_yNormSq, h2, ← dyFun_dyFun g, modeGradSq_def]; ring

private theorem yInnerRe_I_mul_modeLap {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * g y) (modeLap k g) = 0 := by
  have hdy_ik : dyFun (fun y ↦ Complex.I * (k : ℂ) * g y) =
      fun y ↦ Complex.I * (k : ℂ) * dyFun g y := funext fun y ↦ by
    rw [dyFun_apply, dyFun_apply]; exact ((reg.diff_g y).hasDerivAt.const_mul _).deriv
  have h1 : yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * g y) (dyyFun g) = 0 := by
    rw [yInnerRe_comm, ← dyFun_dyFun g,
      yInnerRe_dyFun_left reg.diff_dy (fun y ↦ (reg.diff_g y).const_mul _) reg.memLp_dy
        (reg.memLp_g.const_mul _) (dyFun_dyFun g ▸ reg.memLp_dyy)
        (hdy_ik ▸ reg.memLp_dy.const_mul _) (fun y hy ↦ Or.inr (by simp [reg.bdry_zero y hy])),
      hdy_ik, show (fun y ↦ Complex.I * (k : ℂ) * dyFun g y) =
        fun y ↦ Complex.I * ((k : ℝ) : ℂ) * dyFun g y from funext fun y ↦ by push_cast; rfl,
      yInnerRe_mul_I_self D (fun _ ↦ (k : ℝ)) (dyFun g), neg_zero]
  have h2 : yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * g y)
      (fun y ↦ (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y) = 0 := by
    rw [yInnerRe_const_mul_right, show (fun y ↦ Complex.I * (k : ℂ) * g y) =
        fun y ↦ Complex.I * ((k : ℝ) : ℂ) * g y from funext fun y ↦ by push_cast; rfl,
      yInnerRe_I_mul_self D (fun _ ↦ (k : ℝ)) g, mul_zero]
  rw [modeLap_eq_sub, yInnerRe_sub_right (reg.memLp_g.const_mul _) reg.memLp_dyy
    (reg.memLp_g.const_mul _), h1, h2, sub_zero]

private theorem yInnerRe_dt_theta_split {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 D.measure) :
    yInnerRe D ψ (fun y ↦ deriv (fun τ ↦ θk τ y) t) =
      μ * yInnerRe D ψ (modeLap k (θk t)) -
        yInnerRe D ψ (fun y ↦ Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * θk t y) -
        yInnerRe D ψ (Nθ t) := by
  let reg := hmode.reg_θ t ht
  have hcongr : yInnerRe D ψ (fun y ↦ deriv (fun τ ↦ θk τ y) t) =
      yInnerRe D ψ (fun y ↦ (μ : ℂ) * modeLap k (θk t) y -
        Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * θk t y - Nθ t y) :=
    yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ by
      have heq := hmode.temp_mode_eq t ht y hy; linear_combination heq
  have hlap : MemLp (fun y ↦ (μ : ℂ) * modeLap k (θk t) y) 2 D.measure :=
    (memLp_modeLap reg).const_mul _
  have hiky2 := memLp_I_mul_y2 (k := k) reg
  have hdiff : MemLp (fun y ↦ (μ : ℂ) * modeLap k (θk t) y -
      Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * θk t y) 2 D.measure := hlap.sub hiky2
  rw [hcongr, yInnerRe_sub_right hψ hdiff (hmode.memLp_Nθ t ht),
    yInnerRe_sub_right hψ hlap hiky2, yInnerRe_const_mul_right]

/-! ### 2. Lemma 4.1 Single-Mode Temperature Energy Balances (`\eqref{4.2}`–`\eqref{4.5}`) -/

/-- Lemma 4.1 (`\eqref{4.2}`): `(1/2) d/dt ‖θ_k‖² + μ ‖∇_k θ_k‖² = -Re⟨θ_k, Nθ⟩`. -/
theorem modeThetaEnergy_eq_4_2 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * yNormSq D (θk s))
      (-μ * modeGradSq D k (θk t) - yInnerRe D (θk t) (Nθ t)) (Set.Ici 0) t := by
  refine ((hmode.time_θ.hasDerivWithinAt_yNormSq ht).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  let reg := hmode.reg_θ t ht
  rw [show (1 / 2 : ℝ) * (2 * yInnerRe D (θk t) (fun y ↦ deriv (fun τ ↦ θk τ y) t)) =
      yInnerRe D (θk t) (fun y ↦ deriv (fun τ ↦ θk τ y) t) by ring,
    yInnerRe_dt_theta_split hmode ht reg.memLp_g, yInnerRe_modeLap_self reg.diff_g reg.diff_dy
      reg.memLp_g reg.memLp_dy reg.memLp_dyy reg.bdry_zero,
    show (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * θk t y) =
      fun y : ℝ ↦ Complex.I * (((k : ℝ) * y ^ 2 : ℝ) : ℂ) * θk t y from
        funext fun y ↦ by push_cast; ring,
    yInnerRe_mul_I_self]; ring

/-- Lemma 4.1 (`\eqref{4.3}`):
`(1/2) d/dt ‖∂_y θ_k‖² + μ ‖∂_y ∇_k θ_k‖² + 2 Re⟨∂_y θ_k, iky θ_k⟩ = -Re⟨∂_y θ_k, ∂_y Nθ⟩`. -/
theorem modeThetaEnergy_eq_4_3 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * yNormSq D (dyFun (θk s)))
      (-μ * modeGradSq D k (dyFun (θk t)) -
        2 * yInnerRe D (dyFun (θk t)) (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk t y) -
        yInnerRe D (dyFun (θk t)) (dyFun (Nθ t))) (Set.Ici 0) t := by
  refine ((hmode.time_dy_θ.hasDerivWithinAt_yNormSq ht).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  let reg := hmode.reg_θ t ht; let dt_θ : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ θk τ y) t
  have hdt_dy : (fun y ↦ deriv (fun τ ↦ dyFun (θk τ) y) t) = dyFun dt_θ :=
    funext fun y ↦ hmode.dt_dy_θ t ht y
  have hibp_dt : yInnerRe D (dyFun (θk t)) (dyFun dt_θ) = -yInnerRe D (dyyFun (θk t)) dt_θ := by
    have h0 := yInnerRe_dyFun_left reg.diff_dy (hmode.diff_dt_θ t ht) reg.memLp_dy
      (hmode.time_θ.memLp_dt t ht) (dyFun_dyFun (θk t) ▸ reg.memLp_dyy)
      (hdt_dy ▸ hmode.time_dy_θ.memLp_dt t ht) fun y hy ↦ Or.inr (hmode.bdry_dt_θ t ht y hy)
    rw [dyFun_dyFun] at h0; linarith
  have hibp_N : yInnerRe D (dyyFun (θk t)) (Nθ t) = -yInnerRe D (dyFun (θk t)) (dyFun (Nθ t)) := by
    rw [← dyFun_dyFun (θk t)]
    exact yInnerRe_dyFun_left reg.diff_dy (hmode.diff_Nθ t ht) reg.memLp_dy
      (hmode.memLp_Nθ t ht) (dyFun_dyFun (θk t) ▸ reg.memLp_dyy) (hmode.memLp_dy_Nθ t ht)
      fun y hy ↦ Or.inr (hmode.bdry_Nθ t ht y hy)
  rw [show (1 / 2 : ℝ) * (2 * yInnerRe D (dyFun (θk t))
        (fun y ↦ deriv (fun τ ↦ dyFun (θk τ) y) t)) =
      yInnerRe D (dyFun (θk t)) (fun y ↦ deriv (fun τ ↦ dyFun (θk τ) y) t) by ring,
    hdt_dy, hibp_dt, yInnerRe_dt_theta_split hmode ht reg.memLp_dyy,
    yInnerRe_dyyFun_modeLap reg, yInnerRe_dyyFun_I_mul_y_sq reg, hibp_N]; ring

/-- Lemma 4.1 (`\eqref{4.4}`):
`d/dt Re⟨iky θ_k, ∂_y θ_k⟩ + 2|k|² ‖y θ_k‖²`
`= -2μ Re⟨iky ∂_y θ_k, Δ_k θ_k⟩ + 2 Re⟨iky ∂_y θ_k, Nθ⟩ + Re⟨ik θ_k, Nθ⟩`. -/
theorem modeThetaEnergy_eq_4_4 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk s y) (dyFun (θk s)))
      (-2 * (k : ℝ) ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * θk t y) -
        2 * μ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y)
          (modeLap k (θk t)) +
        2 * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) (Nθ t) +
        yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * θk t y) (Nθ t)) (Set.Ici 0) t := by
  have htime_iky : TimeDiffL2 D (fun s y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk s y) := by
    simpa only [mul_assoc] using timeDiffL2_const_mul (Complex.I * (k : ℂ)) hmode.time_y_θ
  refine (htime_iky.hasDerivWithinAt_yInnerRe hmode.time_dy_θ ht).congr_deriv ?_
  let reg := hmode.reg_θ t ht; let dt_θ : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ θk τ y) t
  have hdt_iky : (fun y : ℝ ↦ deriv (fun τ ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk τ y) t) =
      fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dt_θ y := funext fun y ↦ by
    simpa only [dt_θ, mul_assoc] using ((hmode.time_θ.diffAt_t t ht y).hasDerivAt.const_mul
      (Complex.I * (k : ℂ) * (y : ℂ))).deriv
  have hdt_dy : (fun y ↦ deriv (fun τ ↦ dyFun (θk τ) y) t) = dyFun dt_θ :=
    funext fun y ↦ hmode.dt_dy_θ t ht y
  have hterm1 : yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dt_θ y) (dyFun (θk t)) =
      -yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) dt_θ := by
    rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def, ← Complex.neg_re,
      ← integral_neg]; congr 2; ext y
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]; ring
  let F_left : ℝ → ℂ := fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk t y
  have hF_deriv : ∀ y : ℝ, HasDerivAt F_left
      (Complex.I * (k : ℂ) * θk t y + Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) y := by
    intro y
    have hy : HasDerivAt (⇑Complex.ofRealCLM) 1 y := by
      simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)
    refine (((hy.mul (reg.diff_g y).hasDerivAt).const_mul (Complex.I * (k : ℂ)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp only [Pi.mul_apply, Complex.ofRealCLM_apply]; ring)).congr_deriv ?_
    rw [one_mul, Complex.ofRealCLM_apply, dyFun_apply]; ring
  have hF_dy : dyFun F_left = fun y ↦
      Complex.I * (k : ℂ) * θk t y + Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y :=
    funext fun y ↦ by rw [dyFun_apply]; exact (hF_deriv y).deriv
  have hF_lp : MemLp F_left 2 D.measure :=
    (reg.memLp_y_g.const_mul (Complex.I * (k : ℂ))).ae_eq
      (ae_of_all _ fun y ↦ by dsimp [F_left]; ring)
  have hik_lp := reg.memLp_g.const_mul (Complex.I * (k : ℂ))
  have hiky_dy_lp : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) 2
      D.measure :=
    (reg.memLp_y_dy.const_mul (Complex.I * (k : ℂ))).ae_eq (ae_of_all _ fun y ↦ by ring)
  have hterm2 : yInnerRe D F_left (dyFun dt_θ) = -yInnerRe D (fun y ↦ Complex.I * (k : ℂ) *
      θk t y + Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) dt_θ := by
    have h0 := yInnerRe_dyFun_left (fun y ↦ (hF_deriv y).differentiableAt) (hmode.diff_dt_θ t ht)
      hF_lp (hmode.time_θ.memLp_dt t ht) (hF_dy ▸ hik_lp.add hiky_dy_lp)
      (hdt_dy ▸ hmode.time_dy_θ.memLp_dt t ht) fun y hy ↦ Or.inr (hmode.bdry_dt_θ t ht y hy)
    rw [← hF_dy]; linarith
  have h2iky_dy_lp : MemLp (fun y : ℝ ↦ 2 * Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) 2
      D.measure := (hiky_dy_lp.const_mul (2 : ℂ)).ae_eq (ae_of_all _ fun y ↦ by ring)
  have hleft_lp : MemLp (fun y : ℝ ↦ 2 * Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y +
      Complex.I * (k : ℂ) * θk t y) 2 D.measure := h2iky_dy_lp.add hik_lp
  have h2_rew : (fun y : ℝ ↦ 2 * Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) =
      fun y : ℝ ↦ ((2 : ℝ) : ℂ) * (Complex.I * (k : ℂ) * (y : ℂ) * dyFun (θk t) y) :=
    funext fun y ↦ by push_cast; ring
  have hcomb : yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dt_θ y) (dyFun (θk t)) +
      yInnerRe D F_left (dyFun dt_θ) = -yInnerRe D (fun y ↦ 2 * Complex.I * (k : ℂ) * (y : ℂ) *
        dyFun (θk t) y + Complex.I * (k : ℂ) * θk t y) dt_θ := by
    rw [hterm1, hterm2, yInnerRe_add_left hik_lp hiky_dy_lp (hmode.time_θ.memLp_dt t ht),
      yInnerRe_add_left h2iky_dy_lp hik_lp (hmode.time_θ.memLp_dt t ht), h2_rew,
      yInnerRe_const_mul_left]; ring
  rw [hdt_iky, hdt_dy]; change yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dt_θ y)
    (dyFun (θk t)) + yInnerRe D F_left (dyFun dt_θ) = _
  rw [hcomb, yInnerRe_dt_theta_split hmode ht hleft_lp, yInnerRe_add_left h2iky_dy_lp hik_lp
      (memLp_modeLap reg), yInnerRe_I_mul_modeLap reg, add_zero, yInnerRe_add_left h2iky_dy_lp
      hik_lp (hmode.memLp_Nθ t ht)]
  simp_rw [h2_rew, yInnerRe_const_mul_left]; rw [yInnerRe_shear_commutator reg]; ring

/-- Lemma 4.1 (`\eqref{4.5}`):
`(1/2) d/dt ‖y θ_k‖² + μ ‖y ∇_k θ_k‖² = μ ‖θ_k‖² - Re⟨y² θ_k, Nθ⟩`. -/
theorem modeThetaEnergy_eq_4_5 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θk s y))
      (μ * yNormSq D (θk t) - μ * weightedModeGradSq D k (θk t) -
        yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * θk t y) (Nθ t)) (Set.Ici 0) t := by
  refine ((hmode.time_y_θ.hasDerivWithinAt_yNormSq ht).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  let reg := hmode.reg_θ t ht; let dt_θ : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ θk τ y) t
  have hdt_y : (fun y : ℝ ↦ deriv (fun τ ↦ (y : ℂ) * θk τ y) t) = fun y : ℝ ↦ (y : ℂ) * dt_θ y :=
    funext fun y ↦ ((hmode.time_θ.diffAt_t t ht y).hasDerivAt.const_mul (y : ℂ)).deriv
  have hy_shift : yInnerRe D (fun y ↦ (y : ℂ) * θk t y) (fun y ↦ (y : ℂ) * dt_θ y) =
      yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * θk t y) dt_θ := by
    rw [yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp; rw [map_mul, Complex.conj_ofReal]; ring)
  rw [show (1 / 2 : ℝ) * (2 * yInnerRe D (fun y ↦ (y : ℂ) * θk t y)
        (fun y ↦ deriv (fun τ ↦ (y : ℂ) * θk τ y) t)) = yInnerRe D (fun y ↦ (y : ℂ) * θk t y)
        (fun y ↦ deriv (fun τ ↦ (y : ℂ) * θk τ y) t) by ring, hdt_y, hy_shift,
    yInnerRe_dt_theta_split hmode ht reg.memLp_y2_g, yInnerRe_y_sq_mul_modeLap reg,
    show (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * θk t y) = fun y : ℝ ↦
      Complex.I * ((k : ℝ) : ℂ) * (((y : ℂ) ^ 2) * θk t y) from funext fun y ↦ by
        push_cast; ring,
    yInnerRe_mul_I_self]; ring

/-! ### 3. Mode Convective Forcing Terms and Linear Inequality (`\eqref{4.6}`–`\eqref{4.9}`) -/

/-- First nonlinear forcing term `-Re⟨θ_k, Nθ⟩` in `\eqref{4.10}`. -/
noncomputable def modeThetaConvectiveTerm1 (D : VerticalDomain) (θk Nθ : ℝ → ℂ) : ℝ :=
  -yInnerRe D θk Nθ

theorem modeThetaConvectiveTerm1_def (D : VerticalDomain) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm1 D θk Nθ = -yInnerRe D θk Nθ := by rfl

/-- Term 2 `-2^{-7} μ^{1/2} |k|^{-1/2} Re⟨∂_y θ_k, ∂_y Nθ⟩` in `\eqref{4.10}`. -/
noncomputable def modeThetaConvectiveTerm2 (D : VerticalDomain) (μ : ℝ) (k : ℤ)
    (θk Nθ : ℝ → ℂ) : ℝ :=
  -(2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
    yInnerRe D (dyFun θk) (dyFun Nθ)

theorem modeThetaConvectiveTerm2_def (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm2 D μ k θk Nθ = -(2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) *
      |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D (dyFun θk) (dyFun Nθ) := by rfl

/-- Third nonlinear forcing term `2^{-10} |k|⁻¹ Re⟨iky ∂_y θ_k, Nθ⟩` in `\eqref{4.10}`. -/
noncomputable def modeThetaConvectiveTerm3 (D : VerticalDomain) (k : ℤ) (θk Nθ : ℝ → ℂ) : ℝ :=
  (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
    yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun θk y) Nθ

theorem modeThetaConvectiveTerm3_def (D : VerticalDomain) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm3 D k θk Nθ = (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
      yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun θk y) Nθ := by rfl

/-- Fourth nonlinear forcing term `2^{-11} |k|⁻¹ Re⟨ik θ_k, Nθ⟩` in `\eqref{4.10}`. -/
noncomputable def modeThetaConvectiveTerm4 (D : VerticalDomain) (k : ℤ) (θk Nθ : ℝ → ℂ) : ℝ :=
  (2 : ℝ) ^ (-11 : ℤ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * θk y) Nθ

theorem modeThetaConvectiveTerm4_def (D : VerticalDomain) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm4 D k θk Nθ = (2 : ℝ) ^ (-11 : ℤ) * |(k : ℝ)|⁻¹ *
      yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * θk y) Nθ := by rfl

/-- Fifth nonlinear forcing term `-2^{-9} μ^{-1/2} |k|^{1/2} Re⟨y² θ_k, Nθ⟩` in `\eqref{4.10}`. -/
noncomputable def modeThetaConvectiveTerm5 (D : VerticalDomain) (μ : ℝ) (k : ℤ)
    (θk Nθ : ℝ → ℂ) : ℝ :=
  -(2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
    yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * θk y) Nθ

theorem modeThetaConvectiveTerm5_def (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveTerm5 D μ k θk Nθ = -(2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) *
      |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * θk y) Nθ := by rfl

/-- Sum of the five nonlinear forcing terms on the `k`-mode temperature balance (`\eqref{4.10}`). -/
noncomputable def modeThetaConvectiveRhs (D : VerticalDomain) (μ : ℝ) (k : ℤ)
    (θk Nθ : ℝ → ℂ) : ℝ :=
  modeThetaConvectiveTerm1 D θk Nθ + modeThetaConvectiveTerm2 D μ k θk Nθ +
    modeThetaConvectiveTerm3 D k θk Nθ + modeThetaConvectiveTerm4 D k θk Nθ +
    modeThetaConvectiveTerm5 D μ k θk Nθ

theorem modeThetaConvectiveRhs_def (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaConvectiveRhs D μ k θk Nθ = modeThetaConvectiveTerm1 D θk Nθ +
      modeThetaConvectiveTerm2 D μ k θk Nθ + modeThetaConvectiveTerm3 D k θk Nθ +
      modeThetaConvectiveTerm4 D k θk Nθ + modeThetaConvectiveTerm5 D μ k θk Nθ := by rfl

/-- Exact time derivative of `modeThetaEnergy D μ k (θk t)` given by Lemma 4.1. -/
noncomputable def modeThetaEnergyDeriv (D : VerticalDomain) (μ : ℝ) (k : ℤ)
    (θk Nθ : ℝ → ℂ) : ℝ :=
  (-μ * modeGradSq D k θk - yInnerRe D θk Nθ) + (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) *
    |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * (-μ * modeGradSq D k (dyFun θk) - 2 * yInnerRe D (dyFun θk)
      (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk y) - yInnerRe D (dyFun θk) (dyFun Nθ)) +
    (2 : ℝ) ^ (-11 : ℤ) * |(k : ℝ)|⁻¹ * (-2 * (k : ℝ) ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * θk y) -
      2 * μ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun θk y) (modeLap k θk) +
      2 * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun θk y) Nθ + yInnerRe D
        (fun y ↦ Complex.I * (k : ℂ) * θk y) Nθ) + (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) *
      |(k : ℝ)| ^ (1 / 2 : ℝ) * (μ * yNormSq D θk - μ * weightedModeGradSq D k θk - yInnerRe D
        (fun y ↦ ((y : ℂ) ^ 2) * θk y) Nθ)

theorem modeThetaEnergyDeriv_def (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk Nθ : ℝ → ℂ) :
    modeThetaEnergyDeriv D μ k θk Nθ = (-μ * modeGradSq D k θk - yInnerRe D θk Nθ) +
      (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        (-μ * modeGradSq D k (dyFun θk) - 2 * yInnerRe D (dyFun θk) (fun y ↦ Complex.I * (k : ℂ) *
          (y : ℂ) * θk y) - yInnerRe D (dyFun θk) (dyFun Nθ)) + (2 : ℝ) ^ (-11 : ℤ) *
        |(k : ℝ)|⁻¹ * (-2 * (k : ℝ) ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * θk y) - 2 * μ *
          yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun θk y) (modeLap k θk) +
          2 * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun θk y) Nθ + yInnerRe D
            (fun y ↦ Complex.I * (k : ℂ) * θk y) Nθ) + (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) *
        |(k : ℝ)| ^ (1 / 2 : ℝ) * (μ * yNormSq D θk - μ * weightedModeGradSq D k θk - yInnerRe D
          (fun y ↦ ((y : ℂ) ^ 2) * θk y) Nθ) := by rfl

private theorem modeThetaEnergy_hasDerivWithinAt {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ modeThetaEnergy D μ k (θk s))
      (modeThetaEnergyDeriv D μ k (θk t) (Nθ t)) (Set.Ici 0) t := by
  have hd1 := modeThetaEnergy_eq_4_2 hmode ht
  have hd2 := (modeThetaEnergy_eq_4_3 hmode ht).const_mul
    ((2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)))
  have hd3 := (modeThetaEnergy_eq_4_4 hmode ht).const_mul ((2 : ℝ) ^ (-11 : ℤ) * |(k : ℝ)|⁻¹)
  have hd4 := (modeThetaEnergy_eq_4_5 hmode ht).const_mul
    ((2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ))
  exact ((((hd1.add hd2).add hd3 |>.add hd4).congr
    (fun s _ ↦ by dsimp only [Pi.add_apply]; rw [modeThetaEnergy_def]; ring)
    (by dsimp only [Pi.add_apply]; rw [modeThetaEnergy_def]; ring)).congr_deriv
      (by rw [modeThetaEnergyDeriv_def]))

private theorem sqrt_mul_sq_yNorm {D : VerticalDomain} {c : ℝ} (hc : 0 ≤ c) (g : ℝ → ℂ) :
    (c ^ (1 / 2 : ℝ) * yNorm D g) ^ 2 = c * yNormSq D g := by
  rw [mul_pow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hc, sq_yNorm]; norm_num

private theorem rpow_mul_rpow_sqrt_sq {a b p q x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (a ^ p * b ^ q * Real.sqrt x) ^ 2 = a ^ (p * 2) * b ^ (q * 2) * x := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul ha,
    ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hb, Real.sq_sqrt hx]

private theorem linear_bound_4_7 {D : VerticalDomain} {μ : ℝ} {k : ℤ} {g : ℝ → ℂ}
    (hμ : 0 ≤ μ) (reg : ModeProfileRegular D g) :
    ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-12 : ℤ)) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D g ≤ (1 / 4 : ℝ) * μ * yNormSq D (dyFun g) +
      (2 : ℝ) ^ (-11 : ℤ) * |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * g y) := by
  have hibp := yInnerRe_y_mul_dyFun reg.diff_g reg.memLp_g reg.memLp_y_g reg.memLp_dy reg.bdry_zero
  have hsq : yNormSq D g ≤ 2 * yNorm D (dyFun g) * yNorm D (fun y ↦ (y : ℂ) * g y) := by
    linarith [(neg_le_abs _).trans (abs_yInnerRe_le_yNorm_mul_yNorm reg.memLp_y_g reg.memLp_dy)]
  let a := μ ^ (1 / 2 : ℝ) * yNorm D (dyFun g)
  let b := |(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D (fun y ↦ (y : ℂ) * g y)
  have h1 : ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-12 : ℤ)) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D g ≤ 2 * ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-12 : ℤ)) * (a * b) :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [a, b]; ring)
  have h2 : 2 * ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-12 : ℤ)) * (a * b) ≤
      (1 / 4 : ℝ) * a ^ 2 + (2 : ℝ) ^ (-11 : ℤ) * b ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * a - 9 * (2 : ℝ) ^ (-11 : ℤ) * b), sq_nonneg b]
  rw [sqrt_mul_sq_yNorm hμ, sqrt_mul_sq_yNorm (abs_nonneg _)] at h2
  exact h1.trans (h2.trans_eq (by ring))

private theorem linear_bound_4_8 {D : VerticalDomain} {μ : ℝ} {k : ℤ} {g : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (reg : ModeProfileRegular D g) :
    -(2 : ℝ) ^ (-6 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) (dyFun g) ≤
      (1 / 4 : ℝ) * μ * modeGradSq D k g +
        (2 : ℝ) ^ (-12 : ℤ) * |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * g y) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hnorm : yNorm D (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) =
      |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y) := by
    rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def, show (fun y : ℝ ↦
        ‖Complex.I * (k : ℂ) * (y : ℂ) * g y‖ ^ 2) = fun y : ℝ ↦ |(k : ℝ)| ^ 2 * ‖(y : ℂ) *
        g y‖ ^ 2 from funext fun y ↦ by rw [show Complex.I * (k : ℂ) * (y : ℂ) * g y =
          (Complex.I * (k : ℂ)) * ((y : ℂ) * g y) by ring, norm_mul, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_intCast, mul_pow],
      integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have hcs := hnorm ▸ abs_yInnerRe_le_yNorm_mul_yNorm
    ((reg.memLp_y_g.const_mul (Complex.I * (k : ℂ))).ae_eq (ae_of_all _ fun y ↦ by ring))
    reg.memLp_dy
  let a := μ ^ (1 / 2 : ℝ) * yNorm D (dyFun g)
  let b := |(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D (fun y ↦ (y : ℂ) * g y)
  have hkr : |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| = |(k : ℝ)| ^ (1 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one |(k : ℝ)|]; rw [← Real.rpow_add hk_pos]; norm_num
  have h1 : -(2 : ℝ) ^ (-6 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) (dyFun g) ≤
      (2 : ℝ) ^ (-6 : ℤ) * (a * b) := by
    have hm := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hcs)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-6 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)))
    refine (le_of_eq (by ring)).trans (hm.trans_eq ?_); dsimp [a, b]; rw [← hkr]; ring
  have h2 : (2 : ℝ) ^ (-6 : ℤ) * (a * b) ≤ (1 / 4 : ℝ) * a ^ 2 + (2 : ℝ) ^ (-12 : ℤ) * b ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * a - (2 : ℝ) ^ (-6 : ℤ) * b)]
  have h3 : (1 / 4 : ℝ) * μ * yNormSq D (dyFun g) ≤ (1 / 4 : ℝ) * μ * modeGradSq D k g := by
    rw [modeGradSq_def]; exact mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg le_rfl (by positivity [yNormSq_nonneg D g])) (by positivity)
  rw [sqrt_mul_sq_yNorm hμ.le, sqrt_mul_sq_yNorm hk_pos.le] at h2; linarith

private theorem linear_bound_4_9 {D : VerticalDomain} {μ : ℝ} {k : ℤ} {g : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (reg : ModeProfileRegular D g) :
    -(2 : ℝ) ^ (-10 : ℤ) * μ * |(k : ℝ)|⁻¹ *
        yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun g y) (modeLap k g) ≤
      (2 : ℝ) ^ (-9 : ℤ) * μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          modeGradSq D k (dyFun g) + (2 : ℝ) ^ (-11 : ℤ) * μ ^ (1 / 2 : ℝ) *
        |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k g := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hcs := abs_yInnerRe_modeLap_I_mul_y_dyFun_le (k := k) reg
  rw [yInnerRe_comm] at hcs
  let a := μ ^ (3 / 4 : ℝ) * |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * Real.sqrt (modeGradSq D k (dyFun g))
  let b := μ ^ (1 / 4 : ℝ) * |(k : ℝ)| ^ (1 / 4 : ℝ) * Real.sqrt (weightedModeGradSq D k g)
  have ha2 : a ^ 2 = μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun g) := by
    dsimp [a]; rw [rpow_mul_rpow_sqrt_sq hμ.le hk_pos.le (modeGradSq_nonneg _ _ _)]; norm_num
  have hb2 : b ^ 2 = μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k g := by
    dsimp [b]; rw [rpow_mul_rpow_sqrt_sq hμ.le hk_pos.le (weightedModeGradSq_nonneg _ _ _)]
    norm_num
  have hab : a * b = μ * Real.sqrt (modeGradSq D k (dyFun g)) *
      Real.sqrt (weightedModeGradSq D k g) := by
    have hμ1 : μ ^ (3 / 4 : ℝ) * μ ^ (1 / 4 : ℝ) = μ := by rw [← Real.rpow_add hμ]; norm_num
    have hk1 : |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp [a, b]; rw [show μ ^ (3 / 4 : ℝ) * |(k : ℝ)| ^ (-(1 / 4 : ℝ)) *
      Real.sqrt (modeGradSq D k (dyFun g)) * (μ ^ (1 / 4 : ℝ) * |(k : ℝ)| ^ (1 / 4 : ℝ) *
      Real.sqrt (weightedModeGradSq D k g)) = (μ ^ (3 / 4 : ℝ) * μ ^ (1 / 4 : ℝ)) *
      (|(k : ℝ)| ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (1 / 4 : ℝ)) *
      Real.sqrt (modeGradSq D k (dyFun g)) * Real.sqrt (weightedModeGradSq D k g) by ring,
      hμ1, hk1, mul_one]
  have h1 : -(2 : ℝ) ^ (-10 : ℤ) * μ * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) *
      (y : ℂ) * dyFun g y) (modeLap k g) ≤ (2 : ℝ) ^ (-10 : ℤ) * (a * b) := by
    have hm := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hcs)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-10 : ℤ) * μ * |(k : ℝ)|⁻¹)
    refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
    rw [hab, show (2 : ℝ) ^ (-10 : ℤ) * μ * |(k : ℝ)|⁻¹ * (|(k : ℝ)| *
      Real.sqrt (modeGradSq D k (dyFun g)) * Real.sqrt (weightedModeGradSq D k g)) =
      (2 : ℝ) ^ (-10 : ℤ) * (|(k : ℝ)|⁻¹ * |(k : ℝ)|) * (μ * Real.sqrt (modeGradSq D k (dyFun g)) *
      Real.sqrt (weightedModeGradSq D k g)) by ring, inv_mul_cancel₀ hk_pos.ne', mul_one]
  have h2 : (2 : ℝ) ^ (-10 : ℤ) * (a * b) ≤ (2 : ℝ) ^ (-9 : ℤ) * a ^ 2 +
      (2 : ℝ) ^ (-11 : ℤ) * b ^ 2 := by
    have hp : (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 ∧ (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 ∧
        (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 := by norm_num
    rw [hp.1, hp.2.1, hp.2.2]
    nlinarith [sq_nonneg ((1 / 32 : ℝ) * a - (1 / 64 : ℝ) * b), sq_nonneg a, sq_nonneg b]
  rw [ha2, hb2] at h2; exact h1.trans (h2.trans_eq (by ring))

private theorem modeThetaEnergyDeriv_linear_le {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    modeThetaEnergyDeriv D μ k (θk t) (Nθ t) +
        (2 : ℝ) ^ (-12 : ℤ) * modeThetaDissipation D μ k (θk t) ≤
      modeThetaConvectiveRhs D μ k (θk t) (Nθ t) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmode.hk)
  have hμ32 : μ ^ (1 / 2 : ℝ) * μ = μ ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one μ]; rw [← Real.rpow_add hμ]; norm_num
  have hμ12 : μ ^ (-(1 / 2 : ℝ)) * μ = μ ^ (1 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one μ]; rw [← Real.rpow_add hμ]; norm_num
  have hkk : |(k : ℝ)|⁻¹ * (k : ℝ) ^ 2 = |(k : ℝ)| := by
    rw [← sq_abs (k : ℝ)]; field_simp [hk_pos.ne']
  have reg := hmode.reg_θ t ht
  have hb47 := linear_bound_4_7 (k := k) hμ.le reg
  have hb48 := linear_bound_4_8 hμ hmode.hk reg
  have hb49 := linear_bound_4_9 hμ hmode.hk reg
  have h1 : (1 / 4 : ℝ) * μ * yNormSq D (dyFun (θk t)) ≤
      (1 / 4 : ℝ) * μ * modeGradSq D k (θk t) := by
    rw [modeGradSq_def]; exact mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg le_rfl (by positivity [yNormSq_nonneg D (θk t)])) (by positivity)
  have hnn : 0 ≤ μ * modeGradSq D k (θk t) ∧ 0 ≤ μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      modeGradSq D k (dyFun (θk t)) ∧ 0 ≤ μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      weightedModeGradSq D k (θk t) := ⟨mul_nonneg hμ.le (modeGradSq_nonneg D k _),
    mul_nonneg (by positivity) (modeGradSq_nonneg D k _),
    mul_nonneg (by positivity) (weightedModeGradSq_nonneg D k _)⟩
  have hpow : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 ∧ (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 ∧
      (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 ∧ (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 ∧
      (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 ∧ (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
  rcases hpow with ⟨h6, h7, h9, h10, h11, h12⟩
  rw [h9, h12, h11] at hb47; rw [h6, h12] at hb48; rw [h10, h9, h11] at hb49
  rw [modeThetaEnergyDeriv_def, modeThetaDissipation_def, modeThetaConvectiveRhs_def,
    modeThetaConvectiveTerm1_def, modeThetaConvectiveTerm2_def, modeThetaConvectiveTerm3_def,
    modeThetaConvectiveTerm4_def, modeThetaConvectiveTerm5_def, yInnerRe_comm D (dyFun (θk t))
      (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk t y), h7, h9, h10, h11, h12]
  simp only [mul_add, mul_sub]
  rw [show (1 / 128 : ℝ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * (-μ * modeGradSq D k
        (dyFun (θk t))) = -(1 / 128 : ℝ) * (μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        modeGradSq D k (dyFun (θk t))) by rw [← hμ32]; ring,
    show (1 / 2048 : ℝ) * |(k : ℝ)|⁻¹ * (-2 * (k : ℝ) ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * θk t y)) =
        -(1 / 1024 : ℝ) * (|(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * θk t y)) by
      linear_combination (-(1 / 1024 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θk t y)) * hkk,
    show (1 / 512 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * (μ * yNormSq D (θk t)) =
        (1 / 512 : ℝ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (θk t) by
      rw [← hμ12]; ring,
    show (1 / 512 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * (μ *
        weightedModeGradSq D k (θk t)) = (1 / 512 : ℝ) * (μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ)
        * weightedModeGradSq D k (θk t)) by rw [← hμ12]; ring]
  linarith

/-- Pointwise linear mode energy inequality (`\eqref{4.6}`–`\eqref{4.9}`):
`d/dt E_θ[θ_k] + 2^{-12} D_θ[θ_k] ≤ T₁ + T₂ + T₃ + T₄ + T₅`. -/
theorem modeThetaEnergy_linear_le {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ}
    (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ) (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ dθ : ℝ,
      HasDerivWithinAt (fun s ↦ modeThetaEnergy D μ k (θk s)) dθ (Set.Ici 0) t ∧
      dθ + (2 : ℝ) ^ (-12 : ℤ) * modeThetaDissipation D μ k (θk t) ≤
        modeThetaConvectiveRhs D μ k (θk t) (Nθ t) :=
  ⟨modeThetaEnergyDeriv D μ k (θk t) (Nθ t), modeThetaEnergy_hasDerivWithinAt hmode ht,
    modeThetaEnergyDeriv_linear_le hmode hμ ht⟩

/-! ### 4. Time-Weighted Summation (`\eqref{4.10}` and `\eqref{4.45}`) -/

/-- Time derivative of the exponentially weighted nonzero-mode temperature energy
`nonzeroThetaEnergy` on `[0, ∞)`, equating `hsol.hasDerivAt_unweighted_thetaEnergy` to the
Lemma 4.1 modewise derivatives. -/
theorem hasDerivWithinAt_nonzeroThetaEnergy {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      modeThetaEnergyDeriv D μ k.1 (xMode (θ t) k.1)
        (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) ∧
      HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s)))
        (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)) +
          Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
            ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
              modeThetaEnergyDeriv D μ k.1 (xMode (θ t) k.1)
                (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) (Set.Ici 0) t := by
  obtain ⟨dθ, hdθ_k, hdθ_sum, hdθ_tsum⟩ := hsol.hasDerivAt_unweighted_thetaEnergy t ht
  have huniq : ∀ k : ℤ, k ≠ 0 → dθ k = modeThetaEnergyDeriv D μ k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k) := fun k hk ↦
    ((hdθ_k k hk).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)).symm.trans
      ((modeThetaEnergy_hasDerivWithinAt (hsol.isSingleModeEvolution hk) ht).derivWithin
        (uniqueDiffOn_Ici (0 : ℝ) t ht))
  rw [show (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * dθ k.1) = fun k ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergyDeriv D μ k.1 (xMode (θ t) k.1)
        (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) from
      funext fun k ↦ by rw [huniq k.1 k.2]] at hdθ_sum hdθ_tsum
  refine ⟨hdθ_sum, ?_⟩
  let α := 2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ)
  have hexp : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t :=
    (((hasDerivAt_id t).const_mul α).congr_deriv (mul_one _)).exp
  refine (((hexp.mul hdθ_tsum).hasDerivWithinAt (s := Set.Ici 0)).congr
    (fun s _ ↦ by dsimp only [α, Pi.mul_apply]; rw [nonzeroThetaEnergy_def])
    (by dsimp only [α, Pi.mul_apply]; rw [nonzeroThetaEnergy_def])).congr_deriv ?_
  dsimp only [α]; rw [nonzeroThetaEnergy_def]; ring

/-- Time-weighted nonzero-mode temperature linear balance (`\eqref{4.10}` + `\eqref{4.45}`)
assuming summability of the combined modewise right-hand side `modeThetaConvectiveRhs`. -/
theorem nonzeroThetaEnergy_linear_balance_of_rhs {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) {t : ℝ} (ht : 0 ≤ t)
    (hsum_rhs : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      modeThetaConvectiveRhs D μ k.1 (xMode (θ t) k.1)
        (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) :
    ∃ S_θ : ℝ,
      HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s))) S_θ (Set.Ici 0) t ∧
      S_θ + (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) ≤
        Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
          ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeThetaConvectiveRhs D μ k.1 (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) := by
  obtain ⟨hd_sum, hderiv⟩ := hasDerivWithinAt_nonzeroThetaEnergy (δ₀ := δ₀) hsol ht
  refine ⟨_, hderiv, ?_⟩
  have hD_sum := hsol.summable_modeThetaDissipation t ht
  have hpt : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergyDeriv D μ k.1
      (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) + (2 : ℝ) ^ (-12 : ℤ) *
      (|(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1)) ≤
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveRhs D μ k.1 (xMode (θ t) k.1)
        (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) := fun k ↦ by
    linarith [mul_le_mul_of_nonneg_left
      (modeThetaEnergyDeriv_linear_le (hsol.isSingleModeEvolution k.2) hμ ht)
      (by positivity : 0 ≤ |(k.1 : ℝ)| ^ (2 * m))]
  have hts : (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergyDeriv D μ k.1
        (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) + (2 : ℝ) ^ (-12 : ℤ) *
      (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1
        (xMode (θ t) k.1)) ≤ ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
      modeThetaConvectiveRhs D μ k.1 (xMode (θ t) k.1)
        (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) := by
    have hmono := (hd_sum.add (hD_sum.mul_left ((2 : ℝ) ^ (-12 : ℤ)))).tsum_mono hsum_rhs hpt
    rwa [Summable.tsum_add hd_sum (hD_sum.mul_left _), tsum_mul_left] at hmono
  have hexp := mul_le_mul_of_nonneg_left hts
    (Real.exp_pos (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)).le
  rw [mul_add, mul_left_comm (Real.exp _), ← nonzeroThetaDissipation_def] at hexp
  have h445 := two_mul_delta_kappa_mul_nonzeroThetaEnergy_le (ν := ν) (μ := μ) (m := m)
    (δ₀ := δ₀) (t := t) hν hμ hδ_le (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht)
    hD_sum
  have hD_nn := nonzeroThetaDissipation_nonneg (D := D) (ν := ν) (m := m) (δ₀ := δ₀) (t := t)
    hμ.le (xMode (θ t))
  have hpow : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 ∧ (2 : ℝ) ^ (-14 : ℤ) = 1 / 16384 := by norm_num
  rw [hpow.2] at h445 ⊢; rw [hpow.1] at hexp; linarith

/-- Time-weighted nonzero-mode temperature linear balance (`\eqref{4.10}` + `\eqref{4.45}`)
assuming summability of each of the five forcing series individually. -/
theorem nonzeroThetaEnergy_linear_balance {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) {t : ℝ} (ht : 0 ≤ t)
    (hsum₁ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      modeThetaConvectiveTerm1 D (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₂ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm2
      D μ k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₃ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm3
      D k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₄ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm4
      D k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₅ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm5
      D μ k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) :
    ∃ S_θ : ℝ,
      HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s))) S_θ (Set.Ici 0) t ∧
      S_θ + (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) ≤
        Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
          ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeThetaConvectiveRhs D μ k.1 (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) :=
  nonzeroThetaEnergy_linear_balance_of_rhs hsol hν hμ hδ_le ht
    (((((hsum₁.add hsum₂).add hsum₃).add hsum₄).add hsum₅).congr fun k ↦ by
      rw [modeThetaConvectiveRhs_def]; ring)

private theorem tsum_mul_add5 {α : Type*} {w f₁ f₂ f₃ f₄ f₅ : α → ℝ}
    (h₁ : Summable fun k ↦ w k * f₁ k) (h₂ : Summable fun k ↦ w k * f₂ k)
    (h₃ : Summable fun k ↦ w k * f₃ k) (h₄ : Summable fun k ↦ w k * f₄ k)
    (h₅ : Summable fun k ↦ w k * f₅ k) (c : ℝ) :
    c * ∑' k, w k * (f₁ k + f₂ k + f₃ k + f₄ k + f₅ k) = c * ∑' k, w k * f₁ k +
      c * ∑' k, w k * f₂ k + c * ∑' k, w k * f₃ k + c * ∑' k, w k * f₄ k +
      c * ∑' k, w k * f₅ k := by
  rw [show (fun k ↦ w k * (f₁ k + f₂ k + f₃ k + f₄ k + f₅ k)) = fun k ↦ w k * f₁ k +
      w k * f₂ k + w k * f₃ k + w k * f₄ k + w k * f₅ k from funext fun k ↦ by ring,
    Summable.tsum_add (((h₁.add h₂).add h₃).add h₄) h₅,
    Summable.tsum_add ((h₁.add h₂).add h₃) h₄,
    Summable.tsum_add (h₁.add h₂) h₃, Summable.tsum_add h₁ h₂]; ring

/-- Split five-series form of `nonzeroThetaEnergy_linear_balance`, matching `∑_{i=1}^5 I_i` in
`\eqref{4.10}` + `\eqref{4.45}`. -/
theorem nonzeroThetaEnergy_linear_balance_split {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) {t : ℝ} (ht : 0 ≤ t)
    (hsum₁ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      modeThetaConvectiveTerm1 D (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₂ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm2
      D μ k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₃ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm3
      D k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₄ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm4
      D k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1))
    (hsum₅ : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm5
      D μ k.1 (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) :
    ∃ S_θ : ℝ,
      HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s))) S_θ (Set.Ici 0) t ∧
      S_θ + (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) ≤
        Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm1 D (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) +
          Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm2 D μ k.1 (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) +
          Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm3 D k.1 (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) +
          Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm4 D k.1 (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) +
          Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaConvectiveTerm5 D μ k.1 (xMode (θ t) k.1)
              (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1) := by
  obtain ⟨S_θ, hderiv, hle⟩ :=
    nonzeroThetaEnergy_linear_balance hsol hν hμ hδ_le ht hsum₁ hsum₂ hsum₃ hsum₄ hsum₅
  refine ⟨S_θ, hderiv, hle.trans_eq ?_⟩
  simp_rw [modeThetaConvectiveRhs_def]
  exact tsum_mul_add5 hsum₁ hsum₂ hsum₃ hsum₄ hsum₅ _

end Papers.arxiv_2610_07598
