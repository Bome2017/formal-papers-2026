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
# Nonzero-Mode Vorticity Linear Balances and Domain-Split Energy Inequality (Lemma 4.2)

Proof of Lemma 4.2 (`\eqref{4.46}`–`\eqref{4.50}`), elliptic estimate `\eqref{4.59}`, domain-split
linear vorticity inequality `\eqref{4.60}`–`\eqref{4.63}` (`1 / 2` dissipation on all domains
`D ∈ {ℝ, [0, ∞), [-1, 1]}`, including the channel trace `\eqref{4.48}`), and time-weighted balance
`\eqref{4.64}` for Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes
Boussinesq equations* (`arXiv:2610.07598v1`), under standard Lean axioms.

* `yInnerRe_I_mul_dyFun_phi_dyFun_omega`, `yInnerRe_y_sq_dyyFun_I_mul_phi`: commutator and IBP.
* `modeOmegaEnergy_eq_4_46`–`modeOmegaEnergy_eq_4_50`: single-mode balances of Lemma 4.2.
* `modeStream_4_59`, `modeOmegaBuoyancyTerm`, `modeOmegaConvectiveTerm`, `modeOmegaEnergyDeriv`,
  `modeOmegaEnergy_linear_le`: elliptic estimate and domain-split `\eqref{4.63}` (`1 / 2`).
* `hasDerivWithinAt_nonzeroOmegaEnergy`, `nonzeroOmegaEnergy_linear_balance`: `\eqref{4.64}`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Vertical Commutator, Weighted IBP, and `TimeDiffL2` Helpers -/

private theorem timeDiffL2_const_mul {D : VerticalDomain} {f : ℝ → ℝ → ℂ} (c : ℂ)
    (hf : TimeDiffL2 D f) : TimeDiffL2 D (fun t y ↦ c * f t y) where
  diffAt_t t ht y := (hf.diffAt_t t ht y).const_mul c
  memLp_g t ht := (hf.memLp_g t ht).const_mul c
  memLp_dt t ht := ((hf.memLp_dt t ht).const_mul c).ae_eq
    (ae_of_all _ fun y ↦ ((hf.diffAt_t t ht y).hasDerivAt.const_mul c).deriv.symm)
  dominated_loc t ht := by
    obtain ⟨ε, hε, B, hB, hdom⟩ := hf.dominated_loc t ht
    refine ⟨ε, hε, fun y ↦ ‖c‖ * B y, hB.const_mul _, fun s hs ↦
      ⟨fun y ↦ ((hdom s hs).1 y).const_mul c, fun y hy ↦ ?_⟩⟩
    obtain ⟨h1, h2⟩ := (hdom s hs).2 y hy
    rw [norm_mul, (((hdom s hs).1 y).hasDerivAt.const_mul c).deriv, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)⟩

private theorem hasDerivWithinAt_half_yNormSq {D : VerticalDomain} {f : ℝ → ℝ → ℂ}
    (hf : TimeDiffL2 D f) {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) *
      yNormSq D (f s)) (yInnerRe D (f t) fun y ↦ deriv (fun τ ↦ f τ y) t) (Set.Ici 0) t :=
  ((hf.hasDerivWithinAt_yNormSq ht).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
private theorem hasDerivAt_ofReal_c (y : ℝ) : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y :=
  (((hasDerivAt_id y).smul_const (1 : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
private theorem differentiable_y_mul_c {g : ℝ → ℂ} (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun y : ℝ ↦ (y : ℂ) * g y) :=
  fun y ↦ ((hasDerivAt_ofReal_c y).fun_mul (hg y).hasDerivAt).differentiableAt
private theorem dyFun_const_mul_c {g : ℝ → ℂ} (hg : Differentiable ℝ g) (c : ℂ) :
    dyFun (fun y ↦ c * g y) = fun y ↦ c * dyFun g y := funext fun y ↦ by
  rw [dyFun_apply, dyFun_apply]; exact ((hg y).hasDerivAt.const_mul c).deriv
private theorem dyFun_y_mul_c {g : ℝ → ℂ} (hg : Differentiable ℝ g) :
    dyFun (fun y ↦ (y : ℂ) * g y) = fun y ↦ g y + (y : ℂ) * dyFun g y := funext fun y ↦ by
  rw [dyFun_apply, dyFun_apply]
  exact ((hasDerivAt_ofReal_c y).fun_mul (hg y).hasDerivAt).deriv.trans (by simp)
private theorem modeLap_eq_sub (k : ℤ) (g : ℝ → ℂ) :
    modeLap k g = fun y ↦ dyyFun g y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y :=
  funext fun y ↦ by rw [modeLap_apply]; push_cast; rfl
private theorem memLp_add_fn {D : VerticalDomain} {f g : ℝ → ℂ} (hf : MemLp f 2 D.measure)
    (hg : MemLp g 2 D.measure) : MemLp (fun y ↦ f y + g y) 2 D.measure := hf.add hg
private theorem memLp_sub_fn {D : VerticalDomain} {f g : ℝ → ℂ} (hf : MemLp f 2 D.measure)
    (hg : MemLp g 2 D.measure) : MemLp (fun y ↦ f y - g y) 2 D.measure := hf.sub hg
private theorem differentiable_sub_fn {f g : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : Differentiable ℝ (fun y ↦ f y - g y) := hf.sub hg
private theorem memLp_I_mul_y {D : VerticalDomain} (k : ℤ) {g : ℝ → ℂ}
    (hg : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure) :
    MemLp (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * g y) 2 D.measure :=
  (hg.const_mul (I * (k : ℂ))).ae_eq (ae_of_all _ fun _ ↦ by ring)
private theorem memLp_I_mul_y2 {D : VerticalDomain} (k : ℤ) {g : ℝ → ℂ}
    (hg : ModeProfileDecay D g) :
    MemLp (fun y : ℝ ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) 2 D.measure :=
  (hg.memLp_y2_g.const_mul (I * (k : ℂ))).ae_eq (ae_of_all _ fun _ ↦ by ring)
private theorem yInnerRe_I_k_self (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    yInnerRe D (fun y ↦ I * (k : ℂ) * g y) g = 0 := by
  simpa using yInnerRe_I_mul_self D (fun _ ↦ (k : ℝ)) g
private theorem yInnerRe_mul_I_k_y2 (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    yInnerRe D g (fun y : ℝ ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) = 0 := by
  rw [show (fun y : ℝ ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) = fun y ↦ I * (((k : ℝ) * y ^ 2 : ℝ)
    : ℂ) * g y from funext fun _ ↦ by push_cast; ring]; exact yInnerRe_mul_I_self D _ g
private theorem yInnerRe_mul_ofReal_shift (D : VerticalDomain) (p : ℝ → ℝ) (f g : ℝ → ℂ) :
    yInnerRe D (fun y ↦ (p y : ℂ) * f y) g = yInnerRe D f (fun y ↦ (p y : ℂ) * g y) := by
  rw [yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]; congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [map_mul, conj_ofReal]; ring)
private theorem yInnerRe_I_mul_real_flip (D : VerticalDomain) (k : ℤ) (p : ℝ → ℝ) (f g : ℝ → ℂ) :
    yInnerRe D (fun y ↦ I * (k : ℂ) * (p y : ℂ) * f y) g =
      -yInnerRe D (fun y ↦ I * (k : ℂ) * (p y : ℂ) * g y) f := by
  rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def, ← neg_re,
    ← integral_neg]; congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; simp only [map_mul, conj_I, map_intCast, conj_ofReal]; ring)
private theorem yInnerRe_dyFun_eq_neg_dyyFun {D : VerticalDomain} {f g : ℝ → ℂ}
    (reg : ModeProfileRegular D f) (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hdg : MemLp (dyFun g) 2 D.measure) (hbdry : ∀ y ∈ D.boundarySet, g y = 0) :
    yInnerRe D (dyyFun f) g = -yInnerRe D (dyFun f) (dyFun g) := by
  rw [← dyFun_dyFun f]; exact yInnerRe_dyFun_left reg.diff_dy hg_diff reg.memLp_dy hg
    (dyFun_dyFun f ▸ reg.memLp_dyy) hdg fun y hy ↦ Or.inr (hbdry y hy)
private theorem yInnerRe_I_mul_const_modeLap {D : VerticalDomain} (c : ℝ) (k : ℤ) {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) : yInnerRe D (fun y ↦ I * (c : ℂ) * g y) (modeLap k g) = 0 := by
  have h1 : yInnerRe D (fun y ↦ I * (c : ℂ) * g y) (dyyFun g) = 0 := by
    rw [yInnerRe_comm, yInnerRe_dyFun_eq_neg_dyyFun reg (fun y ↦ (reg.diff_g y).const_mul _)
      (reg.memLp_g.const_mul _) (dyFun_const_mul_c reg.diff_g _ ▸ reg.memLp_dy.const_mul _)
      (fun y hy ↦ by simp [reg.bdry_zero y hy]), dyFun_const_mul_c reg.diff_g,
      yInnerRe_mul_I_self D (fun _ ↦ c), neg_zero]
  rw [modeLap_eq_sub, yInnerRe_sub_right (reg.memLp_g.const_mul _) reg.memLp_dyy
    (reg.memLp_g.const_mul _), h1, yInnerRe_const_mul_right, yInnerRe_I_mul_self D _]; ring
private theorem yInnerRe_I_mul_const_of_modeLap {D : VerticalDomain} (c : ℝ) (k : ℤ)
    {φ ω : ℝ → ℂ} (reg_φ : ModeProfileRegular D φ)
    (hpoiss : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yInnerRe D (fun y ↦ I * (c : ℂ) * φ y) ω = 0 := by
  rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ (hpoiss y hy).symm]
  exact yInnerRe_I_mul_const_modeLap c k reg_φ
private theorem yInnerRe_dyyFun_modeLap {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D (dyyFun g) (modeLap k g) = modeGradSq D k (dyFun g) := by
  rw [modeLap_eq_sub, yInnerRe_sub_right reg.memLp_dyy reg.memLp_dyy (reg.memLp_g.const_mul _),
    yInnerRe_self_eq_yNormSq, yInnerRe_const_mul_right, yInnerRe_dyFun_eq_neg_dyyFun reg reg.diff_g
      reg.memLp_g reg.memLp_dy reg.bdry_zero, yInnerRe_self_eq_yNormSq, ← dyFun_dyFun g,
    modeGradSq_def]; ring
private theorem yInnerRe_modeLap_symm {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (reg_φ : ModeProfileRegular D φ) (reg_ω : ModeProfileRegular D ω) :
    yInnerRe D φ (modeLap k ω) = yInnerRe D (modeLap k φ) ω := by
  have ha := yInnerRe_dyFun_left reg_φ.diff_g reg_ω.diff_dy reg_φ.memLp_g reg_ω.memLp_dy
    reg_φ.memLp_dy (dyFun_dyFun ω ▸ reg_ω.memLp_dyy) fun y hy ↦ Or.inl (reg_φ.bdry_zero y hy)
  have hb := yInnerRe_dyFun_left reg_φ.diff_dy reg_ω.diff_g reg_φ.memLp_dy reg_ω.memLp_g
    (dyFun_dyFun φ ▸ reg_φ.memLp_dyy) reg_ω.memLp_dy fun y hy ↦ Or.inr (reg_ω.bdry_zero y hy)
  rw [dyFun_dyFun] at ha hb; rw [modeLap_eq_sub, modeLap_eq_sub, yInnerRe_sub_right reg_φ.memLp_g
    reg_ω.memLp_dyy (reg_ω.memLp_g.const_mul _), yInnerRe_sub_left reg_φ.memLp_dyy
    (reg_φ.memLp_g.const_mul _) reg_ω.memLp_g, yInnerRe_const_mul_right, yInnerRe_const_mul_left]
  linarith

private theorem yInnerRe_dyyFun_I_mul_y_sq {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D (dyyFun g) (fun y ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) =
      -2 * yInnerRe D (dyFun g) (fun y ↦ I * (k : ℂ) * (y : ℂ) * g y) := by
  let p1 : ℝ → ℂ := fun y ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * g y
  let p2 : ℝ → ℂ := fun y ↦ I * (k : ℂ) * (y : ℂ) * g y
  let F : ℝ → ℝ := fun y ↦ (dyFun g y * starRingEnd ℂ (p1 y)).re
  have hF : ∀ y : ℝ, HasDerivAt F ((dyyFun g y * starRingEnd ℂ (p1 y)).re +
      2 * (dyFun g y * starRingEnd ℂ (p2 y)).re) y := fun y ↦ by
    have hdy : HasDerivAt (dyFun g) (dyyFun g y) y := by
      rw [← dyFun_dyFun g, dyFun_apply]; exact (reg.diff_dy y).hasDerivAt
    have hz2 : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (y : ℂ)) y := by
      simpa using (hasDerivAt_ofReal_c y).fun_pow 2
    have hprod : HasDerivAt p1 (I * (k : ℂ) * (2 * (y : ℂ) * g y + (y : ℂ) ^ 2 * dyFun g y))
        y :=
      (((hz2.fun_mul (reg.diff_g y).hasDerivAt).const_mul (I * (k : ℂ))).congr_deriv
        (by rw [dyFun_apply])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [p1]; ring)
    refine (reCLM.hasFDerivAt.comp_hasDerivAt y (hdy.mul
      (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hprod))).congr_deriv ?_
    have hc : dyFun g y * starRingEnd ℂ (dyFun g y) = ((‖dyFun g y‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj']; norm_cast
    have him : (dyFun g y * starRingEnd ℂ (I * (k : ℂ) * ((y : ℂ) ^ 2) * dyFun g y)).re = 0 := by
      have h1 : dyFun g y * starRingEnd ℂ (I * (k : ℂ) * ((y : ℂ) ^ 2) * dyFun g y) =
          ((-(k : ℝ) * y ^ 2 : ℝ) : ℂ) * (dyFun g y * starRingEnd ℂ (dyFun g y)) * I := by
        simp only [map_mul, map_pow, conj_I, map_intCast, conj_ofReal]; push_cast; ring
      rw [h1, hc, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
    have h2 : dyFun g y * starRingEnd ℂ (I * (k : ℂ) * (2 * (y : ℂ) * g y + (y : ℂ) ^ 2 *
        dyFun g y)) = ((2 : ℝ) : ℂ) * (dyFun g y * starRingEnd ℂ (p2 y)) + dyFun g y *
        starRingEnd ℂ (I * (k : ℂ) * ((y : ℂ) ^ 2) * dyFun g y) := by
      simp only [p2, mul_add, map_add, map_mul, map_pow, conj_I, map_intCast, conj_ofReal,
        conj_ofNat]; push_cast; ring
    rw [reCLM_apply]; dsimp [p1, p2]; change (dyyFun g y * starRingEnd ℂ (p1 y) + dyFun g y *
      starRingEnd ℂ (I * (k : ℂ) * (2 * (y : ℂ) * g y + (y : ℂ) ^ 2 * dyFun g y))).re = _
    rw [h2, ← add_assoc, add_re, add_re, him, add_zero]; congr 1
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hp1 := integrable_mul_conj_of_memLp reg.memLp_dyy (memLp_I_mul_y2 k reg.toModeProfileDecay)
  have hp2 := integrable_mul_conj_of_memLp reg.memLp_dy (memLp_I_mul_y k reg.memLp_y_g)
  have hint1 : Integrable (fun y : ℝ ↦ (dyyFun g y * starRingEnd ℂ (p1 y)).re) D.measure :=
    reCLM.integrable_comp hp1
  have hint2 : Integrable (fun y : ℝ ↦ 2 * (dyFun g y * starRingEnd ℂ (p2 y)).re) D.measure :=
    (reCLM.integrable_comp hp2).const_mul 2
  have hzero := integral_deriv_eq_zero_of_bdry (fun y ↦ (hF y).differentiableAt)
    (reCLM.integrable_comp (integrable_mul_conj_of_memLp reg.memLp_dy (memLp_I_mul_y2 k
      reg.toModeProfileDecay))) ((funext fun y ↦ (hF y).deriv) ▸ hint1.add hint2)
    fun y hy ↦ by simp [F, p1, reg.bdry_zero y hy]
  have hi1 : ∫ y, (dyyFun g y * starRingEnd ℂ (p1 y)).re ∂D.measure =
      yInnerRe D (dyyFun g) fun y ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * g y := by
    simpa only [reCLM_apply] using (reCLM.integral_comp_comm hp1).trans
      (by rw [reCLM_apply, yInnerRe_apply, yInner_def])
  have hi2 : ∫ y, (dyFun g y * starRingEnd ℂ (p2 y)).re ∂D.measure =
      yInnerRe D (dyFun g) fun y ↦ I * (k : ℂ) * (y : ℂ) * g y := by
    simpa only [reCLM_apply] using (reCLM.integral_comp_comm hp2).trans
      (by rw [reCLM_apply, yInnerRe_apply, yInner_def])
  rw [show (fun y ↦ deriv F y) = fun y ↦ (dyyFun g y * starRingEnd ℂ (p1 y)).re +
      2 * (dyFun g y * starRingEnd ℂ (p2 y)).re from funext fun y ↦ (hF y).deriv] at hzero
  rw [integral_add hint1 hint2, integral_const_mul, hi1, hi2] at hzero; linarith

/-- Stream-vorticity commutator identity `Re⟨i k ∂_y φ, ∂_y ω⟩ = 0` for `Δ_k φ = ω` with
Dirichlet boundary conditions `φ|_{∂D} = ω|_{∂D} = 0` on all three domains `D`. -/
theorem yInnerRe_I_mul_dyFun_phi_dyFun_omega {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (reg_φ : ModeProfileRegular D φ) (reg_ω : ModeProfileRegular D ω)
    (hpoiss : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * dyFun φ y) (dyFun ω) = 0 := by
  have hibp1 : yInnerRe D (fun y ↦ I * (k : ℂ) * dyFun φ y) (dyFun ω) =
      -yInnerRe D (fun y ↦ I * (k : ℂ) * dyyFun φ y) ω := by
    have h0 := yInnerRe_dyFun_left (fun y ↦ (reg_φ.diff_dy y).const_mul (I * (k : ℂ)))
      reg_ω.diff_g (reg_φ.memLp_dy.const_mul _) reg_ω.memLp_g (dyFun_const_mul_c reg_φ.diff_dy _
      ▸ dyFun_dyFun φ ▸ reg_φ.memLp_dyy.const_mul _) reg_ω.memLp_dy fun y hy ↦
        Or.inr (reg_ω.bdry_zero y hy)
    rw [dyFun_const_mul_c reg_φ.diff_dy, dyFun_dyFun] at h0; linarith
  have hphi_ω := yInnerRe_I_mul_const_of_modeLap (k : ℝ) k reg_φ hpoiss; push_cast at hphi_ω
  rw [hibp1, yInnerRe_congr_domainSet (fun y hy ↦ show I * (k : ℂ) * dyyFun φ y = I * (k : ℂ) *
      ω y + (((k : ℝ) ^ 2 : ℝ) : ℂ) * (I * (k : ℂ) * φ y) by
      have h := hpoiss y hy; rw [modeLap_apply] at h; rw [← h]; push_cast; ring) fun _ _ ↦ rfl,
    yInnerRe_add_left (reg_ω.memLp_g.const_mul _) ((reg_φ.memLp_g.const_mul _).const_mul _)
      reg_ω.memLp_g, yInnerRe_I_k_self, yInnerRe_const_mul_left, hphi_ω]; ring

/-- Weighted integration-by-parts identity
`Re⟨y² ∂_{yy} φ, 2ik φ⟩ = -4 Re⟨y ∂_y φ, ik φ⟩` on all three domains `D`. -/
theorem yInnerRe_y_sq_dyyFun_I_mul_phi {D : VerticalDomain} {k : ℤ} {φ : ℝ → ℂ}
    (reg_φ : ModeProfileRegular D φ) :
    yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * dyyFun φ y) (fun y ↦ 2 * Complex.I * (k : ℂ) * φ y) =
      -4 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun φ y) (fun y ↦ Complex.I * (k : ℂ) * φ y) := by
  rw [show (fun y : ℝ ↦ ((y : ℂ) ^ 2) * dyyFun φ y) = fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ) * dyyFun φ y
      from funext fun _ ↦ by push_cast; rfl, yInnerRe_mul_ofReal_shift, show (fun y : ℝ ↦
      ((y ^ 2 : ℝ) : ℂ) * (2 * I * (k : ℂ) * φ y)) = fun y : ℝ ↦ ((2 : ℝ) : ℂ) * (I * (k : ℂ) *
      ((y : ℂ) ^ 2) * φ y) from funext fun _ ↦ by push_cast; ring, yInnerRe_const_mul_right,
    yInnerRe_dyyFun_I_mul_y_sq reg_φ, show (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * φ y) =
      fun y : ℝ ↦ (y : ℂ) * (I * (k : ℂ) * φ y) from funext fun _ ↦ by ring,
    ← yInnerRe_mul_ofReal_shift]; ring

private theorem yInnerRe_dyFun_phi_y_mul_omega {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (reg_φ : ModeProfileRegular D φ) (reg_ω : ModeProfileDecay D ω)
    (hpoiss : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) : 2 * yInnerRe D (dyFun φ) (fun y : ℝ ↦
      (y : ℂ) * ω y) = D.channelBdrySq (dyFun φ) - yNormSq D (dyFun φ) + (k : ℝ) ^ 2 *
      yNormSq D φ := by
  rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ show (y : ℂ) * ω y = (y : ℂ) *
      dyyFun φ y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * ((y : ℂ) * φ y) by
      have h := hpoiss y hy; rw [modeLap_apply] at h; rw [← h]; push_cast; ring,
    yInnerRe_sub_right reg_φ.memLp_dy (memLp_y_dyyFun_of_modeLap reg_φ reg_ω.memLp_y_g hpoiss)
      (reg_φ.memLp_y_g.const_mul _), yInnerRe_const_mul_right]
  have ha := two_mul_yInnerRe_y_mul_dyFun reg_φ.diff_dy reg_φ.memLp_dy reg_φ.memLp_y_dy
    (dyFun_dyFun φ ▸ reg_φ.memLp_dyy)
  have hb := yInnerRe_y_mul_dyFun reg_φ.diff_g reg_φ.memLp_g reg_φ.memLp_y_g reg_φ.memLp_dy
    reg_φ.bdry_zero
  rw [yInnerRe_mul_ofReal_shift, dyFun_dyFun] at ha; rw [yInnerRe_comm] at hb; rw [hb]; linarith

/-! ### 2. Lemma 4.2 Single-Mode Vorticity Energy Balances (`\eqref{4.46}`–`\eqref{4.50}`) -/

private theorem yInnerRe_vort_dt_eq {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 D.measure) :
    yInnerRe D ψ (fun y ↦ deriv (fun τ ↦ ωk τ y) t) = ν * yInnerRe D ψ (modeLap k (ωk t)) -
      yInnerRe D ψ (fun y ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * ωk t y) + yInnerRe D ψ (fun y ↦ 2 * I *
      (k : ℂ) * φk t y) + yInnerRe D ψ (fun y ↦ I * (k : ℂ) * θk t y - Nω t y) := by
  let regω := (hmode.reg_ω t ht).toModeProfileDecay
  have h1 := ((modeLap_eq_sub k (ωk t) ▸ memLp_sub_fn regω.memLp_dyy
    (regω.memLp_g.const_mul _))).const_mul (ν : ℂ); have h2 := memLp_I_mul_y2 k regω
  have h3 : MemLp (fun y ↦ 2 * I * (k : ℂ) * φk t y) 2 D.measure :=
    ((hmode.reg_φ t ht).memLp_g.const_mul (2 * I * (k : ℂ))).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h4 := memLp_sub_fn ((hmode.reg_θ t ht).memLp_g.const_mul (I * (k : ℂ))) (hmode.memLp_Nω t ht)
  have hrew : yInnerRe D ψ (fun y ↦ deriv (fun τ ↦ ωk τ y) t) = yInnerRe D ψ (fun y ↦ (ν : ℂ) *
      modeLap k (ωk t) y - I * (k : ℂ) * ((y : ℂ) ^ 2) * ωk t y + 2 * I * (k : ℂ) * φk t y +
      (I * (k : ℂ) * θk t y - Nω t y)) := yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ by
    have h := hmode.vort_mode_eq t ht y hy; linear_combination h
  rw [hrew, yInnerRe_add_right hψ (memLp_add_fn (memLp_sub_fn h1 h2) h3) h4,
    yInnerRe_add_right hψ (memLp_sub_fn h1 h2) h3, yInnerRe_sub_right hψ h1 h2,
    yInnerRe_const_mul_right]

/-- Lemma 4.2 (`\eqref{4.46}`):
`(1/2) d/dt ‖ω_k‖² + ν ‖∇_k ω_k‖² = Re⟨ω_k, ik θ_k - Nω⟩`. -/
theorem modeOmegaEnergy_eq_4_46 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * yNormSq D (ωk s))
      (-ν * modeGradSq D k (ωk t) + yInnerRe D (ωk t) (fun y ↦ Complex.I * (k : ℂ) * θk t y -
        Nω t y)) (Set.Ici 0) t := by
  refine (hasDerivWithinAt_half_yNormSq hmode.time_ω ht).congr_deriv ?_
  let regω := hmode.reg_ω t ht
  have hφ_ortho := yInnerRe_I_mul_const_of_modeLap (2 * (k : ℝ)) k (hmode.reg_φ t ht)
    (hmode.poisson_eq t ht)
  rw [show (fun y ↦ I * ((2 * (k : ℝ) : ℝ) : ℂ) * φk t y) = fun y ↦ 2 * I * (k : ℂ) * φk t y from
    funext fun _ ↦ by push_cast; ring, yInnerRe_comm] at hφ_ortho
  rw [yInnerRe_vort_dt_eq hmode ht regω.memLp_g, yInnerRe_modeLap_self regω.diff_g regω.diff_dy
    regω.memLp_g regω.memLp_dy regω.memLp_dyy regω.bdry_zero, yInnerRe_mul_I_k_y2, hφ_ortho]; ring

/-- Lemma 4.2 (`\eqref{4.47}`): `(1/2) d/dt ‖∂_y ω_k‖² + ν ‖∂_y ∇_k ω_k‖² +`
`2 Re⟨∂_y ω_k, iky ω_k⟩ = Re⟨∂_y ω_k, ik ∂_y θ_k - ∂_y Nω⟩`. -/
theorem modeOmegaEnergy_eq_4_47 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * yNormSq D (dyFun (ωk s)))
      (-ν * modeGradSq D k (dyFun (ωk t)) - 2 * yInnerRe D (dyFun (ωk t)) (fun y ↦
        Complex.I * (k : ℂ) * (y : ℂ) * ωk t y) + yInnerRe D (dyFun (ωk t)) (fun y ↦
        Complex.I * (k : ℂ) * dyFun (θk t) y - dyFun (Nω t) y)) (Set.Ici 0) t := by
  refine (hasDerivWithinAt_half_yNormSq hmode.time_dy_ω ht).congr_deriv ?_
  let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht; let regθ := hmode.reg_θ t ht
  let dt_ω : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ ωk τ y) t
  have hdt_dy : (fun y ↦ deriv (fun τ ↦ dyFun (ωk τ) y) t) = dyFun dt_ω :=
    funext (hmode.dt_dy_ω t ht)
  have hibp_dt : yInnerRe D (dyFun (ωk t)) (dyFun dt_ω) = -yInnerRe D (dyyFun (ωk t)) dt_ω := by
    linarith [yInnerRe_dyFun_eq_neg_dyyFun regω (hmode.diff_dt_ω t ht) (hmode.time_ω.memLp_dt t ht)
      (hdt_dy ▸ hmode.time_dy_ω.memLp_dt t ht) (hmode.bdry_dt_ω t ht)]
  have hφ_zero : yInnerRe D (dyyFun (ωk t)) (fun y ↦ 2 * I * (k : ℂ) * φk t y) = 0 := by
    rw [yInnerRe_dyFun_eq_neg_dyyFun regω (fun y ↦ (regφ.diff_g y).const_mul _)
      (regφ.memLp_g.const_mul _) (dyFun_const_mul_c regφ.diff_g _ ▸ regφ.memLp_dy.const_mul _)
      (fun y hy ↦ by simp [regφ.bdry_zero y hy]), dyFun_const_mul_c regφ.diff_g, show (fun y ↦ 2 *
      I * (k : ℂ) * dyFun (φk t) y) = fun y ↦ ((2 : ℝ) : ℂ) * (I * (k : ℂ) * dyFun (φk t) y) from
      funext fun _ ↦ by push_cast; ring, yInnerRe_const_mul_right, yInnerRe_comm D (dyFun (ωk t)),
      yInnerRe_I_mul_dyFun_phi_dyFun_omega regφ regω (hmode.poisson_eq t ht), mul_zero, neg_zero]
  have hrhs_dy : dyFun (fun y ↦ I * (k : ℂ) * θk t y - Nω t y) = fun y ↦
      I * (k : ℂ) * dyFun (θk t) y - dyFun (Nω t) y := funext fun y ↦ by
    rw [dyFun_apply, dyFun_apply, dyFun_apply]
    exact (((regθ.diff_g y).hasDerivAt.const_mul _).sub (hmode.diff_Nω t ht y).hasDerivAt).deriv
  have hibp_rhs : yInnerRe D (dyyFun (ωk t)) (fun y ↦ I * (k : ℂ) * θk t y - Nω t y) =
      -yInnerRe D (dyFun (ωk t)) (fun y ↦ I * (k : ℂ) * dyFun (θk t) y - dyFun (Nω t) y) := by
    rw [yInnerRe_dyFun_eq_neg_dyyFun regω (differentiable_sub_fn (fun y ↦ (regθ.diff_g y).const_mul
      _) (hmode.diff_Nω t ht)) (memLp_sub_fn (regθ.memLp_g.const_mul _) (hmode.memLp_Nω t ht))
      (hrhs_dy.symm ▸ memLp_sub_fn (regθ.memLp_dy.const_mul _) (hmode.memLp_dy_Nω t ht))
      (fun y hy ↦ by simp [regθ.bdry_zero y hy, hmode.bdry_Nω t ht y hy]), hrhs_dy]
  rw [hdt_dy, hibp_dt, yInnerRe_vort_dt_eq hmode ht regω.memLp_dyy, yInnerRe_dyyFun_modeLap regω,
    yInnerRe_dyyFun_I_mul_y_sq regω, hφ_zero, hibp_rhs]; ring

private theorem yInnerRe_I_mul_two_I_mul (D : VerticalDomain) (k : ℤ) (f φ : ℝ → ℂ) :
    yInnerRe D (fun y ↦ I * (k : ℂ) * f y) (fun y ↦ 2 * I * (k : ℂ) * φ y) =
      2 * (k : ℝ) ^ 2 * yInnerRe D f φ := by
  have hfn : (fun y : ℝ ↦ (I * (k : ℂ) * f y) * starRingEnd ℂ (2 * I * (k : ℂ) * φ y)) =
      fun y : ℝ ↦ (((2 * (k : ℝ) ^ 2 : ℝ) : ℂ)) * (f y * starRingEnd ℂ (φ y)) := funext fun y ↦ by
    simp only [map_mul, conj_I, map_intCast, conj_ofNat]
    calc _ = ((2 : ℂ) * (k : ℂ) ^ 2 * -(I * I)) * (f y * starRingEnd ℂ (φ y)) := by ring
      _ = _ := by rw [I_mul_I, neg_neg, mul_one]; push_cast; ring
  rw [yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def, hfn, integral_const_mul, mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero]

/-- Lemma 4.2 (`\eqref{4.48}`): `d/dt Re⟨iky ω_k, ∂_y ω_k⟩ + 2|k|² ‖y ω_k‖² + 4|k|² ‖∂_y φ_k‖² =`
`-2ν Re⟨iky ∂_y ω_k, Δ_k ω_k⟩ - 2 Re⟨iky ∂_y ω_k, ik θ_k - Nω⟩ - Re⟨ik ω_k, ik θ_k - Nω⟩`
`+ 2 |k|² D.channelBdrySq (∂_y φ_k)`. -/
theorem modeOmegaEnergy_eq_4_48 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ yInnerRe D (fun y ↦
        Complex.I * (k : ℂ) * (y : ℂ) * ωk s y) (dyFun (ωk s))) (-2 * |(k : ℝ)| ^ 2 * yNormSq D
        (fun y ↦ (y : ℂ) * ωk t y) - 4 * |(k : ℝ)| ^ 2 * yNormSq D (dyFun (φk t)) - 2 * ν *
        yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) (modeLap k (ωk t)) -
        2 * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) (fun y ↦
          Complex.I * (k : ℂ) * θk t y - Nω t y) - yInnerRe D (fun y ↦ Complex.I * (k : ℂ) *
        ωk t y) (fun y ↦ Complex.I * (k : ℂ) * θk t y - Nω t y) + 2 * |(k : ℝ)| ^ 2 *
        D.channelBdrySq (dyFun (φk t))) (Set.Ici 0) t := by
  have htime_iky : TimeDiffL2 D (fun s y ↦ I * (k : ℂ) * (y : ℂ) * ωk s y) := by
    simpa only [mul_assoc] using timeDiffL2_const_mul (I * (k : ℂ)) hmode.time_y_ω
  refine (htime_iky.hasDerivWithinAt_yInnerRe hmode.time_dy_ω ht).congr_deriv ?_
  let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht; let regθ := hmode.reg_θ t ht
  let dt_ω : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ ωk τ y) t
  have hdt_dy : (fun y ↦ deriv (fun τ ↦ dyFun (ωk τ) y) t) = dyFun dt_ω :=
    funext (hmode.dt_dy_ω t ht)
  let F : ℝ → ℂ := fun y ↦ I * (k : ℂ) * (y : ℂ) * ωk t y
  let G : ℝ → ℂ := fun y ↦ 2 * I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y + I * (k : ℂ) * ωk t y
  have hF_eq : F = fun y : ℝ ↦ (I * (k : ℂ)) * ((y : ℂ) * ωk t y) := funext fun _ ↦ by ring
  have hF_dy : dyFun F = fun y ↦ I * (k : ℂ) * ωk t y + I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y :=
    by rw [hF_eq, dyFun_const_mul_c (differentiable_y_mul_c regω.diff_g),
      dyFun_y_mul_c regω.diff_g]; ext _; ring
  have hik_lp := regω.memLp_g.const_mul (I * (k : ℂ))
  have hikydy_lp := memLp_I_mul_y k regω.memLp_y_dy
  have h2ikydy_lp : MemLp (fun y : ℝ ↦ 2 * I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) 2 D.measure :=
    (hikydy_lp.const_mul (2 : ℂ)).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h2f : (fun y : ℝ ↦ 2 * I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) = fun y : ℝ ↦
      ((2 : ℝ) : ℂ) * (I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) := funext fun _ ↦ by push_cast; ring
  have hcomb : yInnerRe D (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * dt_ω y) (dyFun (ωk t)) +
      yInnerRe D F (dyFun dt_ω) = -yInnerRe D G dt_ω := by
    have ht1 : yInnerRe D (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * dt_ω y) (dyFun (ωk t)) =
        -yInnerRe D (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) dt_ω := by
      simpa only [id_eq] using yInnerRe_I_mul_real_flip D k id dt_ω (dyFun (ωk t))
    have hF_diff : Differentiable ℝ F :=
      hF_eq ▸ fun y ↦ (differentiable_y_mul_c regω.diff_g y).const_mul (I * (k : ℂ))
    have ht2 := yInnerRe_dyFun_left hF_diff (hmode.diff_dt_ω t ht) (memLp_I_mul_y k regω.memLp_y_g)
      (hmode.time_ω.memLp_dt t ht) (hF_dy ▸ memLp_add_fn hik_lp hikydy_lp) (hdt_dy ▸
      hmode.time_dy_ω.memLp_dt t ht) fun y hy ↦ Or.inr (hmode.bdry_dt_ω t ht y hy)
    rw [hF_dy, yInnerRe_add_left hik_lp hikydy_lp (hmode.time_ω.memLp_dt t ht)] at ht2
    change _ = -yInnerRe D F (dyFun dt_ω) at ht2
    rw [ht1, ← neg_eq_iff_eq_neg.mpr ht2, yInnerRe_add_left h2ikydy_lp hik_lp
      (hmode.time_ω.memLp_dt t ht), h2f, yInnerRe_const_mul_left]; ring
  have hsplit_fn : ∀ (g : ℝ → ℂ), MemLp g 2 D.measure → yInnerRe D G g = 2 * yInnerRe D (fun y : ℝ
      ↦ I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y) g + yInnerRe D (fun y ↦ I * (k : ℂ) * ωk t y) g :=
    fun g hg ↦ by rw [yInnerRe_add_left h2ikydy_lp hik_lp hg, h2f, yInnerRe_const_mul_left]
  have hφ_term : yInnerRe D G (fun y ↦ 2 * I * (k : ℂ) * φk t y) = 4 * |(k : ℝ)| ^ 2 *
      yNormSq D (dyFun (φk t)) - 2 * |(k : ℝ)| ^ 2 * D.channelBdrySq (dyFun (φk t)) := by
    have hibp_yω : yInnerRe D (fun y ↦ (y : ℂ) * dyFun (ωk t) y) (φk t) = -yInnerRe D (ωk t) (φk t)
        - yInnerRe D (dyFun (φk t)) (fun y ↦ (y : ℂ) * ωk t y) := by
      have h0 := yInnerRe_dyFun_left regω.diff_g (differentiable_y_mul_c regφ.diff_g) regω.memLp_g
        regφ.memLp_y_g regω.memLp_dy (dyFun_y_mul_c regφ.diff_g ▸ memLp_add_fn regφ.memLp_g
        regφ.memLp_y_dy) fun y hy ↦ Or.inr (by simp [regφ.bdry_zero y hy])
      rw [yInnerRe_comm D (dyFun (ωk t)), yInnerRe_mul_ofReal_shift, yInnerRe_comm D (φk t),
        dyFun_y_mul_c regφ.diff_g, yInnerRe_add_right regω.memLp_g regφ.memLp_g regφ.memLp_y_dy,
        ← yInnerRe_mul_ofReal_shift, yInnerRe_comm D (fun y ↦ (y : ℂ) * ωk t y)] at h0; linarith
    have hωφ : yInnerRe D (ωk t) (φk t) = -yNormSq D (dyFun (φk t)) - (k : ℝ) ^ 2 *
        yNormSq D (φk t) := by
      rw [yInnerRe_congr_domainSet (fun y hy ↦ (hmode.poisson_eq t ht y hy).symm) (fun _ _ ↦ rfl),
        yInnerRe_comm, yInnerRe_modeLap_self regφ.diff_g regφ.diff_dy regφ.memLp_g regφ.memLp_dy
          regφ.memLp_dyy regφ.bdry_zero, modeGradSq_def]; ring
    have hyφω := congrArg (fun z : ℝ ↦ (k : ℝ) ^ 2 * z)
      (yInnerRe_dyFun_phi_y_mul_omega regφ regω.toModeProfileDecay (hmode.poisson_eq t ht))
    have hm := yInnerRe_I_mul_two_I_mul D k (fun y ↦ (y : ℂ) * dyFun (ωk t) y) (φk t)
    simp only [← mul_assoc] at hm; rw [hsplit_fn _ (regφ.memLp_g.const_mul _), hm,
      yInnerRe_I_mul_two_I_mul D k (ωk t) (φk t), hibp_yω, hωφ, sq_abs]; linarith
  have hdt_iky : (fun y : ℝ ↦ deriv (fun τ ↦ I * (k : ℂ) * (y : ℂ) * ωk τ y) t) = fun y : ℝ ↦
      I * (k : ℂ) * (y : ℂ) * dt_ω y := funext fun y ↦ by simpa only [dt_ω, mul_assoc] using
    ((hmode.time_ω.diffAt_t t ht y).hasDerivAt.const_mul (I * (k : ℂ) * (y : ℂ))).deriv
  have hik_lap : yInnerRe D (fun y ↦ I * (k : ℂ) * ωk t y) (modeLap k (ωk t)) = 0 := by
    simpa using yInnerRe_I_mul_const_modeLap (k : ℝ) k regω
  rw [hdt_iky, hdt_dy]; change yInnerRe D _ (dyFun (ωk t)) + yInnerRe D F (dyFun dt_ω) = _
  rw [hcomb, yInnerRe_vort_dt_eq hmode ht (memLp_add_fn h2ikydy_lp hik_lp), hsplit_fn _
      (modeLap_eq_sub k (ωk t) ▸ memLp_sub_fn regω.memLp_dyy (regω.memLp_g.const_mul _)),
    hik_lap, add_zero, yInnerRe_shear_commutator regω, hφ_term,
    hsplit_fn _ (memLp_sub_fn (regθ.memLp_g.const_mul _) (hmode.memLp_Nω t ht)), sq_abs]; ring

/-- Lemma 4.2 (`\eqref{4.49}`): `(1/2) d/dt ‖y ω_k‖² + ν ‖y ∇_k ω_k‖² =`
`ν ‖ω_k‖² - 4 Re⟨y ∂_y φ_k, ik φ_k⟩ + Re⟨y² ω_k, ik θ_k - Nω⟩`. -/
theorem modeOmegaEnergy_eq_4_49 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * yNormSq D (fun y ↦
        (y : ℂ) * ωk s y)) (ν * yNormSq D (ωk t) - ν * weightedModeGradSq D k (ωk t) - 4 *
        yInnerRe D (fun y ↦ (y : ℂ) * dyFun (φk t) y) (fun y ↦ Complex.I * (k : ℂ) * φk t y) +
        yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk t y) (fun y ↦ Complex.I * (k : ℂ) * θk t y -
          Nω t y)) (Set.Ici 0) t := by
  refine (hasDerivWithinAt_half_yNormSq hmode.time_y_ω ht).congr_deriv ?_
  let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht
  let dt_ω : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ ωk τ y) t
  have hy2_dyy_lp : MemLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * dyyFun (φk t) y) 2 D.measure := by
    refine (regω.memLp_y2_g.add (regφ.memLp_y2_g.const_mul (((k : ℝ) ^ 2 : ℝ) : ℂ))).ae_eq ?_
    rw [VerticalDomain.measure_def]; filter_upwards [ae_restrict_mem D.measurableSet_domainSet]
      with y hy; have h := hmode.poisson_eq t ht y hy; rw [modeLap_apply] at h
    change ((y : ℂ) ^ 2) * ωk t y + (((k : ℝ) ^ 2 : ℝ) : ℂ) * (((y : ℂ) ^ 2) * φk t y) = _
    rw [← h]; push_cast; ring
  have hφ_term : yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk t y) (fun y ↦ 2 * I * (k : ℂ) * φk t y) =
      -4 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun (φk t) y) (fun y ↦ I * (k : ℂ) * φk t y) := by
    rw [yInnerRe_congr_domainSet (fun y hy ↦ by rw [← hmode.poisson_eq t ht y hy]) (fun _ _ ↦ rfl),
      modeLap_eq_sub, yInnerRe_congr_domainSet (fun y _ ↦ show ((y : ℂ) ^ 2) * (dyyFun (φk t) y -
        (((k : ℝ) ^ 2 : ℝ) : ℂ) * φk t y) = ((y : ℂ) ^ 2) * dyyFun (φk t) y -
        (((k : ℝ) ^ 2 : ℝ) : ℂ) * (((y : ℂ) ^ 2) * φk t y) by ring) (fun _ _ ↦ rfl),
      yInnerRe_sub_left hy2_dyy_lp (regφ.memLp_y2_g.const_mul _) (regφ.memLp_g.const_mul _),
      yInnerRe_y_sq_dyyFun_I_mul_phi regφ, yInnerRe_const_mul_left, show (fun y : ℝ ↦ ((y : ℂ) ^ 2)
        * φk t y) = fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ) * φk t y from funext fun _ ↦ by push_cast; rfl,
      yInnerRe_mul_ofReal_shift D (fun y ↦ y ^ 2), show (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ) * (2 * I *
        (k : ℂ) * φk t y)) = fun y : ℝ ↦ I * ((2 * (k : ℝ) * y ^ 2 : ℝ) : ℂ) * φk t y from
        funext fun _ ↦ by push_cast; ring, yInnerRe_mul_I_self, mul_zero, sub_zero]
  have hy2_zero : yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk t y) (fun y : ℝ ↦ I * (k : ℂ) *
      ((y : ℂ) ^ 2) * ωk t y) = 0 := by
    rw [show (fun y : ℝ ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * ωk t y) = fun y : ℝ ↦ I * (k : ℂ) *
      (((y : ℂ) ^ 2) * ωk t y) from funext fun _ ↦ by ring, yInnerRe_comm, yInnerRe_I_k_self]
  rw [show (fun y : ℝ ↦ deriv (fun τ ↦ (y : ℂ) * ωk τ y) t) = fun y : ℝ ↦ (y : ℂ) * dt_ω y from
      funext fun y ↦ ((hmode.time_ω.diffAt_t t ht y).hasDerivAt.const_mul (y : ℂ)).deriv,
    show yInnerRe D (fun y ↦ (y : ℂ) * ωk t y) (fun y : ℝ ↦ (y : ℂ) * dt_ω y) = yInnerRe D (fun y ↦
      ((y : ℂ) ^ 2) * ωk t y) dt_ω by rw [← yInnerRe_mul_ofReal_shift]; congr 1; ext _; ring,
    yInnerRe_vort_dt_eq hmode ht regω.memLp_y2_g, yInnerRe_y_sq_mul_modeLap regω, hy2_zero,
    hφ_term]; ring

/-- Lemma 4.2 (`\eqref{4.50}`):
`(1/2) d/dt ‖∇_k φ_k‖² + ν ‖ω_k‖² = 2 Re⟨y ∂_y φ_k, ik φ_k⟩ - Re⟨φ_k, ik θ_k - Nω⟩`. -/
theorem modeOmegaEnergy_eq_4_50 {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * modeGradSq D k (φk s))
      (-ν * yNormSq D (ωk t) + 2 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun (φk t) y) (fun y ↦
        Complex.I * (k : ℂ) * φk t y) - yInnerRe D (φk t) (fun y ↦ Complex.I * (k : ℂ) * θk t y -
        Nω t y)) (Set.Ici 0) t := by
  refine (((hmode.time_dy_φ.hasDerivWithinAt_yNormSq ht).const_mul (1 / 2 : ℝ)).add
    ((hmode.time_φ.hasDerivWithinAt_yNormSq ht).const_mul ((1 / 2 : ℝ) * (k : ℝ) ^ 2))).congr
      (fun s _ ↦ by dsimp only [Pi.add_apply]; rw [modeGradSq_def]; ring)
      (by dsimp only [Pi.add_apply]; rw [modeGradSq_def]; ring) |>.congr_deriv ?_
  let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht
  let dt_φ : ℝ → ℂ := fun y ↦ deriv (fun τ ↦ φk τ y) t
  have hdt_dy : (fun y ↦ deriv (fun τ ↦ dyFun (φk τ) y) t) = dyFun dt_φ :=
    funext (hmode.dt_dy_φ t ht)
  have hibp_dt : yInnerRe D (dyFun (φk t)) (dyFun dt_φ) = -yInnerRe D (φk t) (dyyFun dt_φ) := by
    have h0 := yInnerRe_dyFun_left (hmode.diff_dy_dt_φ t ht) regφ.diff_g
      (hdt_dy ▸ hmode.time_dy_φ.memLp_dt t ht) regφ.memLp_g (dyFun_dyFun dt_φ ▸
      hmode.memLp_dyy_dt_φ t ht) regφ.memLp_dy fun y hy ↦ Or.inr (regφ.bdry_zero y hy)
    rw [dyFun_dyFun] at h0
    linarith [yInnerRe_comm D (φk t) (dyyFun dt_φ), yInnerRe_comm D (dyFun dt_φ) (dyFun (φk t))]
  have hdt_eq : yInnerRe D (dyFun (φk t)) (fun y ↦ deriv (fun τ ↦ dyFun (φk τ) y) t) + (k : ℝ) ^ 2 *
      yInnerRe D (φk t) dt_φ = -yInnerRe D (φk t) (fun y ↦ deriv (fun τ ↦ ωk τ y) t) := by
    have hsub := yInnerRe_sub_right regφ.memLp_g (hmode.memLp_dyy_dt_φ t ht)
      ((hmode.time_φ.memLp_dt t ht).const_mul (((k : ℝ) ^ 2 : ℝ) : ℂ))
    rw [yInnerRe_const_mul_right, ← modeLap_eq_sub, yInnerRe_congr_domainSet (fun _ _ ↦ rfl)
      fun y hy ↦ hmode.dt_poisson_eq t ht y hy] at hsub; rw [hdt_dy, hibp_dt]; linarith
  have hlap_symm : yInnerRe D (φk t) (modeLap k (ωk t)) = yNormSq D (ωk t) := by
    rw [yInnerRe_modeLap_symm regφ regω, yInnerRe_congr_domainSet
      (fun y hy ↦ hmode.poisson_eq t ht y hy) (fun _ _ ↦ rfl), yInnerRe_self_eq_yNormSq]
  have hy2ω_term : yInnerRe D (φk t) (fun y ↦ I * (k : ℂ) * ((y : ℂ) ^ 2) * ωk t y) =
      2 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun (φk t) y) (fun y ↦ I * (k : ℂ) * φk t y) := by
    have hflip := yInnerRe_I_mul_real_flip D k (fun y ↦ y ^ 2) (ωk t) (φk t); push_cast at hflip
    rw [yInnerRe_comm D (φk t), hflip, yInnerRe_comm D _ (ωk t),
      yInnerRe_congr_domainSet (fun y hy ↦ (hmode.poisson_eq t ht y hy).symm) (fun _ _ ↦ rfl),
      modeLap_eq_sub, yInnerRe_sub_left regφ.memLp_dyy (regφ.memLp_g.const_mul _)
        (memLp_I_mul_y2 k regφ.toModeProfileDecay), yInnerRe_dyyFun_I_mul_y_sq regφ,
      show (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * φk t y) =
        fun y : ℝ ↦ (y : ℂ) * (I * (k : ℂ) * φk t y) from funext fun _ ↦ by ring,
      ← yInnerRe_mul_ofReal_shift, yInnerRe_const_mul_left, yInnerRe_mul_I_k_y2]; ring
  calc (1 / 2 : ℝ) * (2 * yInnerRe D (dyFun (φk t)) (fun y ↦ deriv (fun τ ↦ dyFun (φk τ) y) t)) +
        (1 / 2 : ℝ) * (k : ℝ) ^ 2 * (2 * yInnerRe D (φk t) dt_φ)
      = -yInnerRe D (φk t) (fun y ↦ deriv (fun τ ↦ ωk τ y) t) := by linarith [hdt_eq]
    _ = _ := by
        rw [yInnerRe_vort_dt_eq hmode ht regφ.memLp_g, hlap_symm, hy2ω_term, show (fun y ↦ 2 * I *
          (k : ℂ) * φk t y) = fun y ↦ I * ((2 * (k : ℝ) : ℝ) : ℂ) * φk t y from funext fun _ ↦
          by push_cast; ring, yInnerRe_mul_I_self]; ring

/-! ### 3. Elliptic Estimate `\eqref{4.59}` and Domain-Split `\eqref{4.63}` -/

/-- Elliptic estimate `\eqref{4.59}`: `|k|² ‖φ‖² ≤ 2 ‖∂_y φ‖² + ‖y ω‖²` on all domains `D`. -/
theorem modeStream_4_59 {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (reg_φ : ModeProfileRegular D φ) (reg_ω : ModeProfileDecay D ω)
    (hpoiss : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    |(k : ℝ)| ^ 2 * yNormSq D φ ≤ 2 * yNormSq D (dyFun φ) + yNormSq D (fun y ↦ (y : ℂ) * ω y) := by
  have hid := yInnerRe_dyFun_phi_y_mul_omega reg_φ reg_ω hpoiss
  have hsub := yNormSq_sub_eq reg_φ.memLp_dy reg_ω.memLp_y_g
  have hnn := yNormSq_nonneg D (fun y : ℝ ↦ dyFun φ y - (y : ℂ) * ω y)
  have hB := D.channelBdrySq_nonneg (dyFun φ); rw [sq_abs]; linarith

/-- Buoyancy forcing sum `B₁ + ... + B₆` (`J₁..J₆` mode terms) in `\eqref{4.63}`. -/
noncomputable def modeOmegaBuoyancyTerm (D : VerticalDomain) (ν : ℝ) (k : ℤ)
    (ωk φk θk : ℝ → ℂ) : ℝ :=
  yInnerRe D ωk (fun y ↦ I * (k : ℂ) * θk y) + ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
    yInnerRe D (dyFun ωk) (fun y ↦ I * (k : ℂ) * dyFun θk y) - 5 * |(k : ℝ)|⁻¹ * yInnerRe D
    (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y) (fun y ↦ I * (k : ℂ) * θk y) - (5 / 2 : ℝ) *
    |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ I * (k : ℂ) * ωk y) (fun y ↦ I * (k : ℂ) * θk y) + 100 *
    ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y)
    (fun y ↦ I * (k : ℂ) * θk y) - 200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
    yInnerRe D φk (fun y ↦ I * (k : ℂ) * θk y)

theorem modeOmegaBuoyancyTerm_def (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ωk φk θk : ℝ → ℂ) :
    modeOmegaBuoyancyTerm D ν k ωk φk θk = yInnerRe D ωk (fun y ↦ I * (k : ℂ) * θk y) +
      ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D (dyFun ωk) (fun y ↦ I * (k : ℂ) *
      dyFun θk y) - 5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
      (fun y ↦ I * (k : ℂ) * θk y) - (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ I * (k : ℂ) *
      ωk y) (fun y ↦ I * (k : ℂ) * θk y) + 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ I * (k : ℂ) * θk y) - 200 *
      ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D φk (fun y ↦ I * (k : ℂ) * θk y) :=
  by rfl

/-- Convective forcing sum `C₁ + ... + C₆` (`J₇..J₁₂` mode terms) in `\eqref{4.63}`. -/
noncomputable def modeOmegaConvectiveTerm (D : VerticalDomain) (ν : ℝ) (k : ℤ)
    (ωk φk Nω : ℝ → ℂ) : ℝ :=
  -yInnerRe D ωk Nω - ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D (dyFun ωk)
    (dyFun Nω) + 5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y) Nω +
    (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ I * (k : ℂ) * ωk y) Nω - 100 *
    ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) Nω +
    200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D φk Nω

theorem modeOmegaConvectiveTerm_def (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ωk φk Nω : ℝ → ℂ) :
    modeOmegaConvectiveTerm D ν k ωk φk Nω = -yInnerRe D ωk Nω - ν ^ (1 / 2 : ℝ) *
      |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D (dyFun ωk) (dyFun Nω) + 5 * |(k : ℝ)|⁻¹ * yInnerRe D
      (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y) Nω + (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D
      (fun y ↦ I * (k : ℂ) * ωk y) Nω - 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) Nω + 200 * ν ^ (-(1 / 2 : ℝ)) *
      |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D φk Nω := by rfl

/-- Exact time derivative of `modeOmegaEnergy D ν k (ωk t) (φk t)` from Lemma 4.2. -/
noncomputable def modeOmegaEnergyDeriv (D : VerticalDomain) (ν : ℝ) (k : ℤ)
    (ωk φk θk Nω : ℝ → ℂ) : ℝ :=
  (-ν * modeGradSq D k ωk + yInnerRe D ωk (fun y ↦ I * (k : ℂ) * θk y - Nω y)) +
    ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * (-ν * modeGradSq D k (dyFun ωk) - 2 * yInnerRe D
    (dyFun ωk) (fun y ↦ I * (k : ℂ) * (y : ℂ) * ωk y) + yInnerRe D (dyFun ωk) (fun y ↦
    I * (k : ℂ) * dyFun θk y - dyFun Nω y)) + (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * (-2 * |(k : ℝ)| ^ 2 *
    yNormSq D (fun y ↦ (y : ℂ) * ωk y) - 4 * |(k : ℝ)| ^ 2 * yNormSq D (dyFun φk) - 2 * ν *
    yInnerRe D (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y) (modeLap k ωk) - 2 * yInnerRe D
    (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y) (fun y ↦ I * (k : ℂ) * θk y - Nω y) - yInnerRe D
    (fun y ↦ I * (k : ℂ) * ωk y) (fun y ↦ I * (k : ℂ) * θk y - Nω y) + 2 * |(k : ℝ)| ^ 2 *
    D.channelBdrySq (dyFun φk)) + 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * (ν *
    yNormSq D ωk - ν * weightedModeGradSq D k ωk - 4 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun φk y)
    (fun y ↦ I * (k : ℂ) * φk y) + yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦
    I * (k : ℂ) * θk y - Nω y)) + 200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * (-ν *
    yNormSq D ωk + 2 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun φk y) (fun y ↦ I * (k : ℂ) * φk y) -
    yInnerRe D φk (fun y ↦ I * (k : ℂ) * θk y - Nω y))

theorem modeOmegaEnergyDeriv_def (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ωk φk θk Nω : ℝ → ℂ) :
    modeOmegaEnergyDeriv D ν k ωk φk θk Nω = (-ν * modeGradSq D k ωk + yInnerRe D ωk
      (fun y ↦ I * (k : ℂ) * θk y - Nω y)) + ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      (-ν * modeGradSq D k (dyFun ωk) - 2 * yInnerRe D (dyFun ωk) (fun y ↦ I * (k : ℂ) * (y : ℂ) *
      ωk y) + yInnerRe D (dyFun ωk) (fun y ↦ I * (k : ℂ) * dyFun θk y - dyFun Nω y)) + (5 / 2 : ℝ)
      * |(k : ℝ)|⁻¹ * (-2 * |(k : ℝ)| ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * ωk y) - 4 * |(k : ℝ)| ^ 2
      * yNormSq D (dyFun φk) - 2 * ν * yInnerRe D (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
      (modeLap k ωk) - 2 * yInnerRe D (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun ωk y) (fun y ↦
      I * (k : ℂ) * θk y - Nω y) - yInnerRe D (fun y ↦ I * (k : ℂ) * ωk y) (fun y ↦ I * (k : ℂ) *
      θk y - Nω y) + 2 * |(k : ℝ)| ^ 2 * D.channelBdrySq (dyFun φk)) + 100 * ν ^ (-(1 / 2 : ℝ)) *
      |(k : ℝ)| ^ (1 / 2 : ℝ) * (ν * yNormSq D ωk - ν * weightedModeGradSq D k ωk - 4 * yInnerRe D
      (fun y ↦ (y : ℂ) * dyFun φk y) (fun y ↦ I * (k : ℂ) * φk y) + yInnerRe D (fun y ↦
      ((y : ℂ) ^ 2) * ωk y) (fun y ↦ I * (k : ℂ) * θk y - Nω y)) + 200 * ν ^ (-(1 / 2 : ℝ)) *
      |(k : ℝ)| ^ (1 / 2 : ℝ) * (-ν * yNormSq D ωk + 2 * yInnerRe D (fun y ↦ (y : ℂ) * dyFun φk y)
      (fun y ↦ I * (k : ℂ) * φk y) - yInnerRe D φk (fun y ↦ I * (k : ℂ) * θk y - Nω y)) := by rfl

private theorem modeOmegaEnergy_hasDerivWithinAt {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ modeOmegaEnergy D ν k (ωk s) (φk s))
      (modeOmegaEnergyDeriv D ν k (ωk t) (φk t) (θk t) (Nω t)) (Set.Ici 0) t :=
  (((((modeOmegaEnergy_eq_4_46 hmode ht).add ((modeOmegaEnergy_eq_4_47 hmode ht).const_mul
    (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ))))).add ((modeOmegaEnergy_eq_4_48 hmode
    ht).const_mul ((5 / 2 : ℝ) * |(k : ℝ)|⁻¹))).add ((modeOmegaEnergy_eq_4_49 hmode ht).const_mul
    (100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ)))).add ((modeOmegaEnergy_eq_4_50 hmode
    ht).const_mul (200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ)))).congr
    (fun _ _ ↦ by dsimp only [Pi.add_apply]; rw [modeOmegaEnergy_def]; ring)
    (by dsimp only [Pi.add_apply]; rw [modeOmegaEnergy_def]; ring) |>.congr_deriv
    (by rw [modeOmegaEnergyDeriv_def])

private theorem modeOmegaEnergyDeriv_identity {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) : modeOmegaEnergyDeriv D ν k (ωk t) (φk t) (θk t) (Nω t) =
      -ν * modeGradSq D k (ωk t) - ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        modeGradSq D k (dyFun (ωk t)) - 5 * |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ωk t y) -
        10 * |(k : ℝ)| * yNormSq D (dyFun (φk t)) - 100 * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ)
        * (weightedModeGradSq D k (ωk t) + yNormSq D (ωk t)) - 2 * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^
        (-(1 / 2 : ℝ)) * yInnerRe D (dyFun (ωk t)) (fun y ↦ I * (k : ℂ) * (y : ℂ) * ωk t y) -
        5 * ν * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ I * (k : ℂ) * (y : ℂ) * dyFun (ωk t) y)
        (modeLap k (ωk t)) + 5 * |(k : ℝ)| * D.channelBdrySq (dyFun (φk t)) +
        modeOmegaBuoyancyTerm D ν k (ωk t) (φk t) (θk t) + modeOmegaConvectiveTerm D ν k (ωk t)
        (φk t) (Nω t) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmode.hk)
  have hν32 : ν ^ (1 / 2 : ℝ) * ν = ν ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add_one hν.ne']; norm_num
  have hν12 : ν ^ (-(1 / 2 : ℝ)) * ν = ν ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hν.ne']; norm_num
  have hkk : |(k : ℝ)|⁻¹ * |(k : ℝ)| ^ 2 = |(k : ℝ)| := by field_simp [hk_pos.ne']
  let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht; let regθ := hmode.reg_θ t ht
  have hs : ∀ (ψ : ℝ → ℂ), MemLp ψ 2 D.measure → yInnerRe D ψ (fun y ↦ I * (k : ℂ) * θk t y -
      Nω t y) = yInnerRe D ψ (fun y ↦ I * (k : ℂ) * θk t y) - yInnerRe D ψ (Nω t) := fun ψ hψ ↦
    yInnerRe_sub_right hψ (regθ.memLp_g.const_mul (I * (k : ℂ))) (hmode.memLp_Nω t ht)
  rw [modeOmegaEnergyDeriv_def, hs _ regω.memLp_g, yInnerRe_sub_right regω.memLp_dy
      (regθ.memLp_dy.const_mul (I * (k : ℂ))) (hmode.memLp_dy_Nω t ht), hs _ (memLp_I_mul_y k
      regω.memLp_y_dy), hs _ (regω.memLp_g.const_mul (I * (k : ℂ))), hs _ regω.memLp_y2_g,
    hs _ regφ.memLp_g, modeOmegaBuoyancyTerm_def, modeOmegaConvectiveTerm_def]
  linear_combination -(↑|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun (ωk t))) * hν32 -
    (100 * |(k : ℝ)| ^ (1 / 2 : ℝ) * (weightedModeGradSq D k (ωk t) + yNormSq D (ωk t))) * hν12 -
    (5 * yNormSq D (fun y ↦ (y : ℂ) * ωk t y) + 10 * yNormSq D (dyFun (φk t)) -
      5 * D.channelBdrySq (dyFun (φk t))) * hkk

private theorem rpow_sq_real {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]

private theorem linear_bound_4_61_gen {D : VerticalDomain} {ν : ℝ} {k : ℤ} {g h : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hg : MemLp g 2 D.measure) (hh : MemLp h 2 D.measure) : -2 * ν ^
      (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yInnerRe D g (fun y ↦ I * (k : ℂ) * h y) ≤
      (1 / 2 : ℝ) * ν * yNormSq D g + 2 * |(k : ℝ)| * yNormSq D h := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hnorm : yNorm D (fun y ↦ I * (k : ℂ) * h y) = |(k : ℝ)| * yNorm D h := by
    rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def, show (fun y : ℝ ↦ ‖I * (k : ℂ) * h y‖ ^ 2) =
      fun y ↦ |(k : ℝ)| ^ 2 * ‖h y‖ ^ 2 from funext fun y ↦ by rw [norm_mul, norm_mul, norm_I,
        one_mul, norm_intCast, mul_pow], integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hk_pos.le]
  let a := ν ^ (1 / 2 : ℝ) * yNorm D g; let b := |(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D h
  have ha2 : a ^ 2 = ν * yNormSq D g := by
    dsimp [a]; rw [mul_pow, rpow_sq_real hν.le, sq_yNorm]; norm_num
  have hb2 : b ^ 2 = |(k : ℝ)| * yNormSq D h := by
    dsimp [b]; rw [mul_pow, rpow_sq_real hk_pos.le, sq_yNorm]; norm_num
  have hkr : |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| = |(k : ℝ)| ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hk_pos.ne']; norm_num
  have hmul := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
    (hnorm ▸ abs_yInnerRe_le_yNorm_mul_yNorm hg (hh.const_mul (I * (k : ℂ)))))
    (by positivity : 0 ≤ 2 * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)))
  have heq : 2 * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * (yNorm D g * (|(k : ℝ)| *
      yNorm D h)) = 2 * (a * b) := by
    dsimp [a, b]; linear_combination (2 * ν ^ (1 / 2 : ℝ) * yNorm D g * yNorm D h) * hkr
  nlinarith [sq_nonneg (a - 2 * b), ha2, hb2]

private theorem linear_bound_4_62 {D : VerticalDomain} {ν : ℝ} {k : ℤ} {g : ℝ → ℂ} (hν : 0 < ν)
    (hk : k ≠ 0) (reg : ModeProfileRegular D g) : -5 * ν * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦
      I * (k : ℂ) * (y : ℂ) * dyFun g y) (modeLap k g) ≤ (1 / 2 : ℝ) * ν ^ (3 / 2 : ℝ) *
      |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun g) + 50 * ν ^ (1 / 2 : ℝ) *
      |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k g := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hcs := abs_yInnerRe_modeLap_I_mul_y_dyFun_le (k := k) reg; rw [yInnerRe_comm] at hcs
  set s1 := Real.sqrt (modeGradSq D k (dyFun g)); set s2 := Real.sqrt (weightedModeGradSq D k g)
  let a := ν ^ (3 / 4 : ℝ) * |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * s1
  let b := ν ^ (1 / 4 : ℝ) * |(k : ℝ)| ^ (1 / 4 : ℝ) * s2
  have ha2 : a ^ 2 = ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun g) := by
    dsimp [a]; rw [mul_pow, mul_pow, rpow_sq_real hν.le, rpow_sq_real hk_pos.le,
      Real.sq_sqrt (modeGradSq_nonneg D k (dyFun g))]; norm_num
  have hb2 : b ^ 2 = ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k g := by
    dsimp [b]; rw [mul_pow, mul_pow, rpow_sq_real hν.le, rpow_sq_real hk_pos.le,
      Real.sq_sqrt (weightedModeGradSq_nonneg D k g)]; norm_num
  have hab : a * b = ν * s1 * s2 := by
    calc a * b = (ν ^ (3 / 4 : ℝ) * ν ^ (1 / 4 : ℝ)) * (|(k : ℝ)| ^ (-(1 / 4 : ℝ)) *
          |(k : ℝ)| ^ (1 / 4 : ℝ)) * s1 * s2 := by dsimp [a, b]; ring
      _ = _ := by rw [← Real.rpow_add hν, ← Real.rpow_add hk_pos]; norm_num
  have hmul := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hcs)
    (by positivity : 0 ≤ 5 * ν * |(k : ℝ)|⁻¹)
  have heq : 5 * ν * |(k : ℝ)|⁻¹ * (|(k : ℝ)| * s1 * s2) = 5 * (a * b) := by
    rw [hab]; linear_combination (5 * ν * s1 * s2) * (inv_mul_cancel₀ hk_pos.ne')
  nlinarith [sq_nonneg (a - 5 * b), ha2, hb2]

private theorem memLp_channel_mul_bound {f : ℝ → ℂ} (p : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp_cont : Continuous p) (hp_bd : ∀ y ∈ Icc (-1 : ℝ) 1, |p y| ≤ C)
    (hf : MemLp f 2 VerticalDomain.channel.measure) :
    MemLp (fun y ↦ (p y : ℂ) * f y) 2 VerticalDomain.channel.measure := by
  refine (hf.norm.const_mul C).mono ((continuous_ofReal.comp hp_cont).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [norm_mul, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hp_bd y hy) (norm_nonneg _)
private theorem memLp_ch_y {f : ℝ → ℂ} (hf : MemLp f 2 VerticalDomain.channel.measure) :
    MemLp (fun y : ℝ ↦ (y : ℂ) * f y) 2 VerticalDomain.channel.measure :=
  memLp_channel_mul_bound (fun y ↦ y) 1 zero_le_one (by fun_prop) (fun _ hy ↦ abs_le.mpr hy) hf
private theorem yNormSq_channel_mul_le_of_le_one {f : ℝ → ℂ} (p : ℝ → ℝ) (hp_cont : Continuous p)
    (hp_bd : ∀ y ∈ Icc (-1 : ℝ) 1, |p y| ≤ 1) (hf : MemLp f 2 VerticalDomain.channel.measure) :
    yNormSq .channel (fun y ↦ (p y : ℂ) * f y) ≤ yNormSq .channel f := by
  rw [yNormSq_def, yNormSq_def]; refine integral_mono_ae (integrable_norm_sq_of_memLp
    (memLp_channel_mul_bound p 1 zero_le_one hp_cont hp_bd hf)) (integrable_norm_sq_of_memLp hf) ?_
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [norm_mul, norm_real, Real.norm_eq_abs, sq_le_sq, abs_of_nonneg (mul_nonneg (abs_nonneg _)
    (norm_nonneg _)), abs_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp_bd y hy)
private theorem yInnerRe_self_sub_mul_sq {D : VerticalDomain} (c : ℝ) {g : ℝ → ℂ}
    (hg : MemLp g 2 D.measure) (hyg : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure) :
    yInnerRe D g (fun y ↦ ((1 - c * y ^ 2 : ℝ) : ℂ) * g y) = yNormSq D g -
      c * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) := by
  have hfn : (fun y : ℝ ↦ g y * starRingEnd ℂ (((1 - c * y ^ 2 : ℝ) : ℂ) * g y)) =
      fun y : ℝ ↦ ((‖g y‖ ^ 2 - c * ‖(y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    have hc : g y * starRingEnd ℂ (g y) = ((‖g y‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; norm_cast
    rw [map_mul, conj_ofReal, mul_left_comm, hc, norm_mul, norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]; push_cast; ring
  rw [yInnerRe_apply, yInner_def, hfn, integral_complex_ofReal, ofReal_re, integral_sub
    (integrable_norm_sq_of_memLp hg) ((integrable_norm_sq_of_memLp hyg).const_mul c),
    integral_const_mul, ← yNormSq_def, ← yNormSq_def]

private theorem channel_one_sub_sq_ibp {g : ℝ → ℂ} (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.channel.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure) : 2 * yInnerRe .channel (fun y ↦
      ((1 - y ^ 2 : ℝ) : ℂ) * ((y : ℂ) * dyFun g y)) g = 3 * yNormSq .channel (fun y : ℝ ↦
      (y : ℂ) * g y) - yNormSq .channel g := by
  have hp_lp := memLp_channel_mul_bound (fun y ↦ y - y ^ 3) 2 (by norm_num) (by fun_prop)
    (fun y hy ↦ (abs_sub y (y ^ 3)).trans (by linarith [abs_le.mpr hy,
      show |y ^ 3| ≤ 1 from (abs_pow y 3).symm ▸ pow_le_one₀ (abs_nonneg y) (abs_le.mpr hy)])) hg
  have hq_lp := memLp_channel_mul_bound (fun y ↦ 1 - 3 * y ^ 2) 4 (by norm_num) (by fun_prop)
    (fun y hy ↦ abs_le.mpr ⟨by nlinarith [hy.1, hy.2], by nlinarith [sq_nonneg y]⟩) hg
  have hr_lp := memLp_channel_mul_bound (fun y ↦ 1 - y ^ 2) 1 zero_le_one (by fun_prop)
    (fun y hy ↦ abs_le.mpr ⟨by nlinarith [hy.1, hy.2], by nlinarith [sq_nonneg y]⟩) (memLp_ch_y hdy)
  have hpoly_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ (z : ℂ) - (z : ℂ) ^ 3)
      ((1 - 3 * y ^ 2 : ℝ) : ℂ) y := fun y ↦
    ((hasDerivAt_ofReal_c y).fun_sub ((hasDerivAt_ofReal_c y).fun_pow 3)).congr_deriv
      (by push_cast; ring)
  have hdy_vp : dyFun (fun y ↦ ((y - y ^ 3 : ℝ) : ℂ) * g y) = fun y ↦ ((1 - 3 * y ^ 2 : ℝ) : ℂ) *
      g y + ((1 - y ^ 2 : ℝ) : ℂ) * ((y : ℂ) * dyFun g y) := funext fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ ((z - z ^ 3 : ℝ) : ℂ) * g z) _ y := ((hpoly_d y).fun_mul
      (hg_diff y).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by push_cast; rfl)
    rw [dyFun_apply, hd.deriv, ← dyFun_apply g y]; push_cast; ring
  have hibp := yInnerRe_dyFun_left hg_diff (fun y ↦ by simpa only [ofReal_sub, ofReal_pow] using
      ((hpoly_d y).fun_mul (hg_diff y).hasDerivAt).differentiableAt) hg hp_lp hdy
    (hdy_vp ▸ memLp_add_fn hq_lp hr_lp) fun y hy ↦ by
      simp only [VerticalDomain.boundarySet_channel, mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> right <;> norm_num
  rw [hdy_vp, yInnerRe_add_right hg hq_lp hr_lp, yInnerRe_self_sub_mul_sq 3 hg (memLp_ch_y hg),
    yInnerRe_comm .channel g _, ← yInnerRe_mul_ofReal_shift .channel (fun y ↦ y - y ^ 3),
    show (fun y : ℝ ↦ ((y - y ^ 3 : ℝ) : ℂ) * dyFun g y) = fun y : ℝ ↦ ((1 - y ^ 2 : ℝ) : ℂ) *
      ((y : ℂ) * dyFun g y) from funext fun _ ↦ by push_cast; ring] at hibp; linarith

private theorem channel_coercivity_bound {k : ℤ} (hk : k ≠ 0) {φ ω : ℝ → ℂ}
    (reg_φ : ModeProfileRegular .channel φ) (reg_ω : ModeProfileDecay .channel ω)
    (hpoiss : ∀ y ∈ VerticalDomain.channel.domainSet, modeLap k φ y = ω y) :
    (1 / 2 : ℝ) * (yNormSq .channel (fun y : ℝ ↦ (y : ℂ) * ω y) + modeGradSq .channel k φ) ≤
      3 * yNormSq .channel (fun y : ℝ ↦ (y : ℂ) * ω y - dyFun φ y) +
        5 * (k : ℝ) ^ 2 * yNormSq .channel φ := by
  let r : ℝ → ℂ := fun y ↦ (y : ℂ) * ω y - dyFun φ y; let yφ : ℝ → ℂ := fun y ↦ (y : ℂ) * φ y
  let qφ : ℝ → ℂ := fun y ↦ ((1 - y ^ 2 : ℝ) : ℂ) * dyFun φ y
  have hr_lp : MemLp r 2 VerticalDomain.channel.measure := reg_ω.memLp_y_g.sub reg_φ.memLp_dy
  have hyφ_lp := memLp_ch_y reg_φ.memLp_g
  have h1y_bd : ∀ y ∈ Icc (-1 : ℝ) 1, |1 - y ^ 2| ≤ 1 :=
    fun y hy ↦ abs_le.mpr ⟨by nlinarith [hy.1, hy.2], by nlinarith [sq_nonneg y]⟩
  have h1y_lp : MemLp qφ 2 VerticalDomain.channel.measure := memLp_channel_mul_bound
    (fun y ↦ 1 - y ^ 2) 1 zero_le_one (by fun_prop) h1y_bd reg_φ.memLp_dy
  have hy2_dyy_lp := memLp_y_dyyFun_of_modeLap reg_φ reg_ω.memLp_y_g hpoiss
  have hsub_lp := memLp_sub_fn hy2_dyy_lp (reg_φ.memLp_y_g.const_mul (((k : ℝ) ^ 2 : ℝ) : ℂ))
  have hr_split : ∀ (ψ : ℝ → ℂ), MemLp ψ 2 VerticalDomain.channel.measure →
      yInnerRe .channel r ψ = yInnerRe .channel (fun y ↦ (y : ℂ) * dyyFun φ y) ψ -
        (k : ℝ) ^ 2 * yInnerRe .channel yφ ψ - yInnerRe .channel (dyFun φ) ψ := fun ψ hψ ↦ by
    have hr_eq : ∀ y ∈ VerticalDomain.channel.domainSet, r y = (y : ℂ) * dyyFun φ y -
        (((k : ℝ) ^ 2 : ℝ) : ℂ) * yφ y - dyFun φ y := fun y hy ↦ by
      have h := hpoiss y hy; rw [modeLap_apply] at h; dsimp only [r, yφ]; rw [← h]; push_cast; ring
    rw [yInnerRe_congr_domainSet hr_eq (fun _ _ ↦ rfl), yInnerRe_sub_left hsub_lp reg_φ.memLp_dy hψ,
      yInnerRe_sub_left hy2_dyy_lp (reg_φ.memLp_y_g.const_mul _) hψ, yInnerRe_const_mul_left]
  have hid1 : yNormSq .channel (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) + (k : ℝ) ^ 2 *
      yNormSq .channel yφ = (3 / 2 : ℝ) * yNormSq .channel φ - yInnerRe .channel r yφ := by
    have hml := yInnerRe_y_sq_mul_modeLap (k := 0) reg_φ
    rw [show modeLap 0 φ = dyyFun φ from funext fun _ ↦ by simp [modeLap_apply], show
      weightedModeGradSq .channel 0 φ = yNormSq .channel (fun y ↦ (y : ℂ) * dyFun φ y) by
      simp [weightedModeGradSq_def]] at hml
    have ha : yInnerRe .channel (fun y ↦ (y : ℂ) * dyyFun φ y) yφ = yNormSq .channel φ -
        yNormSq .channel (fun y ↦ (y : ℂ) * dyFun φ y) := by
      rw [yInnerRe_mul_ofReal_shift .channel (fun y ↦ y), yInnerRe_comm, show (fun y : ℝ ↦
        (y : ℂ) * yφ y) = fun y : ℝ ↦ ((y : ℂ) ^ 2) * φ y from funext fun _ ↦ by
        dsimp [yφ]; ring, hml]
    rw [hr_split _ hyφ_lp, yInnerRe_self_eq_yNormSq, ha, yInnerRe_comm .channel (dyFun φ),
      yInnerRe_y_mul_dyFun reg_φ.diff_g reg_φ.memLp_g reg_φ.memLp_y_g reg_φ.memLp_dy
        reg_φ.bdry_zero]; ring
  have hid2 : yInnerRe .channel r qφ = -(3 / 2 : ℝ) * yNormSq .channel (dyFun φ) + (5 / 2 : ℝ) *
      yNormSq .channel (fun y ↦ (y : ℂ) * dyFun φ y) + (1 / 2 : ℝ) * (k : ℝ) ^ 2 *
      yNormSq .channel φ - (3 / 2 : ℝ) * (k : ℝ) ^ 2 * yNormSq .channel yφ := by
    have ha : yInnerRe .channel (fun y ↦ (y : ℂ) * dyyFun φ y) qφ = (3 / 2 : ℝ) * yNormSq .channel
        (fun y ↦ (y : ℂ) * dyFun φ y) - (1 / 2 : ℝ) * yNormSq .channel (dyFun φ) := by
      rw [← yInnerRe_mul_ofReal_shift .channel (fun y ↦ 1 - y ^ 2), ← dyFun_dyFun φ]
      linarith [channel_one_sub_sq_ibp reg_φ.diff_dy reg_φ.memLp_dy
        (dyFun_dyFun φ ▸ reg_φ.memLp_dyy)]
    have hb : yInnerRe .channel yφ qφ =
        (3 / 2 : ℝ) * yNormSq .channel yφ - (1 / 2 : ℝ) * yNormSq .channel φ := by
      rw [yInnerRe_mul_ofReal_shift .channel (fun y ↦ y), yInnerRe_comm .channel φ, show (fun y : ℝ
        ↦ (y : ℂ) * qφ y) = fun y ↦ ((1 - y ^ 2 : ℝ) : ℂ) * ((y : ℂ) * dyFun φ y) from
        funext fun _ ↦ by dsimp [qφ]; ring]; dsimp only [yφ]
      linarith [channel_one_sub_sq_ibp reg_φ.diff_g reg_φ.memLp_g reg_φ.memLp_dy]
    have hc := yInnerRe_self_sub_mul_sq 1 reg_φ.memLp_dy reg_φ.memLp_y_dy
    simp only [one_mul] at hc; rw [hr_split _ h1y_lp, ha, hb]; change _ - _ - yInnerRe .channel
      (dyFun φ) (fun y ↦ ((1 - y ^ 2 : ℝ) : ℂ) * dyFun φ y) = _; rw [hc]; ring
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    nlinarith [sq_abs (k : ℝ), (by exact_mod_cast Int.one_le_abs hk : (1 : ℝ) ≤ |(k : ℝ)|)]
  have h1y_norm : yNorm .channel qφ ≤ yNorm .channel (dyFun φ) := by
    rw [yNorm_def, yNorm_def]; exact Real.sqrt_le_sqrt (yNormSq_channel_mul_le_of_le_one
      (fun y ↦ 1 - y ^ 2) (by fun_prop) h1y_bd reg_φ.memLp_dy)
  have hcs1 := (neg_le_abs _).trans (abs_yInnerRe_le_yNorm_mul_yNorm hr_lp hyφ_lp)
  have hcs2 := (neg_le_abs _).trans ((abs_yInnerRe_le_yNorm_mul_yNorm hr_lp h1y_lp).trans
    (mul_le_mul_of_nonneg_left h1y_norm (yNorm_nonneg _ _)))
  have hcs3 := (le_abs_self _).trans (abs_yInnerRe_le_yNorm_mul_yNorm hr_lp reg_φ.memLp_dy)
  have hyω_eq : yNormSq .channel (fun y : ℝ ↦ (y : ℂ) * ω y) = yNormSq .channel r +
      2 * yInnerRe .channel r (dyFun φ) + yNormSq .channel (dyFun φ) := by
    rw [show (fun y : ℝ ↦ (y : ℂ) * ω y) = fun y ↦ r y + dyFun φ y from funext fun _ ↦ by
      dsimp [r]; ring]; exact yNormSq_add_eq hr_lp reg_φ.memLp_dy
  have hy1 : (5 / 2 : ℝ) * (yNorm .channel r * yNorm .channel yφ) ≤
      (25 / 64 : ℝ) * yNormSq .channel r + 4 * yNormSq .channel yφ := by
    nlinarith [sq_nonneg (2 * yNorm .channel yφ - (5 / 8 : ℝ) * yNorm .channel r),
      sq_yNorm .channel r, sq_yNorm .channel yφ]
  have hy2 : yNorm .channel r * yNorm .channel (dyFun φ) ≤
      yNormSq .channel r + (1 / 4 : ℝ) * yNormSq .channel (dyFun φ) := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * yNorm .channel (dyFun φ) - yNorm .channel r),
      sq_yNorm .channel r, sq_yNorm .channel (dyFun φ)]
  rw [modeGradSq_def]
  linarith [yNormSq_nonneg .channel r, mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg .channel φ),
    le_mul_of_one_le_left (yNormSq_nonneg .channel φ) hk1,
    le_mul_of_one_le_left (yNormSq_nonneg .channel yφ) hk1]

private theorem omega_diss_tail_nonneg (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ω : ℝ → ℂ)
    (hν : 0 ≤ ν) : 0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω ∧
    0 ≤ ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ω) ∧
    0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ω :=
  ⟨by positivity [yNormSq_nonneg D ω], by positivity [modeGradSq_nonneg D k (dyFun ω)],
    by positivity [weightedModeGradSq_nonneg D k ω]⟩

private theorem modeOmegaEnergy_linear_le_of_bdry_zero {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) (hB : D.channelBdrySq (dyFun (φk t)) = 0) :
    modeOmegaEnergyDeriv D ν k (ωk t) (φk t) (θk t) (Nω t) +
        (1 / 2 : ℝ) * modeOmegaDissipation D ν k (ωk t) (φk t) ≤
      modeOmegaBuoyancyTerm D ν k (ωk t) (φk t) (θk t) +
        modeOmegaConvectiveTerm D ν k (ωk t) (φk t) (Nω t) := by
  let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht
  have hid := modeOmegaEnergyDeriv_identity hmode hν ht
  have h462 := linear_bound_4_62 hν hmode.hk regω
  have h461 := linear_bound_4_61_gen hν hmode.hk regω.memLp_dy regω.memLp_y_g
  rw [show (fun y : ℝ ↦ I * (k : ℂ) * ((y : ℂ) * ωk t y)) = fun y : ℝ ↦
    I * (k : ℂ) * (y : ℂ) * ωk t y from funext fun _ ↦ by ring] at h461
  have h459 := mul_le_mul_of_nonneg_left (modeStream_4_59 regφ regω.toModeProfileDecay
    (hmode.poisson_eq t ht)) (abs_nonneg (k : ℝ)); rw [sq_abs] at h459
  obtain ⟨hω_nn, hmg_dy_nn, hwmg_nn⟩ := omega_diss_tail_nonneg D ν k (ωk t) hν.le
  have hkω_nn : 0 ≤ ν * ((k : ℝ) ^ 2 * yNormSq D (ωk t)) :=
    mul_nonneg hν.le (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D (ωk t)))
  rw [hid, hB, modeOmegaDissipation_def, modeGradSq_def D k (ωk t), modeGradSq_def D k (φk t)]
  linarith [mul_nonneg (abs_nonneg (k : ℝ)) (yNormSq_nonneg D (dyFun (φk t))),
    mul_nonneg (abs_nonneg (k : ℝ)) (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * ωk t y))]

/-- Pointwise linear mode vorticity energy inequality (`\eqref{4.60}`–`\eqref{4.63}`) with exact
`1 / 2` dissipation coefficient on all three domains `D ∈ {ℝ, [0, ∞), [-1, 1]}`. -/
theorem modeOmegaEnergy_linear_le {D : VerticalDomain} {ν μ : ℝ} {k : ℤ}
    {ωk φk θk Nω Nθ : ℝ → ℝ → ℂ} (hmode : IsSingleModeEvolution D ν μ k ωk φk θk Nω Nθ)
    (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) : ∃ dω : ℝ,
      HasDerivWithinAt (fun s ↦ modeOmegaEnergy D ν k (ωk s) (φk s)) dω (Set.Ici 0) t ∧
      dω + (1 / 2 : ℝ) * modeOmegaDissipation D ν k (ωk t) (φk t) ≤ modeOmegaBuoyancyTerm D ν k
        (ωk t) (φk t) (θk t) + modeOmegaConvectiveTerm D ν k (ωk t) (φk t) (Nω t) := by
  refine ⟨modeOmegaEnergyDeriv D ν k (ωk t) (φk t) (θk t) (Nω t),
    modeOmegaEnergy_hasDerivWithinAt hmode ht, ?_⟩
  cases D with
  | wholeLine =>
      exact modeOmegaEnergy_linear_le_of_bdry_zero hmode hν ht
        (VerticalDomain.channelBdrySq_wholeLine _)
  | halfLine =>
      exact modeOmegaEnergy_linear_le_of_bdry_zero hmode hν ht
        (VerticalDomain.channelBdrySq_halfLine _)
  | channel =>
      let regω := hmode.reg_ω t ht; let regφ := hmode.reg_φ t ht
      let r : ℝ → ℂ := fun y ↦ (y : ℂ) * ωk t y - dyFun (φk t) y
      have hr_lp : MemLp r 2 VerticalDomain.channel.measure := regω.memLp_y_g.sub regφ.memLp_dy
      have hid := modeOmegaEnergyDeriv_identity hmode hν ht
      have h462 := linear_bound_4_62 hν hmode.hk regω
      have hcomm_r : yInnerRe .channel (dyFun (ωk t)) (fun y ↦ I * (k : ℂ) * (y : ℂ) * ωk t y) =
          yInnerRe .channel (dyFun (ωk t)) (fun y ↦ I * (k : ℂ) * r y) := by
        rw [show (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ) * ωk t y) = fun y ↦ I * (k : ℂ) * r y +
            I * (k : ℂ) * dyFun (φk t) y from funext fun _ ↦ by dsimp [r]; ring,
          yInnerRe_add_right regω.memLp_dy (hr_lp.const_mul _) (regφ.memLp_dy.const_mul _),
          yInnerRe_comm .channel (dyFun (ωk t)) (fun y ↦ I * (k : ℂ) * dyFun (φk t) y),
          yInnerRe_I_mul_dyFun_phi_dyFun_omega regφ regω (hmode.poisson_eq t ht), add_zero]
      have h461 := hcomm_r ▸ linear_bound_4_61_gen hν hmode.hk regω.memLp_dy hr_lp
      have h461' : (1 / 2 : ℝ) * ν * yNormSq .channel (dyFun (ωk t)) ≤
          (1 / 2 : ℝ) * ν * modeGradSq .channel k (ωk t) := by
        rw [modeGradSq_def]
        nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg .channel (ωk t)), hν.le]
      have hid_r : yNormSq .channel (fun y ↦ (y : ℂ) * ωk t y) + 2 * yNormSq .channel
          (dyFun (φk t)) - VerticalDomain.channel.channelBdrySq (dyFun (φk t)) =
          yNormSq .channel r + (k : ℝ) ^ 2 * yNormSq .channel (φk t) := by
        have hsub := yNormSq_sub_eq regω.memLp_y_g regφ.memLp_dy
        have h2 := yInnerRe_dyFun_phi_y_mul_omega regφ regω.toModeProfileDecay
          (hmode.poisson_eq t ht)
        rw [yInnerRe_comm] at h2; change yNormSq .channel r = _ at hsub; linarith
      have hcoerc := mul_le_mul_of_nonneg_left (channel_coercivity_bound hmode.hk regφ
        regω.toModeProfileDecay (hmode.poisson_eq t ht)) (abs_nonneg (k : ℝ))
      have hid_r' := congrArg (fun z : ℝ ↦ 5 * |(k : ℝ)| * z) hid_r
      obtain ⟨hω_nn, hmg_dy_nn, hwmg_nn⟩ := omega_diss_tail_nonneg .channel ν k (ωk t) hν.le
      have hmg_ω_nn := mul_nonneg hν.le (modeGradSq_nonneg .channel k (ωk t))
      rw [hid, modeOmegaDissipation_def]; linarith

/-! ### 4. Time-Weighted Summation (`\eqref{4.63}` and `\eqref{4.64}`) -/

/-- Time derivative of `nonzeroOmegaEnergy` on `[0, ∞)` via Lemma 4.2 modewise derivatives. -/
theorem hasDerivWithinAt_nonzeroOmegaEnergy {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergyDeriv D ν k.1
      (xMode (ω t) k.1) (xMode (φ t) k.1) (xMode (θ t) k.1)
      (modeAdvect (xMode (φ t)) (xMode (ω t)) k.1)) ∧
      HasDerivWithinAt (fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
        (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) *
            nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
          Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergyDeriv D ν k.1 (xMode (ω t) k.1)
              (xMode (φ t) k.1) (xMode (θ t) k.1) (modeAdvect (xMode (φ t)) (xMode (ω t)) k.1))
        (Set.Ici 0) t := by
  let ωt := xMode (ω t); let φt := xMode (φ t); let θt := xMode (θ t); let Nω := modeAdvect φt ωt
  obtain ⟨dω, hdω_k, hdω_sum, hdω_tsum⟩ := hsol.hasDerivAt_unweighted_omegaEnergy t ht
  have heq_fn : (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * dω k.1) = fun k ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergyDeriv D ν k.1 (ωt k.1) (φt k.1) (θt k.1) (Nω k.1) :=
    funext fun k ↦ by
      have hu := ((hdω_k k.1 k.2).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici (0 : ℝ) t ht)).symm.trans ((modeOmegaEnergy_hasDerivWithinAt
        (hsol.isSingleModeEvolution k.2) ht).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht))
      rw [hu]
  rw [heq_fn] at hdω_sum hdω_tsum; refine ⟨hdω_sum, ?_⟩
  set α := 2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ)
  have hexp : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t :=
    (((hasDerivAt_id t).const_mul α).congr_deriv (mul_one _)).exp
  refine (((hexp.mul hdω_tsum).hasDerivWithinAt (s := Set.Ici 0)).congr
    (fun s _ ↦ by dsimp only [α, Pi.mul_apply]; rw [nonzeroOmegaEnergy_def])
    (by dsimp only [α, Pi.mul_apply]; rw [nonzeroOmegaEnergy_def])).congr_deriv
    (by dsimp only [α]; rw [nonzeroOmegaEnergy_def]; ring)

/-- Time-weighted nonzero-mode vorticity linear balance (`\eqref{4.63}` + `\eqref{4.64}`)
on all three vertical domains `D`, leaving exact `(7 / 16 : ℝ)` dissipation coefficient. -/
theorem nonzeroOmegaEnergy_linear_balance {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) {t : ℝ} (ht : 0 ≤ t)
    (hsum_rhs : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      (modeOmegaBuoyancyTerm D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1) (xMode (θ t) k.1) +
        modeOmegaConvectiveTerm D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)
          (modeAdvect (xMode (φ t)) (xMode (ω t)) k.1))) :
    ∃ S_ω : ℝ,
      HasDerivWithinAt (fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
        S_ω (Set.Ici 0) t ∧
      S_ω + (7 / 16 : ℝ) * nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
        Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * (modeOmegaBuoyancyTerm D ν k.1 (xMode (ω t) k.1)
            (xMode (φ t) k.1) (xMode (θ t) k.1) + modeOmegaConvectiveTerm D ν k.1
            (xMode (ω t) k.1) (xMode (φ t) k.1) (modeAdvect (xMode (φ t)) (xMode (ω t)) k.1)) := by
  let ωt := xMode (ω t); let φt := xMode (φ t); let θt := xMode (θ t); let Nω := modeAdvect φt ωt
  obtain ⟨hd_sum, hderiv⟩ := hasDerivWithinAt_nonzeroOmegaEnergy (δ₀ := δ₀) hsol ht
  refine ⟨_, hderiv, ?_⟩
  have hD_sum := hsol.summable_modeOmegaDissipation t ht
  have hpt : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergyDeriv D ν k.1
      (ωt k.1) (φt k.1) (θt k.1) (Nω k.1) + (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) *
      modeOmegaDissipation D ν k.1 (ωt k.1) (φt k.1)) ≤ |(k.1 : ℝ)| ^ (2 * m) *
      (modeOmegaBuoyancyTerm D ν k.1 (ωt k.1) (φt k.1) (θt k.1) +
        modeOmegaConvectiveTerm D ν k.1 (ωt k.1) (φt k.1) (Nω k.1)) := fun k ↦ by
    obtain ⟨dω, hdω, hle⟩ := modeOmegaEnergy_linear_le (hsol.isSingleModeEvolution k.2) hν ht
    rw [(hdω.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)).symm.trans
      ((modeOmegaEnergy_hasDerivWithinAt (hsol.isSingleModeEvolution k.2) ht).derivWithin
        (uniqueDiffOn_Ici (0 : ℝ) t ht))] at hle
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ |(k.1 : ℝ)| ^ (2 * m))]
  have hmono := (hd_sum.add (hD_sum.mul_left (1 / 2 : ℝ))).tsum_mono hsum_rhs hpt
  rw [Summable.tsum_add hd_sum (hD_sum.mul_left _), tsum_mul_left] at hmono
  have hexp := mul_le_mul_of_nonneg_left hmono
    (Real.exp_pos (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)).le
  rw [mul_add, ← mul_assoc, mul_comm (Real.exp _) (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ),
    ← nonzeroOmegaDissipation_def] at hexp
  linarith [two_mul_delta_kappa_mul_nonzeroOmegaEnergy_le (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀)
    (t := t) hν hμ hδ_le (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht) hD_sum]

end Papers.arxiv_2610_07598
