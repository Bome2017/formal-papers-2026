module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.MaassPoincareSeries

import PaperLib.NumberTheory.ModularForms.BiharmonicMaass
import Mathlib.Analysis.Calculus.SmoothSeries
import Papers.arxiv_2607_19427.MaassPoincareShadow
import Papers.arxiv_2607_19427.WeilVanishing
import TauCeti.Analysis.Complex.Sqrt

/-!
# Harmonic Maass–Poincaré Series Regularity and Identification

Section 4 (Part 3b) of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta
lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), proved under standard Lean
axioms:

1. Real $C^1$ regularity on $\mathbb{H}$ (`IsC1OnUpperHalfPlane`) and exact $\bar{\partial}$
   identity connecting `maassPoincareVec` to the vanishing shadow `shadowSeries`.
2. Holomorphy on $\mathbb{H}$ (`mdifferentiable_maassPoincare0Vec`,
   `mdifferentiable_maassPoincare2Vec`).
3. Exact identifications $\mathcal P_0 = P_{-3/2, 8, 0}$ (`Pcal0Vec_eq_maassPoincare0Vec`) and
   $\mathcal P_2 = P_{-3/2, 4, 2}$ (`Pcal2Vec_eq_maassPoincare2Vec`) via vanishing of bounded
   negative-weight vector forms (`eq_zero_of_negThreeHalves_weil_bounded`).

## Main declarations
- `mdifferentiable_maassPoincare0Vec`, `mdifferentiable_maassPoincare2Vec`: weak holomorphy on
  $\mathbb{H}$.
- `Pcal0Vec_eq_maassPoincare0Vec`, `Pcal2Vec_eq_maassPoincare2Vec`: exact identification of
  $\mathcal P_0, \mathcal P_2$ with the Maass–Poincaré series.

## Source correspondence
- `arXiv:2607.19427v1`: `\label{prop:Pexplicit}`, `\label{eq:P-identification}`,
  `\label{eq:shadow-zero}`, `\label{eq:P0}`, `\label{eq:P2}`, `\label{eq:principal-parts}`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset Real Set Topology UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm

public noncomputable section

private lemma sqrt_mul_self_complex (w : ℂ) : Complex.sqrt w * Complex.sqrt w = w := by
  simpa [sq] using Complex.sq_sqrt w

private def dbarCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((2 : ℂ)⁻¹)).restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ ℂ 1 +
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) Complex.I).restrictScalars ℝ).comp
        (ContinuousLinearMap.apply ℝ ℂ Complex.I))

private lemma dbarCLM_apply (L : ℂ →L[ℝ] ℂ) :
    dbarCLM L = (2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I) := by
  simp only [dbarCLM, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, ContinuousLinearMap.apply_apply]; ring

private lemma dbarCLM_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) : dbarCLM (c • L) = c * dbarCLM L := by
  simp only [dbarCLM_apply, smul_apply, smul_eq_mul]; ring

private def cCLM (α : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α).restrictScalars ℝ

private lemma cCLM_apply (α v : ℂ) : cCLM α v = v * α := by simp [cCLM]

private lemma norm_cCLM_le (α : ℂ) : ‖cCLM α‖ ≤ ‖α‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg α) fun v ↦ by
    rw [cCLM_apply, norm_mul, mul_comm]

private lemma norm_smul_clm_le (a : ℂ) (L : ℂ →L[ℝ] ℂ) : ‖a • L‖ ≤ ‖a‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg L)) fun v ↦ by
    rw [smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg a)).trans_eq (by ring)

private lemma hasFDerivAt_of_hasDerivAt {f : ℂ → ℂ} {f' w : ℂ} (hf : HasDerivAt f f' w) :
    HasFDerivAt f (cCLM f') w := hf.hasFDerivAt.restrictScalars ℝ

private lemma dbarCLM_cCLM (α : ℂ) : dbarCLM (cCLM α) = 0 := by
  rw [dbarCLM_apply, cCLM_apply, cCLM_apply]
  linear_combination (2 : ℂ)⁻¹ * α * Complex.I_sq

private lemma dbarCLM_fderiv_mul_of_hasDerivAt {f g : ℂ → ℂ} {f' w : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hf : HasDerivAt f f' w) (hg : HasFDerivAt g L w) :
    dbarCLM (fderiv ℝ (fun z ↦ f z * g z) w) = f w * dbarCLM L := by
  rw [((hasFDerivAt_of_hasDerivAt hf).fun_mul hg).fderiv, map_add, dbarCLM_smul, dbarCLM_smul,
    dbarCLM_cCLM, mul_zero, add_zero]

private lemma dbarCLM_fderiv_ofReal_comp_im {M : ℂ → ℂ} {g : ℝ → ℝ} {α w : ℂ} {g' : ℝ}
    (hM : HasDerivAt M α w) (hg : HasDerivAt g g' (M w).im) :
    dbarCLM (fderiv ℝ (fun z ↦ (g (M z).im : ℂ)) w) =
      (2 : ℂ)⁻¹ * (g' : ℂ) * Complex.I * starRingEnd ℂ α := by
  have h1 : HasFDerivAt (fun z : ℂ ↦ (M z).im) (Complex.imCLM.comp (cCLM α)) w :=
    Complex.imCLM.hasFDerivAt.comp w (hasFDerivAt_of_hasDerivAt hM)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp (M w).im hg.hasFDerivAt
  have hf : fderiv ℝ (fun z ↦ (g (M z).im : ℂ)) w =
      (Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ g')).comp
        (Complex.imCLM.comp (cCLM α)) := (h2.comp w h1).fderiv
  have hconj : starRingEnd ℂ α = (α.re : ℂ) - (α.im : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [hf, dbarCLM_apply, hconj]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply, Complex.imCLM_apply, cCLM_apply, one_mul, smul_eq_mul,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, Complex.ofReal_mul]
  ring_nf; rw [Complex.I_sq]; ring

private lemma dbarUpperHalfPlane_eq_dbarCLM {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane f τ = dbarCLM (fderiv ℝ (f ∘ ofComplex) (τ : ℂ)) := by
  have hd : DifferentiableAt ℝ (f ∘ ofComplex) (τ : ℂ) :=
    (((isC1OnUpperHalfPlane_iff f).mp hf).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).differentiableAt one_ne_zero
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (τ.im : ℂ) * Complex.I) 1 τ.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ.re)).add_const ((τ.im : ℂ) * Complex.I)
  have hy : HasDerivAt (fun y : ℝ ↦ (τ.re : ℂ) + (y : ℂ) * Complex.I) Complex.I τ.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ.im)).mul_const Complex.I).const_add
      (τ.re : ℂ)
  have hτ : (τ.re : ℂ) + (τ.im : ℂ) * Complex.I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
  rw [← hτ] at hd
  have hdx := (hd.hasFDerivAt.comp_hasDerivAt τ.re hx).deriv
  have hdy := (hd.hasFDerivAt.comp_hasDerivAt τ.im hy).deriv
  rw [hτ] at hdx hdy
  rw [dbarUpperHalfPlane_def, dbarCLM_apply]
  dsimp only [Function.comp_def] at hdx hdy ⊢
  rw [hdx, hdy]

private lemma hasDerivAt_whittakerSeed {μ y : ℝ} (hμ : 0 < μ) (hy : 0 < y) :
    HasDerivAt (whittakerSeed μ)
      ((Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
        y ^ (3 / 2 : ℝ) * Real.exp (-(4 * Real.pi * μ * y))) y := by
  have h4pos : 0 < 4 * Real.pi * μ := by positivity
  have hreg := Real.hasDerivAt_regularizedUpperGamma (by norm_num : (0 : ℝ) < 5 / 2)
    (mul_pos h4pos hy)
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * μ * t) (4 * Real.pi * μ) y := by
    simpa using (hasDerivAt_id y).const_mul (4 * Real.pi * μ)
  have hsub := (hasDerivAt_const y (1 : ℝ)).sub (hreg.comp y hlin)
  have hev : (fun t : ℝ ↦ 1 - Real.regularizedUpperGamma (5 / 2) (4 * Real.pi * μ * t)) =ᶠ[𝓝 y]
      whittakerSeed μ := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    rw [whittakerSeed_eq_regularizedGamma hμ.le (Set.mem_Ioi.mp ht).le,
      Real.regularizedUpperGamma_eq_one_sub (by norm_num : (0 : ℝ) < 5 / 2), sub_sub_cancel]
  refine (hsub.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, Real.mul_rpow h4pos.le hy.le, zero_sub,
    neg_mul, neg_neg]
  have hp : (4 * Real.pi * μ) ^ (3 / 2 : ℝ) * (4 * Real.pi * μ) =
      (4 * Real.pi * μ) ^ (5 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (4 * Real.pi * μ)]
    rw [← Real.rpow_add h4pos]; norm_num
  calc (4 * Real.pi * μ) ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) *
        Real.exp (-(4 * Real.pi * μ * y)) / Real.Gamma (5 / 2) * (4 * Real.pi * μ)
      = (Real.Gamma (5 / 2))⁻¹ * ((4 * Real.pi * μ) ^ (3 / 2 : ℝ) * (4 * Real.pi * μ)) *
          y ^ (3 / 2 : ℝ) * Real.exp (-(4 * Real.pi * μ * y)) := by ring
    _ = _ := by rw [hp]

private lemma contDiffOn_whittakerSeed {μ : ℝ} (hμ : 0 < μ) :
    ContDiffOn ℝ 1 (whittakerSeed μ) (Set.Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun y hy ↦ (hasDerivAt_whittakerSeed hμ hy).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  have hcont : ContinuousOn (fun y : ℝ ↦ (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
      y ^ (3 / 2 : ℝ) * Real.exp (-(4 * Real.pi * μ * y))) (Set.Ioi 0) :=
    (((continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦ Or.inl
      (Set.mem_Ioi.mp hy).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn))
  exact hcont.congr fun y hy ↦ (hasDerivAt_whittakerSeed hμ hy).deriv

private def poincareTermC (m : ℕ) (β r : ZMod 4) (p : CoprimeBottomRow) (w : ℂ) : ℂ :=
  poincareSummand m β (bottomRowLift p) (UpperHalfPlane.ofComplex w) r

private def termH (γ : SL(2, ℤ)) (β r : ZMod 4) (w : ℂ) : ℂ :=
  starRingEnd ℂ (weilMatrix γ β r) *
    (((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) ^ (2 : ℤ) *
      (Complex.sqrt ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)))⁻¹)

private def termM (γ : SL(2, ℤ)) (w : ℂ) : ℂ :=
  ((γ • UpperHalfPlane.ofComplex w : ℍ) : ℂ)

private def termE (m : ℕ) (γ : SL(2, ℤ)) (w : ℂ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * termM γ w)

private def termG (m : ℕ) (γ : SL(2, ℤ)) (w : ℂ) : ℂ :=
  2 * (whittakerSeed ((m : ℝ) / 8) (termM γ w).im : ℂ)

private def shadowConst (m : ℕ) : ℂ :=
  -Complex.I * ((Real.Gamma (5 / 2))⁻¹ : ℂ) *
    (((4 * Real.pi * ((m : ℝ) / 8)) ^ (5 / 2 : ℝ) : ℝ) : ℂ)

private lemma termM_hasDerivAt (γ : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (termM γ) (slDenom γ ⟨w, hw⟩ ^ (-2 : ℤ)) w := by
  let τ : ℍ := ⟨w, hw⟩
  have hdet : (mapGL ℝ γ).val.det = 1 :=
    (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) γ).2
  have h := UpperHalfPlane.hasStrictDerivAt_smul (hdet.symm ▸ zero_lt_one) τ
  have hτ : (τ : ℂ) = w := rfl
  rw [hdet, Complex.ofReal_one, hτ] at h
  refine h.hasDerivAt.congr_deriv ?_
  change 1 / slDenom γ τ ^ 2 = slDenom γ τ ^ (-2 : ℤ)
  rw [one_div, zpow_neg, zpow_two, sq]

private lemma termH_hasDerivAt (γ : SL(2, ℤ)) (β r : ZMod 4) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (termH γ β r)
      (starRingEnd ℂ (weilMatrix γ β r) *
        ((3 / 2 : ℂ) * Complex.sqrt (slDenom γ ⟨w, hw⟩) * (γ 1 0 : ℂ))) w := by
  let τ : ℍ := ⟨w, hw⟩
  set z : ℂ := slDenom γ τ
  have hz_eq : (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) = z := (ModularGroup.denom_apply γ τ).symm
  have hz0 : z ≠ 0 := slDenom_ne_zero γ τ
  have hsq : Complex.sqrt z * Complex.sqrt z = z := sqrt_mul_self_complex z
  have hsq0 : Complex.sqrt z ≠ 0 := fun h ↦ hz0 (by rw [← hsq, h, mul_zero])
  by_cases hc0 : γ 1 0 = 0
  · have hconst : termH γ β r = fun _ ↦ termH γ β r w := by
      ext u; simp [termH, hc0]
    rw [hconst]
    simpa [hc0] using hasDerivAt_const w (termH γ β r w)
  · have hz_im : z.im ≠ 0 := by
      rw [← hz_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im,
        Complex.intCast_re, zero_mul, add_zero]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc0) hw.ne'
    have hlin : HasDerivAt (fun u : ℂ ↦ (γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
    have hzpow : HasDerivAt (fun u : ℂ ↦ ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) ^ (2 : ℤ))
        ((2 : ℂ) * z * (γ 1 0 : ℂ)) w := by
      simpa [Function.comp_def, hz_eq] using
        (hasDerivAt_zpow 2 ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (Or.inl (hz_eq.symm ▸ hz0))).comp w hlin
    have hsqrt_at : HasDerivAt (fun u : ℂ ↦ Complex.sqrt ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)))
        ((z ^ (-1 / 2 : ℂ) / 2) * (γ 1 0 : ℂ)) w := by
      simpa [Function.comp_def, hz_eq] using
        (Complex.hasDerivAt_sqrt
          (hz_eq.symm ▸ Complex.mem_slitPlane_iff.mpr (Or.inr hz_im))).comp w hlin
    have hinv_at : HasDerivAt (fun u : ℂ ↦ (Complex.sqrt ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)))⁻¹)
        (-(z ^ (-1 / 2 : ℂ) / 2 * (γ 1 0 : ℂ)) / Complex.sqrt z ^ 2) w := by
      simpa only [Pi.inv_def, hz_eq] using hsqrt_at.inv (hz_eq.symm ▸ hsq0)
    have hmul := (hzpow.mul hinv_at).const_mul (starRingEnd ℂ (weilMatrix γ β r))
    refine hmul.congr_deriv ?_
    simp only [hz_eq, zpow_two]
    have hz_inv_sq : z * (Complex.sqrt z)⁻¹ = Complex.sqrt z := by
      calc z * (Complex.sqrt z)⁻¹ = (Complex.sqrt z * Complex.sqrt z) * (Complex.sqrt z)⁻¹ := by
            rw [hsq]
        _ = Complex.sqrt z := mul_inv_cancel_right₀ hsq0 _
    have hz_neg : z ^ (-1 / 2 : ℂ) = (Complex.sqrt z)⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [Complex.sqrt, show (2⁻¹ : ℂ) = 1 / 2 by norm_num, ← Complex.cpow_add _ _ hz0]
      norm_num
    have hz_sq_eq : z * z = Complex.sqrt z ^ 4 := by
      calc z * z = (Complex.sqrt z * Complex.sqrt z) * (Complex.sqrt z * Complex.sqrt z) := by
            rw [hsq]
        _ = Complex.sqrt z ^ 4 := by ring
    have hpow2 : (z * z) * (-(z ^ (-1 / 2 : ℂ) / 2 * (γ 1 0 : ℂ)) / Complex.sqrt z ^ 2) =
        -(1 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ) := by
      rw [hz_neg, hz_sq_eq, sq]
      generalize (γ 1 0 : ℂ) = cγ
      field_simp [hsq0]
    calc starRingEnd ℂ (weilMatrix γ β r) *
          (2 * z * (γ 1 0 : ℂ) * (Complex.sqrt z)⁻¹ +
            (z * z) * (-(z ^ (-1 / 2 : ℂ) / 2 * (γ 1 0 : ℂ)) / Complex.sqrt z ^ 2))
        = starRingEnd ℂ (weilMatrix γ β r) *
            (2 * (z * (Complex.sqrt z)⁻¹) * (γ 1 0 : ℂ) +
              (-(1 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ))) := by rw [hpow2]; ring
      _ = _ := by rw [hz_inv_sq]; ring

private lemma termE_hasDerivAt (m : ℕ) (γ : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (termE m γ)
      ((-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * slDenom γ ⟨w, hw⟩ ^ (-2 : ℤ)) *
        termE m γ w) w := by
  have hM := (termM_hasDerivAt γ hw).const_mul (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8))
  exact (Complex.hasDerivAt_exp _).comp w hM |>.congr_deriv (by dsimp [termE]; ring)

private lemma poincareTermC_properties {m : ℕ} (hm : 0 < m) (β r : ZMod 4) :
    (∀ p : CoprimeBottomRow, ContDiffOn ℝ 1 (poincareTermC m β r p) {w : ℂ | 0 < w.im}) ∧
    (∀ (p : CoprimeBottomRow) (τ : ℍ),
      dbarCLM (fderiv ℝ (poincareTermC m β r p) (τ : ℂ)) =
        ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (shadowConst m * shadowSummand m β (bottomRowLift p) τ r)) ∧
    (∀ {A B Y : ℝ}, 0 < B → B ≤ Y →
      ∃ u : CoprimeBottomRow → ℝ, Summable u ∧
        ∀ (p : CoprimeBottomRow) (w : ℂ), |w.re| ≤ A → B ≤ w.im → w.im ≤ Y →
          ‖fderiv ℝ (poincareTermC m β r p) w‖ ≤ u p) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet
  set μ : ℝ := (m : ℝ) / 8
  have hμ : 0 < μ := by positivity
  have heq_on : ∀ p : CoprimeBottomRow, ∀ w ∈ U,
      poincareTermC m β r p w =
        (termH (bottomRowLift p) β r w * termE m (bottomRowLift p) w) *
          termG m (bottomRowLift p) w := fun p w hw ↦ by
    have hw' : 0 < w.im := hw
    dsimp only [poincareTermC, termH, termE, termG, termM]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw', poincareSummand_eq,
      ModularGroup.denom_apply, poincareSeed_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      UpperHalfPlane.coe_im]
    ring
  have hg_real_deriv : ∀ y : ℝ, 0 < y → HasDerivAt (fun t : ℝ ↦ 2 * whittakerSeed μ t)
      (2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
        y ^ (3 / 2 : ℝ) * Real.exp (-(4 * Real.pi * μ * y))) y := fun y hy ↦ by
    simpa [mul_assoc] using (hasDerivAt_whittakerSeed hμ hy).const_mul (2 : ℝ)
  have hfderiv_G : ∀ (p : CoprimeBottomRow) {w : ℂ} (hw : 0 < w.im),
      HasFDerivAt (termG m (bottomRowLift p))
        ((Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ
          (2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
            (bottomRowLift p • (⟨w, hw⟩ : ℍ)).im ^ (3 / 2 : ℝ) *
            Real.exp (-(4 * Real.pi * μ * (bottomRowLift p • (⟨w, hw⟩ : ℍ)).im))))).comp
          (Complex.imCLM.comp (cCLM (slDenom (bottomRowLift p) ⟨w, hw⟩ ^ (-2 : ℤ))))) w :=
    fun p {w} hw ↦ by
    let γ := bottomRowLift p
    have him_eq : (termM γ w).im = (γ • (⟨w, hw⟩ : ℍ)).im := by
      simp [termM, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hM := termM_hasDerivAt γ hw
    have hg := hg_real_deriv (γ • (⟨w, hw⟩ : ℍ)).im (γ • (⟨w, hw⟩ : ℍ)).im_pos
    rw [← him_eq] at hg
    have h1 : HasFDerivAt (fun z : ℂ ↦ (termM γ z).im)
        (Complex.imCLM.comp (cCLM (slDenom γ ⟨w, hw⟩ ^ (-2 : ℤ)))) w :=
      Complex.imCLM.hasFDerivAt.comp w (hasFDerivAt_of_hasDerivAt hM)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp (termM γ w).im hg.hasFDerivAt
    have hcomp := h2.comp w h1
    have hfn : ((⇑Complex.ofRealCLM ∘ fun t : ℝ ↦ 2 * whittakerSeed μ t) ∘
        fun z : ℂ ↦ (termM γ z).im) = termG m γ := by
      ext z; simp [termG, μ]
    rw [hfn, him_eq] at hcomp
    exact hcomp
  have hC1 : ∀ p : CoprimeBottomRow, ContDiffOn ℝ 1 (poincareTermC m β r p) U := fun p ↦ by
    let γ := bottomRowLift p
    have hH_diff : DifferentiableOn ℂ (termH γ β r) U :=
      fun w hw ↦ (termH_hasDerivAt γ β r hw).differentiableAt.differentiableWithinAt
    have hE_diff : DifferentiableOn ℂ (termE m γ) U :=
      fun w hw ↦ (termE_hasDerivAt m γ hw).differentiableAt.differentiableWithinAt
    have hM_diff : DifferentiableOn ℂ (termM γ) U :=
      fun w hw ↦ (termM_hasDerivAt γ hw).differentiableAt.differentiableWithinAt
    have hH_c1 : ContDiffOn ℝ 1 (termH γ β r) U :=
      (((hH_diff.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
    have hE_c1 : ContDiffOn ℝ 1 (termE m γ) U :=
      (((hE_diff.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
    have hM_c1 : ContDiffOn ℝ 1 (termM γ) U :=
      (((hM_diff.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
    have hIm_c1 : ContDiffOn ℝ 1 (fun w : ℂ ↦ (termM γ w).im) U :=
      Complex.imCLM.contDiff.comp_contDiffOn hM_c1
    have hG_c1 : ContDiffOn ℝ 1 (termG m γ) U := by
      have hcomp := (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_whittakerSeed hμ).comp hIm_c1 fun w hw ↦ by
          have hw' : 0 < w.im := hw
          simpa [termM, UpperHalfPlane.ofComplex_apply_of_im_pos hw'] using
            (γ • (⟨w, hw'⟩ : ℍ)).im_pos))
      exact (contDiffOn_const.mul hcomp).congr fun w _ ↦ rfl
    exact ((hH_c1.mul hE_c1).mul hG_c1).congr (heq_on p)
  refine ⟨hC1, fun p τ ↦ ?_, fun {A B Y} hB hBY ↦ ?_⟩
  · let γ := bottomRowLift p
    have hev : poincareTermC m β r p =ᶠ[𝓝 (τ : ℂ)]
        ((termH γ β r * termE m γ) * termG m γ) := by
      filter_upwards [hU.mem_nhds τ.im_pos] with w hw
      exact heq_on p w hw
    rw [hev.fderiv_eq]
    have hHE := (termH_hasDerivAt γ β r τ.im_pos).mul (termE_hasDerivAt m γ τ.im_pos)
    have hG := hfderiv_G p τ.im_pos
    rw [show (termH γ β r * termE m γ) * termG m γ =
        fun z ↦ (termH γ β r * termE m γ) z * termG m (bottomRowLift p) z from rfl]
    rw [dbarCLM_fderiv_mul_of_hasDerivAt hHE hG]
    have him_eq : (termM γ (τ : ℂ)).im = (γ • τ).im := by
      simp [termM, UpperHalfPlane.ofComplex_apply]
    have hM := termM_hasDerivAt γ τ.im_pos
    have hg := hg_real_deriv (γ • τ).im (γ • τ).im_pos
    rw [← him_eq] at hg
    have hdbar_G : dbarCLM
        ((Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ
          (2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
            (γ • τ).im ^ (3 / 2 : ℝ) * Real.exp (-(4 * Real.pi * μ * (γ • τ).im))))).comp
          (Complex.imCLM.comp (cCLM (slDenom γ τ ^ (-2 : ℤ))))) =
        (2 : ℂ)⁻¹ * (((2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
          (γ • τ).im ^ (3 / 2 : ℝ) * Real.exp (-(4 * Real.pi * μ * (γ • τ).im))) : ℝ) : ℂ) *
          Complex.I * starRingEnd ℂ (slDenom γ τ ^ (-2 : ℤ)) := by
      have hd1 := dbarCLM_fderiv_ofReal_comp_im hM hg
      have hterm : (fun z : ℂ ↦ ((2 * whittakerSeed μ (termM γ z).im : ℝ) : ℂ)) =
          termG m γ := by ext z; simp [termG, μ]
      rw [hterm, hG.fderiv] at hd1
      simpa [him_eq] using hd1
    rw [hdbar_G]
    have hY_eq : (γ • τ).im = τ.im / ‖slDenom γ τ‖ ^ 2 := by
      simpa [slDenom_eq, Complex.normSq_eq_norm_sq] using
        ModularGroup.im_smul_eq_div_normSq (g := γ) (z := τ)
    have hD_pos : 0 < ‖slDenom γ τ‖ := norm_pos_iff.mpr (slDenom_ne_zero γ τ)
    have hY_pow : (γ • τ).im ^ (3 / 2 : ℝ) = τ.im ^ (3 / 2 : ℝ) * ‖slDenom γ τ‖ ^ (-3 : ℝ) := by
      rw [hY_eq, div_eq_mul_inv,
        Real.mul_rpow τ.im_pos.le (inv_nonneg.mpr (pow_nonneg hD_pos.le 2)),
        inv_rpow (pow_nonneg hD_pos.le 2), ← Real.rpow_natCast ‖slDenom γ τ‖ 2,
        ← Real.rpow_mul hD_pos.le, ← Real.rpow_neg hD_pos.le]; norm_num
    have hexp_conj : (Real.exp (-(4 * Real.pi * μ * (γ • τ).im)) : ℂ) * termE m γ (τ : ℂ) =
        starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
          ((γ • τ : ℍ) : ℂ))) := by
      dsimp only [termE]
      rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hcoe : termM γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
        simp [termM, UpperHalfPlane.ofComplex_apply]
      rw [hcoe]
      conv_lhs => rw [← Complex.re_add_im ((γ • τ : ℍ) : ℂ)]
      conv_rhs => rw [← Complex.re_add_im ((γ • τ : ℍ) : ℂ)]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, μ, map_mul, map_add, map_div₀,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, map_ofNat]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    set z : ℂ := slDenom γ τ
    have hz0 : z ≠ 0 := slDenom_ne_zero γ τ
    have hnorm0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hsq : Complex.sqrt z * Complex.sqrt z = z := sqrt_mul_self_complex z
    have hsq0 : Complex.sqrt z ≠ 0 := fun h ↦ hz0 (by rw [← hsq, h, mul_zero])
    have hconj_z : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj_sq : starRingEnd ℂ (Complex.sqrt z) * Complex.sqrt z = (‖z‖ : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_eq_norm_sq,
        norm_sqrt_complex, Real.sq_sqrt (norm_nonneg z)]
    have hcz0 : starRingEnd ℂ z ≠ 0 :=
      fun h ↦ hnorm0 (sq_eq_zero_iff.mp (by rw [← hconj_z, h, zero_mul]))
    have hcsq0 : starRingEnd ℂ (Complex.sqrt z) ≠ 0 :=
      fun h ↦ hnorm0 (by rw [← hconj_sq, h, zero_mul])
    have hpow_z : z ^ 2 * starRingEnd ℂ z * starRingEnd ℂ (Complex.sqrt z) =
        (‖z‖ : ℂ) ^ 3 * Complex.sqrt z := by
      calc z ^ 2 * starRingEnd ℂ z * starRingEnd ℂ (Complex.sqrt z)
          = z * (starRingEnd ℂ z * z) * starRingEnd ℂ (Complex.sqrt z) := by ring
        _ = (Complex.sqrt z * Complex.sqrt z) * (‖z‖ : ℂ) ^ 2 *
              starRingEnd ℂ (Complex.sqrt z) := by rw [hconj_z, hsq]
        _ = (‖z‖ : ℂ) ^ 2 * Complex.sqrt z *
              (starRingEnd ℂ (Complex.sqrt z) * Complex.sqrt z) := by ring
        _ = (‖z‖ : ℂ) ^ 3 * Complex.sqrt z := by rw [hconj_sq]; ring
    have hz_id : (z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹) *
        (((‖z‖ ^ (-3 : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (z ^ (-2 : ℤ))) =
        starRingEnd ℂ (z ^ (-3 : ℤ) * (Complex.sqrt z)⁻¹) := by
      rw [show (‖z‖ ^ (-3 : ℝ) : ℝ) = ‖z‖ ^ (-3 : ℤ) by norm_cast, Complex.ofReal_zpow]
      simp only [map_mul, map_inv₀, map_pow, zpow_neg, zpow_ofNat]
      field_simp [hz0, hnorm0, hsq0, hcz0, hcsq0]
      exact hpow_z.trans (mul_comm _ _)
    have hshadowConst_conj : starRingEnd ℂ (shadowConst m) =
        Complex.I * ((Real.Gamma (5 / 2))⁻¹ : ℂ) *
          (((4 * Real.pi * μ) ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by
      simp only [shadowConst, μ, map_mul, map_neg, map_inv₀, Complex.conj_I, neg_neg,
        Complex.conj_ofReal]
    have hden_z : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) = z :=
      (ModularGroup.denom_apply γ τ).symm.trans (slDenom_eq γ τ).symm
    rw [hY_pow]
    calc termH γ β r (τ : ℂ) * termE m γ (τ : ℂ) *
          ((2 : ℂ)⁻¹ *
            (((2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
              (τ.im ^ (3 / 2 : ℝ) * ‖z‖ ^ (-3 : ℝ)) *
              Real.exp (-(4 * Real.pi * μ * (γ • τ).im))) : ℝ) : ℂ) *
            Complex.I * starRingEnd ℂ (z ^ (-2 : ℤ)))
        = ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            (Complex.I * ((Real.Gamma (5 / 2))⁻¹ : ℂ) *
              (((4 * Real.pi * μ) ^ (5 / 2 : ℝ) : ℝ) : ℂ)) *
            starRingEnd ℂ (weilMatrix γ β r) *
            ((z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹) *
              (((‖z‖ ^ (-3 : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (z ^ (-2 : ℤ)))) *
            ((Real.exp (-(4 * Real.pi * μ * (γ • τ).im)) : ℂ) * termE m γ (τ : ℂ)) := by
          dsimp only [termH]; rw [hden_z]; push_cast; ring
      _ = ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ (shadowConst m * shadowSummand m β γ τ r) := by
          rw [hz_id, hexp_conj, ← hshadowConst_conj, shadowSummand_eq]
          simp only [map_mul, show slDenom γ τ = z from rfl]
          ring
  · have hY_pos : 0 < Y := hB.trans_le hBY
    obtain ⟨u₀, hu₀, hle₀⟩ := summable_denom_rpow_box (A := A) hB
    let K : Set ℂ := {w : ℂ | |w.re| ≤ A ∧ B ≤ w.im ∧ w.im ≤ Y}
    have hK_sub_U : K ⊆ U := fun _ hw ↦ hB.trans_le hw.2.1
    have hK_comp : IsCompact K := by
      have hre : IsClosed {w : ℂ | |w.re| ≤ A} :=
        isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
      have him1 : IsClosed {w : ℂ | B ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
      have him2 : IsClosed {w : ℂ | w.im ≤ Y} := isClosed_le Complex.continuous_im continuous_const
      have hbd : K ⊆ Metric.closedBall (0 : ℂ) (max A 0 + Y) := fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ max A 0 + Y := add_le_add (hw.1.trans (le_max_left A 0))
              (by rw [abs_of_pos (hB.trans_le hw.2.1)]; exact hw.2.2)
      exact (isCompact_closedBall (0 : ℂ) (max A 0 + Y)).of_isClosed_subset
        (hre.inter (him1.inter him2)) hbd
    have hf0_cont : ContinuousOn (fderiv ℝ (poincareTermC m β r p0Base)) K := by
      have h0 := hC1 p0Base
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU] at h0
      exact h0.2.2.continuousOn.mono hK_sub_U
    obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn hf0_cont
    set C_base : ℝ := max C₀ 0
    set hG_inv : ℝ := (Real.Gamma (5 / 2))⁻¹
    have hG_inv_pos : 0 < hG_inv := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
    set expB : ℝ := Real.exp (2 * Real.pi * μ / B)
    have hexpB_nn : 0 ≤ expB := (Real.exp_pos _).le
    set C_HE' : ℝ := (2 * Real.pi * μ * B ^ (-2 : ℝ) + 3 / (2 * B)) * expB
    set C_G' : ℝ := 2 * hG_inv * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) * Y ^ (3 / 2 : ℝ)
    set C_G : ℝ := 2 * hG_inv * (4 * Real.pi * μ * Y) ^ (5 / 2 : ℝ)
    have hCG_nn : 0 ≤ C_G := by dsimp [C_G]; positivity
    set C_tail : ℝ := expB * C_G' + C_G * C_HE'
    have hC_tail : 0 ≤ C_tail := by positivity
    let u : CoprimeBottomRow → ℝ := fun p ↦ if p.1 = (0, 1) then C_base else C_tail * u₀ p
    have hu : Summable u := by
      refine (hu₀.mul_left C_tail).congr_cofinite ?_
      filter_upwards [(Set.finite_singleton p0Base).compl_mem_cofinite] with p hp
      have hp1 : p.1 ≠ (0, 1) := fun h ↦ hp (Subtype.ext h)
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp1).symm
    refine ⟨u, hu, fun p w hw_re hw_lo hw_hi ↦ ?_⟩
    by_cases hp : p.1 = (0, 1)
    · have hpb : p = p0Base := Subtype.ext hp
      change ‖fderiv ℝ (poincareTermC m β r p) w‖ ≤ if p.1 = (0, 1) then C_base else C_tail * u₀ p
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, hpb]
      exact (hC₀ w ⟨hw_re, hw_lo, hw_hi⟩).trans (le_max_left _ _)
    · change ‖fderiv ℝ (poincareTermC m β r p) w‖ ≤ if p.1 = (0, 1) then C_base else C_tail * u₀ p
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      have hw_pos : 0 < w.im := hB.trans_le hw_lo
      let γ := bottomRowLift p
      let τ : ℍ := ⟨w, hw_pos⟩
      set z : ℂ := slDenom γ τ
      set D : ℝ := ‖z‖
      set Y' : ℝ := (γ • τ).im
      have hc_pos : 0 < γ 1 0 := pos_c_of_ne_base hp
      have hc1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) := by exact_mod_cast hc_pos
      have hD_pos : 0 < D := norm_pos_iff.mpr (slDenom_ne_zero γ τ)
      have hz_im : z.im = (γ 1 0 : ℝ) * w.im := by
        dsimp only [z]; rw [slDenom_eq, ModularGroup.denom_apply]
        simp [Complex.add_im, Complex.mul_im, τ]
      have hc_im_le : (γ 1 0 : ℝ) * w.im ≤ D := by
        have hpos : 0 < (γ 1 0 : ℝ) * w.im := by positivity
        simpa [hz_im, abs_of_pos hpos] using Complex.abs_im_le_norm z
      have hw_le_D : w.im ≤ D := (le_mul_of_one_le_left hw_pos.le hc1).trans hc_im_le
      have hBD : B ≤ D := hw_lo.trans hw_le_D
      have hc_le_D : (γ 1 0 : ℝ) ≤ D / B := by
        rw [le_div_iff₀ hB]
        exact (mul_le_mul_of_nonneg_left hw_lo (by positivity)).trans hc_im_le
      have hY'_eq : Y' = w.im / D ^ 2 := by
        simpa [Y', D, z, slDenom_eq, Complex.normSq_eq_norm_sq, τ] using
          ModularGroup.im_smul_eq_div_normSq (g := γ) (z := τ)
      have hY'_le_Y : Y' ≤ Y / D ^ 2 := by
        rw [hY'_eq]; exact div_le_div_of_nonneg_right hw_hi (sq_nonneg D)
      have hY'_le_invB : Y' ≤ B⁻¹ := by
        have h1 : Y' ≤ w.im⁻¹ := by
          rw [hY'_eq, div_le_iff₀ (pow_pos hD_pos 2), inv_eq_one_div, div_mul_eq_mul_div,
            le_div_iff₀ hw_pos, one_mul, sq]
          exact mul_le_mul hw_le_D hw_le_D hw_pos.le hD_pos.le
        exact h1.trans (inv_anti₀ hB hw_lo)
      have hev : poincareTermC m β r p =ᶠ[𝓝 w]
          ((termH γ β r * termE m γ) * termG m γ) := by
        filter_upwards [hU.mem_nhds hw_pos] with v hv
        exact heq_on p v hv
      have hH_fd := hasFDerivAt_of_hasDerivAt (termH_hasDerivAt γ β r hw_pos)
      have hE_fd := hasFDerivAt_of_hasDerivAt (termE_hasDerivAt m γ hw_pos)
      have hHE_fd := hH_fd.mul hE_fd
      have hG_fd := hfderiv_G p hw_pos
      have hHEG_fd := hHE_fd.mul hG_fd
      rw [hev.fderiv_eq, hHEG_fd.fderiv]
      simp only [Pi.mul_apply]
      have hden_z : (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) = z :=
        (ModularGroup.denom_apply γ τ).symm.trans (slDenom_eq γ τ).symm
      have hH_norm : ‖termH γ β r w‖ ≤ D ^ (3 / 2 : ℝ) := by
        dsimp only [termH]; rw [hden_z, norm_mul, norm_mul, norm_zpow, norm_inv,
          norm_sqrt_complex, RCLike.norm_conj]
        have hzpow : D ^ (2 : ℤ) * (Real.sqrt D)⁻¹ = D ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hD_pos.le, show D ^ (2 : ℤ) = D ^ (2 : ℝ) by
            norm_cast, ← Real.rpow_add hD_pos]; norm_num
        rw [hzpow]; exact mul_le_of_le_one_left (Real.rpow_nonneg hD_pos.le _)
          (norm_weilMatrix_le_one γ β r)
      have hE_norm : ‖termE m γ w‖ ≤ expB := by
        have hcoe : termM γ w = ((γ • τ : ℍ) : ℂ) := by
          simp [termM, UpperHalfPlane.ofComplex_apply_of_im_pos hw_pos, τ]
        have hne := norm_exp_seed μ (γ • τ)
        have hm_eq : ((m : ℂ) / 8) = (μ : ℂ) := by dsimp [μ]; push_cast; rfl
        rw [show termE m γ w = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) *
          ((γ • τ : ℍ) : ℂ)) by simp only [termE, hcoe, hm_eq]]
        rw [hne]
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hY'_le_invB (by positivity)).trans_eq
          (div_eq_mul_inv _ _).symm)
      have hLH_norm :
          ‖cCLM (starRingEnd ℂ (weilMatrix γ β r) *
            ((3 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ)))‖ ≤
            (3 / (2 * B)) * D ^ (3 / 2 : ℝ) := by
        refine (norm_cCLM_le _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_div, Complex.norm_ofNat,
          Complex.norm_ofNat, norm_sqrt_complex, Complex.norm_intCast,
          abs_of_pos (by positivity : (0 : ℝ) < (γ 1 0 : ℝ))]
        have h1 : ‖weilMatrix γ β r‖ * ((3 / 2 : ℝ) * Real.sqrt D * (γ 1 0 : ℝ)) ≤
            1 * ((3 / 2 : ℝ) * Real.sqrt D * (D / B)) :=
          mul_le_mul (norm_weilMatrix_le_one γ β r)
            (mul_le_mul_of_nonneg_left hc_le_D (by positivity)) (by positivity) zero_le_one
        refine h1.trans_eq ?_
        rw [one_mul, Real.sqrt_eq_rpow]
        calc (3 / 2 : ℝ) * D ^ (1 / 2 : ℝ) * (D / B)
            = (3 / (2 * B)) * (D ^ (1 / 2 : ℝ) * D ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (3 / (2 * B)) * D ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hD_pos]; norm_num
      have hLE_norm :
          ‖cCLM ((-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * z ^ (-2 : ℤ)) *
            termE m γ w)‖ ≤ 2 * Real.pi * μ * expB * D ^ (-2 : ℝ) := by
        refine (norm_cCLM_le _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
          show ((m : ℂ) / 8) = (μ : ℂ) by dsimp [μ]; push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hμ.le, norm_zpow, mul_one,
          show D ^ (-2 : ℤ) = D ^ (-2 : ℝ) by norm_cast]
        exact (mul_le_mul_of_nonneg_left hE_norm (by positivity)).trans_eq (by ring)
      have hD_m2 : D ^ (-2 : ℝ) ≤ B ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hD_pos.le, Real.rpow_neg hB.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hB 2) (Real.rpow_le_rpow hB.le hBD (by norm_num))
      have hHE'_norm :
          ‖termH γ β r w • cCLM ((-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
              z ^ (-2 : ℤ)) * termE m γ w) +
            termE m γ w • cCLM (starRingEnd ℂ (weilMatrix γ β r) *
              ((3 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ)))‖ ≤
            C_HE' * D ^ (3 / 2 : ℝ) := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖termH γ β r w • cCLM ((-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
              z ^ (-2 : ℤ)) * termE m γ w)‖ ≤
            D ^ (3 / 2 : ℝ) * (2 * Real.pi * μ * expB * B ^ (-2 : ℝ)) := by
          refine (norm_smul_clm_le _ _).trans ?_
          exact mul_le_mul hH_norm
            (hLE_norm.trans (mul_le_mul_of_nonneg_left hD_m2 (by positivity)))
            (norm_nonneg _) (Real.rpow_nonneg hD_pos.le _)
        have h2 : ‖termE m γ w • cCLM (starRingEnd ℂ (weilMatrix γ β r) *
              ((3 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ)))‖ ≤
            expB * ((3 / (2 * B)) * D ^ (3 / 2 : ℝ)) := by
          refine (norm_smul_clm_le _ _).trans ?_
          exact mul_le_mul hE_norm hLH_norm (norm_nonneg _) hexpB_nn
        exact (add_le_add h1 h2).trans_eq (by dsimp [C_HE']; ring)
      have hG_norm : ‖termG m γ w‖ ≤ C_G * D ^ (-5 : ℝ) := by
        obtain ⟨hw0, _, hw_ub⟩ := whittakerSeed_bounds hμ.le (γ • τ).im_pos
        have him_m : (termM γ w).im = Y' := by
          simp [termM, UpperHalfPlane.ofComplex_apply_of_im_pos hw_pos, τ, Y']
        have hX_le : (4 * Real.pi * μ * Y') ^ (5 / 2 : ℝ) ≤
            (4 * Real.pi * μ * Y) ^ (5 / 2 : ℝ) * D ^ (-5 : ℝ) := by
          have h4 : 4 * Real.pi * μ * Y' ≤ 4 * Real.pi * μ * Y * (D ^ 2)⁻¹ := by
            simpa [div_eq_mul_inv, mul_assoc] using
              mul_le_mul_of_nonneg_left hY'_le_Y (by positivity : 0 ≤ 4 * Real.pi * μ)
          calc (4 * Real.pi * μ * Y') ^ (5 / 2 : ℝ)
              ≤ (4 * Real.pi * μ * Y * (D ^ 2)⁻¹) ^ (5 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h4 (by norm_num)
            _ = (4 * Real.pi * μ * Y) ^ (5 / 2 : ℝ) * ((D ^ 2)⁻¹) ^ (5 / 2 : ℝ) :=
                Real.mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg D))
            _ = (4 * Real.pi * μ * Y) ^ (5 / 2 : ℝ) * D ^ (-5 : ℝ) := by
                rw [inv_rpow (sq_nonneg D), ← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le,
                  ← Real.rpow_neg hD_pos.le, show -((2 : ℕ) * (5 / 2 : ℝ)) = -5 by norm_num]
        dsimp only [termG]; rw [him_m, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hw0]
        exact (mul_le_mul_of_nonneg_left (hw_ub.trans (mul_le_mul_of_nonneg_left hX_le
          hG_inv_pos.le)) zero_le_two).trans_eq (by dsimp [C_G]; ring)
      set sc : ℝ := 2 * hG_inv * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) * Y' ^ (3 / 2 : ℝ) *
        Real.exp (-(4 * Real.pi * μ * Y'))
      have hLG_norm :
          ‖(Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ sc)).comp
            (Complex.imCLM.comp (cCLM (z ^ (-2 : ℤ))))‖ ≤
            C_G' * D ^ (-5 : ℝ) := by
        have hsc_nn : 0 ≤ sc := by have := (γ • τ).im_pos; dsimp [sc]; positivity
        have hofR : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
        have himC : ‖Complex.imCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            simpa using Complex.abs_im_le_norm v
        have hsp_norm : ‖ContinuousLinearMap.toSpanSingleton ℝ sc‖ ≤ sc :=
          ContinuousLinearMap.opNorm_le_bound _ hsc_nn fun x ↦ by
            simp [norm_mul, Real.norm_of_nonneg hsc_nn, mul_comm]
        have hcomp_norm :
            ‖Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ sc)‖ ≤ sc :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            (mul_le_mul hofR hsp_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have him_c_norm : ‖Complex.imCLM.comp (cCLM (z ^ (-2 : ℤ)))‖ ≤ D ^ (-2 : ℝ) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          refine (mul_le_mul himC ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          refine (norm_cCLM_le _).trans ?_
          rw [norm_zpow]; exact le_of_eq (by norm_cast)
        have hY'32 : Y' ^ (3 / 2 : ℝ) ≤ Y ^ (3 / 2 : ℝ) * D ^ (-3 : ℝ) := by
          calc Y' ^ (3 / 2 : ℝ) ≤ (Y / D ^ 2) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (γ • τ).im_pos.le hY'_le_Y (by norm_num)
            _ = Y ^ (3 / 2 : ℝ) * D ^ (-3 : ℝ) := by
                rw [div_eq_mul_inv, Real.mul_rpow hY_pos.le (inv_nonneg.mpr (sq_nonneg D)),
                  inv_rpow (sq_nonneg D), ← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le,
                  ← Real.rpow_neg hD_pos.le, show -((2 : ℕ) * (3 / 2 : ℝ)) = -3 by norm_num]
        have hexp_le1 : Real.exp (-(4 * Real.pi * μ * Y')) ≤ 1 := by
          have hY'_pos : 0 < Y' := (γ • τ).im_pos
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp [μ]; positivity))
        have hsc_le : sc ≤ C_G' * D ^ (-3 : ℝ) := by
          calc sc ≤ 2 * hG_inv * (4 * Real.pi * μ) ^ (5 / 2 : ℝ) *
                  (Y ^ (3 / 2 : ℝ) * D ^ (-3 : ℝ)) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hY'32 (by positivity)) hexp_le1
                  (Real.exp_pos _).le (by positivity)
            _ = C_G' * D ^ (-3 : ℝ) := by dsimp [C_G']; ring
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ sc * D ^ (-2 : ℝ) :=
              mul_le_mul hcomp_norm him_c_norm (norm_nonneg _) hsc_nn
          _ ≤ (C_G' * D ^ (-3 : ℝ)) * D ^ (-2 : ℝ) := by gcongr
          _ = C_G' * (D ^ (-3 : ℝ) * D ^ (-2 : ℝ)) := by ring
          _ = C_G' * D ^ (-5 : ℝ) := by rw [← Real.rpow_add hD_pos]; norm_num
      have hHE_norm : ‖termH γ β r w * termE m γ w‖ ≤ D ^ (3 / 2 : ℝ) * expB := by
        rw [norm_mul]; exact mul_le_mul hH_norm hE_norm (norm_nonneg _)
          (Real.rpow_nonneg hD_pos.le _)
      have htot :
          ‖(termH γ β r w * termE m γ w) •
              ((Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ sc)).comp
                (Complex.imCLM.comp (cCLM (z ^ (-2 : ℤ))))) +
            termG m γ w •
              (termH γ β r w • cCLM ((-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
                  z ^ (-2 : ℤ)) * termE m γ w) +
                termE m γ w • cCLM (starRingEnd ℂ (weilMatrix γ β r) *
                  ((3 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ))))‖ ≤
            C_tail * D ^ (-7 / 2 : ℝ) := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖(termH γ β r w * termE m γ w) •
              ((Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ sc)).comp
                (Complex.imCLM.comp (cCLM (z ^ (-2 : ℤ)))))‖ ≤
            (D ^ (3 / 2 : ℝ) * expB) * (C_G' * D ^ (-5 : ℝ)) :=
          (norm_smul_clm_le _ _).trans
            (mul_le_mul hHE_norm hLG_norm (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hD_pos.le _) hexpB_nn))
        have h2 : ‖termG m γ w •
              (termH γ β r w • cCLM ((-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
                  z ^ (-2 : ℤ)) * termE m γ w) +
                termE m γ w • cCLM (starRingEnd ℂ (weilMatrix γ β r) *
                  ((3 / 2 : ℂ) * Complex.sqrt z * (γ 1 0 : ℂ))))‖ ≤
            (C_G * D ^ (-5 : ℝ)) * (C_HE' * D ^ (3 / 2 : ℝ)) :=
          (norm_smul_clm_le _ _).trans
            (mul_le_mul hG_norm hHE'_norm (norm_nonneg _)
              (mul_nonneg hCG_nn (Real.rpow_nonneg hD_pos.le _)))
        calc _ ≤ (D ^ (3 / 2 : ℝ) * expB) * (C_G' * D ^ (-5 : ℝ)) +
                (C_G * D ^ (-5 : ℝ)) * (C_HE' * D ^ (3 / 2 : ℝ)) := add_le_add h1 h2
          _ = C_tail * (D ^ (3 / 2 : ℝ) * D ^ (-5 : ℝ)) := by dsimp [C_tail]; ring
          _ = C_tail * D ^ (-7 / 2 : ℝ) := by
              rw [← Real.rpow_add hD_pos, show (3 / 2 : ℝ) + -5 = -7 / 2 by norm_num]
      exact htot.trans (mul_le_mul_of_nonneg_left (hle₀ p τ hw_re hw_lo) hC_tail)

private lemma isC1_and_dbar_maassPoincareVec {m : ℕ} (hm : 0 < m) (β r : ZMod 4) :
    IsC1OnUpperHalfPlane (maassPoincareVec m β r) ∧
      ∀ τ : ℍ, dbarUpperHalfPlane (maassPoincareVec m β r) τ =
        ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (shadowConst m * shadowSeries m β r τ) := by
  obtain ⟨hC1, hdbar_term, hbd⟩ := poincareTermC_properties hm β r
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have htsum_eq : maassPoincareVec m β r ∘ ofComplex =
      fun w : ℂ ↦ ∑' p : CoprimeBottomRow, poincareTermC m β r p w := by
    ext w; simp [Function.comp_apply, maassPoincareVec_eq_tsum, poincareTermC]
  have hbox_deriv : ∀ w₀ ∈ U,
      ∃ (box : Set ℂ), IsOpen box ∧ w₀ ∈ box ∧ box ⊆ U ∧
        DifferentiableOn ℝ (maassPoincareVec m β r ∘ ofComplex) box ∧
        (∀ w ∈ box, fderiv ℝ (maassPoincareVec m β r ∘ ofComplex) w =
          ∑' p : CoprimeBottomRow, fderiv ℝ (poincareTermC m β r p) w) ∧
        ContinuousOn (fderiv ℝ (maassPoincareVec m β r ∘ ofComplex)) box := by
    intro w₀ hw₀
    have hw₀_pos : 0 < w₀.im := hw₀
    set A : ℝ := |w₀.re| + 1; set B : ℝ := w₀.im / 2; set Y : ℝ := w₀.im * 2
    have hB : 0 < B := half_pos hw₀_pos
    have hBY : B ≤ Y := by dsimp [B, Y]; linarith
    let box : Set ℂ := {w : ℂ | |w.re| < A ∧ B < w.im ∧ w.im < Y}
    have hbox_open : IsOpen box :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hw₀_box : w₀ ∈ box :=
      ⟨by dsimp [A]; linarith, by dsimp [B]; linarith, by dsimp [Y]; linarith⟩
    have hbox_sub : box ⊆ U := fun w hw ↦ hB.trans hw.2.1
    have hbox_pre : IsPreconnected box := by
      refine Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
      have hre1 : a * |w₁.re| + b * |w₂.re| < A := by
        have hM : max |w₁.re| |w₂.re| < A := max_lt hw₁.1 hw₂.1
        calc a * |w₁.re| + b * |w₂.re|
            ≤ a * max |w₁.re| |w₂.re| + b * max |w₁.re| |w₂.re| :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = max |w₁.re| |w₂.re| := by linear_combination max |w₁.re| |w₂.re| * hab
          _ < A := hM
      have him_lo : B < a * w₁.im + b * w₂.im := by
        have hm : B < min w₁.im w₂.im := lt_min hw₁.2.1 hw₂.2.1
        calc B = (a + b) * B := by rw [hab, one_mul]
          _ < (a + b) * min w₁.im w₂.im := by rw [hab]; linarith
          _ = a * min w₁.im w₂.im + b * min w₁.im w₂.im := by ring
          _ ≤ a * w₁.im + b * w₂.im :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      have him_hi : a * w₁.im + b * w₂.im < Y := by
        have hM : max w₁.im w₂.im < Y := max_lt hw₁.2.2 hw₂.2.2
        calc a * w₁.im + b * w₂.im
            ≤ a * max w₁.im w₂.im + b * max w₁.im w₂.im :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = max w₁.im w₂.im := by linear_combination max w₁.im w₂.im * hab
          _ < Y := hM
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Complex.add_re, Complex.real_smul, Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
          (abs_add_le _ _).trans_lt (by simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            hre1)
      · simpa only [Complex.add_im, Complex.real_smul, Complex.ofReal_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using him_lo
      · simpa only [Complex.add_im, Complex.real_smul, Complex.ofReal_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using him_hi
    obtain ⟨u, hu, hle⟩ := hbd (A := A) (B := B) (Y := Y) hB hBY
    have hfd_term : ∀ (p : CoprimeBottomRow) (w : ℂ), w ∈ box →
        HasFDerivAt (poincareTermC m β r p) (fderiv ℝ (poincareTermC m β r p) w) w :=
      fun p w hw ↦
        ((hC1 p).differentiableOn one_ne_zero w (hbox_sub hw)).differentiableAt
          (hU.mem_nhds (hbox_sub hw)) |>.hasFDerivAt
    have hsum0 : Summable fun p : CoprimeBottomRow ↦ poincareTermC m β r p w₀ := by
      simpa [poincareTermC, UpperHalfPlane.ofComplex_apply_of_im_pos hw₀_pos] using
        summable_poincareSummand m β r ⟨w₀, hw₀_pos⟩
    have hhas : ∀ w ∈ box,
        HasFDerivAt (fun z ↦ ∑' p : CoprimeBottomRow, poincareTermC m β r p z)
          (∑' p : CoprimeBottomRow, fderiv ℝ (poincareTermC m β r p) w) w :=
      fun w hw ↦ hasFDerivAt_tsum_of_isPreconnected hu hbox_open hbox_pre hfd_term
        (fun p z hz ↦ hle p z hz.1.le hz.2.1.le hz.2.2.le) hw₀_box hsum0 hw
    have hfd_eq : ∀ w ∈ box, fderiv ℝ (maassPoincareVec m β r ∘ ofComplex) w =
        ∑' p : CoprimeBottomRow, fderiv ℝ (poincareTermC m β r p) w := fun w hw ↦ by
      rw [htsum_eq, (hhas w hw).fderiv]
    have hcont_sum : ContinuousOn
        (fun w : ℂ ↦ ∑' p : CoprimeBottomRow, fderiv ℝ (poincareTermC m β r p) w) box :=
      continuousOn_tsum
        (fun p ↦ by
          have hp1 := hC1 p
          rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
            contDiffOn_succ_iff_fderiv_of_isOpen hU] at hp1
          exact hp1.2.2.continuousOn.mono hbox_sub)
        hu (fun p w hw ↦ hle p w hw.1.le hw.2.1.le hw.2.2.le)
    refine ⟨box, hbox_open, hw₀_box, hbox_sub, fun w hw ↦ ?_, hfd_eq, hcont_sum.congr hfd_eq⟩
    rw [htsum_eq]; exact (hhas w hw).differentiableAt.differentiableWithinAt
  have hC1_sum : IsC1OnUpperHalfPlane (maassPoincareVec m β r) := by
    rw [isC1OnUpperHalfPlane_iff, show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun w hw ↦ ?_, by simp, contDiffOn_zero.mpr fun w hw ↦ ?_⟩
    · obtain ⟨box, hbox_open, hw_box, _, hdiff, _, _⟩ := hbox_deriv w hw
      exact (hdiff.differentiableAt (hbox_open.mem_nhds hw_box)).differentiableWithinAt
    · obtain ⟨box, hbox_open, hw_box, _, _, _, hcont⟩ := hbox_deriv w hw
      exact (hcont.continuousAt (hbox_open.mem_nhds hw_box)).continuousWithinAt
  refine ⟨hC1_sum, fun τ ↦ ?_⟩
  obtain ⟨box, _, hτ_box, _, _, hfd_eq, _⟩ := hbox_deriv (τ : ℂ) τ.im_pos
  obtain ⟨u, hu, hle⟩ := hbd (A := |τ.re| + 1) (B := τ.im / 2) (Y := τ.im * 2)
    (half_pos τ.im_pos) (by linarith [τ.im_pos])
  have hτ_in : (τ : ℂ) ∈ box := hτ_box
  have hsum_fd : Summable fun p : CoprimeBottomRow ↦ fderiv ℝ (poincareTermC m β r p) (τ : ℂ) :=
    hu.of_norm_bounded fun p ↦ hle p (τ : ℂ) (by simp)
      (by simp only [UpperHalfPlane.coe_im]; linarith [τ.im_pos])
      (by simp only [UpperHalfPlane.coe_im]; linarith [τ.im_pos])
  rw [dbarUpperHalfPlane_eq_dbarCLM hC1_sum τ, hfd_eq (τ : ℂ) hτ_in, dbarCLM.map_tsum hsum_fd]
  simp_rw [hdbar_term _ τ, tsum_mul_left, ← Complex.conj_tsum, tsum_mul_left, ← shadowSeries_def]

/-- Holomorphy of `maassPoincare0Vec` on $\mathbb{H}$. -/
theorem mdifferentiable_maassPoincare0Vec (r : ZMod 4) : MDiff (maassPoincare0Vec r) := by
  have h := isC1_and_dbar_maassPoincareVec (m := 8) (by decide) 0 r
  have hsh : shadowSeries 8 0 = 0 := shadowSeries_zero_or_two (by decide) (by decide) (by decide)
  rw [← isHolomorphicOnUpperHalfPlane_iff]
  refine isHolomorphicOnUpperHalfPlane_of_dbar_eq_zero h.1 fun τ ↦ ?_
  rw [maassPoincare0Vec_def, h.2 τ, hsh]; simp

/-- Holomorphy of `maassPoincare2Vec` on $\mathbb{H}$. -/
theorem mdifferentiable_maassPoincare2Vec (r : ZMod 4) : MDiff (maassPoincare2Vec r) := by
  have h := isC1_and_dbar_maassPoincareVec (m := 4) (by decide) 2 r
  have hsh : shadowSeries 4 2 = 0 := shadowSeries_zero_or_two (by decide) (by decide) (by decide)
  rw [← isHolomorphicOnUpperHalfPlane_iff]
  refine isHolomorphicOnUpperHalfPlane_of_dbar_eq_zero h.1 fun τ ↦ ?_
  rw [maassPoincare2Vec_def, h.2 τ, hsh]; simp

/-- Exact identification $\mathcal P_0 = P_{-3/2, 8, 0}$ (`eq:P-identification`). -/
theorem Pcal0Vec_eq_maassPoincare0Vec : Pcal0Vec = maassPoincare0Vec := by
  let h : ZMod 4 → ℍ → ℂ := fun r τ ↦ Pcal0Vec r τ - maassPoincare0Vec r τ
  have hh0 : h = 0 := eq_zero_of_negThreeHalves_weil_bounded
    (fun r ↦ (mdifferentiable_Pcal0Vec r).sub (mdifferentiable_maassPoincare0Vec r))
    (fun γ r τ ↦ by
      dsimp only [h]
      rw [Pcal0Vec_transform γ r τ, maassPoincare0Vec_transform γ r τ]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub])
    (fun r ↦ by
      have hsub : (fun τ : ℍ ↦ h r τ) = fun τ : ℍ ↦
          (Pcal0Vec r τ - if r = 0 then 2 * (Function.Periodic.qParam 1 τ)⁻¹ else 0) -
          (maassPoincare0Vec r τ -
            if r = 0 then 2 * (Function.Periodic.qParam 1 τ)⁻¹ else 0) := by
        ext τ; dsimp only [h]; ring
      change IsBoundedAtImInfty (fun τ : ℍ ↦ h r τ)
      rw [hsub]
      exact (isBoundedAtImInfty_Pcal0Vec_sub r).sub (isBoundedAtImInfty_maassPoincare0Vec_sub r))
  ext r τ; exact sub_eq_zero.mp (congrFun (congrFun hh0 r) τ)

/-- Exact identification $\mathcal P_2 = P_{-3/2, 4, 2}$ (`eq:P-identification`). -/
theorem Pcal2Vec_eq_maassPoincare2Vec : Pcal2Vec = maassPoincare2Vec := by
  let h : ZMod 4 → ℍ → ℂ := fun r τ ↦ Pcal2Vec r τ - maassPoincare2Vec r τ
  have hh0 : h = 0 := eq_zero_of_negThreeHalves_weil_bounded
    (fun r ↦ (mdifferentiable_Pcal2Vec r).sub (mdifferentiable_maassPoincare2Vec r))
    (fun γ r τ ↦ by
      dsimp only [h]
      rw [Pcal2Vec_transform γ r τ, maassPoincare2Vec_transform γ r τ]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub])
    (fun r ↦ by
      have hsub : (fun τ : ℍ ↦ h r τ) = fun τ : ℍ ↦
          (Pcal2Vec r τ - if r = 2 then 2 * (q8 τ ^ 4)⁻¹ else 0) -
          (maassPoincare2Vec r τ - if r = 2 then 2 * (q8 τ ^ 4)⁻¹ else 0) := by
        ext τ; dsimp only [h]; ring
      change IsBoundedAtImInfty (fun τ : ℍ ↦ h r τ)
      rw [hsub]
      exact (isBoundedAtImInfty_Pcal2Vec_sub r).sub (isBoundedAtImInfty_maassPoincare2Vec_sub r))
  ext r τ; exact sub_eq_zero.mp (congrFun (congrFun hh0 r) τ)

end

end Papers.arxiv_2607_19427
