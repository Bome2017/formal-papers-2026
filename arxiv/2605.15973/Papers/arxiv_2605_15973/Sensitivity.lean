module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Eigenvalue Sensitivity Formulas and Closed-Form Zone Product Integrals

Rigorous eigenvalue derivative formulas `∂λ/∂v_k`, `∂λ/∂R`, and `∂λ/∂P` along differentiable
eigenpair branches using the adjoint eigenfunction pairing, together with closed-form evaluation of
the exponential product integrals on each chromatographic zone (`arXiv:2605.15973`, Section 5 and
Appendix A.3).

## Main declarations

* `eigenpairPairingIntegral`, `velocityInletBoundaryTerm`.
* `hasDerivAt_eigenvalue_velocity`, `hasDerivAt_eigenvalue_R`, `hasDerivAt_eigenvalue_P`.
* `zoneExpProductIntegral`, `zoneExpProductIntegral_eq_of_add_eq_zero`,
  `zoneExpProductIntegral_eq_of_add_ne_zero`, `integral_modal_product`.

## Source correspondence

* Section 5 & Appendix A.3, `\eqref{lapri1}`, `\eqref{lapriR}`, `\eqref{lapriP}`:
  `hasDerivAt_eigenvalue_velocity`, `hasDerivAt_eigenvalue_R`, `hasDerivAt_eigenvalue_P`,
  `zoneExpProductIntegral_eq_of_add_eq_zero`, `zoneExpProductIntegral_eq_of_add_ne_zero`,
  `integral_modal_product`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

private lemma inner_TMBComplexSpace_eq_integral (u w : TMBComplexSpace) :
    ⟪u, w⟫_ℂ = ∫ x in Set.Ioo (-2 : ℝ) 2,
      (w.fst x * star (u.fst x) + w.snd x * star (u.snd x)) := by
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    ← MeasureTheory.integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    change ⟪u.fst x, w.fst x⟫_ℂ + ⟪u.snd x, w.snd x⟫_ℂ = _; simp [RCLike.inner_apply])

private lemma integrableOn_and_integral_bilinear (a b c d : ℂ) (u w : TMBComplexSpace) :
    IntegrableOn (fun x ↦ ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + d * u.snd x) * star (w.snd x))) (Set.Ioo (-2 : ℝ) 2) volume ∧
    (∫ x in Set.Ioo (-2 : ℝ) 2, ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + d * u.snd x) * star (w.snd x))) =
      a * ⟪w.fst, u.fst⟫_ℂ + b * ⟪w.fst, u.snd⟫_ℂ +
        c * ⟪w.snd, u.fst⟫_ℂ + d * ⟪w.snd, u.snd⟫_ℂ := by
  have hi1 := (L2.integrable_inner w.fst u.fst).const_mul a
  have hi2 := (L2.integrable_inner w.fst u.snd).const_mul b
  have hi3 := (L2.integrable_inner w.snd u.fst).const_mul c
  have hi4 := (L2.integrable_inner w.snd u.snd).const_mul d
  have hcongr : (fun x ↦ a * ⟪w.fst x, u.fst x⟫_ℂ + b * ⟪w.fst x, u.snd x⟫_ℂ +
        c * ⟪w.snd x, u.fst x⟫_ℂ + d * ⟪w.snd x, u.snd x⟫_ℂ) =
      fun x ↦ ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + d * u.snd x) * star (w.snd x)) := by
    ext x; simp only [RCLike.inner_apply, Complex.star_def]; ring
  refine ⟨hcongr ▸ (((hi1.add hi2).add hi3).add hi4), ?_⟩
  rw [← hcongr, MeasureTheory.integral_add (f := fun x ↦ a * ⟪w.fst x, u.fst x⟫_ℂ +
        b * ⟪w.fst x, u.snd x⟫_ℂ + c * ⟪w.snd x, u.fst x⟫_ℂ) ((hi1.add hi2).add hi3) hi4,
    MeasureTheory.integral_add (f := fun x ↦ a * ⟪w.fst x, u.fst x⟫_ℂ + b * ⟪w.fst x, u.snd x⟫_ℂ)
      (hi1.add hi2) hi3, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def]

private lemma memLp_of_isInH1 {a b : ℝ} {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval a b f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) := TauCeti.isInL2Interval_iff.mp hf.isInL2Interval

private lemma deriv_sum_two_cexp (A α : Fin 2 → ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ ∑ j : Fin 2, A j * Complex.exp (α j * (y : ℂ))) x =
      ∑ j : Fin 2, (A j * α j) * Complex.exp (α j * (x : ℂ)) :=
  (HasDerivAt.fun_sum fun j _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ α j * (y : ℂ)) (α j) x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul _
    simpa [mul_assoc, mul_comm (Complex.exp _)] using hlin.cexp.const_mul (A j)).deriv

/-! ### 4. Sensitivity Differentiation Formulas for Eigenvalues -/

/-- Sesquilinear pairing integral `∫_{-2}^2 (c c̄* + q q̄*) dx` appearing in the denominator of
the sensitivity formulas, equal to `⟪w, u⟫_ℂ = star ⟪u, w⟫_ℂ` in `TMBComplexSpace`. -/
noncomputable def eigenpairPairingIntegral (u w : TMBComplexSpace) : ℂ :=
  ∫ x in Set.Ioo (-2 : ℝ) 2, (u.fst x * star (w.fst x) + u.snd x * star (w.snd x))
theorem eigenpairPairingIntegral_eq_inner (u w : TMBComplexSpace) :
    eigenpairPairingIntegral u w = ⟪w, u⟫_ℂ := (inner_TMBComplexSpace_eq_integral w u).symm
theorem eigenpairPairingIntegral_eq_star_inner (u w : TMBComplexSpace) :
    eigenpairPairingIntegral u w = star ⟪u, w⟫_ℂ := by
  rw [eigenpairPairingIntegral_eq_inner, Complex.star_def, inner_conj_symm]
theorem eigenpairPairingIntegral_ne_zero_iff {u w : TMBComplexSpace} :
    eigenpairPairingIntegral u w ≠ 0 ↔ ⟪u, w⟫_ℂ ≠ 0 := by
  rw [eigenpairPairingIntegral_eq_star_inner, star_ne_zero]

/-- Signed inlet-port trace product for zone `k : Fin 4` in the velocity sensitivity numerator:
`-c(-2⁺) c̄*(-2⁺)` for `k = 0`, `+c(0⁻) c̄*(0⁻)` for `k = 1`, `-c(0⁺) c̄*(0⁺)` for `k = 2`,
and `+c(2⁻) c̄*(2⁻)` for `k = 3`. -/
noncomputable def velocityInletBoundaryTerm (v : Fin 4 → ℝ) (u : tmbDomainComplex v)
    (w : tmbAdjointDomainComplex v) (k : Fin 4) : ℂ :=
  match k with
  | 0 => -cTraceLeftComplex v u 0 * star (cAdjTraceLeftComplex v w 0)
  | 1 => cTraceRightComplex v u 1 * star (cAdjTraceRightComplex v w 1)
  | 2 => -cTraceLeftComplex v u 2 * star (cAdjTraceLeftComplex v w 2)
  | 3 => cTraceRightComplex v u 3 * star (cAdjTraceRightComplex v w 3)

private noncomputable def zoneOneLp (i : Fin 4) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
  (memLp_of_isInH1 (TauCeti.isInH1Interval_of_contDiff
    (contDiff_const (c := (1 : ℂ))))).toLp (fun _ : ℝ ↦ (1 : ℂ))
private noncomputable def zoneLeftAffineLp (i : Fin 4) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
  (memLp_of_isInH1 (TauCeti.isInH1Interval_leftAffineTest (zoneLeft i) (zoneRight i))).toLp
    (TauCeti.leftAffineTest (zoneLeft i) (zoneRight i))
private noncomputable def zoneRightAffineLp (i : Fin 4) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
  (memLp_of_isInH1 (TauCeti.isInH1Interval_rightAffineTest (zoneLeft i) (zoneRight i))).toLp
    (TauCeti.rightAffineTest (zoneLeft i) (zoneRight i))

private lemma zoneOneLp_ae (i : Fin 4) :
    (zoneOneLp i : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun _ ↦ (1 : ℂ) := MemLp.coeFn_toLp _

private lemma zoneLeftAffineLp_ae (i : Fin 4) :
    (zoneLeftAffineLp i : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      TauCeti.leftAffineTest (zoneLeft i) (zoneRight i) := MemLp.coeFn_toLp _

private lemma zoneRightAffineLp_ae (i : Fin 4) :
    (zoneRightAffineLp i : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      TauCeti.rightAffineTest (zoneLeft i) (zoneRight i) := MemLp.coeFn_toLp _

private lemma traceLeft_eq_zone_inner (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceLeftComplex f i =
      ⟪zoneOneLp i, zoneRestrictLp ℂ i f.1⟫_ℂ - ⟪zoneLeftAffineLp i, zoneGradComplex f i⟫_ℂ := by
  have hle := (zoneLeft_lt_zoneRight i).le; have hne := (zoneLeft_lt_zoneRight i).ne
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hle (zonePieceComplex_isInH1 f i)
    (TauCeti.isInH1Interval_leftAffineTest (zoneLeft i) (zoneRight i))
  rw [TauCeti.leftAffineTest_left hne, TauCeti.leftAffineTest_right, star_one, star_zero,
    mul_zero, mul_one, zero_sub] at hibp
  have hi1 : ⟪zoneOneLp i, zoneRestrictLp ℂ i f.1⟫_ℂ = -(∫ x in zoneLeft i..zoneRight i,
      zonePieceComplex f i x *
        star (deriv (TauCeti.leftAffineTest (zoneLeft i) (zoneRight i)) x)) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [zoneOneLp_ae i, zoneRestrictLp_ae ℂ i f.1, zonePieceComplex_ae f i]
      with x p1 p2 p3
    change ⟪zoneOneLp i x, (zoneRestrictLp ℂ i f.1) x⟫_ℂ = _
    rw [RCLike.inner_apply, p1, p2, p3, TauCeti.deriv_leftAffineTest, zoneRight_sub_zoneLeft]; simp
  have hi2 : ⟪zoneLeftAffineLp i, zoneGradComplex f i⟫_ℂ = ∫ x in zoneLeft i..zoneRight i,
      deriv (zonePieceComplex f i) x *
        star (TauCeti.leftAffineTest (zoneLeft i) (zoneRight i) x) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [zoneLeftAffineLp_ae i, zoneGradComplex_ae f i] with x p1 p2
    change ⟪zoneLeftAffineLp i x, zoneGradComplex f i x⟫_ℂ = _
    rw [RCLike.inner_apply, p1, p2, Complex.star_def]
  rw [hi1, hi2, traceLeftComplex_def]; linear_combination hibp

private lemma traceRight_eq_zone_inner (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceRightComplex f i =
      ⟪zoneOneLp i, zoneRestrictLp ℂ i f.1⟫_ℂ + ⟪zoneRightAffineLp i, zoneGradComplex f i⟫_ℂ := by
  have hle := (zoneLeft_lt_zoneRight i).le; have hne := (zoneLeft_lt_zoneRight i).ne
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hle (zonePieceComplex_isInH1 f i)
    (TauCeti.isInH1Interval_rightAffineTest (zoneLeft i) (zoneRight i))
  rw [TauCeti.rightAffineTest_left, TauCeti.rightAffineTest_right hne, star_one, star_zero,
    mul_zero, mul_one, sub_zero] at hibp
  have hi1 : ⟪zoneOneLp i, zoneRestrictLp ℂ i f.1⟫_ℂ = ∫ x in zoneLeft i..zoneRight i,
      zonePieceComplex f i x *
        star (deriv (TauCeti.rightAffineTest (zoneLeft i) (zoneRight i)) x) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [zoneOneLp_ae i, zoneRestrictLp_ae ℂ i f.1, zonePieceComplex_ae f i]
      with x p1 p2 p3
    change ⟪zoneOneLp i x, (zoneRestrictLp ℂ i f.1) x⟫_ℂ = _
    rw [RCLike.inner_apply, p1, p2, p3, TauCeti.deriv_rightAffineTest, zoneRight_sub_zoneLeft]; simp
  have hi2 : ⟪zoneRightAffineLp i, zoneGradComplex f i⟫_ℂ = ∫ x in zoneLeft i..zoneRight i,
      deriv (zonePieceComplex f i) x *
        star (TauCeti.rightAffineTest (zoneLeft i) (zoneRight i) x) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [zoneRightAffineLp_ae i, zoneGradComplex_ae f i] with x p1 p2
    change ⟪zoneRightAffineLp i x, zoneGradComplex f i x⟫_ℂ = _
    rw [RCLike.inner_apply, p1, p2, Complex.star_def]
  rw [hi1, hi2, traceRightComplex_def]; linear_combination -hibp

private lemma zoneGradComplex_eq_of_eigenpair {v : Fin 4 → ℝ} {R P : ℝ} {lam : ℂ}
    {u : (tmbOperatorComplex v R P).domain} {i : Fin 4} (hvi : v i ≠ 0)
    (heig : tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace)) :
    let uD : tmbDomainComplex v := u
    zoneGradComplex (cPieceComplex uD) i =
      (-((lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ))) •
          zoneRestrictLp ℂ i (u : TMBComplexSpace).fst +
        (((R * P : ℝ) : ℂ) / (v i : ℂ)) • zoneRestrictLp ℂ i (u : TMBComplexSpace).snd := by
  intro uD; have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi; apply Lp.ext
  let a1 : ℂ := -((lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ))
  let a2 : ℂ := ((R * P : ℝ) : ℂ) / (v i : ℂ)
  have heig_fst := congrArg (fun z : TMBComplexSpace ↦ z.fst) heig
  filter_upwards [zoneGradComplex_ae (cPieceComplex uD) i,
    tmbOperatorComplex_apply_fst_ae_zone v R P u i,
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul lam (u : TMBComplexSpace).fst),
    zonePieceComplex_ae (cPieceComplex uD) i, zonePieceComplex_ae (qPieceComplex uD) i,
    Lp.coeFn_add (a1 • zoneRestrictLp ℂ i (u : TMBComplexSpace).fst)
      (a2 • zoneRestrictLp ℂ i (u : TMBComplexSpace).snd),
    Lp.coeFn_smul a1 (zoneRestrictLp ℂ i (u : TMBComplexSpace).fst),
    Lp.coeFn_smul a2 (zoneRestrictLp ℂ i (u : TMBComplexSpace).snd),
    zoneRestrictLp_ae ℂ i (u : TMBComplexSpace).fst,
    zoneRestrictLp_ae ℂ i (u : TMBComplexSpace).snd] with x p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have p4' : (u : TMBComplexSpace).fst x = zonePieceComplex (cPieceComplex uD) i x := p4
  have p5' : (u : TMBComplexSpace).snd x = zonePieceComplex (qPieceComplex uD) i x := p5
  have heq : -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex uD) i) x -
      ((R * P ^ 2 : ℝ) : ℂ) * zonePieceComplex (cPieceComplex uD) i x +
      ((R * P : ℝ) : ℂ) * zonePieceComplex (qPieceComplex uD) i x =
      lam * zonePieceComplex (cPieceComplex uD) i x := by
    rw [← p2, heig_fst, WithLp.smul_fst, p3, Pi.smul_apply, smul_eq_mul, p4']
  rw [p1, p6, Pi.add_apply, p7, p8, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    p9, p10, p4', p5']; dsimp only [a1, a2]; field_simp [hvc]; linear_combination -heq

private lemma continuousAt_zoneGradComplex_of_branch {v : ℝ → Fin 4 → ℝ} {R P : ℝ → ℝ}
    {s₀ : ℝ} {lam : ℝ → ℂ} {u : ∀ s, (tmbOperatorComplex (v s) (R s) (P s)).domain}
    (hv₀ : ∀ i, 0 < v s₀ i) (hv_cont : ∀ i, ContinuousAt (fun s ↦ v s i) s₀)
    (hR_cont : ContinuousAt R s₀) (hP_cont : ContinuousAt P s₀)
    (hlam_cont : ContinuousAt lam s₀) (hu_cont : ContinuousAt (fun s ↦ (u s : TMBComplexSpace)) s₀)
    (heig : ∀ s, tmbOperatorComplex (v s) (R s) (P s) (u s) = lam s • (u s : TMBComplexSpace))
    (i : Fin 4) :
    ContinuousAt (fun s ↦ zoneGradComplex (cPieceComplex (u s : tmbDomainComplex (v s))) i) s₀ := by
  have hev_eq : (fun s ↦ zoneGradComplex (cPieceComplex (u s : tmbDomainComplex (v s))) i) =ᶠ[𝓝 s₀]
      fun s ↦ (-((lam s + ((R s * P s ^ 2 : ℝ) : ℂ)) / (v s i : ℂ))) •
          zoneRestrictLp ℂ i (u s : TMBComplexSpace).fst +
        (((R s * P s : ℝ) : ℂ) / (v s i : ℂ)) • zoneRestrictLp ℂ i (u s : TMBComplexSpace).snd :=
    ((hv_cont i).eventually_ne (hv₀ i).ne').mono
      fun s hs ↦ zoneGradComplex_eq_of_eigenpair hs (heig s)
  refine ContinuousAt.congr ?_ hev_eq.symm
  have hfst := (zoneRestrictLp ℂ i).continuous.continuousAt.comp
    ((WithLp.fstL 2 ℂ _ _).continuous.continuousAt.comp hu_cont)
  have hsnd := (zoneRestrictLp ℂ i).continuous.continuousAt.comp
    ((WithLp.sndL 2 ℂ _ _).continuous.continuousAt.comp hu_cont)
  have hvi_c := Complex.continuous_ofReal.continuousAt.comp (hv_cont i)
  have hvi_ne : (v s₀ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv₀ i).ne'
  exact (((hlam_cont.add (Complex.continuous_ofReal.continuousAt.comp
      (hR_cont.mul (hP_cont.pow 2)))).div hvi_c hvi_ne).neg.smul hfst).add
    (((Complex.continuous_ofReal.continuousAt.comp (hR_cont.mul hP_cont)).div hvi_c hvi_ne).smul
      hsnd)

private lemma hasDerivAt_sub_real_mul_continuous {s₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} {g : ℝ → ℂ}
    (hf : HasDerivAt f f' s₀) (hg : ContinuousAt g s₀) :
    HasDerivAt (fun s ↦ ((f s - f s₀ : ℝ) : ℂ) * g s) ((f' : ℂ) * g s₀) s₀ := by
  have hfc : HasDerivAt (fun s ↦ ((f s - f s₀ : ℝ) : ℂ)) (f' : ℂ) s₀ := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s₀ (hf.sub_const (f s₀))
  rw [hasDerivAt_iff_tendsto_slope_zero] at hfc ⊢
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at hfc ⊢
  have hrew : (fun t : ℝ ↦ t⁻¹ • (((f (s₀ + t) - f s₀ : ℝ) : ℂ) * g (s₀ + t))) =
      fun t : ℝ ↦ (t⁻¹ • ((f (s₀ + t) - f s₀ : ℝ) : ℂ)) * g (s₀ + t) :=
    funext fun t ↦ by simp only [Complex.real_smul, mul_assoc]
  rw [hrew]
  have hgt : Tendsto (fun t : ℝ ↦ g (s₀ + t)) (𝓝[≠] 0) (𝓝 (g s₀)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ g (s₀ + t)) 0 :=
      (by simpa only [add_zero] using hg : ContinuousAt g (s₀ + 0)).comp
        (continuousAt_const.add continuousAt_id)
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hfc.mul hgt

private lemma hasDerivAt_neg_sub_real_mul_continuous {s₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ} {g : ℝ → ℂ}
    (hf : HasDerivAt f f' s₀) (hg : ContinuousAt g s₀) :
    HasDerivAt (fun s ↦ -((f s - f s₀ : ℝ) : ℂ) * g s) (-((f' : ℂ) * g s₀)) s₀ :=
  (hasDerivAt_sub_real_mul_continuous hf hg).fun_neg.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by ring)

private lemma integral_bilinear_sub_eq (a b c d : ℂ) (u w : TMBComplexSpace) :
    (∫ x in Set.Ioo (-2 : ℝ) 2, ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x - d * u.snd x) * star (w.snd x))) =
      a * ⟪w.fst, u.fst⟫_ℂ + b * ⟪w.fst, u.snd⟫_ℂ +
        c * ⟪w.snd, u.fst⟫_ℂ - d * ⟪w.snd, u.snd⟫_ℂ := by
  have h1 : (∫ x in Set.Ioo (-2 : ℝ) 2, ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x - d * u.snd x) * star (w.snd x))) =
      ∫ x in Set.Ioo (-2 : ℝ) 2, ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + (-d) * u.snd x) * star (w.snd x)) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [h1, (integrableOn_and_integral_bilinear a b c (-d) u w).2]; ring

/-- Master eigenvalue sensitivity theorem along any differentiable parameter and eigenpair branch:
differentiating `A(v(s), R(s), P(s)) u(s) = λ(s) u(s)` at `s₀` against an adjoint eigenfunction
`A*(v(s₀), R(s₀), P(s₀)) w₀ = star (λ(s₀)) w₀` with `⟪u(s₀), w₀⟫_ℂ ≠ 0` yields the exact
variational derivative combining all four inlet-port jump contributions, zonewise advection terms,
and zero-order interphase coupling derivatives. -/
theorem hasDerivAt_eigenvalue_of_branch {v : ℝ → Fin 4 → ℝ} {R P : ℝ → ℝ}
    {v' : Fin 4 → ℝ} {R' P' s₀ : ℝ} {lam : ℝ → ℂ}
    {u : ∀ s, (tmbOperatorComplex (v s) (R s) (P s)).domain}
    {w₀ : (tmbAdjointOperatorComplex (v s₀) (R s₀) (P s₀)).domain}
    (hv₀ : ∀ i, 0 < v s₀ i) (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) s₀)
    (hR : HasDerivAt R R' s₀) (hP : HasDerivAt P P' s₀) (hlam : DifferentiableAt ℝ lam s₀)
    (hu : DifferentiableAt ℝ (fun s ↦ (u s : TMBComplexSpace)) s₀)
    (heig : ∀ s, tmbOperatorComplex (v s) (R s) (P s) (u s) = lam s • (u s : TMBComplexSpace))
    (hadj : tmbAdjointOperatorComplex (v s₀) (R s₀) (P s₀) w₀ =
      star (lam s₀) • (w₀ : TMBComplexSpace))
    (hinner : ⟪(u s₀ : TMBComplexSpace), (w₀ : TMBComplexSpace)⟫_ℂ ≠ 0) :
    HasDerivAt lam
      ((∑ k : Fin 4, (v' k : ℂ) * (velocityInletBoundaryTerm (v s₀) (u s₀) w₀ k -
          ∫ x in zoneLeft k..zoneRight k, deriv (zonePieceComplex (cPieceComplex (u s₀)) k) x *
            star (zonePieceComplex (cAdjPieceComplex w₀) k x)) +
        ∫ x in Set.Ioo (-2 : ℝ) 2,
          (((-((R' * P s₀ ^ 2 + 2 * R s₀ * P s₀ * P' : ℝ) : ℂ) * (u s₀ : TMBComplexSpace).fst x +
              ((R' * P s₀ + R s₀ * P' : ℝ) : ℂ) * (u s₀ : TMBComplexSpace).snd x) *
                star ((w₀ : TMBComplexSpace).fst x)) +
           ((((R' * P s₀ + R s₀ * P' : ℝ) : ℂ) * (u s₀ : TMBComplexSpace).fst x -
              (R' : ℂ) * (u s₀ : TMBComplexSpace).snd x) *
                star ((w₀ : TMBComplexSpace).snd x)))) /
        eigenpairPairingIntegral (u s₀ : TMBComplexSpace) (w₀ : TMBComplexSpace)) s₀ := by
  let uD : ∀ s, tmbDomainComplex (v s) := fun s ↦ u s
  let wD : tmbAdjointDomainComplex (v s₀) := w₀
  have hu_cont : ContinuousAt (fun s ↦ (u s : TMBComplexSpace)) s₀ := hu.continuousAt
  have hgrad_cont := continuousAt_zoneGradComplex_of_branch hv₀ (fun i ↦ (hv i).continuousAt)
    hR.continuousAt hP.continuousAt hlam.continuousAt hu_cont heig
  have hfst_z : ∀ i, ContinuousAt (fun s ↦ zoneRestrictLp ℂ i (u s : TMBComplexSpace).fst) s₀ :=
    fun i ↦ (zoneRestrictLp ℂ i).continuous.continuousAt.comp
      ((WithLp.fstL 2 ℂ _ _).continuous.continuousAt.comp hu_cont)
  have htrL_cont : ∀ i, ContinuousAt (fun s ↦ cTraceLeftComplex (v s) (uD s) i) s₀ := fun i ↦ by
    rw [show (fun s ↦ cTraceLeftComplex (v s) (uD s) i) = fun s ↦
        ⟪zoneOneLp i, zoneRestrictLp ℂ i (u s : TMBComplexSpace).fst⟫_ℂ -
          ⟪zoneLeftAffineLp i, zoneGradComplex (cPieceComplex (uD s)) i⟫_ℂ from
      funext fun s ↦ traceLeft_eq_zone_inner (cPieceComplex (uD s)) i]
    exact (continuousAt_const.inner (hfst_z i)).sub (continuousAt_const.inner (hgrad_cont i))
  have htrR_cont : ∀ i, ContinuousAt (fun s ↦ cTraceRightComplex (v s) (uD s) i) s₀ := fun i ↦ by
    rw [show (fun s ↦ cTraceRightComplex (v s) (uD s) i) = fun s ↦
        ⟪zoneOneLp i, zoneRestrictLp ℂ i (u s : TMBComplexSpace).fst⟫_ℂ +
          ⟪zoneRightAffineLp i, zoneGradComplex (cPieceComplex (uD s)) i⟫_ℂ from
      funext fun s ↦ traceRight_eq_zone_inner (cPieceComplex (uD s)) i]
    exact (continuousAt_const.inner (hfst_z i)).add (continuousAt_const.inner (hgrad_cont i))
  have hadv_cont : ∀ i, ContinuousAt (fun s ↦ ∫ x in zoneLeft i..zoneRight i,
      deriv (zonePieceComplex (cPieceComplex (uD s)) i) x *
        star (zonePieceComplex (cAdjPieceComplex wD) i x)) s₀ := fun i ↦ by
    have heq : ∀ s, (∫ x in zoneLeft i..zoneRight i,
        deriv (zonePieceComplex (cPieceComplex (uD s)) i) x *
          star (zonePieceComplex (cAdjPieceComplex wD) i x)) =
        ⟪zoneRestrictLp ℂ i (w₀ : TMBComplexSpace).fst,
          zoneGradComplex (cPieceComplex (uD s)) i⟫_ℂ := fun s ↦ by
      rw [L2.inner_def, intervalIntegral.integral_of_le (zoneLeft_lt_zoneRight i).le,
        integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [zoneRestrictLp_ae ℂ i (w₀ : TMBComplexSpace).fst,
        zonePieceComplex_ae (cAdjPieceComplex wD) i,
        zoneGradComplex_ae (cPieceComplex (uD s)) i] with x p1 p2 p3
      have p2' : (w₀ : TMBComplexSpace).fst x = zonePieceComplex (cAdjPieceComplex wD) i x := p2
      rw [RCLike.inner_apply, p1, p2', p3, Complex.star_def]
    simp_rw [heq]; exact continuousAt_const.inner (hgrad_cont i)
  let N : ℝ → ℂ := fun s ↦ (lam s - lam s₀) * ⟪(w₀ : TMBComplexSpace), (u s : TMBComplexSpace)⟫_ℂ
  have hN_eq : ∀ s, N s =
      -((v s 0 - v s₀ 0 : ℝ) : ℂ) *
          (cTraceLeftComplex (v s) (uD s) 0 * star (cAdjTraceLeftComplex (v s₀) wD 0)) +
        ((v s 1 - v s₀ 1 : ℝ) : ℂ) *
          (cTraceRightComplex (v s) (uD s) 1 * star (cAdjTraceRightComplex (v s₀) wD 1)) -
        ((v s 2 - v s₀ 2 : ℝ) : ℂ) *
          (cTraceLeftComplex (v s) (uD s) 2 * star (cAdjTraceLeftComplex (v s₀) wD 2)) +
        ((v s 3 - v s₀ 3 : ℝ) : ℂ) *
          (cTraceRightComplex (v s) (uD s) 3 * star (cAdjTraceRightComplex (v s₀) wD 3)) -
        ∑ i : Fin 4, ((v s i - v s₀ i : ℝ) : ℂ) * (∫ x in zoneLeft i..zoneRight i,
          deriv (zonePieceComplex (cPieceComplex (uD s)) i) x *
            star (zonePieceComplex (cAdjPieceComplex wD) i x)) +
        (-((R s * P s ^ 2 - R s₀ * P s₀ ^ 2 : ℝ) : ℂ) *
            ⟪(w₀ : TMBComplexSpace).fst, (u s : TMBComplexSpace).fst⟫_ℂ +
          ((R s * P s - R s₀ * P s₀ : ℝ) : ℂ) *
            ⟪(w₀ : TMBComplexSpace).fst, (u s : TMBComplexSpace).snd⟫_ℂ +
          ((R s * P s - R s₀ * P s₀ : ℝ) : ℂ) *
            ⟪(w₀ : TMBComplexSpace).snd, (u s : TMBComplexSpace).fst⟫_ℂ -
          ((R s - R s₀ : ℝ) : ℂ) *
            ⟪(w₀ : TMBComplexSpace).snd, (u s : TMBComplexSpace).snd⟫_ℂ) := fun s ↦ by
    have hgreen := inner_tmbOperatorComplex_sub_inner_adjoint (v s) (v s₀) (R s) (P s)
      (R s₀) (P s₀) (u s) w₀
    have hlhs : ⟪(w₀ : TMBComplexSpace), tmbOperatorComplex (v s) (R s) (P s) (u s)⟫_ℂ -
        ⟪tmbAdjointOperatorComplex (v s₀) (R s₀) (P s₀) w₀, (u s : TMBComplexSpace)⟫_ℂ = N s := by
      rw [heig s, hadj, inner_smul_right, inner_smul_left]
      simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [hlhs, integral_bilinear_sub_eq] at hgreen; linear_combination hgreen
  have hRP2 : HasDerivAt (fun s ↦ R s * P s ^ 2) (R' * P s₀ ^ 2 + 2 * R s₀ * P s₀ * P') s₀ := by
    have hp2 : HasDerivAt (fun s ↦ P s ^ 2) (2 * P s₀ * P') s₀ :=
      ((hP.mul hP).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (P s))).congr_deriv
        (by ring)
    exact (hR.mul hp2).congr_deriv (by ring)
  have hRP : HasDerivAt (fun s ↦ R s * P s) (R' * P s₀ + R s₀ * P') s₀ := hR.mul hP
  have hfst_cont : ContinuousAt (fun s ↦ (u s : TMBComplexSpace).fst) s₀ :=
    (WithLp.fstL 2 ℂ _ _).continuous.continuousAt.comp hu_cont
  have hsnd_cont : ContinuousAt (fun s ↦ (u s : TMBComplexSpace).snd) s₀ :=
    (WithLp.sndL 2 ℂ _ _).continuous.continuousAt.comp hu_cont
  have hd_b0 := hasDerivAt_neg_sub_real_mul_continuous (hv 0)
    ((htrL_cont 0).mul_const (star (cAdjTraceLeftComplex (v s₀) wD 0)))
  have hd_b1 := hasDerivAt_sub_real_mul_continuous (hv 1)
    ((htrR_cont 1).mul_const (star (cAdjTraceRightComplex (v s₀) wD 1)))
  have hd_b2 := hasDerivAt_sub_real_mul_continuous (hv 2)
    ((htrL_cont 2).mul_const (star (cAdjTraceLeftComplex (v s₀) wD 2)))
  have hd_b3 := hasDerivAt_sub_real_mul_continuous (hv 3)
    ((htrR_cont 3).mul_const (star (cAdjTraceRightComplex (v s₀) wD 3)))
  have hd_adv := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun i _ ↦
    hasDerivAt_sub_real_mul_continuous (hv i) (hadv_cont i)
  have hd_z1 := hasDerivAt_neg_sub_real_mul_continuous hRP2
    ((continuousAt_const (y := (w₀ : TMBComplexSpace).fst)).inner hfst_cont)
  have hd_z2 := hasDerivAt_sub_real_mul_continuous hRP
    ((continuousAt_const (y := (w₀ : TMBComplexSpace).fst)).inner hsnd_cont)
  have hd_z3 := hasDerivAt_sub_real_mul_continuous hRP
    ((continuousAt_const (y := (w₀ : TMBComplexSpace).snd)).inner hfst_cont)
  have hd_z4 := hasDerivAt_sub_real_mul_continuous hR
    ((continuousAt_const (y := (w₀ : TMBComplexSpace).snd)).inner hsnd_cont)
  have hN_deriv_raw :=
    (((((hd_b0.fun_add hd_b1).fun_sub hd_b2).fun_add hd_b3).fun_sub hd_adv).fun_add
      (((hd_z1.fun_add hd_z2).fun_add hd_z3).fun_sub hd_z4)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hN_eq s)
  set num := ∑ k : Fin 4, (v' k : ℂ) * (velocityInletBoundaryTerm (v s₀) (uD s₀) wD k -
        ∫ x in zoneLeft k..zoneRight k, deriv (zonePieceComplex (cPieceComplex (uD s₀)) k) x *
          star (zonePieceComplex (cAdjPieceComplex wD) k x)) +
    ∫ x in Set.Ioo (-2 : ℝ) 2,
      (((-((R' * P s₀ ^ 2 + 2 * R s₀ * P s₀ * P' : ℝ) : ℂ) * (u s₀ : TMBComplexSpace).fst x +
          ((R' * P s₀ + R s₀ * P' : ℝ) : ℂ) * (u s₀ : TMBComplexSpace).snd x) *
            star ((w₀ : TMBComplexSpace).fst x)) +
       ((((R' * P s₀ + R s₀ * P' : ℝ) : ℂ) * (u s₀ : TMBComplexSpace).fst x -
          (R' : ℂ) * (u s₀ : TMBComplexSpace).snd x) * star ((w₀ : TMBComplexSpace).snd x)))
  have hN_deriv : HasDerivAt N num s₀ := hN_deriv_raw.congr_deriv <| by
    dsimp only [num]
    rw [integral_bilinear_sub_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [velocityInletBoundaryTerm]; ring
  have hden_ne : ⟪(w₀ : TMBComplexSpace), (u s₀ : TMBComplexSpace)⟫_ℂ ≠ 0 := by
    rw [← eigenpairPairingIntegral_eq_inner]; exact eigenpairPairingIntegral_ne_zero_iff.mpr hinner
  rw [hasDerivAt_iff_tendsto_slope_zero] at hN_deriv ⊢
  simp only [show N s₀ = 0 by simp [N], sub_zero] at hN_deriv
  rw [eigenpairPairingIntegral_eq_inner]
  have hden_comp : ContinuousAt (fun t : ℝ ↦
      ⟪(w₀ : TMBComplexSpace), (u (s₀ + t) : TMBComplexSpace)⟫_ℂ) 0 :=
    (by
      have h0 : s₀ + (0 : ℝ) = s₀ := add_zero s₀
      exact h0.symm ▸ (continuousAt_const.inner hu_cont) :
      ContinuousAt (fun s ↦ ⟪(w₀ : TMBComplexSpace), (u s : TMBComplexSpace)⟫_ℂ) (s₀ + 0)).comp
      (continuousAt_const.add continuousAt_id)
  have hden_tend : Tendsto (fun t : ℝ ↦
      ⟪(w₀ : TMBComplexSpace), (u (s₀ + t) : TMBComplexSpace)⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ⟪(w₀ : TMBComplexSpace), (u s₀ : TMBComplexSpace)⟫_ℂ) := by
    have h0 : s₀ + (0 : ℝ) = s₀ := add_zero s₀
    have ht : Tendsto (fun t : ℝ ↦
        ⟪(w₀ : TMBComplexSpace), (u (s₀ + t) : TMBComplexSpace)⟫_ℂ) (𝓝[≠] 0)
        (𝓝 ⟪(w₀ : TMBComplexSpace), (u (s₀ + 0) : TMBComplexSpace)⟫_ℂ) :=
      hden_comp.tendsto.mono_left nhdsWithin_le_nhds
    exact (congrArg (fun x ↦ 𝓝 ⟪(w₀ : TMBComplexSpace), (u x : TMBComplexSpace)⟫_ℂ) h0) ▸ ht
  have hev_den : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ⟪(w₀ : TMBComplexSpace), (u (s₀ + t) : TMBComplexSpace)⟫_ℂ ≠ 0 :=
    hden_tend.eventually_ne hden_ne
  have hquot : (fun t : ℝ ↦ t⁻¹ • (lam (s₀ + t) - lam s₀)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ ↦ (t⁻¹ • N (s₀ + t)) /
        ⟪(w₀ : TMBComplexSpace), (u (s₀ + t) : TMBComplexSpace)⟫_ℂ := by
    filter_upwards [hev_den] with t ht; simp only [N, Algebra.smul_def]; field_simp [ht]
  exact Tendsto.congr' hquot.symm (hN_deriv.div hden_tend hden_ne)

/-- Partial derivative of an eigenvalue `λ` with respect to zone velocity `v_k` (`k : Fin 4`),
including both the inlet-port boundary jump term `velocityInletBoundaryTerm` and the zone `I_k`
advection integral `-∫_{x_k}^{x_{k+1}} c_x c̄* dx`. -/
theorem hasDerivAt_eigenvalue_velocity {v₀ : Fin 4 → ℝ} {R₀ P₀ : ℝ} (k : Fin 4)
    {lam : ℝ → ℂ} {u : ∀ s, (tmbOperatorComplex (Function.update v₀ k s) R₀ P₀).domain}
    {w₀ : (tmbAdjointOperatorComplex v₀ R₀ P₀).domain}
    (hv₀ : ∀ i, 0 < v₀ i) (hlam : DifferentiableAt ℝ lam (v₀ k))
    (hu : DifferentiableAt ℝ (fun s ↦ (u s : TMBComplexSpace)) (v₀ k))
    (heig : ∀ s, tmbOperatorComplex (Function.update v₀ k s) R₀ P₀ (u s) =
      lam s • (u s : TMBComplexSpace))
    (hadj : tmbAdjointOperatorComplex v₀ R₀ P₀ w₀ = star (lam (v₀ k)) • (w₀ : TMBComplexSpace))
    (hinner : ⟪(u (v₀ k) : TMBComplexSpace), (w₀ : TMBComplexSpace)⟫_ℂ ≠ 0) :
    let u₀ : tmbDomainComplex v₀ := Function.update_eq_self k v₀ ▸ u (v₀ k)
    HasDerivAt lam
      ((velocityInletBoundaryTerm v₀ u₀ w₀ k - ∫ x in zoneLeft k..zoneRight k,
          deriv (zonePieceComplex (cPieceComplex u₀) k) x *
            star (zonePieceComplex (cAdjPieceComplex w₀) k x)) /
        eigenpairPairingIntegral (u (v₀ k) : TMBComplexSpace) (w₀ : TMBComplexSpace)) (v₀ k) := by
  intro u₀
  have hv_deriv : ∀ i : Fin 4, HasDerivAt (fun s ↦ Function.update v₀ k s i)
      (if i = k then (1 : ℝ) else 0) (v₀ k) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_id' (v₀ i)
    · simpa [Function.update_of_ne hik, hik] using hasDerivAt_const (v₀ k) (v₀ i)
  have hupd0 : Function.update v₀ k (v₀ k) = v₀ := Function.update_eq_self k v₀
  let w₀' : (tmbAdjointOperatorComplex (Function.update v₀ k (v₀ k)) R₀ P₀).domain :=
    hupd0.symm ▸ w₀
  have hcast_val : ∀ (v₁ : Fin 4 → ℝ) (heq : v₁ = v₀),
      ((heq.symm ▸ w₀ : (tmbAdjointOperatorComplex v₁ R₀ P₀).domain) : TMBComplexSpace) =
        (w₀ : TMBComplexSpace) := by rintro _ rfl; rfl
  have hcast_adj : ∀ (v₁ : Fin 4 → ℝ) (heq : v₁ = v₀),
      tmbAdjointOperatorComplex v₁ R₀ P₀ (heq.symm ▸ w₀) = star (lam (v₀ k)) •
        ((heq.symm ▸ w₀ : (tmbAdjointOperatorComplex v₁ R₀ P₀).domain) : TMBComplexSpace) := by
    rintro _ rfl; exact hadj
  have hmaster := hasDerivAt_eigenvalue_of_branch
    (v := fun s ↦ Function.update v₀ k s) (R := fun _ ↦ R₀) (P := fun _ ↦ P₀)
    (v' := fun i ↦ if i = k then 1 else 0) (R' := 0) (P' := 0) (s₀ := v₀ k)
    (lam := lam) (u := u) (w₀ := w₀') (by rw [hupd0]; exact hv₀) hv_deriv (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) hlam hu heig (hcast_adj _ hupd0)
    (by simpa only [w₀', hcast_val _ hupd0] using hinner)
  refine hmaster.congr_deriv ?_
  have hcast_num : ∀ (v₁ : Fin 4 → ℝ) (heq : v₁ = v₀)
      (u₁ : (tmbOperatorComplex v₁ R₀ P₀).domain),
      (velocityInletBoundaryTerm v₁ u₁ (heq.symm ▸ w₀) k - ∫ x in zoneLeft k..zoneRight k,
          deriv (zonePieceComplex (cPieceComplex u₁) k) x *
            star (zonePieceComplex (cAdjPieceComplex (heq.symm ▸ w₀)) k x)) =
      velocityInletBoundaryTerm v₀ (heq ▸ (u₁ : tmbDomainComplex v₁)) w₀ k -
        ∫ x in zoneLeft k..zoneRight k,
          deriv (zonePieceComplex (cPieceComplex (heq ▸ (u₁ : tmbDomainComplex v₁))) k) x *
            star (zonePieceComplex (cAdjPieceComplex w₀) k x) := by rintro _ rfl _; rfl
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_zero, neg_zero, sub_zero,
    add_zero, MeasureTheory.integral_zero, w₀', hcast_val _ hupd0]
  exact congrArg (· / _) (hcast_num (Function.update v₀ k (v₀ k)) hupd0 (u (v₀ k)))

/-- Partial derivative of an eigenvalue `λ` with respect to the mass-transfer rate `R`:
`∂λ/∂R = ∫_{-2}^2 (P(-Pc + q)c̄* + (Pc - q)q̄*) dx / ∫_{-2}^2 (c c̄* + q q̄*) dx`. -/
theorem hasDerivAt_eigenvalue_R {v₀ : Fin 4 → ℝ} {R₀ P₀ : ℝ} {lam : ℝ → ℂ}
    {u : ∀ s, (tmbOperatorComplex v₀ s P₀).domain}
    {w₀ : (tmbAdjointOperatorComplex v₀ R₀ P₀).domain}
    (hv₀ : ∀ i, 0 < v₀ i) (hlam : DifferentiableAt ℝ lam R₀)
    (hu : DifferentiableAt ℝ (fun s ↦ (u s : TMBComplexSpace)) R₀)
    (heig : ∀ s, tmbOperatorComplex v₀ s P₀ (u s) = lam s • (u s : TMBComplexSpace))
    (hadj : tmbAdjointOperatorComplex v₀ R₀ P₀ w₀ = star (lam R₀) • (w₀ : TMBComplexSpace))
    (hinner : ⟪(u R₀ : TMBComplexSpace), (w₀ : TMBComplexSpace)⟫_ℂ ≠ 0) :
    HasDerivAt lam
      ((∫ x in Set.Ioo (-2 : ℝ) 2,
          ((P₀ : ℂ) * (-(P₀ : ℂ) * (u R₀ : TMBComplexSpace).fst x +
              (u R₀ : TMBComplexSpace).snd x) * star ((w₀ : TMBComplexSpace).fst x) +
            ((P₀ : ℂ) * (u R₀ : TMBComplexSpace).fst x -
              (u R₀ : TMBComplexSpace).snd x) * star ((w₀ : TMBComplexSpace).snd x))) /
        eigenpairPairingIntegral (u R₀ : TMBComplexSpace) (w₀ : TMBComplexSpace)) R₀ := by
  refine (hasDerivAt_eigenvalue_of_branch (v := fun _ ↦ v₀) (R := id) (P := fun _ ↦ P₀)
    (v' := fun _ ↦ 0) (R' := 1) (P' := 0) (s₀ := R₀) (lam := lam) (u := u) (w₀ := w₀) hv₀
    (fun i ↦ hasDerivAt_const R₀ (v₀ i)) (hasDerivAt_id R₀) (hasDerivAt_const R₀ P₀)
    hlam hu heig hadj hinner).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, id_eq, one_mul,
    mul_zero, add_zero, Complex.ofReal_one]
  congr 1; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    push_cast; ring)

/-- Factored form of `∂λ/∂R`:
`∂λ/∂R = -(∫_{-2}^2 (Pc - q)(P c̄* - q̄*) dx) / ∫_{-2}^2 (c c̄* + q q̄*) dx`. -/
theorem hasDerivAt_eigenvalue_R_factored {v₀ : Fin 4 → ℝ} {R₀ P₀ : ℝ} {lam : ℝ → ℂ}
    {u : ∀ s, (tmbOperatorComplex v₀ s P₀).domain}
    {w₀ : (tmbAdjointOperatorComplex v₀ R₀ P₀).domain}
    (hv₀ : ∀ i, 0 < v₀ i) (hlam : DifferentiableAt ℝ lam R₀)
    (hu : DifferentiableAt ℝ (fun s ↦ (u s : TMBComplexSpace)) R₀)
    (heig : ∀ s, tmbOperatorComplex v₀ s P₀ (u s) = lam s • (u s : TMBComplexSpace))
    (hadj : tmbAdjointOperatorComplex v₀ R₀ P₀ w₀ = star (lam R₀) • (w₀ : TMBComplexSpace))
    (hinner : ⟪(u R₀ : TMBComplexSpace), (w₀ : TMBComplexSpace)⟫_ℂ ≠ 0) :
    HasDerivAt lam
      (-(∫ x in Set.Ioo (-2 : ℝ) 2,
          ((P₀ : ℂ) * (u R₀ : TMBComplexSpace).fst x - (u R₀ : TMBComplexSpace).snd x) *
            ((P₀ : ℂ) * star ((w₀ : TMBComplexSpace).fst x) -
              star ((w₀ : TMBComplexSpace).snd x))) /
        eigenpairPairingIntegral (u R₀ : TMBComplexSpace) (w₀ : TMBComplexSpace)) R₀ := by
  refine (hasDerivAt_eigenvalue_R hv₀ hlam hu heig hadj hinner).congr_deriv ?_
  rw [← MeasureTheory.integral_neg]
  congr 1; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Partial derivative of an eigenvalue `λ` with respect to the equilibrium parameter `P`:
`∂λ/∂P = ∫_{-2}^2 (R(-2Pc + q)c̄* + R c q̄*) dx / ∫_{-2}^2 (c c̄* + q q̄*) dx`. -/
theorem hasDerivAt_eigenvalue_P {v₀ : Fin 4 → ℝ} {R₀ P₀ : ℝ} {lam : ℝ → ℂ}
    {u : ∀ s, (tmbOperatorComplex v₀ R₀ s).domain}
    {w₀ : (tmbAdjointOperatorComplex v₀ R₀ P₀).domain}
    (hv₀ : ∀ i, 0 < v₀ i) (hlam : DifferentiableAt ℝ lam P₀)
    (hu : DifferentiableAt ℝ (fun s ↦ (u s : TMBComplexSpace)) P₀)
    (heig : ∀ s, tmbOperatorComplex v₀ R₀ s (u s) = lam s • (u s : TMBComplexSpace))
    (hadj : tmbAdjointOperatorComplex v₀ R₀ P₀ w₀ = star (lam P₀) • (w₀ : TMBComplexSpace))
    (hinner : ⟪(u P₀ : TMBComplexSpace), (w₀ : TMBComplexSpace)⟫_ℂ ≠ 0) :
    HasDerivAt lam
      ((∫ x in Set.Ioo (-2 : ℝ) 2,
          ((R₀ : ℂ) * (-2 * (P₀ : ℂ) * (u P₀ : TMBComplexSpace).fst x +
              (u P₀ : TMBComplexSpace).snd x) * star ((w₀ : TMBComplexSpace).fst x) +
            (R₀ : ℂ) * (u P₀ : TMBComplexSpace).fst x * star ((w₀ : TMBComplexSpace).snd x))) /
        eigenpairPairingIntegral (u P₀ : TMBComplexSpace) (w₀ : TMBComplexSpace)) P₀ := by
  refine (hasDerivAt_eigenvalue_of_branch (v := fun _ ↦ v₀) (R := fun _ ↦ R₀) (P := id)
    (v' := fun _ ↦ 0) (R' := 0) (P' := 1) (s₀ := P₀) (lam := lam) (u := u) (w₀ := w₀) hv₀
    (fun i ↦ hasDerivAt_const P₀ (v₀ i)) (hasDerivAt_const P₀ R₀) (hasDerivAt_id P₀)
    hlam hu heig hadj hinner).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, id_eq, mul_one,
    sub_zero]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by push_cast; ring)

/-! ### 5. Closed-Form Exponential Product Integrals for Sensitivity Evaluation -/

/-- Closed-form value of `∫_a^b e^{α x} dx`: equal to `b - a` when `α = 0` and
`(e^{α b} - e^{α a}) / α` when `α ≠ 0`. -/
noncomputable def expIntervalIntegral (a b : ℝ) (α : ℂ) : ℂ :=
  if α = 0 then ((b - a : ℝ) : ℂ) else (Complex.exp (α * (b : ℂ)) - Complex.exp (α * (a : ℂ))) / α

/-- Evaluation of the interval integral `∫ x in a..b, exp (α * x)` in both the resonant (`α = 0`)
and non-resonant (`α ≠ 0`) cases. -/
theorem intervalIntegral_cexp_mul (a b : ℝ) (α : ℂ) :
    (∫ x in a..b, Complex.exp (α * (x : ℂ))) = expIntervalIntegral a b α := by
  unfold expIntervalIntegral; split_ifs with hα
  · subst hα; simp [Complex.ofReal_sub]
  · have hprim : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) / α)
        (Complex.exp (α * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul α
      simpa [mul_div_cancel_right₀ _ hα] using hlin.cexp.div_const α
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b), sub_div]

/-- Specialization of `intervalIntegral_cexp_mul` to a chromatographic zone `I_i` of unit length
`zoneRight i - zoneLeft i = 1`. -/
theorem zoneIntegral_cexp_mul (i : Fin 4) (α : ℂ) :
    (∫ x in zoneLeft i..zoneRight i, Complex.exp (α * (x : ℂ))) =
      if α = 0 then 1
      else (Complex.exp (α * (zoneRight i : ℂ)) - Complex.exp (α * (zoneLeft i : ℂ))) / α := by
  rw [intervalIntegral_cexp_mul, expIntervalIntegral, zoneRight_sub_zoneLeft, Complex.ofReal_one]

/-- Closed-form zone integral of the sesquilinear product `f(x) * star(g(x))` of a primal two-mode
combination `f(x) = ∑_{j=1}^2 D_j e^{ν_j x}` and an adjoint two-mode combination
`g(x) = ∑_{l=1}^2 D_l* e^{-ν_l* x}` on zone `i`, splitting into the four exponent differences
`ν_j - star(ν_l*)`. -/
theorem zoneIntegral_twoMode_mul_star (i : Fin 4) (D Dstar ν νstar : Fin 2 → ℂ) :
    (∫ x in zoneLeft i..zoneRight i, (∑ j : Fin 2, D j * Complex.exp (ν j * (x : ℂ))) *
        star (∑ l : Fin 2, Dstar l * Complex.exp (-νstar l * (x : ℂ)))) =
      ∑ j : Fin 2, ∑ l : Fin 2, D j * star (Dstar l) *
        expIntervalIntegral (zoneLeft i) (zoneRight i) (ν j - star (νstar l)) := by
  have hexp : ∀ x : ℝ, (∑ j : Fin 2, D j * Complex.exp (ν j * (x : ℂ))) *
        star (∑ l : Fin 2, Dstar l * Complex.exp (-νstar l * (x : ℂ))) =
      ∑ j : Fin 2, ∑ l : Fin 2,
        (D j * star (Dstar l)) * Complex.exp ((ν j - star (νstar l)) * (x : ℂ)) := fun x ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconj : star (Complex.exp (-νstar l * (x : ℂ))) =
        Complex.exp (-star (νstar l) * (x : ℂ)) := by
      simp only [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
    rw [star_mul, hconj, show D j * Complex.exp (ν j * (x : ℂ)) *
        (Complex.exp (-star (νstar l) * (x : ℂ)) * star (Dstar l)) = (D j * star (Dstar l)) *
          (Complex.exp (ν j * (x : ℂ)) * Complex.exp (-star (νstar l) * (x : ℂ))) by ring,
      ← Complex.exp_add]; congr 2; ring
  have hint_term : ∀ (j l : Fin 2), IntervalIntegrable
      (fun x : ℝ ↦ (D j * star (Dstar l)) * Complex.exp ((ν j - star (νstar l)) * (x : ℂ)))
      volume (zoneLeft i) (zoneRight i) := fun _ _ ↦
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  simp_rw [hexp, Fin.sum_univ_two]
  rw [intervalIntegral.integral_add ((hint_term 0 0).add (hint_term 0 1))
      ((hint_term 1 0).add (hint_term 1 1)),
    intervalIntegral.integral_add (hint_term 0 0) (hint_term 0 1),
    intervalIntegral.integral_add (hint_term 1 0) (hint_term 1 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_cexp_mul, intervalIntegral_cexp_mul,
    intervalIntegral_cexp_mul, intervalIntegral_cexp_mul]

/-- Closed-form zone integral of `deriv f(x) * star(g(x))` for `f(x) = ∑_{j=1}^2 D_j e^{ν_j x}` and
`g(x) = ∑_{l=1}^2 D_l* e^{-ν_l* x}` on zone `i`, evaluating the advection sensitivity integral
`∫_{x_i}^{x_{i+1}} c_x c̄* dx` in terms of `expIntervalIntegral`. -/
theorem zoneIntegral_deriv_twoMode_mul_star (i : Fin 4) (D Dstar ν νstar : Fin 2 → ℂ) :
    (∫ x in zoneLeft i..zoneRight i,
      deriv (fun y : ℝ ↦ ∑ j : Fin 2, D j * Complex.exp (ν j * (y : ℂ))) x *
        star (∑ l : Fin 2, Dstar l * Complex.exp (-νstar l * (x : ℂ)))) =
      ∑ j : Fin 2, ∑ l : Fin 2, (D j * ν j) * star (Dstar l) *
        expIntervalIntegral (zoneLeft i) (zoneRight i) (ν j - star (νstar l)) := by
  simp_rw [deriv_sum_two_cexp]
  exact zoneIntegral_twoMode_mul_star i (fun j ↦ D j * ν j) Dstar ν νstar

end Papers.arxiv_2605_15973
