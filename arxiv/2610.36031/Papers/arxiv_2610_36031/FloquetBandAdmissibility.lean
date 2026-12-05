module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Berenstein, Upamanyu Moitra,
   "Analytic Bootstrap Solution for Quantum Mechanics on a Circle", arXiv:2610.36031 (v1),
   https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2610_36031.CircleCurrentAndDispersion

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Floquet Band Admissibility, Smooth Polar Lift, and Cosine Bloch Witness

Formalization of the Floquet–Hill band admissibility characterization (`|Δ(E)| < 2` versus
positive squared probability current `J^2 > 0` in the Brillouin-zone interior), smooth global
polar lifts `ψ(θ) = R(θ) e^{i W(θ)}` for nodeless `J ≠ 0` eigenstates, and an explicit
non-degenerate Bloch eigenstate witness for the cosine potential `V(θ) = -2 λ cos θ` (`λ > 0`).

All theorems in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `CircleSchrodinger.circleHillDiscriminant`,
  `CircleSchrodinger.circleHillDiscriminant_eq_two_mul_cos_of_current_ne_zero`,
  `CircleSchrodinger.abs_circleHillDiscriminant_lt_two_iff_not_half_int_of_current_ne_zero`,
  `CircleSchrodinger.abs_circleHillDiscriminant_lt_two_of_current_ne_zero`,
  `CircleSchrodinger.exists_normalizedEigenstate_of_abs_circleHillDiscriminant_lt_two`,
  `CircleSchrodinger.exists_normalizedEigenstate_current_pos_iff`,
  `CircleSchrodinger.exists_normalizedEigenstate_current_sq_pos_iff`: circle Hill discriminant
  `Δ(E)` and equivalence between `|Δ(E)| < 2` and existence of normalized circle eigenstates
  with `J^2 > 0` and distinct Floquet multipliers (`2 a ∉ ℤ`), plus the complete closed-gap
  coexistence characterization across all `a : ℝ`.
* `CircleSchrodinger.polarAmplitude`, `CircleSchrodinger.polarPhase`,
  `CircleSchrodinger.exists_polar_lift_of_current_ne_zero`: global smooth nodeless polar
  decomposition `u * ψ(θ) = R(θ) e^{i W(θ)}` when `J ≠ 0`.
* `CircleSchrodinger.circleHillDiscriminant_zero_one_div_thirtyTwo`,
  `CircleSchrodinger.continuous_circleHillDiscriminant_trigCosPotential`,
  `CircleSchrodinger.exists_cosine_bloch_witness`: free-particle discriminant evaluation,
  parametric continuity in `(c, E)`, and non-degenerate cosine-potential Bloch witness.

## Source correspondence

- `arXiv:2610.36031v1`, Section 2 (`qmc_draft_v1.tex`, lines 115, 199–205) and Appendix
  (`qmc_draft_v1.tex`, lines 285–290):
  - Line 204 (Wronskian between gauge-transformed `ψ` and `ψ*`, distinct Floquet eigenvalues,
    and positivity of `J^2` inside admissible bands) and line 287 (`J^2 > 0` band admissibility):
    `circleHillDiscriminant`, `abs_circleHillDiscriminant_lt_two_of_current_ne_zero`,
    `exists_normalizedEigenstate_of_abs_circleHillDiscriminant_lt_two`,
    `exists_normalizedEigenstate_current_pos_iff`,
    `exists_normalizedEigenstate_current_sq_pos_iff`,
    `exists_polar_lift_of_current_ne_zero`.
  - Section 3 (`qmc_draft_v1.tex`, Eq. `(226)` `\label{mathieu_hamil}`):
    `exists_cosine_bloch_witness`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Set
open scoped ContDiff Interval Matrix Matrix.Norms.Operator Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).re) f'.re x :=
  (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).im) f'.im x :=
  (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' : ℝ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) (g' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ starRingEnd ℂ (f t)) (starRingEnd ℂ f') x :=
  hf.star

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ Complex.normSq (f t))
      (2 * (starRingEnd ℂ (f x) * f').re) x := by
  have hfun : (fun t : ℝ ↦ Complex.normSq (f t)) =
      fun t : ℝ ↦ (starRingEnd ℂ (f t) * f t).re := by
    ext t; simp [Complex.normSq]
  rw [hfun]
  refine (hasDerivAt_re ((hasDerivAt_conj hf).mul hf)).congr_deriv ?_
  have hconj : (starRingEnd ℂ f' * f x).re = (starRingEnd ℂ (f x) * f').re := by
    rw [← Complex.conj_re (starRingEnd ℂ (f x) * f'), map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  simp only [Complex.add_re]
  linarith

private lemma hasDerivAt_exp_I_mul (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)))
      (Complex.I * c * Complex.exp (Complex.I * c * (θ : ℂ))) θ :=
  (((hasDerivAt_id θ).ofReal_comp.const_mul (Complex.I * c)).congr_deriv
    (mul_one _)).cexp.congr_deriv (mul_comm _ _)

private lemma star_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) :=
  Complex.ext (by simp [Complex.normSq]) (by simp; ring)

/-! ### 1. Circle Hill Discriminant and Floquet Band Admissibility -/

section FloquetBandAdmissibility

/-- Circle Hill discriminant `Δ(E) = tr Φ(2π)` associated with the zero-holonomy Hill equation
`u''(θ) + 2 (E - V(θ)) u(θ) = 0` over one `2π` period. -/
noncomputable def circleHillDiscriminant (V : ℝ → ℝ) (E : ℝ) : ℝ :=
  TauCeti.hillDiscriminant
    (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi)

/-- Definitional unfolding of `CircleSchrodinger.circleHillDiscriminant`. -/
theorem circleHillDiscriminant_def (V : ℝ → ℝ) (E : ℝ) :
    circleHillDiscriminant V E =
      TauCeti.hillDiscriminant
        (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi) := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.circleHillDiscriminant`. -/
@[simp, grind =]
theorem circleHillDiscriminant_apply (V : ℝ → ℝ) (E : ℝ) :
    circleHillDiscriminant V E =
      TauCeti.hillDiscriminant
        (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi) := by rfl

private noncomputable def circleHillMatrix (V : ℝ → ℝ) (E : ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))

private lemma continuous_circleHillMatrix {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    Continuous (circleHillMatrix V E) :=
  Matrix.continuous_hillCompanionMatrix (continuous_const.mul (continuous_const.sub hV))

private lemma periodic_circleHillMatrix {V : ℝ → ℝ}
    (hVper : Function.Periodic V (2 * Real.pi)) (E : ℝ) :
    Function.Periodic (circleHillMatrix V E) (2 * Real.pi) :=
  Matrix.periodic_hillCompanionMatrix fun θ ↦ by rw [hVper θ]

private lemma det_dyson_circleHillMatrix {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    (TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)).det = 1 :=
  TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    (continuous_circleHillMatrix hV E) (by simp [circleHillMatrix])

private lemma complex_hill_state_eq_dyson_mulVec {V : ℝ → ℝ} (hV : Continuous V) {E : ℝ}
    {u : ℝ → ℂ} (hu1 : ∀ θ : ℝ, HasDerivAt u (deriv u θ) θ)
    (hu2 : ∀ θ : ℝ, HasDerivAt (deriv u) ((2 * ((V θ : ℂ) - (E : ℂ))) * u θ) θ) (θ : ℝ) :
    ![u θ, deriv u θ] =
      (TauCeti.dysonSeriesLeft (circleHillMatrix V E) θ).map Complex.ofReal *ᵥ
        ![u 0, deriv u 0] := by
  let xRe : ℝ → Fin 2 → ℝ := fun t ↦ ![(u t).re, (deriv u t).re]
  let xIm : ℝ → Fin 2 → ℝ := fun t ↦ ![(u t).im, (deriv u t).im]
  have hxRe : ∀ t : ℝ, HasDerivAt xRe (circleHillMatrix V E t *ᵥ xRe t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (hasDerivAt_re (hu1 t)).congr_deriv
        (by simp [xRe, circleHillMatrix, Matrix.mulVec, dotProduct])
    · refine (hasDerivAt_re (hu2 t)).congr_deriv ?_
      simp [xRe, circleHillMatrix, Matrix.mulVec, dotProduct]; ring
  have hxIm : ∀ t : ℝ, HasDerivAt xIm (circleHillMatrix V E t *ᵥ xIm t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (hasDerivAt_im (hu1 t)).congr_deriv
        (by simp [xIm, circleHillMatrix, Matrix.mulVec, dotProduct])
    · refine (hasDerivAt_im (hu2 t)).congr_deriv ?_
      simp [xIm, circleHillMatrix, Matrix.mulVec, dotProduct]; ring
  have hRe := TauCeti.eq_dysonSeriesLeft_mulVec (continuous_circleHillMatrix hV E) hxRe θ
  have hIm := TauCeti.eq_dysonSeriesLeft_mulVec (continuous_circleHillMatrix hV E) hxIm θ
  ext i; fin_cases i
  · have hr0 := congrFun hRe 0
    have hi0 := congrFun hIm 0
    simp only [xRe, xIm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue] at hr0 hi0 ⊢
    rw [← Complex.re_add_im (u θ), ← Complex.re_add_im (u 0), ← Complex.re_add_im (deriv u 0),
      hr0, hi0]
    simp only [Matrix.map_apply]; push_cast; ring
  · have hr1 := congrFun hRe 1
    have hi1 := congrFun hIm 1
    simp only [xRe, xIm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue] at hr1 hi1 ⊢
    rw [← Complex.re_add_im (deriv u θ), ← Complex.re_add_im (u 0),
      ← Complex.re_add_im (deriv u 0), hr1, hi1]
    simp only [Matrix.map_apply]; push_cast; ring

private lemma complex_dyson_mulVec_props {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ)
    (v : Fin 2 → ℂ) :
    let z : ℝ → Fin 2 → ℂ := fun θ ↦
      (TauCeti.dysonSeriesLeft (circleHillMatrix V E) θ).map Complex.ofReal *ᵥ v
    z 0 = v ∧
    (∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ z t 0) (z θ 1) θ) ∧
    (∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ z t 1) ((2 * ((V θ : ℂ) - (E : ℂ))) * z θ 0) θ) ∧
    (∀ {μ : ℂ}, Function.Periodic V (2 * Real.pi) →
      (TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)).map Complex.ofReal *ᵥ v =
        μ • v →
      ∀ θ : ℝ, z (θ + 2 * Real.pi) = μ • z θ) := by
  intro z
  let vRe : Fin 2 → ℝ := fun i ↦ (v i).re
  let vIm : Fin 2 → ℝ := fun i ↦ (v i).im
  let xRe : ℝ → Fin 2 → ℝ := fun t ↦ TauCeti.dysonSeriesLeft (circleHillMatrix V E) t *ᵥ vRe
  let xIm : ℝ → Fin 2 → ℝ := fun t ↦ TauCeti.dysonSeriesLeft (circleHillMatrix V E) t *ᵥ vIm
  have hv : ∀ j : Fin 2, v j = (vRe j : ℂ) + (vIm j : ℂ) * Complex.I :=
    fun j ↦ (Complex.re_add_im (v j)).symm
  have hz_eq : ∀ (t : ℝ) (i : Fin 2), z t i = (xRe t i : ℂ) + (xIm t i : ℂ) * Complex.I := by
    intro t i
    simp only [z, xRe, xIm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, hv]
    push_cast; ring
  have hxRe := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_circleHillMatrix hV E) vRe
  have hxIm := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_circleHillMatrix hV E) vIm
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [z, TauCeti.dysonSeriesLeft_zero, Matrix.mulVec, dotProduct]
  · intro θ
    rw [show (fun t : ℝ ↦ z t 0) = fun t : ℝ ↦ (xRe t 0 : ℂ) + (xIm t 0 : ℂ) * Complex.I from
      funext fun t ↦ hz_eq t 0]
    refine ((hasDerivAt_ofReal (hasDerivAt_pi.mp (hxRe θ) 0)).add
      ((hasDerivAt_ofReal (hasDerivAt_pi.mp (hxIm θ) 0)).mul_const Complex.I)).congr_deriv ?_
    rw [hz_eq θ 1]
    simp [xRe, xIm, circleHillMatrix, Matrix.mulVec, dotProduct]
  · intro θ
    rw [show (fun t : ℝ ↦ z t 1) = fun t : ℝ ↦ (xRe t 1 : ℂ) + (xIm t 1 : ℂ) * Complex.I from
      funext fun t ↦ hz_eq t 1]
    refine ((hasDerivAt_ofReal (hasDerivAt_pi.mp (hxRe θ) 1)).add
      ((hasDerivAt_ofReal (hasDerivAt_pi.mp (hxIm θ) 1)).mul_const Complex.I)).congr_deriv ?_
    rw [hz_eq θ 0]
    simp only [xRe, xIm, circleHillMatrix, Matrix.hillCompanionMatrix_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul]
    push_cast; ring
  · intro μ hVper heig θ
    have hadd := TauCeti.dysonSeriesLeft_add_of_periodic
      (continuous_circleHillMatrix hV E) (periodic_circleHillMatrix hVper E) θ
    have hmap (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
        (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [z]
    rw [hadd, hmap, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]

private lemma sin_two_pi_mul_eq_zero_iff (a : ℝ) :
    Real.sin (2 * Real.pi * a) = 0 ↔ ∃ m : ℤ, (2 : ℝ) * a = m := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, mul_right_cancel₀ Real.pi_ne_zero ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← hm]; ring⟩

private lemma gaugeTransform_monodromy_eigenvector {V : ℝ → ℝ} (hV : Continuous V)
    {a E : ℝ} {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) :
    let ψt := gaugeTransform a ψ
    let M := (TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)).map Complex.ofReal
    let μ := Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I)
    M *ᵥ ![ψt 0, deriv ψt 0] = μ • ![ψt 0, deriv ψt 0] ∧
    M *ᵥ ![starRingEnd ℂ (ψt 0), starRingEnd ℂ (deriv ψt 0)] =
      starRingEnd ℂ μ • ![starRingEnd ℂ (ψt 0), starRingEnd ℂ (deriv ψt 0)] := by
  intro ψt M μ
  have hψt1 : ∀ θ : ℝ, HasDerivAt ψt (deriv ψt θ) θ := fun θ ↦
    (hasDerivAt_gaugeTransform a (hψ.2.1 θ)).congr_deriv
      (hasDerivAt_gaugeTransform a (hψ.2.1 θ)).deriv.symm
  have hψt2 := hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate hψ
  have hstate := complex_hill_state_eq_dyson_mulVec hV hψt1 hψt2 (2 * Real.pi)
  have hper_ψt : ψt (2 * Real.pi) = μ * ψt 0 := by
    have h0 := hψ.1 0; rw [zero_add] at h0
    simp only [ψt, μ, gaugeTransform_apply, h0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]
    rw [show Complex.I * (a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      2 * Real.pi * (a : ℂ) * Complex.I from by push_cast; ring]
  have hper_dψt : deriv ψt (2 * Real.pi) = μ * deriv ψt 0 := by
    dsimp only [ψt, μ]
    rw [(hasDerivAt_gaugeTransform a (hψ.2.1 (2 * Real.pi))).deriv,
      (hasDerivAt_gaugeTransform a (hψ.2.1 0)).deriv]
    have h0 := hψ.1 0; rw [zero_add] at h0
    have hd0 : deriv ψ (2 * Real.pi) = deriv ψ 0 := by
      have hfun : (fun t : ℝ ↦ ψ (t + 2 * Real.pi)) = ψ := funext hψ.1
      simpa only [zero_add] using (deriv_comp_add_const ψ (2 * Real.pi) 0).symm.trans
        (congrFun (congrArg deriv hfun) 0)
    simp only [covDeriv_apply, h0, hd0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show Complex.I * (a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      2 * Real.pi * (a : ℂ) * Complex.I from by push_cast; ring]
  have heig1 : M *ᵥ ![ψt 0, deriv ψt 0] = μ • ![ψt 0, deriv ψt 0] := by
    dsimp only [M]
    rw [← hstate]
    ext i; fin_cases i
    · simp [hper_ψt]
    · simp [hper_dψt]
  refine ⟨heig1, ?_⟩
  ext i; fin_cases i
  · have h0 := congrArg (starRingEnd ℂ) (congrFun heig1 0)
    simpa [M, ψt, μ, Matrix.mulVec, dotProduct] using h0
  · have h1 := congrArg (starRingEnd ℂ) (congrFun heig1 1)
    simpa [M, ψt, μ, Matrix.mulVec, dotProduct] using h1

/-- For any circle eigenstate `ψ` with nonzero probability current (`J ≠ 0`), the circle Hill
discriminant satisfies `circleHillDiscriminant V E = 2 * cos(2π a)` and
`|circleHillDiscriminant V E| ≤ 2`. -/
theorem circleHillDiscriminant_eq_two_mul_cos_of_current_ne_zero
    {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hJ : probCurrent a ψ 0 ≠ 0) :
    circleHillDiscriminant V E = 2 * Real.cos (2 * Real.pi * a) ∧
      |circleHillDiscriminant V E| ≤ 2 := by
  let ψt := gaugeTransform a ψ
  let M₀ := TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)
  let M := M₀.map Complex.ofReal
  let μ := Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I)
  obtain ⟨heig1, heig2⟩ := gaugeTransform_monodromy_eigenvector hV hψ
  let v₁ : Fin 2 → ℂ := ![ψt 0, deriv ψt 0]
  let v₂ : Fin 2 → ℂ := ![starRingEnd ℂ (ψt 0), starRingEnd ℂ (deriv ψt 0)]
  have e10 : M 0 0 * v₁ 0 + M 0 1 * v₁ 1 = μ * v₁ 0 := by
    simpa [M, M₀, ψt, μ, v₁, Matrix.mulVec, dotProduct] using congrFun heig1 0
  have e11 : M 1 0 * v₁ 0 + M 1 1 * v₁ 1 = μ * v₁ 1 := by
    simpa [M, M₀, ψt, μ, v₁, Matrix.mulVec, dotProduct] using congrFun heig1 1
  have e20 : M 0 0 * v₂ 0 + M 0 1 * v₂ 1 = starRingEnd ℂ μ * v₂ 0 := by
    simpa [M, M₀, ψt, μ, v₂, Matrix.mulVec, dotProduct] using congrFun heig2 0
  have e21 : M 1 0 * v₂ 0 + M 1 1 * v₂ 1 = starRingEnd ℂ μ * v₂ 1 := by
    simpa [M, M₀, ψt, μ, v₂, Matrix.mulVec, dotProduct] using congrFun heig2 1
  have hdet_v : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = -2 * Complex.I * (probCurrent a ψ 0 : ℂ) := by
    have hw := wronskian_gauge_conj_eq a (hψ.2.1 0)
    dsimp only at hw
    have hd_conj : deriv (fun t : ℝ ↦ starRingEnd ℂ (ψt t)) 0 = starRingEnd ℂ (deriv ψt 0) :=
      deriv.star
    rw [TauCeti.scalarWronskian_apply, hd_conj] at hw
    simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -hw
  have hdet_ne : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 := by
    rw [hdet_v]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hJ)
  have htr_mul : (M 0 0 + M 1 1 - (μ + starRingEnd ℂ μ)) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0 := by
    linear_combination v₂ 1 * e10 - v₁ 1 * e20 - v₂ 0 * e11 + v₁ 0 * e21
  have htr_eq : M 0 0 + M 1 1 = μ + starRingEnd ℂ μ :=
    sub_eq_zero.mp ((mul_eq_zero.mp htr_mul).resolve_right hdet_ne)
  have hμ_sum : μ + starRingEnd ℂ μ = ((2 * Real.cos (2 * Real.pi * a) : ℝ) : ℂ) := by
    have hμ : μ = (Real.cos (2 * Real.pi * a) : ℂ) +
        (Real.sin (2 * Real.pi * a) : ℂ) * Complex.I := by
      dsimp only [μ]
      rw [show (2 : ℂ) * Real.pi * (a : ℂ) * Complex.I =
        ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I from by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hμ, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have hΔ_eq : circleHillDiscriminant V E = 2 * Real.cos (2 * Real.pi * a) := by
    rw [circleHillDiscriminant_apply, TauCeti.hillDiscriminant_def]
    change M₀.trace = 2 * Real.cos (2 * Real.pi * a)
    rw [Matrix.trace_fin_two]
    apply Complex.ofReal_injective
    simpa [M] using htr_eq.trans hμ_sum
  refine ⟨hΔ_eq, ?_⟩
  rw [hΔ_eq, abs_mul, abs_of_pos two_pos]
  nlinarith [Real.abs_cos_le_one (2 * Real.pi * a)]

/-- For a circle eigenstate `ψ` with nonzero probability current (`J ≠ 0`), strict elliptic
band admissibility `|circleHillDiscriminant V E| < 2` holds if and only if `2 * a` is not an
integer (`e^{2π i a} ≠ e^{-2π i a}`). -/
theorem abs_circleHillDiscriminant_lt_two_iff_not_half_int_of_current_ne_zero
    {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hJ : probCurrent a ψ 0 ≠ 0) :
    |circleHillDiscriminant V E| < 2 ↔ ¬ ∃ m : ℤ, (2 : ℝ) * a = m := by
  rw [(circleHillDiscriminant_eq_two_mul_cos_of_current_ne_zero hV hψ hJ).1,
    ← sin_two_pi_mul_eq_zero_iff]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
  constructor
  · intro hlt hsin
    rw [hsin] at hsc
    have hcos_sq : |Real.cos (2 * Real.pi * a)| ^ 2 = 1 ^ 2 := by
      rw [sq_abs]; linarith
    have hcos_abs : |Real.cos (2 * Real.pi * a)| = 1 :=
      (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hcos_sq
    rw [abs_mul, abs_of_pos two_pos, hcos_abs, mul_one] at hlt
    exact lt_irrefl 2 hlt
  · intro hsin_ne
    have hsin_pos : 0 < Real.sin (2 * Real.pi * a) ^ 2 := sq_pos_of_ne_zero hsin_ne
    have hcos_lt : |Real.cos (2 * Real.pi * a)| < 1 := by
      rw [← abs_one, ← sq_lt_sq]; linarith
    rw [abs_mul, abs_of_pos two_pos]
    linarith

/-- **Floquet band admissibility (Direction 1)**: in the Brillouin-zone interior (`2 * a ∉ ℤ`),
every circle eigenstate with nonzero probability current (`J ≠ 0`) has
`circleHillDiscriminant V E = 2 * cos(2π a)` and `|circleHillDiscriminant V E| < 2`. -/
theorem abs_circleHillDiscriminant_lt_two_of_current_ne_zero
    {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hJ : probCurrent a ψ 0 ≠ 0) :
    circleHillDiscriminant V E = 2 * Real.cos (2 * Real.pi * a) ∧
      |circleHillDiscriminant V E| < 2 :=
  ⟨(circleHillDiscriminant_eq_two_mul_cos_of_current_ne_zero hV hψ hJ).1,
    (abs_circleHillDiscriminant_lt_two_iff_not_half_int_of_current_ne_zero hV hψ hJ).mpr ha⟩

private lemma exists_normalized_of_monodromy_eigenvector {V : ℝ → ℝ} (hV : Continuous V)
    (hVper : Function.Periodic V (2 * Real.pi)) {a E : ℝ} {v : Fin 2 → ℂ}
    (heig :
      (TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)).map Complex.ofReal *ᵥ v =
        Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) • v)
    (him_ne : (starRingEnd ℂ (v 0) * v 1).im ≠ 0) :
    ∃ ψ : ℝ → ℂ, ∃ c : ℝ, 0 < c ∧
      IsNormalizedCircleEigenstate V a E ψ ∧
      probCurrent a ψ 0 = c * (starRingEnd ℂ (v 0) * v 1).im := by
  obtain ⟨hz0, hz1, hz2, hz_per⟩ := complex_dyson_mulVec_props hV E v
  let z : ℝ → Fin 2 → ℂ := fun θ ↦
    (TauCeti.dysonSeriesLeft (circleHillMatrix V E) θ).map Complex.ofReal *ᵥ v
  let eNeg : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (-(a : ℂ)) * (θ : ℂ))
  let ψ₀ : ℝ → ℂ := fun θ ↦ eNeg θ * z θ 0
  let η₀ : ℝ → ℂ := fun θ ↦ eNeg θ * z θ 1
  have hψ₀_per : Function.Periodic ψ₀ (2 * Real.pi) := fun θ ↦ by
    have hzp := congrFun (hz_per hVper heig θ) 0
    simp only [Pi.smul_apply, smul_eq_mul] at hzp
    dsimp only [ψ₀, eNeg, z]
    rw [hzp, show Complex.I * -(a : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * -(a : ℂ) * (θ : ℂ) - 2 * Real.pi * (a : ℂ) * Complex.I from by push_cast; ring,
      Complex.exp_sub, div_mul_eq_mul_div, mul_comm _ (Complex.exp _ * z θ 0), mul_assoc,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), mul_comm (z θ 0)]
  have hd_ψ₀ : ∀ θ : ℝ, HasDerivAt ψ₀ (η₀ θ - (a : ℂ) * Complex.I * ψ₀ θ) θ := fun θ ↦
    ((hasDerivAt_exp_I_mul (-(a : ℂ)) θ).mul (hz1 θ)).congr_deriv (by
      change Complex.I * -(a : ℂ) * eNeg θ * z θ 0 + eNeg θ * z θ 1 =
        η₀ θ - (a : ℂ) * Complex.I * ψ₀ θ
      dsimp only [ψ₀, η₀]; ring)
  have hcov_ψ₀ : covDeriv a ψ₀ = η₀ := by
    ext θ; rw [covDeriv_apply, (hd_ψ₀ θ).deriv]; ring
  have hd_η₀ : ∀ θ : ℝ, HasDerivAt η₀
      (2 * ((V θ : ℂ) - (E : ℂ)) * ψ₀ θ - (a : ℂ) * Complex.I * η₀ θ) θ := fun θ ↦
    ((hasDerivAt_exp_I_mul (-(a : ℂ)) θ).mul (hz2 θ)).congr_deriv (by
      change Complex.I * -(a : ℂ) * eNeg θ * z θ 1 +
          eNeg θ * (2 * ((V θ : ℂ) - (E : ℂ)) * z θ 0) =
        2 * ((V θ : ℂ) - (E : ℂ)) * ψ₀ θ - (a : ℂ) * Complex.I * η₀ θ
      dsimp only [ψ₀, η₀]; ring)
  have hη₀_diff : Differentiable ℝ η₀ := fun θ ↦ (hd_η₀ θ).differentiableAt
  have hψ₀_eig : IsCircleEigenstate V a E ψ₀ := by
    have h1 : Differentiable ℝ ψ₀ := fun θ ↦ (hd_ψ₀ θ).differentiableAt
    have hd_eq : deriv ψ₀ = fun θ ↦ η₀ θ - (a : ℂ) * Complex.I * ψ₀ θ :=
      funext fun θ ↦ (hd_ψ₀ θ).deriv
    have h2 : Differentiable ℝ (deriv ψ₀) := by
      rw [hd_eq]; exact hη₀_diff.sub (h1.const_mul _)
    refine ⟨hψ₀_per, h1, h2, fun θ ↦ ?_⟩
    rw [schrodingerOp_apply, hcov_ψ₀, covDeriv_apply, (hd_η₀ θ).deriv]; ring
  have hJ₀ : probCurrent a ψ₀ 0 = (starRingEnd ℂ (v 0) * v 1).im := by
    rw [probCurrent_eq_im, hcov_ψ₀]
    have hz00 : z 0 0 = v 0 := congrFun hz0 0
    have hz01 : z 0 1 = v 1 := congrFun hz0 1
    simp only [ψ₀, η₀, eNeg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hz00, hz01]
  have hJ₀_ne : probCurrent a ψ₀ 0 ≠ 0 := hJ₀ ▸ him_ne
  have hpos_pt : ∀ θ : ℝ, 0 < Complex.normSq (ψ₀ θ) := fun θ ↦
    Complex.normSq_pos.mpr (eigenstate_ne_zero_of_current_ne_zero hψ₀_eig hJ₀_ne θ)
  have hcont_nsq : Continuous (fun θ : ℝ ↦ Complex.normSq (ψ₀ θ)) :=
    Complex.continuous_normSq.comp hψ₀_eig.2.1.continuous
  let N : ℝ := ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ₀ θ)
  have hN_pos : 0 < N := intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    hcont_nsq.continuousOn (fun θ _ ↦ (hpos_pt θ).le)
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpos_pt 0⟩
  let s : ℝ := (Real.sqrt N)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hs_sq : s ^ 2 = N⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN_pos.le]
  let ψ : ℝ → ℂ := fun θ ↦ (s : ℂ) * ψ₀ θ
  have hd_ψ : deriv ψ = fun θ ↦ (s : ℂ) * deriv ψ₀ θ :=
    funext fun θ ↦ ((hψ₀_eig.2.1 θ).hasDerivAt.const_mul (s : ℂ)).deriv
  have hcov_ψ : covDeriv a ψ = fun θ ↦ (s : ℂ) * η₀ θ := by
    ext θ
    have hη_θ := congrFun hcov_ψ₀ θ
    rw [covDeriv_apply] at hη_θ ⊢
    rw [hd_ψ, ← hη_θ]; dsimp only [ψ]; ring
  have hψ_eig : IsCircleEigenstate V a E ψ := by
    refine ⟨fun θ ↦ by simp [ψ, hψ₀_per θ], hψ₀_eig.2.1.const_mul (s : ℂ),
      by rw [hd_ψ]; exact hψ₀_eig.2.2.1.const_mul (s : ℂ), fun θ ↦ ?_⟩
    have hc2 : covDeriv a (covDeriv a ψ) θ = (s : ℂ) * covDeriv a η₀ θ := by
      rw [hcov_ψ, covDeriv_apply, ((hd_η₀ θ).const_mul (s : ℂ)).deriv, covDeriv_apply,
        (hd_η₀ θ).deriv]
      ring
    have he0 := hψ₀_eig.2.2.2 θ
    rw [schrodingerOp_apply, hcov_ψ₀] at he0
    rw [schrodingerOp_apply, hc2]; dsimp only [ψ]; linear_combination (s : ℂ) * he0
  have hψ_norm : ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 1 := by
    have hns : (fun θ : ℝ ↦ Complex.normSq (ψ θ)) = fun θ : ℝ ↦ s ^ 2 * Complex.normSq (ψ₀ θ) := by
      ext θ; simp [ψ, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    rw [hns, intervalIntegral.integral_const_mul, hs_sq, inv_mul_cancel₀ hN_pos.ne']
  refine ⟨ψ, s ^ 2, sq_pos_of_pos hs_pos, ⟨hψ_eig, hψ_norm⟩, ?_⟩
  rw [probCurrent_eq_im, hcov_ψ, ← hcov_ψ₀]
  simp only [ψ, map_mul, Complex.conj_ofReal]
  rw [show (s : ℂ) * starRingEnd ℂ (ψ₀ 0) * ((s : ℂ) * covDeriv a ψ₀ 0) =
    ((s ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (ψ₀ 0) * covDeriv a ψ₀ 0) from by push_cast; ring,
    Complex.im_ofReal_mul, ← probCurrent_eq_im, hJ₀]

/-- **Floquet band admissibility (Direction 2)**: for any continuous `2π`-periodic real
potential `V`, if `|circleHillDiscriminant V E| < 2`, then there exist a quasimomentum
`a ∈ (-1/2, 1/2)` with `a ≠ 0` and `2 * a ∉ ℤ` and a normalized circle eigenstate `ψ` at
energy `E` with `circleHillDiscriminant V E = 2 * cos(2π a)` and strictly positive current
`0 < probCurrent a ψ 0`. -/
theorem exists_normalizedEigenstate_of_abs_circleHillDiscriminant_lt_two
    {V : ℝ → ℝ} (hV : Continuous V) (hVper : Function.Periodic V (2 * Real.pi))
    {E : ℝ} (hΔ : |circleHillDiscriminant V E| < 2) :
    ∃ a : ℝ, ∃ ψ : ℝ → ℂ,
      a ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      a ≠ 0 ∧
      (¬ ∃ m : ℤ, (2 : ℝ) * a = m) ∧
      circleHillDiscriminant V E = 2 * Real.cos (2 * Real.pi * a) ∧
      IsNormalizedCircleEigenstate V a E ψ ∧
      0 < probCurrent a ψ 0 := by
  set Δ := circleHillDiscriminant V E with hΔ_def
  have hΔ_lt : -2 < Δ ∧ Δ < 2 := abs_lt.mp hΔ
  have hdiv_gt : -1 < Δ / 2 := by linarith
  have hdiv_lt : Δ / 2 < 1 := by linarith
  set θ₀ := Real.arccos (Δ / 2)
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hdiv_lt
  have hθ₀_lt : θ₀ < Real.pi := Real.arccos_lt_pi.mpr hdiv_gt
  set a₀ : ℝ := θ₀ / (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ha₀_pos : 0 < a₀ := div_pos hθ₀_pos h2pi_pos
  have ha₀_lt : a₀ < 1 / 2 := by
    rw [div_lt_div_iff₀ h2pi_pos two_pos]; linarith
  have h2pi_a₀ : 2 * Real.pi * a₀ = θ₀ := mul_div_cancel₀ θ₀ h2pi_pos.ne'
  have hcos_a₀ : 2 * Real.cos (2 * Real.pi * a₀) = Δ := by
    rw [h2pi_a₀, Real.cos_arccos hdiv_gt.le hdiv_lt.le]; ring
  have hsin_pos : 0 < Real.sin (2 * Real.pi * a₀) := by
    rw [h2pi_a₀, Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith)
  let M₀ := TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)
  have hM_det : M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact det_dyson_circleHillMatrix hV E
  have hM_tr : M₀ 0 0 + M₀ 1 1 = Δ := by
    rw [← Matrix.trace_fin_two, hΔ_def, circleHillDiscriminant_apply,
      TauCeti.hillDiscriminant_def]
    rfl
  have hM10_ne : M₀ 1 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, sub_zero] at hM_det
    have hsq : Δ ^ 2 < 4 := by nlinarith [hΔ_lt.1, hΔ_lt.2]
    nlinarith [sq_nonneg (M₀ 0 0 - M₀ 1 1), hM_tr, hM_det]
  let μ : ℂ := Complex.exp (2 * Real.pi * (a₀ : ℂ) * Complex.I)
  have hμ_alg : μ = (Real.cos (2 * Real.pi * a₀) : ℂ) +
      (Real.sin (2 * Real.pi * a₀) : ℂ) * Complex.I := by
    dsimp only [μ]
    rw [show (2 : ℂ) * Real.pi * (a₀ : ℂ) * Complex.I =
      ((2 * Real.pi * a₀ : ℝ) : ℂ) * Complex.I from by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hμ_sum : μ + starRingEnd ℂ μ = (Δ : ℂ) := by
    rw [hμ_alg, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      ← hcos_a₀]
    push_cast; ring
  have hμ_prod : μ * starRingEnd ℂ μ = 1 := by
    rw [hμ_alg, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * a₀)
    have hI2 := Complex.I_sq
    calc ((Real.cos (2 * Real.pi * a₀) : ℂ) + (Real.sin (2 * Real.pi * a₀) : ℂ) * Complex.I) *
          ((Real.cos (2 * Real.pi * a₀) : ℂ) + (Real.sin (2 * Real.pi * a₀) : ℂ) * -Complex.I)
        = (Real.cos (2 * Real.pi * a₀) : ℂ) ^ 2 -
            (Real.sin (2 * Real.pi * a₀) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((Real.cos (2 * Real.pi * a₀) ^ 2 + Real.sin (2 * Real.pi * a₀) ^ 2 : ℝ) : ℂ) := by
          rw [hI2]; push_cast; ring
      _ = 1 := by rw [hsc, Complex.ofReal_one]
  let v : Fin 2 → ℂ := ![(M₀ 0 0 : ℂ) - starRingEnd ℂ μ, (M₀ 1 0 : ℂ)]
  have heig : M₀.map Complex.ofReal *ᵥ v = μ • v := by
    have htr_c : (M₀ 0 0 : ℂ) + (M₀ 1 1 : ℂ) = μ + starRingEnd ℂ μ := by
      rw [← Complex.ofReal_add, hM_tr, hμ_sum]
    have hdet_c : (M₀ 0 0 : ℂ) * (M₀ 1 1 : ℂ) - (M₀ 0 1 : ℂ) * (M₀ 1 0 : ℂ) =
        μ * starRingEnd ℂ μ := by
      rw [hμ_prod]; exact_mod_cast hM_det
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (M₀ 0 0 : ℂ) * htr_c - hdet_c
    · simp only [Fin.mk_one, Fin.isValue, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (M₀ 1 0 : ℂ) * htr_c
  have him_eq : (starRingEnd ℂ (v 0) * v 1).im = -(M₀ 1 0 * Real.sin (2 * Real.pi * a₀)) := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, Complex.conj_ofReal,
      Complex.conj_conj, hμ_alg, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_ne : (starRingEnd ℂ (v 0) * v 1).im ≠ 0 := by
    rw [him_eq]; exact neg_ne_zero.mpr (mul_ne_zero hM10_ne hsin_pos.ne')
  obtain ⟨ψ₀, c, hc_pos, hψ₀_norm, hJ₀⟩ :=
    exists_normalized_of_monodromy_eigenvector hV hVper heig him_ne
  have hJ₀_ne : probCurrent a₀ ψ₀ 0 ≠ 0 := by
    rw [hJ₀]; exact mul_ne_zero hc_pos.ne' him_ne
  have ha₀_not_int : ¬ ∃ m : ℤ, (2 : ℝ) * a₀ = m :=
    (sin_two_pi_mul_eq_zero_iff a₀).not.mp hsin_pos.ne'
  rcases lt_trichotomy (probCurrent a₀ ψ₀ 0) 0 with hJ_neg | hJ_zero | hJ_pos
  · refine ⟨-a₀, starRingEnd ℂ ∘ ψ₀, ⟨by linarith, by linarith⟩, neg_ne_zero.mpr ha₀_pos.ne',
      ?_, ?_, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      exact ha₀_not_int ⟨-m, by push_cast; linarith⟩
    · rw [mul_neg, Real.cos_neg, hcos_a₀]
    · exact ⟨conj_isCircleEigenstate hψ₀_norm.1, by
        simpa only [Function.comp_apply, Complex.normSq_conj] using hψ₀_norm.2⟩
    · rw [probCurrent_conj a₀ (hψ₀_norm.1.2.1 0)]; linarith
  · exact absurd hJ_zero hJ₀_ne
  · exact ⟨a₀, ψ₀, ⟨by linarith, ha₀_lt⟩, ha₀_pos.ne', ha₀_not_int, hcos_a₀.symm,
      hψ₀_norm, hJ_pos⟩

/-- **Brillouin-zone interior band admissibility equivalence**: `|circleHillDiscriminant V E| < 2`
holds if and only if there exists a normalized circle eigenstate at energy `E` with non-half-integer
holonomy (`2 * a ∉ ℤ`) and positive squared probability current `0 < probCurrent a ψ 0 ^ 2`. -/
theorem exists_normalizedEigenstate_current_pos_iff
    {V : ℝ → ℝ} (hV : Continuous V) (hVper : Function.Periodic V (2 * Real.pi)) (E : ℝ) :
    |circleHillDiscriminant V E| < 2 ↔
      ∃ a : ℝ, (¬ ∃ m : ℤ, (2 : ℝ) * a = m) ∧
        ∃ ψ : ℝ → ℂ, IsNormalizedCircleEigenstate V a E ψ ∧ 0 < probCurrent a ψ 0 ^ 2 := by
  constructor
  · intro hΔ
    obtain ⟨a, ψ, _, _, ha, _, hψ, hJ⟩ :=
      exists_normalizedEigenstate_of_abs_circleHillDiscriminant_lt_two hV hVper hΔ
    exact ⟨a, ha, ψ, hψ, sq_pos_of_pos hJ⟩
  · rintro ⟨a, ha, ψ, hψ, hJ2⟩
    have hJ : probCurrent a ψ 0 ≠ 0 := by
      intro h0; rw [h0] at hJ2; norm_num at hJ2
    exact (abs_circleHillDiscriminant_lt_two_of_current_ne_zero hV ha hψ.1 hJ).2

/-- **Unconditional `J^2 > 0` band and closed-gap coexistence characterization**: across all
holonomies `a : ℝ`, there exists a normalized circle eigenstate with `0 < probCurrent a ψ 0 ^ 2`
if and only if either `|circleHillDiscriminant V E| < 2` (open band interior) or the `2π` Hill
monodromy matrix equals `± 1` (closed spectral gap / periodic or antiperiodic coexistence). -/
theorem exists_normalizedEigenstate_current_sq_pos_iff
    {V : ℝ → ℝ} (hV : Continuous V) (hVper : Function.Periodic V (2 * Real.pi)) (E : ℝ) :
    (∃ a : ℝ, ∃ ψ : ℝ → ℂ,
      IsNormalizedCircleEigenstate V a E ψ ∧ 0 < probCurrent a ψ 0 ^ 2) ↔
    |circleHillDiscriminant V E| < 2 ∨
      TauCeti.dysonSeriesLeft
        (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi) = 1 ∨
      TauCeti.dysonSeriesLeft
        (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi) = -1 := by
  let M₀ := TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)
  constructor
  · rintro ⟨a, ψ, hψ, hJ2⟩
    have hJ : probCurrent a ψ 0 ≠ 0 := by
      intro h0; rw [h0] at hJ2; norm_num at hJ2
    by_cases ha : ∃ m : ℤ, (2 : ℝ) * a = m
    · right
      obtain ⟨m, hm⟩ := ha
      let ψt := gaugeTransform a ψ
      let M := M₀.map Complex.ofReal
      let μ := Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I)
      obtain ⟨heig1, heig2⟩ := gaugeTransform_monodromy_eigenvector hV hψ.1
      have hμ_sq : μ ^ 2 = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : ((2 : ℕ) : ℂ) * (2 * Real.pi * (a : ℂ) * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          have hm_c : (2 : ℂ) * (a : ℂ) = (m : ℂ) := by exact_mod_cast hm
          push_cast; linear_combination 2 * (Real.pi : ℂ) * Complex.I * hm_c
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hμ_cases : μ = 1 ∨ μ = -1 := sq_eq_one_iff.mp hμ_sq
      have hμ_conj : starRingEnd ℂ μ = μ := by
        rcases hμ_cases with h1 | h1 <;> simp [h1]
      change (TauCeti.dysonSeriesLeft (circleHillMatrix V E) (2 * Real.pi)).map Complex.ofReal *ᵥ
          ![starRingEnd ℂ (ψt 0), starRingEnd ℂ (deriv ψt 0)] =
        starRingEnd ℂ μ • ![starRingEnd ℂ (ψt 0), starRingEnd ℂ (deriv ψt 0)] at heig2
      rw [hμ_conj] at heig2
      let v₁ : Fin 2 → ℂ := ![ψt 0, deriv ψt 0]
      let v₂ : Fin 2 → ℂ := ![starRingEnd ℂ (ψt 0), starRingEnd ℂ (deriv ψt 0)]
      have e10 : M 0 0 * v₁ 0 + M 0 1 * v₁ 1 = μ * v₁ 0 := by
        simpa [M, M₀, ψt, μ, v₁, Matrix.mulVec, dotProduct] using congrFun heig1 0
      have e11 : M 1 0 * v₁ 0 + M 1 1 * v₁ 1 = μ * v₁ 1 := by
        simpa [M, M₀, ψt, μ, v₁, Matrix.mulVec, dotProduct] using congrFun heig1 1
      have e20 : M 0 0 * v₂ 0 + M 0 1 * v₂ 1 = μ * v₂ 0 := by
        simpa [M, M₀, ψt, μ, v₂, Matrix.mulVec, dotProduct] using congrFun heig2 0
      have e21 : M 1 0 * v₂ 0 + M 1 1 * v₂ 1 = μ * v₂ 1 := by
        simpa [M, M₀, ψt, μ, v₂, Matrix.mulVec, dotProduct] using congrFun heig2 1
      have hdet_ne : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 := by
        have hw := wronskian_gauge_conj_eq a (hψ.1.2.1 0)
        dsimp only at hw
        have hd_conj : deriv (fun t : ℝ ↦ starRingEnd ℂ (ψt t)) 0 =
            starRingEnd ℂ (deriv ψt 0) := deriv.star
        rw [TauCeti.scalarWronskian_apply, hd_conj] at hw
        intro h0
        have hw0 : (2 : ℂ) * Complex.I * (probCurrent a ψ 0 : ℂ) = 0 := by
          simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
          linear_combination -hw - h0
        exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hJ) hw0
      have h00 : M 0 0 = μ := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination v₂ 1 * e10 - v₁ 1 * e20 :
          (M 0 0 - μ) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0)).resolve_right hdet_ne)
      have h01 : M 0 1 = 0 := (mul_eq_zero.mp
        (by linear_combination -v₂ 0 * e10 + v₁ 0 * e20 :
          M 0 1 * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0)).resolve_right hdet_ne
      have h10 : M 1 0 = 0 := (mul_eq_zero.mp
        (by linear_combination v₂ 1 * e11 - v₁ 1 * e21 :
          M 1 0 * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0)).resolve_right hdet_ne
      have h11 : M 1 1 = μ := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination -v₂ 0 * e11 + v₁ 0 * e21 :
          (M 1 1 - μ) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0)).resolve_right hdet_ne)
      rcases hμ_cases with hμ1 | hμ_neg1
      · left
        change M₀ = 1
        ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ofReal_injective
        · simpa [M, hμ1] using h00
        · simpa [M] using h01
        · simpa [M] using h10
        · simpa [M, hμ1] using h11
      · right
        change M₀ = -1
        ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ofReal_injective
        · simpa [M, hμ_neg1] using h00
        · simpa [M] using h01
        · simpa [M] using h10
        · simpa [M, hμ_neg1] using h11
    · left
      exact (abs_circleHillDiscriminant_lt_two_of_current_ne_zero hV ha hψ.1 hJ).2
  · rintro (hΔ | hM1 | hM_neg1)
    · obtain ⟨a, _, ψ, hψ, hJ2⟩ :=
        (exists_normalizedEigenstate_current_pos_iff hV hVper E).mp hΔ
      exact ⟨a, ψ, hψ, hJ2⟩
    · let v : Fin 2 → ℂ := ![1, Complex.I]
      have heig :
          M₀.map Complex.ofReal *ᵥ v =
            Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I) • v := by
        change (TauCeti.dysonSeriesLeft
          (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi)).map
          Complex.ofReal *ᵥ v = _
        rw [hM1]
        ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have him_ne : (starRingEnd ℂ (v 0) * v 1).im ≠ 0 := by simp [v]
      obtain ⟨ψ, c, hc, hψ, hJ⟩ :=
        exists_normalized_of_monodromy_eigenvector hV hVper heig him_ne
      refine ⟨0, ψ, hψ, sq_pos_of_ne_zero ?_⟩
      rw [hJ]; exact mul_ne_zero hc.ne' him_ne
    · let v : Fin 2 → ℂ := ![1, Complex.I]
      have heig :
          M₀.map Complex.ofReal *ᵥ v =
            Complex.exp (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) • v := by
        change (TauCeti.dysonSeriesLeft
          (Matrix.hillCompanionMatrix (fun θ : ℝ ↦ 2 * (E - V θ))) (2 * Real.pi)).map
          Complex.ofReal *ᵥ v = _
        rw [hM_neg1, show (2 : ℂ) * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I =
          Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
        ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have him_ne : (starRingEnd ℂ (v 0) * v 1).im ≠ 0 := by simp [v]
      obtain ⟨ψ, c, hc, hψ, hJ⟩ :=
        exists_normalized_of_monodromy_eigenvector hV hVper heig him_ne
      refine ⟨1 / 2, ψ, hψ, sq_pos_of_ne_zero ?_⟩
      rw [hJ]; exact mul_ne_zero hc.ne' him_ne

end FloquetBandAdmissibility

/-! ### 2. Global Smooth Polar Lift for Nonzero-Current Eigenstates -/

section SmoothPolarLift

/-- Polar amplitude `R(θ) = √(μ(θ)) = √(|ψ(θ)|^2)` of a circle wavefunction `ψ`. -/
noncomputable def polarAmplitude (ψ : ℝ → ℂ) (θ : ℝ) : ℝ :=
  Real.sqrt (probDensity ψ θ)

/-- Definitional unfolding of `CircleSchrodinger.polarAmplitude`. -/
theorem polarAmplitude_def (ψ : ℝ → ℂ) (θ : ℝ) :
    polarAmplitude ψ θ = Real.sqrt (probDensity ψ θ) := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.polarAmplitude`. -/
@[simp, grind =]
theorem polarAmplitude_apply (ψ : ℝ → ℂ) (θ : ℝ) :
    polarAmplitude ψ θ = Real.sqrt (probDensity ψ θ) := by rfl

/-- Global unwrapped polar phase `W(θ) = (∫_{-π}^θ J / μ(θ') dθ') - a * (θ + π)` anchored at
`W(-π) = 0`. -/
noncomputable def polarPhase (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℝ :=
  (∫ θ' in -Real.pi..θ, probCurrent a ψ 0 / probDensity ψ θ') - a * (θ + Real.pi)

/-- Definitional unfolding of `CircleSchrodinger.polarPhase`. -/
theorem polarPhase_def (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    polarPhase a ψ θ =
      (∫ θ' in -Real.pi..θ, probCurrent a ψ 0 / probDensity ψ θ') - a * (θ + Real.pi) := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.polarPhase`. -/
@[simp, grind =]
theorem polarPhase_apply (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    polarPhase a ψ θ =
      (∫ θ' in -Real.pi..θ, probCurrent a ψ 0 / probDensity ψ θ') - a * (θ + Real.pi) := by rfl

private lemma const_mul_isCircleEigenstate {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} (u : ℂ)
    (hψ : IsCircleEigenstate V a E ψ) :
    IsCircleEigenstate V a E (fun θ ↦ u * ψ θ) := by
  have hper : Function.Periodic (fun θ ↦ u * ψ θ) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [hψ.1 θ]
  have h1 : Differentiable ℝ (fun θ ↦ u * ψ θ) := hψ.2.1.const_mul u
  have hd : deriv (fun θ ↦ u * ψ θ) = fun θ ↦ u * deriv ψ θ :=
    funext fun θ ↦ ((hψ.2.1 θ).hasDerivAt.const_mul u).deriv
  have h2 : Differentiable ℝ (deriv (fun θ ↦ u * ψ θ)) := by
    rw [hd]; exact hψ.2.2.1.const_mul u
  refine ⟨hper, h1, h2, fun θ ↦ ?_⟩
  have hdd : deriv (deriv (fun t ↦ u * ψ t)) θ = u * deriv (deriv ψ) θ := by
    rw [hd]; exact ((hψ.2.2.1 θ).hasDerivAt.const_mul u).deriv
  rw [schrodingerOp_expanded V a (h1 θ) (h2 θ), hdd, hd]
  have heig := hψ.2.2.2 θ
  rw [schrodingerOp_expanded V a (hψ.2.1 θ) (hψ.2.2.1 θ)] at heig
  linear_combination u * heig

/-- **Global smooth nodeless polar lift**: for any circle eigenstate `ψ` with nonzero probability
current `probCurrent a ψ 0 ≠ 0`, there exists a unit-modulus phase factor `u : ℂ` (`‖u‖ = 1`)
such that `u * ψ(θ) = R(θ) * exp(i * W(θ))` holds globally on `ℝ` for `R = polarAmplitude ψ` and
`W = polarPhase a ψ`, with `R > 0`, `2π`-periodic twice-differentiable amplitude,
twice-differentiable unwrapped phase anchored at `W(-π) = 0`, and `W'(θ) + a = J / R(θ)^2`. -/
theorem exists_polar_lift_of_current_ne_zero
    {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hJ : probCurrent a ψ 0 ≠ 0) :
    let R := polarAmplitude ψ
    let W := polarPhase a ψ
    ∃ u : ℂ,
      ‖u‖ = 1 ∧
      IsCircleEigenstate V a E (fun θ ↦ u * ψ θ) ∧
      (∀ θ : ℝ, 0 < R θ) ∧
      (∀ θ : ℝ, R θ ^ 2 = probDensity ψ θ) ∧
      Function.Periodic R (2 * Real.pi) ∧
      Differentiable ℝ R ∧
      Differentiable ℝ (deriv R) ∧
      Differentiable ℝ W ∧
      Differentiable ℝ (deriv W) ∧
      W (-Real.pi) = 0 ∧
      (∀ θ : ℝ, deriv W θ + a = probCurrent a ψ 0 / R θ ^ 2) ∧
      ∀ θ : ℝ, u * ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)) := by
  intro R W
  let μ := probDensity ψ
  let J := probCurrent a ψ 0
  have hψ_ne : ∀ θ : ℝ, ψ θ ≠ 0 := eigenstate_ne_zero_of_current_ne_zero hψ hJ
  have hμ_pos : ∀ θ : ℝ, 0 < μ θ := fun θ ↦ Complex.normSq_pos.mpr (hψ_ne θ)
  have hR_pos : ∀ θ : ℝ, 0 < R θ := fun θ ↦ Real.sqrt_pos.mpr (hμ_pos θ)
  have hR_sq : ∀ θ : ℝ, R θ ^ 2 = μ θ := fun θ ↦ Real.sq_sqrt (hμ_pos θ).le
  have hR_per : Function.Periodic R (2 * Real.pi) := fun θ ↦ by
    simp only [R, polarAmplitude_apply, probDensity_apply, hψ.1 θ]
  have hμ1 : ∀ θ : ℝ, HasDerivAt μ (deriv μ θ) θ :=
    fun θ ↦ (current_sq_eq_density_diff hψ θ).1
  have hμ2 : ∀ θ : ℝ, HasDerivAt (deriv μ) (deriv (deriv μ) θ) θ :=
    fun θ ↦ (current_sq_eq_density_diff hψ θ).2.1
  have hμ_diff : Differentiable ℝ μ := fun θ ↦ (hμ1 θ).differentiableAt
  have hdμ_diff : Differentiable ℝ (deriv μ) := fun θ ↦ (hμ2 θ).differentiableAt
  have hR_deriv : ∀ θ : ℝ, HasDerivAt R (deriv μ θ / (2 * R θ)) θ :=
    fun θ ↦ (hμ1 θ).sqrt (hμ_pos θ).ne'
  have hR_diff : Differentiable ℝ R := fun θ ↦ (hR_deriv θ).differentiableAt
  have hdR_eq : deriv R = fun θ ↦ deriv μ θ / (2 * R θ) :=
    funext fun θ ↦ (hR_deriv θ).deriv
  have hdR_diff : Differentiable ℝ (deriv R) := by
    rw [hdR_eq]
    exact hdμ_diff.div (hR_diff.const_mul 2) (fun θ ↦ mul_ne_zero two_ne_zero (hR_pos θ).ne')
  have hg_cont : Continuous (fun θ' : ℝ ↦ J / μ θ') :=
    continuous_const.div hμ_diff.continuous (fun θ' ↦ (hμ_pos θ').ne')
  have hW_deriv : ∀ θ : ℝ, HasDerivAt W (J / μ θ - a) θ := fun θ ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (-Real.pi) θ)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hg_cont.continuousAt
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (t + Real.pi)) a θ :=
      (((hasDerivAt_id θ).add_const Real.pi).const_mul a).congr_deriv (mul_one a)
    exact hint.sub hlin
  have hW_diff : Differentiable ℝ W := fun θ ↦ (hW_deriv θ).differentiableAt
  have hdW_eq : deriv W = fun θ ↦ J / μ θ - a := funext fun θ ↦ (hW_deriv θ).deriv
  have hdW_diff : Differentiable ℝ (deriv W) := by
    rw [hdW_eq]
    exact ((differentiable_const J).div hμ_diff (fun θ ↦ (hμ_pos θ).ne')).sub
      (differentiable_const a)
  have hW_pi : W (-Real.pi) = 0 := by
    simp [W, polarPhase_apply]
  have hdW_rel : ∀ θ : ℝ, deriv W θ + a = J / R θ ^ 2 := fun θ ↦ by
    rw [hdW_eq, hR_sq θ]; ring
  let u : ℂ := starRingEnd ℂ (ψ (-Real.pi)) / (R (-Real.pi) : ℂ)
  have hR_norm_pi : R (-Real.pi) = ‖ψ (-Real.pi)‖ := by
    simp only [R, polarAmplitude_apply, probDensity_apply, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (hR_pos (-Real.pi)).le, hR_norm_pi,
      div_self (norm_ne_zero_iff.mpr (hψ_ne (-Real.pi)))]
  have hu_pi : u * ψ (-Real.pi) = (R (-Real.pi) : ℂ) := by
    have hR0 : (R (-Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR_pos (-Real.pi)).ne'
    dsimp only [u]
    rw [div_mul_eq_mul_div, star_mul_self_eq_normSq]
    have hns : (Complex.normSq (ψ (-Real.pi)) : ℂ) = (R (-Real.pi) : ℂ) ^ 2 := by
      exact_mod_cast (hR_sq (-Real.pi)).symm
    rw [hns, sq, mul_div_cancel_left₀ _ hR0]
  let Φ : ℝ → ℂ := fun θ ↦ (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ))
  let α : ℝ → ℂ := fun θ ↦
    ((deriv R θ / R θ : ℝ) : ℂ) + Complex.I * ((deriv W θ : ℝ) : ℂ)
  have hΦ_ne : ∀ θ : ℝ, Φ θ ≠ 0 := fun θ ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hR_pos θ).ne') (Complex.exp_ne_zero _)
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (α θ * Φ θ) θ := fun θ ↦ by
    have h1 := hasDerivAt_ofReal (hR_diff θ).hasDerivAt
    have h2 := ((hasDerivAt_ofReal (hW_diff θ).hasDerivAt).const_mul Complex.I).cexp
    refine (h1.mul h2).congr_deriv ?_
    have hRc : ((deriv R θ / R θ : ℝ) : ℂ) * (R θ : ℂ) = ((deriv R θ : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (deriv R θ) (hR_pos θ).ne'
    dsimp only [α, Φ]
    calc ((deriv R θ : ℝ) : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)) +
          (R θ : ℂ) * (Complex.exp (Complex.I * (W θ : ℂ)) * (Complex.I * ((deriv W θ : ℝ) : ℂ)))
        = (((deriv R θ / R θ : ℝ) : ℂ) * (R θ : ℂ)) * Complex.exp (Complex.I * (W θ : ℂ)) +
          (R θ : ℂ) *
            (Complex.exp (Complex.I * (W θ : ℂ)) * (Complex.I * ((deriv W θ : ℝ) : ℂ))) := by
            rw [hRc]
      _ = (((deriv R θ / R θ : ℝ) : ℂ) + Complex.I * ((deriv W θ : ℝ) : ℂ)) *
          ((R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ))) := by ring
  have hdψ_eq : ∀ θ : ℝ, deriv ψ θ = α θ * ψ θ := fun θ ↦ by
    have hstar_ne : starRingEnd ℂ (ψ θ) ≠ 0 := fun h0 ↦
      hψ_ne θ (by simpa using congrArg (starRingEnd ℂ) h0)
    apply mul_left_cancel₀ hstar_ne
    have hdμ_re : (starRingEnd ℂ (ψ θ) * deriv ψ θ).re = deriv μ θ / 2 := by
      have hd := (hasDerivAt_normSq (hψ.2.1 θ).hasDerivAt).unique (hμ1 θ)
      linarith
    have hdμ_im : (starRingEnd ℂ (ψ θ) * deriv ψ θ).im = J - a * μ θ := by
      have hcur : J = (starRingEnd ℂ (ψ θ) * covDeriv a ψ θ).im := by
        dsimp only [J]; rw [← probCurrent_eq_const hψ θ, probCurrent_eq_im]
      rw [covDeriv_apply, mul_add] at hcur
      have hterm : starRingEnd ℂ (ψ θ) * ((a : ℂ) * Complex.I * ψ θ) =
          Complex.I * ((a * μ θ : ℝ) : ℂ) := by
        calc starRingEnd ℂ (ψ θ) * ((a : ℂ) * Complex.I * ψ θ)
            = Complex.I * (a : ℂ) * (starRingEnd ℂ (ψ θ) * ψ θ) := by ring
          _ = Complex.I * ((a * μ θ : ℝ) : ℂ) := by
              rw [star_mul_self_eq_normSq]; simp only [μ, probDensity_apply]; push_cast; ring
      have him_term : (Complex.I * ((a * μ θ : ℝ) : ℂ)).im = a * μ θ := by simp
      rw [hterm, Complex.add_im, him_term] at hcur
      linarith
    have hlhs : starRingEnd ℂ (ψ θ) * deriv ψ θ =
        ((deriv μ θ / 2 : ℝ) : ℂ) + Complex.I * ((J - a * μ θ : ℝ) : ℂ) := by
      rw [← Complex.re_add_im (starRingEnd ℂ (ψ θ) * deriv ψ θ), hdμ_re, hdμ_im]; ring
    have hr1 : deriv R θ / R θ * μ θ = deriv μ θ / 2 := by
      have hR0 := (hR_pos θ).ne'
      rw [hdR_eq, ← hR_sq θ]
      field_simp [hR0]
    have hr2 : deriv W θ * μ θ = J - a * μ θ := by
      have hμ0 := (hμ_pos θ).ne'
      rw [hdW_eq]
      field_simp [hμ0]
    have hrhs : starRingEnd ℂ (ψ θ) * (α θ * ψ θ) =
        ((deriv μ θ / 2 : ℝ) : ℂ) + Complex.I * ((J - a * μ θ : ℝ) : ℂ) := by
      calc starRingEnd ℂ (ψ θ) * (α θ * ψ θ)
          = α θ * (starRingEnd ℂ (ψ θ) * ψ θ) := by ring
        _ = α θ * (μ θ : ℂ) := by rw [star_mul_self_eq_normSq]; rfl
        _ = ((deriv R θ / R θ * μ θ : ℝ) : ℂ) + Complex.I * ((deriv W θ * μ θ : ℝ) : ℂ) := by
            dsimp only [α]; push_cast; ring
        _ = ((deriv μ θ / 2 : ℝ) : ℂ) + Complex.I * ((J - a * μ θ : ℝ) : ℂ) := by rw [hr1, hr2]
    exact hlhs.trans hrhs.symm
  let q : ℝ → ℂ := fun θ ↦ (u * ψ θ) / Φ θ
  have hq_deriv : ∀ θ : ℝ, HasDerivAt q 0 θ := fun θ ↦ by
    refine (((hψ.2.1 θ).hasDerivAt.const_mul u).div (hΦ_deriv θ) (hΦ_ne θ)).congr_deriv ?_
    rw [hdψ_eq θ]
    have hnum : u * (α θ * ψ θ) * Φ θ - u * ψ θ * (α θ * Φ θ) = 0 := by ring
    rw [hnum, zero_div]
  have hq_pi : q (-Real.pi) = 1 := by
    dsimp only [q, Φ]
    rw [hu_pi, hW_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      div_self (Complex.ofReal_ne_zero.mpr (hR_pos (-Real.pi)).ne')]
  have hq_one : ∀ θ : ℝ, q θ = 1 := fun θ ↦
    (is_const_of_deriv_eq_zero (fun t ↦ (hq_deriv t).differentiableAt)
      (fun t ↦ (hq_deriv t).deriv) θ (-Real.pi)).trans hq_pi
  refine ⟨u, hu_norm, const_mul_isCircleEigenstate u hψ, hR_pos, hR_sq, hR_per, hR_diff,
    hdR_diff, hW_diff, hdW_diff, hW_pi, hdW_rel, fun θ ↦ ?_⟩
  exact (div_eq_one_iff_eq (hΦ_ne θ)).mp (hq_one θ)

end SmoothPolarLift

/-! ### 3. Free-Particle Benchmark, Parametric Continuity, and Cosine Bloch Witness -/

section CosineBlochWitness

/-- Exact evaluation `circleHillDiscriminant (trigCosPotential ![0]) (1 / 32) = 0` at the
free-particle quarter-zone point `E = 1 / 32` (`a = ± 1 / 4`, `2 E = (1 / 4)^2`). -/
theorem circleHillDiscriminant_zero_one_div_thirtyTwo :
    circleHillDiscriminant (trigCosPotential (![0] : Fin 1 → ℝ)) (1 / 32) = 0 := by
  have hV₀ : trigCosPotential (![0] : Fin 1 → ℝ) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext θ; simp [trigCosPotential_apply]
  rw [hV₀, circleHillDiscriminant_apply, TauCeti.hillDiscriminant_def]
  let A := circleHillMatrix (fun _ : ℝ ↦ (0 : ℝ)) (1 / 32)
  change (TauCeti.dysonSeriesLeft A (2 * Real.pi)).trace = 0
  have hA : Continuous A := continuous_circleHillMatrix continuous_const (1 / 32)
  let x₁ : ℝ → Fin 2 → ℝ := fun θ ↦ ![Real.cos (θ / 4), -(1 / 4 : ℝ) * Real.sin (θ / 4)]
  let x₂ : ℝ → Fin 2 → ℝ := fun θ ↦ ![4 * Real.sin (θ / 4), Real.cos (θ / 4)]
  have hx₁ : ∀ θ : ℝ, HasDerivAt x₁ (A θ *ᵥ x₁ θ) θ := fun θ ↦ by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (((hasDerivAt_id θ).div_const 4).cos).congr_deriv
        (by simp [A, x₁, circleHillMatrix, Matrix.mulVec, dotProduct]; ring)
    · exact ((((hasDerivAt_id θ).div_const 4).sin).const_mul (-(1 / 4 : ℝ))).congr_deriv
        (by simp [A, x₁, circleHillMatrix, Matrix.mulVec, dotProduct]; ring)
  have hx₂ : ∀ θ : ℝ, HasDerivAt x₂ (A θ *ᵥ x₂ θ) θ := fun θ ↦ by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact ((((hasDerivAt_id θ).div_const 4).sin).const_mul 4).congr_deriv
        (by simp [A, x₂, circleHillMatrix, Matrix.mulVec, dotProduct]; ring)
    · exact (((hasDerivAt_id θ).div_const 4).cos).congr_deriv
        (by simp [A, x₂, circleHillMatrix, Matrix.mulVec, dotProduct]; ring)
  have heq₁ := congrFun (TauCeti.eq_dysonSeriesLeft_mulVec hA hx₁ (2 * Real.pi)) 0
  have heq₂ := congrFun (TauCeti.eq_dysonSeriesLeft_mulVec hA hx₂ (2 * Real.pi)) 1
  have harg : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  simp only [x₁, x₂, harg, Real.cos_pi_div_two, zero_div, Real.cos_zero, Real.sin_zero, mul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, mul_one, add_zero, zero_add] at heq₁ heq₂
  rw [Matrix.trace_fin_two, ← heq₁, ← heq₂, add_zero]

/-- Joint continuity of `(c, E) ↦ circleHillDiscriminant (trigCosPotential c) E` in the Fourier
potential coefficients `c : Fin k → ℝ` and energy `E : ℝ`. -/
theorem continuous_circleHillDiscriminant_trigCosPotential {k : ℕ} :
    Continuous (fun p : (Fin k → ℝ) × ℝ ↦ circleHillDiscriminant (trigCosPotential p.1) p.2) := by
  let A : ((Fin k → ℝ) × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p θ ↦ Matrix.hillCompanionMatrix (fun t : ℝ ↦ 2 * (p.2 - trigCosPotential p.1 t)) θ
  have hA : Continuous (Function.uncurry A) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A, Function.uncurry] using continuous_const
    · simpa [A, Function.uncurry] using continuous_const
    · have hsum : ∀ u : Finset (Fin k), Continuous (fun q : ((Fin k → ℝ) × ℝ) × ℝ ↦
          ∑ s ∈ u, 2 * q.1.1 s * Real.cos (((s : ℕ) + 1 : ℝ) * q.2)) := by
        classical
        intro u
        refine Finset.induction_on u (by simpa using continuous_const) fun s t hst ih ↦ ?_
        simp_rw [Finset.sum_insert hst]
        exact ((continuous_const.mul ((continuous_apply s).comp
          (continuous_fst.comp continuous_fst))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).add ih
      have hq : Continuous (fun q : ((Fin k → ℝ) × ℝ) × ℝ ↦
          -(2 * (q.1.2 - ∑ s : Fin k, 2 * q.1.1 s * Real.cos (((s : ℕ) + 1 : ℝ) * q.2)))) :=
        (continuous_const.mul ((continuous_snd.comp continuous_fst).sub (hsum Finset.univ))).neg
      simpa [A, Function.uncurry, trigCosPotential_apply] using hq
    · simpa [A, Function.uncurry] using continuous_const
  have hM : Continuous (fun p : (Fin k → ℝ) × ℝ ↦ TauCeti.dysonSeriesLeft (A p) (2 * Real.pi)) :=
    (TauCeti.continuous_parametric_dysonSeriesLeft hA).comp
      (continuous_id.prodMk continuous_const)
  have hfun : (fun p : (Fin k → ℝ) × ℝ ↦ circleHillDiscriminant (trigCosPotential p.1) p.2) =
      fun p ↦ TauCeti.dysonSeriesLeft (A p) (2 * Real.pi) 0 0 +
        TauCeti.dysonSeriesLeft (A p) (2 * Real.pi) 1 1 := by
    ext p
    rw [circleHillDiscriminant_apply, TauCeti.hillDiscriminant_def, Matrix.trace_fin_two]
  rw [hfun]
  exact (((continuous_apply 0).comp (continuous_apply 0)).comp hM).add
    (((continuous_apply 1).comp (continuous_apply 1)).comp hM)

/-- **Non-degenerate cosine-potential Bloch witness**: for every `δ > 0`, there exist a coupling
`lam ∈ (0, δ)`, a Brillouin-zone interior quasimomentum `a ∈ (-1/2, 1/2)` with `a ≠ 0` and
`2 * a ∉ ℤ`, and a normalized circle eigenstate `ψ` of `V(θ) = -2 * lam * cos θ` at energy
`E = 1 / 32` with `|circleHillDiscriminant (trigCosPotential ![-lam]) (1 / 32)| < 1`, strictly
positive probability current `0 < probCurrent a ψ 0`, real positive anchor value
`ψ(-π) = polarAmplitude ψ (-π)`, and global polar form
`ψ(θ) = polarAmplitude ψ θ * exp(i * polarPhase a ψ θ)`. -/
theorem exists_cosine_bloch_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, ∃ a : ℝ, ∃ ψ : ℝ → ℂ,
      0 < lam ∧
      lam < δ ∧
      a ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      a ≠ 0 ∧
      (¬ ∃ m : ℤ, (2 : ℝ) * a = m) ∧
      |circleHillDiscriminant (trigCosPotential ![-lam]) (1 / 32)| < 1 ∧
      IsNormalizedCircleEigenstate (trigCosPotential ![-lam]) a (1 / 32) ψ ∧
      0 < probCurrent a ψ 0 ∧
      ∀ θ : ℝ,
        ψ (-Real.pi) = (polarAmplitude ψ (-Real.pi) : ℂ) ∧
        ψ θ = (polarAmplitude ψ θ : ℂ) * Complex.exp (Complex.I * (polarPhase a ψ θ : ℂ)) := by
  let g : ℝ → (Fin 1 → ℝ) × ℝ := fun x ↦ (fun _ : Fin 1 ↦ -x, 1 / 32)
  have hg_cont : Continuous g :=
    (continuous_pi fun _ ↦ continuous_neg).prodMk continuous_const
  let f : ℝ → ℝ := fun x ↦ circleHillDiscriminant (trigCosPotential ![-x]) (1 / 32)
  have hf_cont : Continuous f := by
    have hfg : f = (fun p : (Fin 1 → ℝ) × ℝ ↦
        circleHillDiscriminant (trigCosPotential p.1) p.2) ∘ g := by
      ext x; simp [f, g]
    rw [hfg]
    exact continuous_circleHillDiscriminant_trigCosPotential.comp hg_cont
  have hf0 : f 0 = 0 := by
    have h0 : (![-(0 : ℝ)] : Fin 1 → ℝ) = ![0] := by ext i; fin_cases i; simp
    simpa only [f, h0] using circleHillDiscriminant_zero_one_div_thirtyTwo
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt 1 zero_lt_one
  let lam : ℝ := min r δ / 2
  have hmin_pos : 0 < min r δ := lt_min hr_pos hδ
  have hlam_pos : 0 < lam := half_pos hmin_pos
  have hlam_lt_δ : lam < δ := by
    dsimp only [lam]; linarith [min_le_right r δ]
  have hlam_lt_r : lam < r := by
    dsimp only [lam]; linarith [min_le_left r δ]
  have hΔ_lt_one : |circleHillDiscriminant (trigCosPotential ![-lam]) (1 / 32)| < 1 := by
    have hdist : dist lam 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; exact hlam_lt_r
    have hf_dist := hr hdist
    rwa [hf0, Real.dist_eq, sub_zero] at hf_dist
  let V := trigCosPotential ![-lam]
  have hV : Continuous V := continuous_trigCosPotential ![-lam]
  have hVper : Function.Periodic V (2 * Real.pi) := trigCosPotential_periodic ![-lam]
  obtain ⟨a, ψ₀, ha_mem, ha_ne, ha_int, _, hψ₀_norm, hJ₀_pos⟩ :=
    exists_normalizedEigenstate_of_abs_circleHillDiscriminant_lt_two hV hVper
      (hΔ_lt_one.trans one_lt_two)
  obtain ⟨u, hu_norm, hψ_eig, _, _, _, _, _, _, _, hW_pi, _, hpolar₀⟩ :=
    exists_polar_lift_of_current_ne_zero hψ₀_norm.1 hJ₀_pos.ne'
  let ψ : ℝ → ℂ := fun θ ↦ u * ψ₀ θ
  have hu_nsq : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
  have hnsq : ∀ θ : ℝ, Complex.normSq (ψ θ) = Complex.normSq (ψ₀ θ) := fun θ ↦ by
    simp only [ψ, Complex.normSq_mul, hu_nsq, one_mul]
  have hdens_eq : probDensity ψ = probDensity ψ₀ := funext hnsq
  have hψ_norm : IsNormalizedCircleEigenstate V a (1 / 32) ψ :=
    ⟨hψ_eig, by simp_rw [hnsq]; exact hψ₀_norm.2⟩
  have hcur_eq : probCurrent a ψ 0 = probCurrent a ψ₀ 0 := by
    have hd0 : deriv ψ 0 = u * deriv ψ₀ 0 := ((hψ₀_norm.1.2.1 0).hasDerivAt.const_mul u).deriv
    have hcov0 : covDeriv a ψ 0 = u * covDeriv a ψ₀ 0 := by
      simp only [covDeriv_apply, hd0, ψ]; ring
    rw [probCurrent_eq_im, probCurrent_eq_im, hcov0]
    have hprod : starRingEnd ℂ (ψ 0) * (u * covDeriv a ψ₀ 0) =
        starRingEnd ℂ (ψ₀ 0) * covDeriv a ψ₀ 0 := by
      calc starRingEnd ℂ (u * ψ₀ 0) * (u * covDeriv a ψ₀ 0)
          = (starRingEnd ℂ u * u) * (starRingEnd ℂ (ψ₀ 0) * covDeriv a ψ₀ 0) := by
              rw [map_mul]; ring
        _ = starRingEnd ℂ (ψ₀ 0) * covDeriv a ψ₀ 0 := by
            rw [star_mul_self_eq_normSq, hu_nsq, Complex.ofReal_one, one_mul]
    rw [hprod]
  have hR_eq : polarAmplitude ψ = polarAmplitude ψ₀ := by
    ext θ; simp only [polarAmplitude_apply, hdens_eq]
  have hW_eq : polarPhase a ψ = polarPhase a ψ₀ := by
    ext θ; simp only [polarPhase_apply, hcur_eq, hdens_eq]
  have hpolar : ∀ θ : ℝ,
      ψ θ = (polarAmplitude ψ θ : ℂ) * Complex.exp (Complex.I * (polarPhase a ψ θ : ℂ)) :=
    fun θ ↦ by simpa only [ψ, hR_eq, hW_eq] using hpolar₀ θ
  have hψ_pi : ψ (-Real.pi) = (polarAmplitude ψ (-Real.pi) : ℂ) := by
    rw [hpolar (-Real.pi), hW_eq, hW_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  exact ⟨lam, a, ψ, hlam_pos, hlam_lt_δ, ha_mem, ha_ne, ha_int, hΔ_lt_one, hψ_norm,
    hcur_eq ▸ hJ₀_pos, fun θ ↦ ⟨hψ_pi, hpolar θ⟩⟩

end CosineBlochWitness

end CircleSchrodinger

end Papers.arxiv_2610_36031
