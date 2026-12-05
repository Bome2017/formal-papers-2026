module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.TwoParticle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Plane-Wave Normalization and Static Bethe Limit

Formalization of Section 3.3.7 of Parameshwar R. Pasnoori,
*Generalized Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive
Thirring Model* (`arXiv:2610.29998v1`), under standard Lean axioms: plane-wave normalization
$f_\beta(x, t) = a(\beta)^{-1} \widehat f_\beta(x, t)$, the $\kappa \to 0$ limit to the static
massive Dirac plane-wave spinor, winding phase $P(\beta) \to e^{\mathrm{i} m_* L \sinh\beta}$,
and recovery of the two- and $N$-particle static Bethe equations.

## Main declarations

* `Papers.arxiv_2610_29998.hatSpinor_eq_planeWavePhase_mul_planeWaveSpinor`,
  `Papers.arxiv_2610_29998.tendsto_planeWaveSpinor_zero`,
  `Papers.arxiv_2610_29998.staticSpinor_satisfiesDirac`: plane-wave normalization, $\kappa \to 0$
  limit to `staticSpinor`, and verification of the static constant-mass Dirac PDE.
* `Papers.arxiv_2610_29998.planeWaveSpinor_winding`,
  `Papers.arxiv_2610_29998.tendsto_windingPhaseP_zero`: plane-wave spatial winding factor
  $P(\beta)$ and its $\kappa \to 0$ limit.
* `Papers.arxiv_2610_29998.planeWaveAmp2`,
  `Papers.arxiv_2610_29998.planeWaveAmp2_transport`,
  `Papers.arxiv_2610_29998.tendsto_twoTransport_planeWave_fst`,
  `Papers.arxiv_2610_29998.tendsto_twoTransport_planeWave_snd`,
  `Papers.arxiv_2610_29998.staticBetheTwo_iff`: two-particle plane-wave transport and static
  Bethe limit.
* `Papers.arxiv_2610_29998.tendsto_nParticleTransport_planeWave_zero`,
  `Papers.arxiv_2610_29998.staticBetheEquations_iff`,
  `Papers.arxiv_2610_29998.staticBetheEquations_iff_unitarity`: $N$-particle static Bethe
  limit and unitarity form.

## Source correspondence

Formalizes lines 896--958 (`\label{eq:spectralnormalization}`--`\label{eq:staticBE}`) of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

private lemma hatSpinor_winding_step' (m₀ κ L β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β (x + L) t c = hatSpinor m₀ κ (β - rapidityStep κ L) x t c := by
  have harg : β - κ * (x + L) = (β - rapidityStep κ L) - κ * x := by
    rw [rapidityStep_def]; ring
  have hargC : (β : ℂ) - (κ : ℂ) * ((x + L : ℝ) : ℂ) =
      ((β - rapidityStep κ L : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ) := by
    rw [rapidityStep_def]; push_cast; ring
  cases c
  · rw [hatSpinor_apply_R, hatSpinor_apply_R, harg, hargC]
  · rw [hatSpinor_apply_L, hatSpinor_apply_L, harg, hargC]

/-- Spectral normalization relation $\widehat f_\beta(x, t) = a(\beta) f_\beta(x, t)$. -/
theorem hatSpinor_eq_planeWavePhase_mul_planeWaveSpinor (m₀ κ β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β x t c =
      planeWavePhase m₀ κ β * planeWaveSpinor m₀ κ β x t c := by
  rw [planeWaveSpinor_def, ← mul_assoc, mul_inv_cancel₀ (planeWavePhase_ne_zero m₀ κ β),
    one_mul]

private lemma hasDerivAt_planeWave_phase_zero (m₀ β x t : ℝ) :
    HasDerivAt (fun κ : ℝ ↦ expMass m₀ κ t * Real.cosh (β - κ * x))
      (m₀ * (t * Real.cosh β - x * Real.sinh β)) 0 := by
  have hmb : HasDerivAt (fun κ : ℝ ↦ expMass m₀ κ t) (m₀ * t) 0 := by
    have hlin : HasDerivAt (fun κ : ℝ ↦ κ * t) t 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const t
    convert hlin.exp.const_mul m₀ using 1
    · ext κ; rw [expMass_def]
    · simp [mul_comm]
  have hcosh : HasDerivAt (fun κ : ℝ ↦ Real.cosh (β - κ * x)) (-x * Real.sinh β) 0 := by
    have hlin : HasDerivAt (fun κ : ℝ ↦ β - κ * x) (-x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_sub β
    convert hlin.cosh using 1
    simp [mul_comm]
  convert hmb.mul hcosh using 1
  simp [expMass_def]; ring

private lemma tendsto_planeWave_phase_zero (m₀ β x t : ℝ) :
    Filter.Tendsto
      (fun κ : ℝ ↦ Complex.exp (-(Complex.I / (κ : ℂ)) *
        ((expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) -
          (m₀ : ℂ) * (Real.cosh β : ℂ))))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
        Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ)))) := by
  have hslope : Filter.Tendsto
      (fun κ : ℝ ↦ κ⁻¹ * (expMass m₀ κ t * Real.cosh (β - κ * x) -
        expMass m₀ 0 t * Real.cosh (β - 0 * x)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (m₀ * (t * Real.cosh β - x * Real.sinh β))) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_planeWave_phase_zero m₀ β x t))
  have hslopeC : Filter.Tendsto
      (fun κ : ℝ ↦ ((κ⁻¹ * (expMass m₀ κ t * Real.cosh (β - κ * x) -
        m₀ * Real.cosh β) : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((m₀ * (t * Real.cosh β - x * Real.sinh β) : ℝ) : ℂ)) := by
    have h0 : expMass m₀ 0 t * Real.cosh (β - 0 * x) = m₀ * Real.cosh β := by
      simp [expMass_zero_rate]
    rw [h0] at hslope
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hslope
  have harg : Filter.Tendsto
      (fun κ : ℝ ↦ -(Complex.I / (κ : ℂ)) *
        ((expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) -
          (m₀ : ℂ) * (Real.cosh β : ℂ)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
        Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ))) := by
    have hmul := hslopeC.const_mul (-Complex.I)
    have hlim : -Complex.I * ((m₀ * (t * Real.cosh β - x * Real.sinh β) : ℝ) : ℂ) =
        Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
          Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ) := by
      push_cast; ring
    rw [hlim] at hmul
    refine hmul.congr fun κ ↦ ?_
    push_cast; ring
  exact Complex.continuous_exp.continuousAt.tendsto.comp harg

/-- Pointwise $\kappa \to 0$ static limit $f_\beta(x, t) \to f_{\beta,\mathrm{stat}}(x, t)$
of the plane-wave normalized spinor. -/
theorem tendsto_planeWaveSpinor_zero (m₀ β x t : ℝ) (c : SpinorComp) :
    Filter.Tendsto (fun κ ↦ planeWaveSpinor m₀ κ β x t c)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (staticSpinor m₀ β x t c)) := by
  have ht : Filter.Tendsto (fun κ : ℝ ↦ Complex.exp ((κ : ℂ) * (t : ℂ) / 2))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hcont : Continuous (fun κ : ℝ ↦ Complex.exp ((κ : ℂ) * (t : ℂ) / 2)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hphase := tendsto_planeWave_phase_zero m₀ β x t
  cases c
  · have hx : Filter.Tendsto
        (fun κ : ℝ ↦ Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.exp ((β : ℂ) / 2))) := by
      have hcont : Continuous
          (fun κ : ℝ ↦ Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hmul := (ht.mul hx).mul hphase
    simp only [one_mul, ← staticSpinor_apply_R] at hmul
    exact hmul.congr fun κ ↦ (planeWaveSpinor_explicit_R m₀ κ β x t).symm
  · have hx : Filter.Tendsto
        (fun κ : ℝ ↦ Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.exp (-((β : ℂ) / 2)))) := by
      have hcont : Continuous
          (fun κ : ℝ ↦ Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)) := by fun_prop
      simpa [neg_div] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hmul := ((ht.const_mul (-Complex.I)).mul hx).mul hphase
    simp only [mul_one, ← staticSpinor_apply_L] at hmul
    exact hmul.congr fun κ ↦ (planeWaveSpinor_explicit_L m₀ κ β x t).symm

/-- The static limit spinor `staticSpinor m₀ β` solves the constant-mass Dirac equation
with bare mass $m_b \equiv m_*$. -/
theorem staticSpinor_satisfiesDirac (m₀ β x t : ℝ) :
    (∀ c : SpinorComp,
      DifferentiableAt ℝ (fun s ↦ staticSpinor m₀ β x s c) t ∧
      DifferentiableAt ℝ (fun y ↦ staticSpinor m₀ β y t c) x) ∧
    Complex.I * deriv (fun s ↦ staticSpinor m₀ β x s .R) t =
      -Complex.I * deriv (fun y ↦ staticSpinor m₀ β y t .R) x +
        Complex.I * (m₀ : ℂ) * staticSpinor m₀ β x t .L ∧
    Complex.I * deriv (fun s ↦ staticSpinor m₀ β x s .L) t =
      Complex.I * deriv (fun y ↦ staticSpinor m₀ β y t .L) x -
        Complex.I * (m₀ : ℂ) * staticSpinor m₀ β x t .R := by
  have hx1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have ht1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  let Ph : ℂ := Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
    Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ))
  have hEx : HasDerivAt
      (fun y : ℝ ↦ Complex.exp (Complex.I * (m₀ : ℂ) * (y : ℂ) * (Real.sinh β : ℂ) -
        Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ)))
      (Complex.I * (m₀ : ℂ) * (Real.sinh β : ℂ) * Ph) x := by
    have hlin := ((hx1.const_mul (Complex.I * (m₀ : ℂ))).mul_const (Real.sinh β : ℂ)).sub_const
      (Complex.I * (m₀ : ℂ) * (t : ℂ) * (Real.cosh β : ℂ))
    convert hlin.cexp using 1; ring
  have hEt : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ) -
        Complex.I * (m₀ : ℂ) * (s : ℂ) * (Real.cosh β : ℂ)))
      (-(Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ)) * Ph) t := by
    have hlin := ((ht1.const_mul (Complex.I * (m₀ : ℂ))).mul_const (Real.cosh β : ℂ)).const_sub
      (Complex.I * (m₀ : ℂ) * (x : ℂ) * (Real.sinh β : ℂ))
    convert hlin.cexp using 1; ring
  have hdRx : HasDerivAt (fun y ↦ staticSpinor m₀ β y t .R)
      (Complex.exp ((β : ℂ) / 2) * (Complex.I * (m₀ : ℂ) * (Real.sinh β : ℂ) * Ph)) x := by
    simpa [staticSpinor_apply_R] using hEx.const_mul (Complex.exp ((β : ℂ) / 2))
  have hdRt : HasDerivAt (fun s ↦ staticSpinor m₀ β x s .R)
      (Complex.exp ((β : ℂ) / 2) * (-(Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ)) * Ph)) t := by
    simpa [staticSpinor_apply_R] using hEt.const_mul (Complex.exp ((β : ℂ) / 2))
  have hdLx : HasDerivAt (fun y ↦ staticSpinor m₀ β y t .L)
      (-Complex.I * Complex.exp (-((β : ℂ) / 2)) *
        (Complex.I * (m₀ : ℂ) * (Real.sinh β : ℂ) * Ph)) x := by
    simpa [staticSpinor_apply_L] using hEx.const_mul (-Complex.I * Complex.exp (-((β : ℂ) / 2)))
  have hdLt : HasDerivAt (fun s ↦ staticSpinor m₀ β x s .L)
      (-Complex.I * Complex.exp (-((β : ℂ) / 2)) *
        (-(Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ)) * Ph)) t := by
    simpa [staticSpinor_apply_L] using hEt.const_mul (-Complex.I * Complex.exp (-((β : ℂ) / 2)))
  have hsub : (Real.cosh β : ℂ) - (Real.sinh β : ℂ) = Complex.exp (-(β : ℂ)) := by
    rw [← Complex.ofReal_sub, Real.cosh_sub_sinh, Complex.ofReal_exp, Complex.ofReal_neg]
  have hadd : (Real.cosh β : ℂ) + (Real.sinh β : ℂ) = Complex.exp (β : ℂ) := by
    rw [← Complex.ofReal_add, Real.cosh_add_sinh, Complex.ofReal_exp]
  have hexpNeg : Complex.exp (-(β : ℂ)) * Complex.exp ((β : ℂ) / 2) =
      Complex.exp (-((β : ℂ) / 2)) := by rw [← Complex.exp_add]; congr 1; ring
  have hexpPos : Complex.exp (β : ℂ) * Complex.exp (-((β : ℂ) / 2)) =
      Complex.exp ((β : ℂ) / 2) := by rw [← Complex.exp_add]; congr 1; ring
  refine ⟨fun c ↦ ?_, ?_, ?_⟩
  · cases c
    · exact ⟨hdRt.differentiableAt, hdRx.differentiableAt⟩
    · exact ⟨hdLt.differentiableAt, hdLx.differentiableAt⟩
  · rw [hdRt.deriv, hdRx.deriv, staticSpinor_apply_L]
    apply sub_eq_zero.mp
    have hsplit :
        Complex.I * (Complex.exp ((β : ℂ) / 2) *
            (-(Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ)) * Ph)) -
          (-Complex.I * (Complex.exp ((β : ℂ) / 2) *
              (Complex.I * (m₀ : ℂ) * (Real.sinh β : ℂ) * Ph)) +
            Complex.I * (m₀ : ℂ) * (-Complex.I * Complex.exp (-((β : ℂ) / 2)) * Ph)) =
          Ph * (m₀ : ℂ) * ((-(Complex.I * Complex.I)) * ((Real.cosh β : ℂ) -
            (Real.sinh β : ℂ)) * Complex.exp ((β : ℂ) / 2) +
            (Complex.I * Complex.I) * Complex.exp (-((β : ℂ) / 2))) := by ring
    rw [hsplit, hsub, Complex.I_mul_I]
    linear_combination Ph * (m₀ : ℂ) * hexpNeg
  · rw [hdLt.deriv, hdLx.deriv, staticSpinor_apply_R]
    apply sub_eq_zero.mp
    have hsplit :
        Complex.I * (-Complex.I * Complex.exp (-((β : ℂ) / 2)) *
            (-(Complex.I * (m₀ : ℂ) * (Real.cosh β : ℂ)) * Ph)) -
          (Complex.I * (-Complex.I * Complex.exp (-((β : ℂ) / 2)) *
              (Complex.I * (m₀ : ℂ) * (Real.sinh β : ℂ) * Ph)) -
            Complex.I * (m₀ : ℂ) * (Complex.exp ((β : ℂ) / 2) * Ph)) =
          Ph * (m₀ : ℂ) * Complex.I * ((Complex.I * Complex.I) * ((Real.cosh β : ℂ) +
            (Real.sinh β : ℂ)) * Complex.exp (-((β : ℂ) / 2)) +
            Complex.exp ((β : ℂ) / 2)) := by ring
    rw [hsplit, hadd, Complex.I_mul_I]
    linear_combination -(Ph * (m₀ : ℂ) * Complex.I) * hexpPos

/-- Plane-wave spinor winding relation
$f_\beta(x + L, t) = P(\beta) f_{\beta - p}(x, t)$ with $p = \kappa L$. -/
theorem planeWaveSpinor_winding (m₀ κ L β x t : ℝ) (c : SpinorComp) :
    planeWaveSpinor m₀ κ β (x + L) t c =
      windingPhaseP m₀ κ L β * planeWaveSpinor m₀ κ (β - rapidityStep κ L) x t c := by
  rw [planeWaveSpinor_def, planeWaveSpinor_def, hatSpinor_winding_step', rapidityStep_def,
    planeWavePhase_sub_step, mul_inv, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_inv_cancel₀ (windingPhaseP_ne_zero m₀ κ L β), one_mul]

/-- Static limit of the one-particle winding phase
$P(\beta) \to e^{\mathrm{i} m_* L \sinh\beta}$ as $\kappa \to 0$. -/
theorem tendsto_windingPhaseP_zero (m₀ L β : ℝ) :
    Filter.Tendsto (fun κ ↦ windingPhaseP m₀ κ L β)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β : ℂ)))) := by
  have hsinh : HasDerivAt (fun κ : ℝ ↦ Real.sinh (κ * L / 2)) (L / 2) 0 := by
    have hlin : HasDerivAt (fun κ : ℝ ↦ κ * L / 2) (L / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const L).div_const 2
    convert hlin.sinh using 1
    simp
  have hslope : Filter.Tendsto (fun κ : ℝ ↦ κ⁻¹ * (Real.sinh (κ * L / 2) - 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (L / 2)) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hsinh)
  have hslopeC : Filter.Tendsto (fun κ : ℝ ↦ ((κ⁻¹ * Real.sinh (κ * L / 2) : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((L / 2 : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, sub_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hslope
  have hshift : Filter.Tendsto (fun κ : ℝ ↦ (Real.sinh (β - κ * L / 2) : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.sinh β : ℂ)) := by
    have hcont : Continuous (fun κ : ℝ ↦ (Real.sinh (β - κ * L / 2) : ℂ)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have harg : Filter.Tendsto
      (fun κ : ℝ ↦ 2 * Complex.I * (m₀ : ℂ) / (κ : ℂ) *
        (Real.sinh (κ * L / 2) : ℂ) * (Real.sinh (β - κ * L / 2) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β : ℂ))) := by
    have hmul := (hslopeC.const_mul (2 * Complex.I * (m₀ : ℂ))).mul hshift
    have hlim : 2 * Complex.I * (m₀ : ℂ) * ((L / 2 : ℝ) : ℂ) * (Real.sinh β : ℂ) =
        Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β : ℂ) := by
      push_cast; ring
    rw [hlim] at hmul
    refine hmul.congr fun κ ↦ ?_
    push_cast; ring
  exact (Complex.continuous_exp.continuousAt.tendsto.comp harg).congr fun κ ↦
    (windingPhaseP_def m₀ κ L β).symm

/-- Reference amplitude $A^{(f)}(\beta_1, \beta_2) = a(\beta_1) a(\beta_2) A(\beta_1, \beta_2)$
in the plane-wave normalization. -/
noncomputable def planeWaveAmp2 (m₀ κ β₁ β₂ : ℝ) (A : ℝ → ℝ → ℂ) : ℂ :=
  planeWavePhase m₀ κ β₁ * planeWavePhase m₀ κ β₂ * A β₁ β₂

theorem planeWaveAmp2_def (m₀ κ β₁ β₂ : ℝ) (A : ℝ → ℝ → ℂ) :
    planeWaveAmp2 m₀ κ β₁ β₂ A =
      planeWavePhase m₀ κ β₁ * planeWavePhase m₀ κ β₂ * A β₁ β₂ := by rfl

/-- First plane-wave transport equation
$A^{(f)}(\beta_1 - p, \beta_2) =
P(\beta_1) S_\mu(\beta_1 - \beta_2) A^{(f)}(\beta_1, \beta_2)$. -/
theorem planeWaveAmp2_transport_fst {m₀ κ L μ β₁ β₂ : ℝ} {A : ℝ → ℝ → ℂ}
    (h1 : A (β₁ - rapidityStep κ L) β₂ = twoTransportK1 μ β₁ β₂ * A β₁ β₂) :
    planeWaveAmp2 m₀ κ (β₁ - rapidityStep κ L) β₂ A =
      windingPhaseP m₀ κ L β₁ * twoTransportK1 μ β₁ β₂ *
        planeWaveAmp2 m₀ κ β₁ β₂ A := by
  rw [planeWaveAmp2_def, planeWaveAmp2_def, h1, rapidityStep_def, planeWavePhase_sub_step]
  ring

/-- Second plane-wave transport equation
$A^{(f)}(\beta_1, \beta_2 - p) = P(\beta_2) S_\mu(\beta_1 - (\beta_2 - p))^{-1}
A^{(f)}(\beta_1, \beta_2)$. -/
theorem planeWaveAmp2_transport_snd {m₀ κ L μ β₁ β₂ : ℝ} {A : ℝ → ℝ → ℂ}
    (h2 : A β₁ (β₂ - rapidityStep κ L) =
      twoTransportK2 μ (rapidityStep κ L) β₁ β₂ * A β₁ β₂) :
    planeWaveAmp2 m₀ κ β₁ (β₂ - rapidityStep κ L) A =
      windingPhaseP m₀ κ L β₂ * twoTransportK2 μ (rapidityStep κ L) β₁ β₂ *
        planeWaveAmp2 m₀ κ β₁ β₂ A := by
  rw [planeWaveAmp2_def, planeWaveAmp2_def, h2, rapidityStep_def, planeWavePhase_sub_step]
  ring

/-- Combined plane-wave finite-step transport relations (`planeWaveAmp2`). -/
theorem planeWaveAmp2_transport {m₀ κ L μ β₁ β₂ : ℝ} {A : ℝ → ℝ → ℂ}
    (h1 : A (β₁ - rapidityStep κ L) β₂ = twoTransportK1 μ β₁ β₂ * A β₁ β₂)
    (h2 : A β₁ (β₂ - rapidityStep κ L) =
      twoTransportK2 μ (rapidityStep κ L) β₁ β₂ * A β₁ β₂) :
    planeWaveAmp2 m₀ κ (β₁ - rapidityStep κ L) β₂ A =
        windingPhaseP m₀ κ L β₁ * twoTransportK1 μ β₁ β₂ *
          planeWaveAmp2 m₀ κ β₁ β₂ A ∧
      planeWaveAmp2 m₀ κ β₁ (β₂ - rapidityStep κ L) A =
        windingPhaseP m₀ κ L β₂ * twoTransportK2 μ (rapidityStep κ L) β₁ β₂ *
          planeWaveAmp2 m₀ κ β₁ β₂ A :=
  ⟨planeWaveAmp2_transport_fst h1, planeWaveAmp2_transport_snd h2⟩

private lemma tendsto_scalarSMatrix_shift_zero {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (θ L : ℝ) :
    Filter.Tendsto (fun κ : ℝ ↦ scalarSMatrix μ ((θ - rapidityStep κ L : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (scalarSMatrix μ (θ : ℂ))) := by
  have hcontNum : Continuous
      (fun κ : ℝ ↦ Complex.sinh (((θ - rapidityStep κ L : ℝ) : ℂ) / 2 -
        Complex.I * (μ : ℂ))) := by simp only [rapidityStep_def]; fun_prop
  have hcontDen : Continuous
      (fun κ : ℝ ↦ Complex.sinh (((θ - rapidityStep κ L : ℝ) : ℂ) / 2 +
        Complex.I * (μ : ℂ))) := by simp only [rapidityStep_def]; fun_prop
  have hden0 : Complex.sinh (((θ - rapidityStep 0 L : ℝ) : ℂ) / 2 +
      Complex.I * (μ : ℂ)) ≠ 0 := by
    simpa [rapidityStep_zero_left] using scalarSMatrix_denom_ne_zero_real hμ₀ hμπ θ
  have hdiv : ContinuousAt
      (fun κ : ℝ ↦ -(Complex.sinh (((θ - rapidityStep κ L : ℝ) : ℂ) / 2 -
          Complex.I * (μ : ℂ)) /
        Complex.sinh (((θ - rapidityStep κ L : ℝ) : ℂ) / 2 +
          Complex.I * (μ : ℂ)))) 0 :=
    (hcontNum.continuousAt.div hcontDen.continuousAt hden0).neg
  have htend := hdiv.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  simp only [rapidityStep_zero_left, sub_zero, ← scalarSMatrix_def] at htend
  exact htend

/-- $\kappa \to 0$ limit of the first two-particle plane-wave transport factor:
$P(\beta_1) \mathcal{K}_1(\beta_1, \beta_2) \to
e^{\mathrm{i} m_* L \sinh\beta_1} S_\mu(\beta_1 - \beta_2)$. -/
theorem tendsto_twoTransport_planeWave_fst (m₀ L μ β₁ β₂ : ℝ) :
    Filter.Tendsto
      (fun κ ↦ windingPhaseP m₀ κ L β₁ * twoTransportK1 μ β₁ β₂)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β₁ : ℂ)) *
        scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ))) := by
  simpa [twoTransportK1_def] using (tendsto_windingPhaseP_zero m₀ L β₁).mul tendsto_const_nhds

/-- $\kappa \to 0$ limit of the second two-particle plane-wave transport factor:
$P(\beta_2) \mathcal{K}_2(\beta_1, \beta_2) \to
e^{\mathrm{i} m_* L \sinh\beta_2} S_\mu(\beta_1 - \beta_2)^{-1}$ for $0 < \mu < \pi$. -/
theorem tendsto_twoTransport_planeWave_snd {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (m₀ L β₁ β₂ : ℝ) :
    Filter.Tendsto
      (fun κ ↦ windingPhaseP m₀ κ L β₂ * twoTransportK2 μ (rapidityStep κ L) β₁ β₂)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β₂ : ℂ)) *
        (scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ))⁻¹)) := by
  have hS : Filter.Tendsto
      (fun κ : ℝ ↦ scalarSMatrix μ ((β₁ - (β₂ - rapidityStep κ L) : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ))) := by
    refine (tendsto_scalarSMatrix_shift_zero hμ₀ hμπ (β₁ - β₂) (-L)).congr fun κ ↦ ?_
    have harg : (β₁ - (β₂ - rapidityStep κ L) : ℝ) = (β₁ - β₂) - rapidityStep κ (-L) := by
      rw [rapidityStep_def, rapidityStep_def]; ring
    rw [harg]
  have hSinv := hS.inv₀ (scalarSMatrix_ne_zero_real hμ₀ hμπ (β₁ - β₂))
  simpa [twoTransportK2_def] using (tendsto_windingPhaseP_zero m₀ L β₂).mul hSinv

/-- Two-particle static Bethe equations equivalence: setting the $\kappa \to 0$ limit
transport factors to $1$ yields $S_\mu(\beta_1 - \beta_2) e^{\mathrm{i} m_* L \sinh\beta_1} = 1$
and $e^{\mathrm{i} m_* L \sinh\beta_2} = S_\mu(\beta_1 - \beta_2)$. -/
theorem staticBetheTwo_iff {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (m₀ L β₁ β₂ : ℝ) :
    (Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β₁ : ℂ)) *
        scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ) = 1 ∧
      Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β₂ : ℂ)) *
        (scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ))⁻¹ = 1) ↔
      (scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β₁ : ℂ)) = 1 ∧
        Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh β₂ : ℂ)) =
          scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ)) := by
  have hS := scalarSMatrix_ne_zero_real hμ₀ hμπ (β₁ - β₂)
  rw [mul_comm (Complex.exp _), mul_inv_eq_one₀ hS]

private lemma filter_lt_union_gt_eq_erase {N : ℕ} (j : Fin N) :
    Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) = Finset.univ.erase j := by
  ext k
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro (hk | hk)
    · exact ⟨hk.ne, trivial⟩
    · exact ⟨hk.ne', trivial⟩
  · rintro ⟨hne, _⟩
    exact lt_or_gt_of_ne hne

/-- $\kappa \to 0$ convergence of the $N$-particle plane-wave periodic transport factor
$P(\beta_j) \mathcal{K}_j(\boldsymbol\beta)$ to the static Bethe product. -/
theorem tendsto_nParticleTransport_planeWave_zero {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (m₀ L : ℝ) (β : Fin N → ℝ) (j : Fin N) :
    Filter.Tendsto
      (fun κ ↦ windingPhaseP m₀ κ L (β j) *
        (∏ k ∈ Finset.univ.filter (· < j),
          scalarSMatrix μ ((β j - β k - rapidityStep κ L : ℝ) : ℂ)) *
        (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh (β j) : ℂ)) *
        ∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β j - β k : ℝ) : ℂ))) := by
  have hP := tendsto_windingPhaseP_zero m₀ L (β j)
  have hlt : Filter.Tendsto
      (fun κ : ℝ ↦ ∏ k ∈ Finset.univ.filter (· < j),
        scalarSMatrix μ ((β j - β k - rapidityStep κ L : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∏ k ∈ Finset.univ.filter (· < j), scalarSMatrix μ ((β j - β k : ℝ) : ℂ))) := by
    refine tendsto_finsetProd _ fun k _ ↦ ?_
    simpa [sub_sub] using tendsto_scalarSMatrix_shift_zero hμ₀ hμπ (β j - β k) L
  have hgt : Filter.Tendsto
      (fun _ : ℝ ↦ ∏ k ∈ Finset.univ.filter (j < ·),
        scalarSMatrix μ ((β j - β k : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ))) :=
    tendsto_const_nhds
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact lt_asymm hk1 hk2
  have hprod :
      (∏ k ∈ Finset.univ.filter (· < j), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) *
        (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) =
      ∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β j - β k : ℝ) : ℂ) := by
    rw [← Finset.prod_union hdisj, filter_lt_union_gt_eq_erase]
  have hmul := (hP.mul hlt).mul hgt
  rw [mul_assoc, hprod] at hmul
  exact hmul

/-- $N$-particle static Bethe equations equivalence for $0 < \mu < \pi$:
$e^{\mathrm{i} m_* L \sinh\beta_j} \prod_{k \ne j} S_\mu(\beta_j - \beta_k) = 1$
if and only if
$e^{\mathrm{i} m_* L \sinh\beta_j} = \prod_{k \ne j} S_\mu(\beta_j - \beta_k)^{-1}$. -/
theorem staticBetheEquations_iff {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (m₀ L : ℝ) (β : Fin N → ℝ) (j : Fin N) :
    Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh (β j) : ℂ)) *
        (∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) = 1 ↔
      Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh (β j) : ℂ)) =
        ∏ k ∈ Finset.univ.erase j, (scalarSMatrix μ ((β j - β k : ℝ) : ℂ))⁻¹ := by
  have hne : (∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ scalarSMatrix_ne_zero_real hμ₀ hμπ (β j - β k)
  rw [Finset.prod_inv_distrib, mul_eq_one_iff_eq_inv₀ hne]

/-- Unitarity form of the $N$-particle static Bethe equations:
$e^{\mathrm{i} m_* L \sinh\beta_j} = \prod_{k \ne j} S_\mu(\beta_k - \beta_j)$ for
$0 < \mu < \pi$. -/
theorem staticBetheEquations_iff_unitarity {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (m₀ L : ℝ) (β : Fin N → ℝ) (j : Fin N) :
    Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh (β j) : ℂ)) *
        (∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) = 1 ↔
      Complex.exp (Complex.I * (m₀ : ℂ) * (L : ℂ) * (Real.sinh (β j) : ℂ)) =
        ∏ k ∈ Finset.univ.erase j, scalarSMatrix μ ((β k - β j : ℝ) : ℂ) := by
  rw [staticBetheEquations_iff hμ₀ hμπ]
  refine iff_of_eq (congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_))
  rw [scalarSMatrix_inv_real hμ₀ hμπ (β j - β k)]
  have hneg : -((β j - β k : ℝ) : ℂ) = ((β k - β j : ℝ) : ℂ) := by push_cast; ring
  rw [hneg]

end Papers.arxiv_2610_29998
