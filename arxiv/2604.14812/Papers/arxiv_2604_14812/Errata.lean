module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.HarmonicOscillator

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Discrepancy Counterexample for `arXiv:2604.14812v2`

This module commits an explicit standard-Lean-axioms counterexample witnessing the remaining
statement discrepancy in del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`,
`TDLPT-revised_v2.tex`), alongside the repaired exact wave function established in
`Papers.«arxiv-2604.14812».HarmonicOscillator`.

## Main declarations

* `Papers.«arxiv-2604.14812».errata_harmonic_prose_lambda_exponent_counterexample`: witnesses that
  `exp(Φ₀ + λ Φ₁ + λ Φ₂)` fails the driven harmonic oscillator TDSE at `x = 0, t = π` for
  every `λ ∉ {0, 1}`, whereas `exp(Φ₀ + λ Φ₁ + λ² Φ₂)` solves it identically.

## Formalization notes

* `TDLPT-revised_v2.tex:741`: writes `exp(Φ₀ + λ Φ₁ + λ Φ₂)` in prose instead of
  `exp(Φ₀ + λ Φ₁ + λ² Φ₂)` (which appears correctly at `TDLPT-revised_v2.tex:743`).
-/

public section

namespace Papers.arxiv_2604_14812

open scoped Interval

private lemma hoTimeInt_one_eq (t : ℝ) :
    ∫ s in (0 : ℝ)..t, ((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) =
      -Complex.I * (1 - Complex.exp (-Complex.I * (t : ℂ))) := by
  let F : ℝ → ℂ := fun s ↦ -Complex.I * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -Complex.I * ((t - u : ℝ) : ℂ)) Complex.I s := by
      have heq : (fun u : ℝ ↦ -Complex.I * ((t - u : ℝ) : ℂ)) =
          fun u : ℝ ↦ -Complex.I * (t : ℂ) + Complex.I * (u : ℂ) := by
        funext u
        push_cast
        ring
      rw [heq]
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).const_add
        (-Complex.I * (t : ℂ))
    have hd := (hlin.cexp).const_mul (-Complex.I)
    refine hd.congr_deriv ?_
    have hi2 : -Complex.I * Complex.I = (1 : ℂ) := by
      calc -Complex.I * Complex.I = -(Complex.I ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq]; ring
    calc
      -Complex.I * (Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) * Complex.I)
        = (-Complex.I * Complex.I) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) := by ring
      _ = ((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) := by
          rw [hi2, Complex.ofReal_one]
  have hcont :
      Continuous (fun s : ℝ ↦ ((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 t)]
  dsimp only [F]
  simp only [sub_self, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- Counterexample showing that the literal prose formula `exp(Φ₀ + λ Φ₁ + λ Φ₂)` fails the
driven harmonic oscillator TDSE at `x = 0, t = π` for every `λ ∉ {0, 1}` (since `Q₂(π) = -2`),
whereas the `λ² Φ₂` wave function `hoExactWavefun` satisfies the TDSE identically. -/
theorem errata_harmonic_prose_lambda_exponent_counterexample :
    let g : ℝ → ℝ := fun _ ↦ 1
    let ψProse : ℝ → ℝ → ℝ → ℂ := fun lam x t ↦
      Complex.exp (hoPhi0 x t + (lam : ℂ) * hoPhi1 g x t + (lam : ℂ) * hoPhi2 g t)
    (∫ s in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * ((Real.pi - s : ℝ) : ℂ)) =
      -2 * Complex.I) ∧
    hoQ2 g Real.pi = -2 ∧
    (∀ lam : ℝ, lam ≠ 0 → lam ≠ 1 →
      Complex.I * deriv (fun s ↦ ψProse lam 0 s) Real.pi ≠
        -(1 / 2 : ℂ) * deriv (deriv (fun y ↦ ψProse lam y Real.pi)) 0 +
          (((1 / 2 : ℝ) * (0 : ℝ) ^ 2 + lam * 0 * g Real.pi : ℝ) : ℂ) *
            ψProse lam 0 Real.pi) ∧
    (∀ lam x t : ℝ,
      Complex.I * deriv (fun s ↦ hoExactWavefun g lam x s) t =
        -(1 / 2 : ℂ) * deriv (deriv (fun y ↦ hoExactWavefun g lam y t)) x +
          (((1 / 2 : ℝ) * x ^ 2 + lam * x * g t : ℝ) : ℂ) *
            hoExactWavefun g lam x t) := by
  intro g ψProse
  have hexp_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hint_pi :
      ∫ s in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * ((Real.pi - s : ℝ) : ℂ)) =
        -2 * Complex.I := by
    have h0 := hoTimeInt_one_eq Real.pi
    simp only [Complex.ofReal_one, one_mul] at h0
    rw [h0, hexp_pi]
    ring
  have hQ2_pi : hoQ2 g Real.pi = -2 := by
    rw [hoQ2_def]
    have h1 : (∫ s in (0 : ℝ)..Real.pi,
        (g s : ℂ) * Complex.exp (-Complex.I * ((Real.pi - s : ℝ) : ℂ))) = -2 * Complex.I := by
      simpa [g] using hint_pi
    rw [h1]
    calc
      (1 / 2 : ℂ) * (-2 * Complex.I) ^ 2 = (1 / 2 : ℂ) * (4 * Complex.I ^ 2) := by ring
      _ = -2 := by rw [Complex.I_sq]; ring
  have hQ2_eq : ∀ s : ℝ, hoQ2 g s =
      (1 / 2 : ℂ) * (-Complex.I * (1 - Complex.exp (-Complex.I * (s : ℂ)))) ^ 2 := by
    intro s
    rw [hoQ2_def]
    simp only [g, hoTimeInt_one_eq]
  have hQ2_cont : Continuous (hoQ2 g) := by
    rw [show hoQ2 g = fun s : ℝ ↦
        (1 / 2 : ℂ) * (-Complex.I * (1 - Complex.exp (-Complex.I * (s : ℂ)))) ^ 2 from
      funext hQ2_eq]
    fun_prop
  have hPhi2_deriv : HasDerivAt (hoPhi2 g) (-Complex.I * hoQ2 g Real.pi) Real.pi := by
    have hI : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, hoQ2 g s) (hoQ2 g Real.pi) Real.pi :=
      intervalIntegral.integral_hasDerivAt_right (hQ2_cont.intervalIntegrable 0 Real.pi)
        (hQ2_cont.stronglyMeasurableAtFilter _ _) hQ2_cont.continuousAt
    have hfun : hoPhi2 g = fun r ↦ -Complex.I * ∫ s in (0 : ℝ)..r, hoQ2 g s :=
      funext (hoPhi2_def g)
    rw [hfun]
    exact hI.const_mul (-Complex.I)
  refine ⟨hint_pi, hQ2_pi, ?_, ?_⟩
  · intro lam hlam0 hlam1
    have hPhi1_zero : ∀ s : ℝ, hoPhi1 g 0 s = 0 := fun s ↦ by
      rw [hoPhi1_def]
      simp
    have htime_deriv :
        HasDerivAt (fun s : ℝ ↦ ψProse lam 0 s)
          (ψProse lam 0 Real.pi *
            (-Complex.I * (1 / 2 : ℂ) + (lam : ℂ) * (-Complex.I * hoQ2 g Real.pi))) Real.pi := by
      have ht0 : HasDerivAt (fun s : ℝ ↦ hoPhi0 0 s) (-Complex.I * (1 / 2 : ℂ)) Real.pi := by
        have heq : (fun s : ℝ ↦ hoPhi0 0 s) =
            fun s : ℝ ↦ -(hoPhi0Fun 0 : ℂ) + (-Complex.I * (1 / 2 : ℂ)) * (s : ℂ) := by
          funext s
          rw [hoPhi0_def]
          ring
        rw [heq]
        simpa using (((hasDerivAt_id Real.pi).ofReal_comp).const_mul
          (-Complex.I * (1 / 2 : ℂ))).const_add (-(hoPhi0Fun 0 : ℂ))
      have hphase :
          HasDerivAt (fun s : ℝ ↦ hoPhi0 0 s + (lam : ℂ) * hoPhi1 g 0 s + (lam : ℂ) * hoPhi2 g s)
            (-Complex.I * (1 / 2 : ℂ) + (lam : ℂ) * (-Complex.I * hoQ2 g Real.pi)) Real.pi := by
        have hfun :
            (fun s : ℝ ↦ hoPhi0 0 s + (lam : ℂ) * hoPhi1 g 0 s + (lam : ℂ) * hoPhi2 g s) =
              fun s : ℝ ↦ hoPhi0 0 s + (lam : ℂ) * hoPhi2 g s := by
          funext s
          rw [hPhi1_zero s, mul_zero, add_zero]
        rw [hfun]
        exact ht0.add (hPhi2_deriv.const_mul (lam : ℂ))
      exact hphase.cexp
    have hLHS :
        Complex.I * deriv (fun s ↦ ψProse lam 0 s) Real.pi =
          ((1 / 2 : ℂ) + (lam : ℂ) * (-2 : ℂ)) * ψProse lam 0 Real.pi := by
      rw [htime_deriv.deriv, hQ2_pi]
      ring_nf
      simp only [Complex.I_sq]
      ring
    let A : ℂ := -Complex.I * (-2 * Complex.I)
    let C : ℂ := -(Real.log Real.pi / 4 : ℂ) - Complex.I * (1 / 2 : ℂ) * (Real.pi : ℂ) +
      (lam : ℂ) * hoPhi2 g Real.pi
    let φx : ℝ → ℂ := fun y ↦ -((y : ℂ) ^ 2 / 2) + (lam : ℂ) * A * (y : ℂ) + C
    have hJpi :
        (∫ s in (0 : ℝ)..Real.pi,
            (g s : ℂ) * Complex.exp (-Complex.I * ((Real.pi - s : ℝ) : ℂ))) =
          -2 * Complex.I := by
      simpa [g] using hint_pi
    have hφx_eq : ∀ y : ℝ,
        hoPhi0 y Real.pi + (lam : ℂ) * hoPhi1 g y Real.pi + (lam : ℂ) * hoPhi2 g Real.pi =
          φx y := by
      intro y
      simp only [φx, hoPhi0_def, hoPhi0Fun_def, hoPhi1_def, hJpi, A, C]
      push_cast
      ring
    have hwave_x : (fun y : ℝ ↦ ψProse lam y Real.pi) = fun y ↦ Complex.exp (φx y) :=
      funext fun y ↦ by dsimp only [ψProse]; rw [hφx_eq y]
    have hdφx : ∀ y : ℝ, HasDerivAt φx (-(y : ℂ) + (lam : ℂ) * A) y := by
      intro y
      have hy : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      have hy2 : HasDerivAt (fun z : ℝ ↦ -((z : ℂ) ^ 2 / 2)) (-(y : ℂ)) y := by
        convert ((hy.pow 2).div_const 2).neg using 1
        ring
      have hy1 : HasDerivAt (fun z : ℝ ↦ (lam : ℂ) * A * (z : ℂ)) ((lam : ℂ) * A) y := by
        simpa using hy.const_mul ((lam : ℂ) * A)
      exact (hy2.add hy1).add_const C
    have hdψx_fun :
        deriv (fun y : ℝ ↦ ψProse lam y Real.pi) =
          fun y : ℝ ↦ (-(y : ℂ) + (lam : ℂ) * A) * Complex.exp (φx y) := by
      funext y
      rw [hwave_x, (hdφx y).cexp.deriv, mul_comm]
    have hd2ψx :
        HasDerivAt (deriv (fun y : ℝ ↦ ψProse lam y Real.pi))
          ((-1 : ℂ) * Complex.exp (φx 0) +
            (-(0 : ℂ) + (lam : ℂ) * A) *
              (Complex.exp (φx 0) * (-(0 : ℂ) + (lam : ℂ) * A))) 0 := by
      rw [hdψx_fun]
      have hfactor : HasDerivAt (fun y : ℝ ↦ -(y : ℂ) + (lam : ℂ) * A) (-1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).neg.add_const ((lam : ℂ) * A)
      exact hfactor.mul (hdφx 0).cexp
    have hψ_eq : Complex.exp (φx 0) = ψProse lam 0 Real.pi := by
      dsimp only [ψProse]
      rw [hφx_eq 0]
    have hA_sq : A ^ 2 = 4 := by
      dsimp only [A]
      calc (-Complex.I * (-2 * Complex.I)) ^ 2 = 4 * (Complex.I ^ 2) ^ 2 := by ring
        _ = 4 := by rw [Complex.I_sq]; ring
    have hRHS :
        -(1 / 2 : ℂ) * deriv (deriv (fun y ↦ ψProse lam y Real.pi)) 0 +
            (((1 / 2 : ℝ) * (0 : ℝ) ^ 2 + lam * 0 * g Real.pi : ℝ) : ℂ) *
              ψProse lam 0 Real.pi =
          ((1 / 2 : ℂ) + (lam : ℂ) ^ 2 * (-2 : ℂ)) * ψProse lam 0 Real.pi := by
      rw [hd2ψx.deriv, hψ_eq]
      have hpot : (((1 / 2 : ℝ) * (0 : ℝ) ^ 2 + lam * 0 * g Real.pi : ℝ) : ℂ) = 0 := by
        push_cast
        ring
      rw [hpot, zero_mul, add_zero]
      calc
        -(1 / 2 : ℂ) *
            ((-1 : ℂ) * ψProse lam 0 Real.pi +
              (-(0 : ℂ) + (lam : ℂ) * A) * (ψProse lam 0 Real.pi * (-(0 : ℂ) + (lam : ℂ) * A)))
          = ((1 / 2 : ℂ) - (1 / 2 : ℂ) * (lam : ℂ) ^ 2 * A ^ 2) * ψProse lam 0 Real.pi := by ring
        _ = ((1 / 2 : ℂ) + (lam : ℂ) ^ 2 * (-2 : ℂ)) * ψProse lam 0 Real.pi := by
            rw [hA_sq]; ring
    intro heq
    rw [hLHS, hRHS] at heq
    have hdiff : ((lam : ℂ) - (lam : ℂ) ^ 2) * (-2 : ℂ) * ψProse lam 0 Real.pi = 0 := by
      linear_combination heq
    have hψ_ne : ψProse lam 0 Real.pi ≠ 0 := Complex.exp_ne_zero _
    have hfac : (lam : ℂ) - (lam : ℂ) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hdiff with h1 | hψ0
      · rcases mul_eq_zero.mp h1 with hlam | h2
        · exact hlam
        · exfalso; norm_num at h2
      · exact False.elim (hψ_ne hψ0)
    have hreal_fac : lam * (1 - lam) = 0 := by
      have hsub : ((lam * (1 - lam) : ℝ) : ℂ) = 0 := by
        push_cast
        linear_combination hfac
      exact Complex.ofReal_eq_zero.mp hsub
    rcases mul_eq_zero.mp hreal_fac with rfl | h1
    · exact hlam0 rfl
    · exact hlam1 (by linarith)
  · intro lam x t
    exact hoExactWavefun_tdse g continuous_const lam x t

end Papers.arxiv_2604_14812
