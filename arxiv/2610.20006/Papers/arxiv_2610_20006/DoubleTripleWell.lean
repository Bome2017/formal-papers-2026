module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.ConnectedCoeff
public import Papers.arxiv_2610_20006.PathIntegralQZI
public import Papers.arxiv_2610_20006.WeberStokes
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
public import TauCeti.Analysis.Contour.Residue.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Double-Well and Triple-Well Exact-WKB / QZI Matching

Formalizes Sections 8.1--8.2 and Appendices B.3--B.4 and C of Behtash and Kamata
(`arXiv:2610.20006v1`): symmetric quartic double-well instanton profile and action, double-zero
splitting $\Delta_n$, digamma common shift, all-grade Mellin--Barnes residue matching, two-level
$\cosh$ expansion, and Appendix B.4 bion substitution; and symmetric triple-well potential,
exact off-shell match with $\mathcal N_4 = \mathcal N_2^2$, four-term Picard--Lefschetz
intertwining, symmetric lateral difference, and outer-well doublet splitting $\Delta_{\mathrm{out}}$
via the $\epsilon = 1/2$ double-pole residue and effective $2 \times 2$ Hamiltonian trace.
Key results include `Gamma_neg_one_half_sq`, `dw_mellinResidue_eq_commonGenerator_deriv`,
`dw_mellinResidue_one`, `twOffshellMatch`, `tw_connectedIntervalCoeff_minus_fourTerms`,
`twSpectralCoeff_residue_one_half`, and `twOuterSplitting_of_coupling_sq`.

## Source correspondence

`arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
Sections 8.1--8.2 (`subsec:doubleWell`--`subsec:tripleWell`,
Eqs. `eq:dwExamplePotential`--`eq:twFourTermsExample`), Appendices B.3--B.4 (`app:tail`,
`app:dwExample`, Eqs. `eq:appBionIntegral`), and Appendix C (`app:twNumerics`, Eq.
`eq:twOuterSplitting`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Filter MeasureTheory Set
open scoped Complex TensorProduct Topology

/-! ### Part 1: Symmetric Quartic Double Well (Sec. 8.1, App. B.3--B.4) -/

section DoubleWellPotential

/-- Symmetric quartic double-well potential $V(x) = \tfrac{1}{2} x^2 (1 - x)^2$
(`eq:dwExamplePotential`). -/
noncomputable def dwPotential (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2 * (1 - x) ^ 2

theorem dwPotential_def (x : ℝ) : dwPotential x = (1 / 2 : ℝ) * x ^ 2 * (1 - x) ^ 2 := rfl

/-- First derivative $V'(x) = x(1 - x)(1 - 2x)$ of the double-well potential. -/
theorem hasDerivAt_dwPotential (x : ℝ) : HasDerivAt dwPotential (x * (1 - x) * (1 - 2 * x)) x :=
  (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul
    ((hasDerivAt_pow 2 (1 - x)).comp x ((hasDerivAt_id x).const_sub 1))).congr_deriv
    (by dsimp only [Function.comp_def]; ring)

private theorem hasDerivAt_deriv_dwPotential (x : ℝ) :
    HasDerivAt (deriv dwPotential) (1 - 6 * x + 6 * x ^ 2) x := by
  rw [show deriv dwPotential = fun t : ℝ ↦ t - 3 * t ^ 2 + 2 * t ^ 3 from
    funext fun t ↦ by rw [(hasDerivAt_dwPotential t).deriv]; ring]
  exact (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 3)).add
    ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv (by ring)

/-- The double-well potential vanishes at $x = 0, 1$ with unit harmonic frequency $\omega = 1$
(`eq:dwExamplePotential`). -/
theorem dwPotential_minima :
    dwPotential 0 = 0 ∧ dwPotential 1 = 0 ∧
      deriv dwPotential 0 = 0 ∧ deriv dwPotential 1 = 0 ∧
      deriv (deriv dwPotential) 0 = 1 ∧ deriv (deriv dwPotential) 1 = 1 := by
  refine ⟨by norm_num [dwPotential_def], by norm_num [dwPotential_def], ?_, ?_, ?_, ?_⟩ <;>
    simp [(hasDerivAt_dwPotential _).deriv, (hasDerivAt_deriv_dwPotential _).deriv]

/-- Double-well instanton profile $q(t) = (1 + e^{-t})^{-1}$. -/
noncomputable def dwInstanton (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

theorem dwInstanton_def (t : ℝ) : dwInstanton t = (1 + Real.exp (-t))⁻¹ := rfl

/-- First-order Bogomolny equation $\dot q = q(1 - q)$ for the double-well instanton. -/
theorem hasDerivAt_dwInstanton (t : ℝ) :
    HasDerivAt dwInstanton (dwInstanton t * (1 - dwInstanton t)) t := by
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t :=
    (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add 1).congr_deriv (by ring)
  exact (hexp.inv hpos.ne').congr_deriv (by rw [dwInstanton_def]; field_simp [hpos.ne']; ring)

/-- Energy conservation $\tfrac{1}{2}\dot q(t)^2 = V(q(t))$ along the double-well instanton. -/
theorem dwInstanton_bogomolny (t : ℝ) :
    (1 / 2 : ℝ) * (deriv dwInstanton t) ^ 2 = dwPotential (dwInstanton t) := by
  rw [(hasDerivAt_dwInstanton t).deriv, dwPotential_def]; ring

/-- Coordinate-space instanton action $\int_0^1 q(1 - q)\,dq = \tfrac{1}{6}$
(`eq:dwExamplePotential`). -/
theorem dwInstanton_action_eq : (∫ x in (0 : ℝ)..1, x * (1 - x)) = 1 / 6 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 3)
      (x * (1 - x)) x := fun x _ ↦
    (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

/-- Full Euclidean time-integral instanton action
$\int_{-\infty}^{\infty} \dot q(t)^2\,dt = \tfrac{1}{6}$ (`eq:dwExamplePotential`). -/
theorem dwInstanton_action_integral : (∫ t : ℝ, (deriv dwInstanton t) ^ 2) = 1 / 6 := by
  let F : ℝ → ℝ := fun t ↦ dwInstanton t ^ 2 / 2 - dwInstanton t ^ 3 / 3
  have hF : ∀ t : ℝ, HasDerivAt F ((deriv dwInstanton t) ^ 2) t := fun t ↦ by
    have hq := hasDerivAt_dwInstanton t; rw [hq.deriv]
    exact (((hq.pow 2).div_const 2).sub ((hq.pow 3).div_const 3)).congr_deriv (by ring)
  have hq_top : Tendsto dwInstanton atTop (𝓝 1) := by
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa [show dwInstanton = fun t ↦ (1 + Real.exp (-t))⁻¹ from funext dwInstanton_def] using
      hadd.inv₀ (by norm_num)
  have hF_top : Tendsto F atTop (𝓝 (1 / 6 : ℝ)) := by
    convert ((hq_top.pow 2).div_const 2).sub ((hq_top.pow 3).div_const 3) using 1; norm_num
  have hIoi_int := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun t _ ↦ hF t)
    (fun t _ ↦ sq_nonneg _) hF_top
  have hIoi_val : (∫ t in Ioi (0 : ℝ), (deriv dwInstanton t) ^ 2) = 1 / 12 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (fun t _ ↦ hF t)
      (fun t _ ↦ sq_nonneg _) hF_top]
    simp only [F, show dwInstanton 0 = 1 / 2 by norm_num [dwInstanton_def]]; norm_num
  have heven : ∀ t : ℝ, (deriv dwInstanton (-t)) ^ 2 = (deriv dwInstanton t) ^ 2 := fun t ↦ by
    rw [(hasDerivAt_dwInstanton (-t)).deriv, (hasDerivAt_dwInstanton t).deriv,
      show dwInstanton (-t) = 1 - dwInstanton t by
        have hp1 : 0 < 1 + Real.exp (-t) := by positivity
        have hp2 : 0 < 1 + Real.exp t := by positivity
        rw [dwInstanton_def, dwInstanton_def, neg_neg, Real.exp_neg]
        field_simp [hp1.ne', hp2.ne', (Real.exp_pos t).ne']; ring]; ring
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hset : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
  have hIic_int : IntegrableOn (fun t : ℝ ↦ (deriv dwInstanton t) ^ 2) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Ioi 0) (f := fun t : ℝ ↦ (deriv dwInstanton t) ^ 2)).mpr hIoi_int
    rw [hset] at h; exact h.congr_fun (fun t _ ↦ heven t) measurableSet_Iio
  have hIic_val : (∫ t in Iic (0 : ℝ), (deriv dwInstanton t) ^ 2) = 1 / 12 := by
    rw [integral_Iic_eq_integral_Iio,
      setIntegral_congr_fun measurableSet_Iio fun t _ ↦ (heven t).symm]
    have hpre := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ (deriv dwInstanton t) ^ 2) (Ioi 0)
    rwa [hset, hIoi_val] at hpre
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hIoi_int,
    hIic_val, hIoi_val]; norm_num

end DoubleWellPotential

section DoubleWellSplittingAndShift

/-- Leading Weber-type double-well pair determinant $D_{\mathrm{pair},\eta}(\epsilon, \hbar)$
(`eq:dwPairDetExample`). -/
noncomputable def dwPairDet (η : ℤ) (q ℏ ε : ℂ) : ℂ :=
  (Complex.Gamma (1 / 2 - ε))⁻¹ ^ 2 - (q / (2 * Real.pi)) * (2 / ℏ) ^ (2 * ε) *
    Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ε - 1))

theorem dwPairDet_def (η : ℤ) (q ℏ ε : ℂ) :
    dwPairDet η q ℏ ε = (Complex.Gamma (1 / 2 - ε))⁻¹ ^ 2 - (q / (2 * Real.pi)) *
      (2 / ℏ) ^ (2 * ε) * Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ε - 1)) := rfl

/-- Reciprocal Gamma derivative $\frac{d}{dx}\Gamma(-n - x)^{-1}\big|_{x=0} = (-1)^{n+1} n!$. -/
theorem hasDerivAt_inv_Gamma_neg_nat_sub (n : ℕ) :
    HasDerivAt (fun x : ℂ ↦ (Complex.Gamma (-(n : ℂ) - x))⁻¹)
      ((-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ)) 0 := by
  have h0 : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      ((-1 : ℂ) ^ n * (n.factorial : ℂ)) (-(n : ℂ) - 0) := by
    simpa using Complex.hasDerivAt_inv_Gamma_neg_nat n
  exact (h0.comp 0 ((hasDerivAt_id (0 : ℂ)).const_sub (-(n : ℂ)))).congr_deriv
    (by rw [pow_succ]; ring)

/-- The double-well lateral phase equals $1$ at every perturbative level $\theta_n = n + 1/2$
(`eq:dwDoubleZeroLocal`). -/
theorem dwPhase_at_level (η : ℤ) (n : ℕ) :
    Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ((n : ℂ) + 1 / 2) - 1)) = 1 := by
  rw [show (η : ℂ) * Complex.I * Real.pi * (2 * ((n : ℂ) + 1 / 2) - 1) =
    ((η * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (η * (n : ℤ))

/-- Leading one-instanton level splitting $\Delta_n$ (`eq:dwInstantonSplittingExample`). -/
noncomputable def dwInstantonSplitting (n : ℕ) (ℏ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
    ℏ ^ (-(n : ℝ) - 1 / 2) * Real.exp (-(1 / 6) / ℏ)

theorem dwInstantonSplitting_def (n : ℕ) (ℏ : ℝ) :
    dwInstantonSplitting n ℏ = ((2 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
      ℏ ^ (-(n : ℝ) - 1 / 2) * Real.exp (-(1 / 6) / ℏ) := rfl

/-- First-order double-zero resolution matching $(\Delta_n / 2)^2$ to the $O(q)$ term of
the local pair determinant (`eq:dwDoubleZeroLocal`, `eq:dwInstantonSplittingExample`). -/
theorem dwInstantonSplitting_sq (n : ℕ) {ℏ : ℝ} (hℏ : 0 < ℏ) :
    (dwInstantonSplitting n ℏ / 2) ^ 2 =
      (Real.exp (-2 * (1 / 6) / ℏ) / (2 * Real.pi)) *
        (2 / ℏ) ^ (2 * n + 1) / (n.factorial : ℝ) ^ 2 := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [dwInstantonSplitting_def, div_pow, mul_pow, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le,
    show (Real.exp (-(1 / 6) / ℏ)) ^ 2 = Real.exp (-2 * (1 / 6) / ℏ) by
      rw [sq, ← Real.exp_add]; congr 1; ring,
    show (ℏ ^ (-(n : ℝ) - 1 / 2)) ^ 2 = (ℏ ^ (2 * n + 1))⁻¹ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℏ.le,
        show (-(n : ℝ) - 1 / 2) * (2 : ℕ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hℏ.le, Real.rpow_natCast],
    show ((2 : ℝ) ^ (n + 1)) ^ 2 = 2 * (2 : ℝ) ^ (2 * n + 1) by
      rw [← pow_mul, ← pow_succ']; congr 1; omega, div_pow]
  field_simp [Real.pi_ne_zero, hfac, hℏ.ne']

/-- Ground-state instanton splitting squared $\Delta_0^2 = 4 q / (\pi \hbar)$. -/
theorem dwInstantonSplitting_zero_sq {ℏ : ℝ} (hℏ : 0 < ℏ) :
    (dwInstantonSplitting 0 ℏ) ^ 2 = 4 * Real.exp (-2 * (1 / 6) / ℏ) / (Real.pi * ℏ) := by
  have h := dwInstantonSplitting_sq 0 hℏ
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, div_one, mul_zero, zero_add, pow_one] at h
  field_simp [Real.pi_ne_zero, hℏ.ne'] at h ⊢; linarith

/-- Reduced reciprocal Gamma quotient $h_n(x) = \Gamma(-n - x)^{-1} / x$, extended at $x = 0$ by
$(-1)^{n+1} n!$. -/
noncomputable def dwInvGammaDiv (n : ℕ) (x : ℂ) : ℂ :=
  if x = 0 then (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) else (Complex.Gamma (-(n : ℂ) - x))⁻¹ / x

theorem dwInvGammaDiv_def (n : ℕ) (x : ℂ) :
    dwInvGammaDiv n x = if x = 0 then (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ)
      else (Complex.Gamma (-(n : ℂ) - x))⁻¹ / x := rfl

/-- Right-hand $O(q)$ term of `dwPairDet` expanded around $\epsilon = n + 1/2 + x$. -/
noncomputable def dwPairDetRHS (η : ℤ) (q ℏ : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  (q / (2 * Real.pi)) * (2 / ℏ) ^ (2 * ((n : ℂ) + 1 / 2 + x)) *
    Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ((n : ℂ) + 1 / 2 + x) - 1))

theorem dwPairDetRHS_def (η : ℤ) (q ℏ : ℂ) (n : ℕ) (x : ℂ) :
    dwPairDetRHS η q ℏ n x = (q / (2 * Real.pi)) * (2 / ℏ) ^ (2 * ((n : ℂ) + 1 / 2 + x)) *
      Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ((n : ℂ) + 1 / 2 + x) - 1)) := rfl

/-- Local expansion of `dwPairDet` around $\theta_n = n + 1/2$. -/
theorem dwPairDet_at_level_shift (η : ℤ) (q ℏ : ℂ) (n : ℕ) (x : ℂ) :
    dwPairDet η q ℏ ((n : ℂ) + 1 / 2 + x) =
      (Complex.Gamma (-(n : ℂ) - x))⁻¹ ^ 2 - dwPairDetRHS η q ℏ n x := by
  rw [dwPairDet_def, dwPairDetRHS_def,
    show (1 / 2 : ℂ) - ((n : ℂ) + 1 / 2 + x) = -(n : ℂ) - x by ring]

private theorem sin_pi_neg_nat_sub (n : ℕ) (x : ℂ) :
    Complex.sin (Real.pi * (-(n : ℂ) - x)) = (-1 : ℂ) ^ (n + 1) * Complex.sin (Real.pi * x) := by
  induction n with
  | zero => rw [Nat.cast_zero, neg_zero, zero_sub, mul_neg, Complex.sin_neg]; ring
  | succ n ih =>
    rw [show (Real.pi : ℂ) * (-((n + 1 : ℕ) : ℂ) - x) =
        (Real.pi : ℂ) * (-(n : ℂ) - x) - Real.pi by push_cast; ring,
      Complex.sin_sub_pi, ih, pow_succ]; ring

private theorem hasDerivAt_sincPi_zero :
    HasDerivAt (dslope (fun z : ℂ ↦ Complex.sin (Real.pi * z) / Real.pi) 0) 0 0 := by
  let φ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.sin (Real.pi * z) / Real.pi) 0
  obtain ⟨p, hp⟩ : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin (Real.pi * z) / Real.pi) 0 := by fun_prop
  have hφ_an : AnalyticAt ℂ φ 0 := ⟨_, hp.dslope_fslope⟩
  have hφ_even : ∀ z : ℂ, φ (-z) = φ z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp
    · simp only [φ, dslope_of_ne _ (neg_ne_zero.mpr hz), dslope_of_ne _ hz, slope_def_field,
        sub_zero, mul_zero, Complex.sin_zero, zero_div, mul_neg, Complex.sin_neg]; ring
  have hφ0 : HasDerivAt φ (deriv φ 0) (-0) := by simpa using hφ_an.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun z : ℂ ↦ φ (-z)) (-deriv φ 0) 0 :=
    (hφ0.comp 0 (hasDerivAt_neg (0 : ℂ))).congr_deriv (by ring)
  rw [show (fun z : ℂ ↦ φ (-z)) = φ from funext hφ_even] at hcomp
  have h0 : deriv φ 0 = 0 := (mul_eq_zero.mp (show (2 : ℂ) * deriv φ 0 = 0 by
    linear_combination hφ_an.differentiableAt.hasDerivAt.unique hcomp)).resolve_left two_ne_zero
  simpa [h0] using hφ_an.differentiableAt.hasDerivAt

/-- First derivative of $h_n(x) = \Gamma(-n - x)^{-1}/x$ at $x = 0$:
$h_n'(0) = (-1)^{n+1} \Gamma'(n + 1)$. -/
theorem hasDerivAt_inv_Gamma_div_sub (n : ℕ) :
    HasDerivAt (dwInvGammaDiv n) ((-1 : ℂ) ^ (n + 1) * deriv Complex.Gamma ((n : ℂ) + 1)) 0 := by
  let φ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.sin (Real.pi * z) / Real.pi) 0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hφ0 : φ 0 = 1 := by
    rw [show φ 0 = deriv (fun z : ℂ ↦ Complex.sin (Real.pi * z) / Real.pi) 0 from dslope_same _ 0]
    have h1 : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) Real.pi 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
    exact ((((Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)).comp 0 h1).div_const Real.pi).congr_deriv
      (by simp [hpi])).deriv
  have hG0 : HasDerivAt Complex.Gamma (deriv Complex.Gamma ((n : ℂ) + 1)) ((n : ℂ) + 1 + 0) := by
    simpa using (Complex.differentiableAt_Gamma_nat_add_one n).hasDerivAt
  have hG_comp := (hG0.comp 0 ((hasDerivAt_id (0 : ℂ)).const_add ((n : ℂ) + 1))).congr_deriv
    (by ring)
  have hprod : HasDerivAt
      (fun x : ℂ ↦ (-1 : ℂ) ^ (n + 1) * Complex.Gamma ((n : ℂ) + 1 + x) * φ x)
      ((-1 : ℂ) ^ (n + 1) * deriv Complex.Gamma ((n : ℂ) + 1)) 0 :=
    ((hG_comp.const_mul ((-1 : ℂ) ^ (n + 1))).mul hasDerivAt_sincPi_zero).congr_deriv
      (by change _ * φ 0 + _ = _; rw [hφ0]; ring)
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
  simp only [Metric.mem_ball, dist_zero_right] at hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [dwInvGammaDiv_def, ite_eq_left rfl, add_zero, Complex.Gamma_nat_eq_factorial, hφ0, mul_one]
  · rw [dwInvGammaDiv_def, ite_eq_right hx0]
    have hne_int : ∀ k : ℤ, -(n : ℂ) - x ≠ (k : ℂ) := fun k hk ↦ by
      set m : ℤ := -(n : ℤ) - k
      have hx_int : x = (m : ℂ) := by dsimp [m]; push_cast; linear_combination -hk
      have hge1 : (1 : ℝ) ≤ (|m| : ℝ) := by
        exact_mod_cast Int.one_le_abs (fun h0 ↦ hx0 (by rw [hx_int, h0]; simp))
      linarith [show ‖x‖ = (|m| : ℝ) by rw [hx_int, Complex.norm_intCast]]
    have hGne := Complex.Gamma_ne_zero fun m ↦ by simpa using hne_int (-(m : ℤ))
    have hsin_ne : Complex.sin (Real.pi * (-(n : ℂ) - x)) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
      exact hne_int k (mul_left_cancel₀ hpi (hk.trans (mul_comm _ _)))
    have hrefl := Complex.Gamma_mul_Gamma_one_sub (-(n : ℂ) - x)
    rw [show 1 - (-(n : ℂ) - x) = (n : ℂ) + 1 + x by ring] at hrefl
    have hinvG : (Complex.Gamma (-(n : ℂ) - x))⁻¹ =
        Complex.Gamma ((n : ℂ) + 1 + x) * Complex.sin (Real.pi * (-(n : ℂ) - x)) / Real.pi := by
      rw [eq_div_iff hpi, inv_mul_eq_iff_eq_mul₀ hGne]
      have hpi_eq : Complex.Gamma (-(n : ℂ) - x) * Complex.Gamma ((n : ℂ) + 1 + x) *
          Complex.sin (Real.pi * (-(n : ℂ) - x)) = Real.pi := by
        rw [hrefl, div_mul_cancel₀ _ hsin_ne]
      linear_combination -hpi_eq
    rw [hinvG, sin_pi_neg_nat_sub, show φ x = Complex.sin (Real.pi * x) / (Real.pi * x) by
      simp only [φ, dslope_of_ne _ hx0, slope_def_field, sub_zero, mul_zero, Complex.sin_zero,
        zero_div, div_div]]
    field_simp [hpi, hx0]

/-- Logarithmic derivative of `dwInvGammaDiv n` at $x = 0$ equals $\psi(n + 1)$
(`eq:dwCommonShiftExample`). -/
theorem logDeriv_dwInvGammaDiv_zero (n : ℕ) :
    deriv (dwInvGammaDiv n) 0 / dwInvGammaDiv n 0 = Complex.digamma ((n : ℂ) + 1) := by
  rw [(hasDerivAt_inv_Gamma_div_sub n).deriv, dwInvGammaDiv_def, ite_eq_left rfl,
    ← Complex.Gamma_nat_eq_factorial, Complex.digamma_def, logDeriv_apply,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

/-- Common $O(q)$ energy shift $\bar\epsilon_{n,\eta} - \theta_n$ (`eq:dwCommonShiftExample`). -/
noncomputable def dwCommonShift (η : ℤ) (q ℏ : ℂ) (n : ℕ) : ℂ :=
  (q / (2 * Real.pi * (n.factorial : ℂ) ^ 2)) * (2 / ℏ) ^ (2 * n + 1) *
    (Complex.log (2 / ℏ) - Complex.digamma ((n : ℂ) + 1) + (η : ℂ) * Complex.I * Real.pi)

theorem dwCommonShift_def (η : ℤ) (q ℏ : ℂ) (n : ℕ) :
    dwCommonShift η q ℏ n = (q / (2 * Real.pi * (n.factorial : ℂ) ^ 2)) * (2 / ℏ) ^ (2 * n + 1) *
      (Complex.log (2 / ℏ) - Complex.digamma ((n : ℂ) + 1) + (η : ℂ) * Complex.I * Real.pi) := rfl

/-- Derivation of the second-order common shift (`eq:dwCommonShiftExample`) from the Taylor
coefficients of `dwInvGammaDiv` and `dwPairDetRHS` at $x = 0$. -/
theorem dwCommonShift_from_taylor (η : ℤ) (q : ℂ) {ℏ : ℝ} (hℏ : 0 < ℏ) (n : ℕ) :
    (deriv (dwPairDetRHS η q (ℏ : ℂ) n) 0 - dwPairDetRHS η q (ℏ : ℂ) n 0 *
        (2 * deriv (dwInvGammaDiv n) 0 / dwInvGammaDiv n 0)) / (2 * dwInvGammaDiv n 0 ^ 2) =
      dwCommonShift η q (ℏ : ℂ) n := by
  have h2ℏ_ne : (2 / (ℏ : ℂ)) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr (div_pos two_pos hℏ).ne' : ((2 / ℏ : ℝ) : ℂ) ≠ 0)
  have hpow0 : (2 / (ℏ : ℂ)) ^ (2 * ((n : ℂ) + 1 / 2 + 0)) = (2 / (ℏ : ℂ)) ^ (2 * n + 1) := by
    rw [show 2 * ((n : ℂ) + 1 / 2 + 0) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  have hg0 : dwPairDetRHS η q (ℏ : ℂ) n 0 = (q / (2 * Real.pi)) * (2 / (ℏ : ℂ)) ^ (2 * n + 1) := by
    rw [dwPairDetRHS_def, hpow0, add_zero, dwPhase_at_level, mul_one]
  have hexp : HasDerivAt (fun x : ℂ ↦ 2 * ((n : ℂ) + 1 / 2 + x)) 2 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_add ((n : ℂ) + 1 / 2)).const_mul 2).congr_deriv (by ring)
  have hd_pow : HasDerivAt (fun x : ℂ ↦ (2 / (ℏ : ℂ)) ^ (2 * ((n : ℂ) + 1 / 2 + x)))
      ((2 / (ℏ : ℂ)) ^ (2 * n + 1) * Complex.log (2 / (ℏ : ℂ)) * 2) 0 :=
    (hexp.const_cpow (c := 2 / (ℏ : ℂ)) (Or.inl h2ℏ_ne)).congr_deriv (by rw [hpow0])
  have hd_phase : HasDerivAt
      (fun x : ℂ ↦ Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ((n : ℂ) + 1 / 2 + x) - 1)))
      (2 * (η : ℂ) * Complex.I * Real.pi) 0 :=
    (((hexp.sub_const 1).const_mul ((η : ℂ) * Complex.I * Real.pi)).cexp).congr_deriv
      (by rw [add_zero, dwPhase_at_level]; ring)
  have hd_rhs : HasDerivAt (dwPairDetRHS η q (ℏ : ℂ) n)
      (dwPairDetRHS η q (ℏ : ℂ) n 0 *
        (2 * Complex.log (2 / (ℏ : ℂ)) + 2 * (η : ℂ) * Complex.I * Real.pi)) 0 :=
    ((hd_pow.const_mul (q / (2 * Real.pi))).mul hd_phase).congr_deriv
      (by rw [hg0, hpow0, add_zero, dwPhase_at_level]; ring)
  have hh0_sq : dwInvGammaDiv n 0 ^ 2 = (n.factorial : ℂ) ^ 2 := by
    rw [dwInvGammaDiv_def, ite_eq_left rfl, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
    norm_num
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hd_rhs.deriv, mul_div_assoc, logDeriv_dwInvGammaDiv_zero, hh0_sq, hg0, dwCommonShift_def]
  field_simp [hpi, hfac]; ring

/-- Ground-state ($n = 0$) specialization of `dwCommonShift` using $\psi(1) = -\gamma_E$
(`eq:dwOneBionPolynomialExample`). -/
theorem dwCommonShift_zero (η : ℤ) (q : ℂ) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    dwCommonShift η q ℏ 0 = (q / (Real.pi * ℏ)) *
      (Complex.log (2 / ℏ) + (Real.eulerMascheroniConstant : ℂ) +
        (η : ℂ) * Complex.I * Real.pi) := by
  rw [dwCommonShift_def]
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, mul_zero, zero_add, pow_one,
    Nat.cast_zero, Complex.digamma_one, sub_neg_eq_add]
  field_simp [hℏ, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Concrete square-root DDP dressing unit
$\bigl[(1 + B_{v-1})(1 + B_v)\bigr]^{(-1)^v / 2}$ in
`MvPowerSeries (Fin (N - 1)) (PertCoeffRing N)` (`eq:dwMedianExample`). -/
noncomputable def ddpSqrtUnitFactor {N : ℕ} (v : Fin N) :
    MvPowerSeries (Fin (N - 1)) (PertCoeffRing N) :=
  MvPowerSeries.formalExp
    ((1 / 2 : ℚ) • MvPowerSeries.formalLog (ddpUnitFactor (R := PertCoeffRing N) v).val)

theorem ddpSqrtUnitFactor_def {N : ℕ} (v : Fin N) :
    ddpSqrtUnitFactor v = MvPowerSeries.formalExp
      ((1 / 2 : ℚ) • MvPowerSeries.formalLog (ddpUnitFactor (R := PertCoeffRing N) v).val) :=
  rfl

/-- Squaring `ddpSqrtUnitFactor v` recovers the DDP dressing unit `ddpUnitFactor v`
(`eq:dwMedianExample`). -/
theorem ddpSqrtUnitFactor_sq {N : ℕ} (v : Fin N) :
    (ddpSqrtUnitFactor v) ^ 2 = (ddpUnitFactor (R := PertCoeffRing N) v).val := by
  let g := (1 / 2 : ℚ) • MvPowerSeries.formalLog (ddpUnitFactor (R := PertCoeffRing N) v).val
  have hconst : MvPowerSeries.constantCoeff g = 0 := by
    simp [g, MvPowerSeries.constantCoeff_smul]
  rw [ddpSqrtUnitFactor_def, sq, ← MvPowerSeries.formalExp_add hconst hconst,
    show g + g = MvPowerSeries.formalLog (ddpUnitFactor (R := PertCoeffRing N) v).val by
      dsimp only [g]; rw [← add_smul]; norm_num,
    MvPowerSeries.formalExp_formalLog (constantCoeff_ddpUnitFactor v)]

/-- Abstract median resummation identity
$\mathcal S_{\mathrm{med}} =
\mathcal S_{0+} \circ (\mathfrak S_0^{\mathrm{DDP}})^{-1/2} =
\mathcal S_{0-} \circ (\mathfrak S_0^{\mathrm{DDP}})^{+1/2}$ from the Stokes relation
$\mathcal S_{0+} = \mathcal S_{0-} \circ \mathfrak S_0^{\mathrm{DDP}}$
(`eq:dwMedianExample`). -/
theorem median_resummation_eq {α : Type*} (S_plus S_minus S_half S_half_inv : α → α)
    (h_stokes : ∀ f, S_plus f = S_minus (S_half (S_half f)))
    (h_inv : ∀ f, S_half (S_half_inv f) = f) :
    ∀ f, S_plus (S_half_inv f) = S_minus (S_half f) := by
  intro f
  rw [h_stokes, h_inv]

end DoubleWellSplittingAndShift

section DoubleWellMellinAndBion

/-- All-grade ($2k$-event) double-well QZI Mellin--Barnes integrand (`eq:dwGeneralQZIExample`). -/
noncomputable def dwQZIMellinIntegrand (k : ℕ) (η : ℤ) (ℏ T u : ℂ) : ℂ :=
  Complex.Gamma u ^ (2 * k) * ((2 / ℏ) * Complex.exp (-T / (2 * (k : ℂ)))) ^ (-(2 * (k : ℂ)) * u) *
    Complex.exp (-(η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * u)

theorem dwQZIMellinIntegrand_def (k : ℕ) (η : ℤ) (ℏ T u : ℂ) :
    dwQZIMellinIntegrand k η ℏ T u = Complex.Gamma u ^ (2 * k) *
      ((2 / ℏ) * Complex.exp (-T / (2 * (k : ℂ)))) ^ (-(2 * (k : ℂ)) * u) *
      Complex.exp (-(η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * u) := rfl

/-- Common generating function of both QZI and spectral fixed-grade double-well residues
(`eq:dwCommonGeneratorExample`). -/
noncomputable def dwCommonGenerator (k : ℕ) (η : ℤ) (ℏ T x : ℂ) : ℂ :=
  Complex.Gamma (1 - x) ^ (2 * k) * (2 / ℏ) ^ ((2 * (k : ℂ)) * x) *
    Complex.exp (-T * x) * Complex.exp ((η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * x)

theorem dwCommonGenerator_def (k : ℕ) (η : ℤ) (ℏ T x : ℂ) :
    dwCommonGenerator k η ℏ T x = Complex.Gamma (1 - x) ^ (2 * k) *
      (2 / ℏ) ^ ((2 * (k : ℂ)) * x) * Complex.exp (-T * x) *
      Complex.exp ((η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * x) := rfl

private theorem analyticAt_dwCommonGenerator (k : ℕ) (η : ℤ) {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℂ) :
    AnalyticAt ℂ (dwCommonGenerator k η (ℏ : ℂ) T) 0 := by
  have h2ℏ_slit : (2 / (ℏ : ℂ)) ∈ Complex.slitPlane := by
    left; rw [show (2 / (ℏ : ℂ)) = ((2 / ℏ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    exact div_pos two_pos hℏ
  have hG : AnalyticAt ℂ (fun x : ℂ ↦ Complex.Gamma (1 - x)) 0 := by
    refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).comp (analyticAt_const.sub analyticAt_id)
    have hre := congrArg Complex.re hm
    simp only [sub_zero, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (((hG.pow (2 * k)).mul
    (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) h2ℏ_slit)).mul
    (analyticAt_const.mul analyticAt_id).cexp).mul (analyticAt_const.mul analyticAt_id).cexp

private theorem dwQZIMellinIntegrand_eq_commonGenerator_div {k : ℕ} (hk : 1 ≤ k) (η : ℤ)
    {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℝ) {u : ℂ} (hu : u ≠ 0) :
    dwQZIMellinIntegrand k η (ℏ : ℂ) (T : ℂ) u =
      dwCommonGenerator k η (ℏ : ℂ) (T : ℂ) (-u) / u ^ (2 * k) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2ℏ : (0 : ℝ) < 2 / ℏ := div_pos two_pos hℏ
  have hκ_pos : 0 < (2 / ℏ) * Real.exp (-T / (2 * (k : ℝ))) := mul_pos h2ℏ (Real.exp_pos _)
  have hκ_pow :
      ((2 / (ℏ : ℂ)) * Complex.exp (-(T : ℂ) / (2 * (k : ℂ)))) ^ (-(2 * (k : ℂ)) * u) =
        (2 / (ℏ : ℂ)) ^ (-(2 * (k : ℂ)) * u) * Complex.exp ((T : ℂ) * u) := by
    rw [show (2 / (ℏ : ℂ)) * Complex.exp (-(T : ℂ) / (2 * (k : ℂ))) =
        (((2 / ℏ) * Real.exp (-T / (2 * (k : ℝ))) : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hκ_pos.ne'),
      ← Complex.ofReal_log hκ_pos.le, Real.log_mul h2ℏ.ne' (Real.exp_pos _).ne', Real.log_exp,
      Complex.ofReal_add, add_mul, Complex.exp_add,
      show Complex.exp ((Real.log (2 / ℏ) : ℂ) * (-(2 * (k : ℂ)) * u)) =
          (2 / (ℏ : ℂ)) ^ (-(2 * (k : ℂ)) * u) by
        rw [Complex.cpow_def_of_ne_zero (by simpa using (Complex.ofReal_ne_zero.mpr h2ℏ.ne' :
          ((2 / ℏ : ℝ) : ℂ) ≠ 0)), Complex.ofReal_log h2ℏ.le]; push_cast; rfl]
    congr 2; push_cast; field_simp [hkC]
  have hG : Complex.Gamma u = Complex.Gamma (1 + u) / u := by
    rw [add_comm (1 : ℂ) u, Complex.Gamma_add_one u hu, mul_div_cancel_left₀ _ hu]
  rw [dwQZIMellinIntegrand_def, dwCommonGenerator_def, hκ_pow, hG, div_pow, sub_neg_eq_add,
    show 2 * (k : ℂ) * -u = -(2 * (k : ℂ)) * u by ring, show -(T : ℂ) * -u = (T : ℂ) * u by ring,
    show (η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * -u =
      -(η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * u by ring]; ring

/-- **All-grade Mellin--Barnes residue formula** (`eq:dwGeneralQZIExample`,
`eq:dwCommonGeneratorExample`): for every bion grade $k \ge 1$, the QZI Mellin residue at $u = 0$
equals $(-1)^{2k-1}/(2k-1)!$ times the $(2k - 1)$-st derivative of `dwCommonGenerator` at $0$. -/
theorem dw_mellinResidue_eq_commonGenerator_deriv {k : ℕ} (hk : 1 ≤ k) (η : ℤ)
    {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℝ) :
    TauCeti.Contour.residue (dwQZIMellinIntegrand k η (ℏ : ℂ) (T : ℂ)) 0 =
      (-1 : ℂ) ^ (2 * k - 1) / ((2 * k - 1).factorial : ℂ) *
        iteratedDeriv (2 * k - 1) (dwCommonGenerator k η (ℏ : ℂ) (T : ℂ)) 0 := by
  have hg0 : AnalyticAt ℂ (dwCommonGenerator k η (ℏ : ℂ) (T : ℂ)) (-0) := by
    simpa using analyticAt_dwCommonGenerator k η hℏ (T : ℂ)
  have hg_neg : AnalyticAt ℂ (fun u : ℂ ↦ dwCommonGenerator k η (ℏ : ℂ) (T : ℂ) (-u)) 0 :=
    hg0.comp (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).neg
  have heq : dwQZIMellinIntegrand k η (ℏ : ℂ) (T : ℂ) =ᶠ[𝓝[≠] 0]
      fun u ↦ dwCommonGenerator k η (ℏ : ℂ) (T : ℂ) (-u) / (u - 0) ^ ((2 * k - 1) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [dwQZIMellinIntegrand_eq_commonGenerator_div hk η hℏ T hu, sub_zero,
      Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
  rw [TauCeti.Contour.residue_congr_nhdsNE heq,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_neg (2 * k - 1),
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]; ring

/-- **All-grade QZI / spectral residue equality** (`eq:dwAllFixedGradeMatchExample`): for every
$k \ge 1$, the QZI Mellin residue at $u = 0$ equals minus the spectral residue of
`dwCommonGenerator / x^(2k)` at $x = 0$. -/
theorem dw_mellinResidue_eq_neg_spectralResidue {k : ℕ} (hk : 1 ≤ k) (η : ℤ)
    {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℝ) :
    TauCeti.Contour.residue (dwQZIMellinIntegrand k η (ℏ : ℂ) (T : ℂ)) 0 =
      -TauCeti.Contour.residue
        (fun x : ℂ ↦ dwCommonGenerator k η (ℏ : ℂ) (T : ℂ) x / x ^ (2 * k)) 0 := by
  have hform : (fun x : ℂ ↦ dwCommonGenerator k η (ℏ : ℂ) (T : ℂ) x / x ^ (2 * k)) =
      fun x : ℂ ↦ dwCommonGenerator k η (ℏ : ℂ) (T : ℂ) x / (x - 0) ^ ((2 * k - 1) + 1) :=
    funext fun x ↦ by rw [sub_zero, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
  have ho : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  rw [dw_mellinResidue_eq_commonGenerator_deriv hk η hℏ T, hform,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt
      (analyticAt_dwCommonGenerator k η hℏ (T : ℂ)) (2 * k - 1), ho.neg_one_pow]; ring

/-- Exact $k = 1$ (two-event) double-well QZI evaluation:
$\mathrm{Res}_{u=0}[\Gamma(u)^2 \kappa_2^{-2u} e^{-2\eta\pi i u}]
= T - 2\gamma_E - 2\log(2/\hbar) - 2\eta\pi i$ (`eq:dwTwoEventQZIExample`). -/
theorem dw_mellinResidue_one (η : ℤ) {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℝ) :
    TauCeti.Contour.residue (dwQZIMellinIntegrand 1 η (ℏ : ℂ) (T : ℂ)) 0 =
      (T : ℂ) - 2 * (Real.eulerMascheroniConstant : ℂ) -
        2 * Complex.log (2 / (ℏ : ℂ)) - 2 * (η : ℂ) * Real.pi * Complex.I := by
  rw [dw_mellinResidue_eq_commonGenerator_deriv (le_refl 1) η hℏ T]
  simp only [mul_one, show 2 - 1 = 1 by rfl, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    neg_one_mul, iteratedDeriv_one]
  have h2ℏ_ne : (2 / (ℏ : ℂ)) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr (div_pos two_pos hℏ).ne' : ((2 / ℏ : ℝ) : ℂ) ≠ 0)
  have hG0 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) (1 - 0) := by
    simpa using Complex.hasDerivAt_Gamma_one
  have hG1 : HasDerivAt (fun x : ℂ ↦ Complex.Gamma (1 - x) ^ 2)
      (2 * (Real.eulerMascheroniConstant : ℂ)) 0 :=
    (((hG0.comp 0 ((hasDerivAt_id (0 : ℂ)).const_sub 1)).congr_deriv (by ring)).pow 2).congr_deriv
      (by simp [Complex.Gamma_one])
  have hlin : HasDerivAt (fun x : ℂ ↦ (2 * ((1 : ℕ) : ℂ)) * x) 2 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul (2 * ((1 : ℕ) : ℂ))).congr_deriv (by simp)
  have hpow : HasDerivAt (fun x : ℂ ↦ (2 / (ℏ : ℂ)) ^ ((2 * ((1 : ℕ) : ℂ)) * x))
      (2 * Complex.log (2 / (ℏ : ℂ))) 0 :=
    (hlin.const_cpow (c := 2 / (ℏ : ℂ)) (Or.inl h2ℏ_ne)).congr_deriv (by simp [mul_comm])
  have hexpT : HasDerivAt (fun x : ℂ ↦ Complex.exp (-(T : ℂ) * x)) (-(T : ℂ)) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul (-(T : ℂ))).cexp).congr_deriv (by simp)
  have hexpη : HasDerivAt
      (fun x : ℂ ↦ Complex.exp ((η : ℂ) * (2 * ((1 : ℕ) : ℂ)) * Real.pi * Complex.I * x))
      (2 * (η : ℂ) * Real.pi * Complex.I) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul
      ((η : ℂ) * (2 * ((1 : ℕ) : ℂ)) * Real.pi * Complex.I)).cexp).congr_deriv (by simp; ring)
  have hgen : HasDerivAt (dwCommonGenerator 1 η (ℏ : ℂ) (T : ℂ))
      (2 * (Real.eulerMascheroniConstant : ℂ) + 2 * Complex.log (2 / (ℏ : ℂ)) -
        (T : ℂ) + 2 * (η : ℂ) * Real.pi * Complex.I) 0 :=
    (((hG1.mul hpow).mul hexpT).mul hexpη).congr_deriv (by simp [Complex.Gamma_one]; ring)
  rw [hgen.deriv]; ring

/-- Two-level thermal trace identity
$e^{-T(\bar\epsilon + \Delta/2)} + e^{-T(\bar\epsilon - \Delta/2)} =
2 e^{-T\bar\epsilon} \cosh(T\Delta / 2)$ (`eq:dwCoshExample`). -/
theorem twoLevel_trace_eq_cosh (T ε_bar Δ : ℂ) :
    Complex.exp (-T * (ε_bar + Δ / 2)) + Complex.exp (-T * (ε_bar - Δ / 2)) =
      2 * Complex.exp (-T * ε_bar) * Complex.cosh (T * Δ / 2) := by
  rw [Complex.cosh, show 2 * Complex.exp (-T * ε_bar) *
      ((Complex.exp (T * Δ / 2) + Complex.exp (-(T * Δ / 2))) / 2) =
      Complex.exp (-T * ε_bar) * Complex.exp (T * Δ / 2) +
        Complex.exp (-T * ε_bar) * Complex.exp (-(T * Δ / 2)) by ring,
    ← Complex.exp_add, ← Complex.exp_add, add_comm]
  congr 2 <;> ring

private theorem tendsto_cosh_sub_one_div_sq :
    Tendsto (fun z : ℂ ↦ (Complex.cosh z - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
  let g : ℂ → ℂ := dslope Complex.cosh 0
  obtain ⟨p, hp⟩ : AnalyticAt ℂ Complex.cosh 0 := by fun_prop
  have hg_an : AnalyticAt ℂ g 0 := ⟨_, hp.dslope_fslope⟩
  have hg0 : g 0 = 0 := by
    rw [show g 0 = deriv Complex.cosh 0 from dslope_same _ 0,
      (Complex.hasDerivAt_cosh 0).deriv, Complex.sinh_zero]
  have hmul_eq : ∀ z : ℂ, z * g z = Complex.cosh z - 1 := fun z ↦ by
    simpa [g, Complex.cosh_zero] using sub_smul_dslope Complex.cosh 0 z
  have hsinh_eq : Complex.sinh =ᶠ[𝓝 0] fun z : ℂ ↦ g z + z * deriv g z := by
    filter_upwards [hg_an.eventually_analyticAt] with z hz
    have h1 : deriv (fun w : ℂ ↦ w * g w) z = Complex.sinh z := by
      rw [show (fun w : ℂ ↦ w * g w) = fun w ↦ Complex.cosh w - 1 from funext hmul_eq]
      exact ((Complex.hasDerivAt_cosh z).sub_const 1).deriv
    exact h1.symm.trans
      (((hasDerivAt_id z).mul hz.differentiableAt.hasDerivAt).congr_deriv (by simp)).deriv
  have hderiv_g : deriv g 0 = 1 / 2 := by
    have hd_rhs : HasDerivAt (fun z : ℂ ↦ g z + z * deriv g z) (2 * deriv g 0) 0 :=
      (hg_an.differentiableAt.hasDerivAt.add
        ((hasDerivAt_id (0 : ℂ)).mul hg_an.deriv.differentiableAt.hasDerivAt)).congr_deriv
        (by simp; ring)
    have h1 : deriv Complex.sinh 0 = 2 * deriv g 0 := by rw [hsinh_eq.deriv_eq, hd_rhs.deriv]
    rw [(Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero] at h1
    linear_combination -h1 / 2
  refine (hasDerivAt_iff_tendsto_slope.mp (hderiv_g ▸ hg_an.differentiableAt.hasDerivAt)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field, hg0, sub_zero, sub_zero, ← hmul_eq z]; field_simp [hz]

/-- First-order $O(q)$ bion derivative of the two-level thermal trace
$2 e^{-T c q} \cosh(T \sqrt{d q} / 2)$ at $q = 0^+$ (`eq:dwOneBionPolynomialExample`). -/
theorem hasDerivWithinAt_twoLevel_bion_trace (T c : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    HasDerivWithinAt
      (fun q : ℝ ↦ 2 * Complex.exp (-T * (c * (q : ℂ))) *
        Complex.cosh (T * (Real.sqrt (d * q) : ℂ) / 2))
      (T ^ 2 * (d : ℂ) / 4 - 2 * T * c) (Ici 0) 0 := by
  let a : ℂ := T * (Real.sqrt d : ℂ) / 2
  have hcosh_deriv :
      HasDerivWithinAt (fun q : ℝ ↦ Complex.cosh (a * (Real.sqrt q : ℂ)))
        (a ^ 2 / 2) (Ici 0) 0 := by
    by_cases ha : a = 0
    · simp only [ha, zero_mul, Complex.cosh_zero, zero_pow two_ne_zero, zero_div]
      exact hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℂ)
    · rw [hasDerivWithinAt_iff_tendsto_slope, show 𝓝[Ici (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] (0 : ℝ) by
        congr 1; ext q; simp [lt_iff_le_and_ne, eq_comm]]
      have hsqrt_tend : Tendsto (fun q : ℝ ↦ a * (Real.sqrt q : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using (((Complex.continuous_ofReal.comp
            Real.continuous_sqrt).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul a,
          Filter.eventually_of_mem self_mem_nhdsWithin fun q (hq : 0 < q) ↦
            mul_ne_zero ha (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')⟩
      have hlim : Tendsto (fun q : ℝ ↦ a ^ 2 * ((Complex.cosh (a * (Real.sqrt q : ℂ)) - 1) /
          (a * (Real.sqrt q : ℂ)) ^ 2)) (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
        simpa [div_eq_mul_inv] using (tendsto_cosh_sub_one_div_sq.comp hsqrt_tend).const_mul (a ^ 2)
      refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun q (hq : 0 < q) ↦ ?_)
      rw [slope_def_module, sub_zero, Real.sqrt_zero, Complex.ofReal_zero, mul_zero,
        Complex.cosh_zero, Complex.real_smul, Complex.ofReal_inv, mul_pow,
        show ((Real.sqrt q : ℂ)) ^ 2 = (q : ℂ) by rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]]
      field_simp [ha, Complex.ofReal_ne_zero.mpr hq.ne']
  have hexp_deriv : HasDerivWithinAt (fun q : ℝ ↦ 2 * Complex.exp (-T * (c * (q : ℂ))))
      (-2 * T * c) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun q : ℝ ↦ -T * (c * (q : ℂ))) (-T * c) 0 := by
      simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.const_mul c).const_mul (-T)
    exact ((h1.cexp.const_mul 2).congr_deriv (by simp; ring)).hasDerivWithinAt
  have ha_sq : a ^ 2 = T ^ 2 * (d : ℂ) / 4 := by
    dsimp only [a]; rw [div_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hd]; ring
  have hmul : HasDerivWithinAt
      (fun q : ℝ ↦ 2 * Complex.exp (-T * (c * (q : ℂ))) * Complex.cosh (a * (Real.sqrt q : ℂ)))
      (T ^ 2 * (d : ℂ) / 4 - 2 * T * c) (Ici 0) 0 :=
    (hexp_deriv.mul hcosh_deriv).congr_deriv (by simp [ha_sq]; ring)
  refine hmul.congr (fun q _ ↦ ?_) (by simp)
  simp only [a, Real.sqrt_mul hd, Complex.ofReal_mul]; congr 2; ring

/-- Exact matching of the one-bion polynomial (`eq:dwOneBionPolynomialExample`) between the
ground-state two-level $\cosh$ expansion and the $k = 1$ QZI Mellin residue. -/
theorem dw_oneBion_polynomial_match (η : ℤ) {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℝ) :
    (T : ℂ) ^ 2 * ((4 / (Real.pi * ℏ) : ℝ) : ℂ) / 4 -
        2 * (T : ℂ) * dwCommonShift η 1 (ℏ : ℂ) 0 =
      ((T : ℂ) / ((Real.pi : ℂ) * (ℏ : ℂ))) *
        TauCeti.Contour.residue (dwQZIMellinIntegrand 1 η (ℏ : ℂ) (T : ℂ)) 0 := by
  rw [dwCommonShift_zero η 1 (Complex.ofReal_ne_zero.mpr hℏ.ne'), dw_mellinResidue_one η hℏ T]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hℏ.ne']; ring

/-- Dimensionless $O(q)$ ratio $F_\eta(\epsilon, \hbar)$ in the leading double-well pair
determinant $D_{\mathrm{pair},\eta} = \Gamma(1/2-\epsilon)^{-2}(1 - q F_\eta)$
(`eq:dwPairDetExample`, `eq:dwCommonGeneratorExample`). -/
noncomputable def dwSpectralDensity (η : ℤ) (ℏ ε : ℂ) : ℂ :=
  (1 / (2 * Real.pi)) * (2 / ℏ) ^ (2 * ε) *
    Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ε - 1)) * Complex.Gamma (1 / 2 - ε) ^ 2

theorem dwSpectralDensity_def (η : ℤ) (ℏ ε : ℂ) :
    dwSpectralDensity η ℏ ε = (1 / (2 * Real.pi)) * (2 / ℏ) ^ (2 * ε) *
      Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ε - 1)) * Complex.Gamma (1 / 2 - ε) ^ 2 :=
  rfl

/-- Factorization $D_{\mathrm{pair},\eta}(\epsilon, \hbar) = \Gamma(1/2 - \epsilon)^{-2}
(1 - q F_\eta(\epsilon, \hbar))$ away from Gamma zeros (`eq:dwPairDetExample`). -/
theorem dwPairDet_eq_inv_Gamma_mul {η : ℤ} {q ℏ ε : ℂ} (hG : Complex.Gamma (1 / 2 - ε) ≠ 0) :
    dwPairDet η q ℏ ε =
      (Complex.Gamma (1 / 2 - ε))⁻¹ ^ 2 * (1 - q * dwSpectralDensity η ℏ ε) := by
  rw [dwPairDet_def, dwSpectralDensity_def]
  have h1 : (Complex.Gamma (1 / 2 - ε))⁻¹ ^ 2 * Complex.Gamma (1 / 2 - ε) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hG, one_pow]
  linear_combination (q / (2 * Real.pi)) * (2 / ℏ) ^ (2 * ε) *
    Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * ε - 1)) * h1

/-- Normalized grade-$k$ spectral residue coefficient $R^{\mathrm{spec}}_{k,\eta}(T)$ at the
ground-state pole $\epsilon = 1/2$, coming from $-\frac{1}{k} \partial_x (F_\eta(1/2 + x)^k)$
in the Bromwich expansion (`eq:dwAllFixedGradeMatchExample`). -/
noncomputable def dwSpectralFixedGradeCoeff (k : ℕ) (η : ℤ) (ℏ T : ℂ) : ℂ :=
  TauCeti.Contour.residue
    (fun x : ℂ ↦ Complex.exp (-T * x) *
      (-(1 / (k : ℂ)) * deriv (fun y : ℂ ↦ dwSpectralDensity η ℏ (1 / 2 + y) ^ k) x)) 0

theorem dwSpectralFixedGradeCoeff_def (k : ℕ) (η : ℤ) (ℏ T : ℂ) :
    dwSpectralFixedGradeCoeff k η ℏ T =
      TauCeti.Contour.residue
        (fun x : ℂ ↦ Complex.exp (-T * x) *
          (-(1 / (k : ℂ)) * deriv (fun y : ℂ ↦ dwSpectralDensity η ℏ (1 / 2 + y) ^ k) x)) 0 :=
  rfl

/-- Normalized grade-$k$ path-integral QZI coefficient $\frac{T}{k}\sigma_1^{2k}
\mathscr I^{\mathrm{QZI}}_{2k,\eta}(T)$ (`eq:dwGeneralPIExample`). -/
noncomputable def dwPIFixedGradeCoeff (k : ℕ) (η : ℤ) (ℏ T : ℂ) : ℂ :=
  (T / (k : ℂ)) * (1 / (Real.pi * ℏ)) ^ k *
    TauCeti.Contour.residue (dwQZIMellinIntegrand k η ℏ T) 0

theorem dwPIFixedGradeCoeff_def (k : ℕ) (η : ℤ) (ℏ T : ℂ) :
    dwPIFixedGradeCoeff k η ℏ T =
      (T / (k : ℂ)) * (1 / (Real.pi * ℏ)) ^ k *
        TauCeti.Contour.residue (dwQZIMellinIntegrand k η ℏ T) 0 := rfl

private theorem iteratedDeriv_id_mul_zero :
    ∀ (n : ℕ) (h : ℂ → ℂ), AnalyticAt ℂ h 0 →
      iteratedDeriv n (fun x : ℂ ↦ x * h x) 0 =
        if n = 0 then 0 else (n : ℂ) * iteratedDeriv (n - 1) h 0
  | 0, _, _ => by simp
  | k + 1, h, hh => by
    have heq : deriv (fun x : ℂ ↦ x * h x) =ᶠ[𝓝 0] fun x : ℂ ↦ h x + x * deriv h x := by
      filter_upwards [hh.eventually_analyticAt] with x hx
      exact ((hasDerivAt_id x).mul hx.differentiableAt.hasDerivAt).congr_deriv (by simp) |>.deriv
    have hk_eq := Filter.EventuallyEq.iteratedDeriv_eq k heq
    have hadd : iteratedDeriv k (fun x : ℂ ↦ h x + x * deriv h x) 0 =
        iteratedDeriv k h 0 + iteratedDeriv k (fun x : ℂ ↦ x * deriv h x) 0 :=
      iteratedDeriv_add (hh.contDiffAt.of_le le_top)
        ((analyticAt_id.mul hh.deriv).contDiffAt.of_le le_top)
    have hIH := iteratedDeriv_id_mul_zero k (deriv h) hh.deriv
    rw [iteratedDeriv_succ', hk_eq, hadd, hIH]
    cases k with
    | zero => simp
    | succ k' =>
      rw [ite_eq_right (Nat.succ_ne_zero k'), Nat.add_sub_cancel, ← iteratedDeriv_succ']
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ite_eq_right (Nat.succ_ne_zero _)]
      ring

private theorem deriv_analytic_div_pow_eq_nhdsNE {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    deriv (fun x : ℂ ↦ ψ x / x ^ m) =ᶠ[𝓝[≠] 0]
      fun x : ℂ ↦ (x * deriv ψ x - (m : ℂ) * ψ x) / x ^ (m + 1) := by
  filter_upwards [nhdsWithin_le_nhds hψ.eventually_analyticAt, self_mem_nhdsWithin] with x hxψ hx0
  have hpow := hasDerivAt_pow m x
  rw [deriv_fun_div hxψ.differentiableAt hpow.differentiableAt (pow_ne_zero m hx0), hpow.deriv,
    div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero m hx0)) (pow_ne_zero (m + 1) hx0)]
  have hm_pow : x ^ m = x * x ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [pow_succ, hm_pow]; ring

private theorem residue_deriv_analytic_div_pow_zero {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.Contour.residue (deriv (fun x : ℂ ↦ ψ x / x ^ m)) 0 = 0 := by
  let g : ℂ → ℂ := fun x ↦ x * deriv ψ x - (m : ℂ) * ψ x
  have hg : AnalyticAt ℂ g 0 := (analyticAt_id.mul hψ.deriv).sub (analyticAt_const.mul hψ)
  have heq : deriv (fun x : ℂ ↦ ψ x / x ^ m) =ᶠ[𝓝[≠] 0]
      fun x : ℂ ↦ g x / (x - 0) ^ (m + 1) := by
    filter_upwards [deriv_analytic_div_pow_eq_nhdsNE hψ hm] with x hx
    simpa only [sub_zero] using hx
  rw [TauCeti.Contour.residue_congr_nhdsNE heq,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg m]
  have hsub : iteratedDeriv m g 0 =
      iteratedDeriv m (fun x : ℂ ↦ x * deriv ψ x) 0 -
        iteratedDeriv m (fun x : ℂ ↦ (m : ℂ) * ψ x) 0 :=
    iteratedDeriv_sub ((analyticAt_id.mul hψ.deriv).contDiffAt.of_le le_top)
      ((analyticAt_const.mul hψ).contDiffAt.of_le le_top)
  rw [hsub, iteratedDeriv_id_mul_zero m (deriv ψ) hψ.deriv, ite_eq_right (by omega),
    iteratedDeriv_const_mul (m : ℂ) (hψ.contDiffAt.of_le le_top),
    show iteratedDeriv (m - 1) (deriv ψ) 0 = iteratedDeriv m ψ 0 by
      conv_rhs => rw [← Nat.sub_add_cancel hm]
      exact (congrFun (iteratedDeriv_succ' (n := m - 1) (f := ψ)) 0).symm]
  simp

private theorem dwSpectralDensity_pow_eq (k : ℕ) (η : ℤ)
    {ℏ : ℝ} (hℏ : 0 < ℏ) {x : ℂ} (hx : x ≠ 0) :
    (dwSpectralDensity η (ℏ : ℂ) (1 / 2 + x)) ^ k =
      (1 / ((Real.pi : ℂ) * (ℏ : ℂ))) ^ k *
        (dwCommonGenerator k η (ℏ : ℂ) 0 x / x ^ (2 * k)) := by
  have h2ℏ_pos : (0 : ℝ) < 2 / ℏ := div_pos two_pos hℏ
  have h2ℏ_ne : (2 / (ℏ : ℂ)) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr h2ℏ_pos.ne' : ((2 / ℏ : ℝ) : ℂ) ≠ 0)
  have hG : Complex.Gamma (1 / 2 - (1 / 2 + x)) = Complex.Gamma (1 - x) / (-x) := by
    rw [show (1 / 2 : ℂ) - (1 / 2 + x) = -x by ring]
    have hrec := Complex.Gamma_add_one (-x) (neg_ne_zero.mpr hx)
    rw [show -x + 1 = 1 - x by ring] at hrec
    rw [hrec, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hx)]
  have hcpow : (2 / (ℏ : ℂ)) ^ (2 * (1 / 2 + x)) =
      (2 / (ℏ : ℂ)) * (2 / (ℏ : ℂ)) ^ (2 * x) := by
    rw [show 2 * (1 / 2 + x) = 1 + 2 * x by ring, Complex.cpow_add _ _ h2ℏ_ne,
      Complex.cpow_one]
  have hcpow_k : ((2 / (ℏ : ℂ)) ^ (2 * x)) ^ k = (2 / (ℏ : ℂ)) ^ ((2 * (k : ℂ)) * x) := by
    rw [Complex.cpow_def_of_ne_zero h2ℏ_ne, Complex.cpow_def_of_ne_zero h2ℏ_ne,
      ← Complex.exp_nat_mul]
    congr 1; ring
  have hexp_k : Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * (1 / 2 + x) - 1)) ^ k =
      Complex.exp ((η : ℂ) * (2 * (k : ℂ)) * Real.pi * Complex.I * x) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hfac : dwSpectralDensity η (ℏ : ℂ) (1 / 2 + x) =
      (1 / ((Real.pi : ℂ) * (ℏ : ℂ))) *
        (Complex.Gamma (1 - x) ^ 2 * (2 / (ℏ : ℂ)) ^ (2 * x) *
          Complex.exp ((η : ℂ) * Complex.I * Real.pi * (2 * (1 / 2 + x) - 1))) / x ^ 2 := by
    rw [dwSpectralDensity_def, hG, div_pow, neg_sq, hcpow]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hℏ.ne']
  rw [hfac, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k, hcpow_k,
    hexp_k, dwCommonGenerator_def]
  simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_comm k 2, mul_div_assoc]

/-- **All-grade QZI/spectral matching and jump identity** (`eq:dwAllFixedGradeMatchExample`,
`eq:dwAllFixedGradeJumpExample`): for every bion grade $k \ge 1$, the ground-state Bromwich
spectral coefficient equals the normalized QZI Mellin coefficient, and their $\eta = \pm 1$
discontinuities agree identically. -/
theorem dw_allFixedGrade_match_and_jump {k : ℕ} (hk : 1 ≤ k) (η : ℤ)
    {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℝ) :
    dwSpectralFixedGradeCoeff k η (ℏ : ℂ) (T : ℂ) =
        dwPIFixedGradeCoeff k η (ℏ : ℂ) (T : ℂ) ∧
      dwSpectralFixedGradeCoeff k 1 (ℏ : ℂ) (T : ℂ) -
          dwSpectralFixedGradeCoeff k (-1) (ℏ : ℂ) (T : ℂ) =
        ((T : ℂ) / (k : ℂ)) * (1 / ((Real.pi : ℂ) * (ℏ : ℂ))) ^ k *
          (TauCeti.Contour.residue (dwQZIMellinIntegrand k 1 (ℏ : ℂ) (T : ℂ)) 0 -
            TauCeti.Contour.residue (dwQZIMellinIntegrand k (-1) (ℏ : ℂ) (T : ℂ)) 0) := by
  have hmatch : ∀ η' : ℤ,
      dwSpectralFixedGradeCoeff k η' (ℏ : ℂ) (T : ℂ) =
        dwPIFixedGradeCoeff k η' (ℏ : ℂ) (T : ℂ) := fun η' ↦ by
    let F : ℂ → ℂ := fun x ↦ (dwSpectralDensity η' (ℏ : ℂ) (1 / 2 + x)) ^ k
    let φ : ℂ → ℂ := fun x ↦
      (1 / ((Real.pi : ℂ) * (ℏ : ℂ))) ^ k * dwCommonGenerator k η' (ℏ : ℂ) 0 x
    have hφ : AnalyticAt ℂ φ 0 :=
      analyticAt_const.mul (analyticAt_dwCommonGenerator k η' hℏ 0)
    have hF_pt : ∀ x : ℂ, x ≠ 0 → F x = φ x / x ^ (2 * k) := fun x hx ↦ by
      dsimp only [F, φ]; rw [dwSpectralDensity_pow_eq k η' hℏ hx, mul_div_assoc]
    have hF_loc : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ᶠ y in 𝓝 x, F y = φ y / y ^ (2 * k) := by
      filter_upwards [self_mem_nhdsWithin] with x hx0
      exact Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y hy ↦ hF_pt y hy
    have hF_diff : ∀ᶠ x in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F x := by
      filter_upwards [nhdsWithin_le_nhds hφ.eventually_analyticAt, self_mem_nhdsWithin, hF_loc]
        with x hxφ hx0 hloc
      have hd : DifferentiableAt ℂ (fun y : ℂ ↦ φ y / y ^ (2 * k)) x :=
        hxφ.differentiableAt.div ((differentiableAt_id).pow (2 * k)) (pow_ne_zero (2 * k) hx0)
      exact hd.congr_of_eventuallyEq hloc
    let ψ : ℂ → ℂ := fun x ↦ Complex.exp (-(T : ℂ) * x) * φ x
    have hψ : AnalyticAt ℂ ψ 0 :=
      (analyticAt_const.mul analyticAt_id).cexp.mul hφ
    have hibp : (fun x : ℂ ↦ Complex.exp (-(T : ℂ) * x) * (-(1 / (k : ℂ)) * deriv F x)) =ᶠ[
        𝓝[≠] 0]
        fun x : ℂ ↦ -(1 / (k : ℂ)) * deriv (fun y : ℂ ↦ ψ y / y ^ (2 * k)) x +
          -((T : ℂ) / (k : ℂ)) * (Complex.exp (-(T : ℂ) * x) * (φ x / x ^ (2 * k))) := by
      filter_upwards [hF_diff, hF_loc] with x hxF hloc
      have hexp_d : HasDerivAt (fun y : ℂ ↦ Complex.exp (-(T : ℂ) * y))
          (-(T : ℂ) * Complex.exp (-(T : ℂ) * x)) x :=
        (((hasDerivAt_id x).const_mul (-(T : ℂ))).cexp).congr_deriv (by dsimp only [id]; ring)
      have hmul_eq : (fun y : ℂ ↦ ψ y / y ^ (2 * k)) =ᶠ[𝓝 x]
          fun y : ℂ ↦ Complex.exp (-(T : ℂ) * y) * F y := by
        filter_upwards [hloc] with y hy
        dsimp only [ψ]; rw [hy, mul_div_assoc]
      have hderiv_mul : deriv (fun y : ℂ ↦ ψ y / y ^ (2 * k)) x =
          -(T : ℂ) * Complex.exp (-(T : ℂ) * x) * F x +
            Complex.exp (-(T : ℂ) * x) * deriv F x := by
        rw [hmul_eq.deriv_eq, deriv_fun_mul hexp_d.differentiableAt hxF, hexp_d.deriv]
      have hFx : F x = φ x / x ^ (2 * k) := hloc.self_of_nhds
      rw [hderiv_mul, hFx]; ring
    have hmero1 : MeromorphicAt (fun x : ℂ ↦ -(1 / (k : ℂ)) *
        deriv (fun y : ℂ ↦ ψ y / y ^ (2 * k)) x) 0 := by
      let g : ℂ → ℂ := fun x ↦ x * deriv ψ x - ((2 * k : ℕ) : ℂ) * ψ x
      have hg : AnalyticAt ℂ g 0 := (analyticAt_id.mul hψ.deriv).sub (analyticAt_const.mul hψ)
      have hmero_d : MeromorphicAt (deriv (fun y : ℂ ↦ ψ y / y ^ (2 * k))) 0 :=
        (hg.meromorphicAt.fun_div ((analyticAt_id.pow (2 * k + 1)).meromorphicAt)).congr
          (deriv_analytic_div_pow_eq_nhdsNE hψ (by omega)).symm
      exact analyticAt_const.meromorphicAt.fun_mul hmero_d
    have hmero2 : MeromorphicAt (fun x : ℂ ↦ -((T : ℂ) / (k : ℂ)) *
        (Complex.exp (-(T : ℂ) * x) * (φ x / x ^ (2 * k)))) 0 :=
      analyticAt_const.meromorphicAt.fun_mul
        (((analyticAt_const.mul analyticAt_id).cexp.meromorphicAt).fun_mul
          (hφ.meromorphicAt.fun_div ((analyticAt_id.pow (2 * k)).meromorphicAt)))
    have hres_zero : TauCeti.Contour.residue
        (fun x : ℂ ↦ -(1 / (k : ℂ)) * deriv (fun y : ℂ ↦ ψ y / y ^ (2 * k)) x) 0 = 0 := by
      rw [TauCeti.Contour.residue_const_mul,
        residue_deriv_analytic_div_pow_zero hψ (by omega), mul_zero]
    have hexp_gen : ∀ x : ℂ, Complex.exp (-(T : ℂ) * x) * (φ x / x ^ (2 * k)) =
        (1 / ((Real.pi : ℂ) * (ℏ : ℂ))) ^ k *
          (dwCommonGenerator k η' (ℏ : ℂ) (T : ℂ) x / x ^ (2 * k)) := fun x ↦ by
      dsimp only [φ]
      rw [dwCommonGenerator_def, dwCommonGenerator_def]
      simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one]; ring
    rw [dwSpectralFixedGradeCoeff_def, TauCeti.Contour.residue_congr_nhdsNE hibp]
    change TauCeti.Contour.residue ((fun x : ℂ ↦ -(1 / (k : ℂ)) *
        deriv (fun y : ℂ ↦ ψ y / y ^ (2 * k)) x) +
      fun x : ℂ ↦ -((T : ℂ) / (k : ℂ)) *
        (Complex.exp (-(T : ℂ) * x) * (φ x / x ^ (2 * k)))) 0 = _
    rw [TauCeti.Contour.residue_add hmero1 hmero2, hres_zero, zero_add,
      TauCeti.Contour.residue_const_mul,
      show (fun x : ℂ ↦ Complex.exp (-(T : ℂ) * x) * (φ x / x ^ (2 * k))) =
          fun x : ℂ ↦ (1 / ((Real.pi : ℂ) * (ℏ : ℂ))) ^ k *
            (dwCommonGenerator k η' (ℏ : ℂ) (T : ℂ) x / x ^ (2 * k)) from funext hexp_gen,
      TauCeti.Contour.residue_const_mul,
      ← neg_neg (TauCeti.Contour.residue (fun x ↦ dwCommonGenerator k η' (ℏ : ℂ) (T : ℂ) x /
        x ^ (2 * k)) 0),
      ← dw_mellinResidue_eq_neg_spectralResidue hk η' hℏ T, dwPIFixedGradeCoeff_def]
    ring
  refine ⟨hmatch η, ?_⟩
  rw [hmatch 1, hmatch (-1), dwPIFixedGradeCoeff_def, dwPIFixedGradeCoeff_def]; ring

/-- Appendix B.4 exponential substitution $z = \Lambda e^{-\tau}$ for the repulsive double-well
bion integral (`eq:appBionIntegral`). -/
theorem dw_bion_integral_sub {Λ : ℝ} (hΛ : 0 < Λ) :
    (∫ τ in Ioi (0 : ℝ), (Real.exp (-Λ * Real.exp (-τ)) - 1)) =
      ∫ z in (0 : ℝ)..Λ, (Real.exp (-z) - 1) / z := by
  let φ : ℝ → ℝ := fun τ ↦ Λ * Real.exp (-τ)
  have hφ_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-φ τ) (Ioi 0) τ := fun τ _ ↦
    ((((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)).const_mul Λ).congr_deriv
      (by dsimp [φ]; ring)).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Ioi 0) := fun _ _ _ _ hxy ↦
    neg_injective (Real.exp_injective (mul_left_cancel₀ hΛ.ne' hxy))
  have hφ_image : φ '' Ioi 0 = Ioo 0 Λ := by
    ext z; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ ⟨mul_pos hΛ (Real.exp_pos _), by
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ); dsimp [φ]; nlinarith⟩,
      fun ⟨hz0, hzΛ⟩ ↦ ⟨Real.log (Λ / z), Real.log_pos ((one_lt_div hz0).mpr hzΛ), by
        dsimp [φ]; rw [Real.exp_neg, Real.exp_log (div_pos hΛ hz0)]; field_simp [hΛ.ne', hz0.ne']⟩⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun z : ℝ ↦ (Real.exp (-z) - 1) / z)
  rw [hφ_image, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  have hφ_pos : 0 < φ τ := mul_pos hΛ (Real.exp_pos _)
  rw [smul_eq_mul, abs_neg, abs_of_pos hφ_pos, mul_div_cancel₀ _ hφ_pos.ne']
  dsimp only [φ]; ring_nf

end DoubleWellMellinAndBion

/-! ### Part 2: Symmetric Triple Well, Off-Shell Match, 4-Term PL & Outer-Well Splitting -/

section TripleWellPotential

/-- Symmetric triple-well potential $V(x) = \tfrac{1}{8} x^2 (x^2 - 1)^2$
(`eq:twExamplePotential`). -/
noncomputable def twPotential (x : ℝ) : ℝ := (1 / 8 : ℝ) * x ^ 2 * (x ^ 2 - 1) ^ 2

theorem twPotential_def (x : ℝ) : twPotential x = (1 / 8 : ℝ) * x ^ 2 * (x ^ 2 - 1) ^ 2 := rfl

private theorem hasDerivAt_twPotential (x : ℝ) :
    HasDerivAt twPotential ((1 / 4 : ℝ) * x * (x ^ 2 - 1) * (3 * x ^ 2 - 1)) x := by
  rw [show twPotential = fun t : ℝ ↦ (1 / 8 : ℝ) * (t ^ 6 - 2 * t ^ 4 + t ^ 2) from
    funext fun t ↦ by rw [twPotential_def]; ring]
  exact ((((hasDerivAt_pow 6 x).sub ((hasDerivAt_pow 4 x).const_mul 2)).add
    (hasDerivAt_pow 2 x)).const_mul (1 / 8 : ℝ)).congr_deriv (by ring)

private theorem hasDerivAt_deriv_twPotential (x : ℝ) :
    HasDerivAt (deriv twPotential) ((1 / 4 : ℝ) * (15 * x ^ 4 - 12 * x ^ 2 + 1)) x := by
  rw [show deriv twPotential = fun t : ℝ ↦ (1 / 4 : ℝ) * (3 * t ^ 5 - 4 * t ^ 3 + t) from
    funext fun t ↦ by rw [(hasDerivAt_twPotential t).deriv]; ring]
  exact (((((hasDerivAt_pow 5 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 4)).add
    (hasDerivAt_id x)).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)

/-- The triple-well potential vanishes at $x = -1, 0, 1$ with $\omega_{\mathrm{in}} = 1/2$ and
$\omega_{\mathrm{out}} = 1$ (`eq:twExamplePotential`). -/
theorem twPotential_minima_and_freqs :
    twPotential (-1) = 0 ∧ twPotential 0 = 0 ∧ twPotential 1 = 0 ∧
      deriv twPotential (-1) = 0 ∧ deriv twPotential 0 = 0 ∧ deriv twPotential 1 = 0 ∧
      deriv (deriv twPotential) 0 = (1 / 2 : ℝ) ^ 2 ∧
      deriv (deriv twPotential) (-1) = (1 : ℝ) ^ 2 ∧
      deriv (deriv twPotential) 1 = (1 : ℝ) ^ 2 := by
  refine ⟨by norm_num [twPotential_def], by norm_num [twPotential_def],
    by norm_num [twPotential_def], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [(hasDerivAt_twPotential _).deriv, (hasDerivAt_deriv_twPotential _).deriv] <;> norm_num

/-- Single-barrier triple-well instanton action $\int_0^1 \sqrt{2 V(x)}\,dx = \tfrac{1}{8}$
(`eq:twExamplePotential`). -/
theorem twInstanton_action : (∫ x in (0 : ℝ)..1, Real.sqrt (2 * twPotential x)) = 1 / 8 := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ Real.sqrt (2 * twPotential x))
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x * (1 - x ^ 2)) (Set.uIcc 0 1) := fun x hx ↦ by
    dsimp only; rw [Set.uIcc_of_le zero_le_one] at hx
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * x * (1 - x ^ 2) := by
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [hx.1]
    rw [twPotential_def, show 2 * ((1 / 8 : ℝ) * x ^ 2 * (x ^ 2 - 1) ^ 2) =
      ((1 / 2 : ℝ) * x * (1 - x ^ 2)) ^ 2 by ring, Real.sqrt_sq hnonneg]
  rw [intervalIntegral.integral_congr hcongr]
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4 - y ^ 4 / 8)
      ((1 / 2 : ℝ) * x * (1 - x ^ 2)) x := fun x _ ↦
    (((hasDerivAt_pow 2 x).div_const 4).sub ((hasDerivAt_pow 4 x).div_const 8)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

end TripleWellPotential

section TripleWellOffshellAndPL

/-- Triple-well classical one-barrier bion weight $q_{\mathrm{tw}} = e^{-1/(4\hbar)}$
(`eq:twExamplePotential`). -/
noncomputable def twQ (ℏ : ℝ) : ℝ := Real.exp (-(1 / (4 * ℏ)))

theorem twQ_def (ℏ : ℝ) : twQ ℏ = Real.exp (-(1 / (4 * ℏ))) := rfl

/-- Elementary one-barrier normalization $\mathcal N_2 = q_{\mathrm{tw}} / (2^{5/2}\pi\hbar)$
(`eq:twOffshellMatchExample`). -/
noncomputable def twNormTwo (ℏ : ℝ) : ℝ := twQ ℏ / ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi * ℏ)

theorem twNormTwo_def (ℏ : ℝ) :
    twNormTwo ℏ = twQ ℏ / ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi * ℏ) := rfl

/-- Connected two-barrier normalization $\mathcal N_4 = q_{\mathrm{tw}}^2 / (32\pi^2\hbar^2)$
(`eq:twOffshellMatchExample`). -/
noncomputable def twNormFour (ℏ : ℝ) : ℝ := (twQ ℏ) ^ 2 / (32 * Real.pi ^ 2 * ℏ ^ 2)

theorem twNormFour_def (ℏ : ℝ) : twNormFour ℏ = (twQ ℏ) ^ 2 / (32 * Real.pi ^ 2 * ℏ ^ 2) := rfl

/-- Factorization $\mathcal N_4 = \mathcal N_2^2$ (`eq:twOffshellMatchExample`). -/
theorem twNormFour_eq_sq {ℏ : ℝ} (hℏ : ℏ ≠ 0) : twNormFour ℏ = (twNormTwo ℏ) ^ 2 := by
  rw [twNormFour_def, twNormTwo_def, div_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
  have hpow : (2 : ℝ) ^ ((5 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = (32 : ℝ) := by norm_num
  have hden : (32 : ℝ) * Real.pi ^ 2 * ℏ ^ 2 ≠ 0 := by simp [Real.pi_ne_zero, hℏ]
  rw [div_eq_div_iff hden (by rw [hpow]; exact hden), hpow]

/-- Leading connected spectral coefficient $\mathcal C_{I,\varsigma}^{\mathrm{spec}}(\epsilon)$
(`eq:twSpectralGammaExample`). -/
noncomputable def twSpectralCoeff (ς : ℤ) (ℏ : ℝ) (ε : ℂ) : ℂ :=
  ((twQ ℏ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) ^ 2) * (2 : ℂ) ^ (-2 * ε) * (ℏ : ℂ) ^ (-6 * ε) *
    Complex.exp (-(ς : ℂ) * 2 * Real.pi * Complex.I * ε) *
    Complex.Gamma (1 / 2 - ε) ^ 2 * Complex.Gamma (1 / 2 - 2 * ε) ^ 2

theorem twSpectralCoeff_def (ς : ℤ) (ℏ : ℝ) (ε : ℂ) :
    twSpectralCoeff ς ℏ ε = ((twQ ℏ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) ^ 2) * (2 : ℂ) ^ (-2 * ε) *
      (ℏ : ℂ) ^ (-6 * ε) * Complex.exp (-(ς : ℂ) * 2 * Real.pi * Complex.I * ε) *
      Complex.Gamma (1 / 2 - ε) ^ 2 * Complex.Gamma (1 / 2 - 2 * ε) ^ 2 := rfl

/-- Triple-well four-separation Mellin--Barnes kernel $\mathcal K_\varsigma^{\mathrm{MB}}(s)$
(`eq:twMBKernelExample`). -/
noncomputable def twMBKernel (ς : ℤ) (ℏ : ℝ) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (5 / 2 + 2 * s) * (ℏ : ℂ) ^ (1 / 2 + 6 * s) *
    Complex.exp ((ς : ℂ) * 2 * Real.pi * Complex.I * (1 / 4 + s)) *
    Complex.Gamma (1 / 4 + s) ^ 2 * Complex.Gamma (2 * s) ^ 2

theorem twMBKernel_def (ς : ℤ) (ℏ : ℝ) (s : ℂ) :
    twMBKernel ς ℏ s = (2 : ℂ) ^ (5 / 2 + 2 * s) * (ℏ : ℂ) ^ (1 / 2 + 6 * s) *
      Complex.exp ((ς : ℂ) * 2 * Real.pi * Complex.I * (1 / 4 + s)) *
      Complex.Gamma (1 / 4 + s) ^ 2 * Complex.Gamma (2 * s) ^ 2 := rfl

private theorem exp_odd_mul_pi_I {ς : ℤ} (hς : Odd ς) :
    Complex.exp ((ς : ℂ) * Real.pi * Complex.I) = -1 := by
  obtain ⟨m, rfl⟩ := hς
  rw [show (((2 * m + 1 : ℤ) : ℂ)) * Real.pi * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, Complex.exp_pi_mul_I, one_mul]

/-- **Exact triple-well off-shell match** (`eq:twOffshellMatchExample`): for odd $\varsigma$,
$\hbar > 0$, and $\epsilon \in \mathbb C$, $\mathcal C_{I,\varsigma}^{\mathrm{spec}}(\epsilon) =
-\mathcal N_4 \mathcal K_\varsigma^{\mathrm{MB}}(1/4 - \epsilon)$. -/
theorem twOffshellMatch {ς : ℤ} (hς : Odd ς) {ℏ : ℝ} (hℏ : 0 < ℏ) (ε : ℂ) :
    twSpectralCoeff ς ℏ ε = -(twNormFour ℏ : ℂ) * twMBKernel ς ℏ (1 / 4 - ε) := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  rw [twSpectralCoeff_def, twMBKernel_def, twNormFour_def,
    show (2 : ℂ) ^ (5 / 2 + 2 * (1 / 4 - ε)) = 8 * (2 : ℂ) ^ (-2 * ε) by
      rw [show (5 / 2 : ℂ) + 2 * (1 / 4 - ε) = ((3 : ℕ) : ℂ) + (-2 * ε) by push_cast; ring,
        Complex.cpow_add _ _ two_ne_zero, Complex.cpow_natCast]; norm_num,
    show (ℏ : ℂ) ^ (1 / 2 + 6 * (1 / 4 - ε)) = (ℏ : ℂ) ^ 2 * (ℏ : ℂ) ^ (-6 * ε) by
      rw [show (1 / 2 : ℂ) + 6 * (1 / 4 - ε) = ((2 : ℕ) : ℂ) + (-6 * ε) by push_cast; ring,
        Complex.cpow_add _ _ hℏC, Complex.cpow_natCast],
    show Complex.exp ((ς : ℂ) * 2 * Real.pi * Complex.I * (1 / 4 + (1 / 4 - ε))) =
        -Complex.exp (-(ς : ℂ) * 2 * Real.pi * Complex.I * ε) by
      rw [show (ς : ℂ) * 2 * Real.pi * Complex.I * (1 / 4 + (1 / 4 - ε)) =
          (ς : ℂ) * Real.pi * Complex.I + (-(ς : ℂ) * 2 * Real.pi * Complex.I * ε) by ring,
        Complex.exp_add, exp_odd_mul_pi_I hς, neg_one_mul],
    show (1 / 4 : ℂ) + (1 / 4 - ε) = 1 / 2 - ε by ring,
    show 2 * (1 / 4 - ε) = 1 / 2 - 2 * ε by ring]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hℏC]; ring

/-- The full two-barrier interval $I = [1, 2]$ of the triple well ($0$-based `⟨0, 1⟩`). -/
def twInterval : BarrierInterval 3 := ⟨0, 1, by decide⟩

theorem twInterval_def : twInterval = ⟨0, 1, by decide⟩ := rfl

private theorem twInterval_wells :
    twInterval.leftWell = 0 ∧ twInterval.rightWell = 2 ∧ twInterval.internalWells = {1} := by
  refine ⟨by rw [BarrierInterval.leftWell_def, twInterval_def]; rfl,
    by rw [BarrierInterval.rightWell_def, twInterval_def]; rfl, ?_⟩
  ext v; rw [BarrierInterval.mem_internalWells_iff, twInterval_def]; fin_cases v <;> simp

private theorem twInterval_internalFactor {n : Fin 3 → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) :
    intervalInternalFactor (fun v ↦ weberU .plus (n v)) twInterval =
      weberA n 1 / (1 + weberA n 1) ^ 2 := by
  rw [show (fun v : Fin 3 ↦ weberU .plus (n v)) = localOsc .plus (weberA n) from
      funext fun v ↦ (localOsc_weberA_eq_weberU .plus n v (hcos v)).symm,
    intervalInternalFactor_localOsc .plus (fun v ↦ one_add_weberA_ne_zero (hcos v)) twInterval,
    twInterval_wells.2.2, Finset.prod_singleton]

/-- Triple-well instantiation of Picard--Lefschetz intertwining (`eq:twTensorPLEExample`). -/
theorem tw_intervalPeriodMap_outerPLMap {n : Fin 3 → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) :
    intervalPeriodMap n twInterval (outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle)) =
      connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) twInterval :=
  intervalPeriodMap_outerPLMap hcos twInterval

/-- Triple-well four-term Picard--Lefschetz expansion
$C_I^- = \mathsf K_I - \mathsf K_I u_1 - \mathsf K_I u_3 + \mathsf K_I u_1 u_3$
(`eq:twFourTermsExample`). -/
theorem tw_connectedIntervalCoeff_minus_fourTerms {n : Fin 3 → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) :
    let K : ℂ := weberA n 1 / (1 + weberA n 1) ^ 2
    let u₁ : ℂ := weberA n 0 / (1 + weberA n 0)
    let u₃ : ℂ := weberA n 2 / (1 + weberA n 2)
    connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) twInterval =
      K - K * u₁ - K * u₃ + K * u₁ * u₃ := by
  have hu₁ : weberU .plus (n 0) = weberA n 0 / (1 + weberA n 0) := by
    rw [← localOsc_weberA_eq_weberU .plus n 0 (hcos 0), localOsc_def, lateralWellFactor_def]
    simp [lateralParityMatch_plus]
  have hu₃ : weberU .plus (n 2) = weberA n 2 / (1 + weberA n 2) := by
    rw [← localOsc_weberA_eq_weberU .plus n 2 (hcos 2), localOsc_def, lateralWellFactor_def]
    simp [lateralParityMatch_plus, show Odd (3 : ℕ) by decide]
  rw [← intervalPeriodMap_outerPLMap hcos twInterval, intervalPeriodMap_outerPLMap_fourTerms,
    twInterval_wells.1, twInterval_wells.2.1, twInterval_internalFactor hcos, hu₁, hu₃]; ring

/-- Under reflection symmetry $\mathsf n_1 = \mathsf n_3$, $C_I^+ - C_I^- =
-i \mathsf K_I \tan(\pi \mathsf n_1)$ (`eq:intervalLateralDifference`). -/
theorem tw_connectedIntervalCoeff_sub_symm {n : Fin 3 → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (hsym : n 0 = n 2) :
    connectedIntervalCoeff (fun v ↦ weberU .plus (n v)) twInterval -
      connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) twInterval =
      -Complex.I * (weberA n 1 / (1 + weberA n 1) ^ 2) * Complex.tan (Real.pi * n 0) := by
  rw [connectedIntervalCoeff_weberU_sub hcos twInterval, twInterval_wells.1, twInterval_wells.2.1,
    twInterval_internalFactor hcos, ← hsym]; ring

end TripleWellOffshellAndPL

section TripleWellOuterSplitting

/-- Regular prefactor $g(\epsilon)$ in
$\mathcal C_{I,\varsigma}^{\mathrm{spec}}(\epsilon) = g(\epsilon)\Gamma(1/2 - \epsilon)^2$
(`eq:twSpectralGammaExample`, `eq:twOuterSplitting`). -/
noncomputable def twSpectralPrefactor (ς : ℤ) (ℏ : ℝ) (ε : ℂ) : ℂ :=
  ((twQ ℏ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) ^ 2) * (2 : ℂ) ^ (-2 * ε) * (ℏ : ℂ) ^ (-6 * ε) *
    Complex.exp (-(ς : ℂ) * 2 * Real.pi * Complex.I * ε) * Complex.Gamma (1 / 2 - 2 * ε) ^ 2

theorem twSpectralPrefactor_def (ς : ℤ) (ℏ : ℝ) (ε : ℂ) :
    twSpectralPrefactor ς ℏ ε = ((twQ ℏ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) ^ 2) * (2 : ℂ) ^ (-2 * ε) *
      (ℏ : ℂ) ^ (-6 * ε) * Complex.exp (-(ς : ℂ) * 2 * Real.pi * Complex.I * ε) *
      Complex.Gamma (1 / 2 - 2 * ε) ^ 2 := rfl

/-- Factorization $\mathcal C_{I,\varsigma}^{\mathrm{spec}}(\epsilon) =
g(\epsilon) \Gamma(1/2 - \epsilon)^2$ (`eq:twSpectralGammaExample`, `eq:twOuterSplitting`). -/
theorem twSpectralCoeff_eq_prefactor_mul (ς : ℤ) (ℏ : ℝ) (ε : ℂ) :
    twSpectralCoeff ς ℏ ε = twSpectralPrefactor ς ℏ ε * Complex.Gamma (1 / 2 - ε) ^ 2 := by
  rw [twSpectralCoeff_def, twSpectralPrefactor_def]; ring

/-- Value $\Gamma(-1/2) = -2\sqrt{\pi}$. -/
theorem Gamma_neg_one_half : Complex.Gamma (-(1 / 2 : ℂ)) = -2 * (Real.sqrt Real.pi : ℂ) := by
  have hrec := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring, show Complex.Gamma (1 / 2 : ℂ) =
    (Real.sqrt Real.pi : ℂ) by rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow Real.pi_pos.le]; norm_num] at hrec
  linear_combination 2 * hrec

/-- Value $\Gamma(-1/2)^2 = 4\pi$. -/
theorem Gamma_neg_one_half_sq : Complex.Gamma (-(1 / 2 : ℂ)) ^ 2 = 4 * (Real.pi : ℂ) := by
  rw [Gamma_neg_one_half, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]; ring

/-- Exact value $-g(1/2) = q_{\mathrm{tw}}^2 / (2\pi \hbar^3)$ independent of the odd branch
label $\varsigma$ (`eq:twOuterSplitting`). -/
theorem neg_twSpectralPrefactor_one_half {ς : ℤ} (hς : Odd ς) {ℏ : ℝ} (hℏ : 0 < ℏ) :
    -twSpectralPrefactor ς ℏ (1 / 2) = (twQ ℏ : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (ℏ : ℂ) ^ 3) := by
  rw [twSpectralPrefactor_def,
    show (2 : ℂ) ^ (-2 * (1 / 2 : ℂ)) = (2 : ℂ)⁻¹ by
      rw [show -2 * (1 / 2 : ℂ) = -1 by ring, Complex.cpow_neg_one],
    show (ℏ : ℂ) ^ (-6 * (1 / 2 : ℂ)) = ((ℏ : ℂ) ^ 3)⁻¹ by
      rw [show -6 * (1 / 2 : ℂ) = -((3 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_neg, Complex.cpow_natCast],
    show Complex.exp (-(ς : ℂ) * 2 * Real.pi * Complex.I * (1 / 2)) = -1 by
      rw [show -(ς : ℂ) * 2 * Real.pi * Complex.I * (1 / 2) =
        ((-ς : ℤ) : ℂ) * Real.pi * Complex.I by push_cast; ring]
      exact exp_odd_mul_pi_I hς.neg,
    show (1 / 2 : ℂ) - 2 * (1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Gamma_neg_one_half_sq]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hℏ.ne']; ring

/-- Double-pole residue formula at $\epsilon = 1/2$ for $e^{-T\epsilon} g(\epsilon)
\Gamma(1/2 - \epsilon)^2$ with $g$ analytic at $1/2$ (`eq:twOuterSplitting`). -/
theorem residue_exp_mul_Gamma_half_sub_sq {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (1 / 2)) (T : ℂ) :
    TauCeti.Contour.residue
        (fun ε ↦ Complex.exp (-T * ε) * (g ε * Complex.Gamma (1 / 2 - ε) ^ 2)) (1 / 2) =
      Complex.exp (-T / 2) *
        (-T * g (1 / 2) + deriv g (1 / 2) +
          2 * (Real.eulerMascheroniConstant : ℂ) * g (1 / 2)) := by
  let φ : ℂ → ℂ := fun ε ↦ Complex.exp (-T * ε) * (g ε * Complex.Gamma (3 / 2 - ε) ^ 2)
  have hG32 : AnalyticAt ℂ (fun ε : ℂ ↦ Complex.Gamma (3 / 2 - ε)) (1 / 2) := by
    refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).comp (analyticAt_const.sub analyticAt_id)
    have hre := congrArg Complex.re hm; rw [show (3 / 2 : ℂ) - 1 / 2 = 1 by ring] at hre
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hφ : AnalyticAt ℂ φ (1 / 2) :=
    ((analyticAt_const.mul analyticAt_id).cexp).mul (hg.mul (hG32.pow 2))
  have heq : (fun ε : ℂ ↦ Complex.exp (-T * ε) * (g ε * Complex.Gamma (1 / 2 - ε) ^ 2)) =ᶠ[
      𝓝[≠] (1 / 2)] fun ε ↦ φ ε / (ε - 1 / 2) ^ (1 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 1 / 2)
    have hrec := Complex.Gamma_add_one (1 / 2 - ε) (sub_ne_zero.mpr hε.symm)
    rw [show (1 / 2 : ℂ) - ε + 1 = 3 / 2 - ε by ring] at hrec
    dsimp only [φ]
    rw [show Complex.Gamma (1 / 2 - ε) ^ 2 = Complex.Gamma (3 / 2 - ε) ^ 2 / (ε - 1 / 2) ^ 2 by
      rw [hrec, mul_pow, show (1 / 2 - ε) ^ 2 = (ε - 1 / 2) ^ 2 by ring,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hε))]]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE heq,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hφ 1,
    iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hd_exp : HasDerivAt (fun ε : ℂ ↦ Complex.exp (-T * ε)) (-T * Complex.exp (-T / 2)) (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℂ)).const_mul (-T)).cexp).congr_deriv
      (by dsimp only [id]; rw [show -T * (1 / 2 : ℂ) = -T / 2 by ring]; ring)
  have hG0 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) (3 / 2 - 1 / 2) := by
    convert Complex.hasDerivAt_Gamma_one using 1; norm_num
  have hd_Gsq : HasDerivAt (fun ε : ℂ ↦ Complex.Gamma (3 / 2 - ε) ^ 2)
      (2 * (Real.eulerMascheroniConstant : ℂ)) (1 / 2) :=
    (((hG0.comp (1 / 2) ((hasDerivAt_id (1 / 2 : ℂ)).const_sub (3 / 2 : ℂ))).congr_deriv
      (by ring)).pow 2).congr_deriv (by dsimp only [Function.comp_def]; rw [
        show (3 / 2 : ℂ) - 1 / 2 = 1 by ring, Complex.Gamma_one]; ring)
  exact (hd_exp.mul (hg.differentiableAt.hasDerivAt.mul hd_Gsq)).congr_deriv (by
    dsimp only [Pi.mul_apply]; rw [show (3 / 2 : ℂ) - 1 / 2 = 1 by ring, Complex.Gamma_one,
      show -T * (1 / 2 : ℂ) = -T / 2 by ring]; ring) |>.deriv

private theorem analyticAt_twSpectralPrefactor (ς : ℤ) {ℏ : ℝ} (hℏ : 0 < ℏ) :
    AnalyticAt ℂ (twSpectralPrefactor ς ℏ) (1 / 2) := by
  have hG : AnalyticAt ℂ (fun ε : ℂ ↦ Complex.Gamma (1 / 2 - 2 * ε)) (1 / 2) := by
    refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).comp
      (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id (𝕜 := ℂ) (z := (1 / 2 : ℂ)))))
    have hre := congrArg Complex.re hm; norm_num at hre
    have : 2 * m = 1 := by exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
    omega
  exact ((((analyticAt_const.mul (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id)
      (Or.inl (by norm_num)))).mul (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id)
      (Or.inl (by simpa using hℏ)))).mul (analyticAt_const.mul analyticAt_id).cexp).mul (hG.pow 2))

/-- Shifted partition-function residue contribution at $\epsilon = 1/2$, isolating the
$T^2 e^{-T/2}$ coefficient $q_{\mathrm{tw}}^2 / (2\pi\hbar^3)$ (`eq:twOuterSplitting`). -/
theorem twSpectralCoeff_residue_one_half {ς : ℤ} (hς : Odd ς) {ℏ : ℝ} (hℏ : 0 < ℏ) (T : ℂ) :
    T * TauCeti.Contour.residue
        (fun ε ↦ Complex.exp (-T * ε) * twSpectralCoeff ς ℏ ε) (1 / 2) =
      Complex.exp (-T / 2) *
        (((twQ ℏ : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (ℏ : ℂ) ^ 3)) * T ^ 2 +
          (deriv (twSpectralPrefactor ς ℏ) (1 / 2) +
            2 * (Real.eulerMascheroniConstant : ℂ) * twSpectralPrefactor ς ℏ (1 / 2)) * T) := by
  rw [show (fun ε : ℂ ↦ Complex.exp (-T * ε) * twSpectralCoeff ς ℏ ε) =
      fun ε ↦ Complex.exp (-T * ε) * (twSpectralPrefactor ς ℏ ε * Complex.Gamma (1 / 2 - ε) ^ 2)
      from funext fun ε ↦ by rw [twSpectralCoeff_eq_prefactor_mul],
    residue_exp_mul_Gamma_half_sub_sq (analyticAt_twSpectralPrefactor ς hℏ) T,
    ← neg_twSpectralPrefactor_one_half hς hℏ]; ring

/-- Effective $2 \times 2$ outer-well doublet Hamiltonian (`eq:twOuterSplitting`). -/
noncomputable def twEffHam (δ₁ δ₃ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2 + δ₁, t; t, 1 / 2 + δ₃]

theorem twEffHam_def (δ₁ δ₃ t : ℝ) : twEffHam δ₁ δ₃ t = !![1 / 2 + δ₁, t; t, 1 / 2 + δ₃] := rfl

/-- Trace identity $\tfrac{1}{2}\mathrm{Tr}((H_{\mathrm{eff}} - \tfrac{1}{2} I)^2) =
\tfrac{1}{2}(\delta_1^2 + \delta_3^2) + t^2$ (`eq:twOuterSplitting`). -/
theorem twEffHam_trace_sq (δ₁ δ₃ t : ℝ) :
    (1 / 2 : ℝ) *
        Matrix.trace ((twEffHam δ₁ δ₃ t - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2) =
      (1 / 2 : ℝ) * (δ₁ ^ 2 + δ₃ ^ 2) + t ^ 2 := by
  rw [twEffHam_def, sq, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, smul_eq_mul]; norm_num; ring

/-- At the symmetric point $\delta_1 = \delta_3 = \delta$, $(1, 1)$ and $(1, -1)$ are even/odd
eigenstates of `twEffHam` with eigenvalues $\tfrac{1}{2} + \delta \pm t$ and splitting $2t$
(`eq:twOuterSplitting`). -/
theorem twEffHam_symm_eigenmodes (δ t : ℝ) :
    Matrix.mulVec (twEffHam δ δ t) ![1, 1] = (1 / 2 + δ + t) • ![1, 1] ∧
      Matrix.mulVec (twEffHam δ δ t) ![1, -1] = (1 / 2 + δ - t) • ![1, -1] ∧
      (1 / 2 + δ + t) - (1 / 2 + δ - t) = 2 * t := by
  refine ⟨?_, ?_, by ring⟩
  · ext i; fin_cases i <;>
      simp [twEffHam_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  · ext i; fin_cases i <;>
      (simp [twEffHam_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

/-- Leading outer-well ground-state doublet splitting $\Delta_{\mathrm{out}}$
(`eq:twOuterSplitting`). -/
noncomputable def twOuterSplitting (ℏ : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * ℏ ^ (-(3 / 2 : ℝ)) * twQ ℏ

theorem twOuterSplitting_def (ℏ : ℝ) :
    twOuterSplitting ℏ = Real.sqrt (2 / Real.pi) * ℏ ^ (-(3 / 2 : ℝ)) * twQ ℏ := rfl

/-- Equating $t^2 = -g(1/2) = q_{\mathrm{tw}}^2 / (2\pi\hbar^3)$ gives
$\Delta_{\mathrm{out}} = 2t = \sqrt{2/\pi}\,\hbar^{-3/2} q_{\mathrm{tw}}$
(`eq:twOuterSplitting`). -/
theorem twOuterSplitting_of_coupling_sq {ℏ t : ℝ} (hℏ : 0 < ℏ) (ht : 0 ≤ t)
    (htsq : t ^ 2 = (twQ ℏ) ^ 2 / (2 * Real.pi * ℏ ^ 3)) : 2 * t = twOuterSplitting ℏ := by
  have hnonneg_rhs : 0 ≤ twOuterSplitting ℏ := by rw [twOuterSplitting_def, twQ_def]; positivity
  have hsq : (2 * t) ^ 2 = (twOuterSplitting ℏ) ^ 2 := by
    rw [mul_pow, htsq, twOuterSplitting_def, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le),
      ← Real.rpow_natCast (ℏ ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hℏ.le,
      show (-(3 / 2 : ℝ)) * (2 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hℏ.le, Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, hℏ.ne']
  nlinarith [sq_nonneg (2 * t - twOuterSplitting ℏ), hsq, ht, hnonneg_rhs]

/-- Physical outer-well doublet splitting
$\hbar \Delta_{\mathrm{out}} = \sqrt{2/\pi}\, \hbar^{-1/2} e^{-1/(4\hbar)}$
(`eq:twOuterSplitting`). -/
theorem twOuterSplitting_physical {ℏ : ℝ} (hℏ : 0 < ℏ) :
    ℏ * twOuterSplitting ℏ =
      Real.sqrt (2 / Real.pi) * ℏ ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * ℏ))) := by
  rw [twOuterSplitting_def, twQ_def]
  have hpow : ℏ * ℏ ^ (-(3 / 2 : ℝ)) = ℏ ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ℏ]
    rw [← Real.rpow_add hℏ]; congr 1; norm_num
  calc ℏ * (Real.sqrt (2 / Real.pi) * ℏ ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * ℏ))))
      = Real.sqrt (2 / Real.pi) * (ℏ * ℏ ^ (-(3 / 2 : ℝ))) * Real.exp (-(1 / (4 * ℏ))) := by ring
    _ = Real.sqrt (2 / Real.pi) * ℏ ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * ℏ))) := by rw [hpow]

end TripleWellOuterSplitting

end Papers.arxiv_2610_20006
