module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, "Exact solution of the
   Glauber-Ising model on the finite-length semi-open chain", arXiv:2606.16848 (v2),
   https://arxiv.org/abs/2606.16848, DOI: https://doi.org/10.3390/e28070771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16848.ThetaAndScaling
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Continuum Periodic Glauber–Ising Chain, Continuation Symmetries, and Bulk Limit

Formalization of Section 2.1 (`{\bf 1.}`) and Footnote 4 of Malte Henkel's *Exact solution of the
Glauber-Ising model on the finite-length semi-open chain* (`arXiv:2606.16848v2`), under standard
Lean axioms:

1. **Continuum periodic heat PDE & boundary conditions — Equation (2.1)**:
   `IsPeriodicHeatCorrelator N C` characterizes solutions to $\partial_t C(t; x) =
   \partial_x^2 C(t; x)$ for $t > 0$ subject to $C(t; 0) = C(t; N) = 1$.
2. **Spatial-symmetry continuation & $2N$-periodicity — Equation (2.2)**:
   `PeriodicContinuationSymm N f` captures $f(-x) = 2 - f(x)$ and $f(x) = f(N - x)$, deducing
   $f(0) = f(N) = 1$, $f(x + N) = 2 - f(x)$, and $2N$-periodicity $f(x + 2N) = f(x)$.
3. **Fourier series coefficients on $[-N, N]$ & mode parity — Equation (2.3)**:
   `periodicFourierCoeff N f k` equals $1$ at $k = 0$ and vanishes for every nonzero even mode
   $k = 2m \ne 0$.
4. **Exact Jacobi $\vartheta_3$ integral solution — Equation (2.4)**:
   `periodicCorrelatorAux N C₀ t x` and `periodicCorrelator N C₀ t x := periodicCorrelatorAux
   N C₀ t |x|` satisfy the spatial continuation symmetries when $C_0(N - x') = C_0(x')$, the
   boundary values at $x = 0$ and $x = N$, $2N$-periodicity in $x$, and the 1D heat equation.
5. **Dynamical finite-size scaling function & bulk limit — Equations (2.5)–(2.6) & Footnote 4**:
   for $C_0 \equiv 0$, `periodicCorrelator` reduces to `periodicScalingCorrelator N t x :=
   periodicScalingFn (|x| / √t) (N / √t)`, satisfies the corrected $\vartheta_2$ integral
   representation, and converges as $N \to \infty$ to $\mathrm{erfc}(|x| / (2\sqrt{t}))$ via
   Poisson summation.

## Source correspondence

* Equation (2.1), lines 314–316 (`Glauber-semiouvert.tex`): `IsPeriodicHeatCorrelator`.
* Equation (2.2), lines 324–326 (`Glauber-semiouvert.tex`): `PeriodicContinuationSymm`,
  `PeriodicContinuationSymm.zero_eq`, `PeriodicContinuationSymm.length_eq`,
  `PeriodicContinuationSymm.shift_length`, `PeriodicContinuationSymm.periodic`.
* Equation (2.3), lines 331–334 (`Glauber-semiouvert.tex`): `periodicFourierCoeff`,
  `periodicFourierCoeff_zero`, `periodicFourierCoeff_even`.
* Equation (2.4), lines 336–342 (`Glauber-semiouvert.tex`): `periodicCorrelatorAux`,
  `periodicCorrelator`, `periodicContinuationSymm_periodicCorrelatorAux`,
  `isPeriodicHeatCorrelator_periodicCorrelatorAux`.
* Equations (2.5)–(2.6) and Footnote 4, lines 349–360, 477–478 (`Glauber-semiouvert.tex`):
  `periodicScalingFn`, `periodicScalingCorrelator`,
  `periodicCorrelator_zero_init_eq_periodicScalingCorrelator`,
  `periodicScalingCorrelator_eq_one_sub_two_mul_integral_jacobiThetaTwo`,
  `tendsto_periodicScalingCorrelator_atTop`.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped Real Interval

namespace Papers.arxiv_2606_16848

/-! ### 1. Continuum Periodic Heat PDE and Boundary Conditions (Equation (2.1)) -/

section PeriodicHeatPDE

/-- **Equation (2.1)**: Continuum periodic correlation function $C(t; x)$ on $[0, N]$,
satisfying the 1D heat equation $\partial_t C(t; x) = \partial_x^2 C(t; x)$ for all $t > 0$
and $x \in \mathbb{R}$, together with the boundary conditions $C(t; 0) = C(t; N) = 1$. -/
@[expose] def IsPeriodicHeatCorrelator (N : ℝ) (C : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → ∀ x : ℝ,
    DifferentiableAt ℝ (fun z ↦ C t z) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C t z) y) x ∧
    HasDerivAt (fun s ↦ C s x) (deriv (fun y ↦ deriv (fun z ↦ C t z) y) x) t) ∧
  (∀ t : ℝ, 0 < t → C t 0 = 1 ∧ C t N = 1)

/-- Definitional unfolding of `IsPeriodicHeatCorrelator`. -/
lemma isPeriodicHeatCorrelator_def (N : ℝ) (C : ℝ → ℝ → ℝ) :
    IsPeriodicHeatCorrelator N C ↔
      (∀ t : ℝ, 0 < t → ∀ x : ℝ,
        DifferentiableAt ℝ (fun z ↦ C t z) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C t z) y) x ∧
        HasDerivAt (fun s ↦ C s x) (deriv (fun y ↦ deriv (fun z ↦ C t z) y) x) t) ∧
      (∀ t : ℝ, 0 < t → C t 0 = 1 ∧ C t N = 1) := Iff.rfl

/-- Characterization of `IsPeriodicHeatCorrelator`. -/
lemma isPeriodicHeatCorrelator_iff (N : ℝ) (C : ℝ → ℝ → ℝ) :
    IsPeriodicHeatCorrelator N C ↔
      (∀ t : ℝ, 0 < t → ∀ x : ℝ,
        DifferentiableAt ℝ (fun z ↦ C t z) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C t z) y) x ∧
        HasDerivAt (fun s ↦ C s x) (deriv (fun y ↦ deriv (fun z ↦ C t z) y) x) t) ∧
      (∀ t : ℝ, 0 < t → C t 0 = 1 ∧ C t N = 1) := Iff.rfl

example (N : ℝ) : ¬ IsPeriodicHeatCorrelator N (fun _ x ↦ if x = 0 ∨ x = N then 1 else 0) := by
  rintro ⟨h, -⟩; obtain ⟨δ, hδ, h'⟩ := Metric.mem_nhds_iff.mp
    ((h 1 one_pos 0).1.continuousAt
      (Ioi_mem_nhds (by simp : (0 : ℝ) < if (0 : ℝ) = 0 ∨ (0 : ℝ) = N then (1 : ℝ) else 0)))
  have hz := @h' (if 0 < N then -(δ / 2) else δ / 2) (by
    split_ifs <;> simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ)
  simp only [Set.mem_preimage, Set.mem_Ioi] at hz
  split_ifs at hz with _ h2 h3 <;> [rcases h2 with h2 | h2; skip; rcases h3 with h3 | h3; skip] <;>
    linarith

end PeriodicHeatPDE

/-! ### 2. Spatial-Symmetry Continuation and $2N$-Periodicity (Equation (2.2)) -/

section ContinuationSymmetry

/-- **Equation (2.2)**: Spatial analytic-continuation symmetries $f(-x) = 2 - f(x)$ and
$f(x) = f(N - x)$ encoding the periodic boundary constraints $f(0) = f(N) = 1$. -/
@[expose] def PeriodicContinuationSymm (N : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, f (-x) = 2 - f x) ∧ (∀ x : ℝ, f x = f (N - x))

/-- Definitional unfolding of `PeriodicContinuationSymm`. -/
lemma periodicContinuationSymm_def (N : ℝ) (f : ℝ → ℝ) :
    PeriodicContinuationSymm N f ↔
      (∀ x : ℝ, f (-x) = 2 - f x) ∧ (∀ x : ℝ, f x = f (N - x)) := Iff.rfl

/-- Characterization of `PeriodicContinuationSymm`. -/
@[simp]
lemma periodicContinuationSymm_iff (N : ℝ) (f : ℝ → ℝ) :
    PeriodicContinuationSymm N f ↔
      (∀ x : ℝ, f (-x) = 2 - f x) ∧ (∀ x : ℝ, f x = f (N - x)) := Iff.rfl

/-- The antisymmetry $f(-x) = 2 - f(x)$ forces $f(0) = 1$. -/
theorem PeriodicContinuationSymm.zero_eq {N : ℝ} {f : ℝ → ℝ}
    (hf : PeriodicContinuationSymm N f) : f 0 = 1 := by
  have h := hf.1 0
  simp only [neg_zero] at h
  linarith

/-- Combining $f(x) = f(N - x)$ with $f(0) = 1$ forces $f(N) = 1$. -/
theorem PeriodicContinuationSymm.length_eq {N : ℝ} {f : ℝ → ℝ}
    (hf : PeriodicContinuationSymm N f) : f N = 1 := by
  have h := hf.2 N
  simp only [sub_self] at h
  linarith [hf.zero_eq]

/-- Half-period reflection $f(x + N) = 2 - f(x)$. -/
theorem PeriodicContinuationSymm.shift_length {N : ℝ} {f : ℝ → ℝ}
    (hf : PeriodicContinuationSymm N f) (x : ℝ) : f (x + N) = 2 - f x := by
  have h1 := hf.2 (x + N)
  have h2 := hf.1 x
  have hsub : N - (x + N) = -x := by ring
  rw [hsub, h2] at h1
  exact h1

/-- **Equation (2.2)**: Spatial $2N$-periodicity $f(x + 2N) = f(x)$. -/
theorem PeriodicContinuationSymm.periodic {N : ℝ} {f : ℝ → ℝ}
    (hf : PeriodicContinuationSymm N f) (x : ℝ) : f (x + 2 * N) = f x := by
  have hadd : x + 2 * N = (x + N) + N := by ring
  rw [hadd, hf.shift_length, hf.shift_length]
  ring

end ContinuationSymmetry

/-! ### 3. Fourier Series Coefficients on $[-N, N]$ and Mode Parity (Equation (2.3)) -/

section FourierModes

/-- **Equation (2.3)**: Fourier coefficient
$\widetilde{f}(k) = \frac{1}{2N} \int_{-N}^{N} f(x)\, e^{-i \pi k x / N}\, \mathrm{d}x$. -/
@[expose] noncomputable def periodicFourierCoeff (N : ℝ) (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  (1 / (2 * (N : ℂ))) *
    ∫ x in (-N)..N, (f x : ℂ) * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ))

/-- Definitional unfolding of `periodicFourierCoeff`. -/
lemma periodicFourierCoeff_def (N : ℝ) (f : ℝ → ℝ) (k : ℤ) :
    periodicFourierCoeff N f k =
      (1 / (2 * (N : ℂ))) *
        ∫ x in (-N)..N,
          (f x : ℂ) * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ)) := rfl

/-- Evaluation of `periodicFourierCoeff`. -/
@[simp]
lemma periodicFourierCoeff_apply (N : ℝ) (f : ℝ → ℝ) (k : ℤ) :
    periodicFourierCoeff N f k =
      (1 / (2 * (N : ℂ))) *
        ∫ x in (-N)..N,
          (f x : ℂ) * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ)) := rfl

/-- The zeroth Fourier mode of any $2N$-continued function satisfying `PeriodicContinuationSymm`
equals $1$. -/
theorem periodicFourierCoeff_zero {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume (-N) N) (hf : PeriodicContinuationSymm N f) :
    periodicFourierCoeff N f 0 = 1 := by
  rw [periodicFourierCoeff_apply]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal]
  have hint1 : IntervalIntegrable f volume (-N) 0 :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (by simp [hN.le]))
  have hint2 : IntervalIntegrable f volume 0 N :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (by simp [hN.le]))
  have hsplit : (∫ x in (-N)..N, f x) = (∫ x in (-N)..0, f x) + ∫ x in (0 : ℝ)..N, f x :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hneg : (∫ x in (-N)..0, f x) = ∫ x in (0 : ℝ)..N, f (-x) := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := N)
    simpa only [neg_zero] using h.symm
  have hint_neg : IntervalIntegrable (fun x ↦ f (-x)) volume 0 N := by
    have h := hint1.comp_sub_left 0
    simpa only [zero_sub, neg_neg, neg_zero] using h.symm
  have hsum : (∫ x in (-N)..N, f x) = 2 * N := by
    rw [hsplit, hneg, ← intervalIntegral.integral_add hint_neg hint2]
    have hcongr : (∫ x in (0 : ℝ)..N, (f (-x) + f x)) = ∫ _ in (0 : ℝ)..N, (2 : ℝ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hf.1 x]
      ring
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hsum]
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hN0]

private lemma intervalIntegral_exp_fourier_eq_zero {N : ℝ} (hN : 0 < N) {k : ℤ} (hk0 : k ≠ 0) :
    (∫ x in (-N)..N,
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ))) = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := -Complex.I * (Real.pi : ℂ) * (k : ℂ) / (N : ℂ)
  have hc0 : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hpi) hkC) hN0
  have hderiv : ∀ x ∈ [[(-N), N]],
      HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c)
        (Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
    refine (h2.div_const c).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hc0]
    congr 1
    dsimp only [c]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ)))
      volume (-N) N := by
    refine Continuous.intervalIntegrable ?_ (-N) N
    refine Complex.continuous_exp.comp ?_
    exact (((continuous_const.mul continuous_const).mul continuous_const).mul
      Complex.continuous_ofReal).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : c * (N : ℂ) = -(k : ℂ) * (Real.pi : ℂ) * Complex.I := by
    dsimp only [c]; field_simp [hN0]
  have hneg : c * ((-N : ℝ) : ℂ) = (k : ℂ) * (Real.pi : ℂ) * Complex.I := by
    dsimp only [c]; push_cast; field_simp [hN0]
  rw [hpos, hneg]
  have hexp_eq : Complex.exp (-(k : ℂ) * (Real.pi : ℂ) * Complex.I) =
      Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) := by
    have hshift : -(k : ℂ) * (Real.pi : ℂ) * Complex.I =
        (k : ℂ) * (Real.pi : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq, sub_self]

/-- Every nonzero even Fourier mode $\widetilde{f}(2m)$ ($m \ne 0$) of a function satisfying
`PeriodicContinuationSymm` vanishes identically. -/
theorem periodicFourierCoeff_even {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume (-N) N) (hf : PeriodicContinuationSymm N f)
    {k : ℤ} (hk0 : k ≠ 0) (hkeven : Even k) :
    periodicFourierCoeff N f k = 0 := by
  rw [periodicFourierCoeff_apply]
  suffices hzero : (∫ x in (-N)..N,
      (f x : ℂ) * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ))) = 0 by
    rw [hzero, mul_zero]
  set e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / (N : ℂ))
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp
      ((((continuous_const.mul continuous_const).mul continuous_const).mul
        Complex.continuous_ofReal).div_const _)
  have hintC : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ)) volume (-N) N :=
    ⟨Complex.ofRealCLM.integrable_comp hint.1, Complex.ofRealCLM.integrable_comp hint.2⟩
  have hint_fe : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ) * e x) volume (-N) N :=
    hintC.mul_continuousOn he_cont.continuousOn
  have hint_e : IntervalIntegrable e volume (-N) N := he_cont.intervalIntegrable (-N) N
  have hsub1 : (∫ x in (-N)..N, (f x : ℂ) * e x) =
      ∫ x in (-N)..N, ((f x - 1 : ℝ) : ℂ) * e x := by
    have hdiff : (∫ x in (-N)..N, ((f x : ℂ) * e x - e x)) =
        (∫ x in (-N)..N, (f x : ℂ) * e x) - ∫ x in (-N)..N, e x :=
      intervalIntegral.integral_sub hint_fe hint_e
    rw [intervalIntegral_exp_fourier_eq_zero hN hk0, sub_zero] at hdiff
    rw [← hdiff]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast
    ring
  rw [hsub1]
  set g : ℝ → ℂ := fun x ↦ ((f x - 1 : ℝ) : ℂ) * e x
  have hg_int : IntervalIntegrable g volume (-N) N := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ) - 1) volume (-N) N :=
      hintC.sub (intervalIntegrable_const (c := (1 : ℂ)))
    exact (h1.mul_continuousOn he_cont.continuousOn).congr fun x _ ↦ by
      dsimp only [g]; push_cast; ring
  have hg1 : IntervalIntegrable g volume (-N) 0 :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_left (by simp [hN.le]))
  have hg2 : IntervalIntegrable g volume 0 N :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_right (by simp [hN.le]))
  have hsplit : (∫ x in (-N)..N, g x) = (∫ x in (-N)..0, g x) + ∫ x in (0 : ℝ)..N, g x :=
    (intervalIntegral.integral_add_adjacent_intervals hg1 hg2).symm
  have hneg : (∫ x in (-N)..0, g x) = ∫ x in (0 : ℝ)..N, g (-x) := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := N)
    simpa only [neg_zero] using h.symm
  have hg1_neg : IntervalIntegrable (fun x ↦ g (-x)) volume 0 N := by
    have h := hg1.comp_sub_left 0
    simpa only [zero_sub, neg_neg, neg_zero] using h.symm
  set h : ℝ → ℂ := fun x ↦ ((f x - 1 : ℝ) : ℂ) * (e x - e (-x))
  have hfold : (∫ x in (-N)..N, g x) = ∫ x in (0 : ℝ)..N, h x := by
    rw [hsplit, hneg, ← intervalIntegral.integral_add hg1_neg hg2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [g, h]
    have hfneg : ((f (-x) - 1 : ℝ) : ℂ) = -((f x - 1 : ℝ) : ℂ) := by
      rw [hf.1 x]
      push_cast
      ring
    rw [hfneg]
    ring
  rw [hfold]
  have hh_int : IntervalIntegrable h volume 0 N :=
    (hg1_neg.add hg2).congr fun x _ ↦ by
      dsimp only [g, h]
      have hfneg : ((f (-x) - 1 : ℝ) : ℂ) = -((f x - 1 : ℝ) : ℂ) := by
        rw [hf.1 x]; push_cast; ring
      rw [hfneg]; ring
  have hrefl : (∫ x in (0 : ℝ)..N, h x) = ∫ x in (0 : ℝ)..N, h (N - x) := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := h) (a := 0) (b := N) N
    simpa only [sub_zero, sub_self] using hsub.symm
  obtain ⟨m, rfl⟩ := hkeven
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have he_refl1 : ∀ x : ℝ, e (N - x) = e (-x) := by
    intro x
    dsimp only [e]
    have harg : -Complex.I * (Real.pi : ℂ) * ((m + m : ℤ) : ℂ) * ((N - x : ℝ) : ℂ) / (N : ℂ) =
        -Complex.I * (Real.pi : ℂ) * ((m + m : ℤ) : ℂ) * ((-x : ℝ) : ℂ) / (N : ℂ) +
          (-m : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hN0]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he_refl2 : ∀ x : ℝ, e (-(N - x)) = e x := by
    intro x
    dsimp only [e]
    have harg : -Complex.I * (Real.pi : ℂ) * ((m + m : ℤ) : ℂ) * ((-(N - x) : ℝ) : ℂ) / (N : ℂ) =
        -Complex.I * (Real.pi : ℂ) * ((m + m : ℤ) : ℂ) * (x : ℂ) / (N : ℂ) +
          (m : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hN0]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hanti : ∀ x : ℝ, h (N - x) = -h x := by
    intro x
    dsimp only [h]
    rw [← hf.2 x, he_refl1 x, he_refl2 x]
    ring
  have hsum_zero : (∫ x in (0 : ℝ)..N, h x) + (∫ x in (0 : ℝ)..N, h x) = 0 := by
    conv_lhs => rhs; rw [hrefl]
    have hh_sub : IntervalIntegrable (fun x ↦ h (N - x)) volume 0 N := by
      have hc := (hh_int.comp_sub_left N).symm
      simpa only [sub_zero, sub_self] using hc
    rw [← intervalIntegral.integral_add hh_int hh_sub]
    have hcongr : (∫ x in (0 : ℝ)..N, (h x + h (N - x))) = ∫ _ in (0 : ℝ)..N, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hanti x, add_neg_cancel]
    rw [hcongr, intervalIntegral.integral_zero]
  exact add_self_eq_zero.mp hsum_zero

end FourierModes

/-! ### 4. Exact Jacobi $\vartheta_3$ Integral Solution (Equation (2.4)) -/

section PeriodicHeatSolution

/-- **Equation (2.4) (analytically continued)**: exact spatial-continuation solution to the
periodic continuum heat equation on $[-N, N]$ before restricting to $x \mapsto |x|$. -/
@[expose] noncomputable def periodicCorrelatorAux (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / (2 * N)) *
    ∫ x' in (0 : ℝ)..N,
      (2 * jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
          (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) +
        C₀ x' *
          (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
              (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) -
            jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / N ^ 2))))

/-- Definitional unfolding of `periodicCorrelatorAux`. -/
lemma periodicCorrelatorAux_def (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    periodicCorrelatorAux N C₀ t x =
      (1 / (2 * N)) *
        ∫ x' in (0 : ℝ)..N,
          (2 * jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) +
            C₀ x' *
              (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
                  (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) -
                jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
                  (Real.exp (-Real.pi ^ 2 * t / N ^ 2)))) := rfl

/-- Evaluation of `periodicCorrelatorAux`. -/
@[simp]
lemma periodicCorrelatorAux_apply (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    periodicCorrelatorAux N C₀ t x =
      (1 / (2 * N)) *
        ∫ x' in (0 : ℝ)..N,
          (2 * jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) +
            C₀ x' *
              (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
                  (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) -
                jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
                  (Real.exp (-Real.pi ^ 2 * t / N ^ 2)))) := rfl

/-- **Equation (2.4) (physical correlator)**: physical continuum correlation function obtained
by substituting $x \mapsto |x|$ in `periodicCorrelatorAux`. -/
@[expose] noncomputable def periodicCorrelator (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  periodicCorrelatorAux N C₀ t |x|

/-- Definitional unfolding of `periodicCorrelator`. -/
lemma periodicCorrelator_def (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    periodicCorrelator N C₀ t x = periodicCorrelatorAux N C₀ t |x| := rfl

/-- Evaluation of `periodicCorrelator`. -/
@[simp]
lemma periodicCorrelator_apply (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    periodicCorrelator N C₀ t x = periodicCorrelatorAux N C₀ t |x| := rfl

private noncomputable def heatFreq (N : ℝ) (n : ℕ) : ℝ :=
  Real.pi * ((n + 1 : ℕ) : ℝ) / N

private noncomputable def thetaHeatKernel (N t u : ℝ) : ℝ :=
  jacobiThetaThree (Real.pi / 2 * (u / N)) (Real.exp (-Real.pi ^ 2 * t / N ^ 2))

private lemma jacobiThetaThree_pi_sub (z q : ℝ) :
    jacobiThetaThree (Real.pi - z) q = jacobiThetaThree z q := by
  rw [← jacobiThetaThree_neg_left, show -(Real.pi - z) = (z - Real.pi) by ring,
    ← jacobiThetaThree_add_pi (z - Real.pi) q]
  congr 1
  ring

private lemma continuous_thetaHeatKernel_snd {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    Continuous (thetaHeatKernel N t) := by
  have hX : 0 < Real.pi * t / N ^ 2 := by positivity
  have hc := (continuous_jacobiThetaThree_exp_neg_pi_mul hX).comp
    (show Continuous fun u : ℝ ↦ Real.pi / 2 * (u / N) by fun_prop)
  refine hc.congr fun u ↦ ?_
  dsimp only [thetaHeatKernel, Function.comp_apply]
  congr 2
  ring

private lemma integral_jacobiThetaThree_zero_two {s : ℝ} (hs : 0 < s) :
    (∫ w in (0 : ℝ)..(2 : ℝ),
      jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s))) = 2 := by
  have hpi : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hcont : Continuous fun w : ℝ ↦
      jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s)) := by
    have hc := (continuous_jacobiTheta₂Cos hpi).comp (show Continuous fun w : ℝ ↦ w / 2 by fun_prop)
    exact hc.congr fun w ↦ (jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs w).symm
  have hint : IntervalIntegrable
      (fun w : ℝ ↦ jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s)))
      volume 0 2 := hcont.intervalIntegrable 0 2
  have hsplit : (∫ w in (0 : ℝ)..(2 : ℝ),
      jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s))) =
      (∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s))) +
      ∫ w in (1 : ℝ)..(2 : ℝ),
        jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))).symm
  have h12 : (∫ w in (1 : ℝ)..(2 : ℝ),
      jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s))) =
      ∫ v in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * v) (Real.exp (-Real.pi ^ 2 * s)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun w ↦ jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s)))
      (a := (1 : ℝ)) (b := (2 : ℝ)) (2 : ℝ)
    simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have harg : Real.pi / 2 * (2 - v) = Real.pi - Real.pi / 2 * v := by ring
    rw [harg, jacobiThetaThree_pi_sub]
  rw [hsplit, h12, integral_jacobiThetaThree_zero_one hs]
  norm_num

private lemma intervalIntegral_thetaHeatKernel_neg_to_pos {N t x : ℝ} (hN : 0 < N) (ht : 0 < t) :
    (∫ u in (-N)..N, thetaHeatKernel N t (x + u)) = 2 * N := by
  set s : ℝ := t / N ^ 2
  have hs : 0 < s := by positivity
  set f : ℝ → ℝ := fun w ↦ jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * s))
  have hf_per : Function.Periodic f 2 := by
    intro w
    dsimp only [f]
    have harg : Real.pi / 2 * (w + 2) = Real.pi / 2 * w + Real.pi := by ring
    rw [harg, jacobiThetaThree_add_pi]
  have hcongr_in : (∫ u in (-N)..N, thetaHeatKernel N t (x + u)) =
      ∫ u in (-N)..N, f (N⁻¹ * u + x / N) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [thetaHeatKernel, f, s]
    congr 2 <;> ring
  rw [hcongr_in]
  have hsub1 := intervalIntegral.integral_comp_mul_add (f := f) (a := -N) (b := N)
    (inv_ne_zero hN.ne') (x / N)
  rw [hsub1, smul_eq_mul, inv_inv]
  have ha : N⁻¹ * (-N) + x / N = (x - N) / N := by field_simp [hN.ne']; ring
  have hb : N⁻¹ * N + x / N = (x - N) / N + 2 := by field_simp [hN.ne']; ring
  rw [ha, hb]
  have hper_eq : (∫ y in ((x - N) / N)..((x - N) / N + 2), f y) =
      ∫ y in (0 : ℝ)..(2 : ℝ), f y := by
    conv_rhs => rw [show (2 : ℝ) = 0 + 2 by norm_num]
    exact hf_per.intervalIntegral_add_eq ((x - N) / N) 0
  rw [hper_eq, integral_jacobiThetaThree_zero_two hs]
  ring

/-- Antisymmetry $C(t; -x) = 2 - C(t; x)$ holds for any interval-integrable initial data
$C_0$ on $[0, N]$. -/
theorem periodicCorrelatorAux_neg {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    periodicCorrelatorAux N C₀ t (-x) = 2 - periodicCorrelatorAux N C₀ t x := by
  have hk_cont := continuous_thetaHeatKernel_snd hN ht
  set kp : ℝ → ℝ := fun x' ↦ thetaHeatKernel N t (x + x')
  set km : ℝ → ℝ := fun x' ↦ thetaHeatKernel N t (x - x')
  have hkp_cont : Continuous kp := hk_cont.comp (continuous_const.add continuous_id)
  have hkm_cont : Continuous km := hk_cont.comp (continuous_const.sub continuous_id)
  have hkp_int : IntervalIntegrable kp volume 0 N := hkp_cont.intervalIntegrable 0 N
  have hkm_int : IntervalIntegrable km volume 0 N := hkm_cont.intervalIntegrable 0 N
  have hc_int : IntervalIntegrable (fun x' ↦ C₀ x' * (km x' - kp x')) volume 0 N :=
    hC₀.mul_continuousOn (hkm_cont.sub hkp_cont).continuousOn
  have haux_pos : periodicCorrelatorAux N C₀ t x =
      (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, (2 * kp x' + C₀ x' * (km x' - kp x')) := rfl
  have haux_neg : periodicCorrelatorAux N C₀ t (-x) =
      (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, (2 * km x' - C₀ x' * (km x' - kp x')) := by
    rw [periodicCorrelatorAux_apply]
    congr 1
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    have h1 : thetaHeatKernel N t (-x + x') = km x' := by
      dsimp only [thetaHeatKernel, km]
      rw [show Real.pi / 2 * ((-x + x') / N) = -(Real.pi / 2 * ((x - x') / N)) by ring,
        jacobiThetaThree_neg_left]
    have h2 : thetaHeatKernel N t (-x - x') = kp x' := by
      dsimp only [thetaHeatKernel, kp]
      rw [show Real.pi / 2 * ((-x - x') / N) = -(Real.pi / 2 * ((x + x') / N)) by ring,
        jacobiThetaThree_neg_left]
    change 2 * thetaHeatKernel N t (-x + x') +
        C₀ x' * (thetaHeatKernel N t (-x - x') - thetaHeatKernel N t (-x + x')) = _
    rw [h1, h2]
    ring
  have hsum_int :
      periodicCorrelatorAux N C₀ t (-x) + periodicCorrelatorAux N C₀ t x = 2 := by
    rw [haux_neg, haux_pos, ← mul_add, ← intervalIntegral.integral_add
      ((hkm_int.const_mul 2).sub hc_int) ((hkp_int.const_mul 2).add hc_int)]
    have hcongr :
        (∫ x' in (0 : ℝ)..N,
          ((2 * km x' - C₀ x' * (km x' - kp x')) +
            (2 * kp x' + C₀ x' * (km x' - kp x')))) =
          2 * ((∫ x' in (0 : ℝ)..N, km x') + ∫ x' in (0 : ℝ)..N, kp x') := by
      have h1 : (∫ x' in (0 : ℝ)..N,
          ((2 * km x' - C₀ x' * (km x' - kp x')) +
            (2 * kp x' + C₀ x' * (km x' - kp x')))) =
          ∫ x' in (0 : ℝ)..N, 2 * (km x' + kp x') := by
        refine intervalIntegral.integral_congr fun x' _ ↦ by ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hkm_int hkp_int]
    rw [hcongr]
    have hkm_neg : (∫ x' in (0 : ℝ)..N, km x') = ∫ u in (-N)..0, kp u := by
      have h := intervalIntegral.integral_comp_neg (f := kp) (a := (0 : ℝ)) (b := N)
      simp only [neg_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [km, kp]
      congr 1
    rw [hkm_neg, intervalIntegral.integral_add_adjacent_intervals
      (hkp_cont.intervalIntegrable (-N) 0) hkp_int]
    dsimp only [kp]
    rw [intervalIntegral_thetaHeatKernel_neg_to_pos hN ht]
    field_simp [hN.ne']
  linarith

/-- Reflection symmetry $C(t; N - x) = C(t; x)$ holds whenever $C_0(N - x') = C_0(x')$. -/
theorem periodicCorrelatorAux_length_sub {N : ℝ} (hN : 0 < N) (C₀ : ℝ → ℝ)
    (hC₀_symm : ∀ x' : ℝ, C₀ (N - x') = C₀ x') (t x : ℝ) :
    periodicCorrelatorAux N C₀ t (N - x) = periodicCorrelatorAux N C₀ t x := by
  rw [periodicCorrelatorAux_apply, periodicCorrelatorAux_apply]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun u ↦
      2 * jacobiThetaThree (Real.pi / 2 * ((N - x + u) / N))
          (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) +
        C₀ u *
          (jacobiThetaThree (Real.pi / 2 * ((N - x - u) / N))
              (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) -
            jacobiThetaThree (Real.pi / 2 * ((N - x + u) / N))
              (Real.exp (-Real.pi ^ 2 * t / N ^ 2))))
    (a := (0 : ℝ)) (b := N) N
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have h1 : Real.pi / 2 * ((N - x + (N - u)) / N) =
      Real.pi - Real.pi / 2 * ((x + u) / N) := by
    field_simp [hN.ne']; ring
  have h2 : Real.pi / 2 * ((N - x - (N - u)) / N) =
      -(Real.pi / 2 * ((x - u) / N)) := by
    field_simp [hN.ne']; ring
  rw [h1, h2, jacobiThetaThree_pi_sub, jacobiThetaThree_neg_left, hC₀_symm u]

/-- **Equation (2.2) for Eq. (2.4)**: if $C_0$ is interval-integrable on $[0, N]$ and symmetric
under $x' \mapsto N - x'$, then `periodicCorrelatorAux N C₀ t` satisfies
`PeriodicContinuationSymm N` for every $t > 0$. -/
theorem periodicContinuationSymm_periodicCorrelatorAux {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) (hC₀_symm : ∀ x' : ℝ, C₀ (N - x') = C₀ x')
    {t : ℝ} (ht : 0 < t) :
    PeriodicContinuationSymm N (periodicCorrelatorAux N C₀ t) :=
  ⟨periodicCorrelatorAux_neg hN hC₀ ht,
    fun x ↦ (periodicCorrelatorAux_length_sub hN C₀ hC₀_symm t x).symm⟩

/-- Boundary condition $C(t; 0) = 1$ for the physical correlator. -/
theorem periodicCorrelator_zero {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) {t : ℝ} (ht : 0 < t) :
    periodicCorrelator N C₀ t 0 = 1 := by
  rw [periodicCorrelator_apply, abs_zero]
  have h := periodicCorrelatorAux_neg hN hC₀ ht 0
  simp only [neg_zero] at h
  linarith

/-- Boundary condition $C(t; N) = 1$ for the physical correlator. -/
theorem periodicCorrelator_length {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) (hC₀_symm : ∀ x' : ℝ, C₀ (N - x') = C₀ x')
    {t : ℝ} (ht : 0 < t) :
    periodicCorrelator N C₀ t N = 1 := by
  rw [periodicCorrelator_apply, abs_of_pos hN]
  exact (periodicContinuationSymm_periodicCorrelatorAux hN hC₀ hC₀_symm ht).length_eq

/-- Spatial $2N$-periodicity $C(t; x + 2N) = C(t; x)$ of `periodicCorrelatorAux`. -/
theorem periodicCorrelatorAux_periodic {N : ℝ} (hN : 0 < N) (C₀ : ℝ → ℝ) (t x : ℝ) :
    periodicCorrelatorAux N C₀ t (x + 2 * N) = periodicCorrelatorAux N C₀ t x := by
  rw [periodicCorrelatorAux_apply, periodicCorrelatorAux_apply]
  congr 1
  refine intervalIntegral.integral_congr fun x' _ ↦ ?_
  have h1 : Real.pi / 2 * ((x + 2 * N + x') / N) =
      Real.pi / 2 * ((x + x') / N) + Real.pi := by
    field_simp [hN.ne']; ring
  have h2 : Real.pi / 2 * ((x + 2 * N - x') / N) =
      Real.pi / 2 * ((x - x') / N) + Real.pi := by
    field_simp [hN.ne']; ring
  rw [h1, h2, jacobiThetaThree_add_pi, jacobiThetaThree_add_pi]

private noncomputable def thetaHeatKernelDt (N t u : ℝ) : ℝ :=
  -2 * ∑' n : ℕ,
    (heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.cos (heatFreq N n * u)

private noncomputable def thetaHeatKernelDx (N t u : ℝ) : ℝ :=
  -2 * ∑' n : ℕ,
    heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.sin (heatFreq N n * u)

private lemma thetaHeatKernel_eq_one_add_two_mul_tsum {N : ℝ} (hN : 0 < N) (t u : ℝ) :
    thetaHeatKernel N t u =
      1 + 2 * ∑' n : ℕ,
        Real.exp (-(heatFreq N n) ^ 2 * t) * Real.cos (heatFreq N n * u) := by
  rw [thetaHeatKernel, jacobiThetaThree_eq_one_add_two_mul_tsum]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 1
  · congr 1
    dsimp only [heatFreq]
    push_cast
    field_simp [hN.ne']
  · congr 1
    dsimp only [heatFreq]
    push_cast
    field_simp [hN.ne']

private lemma summable_heatFreq_pow_mul_exp {N t₀ : ℝ} (hN : 0 < N) (ht₀ : 0 < t₀) (k : ℕ) :
    Summable fun n : ℕ ↦ (heatFreq N n) ^ k * Real.exp (-(heatFreq N n) ^ 2 * (t₀ / 2)) := by
  have hb : 0 < 2 * N ^ 2 / (Real.pi ^ 2 * t₀) := by positivity
  have hz := Real.summable_abs_pow_mul_exp_neg_sub_sq_div k 0 hb
  have hnat : Summable fun n : ℕ ↦
      |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ k *
        Real.exp (-((((n + 1 : ℕ) : ℤ) : ℝ) - 0) ^ 2 / (2 * N ^ 2 / (Real.pi ^ 2 * t₀))) :=
    hz.comp_injective (fun a b h ↦ by omega)
  have hscale := hnat.mul_left ((Real.pi / N) ^ k)
  refine hscale.congr fun n ↦ ?_
  have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Int.cast_natCast, sub_zero, abs_of_nonneg hpos]
  have h1 : (Real.pi / N) ^ k * ((n + 1 : ℕ) : ℝ) ^ k = (heatFreq N n) ^ k := by
    dsimp only [heatFreq]; rw [← mul_pow]; congr 1; ring
  have h2 : -((n + 1 : ℕ) : ℝ) ^ 2 / (2 * N ^ 2 / (Real.pi ^ 2 * t₀)) =
      -(heatFreq N n) ^ 2 * (t₀ / 2) := by
    dsimp only [heatFreq]; field_simp [hN.ne', Real.pi_ne_zero, ht₀.ne']
  rw [← mul_assoc, h1, h2]

private lemma exp_neg_heatFreq_sq_le {N t₀ s : ℝ} (hs : t₀ / 2 ≤ s) (n : ℕ) :
    Real.exp (-(heatFreq N n) ^ 2 * s) ≤ Real.exp (-(heatFreq N n) ^ 2 * (t₀ / 2)) := by
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (heatFreq N n) ^ 2 := sq_nonneg _
  nlinarith

private lemma hasDerivAt_thetaHeatKernel_fst {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun s ↦ thetaHeatKernel N s u) (thetaHeatKernelDt N t u) t := by
  have hsum_bound := summable_heatFreq_pow_mul_exp hN ht 2
  have hsum_zero := summable_heatFreq_pow_mul_exp hN ht 0
  have htsum : HasDerivAt
      (fun s ↦ ∑' n : ℕ, Real.exp (-(heatFreq N n) ^ 2 * s) * Real.cos (heatFreq N n * u))
      (∑' n : ℕ, -(heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * t) *
        Real.cos (heatFreq N n * u)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n (s : ℝ) ↦ Real.exp (-(heatFreq N n) ^ 2 * s) * Real.cos (heatFreq N n * u))
      (g' := fun n (s : ℝ) ↦
        -(heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * s) * Real.cos (heatFreq N n * u))
      hsum_bound (isOpen_Ioi (α := ℝ)) (isPreconnected_Ioi (α := ℝ))
      (fun n s _ ↦ ?_) (fun n s hs ↦ ?_) (half_lt_self ht) ?_ (half_lt_self ht)
    · have h1 : HasDerivAt (fun r : ℝ ↦ -(heatFreq N n) ^ 2 * r) (-(heatFreq N n) ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (-(heatFreq N n) ^ 2)
      have h2 := (Real.hasDerivAt_exp (-(heatFreq N n) ^ 2 * s)).comp s h1
      refine (h2.mul_const (Real.cos (heatFreq N n * u))).congr_deriv ?_; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_sq, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le (Set.mem_Ioi.mp hs).le n) (sq_nonneg _))
    · refine hsum_zero.of_norm_bounded fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
        (exp_neg_heatFreq_sq_le (by linarith) n)
  have hfull := (htsum.const_mul 2).const_add 1
  have heq_fn : (fun s ↦ 1 + 2 * ∑' n : ℕ,
      Real.exp (-(heatFreq N n) ^ 2 * s) * Real.cos (heatFreq N n * u)) =
      fun s ↦ thetaHeatKernel N s u := by
    ext s; exact (thetaHeatKernel_eq_one_add_two_mul_tsum hN s u).symm
  rw [heq_fn] at hfull
  refine hfull.congr_deriv ?_
  dsimp only [thetaHeatKernelDt]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ by ring

private lemma hasDerivAt_thetaHeatKernel_snd {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun v ↦ thetaHeatKernel N t v) (thetaHeatKernelDx N t u) u := by
  have hsum_bound := summable_heatFreq_pow_mul_exp hN ht 1
  have hsum_zero := summable_heatFreq_pow_mul_exp hN ht 0
  have htsum : HasDerivAt
      (fun v ↦ ∑' n : ℕ, Real.exp (-(heatFreq N n) ^ 2 * t) * Real.cos (heatFreq N n * v))
      (∑' n : ℕ, -(heatFreq N n) * Real.exp (-(heatFreq N n) ^ 2 * t) *
        Real.sin (heatFreq N n * u)) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n (v : ℝ) ↦ Real.exp (-(heatFreq N n) ^ 2 * t) * Real.cos (heatFreq N n * v))
      (g' := fun n (v : ℝ) ↦
        -(heatFreq N n) * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.sin (heatFreq N n * v))
      hsum_bound (isOpen_univ : IsOpen (Set.univ : Set ℝ))
      (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ))
      (fun n v _ ↦ ?_) (fun n v _ ↦ ?_) (Set.mem_univ (0 : ℝ)) ?_ (Set.mem_univ u)
    · have h1 : HasDerivAt (fun r : ℝ ↦ heatFreq N n * r) (heatFreq N n) v := by
        simpa using (hasDerivAt_id v).const_mul (heatFreq N n)
      have h2 := (Real.hasDerivAt_cos (heatFreq N n * v)).comp v h1
      refine (h2.const_mul (Real.exp (-(heatFreq N n) ^ 2 * t))).congr_deriv ?_; ring
    · have hfreq : 0 ≤ heatFreq N n := by dsimp only [heatFreq]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hfreq,
        abs_of_pos (Real.exp_pos _), pow_one]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
        (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le (by linarith) n) hfreq)
    · refine hsum_zero.of_norm_bounded fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
        (exp_neg_heatFreq_sq_le (by linarith) n)
  have hfull := (htsum.const_mul 2).const_add 1
  have heq_fn : (fun v ↦ 1 + 2 * ∑' n : ℕ,
      Real.exp (-(heatFreq N n) ^ 2 * t) * Real.cos (heatFreq N n * v)) =
      fun v ↦ thetaHeatKernel N t v := by
    ext v; exact (thetaHeatKernel_eq_one_add_two_mul_tsum hN t v).symm
  rw [heq_fn] at hfull
  refine hfull.congr_deriv ?_
  dsimp only [thetaHeatKernelDx]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ by ring

private lemma hasDerivAt_thetaHeatKernelDx_snd {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun v ↦ thetaHeatKernelDx N t v) (thetaHeatKernelDt N t u) u := by
  have hsum_bound := summable_heatFreq_pow_mul_exp hN ht 2
  have hsum_one := summable_heatFreq_pow_mul_exp hN ht 1
  have htsum : HasDerivAt
      (fun v ↦ ∑' n : ℕ, heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * t) *
        Real.sin (heatFreq N n * v))
      (∑' n : ℕ, (heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * t) *
        Real.cos (heatFreq N n * u)) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n (v : ℝ) ↦
        heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.sin (heatFreq N n * v))
      (g' := fun n (v : ℝ) ↦
        (heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.cos (heatFreq N n * v))
      hsum_bound (isOpen_univ : IsOpen (Set.univ : Set ℝ))
      (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ))
      (fun n v _ ↦ ?_) (fun n v _ ↦ ?_) (Set.mem_univ (0 : ℝ)) ?_ (Set.mem_univ u)
    · have h1 : HasDerivAt (fun r : ℝ ↦ heatFreq N n * r) (heatFreq N n) v := by
        simpa using (hasDerivAt_id v).const_mul (heatFreq N n)
      have h2 := (Real.hasDerivAt_sin (heatFreq N n * v)).comp v h1
      refine (h2.const_mul (heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * t))).congr_deriv ?_; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le (by linarith) n) (sq_nonneg _))
    · refine hsum_one.of_norm_bounded fun n ↦ ?_
      have hfreq : 0 ≤ heatFreq N n := by dsimp only [heatFreq]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hfreq,
        abs_of_pos (Real.exp_pos _), pow_one]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
        (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le (by linarith) n) hfreq)
  exact htsum.const_mul (-2)

private lemma continuous_thetaHeatKernelDt {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    Continuous (thetaHeatKernelDt N t) := by
  have hsum_bound := summable_heatFreq_pow_mul_exp hN ht 2
  refine continuous_const.mul (continuous_tsum (fun n ↦ ?_) hsum_bound (fun n u ↦ ?_))
  · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le (by linarith) n) (sq_nonneg _))

private lemma norm_thetaHeatKernelDt_le {N t₀ s : ℝ} (hN : 0 < N) (ht₀ : 0 < t₀)
    (hs : t₀ / 2 < s) (u : ℝ) :
    ‖thetaHeatKernelDt N s u‖ ≤
      2 * ∑' n : ℕ, (heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * (t₀ / 2)) := by
  have hsum_bound := summable_heatFreq_pow_mul_exp hN ht₀ 2
  have hbound_n : ∀ n : ℕ,
      ‖(heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * s) * Real.cos (heatFreq N n * u)‖ ≤
        (heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * (t₀ / 2)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le hs.le n) (sq_nonneg _))
  have hsum_term : Summable fun n : ℕ ↦
      (heatFreq N n) ^ 2 * Real.exp (-(heatFreq N n) ^ 2 * s) * Real.cos (heatFreq N n * u) :=
    hsum_bound.of_norm_bounded hbound_n
  dsimp only [thetaHeatKernelDt]
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num)]
  gcongr
  exact (norm_tsum_le_tsum_norm hsum_term.norm).trans
    (hsum_term.norm.tsum_le_tsum hbound_n hsum_bound)

private lemma norm_thetaHeatKernelDx_le {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (u : ℝ) :
    ‖thetaHeatKernelDx N t u‖ ≤
      2 * ∑' n : ℕ, heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * (t / 2)) := by
  have hsum_bound := summable_heatFreq_pow_mul_exp hN ht 1
  have hbound_n : ∀ n : ℕ,
      ‖heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.sin (heatFreq N n * u)‖ ≤
        heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * (t / 2)) := by
    intro n
    have hfreq : 0 ≤ heatFreq N n := by dsimp only [heatFreq]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hfreq, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (mul_le_mul_of_nonneg_left (exp_neg_heatFreq_sq_le (by linarith) n) hfreq)
  have hsum_term : Summable fun n : ℕ ↦
      heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * t) * Real.sin (heatFreq N n * u) :=
    hsum_bound.of_norm_bounded fun n ↦ (hbound_n n).trans (by simp)
  dsimp only [thetaHeatKernelDx]
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num)]
  gcongr
  refine (norm_tsum_le_tsum_norm hsum_term.norm).trans ?_
  have hsum_bound' : Summable fun n : ℕ ↦
      heatFreq N n * Real.exp (-(heatFreq N n) ^ 2 * (t / 2)) := by
    simpa only [pow_one] using hsum_bound
  exact hsum_term.norm.tsum_le_tsum hbound_n hsum_bound'

private lemma hasDerivAt_thetaIntegral {N : ℝ} {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) {s : Set ℝ} {p₀ : ℝ} (hs : s ∈ 𝓝 p₀)
    {K K' : ℝ → ℝ → ℝ} (hK_cont : ∀ p ∈ s, Continuous (K p))
    (hK'_cont : Continuous (K' p₀)) {M : ℝ}
    (hK'_bound : ∀ p ∈ s, ∀ u : ℝ, ‖K' p u‖ ≤ M)
    (hK_deriv : ∀ p ∈ s, ∀ u : ℝ, HasDerivAt (fun q ↦ K q u) (K' p u) p) (x : ℝ) :
    HasDerivAt
      (fun p ↦ (1 / (2 * N)) *
        ∫ x' in (0 : ℝ)..N, (2 * K p (x + x') + C₀ x' * (K p (x - x') - K p (x + x'))))
      ((1 / (2 * N)) *
        ∫ x' in (0 : ℝ)..N, (2 * K' p₀ (x + x') + C₀ x' * (K' p₀ (x - x') - K' p₀ (x + x'))))
      p₀ := by
  let F : ℝ → ℝ → ℝ := fun p x' ↦
    2 * K p (x + x') + C₀ x' * (K p (x - x') - K p (x + x'))
  let F' : ℝ → ℝ → ℝ := fun p x' ↦
    2 * K' p (x + x') + C₀ x' * (K' p (x - x') - K' p (x + x'))
  let bound : ℝ → ℝ := fun x' ↦ M * (2 + 2 * ‖C₀ x'‖)
  have hp₀ : p₀ ∈ s := mem_of_mem_nhds hs
  have hC₀_meas : AEStronglyMeasurable C₀ (volume.restrict (Ι 0 N)) := by
    rw [Set.uIoc_eq_union]
    exact (hC₀.1.union hC₀.2).aestronglyMeasurable
  have hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ι 0 N)) := by
    refine Filter.eventually_of_mem hs fun p hp ↦ ?_
    have hc1 : Continuous fun x' ↦ K p (x + x') :=
      (hK_cont p hp).comp (continuous_const.add continuous_id)
    have hc2 : Continuous fun x' ↦ K p (x - x') :=
      (hK_cont p hp).comp (continuous_const.sub continuous_id)
    exact (continuous_const.mul hc1).aestronglyMeasurable.add
      (hC₀_meas.mul (hc2.sub hc1).aestronglyMeasurable)
  have hF_int : IntervalIntegrable (F p₀) volume 0 N := by
    have hc1 : Continuous fun x' ↦ K p₀ (x + x') :=
      (hK_cont p₀ hp₀).comp (continuous_const.add continuous_id)
    have hc2 : Continuous fun x' ↦ K p₀ (x - x') :=
      (hK_cont p₀ hp₀).comp (continuous_const.sub continuous_id)
    exact ((hc1.const_mul 2).intervalIntegrable 0 N).add
      (hC₀.mul_continuousOn (hc2.sub hc1).continuousOn)
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Ι 0 N)) := by
    have hc1 : Continuous fun x' ↦ K' p₀ (x + x') :=
      hK'_cont.comp (continuous_const.add continuous_id)
    have hc2 : Continuous fun x' ↦ K' p₀ (x - x') :=
      hK'_cont.comp (continuous_const.sub continuous_id)
    exact (continuous_const.mul hc1).aestronglyMeasurable.add
      (hC₀_meas.mul (hc2.sub hc1).aestronglyMeasurable)
  have hbound_int : IntervalIntegrable bound volume 0 N :=
    ((intervalIntegrable_const (c := (2 : ℝ))).add (hC₀.norm.const_mul 2)).const_mul M
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas
    (ae_of_all _ fun x' _ p hp ↦ by
      dsimp only [F', bound]
      have h1 := hK'_bound p hp (x + x')
      have h2 := hK'_bound p hp (x - x')
      calc ‖2 * K' p (x + x') + C₀ x' * (K' p (x - x') - K' p (x + x'))‖
          ≤ ‖2 * K' p (x + x')‖ + ‖C₀ x' * (K' p (x - x') - K' p (x + x'))‖ :=
            norm_add_le _ _
        _ ≤ 2 * M + ‖C₀ x'‖ * (M + M) := by
            rw [norm_mul, Real.norm_ofNat, norm_mul]
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add h2 h1)
        _ = M * (2 + 2 * ‖C₀ x'‖) := by ring)
    hbound_int
    (ae_of_all _ fun x' _ p hp ↦ by
      have h1 := hK_deriv p hp (x + x')
      have h2 := hK_deriv p hp (x - x')
      exact (h1.const_mul 2).add ((h2.sub h1).const_mul (C₀ x')))).2
  exact hderiv.const_mul (1 / (2 * N))

private lemma hasDerivAt_periodicCorrelatorAux_fst {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ periodicCorrelatorAux N C₀ s x)
      ((1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, (2 * thetaHeatKernelDt N t (x + x') +
        C₀ x' * (thetaHeatKernelDt N t (x - x') - thetaHeatKernelDt N t (x + x')))) t :=
  hasDerivAt_thetaIntegral hC₀ (Ioi_mem_nhds (half_lt_self ht))
    (fun _s hs ↦ continuous_thetaHeatKernel_snd hN (lt_trans (half_pos ht) (Set.mem_Ioi.mp hs)))
    (continuous_thetaHeatKernelDt hN ht)
    (fun _s hs u ↦ norm_thetaHeatKernelDt_le hN ht (Set.mem_Ioi.mp hs) u)
    (fun _s hs u ↦ hasDerivAt_thetaHeatKernel_fst hN (lt_trans (half_pos ht) (Set.mem_Ioi.mp hs)) u)
    x

private lemma hasDerivAt_periodicCorrelatorAux_snd {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ periodicCorrelatorAux N C₀ t y)
      ((1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, (2 * thetaHeatKernelDx N t (x + x') +
        C₀ x' * (thetaHeatKernelDx N t (x - x') - thetaHeatKernelDx N t (x + x')))) x := by
  have hdx_cont : Continuous (thetaHeatKernelDx N t) :=
    Differentiable.continuous fun u ↦ (hasDerivAt_thetaHeatKernelDx_snd hN ht u).differentiableAt
  have h := hasDerivAt_thetaIntegral (p₀ := x) hC₀ univ_mem
    (K := fun y u ↦ thetaHeatKernel N t (y + u)) (K' := fun y u ↦ thetaHeatKernelDx N t (y + u))
    (fun _ _ ↦ (continuous_thetaHeatKernel_snd hN ht).comp (continuous_const.add continuous_id))
    (hdx_cont.comp (continuous_const.add continuous_id))
    (fun y _ u ↦ norm_thetaHeatKernelDx_le hN ht (y + u))
    (fun y _ u ↦ by
      have ha : HasDerivAt (fun z ↦ z + u) 1 y := by simpa using (hasDerivAt_id y).add_const u
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_thetaHeatKernel_snd hN ht (y + u)).comp y ha)
    0
  convert h using 1
  · ext y
    rw [periodicCorrelatorAux_apply]
    congr 1
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    have h1 : y + (0 + x') = y + x' := by ring
    have h2 : y + (0 - x') = y - x' := by ring
    change 2 * thetaHeatKernel N t (y + x') +
        C₀ x' * (thetaHeatKernel N t (y - x') - thetaHeatKernel N t (y + x')) =
      2 * thetaHeatKernel N t (y + (0 + x')) +
        C₀ x' * (thetaHeatKernel N t (y + (0 - x')) - thetaHeatKernel N t (y + (0 + x')))
    rw [h1, h2]
  · simp only [zero_add, sub_eq_add_neg]

private lemma hasDerivAt_deriv_periodicCorrelatorAux_snd {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ periodicCorrelatorAux N C₀ t z) y)
      ((1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, (2 * thetaHeatKernelDt N t (x + x') +
        C₀ x' * (thetaHeatKernelDt N t (x - x') - thetaHeatKernelDt N t (x + x')))) x := by
  have heq_deriv : (fun y ↦ deriv (fun z ↦ periodicCorrelatorAux N C₀ t z) y) =
      fun y ↦ (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, (2 * thetaHeatKernelDx N t (y + x') +
        C₀ x' * (thetaHeatKernelDx N t (y - x') - thetaHeatKernelDx N t (y + x'))) := by
    ext y; exact (hasDerivAt_periodicCorrelatorAux_snd hN hC₀ ht y).deriv
  rw [heq_deriv]
  have hdx_cont : Continuous (thetaHeatKernelDx N t) :=
    Differentiable.continuous fun u ↦ (hasDerivAt_thetaHeatKernelDx_snd hN ht u).differentiableAt
  have h := hasDerivAt_thetaIntegral (p₀ := x) hC₀ univ_mem
    (K := fun y u ↦ thetaHeatKernelDx N t (y + u))
    (K' := fun y u ↦ thetaHeatKernelDt N t (y + u))
    (fun _ _ ↦ hdx_cont.comp (continuous_const.add continuous_id))
    ((continuous_thetaHeatKernelDt hN ht).comp (continuous_const.add continuous_id))
    (fun y _ u ↦ norm_thetaHeatKernelDt_le hN ht (half_lt_self ht) (y + u))
    (fun y _ u ↦ by
      have ha : HasDerivAt (fun z ↦ z + u) 1 y := by simpa using (hasDerivAt_id y).add_const u
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_thetaHeatKernelDx_snd hN ht (y + u)).comp y ha)
    0
  convert h using 1
  · ext y; congr 1
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    simp only [zero_add, sub_eq_add_neg]
  · simp only [zero_add, sub_eq_add_neg]

/-- **Equation (2.1) & Equation (2.4)**: For any interval-integrable initial profile $C_0$ on
$[0, N]$ satisfying $C_0(N - x') = C_0(x')$, the analytically continued integral solution
`periodicCorrelatorAux N C₀` satisfies the 1D heat equation $\partial_t C = \partial_x^2 C$ for
all $t > 0$ and $x \in \mathbb{R}$, as well as the boundary conditions $C(t; 0) = C(t; N) = 1$. -/
theorem isPeriodicHeatCorrelator_periodicCorrelatorAux {N : ℝ} (hN : 0 < N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) (hC₀_symm : ∀ x' : ℝ, C₀ (N - x') = C₀ x') :
    IsPeriodicHeatCorrelator N (periodicCorrelatorAux N C₀) := by
  refine ⟨fun t ht x ↦ ⟨(hasDerivAt_periodicCorrelatorAux_snd hN hC₀ ht x).differentiableAt,
    (hasDerivAt_deriv_periodicCorrelatorAux_snd hN hC₀ ht x).differentiableAt,
    (hasDerivAt_periodicCorrelatorAux_fst hN hC₀ ht x).congr_deriv
      (hasDerivAt_deriv_periodicCorrelatorAux_snd hN hC₀ ht x).deriv.symm⟩, fun t ht ↦ ?_⟩
  have hsymm := periodicContinuationSymm_periodicCorrelatorAux hN hC₀ hC₀_symm ht
  exact ⟨hsymm.zero_eq, hsymm.length_eq⟩

end PeriodicHeatSolution

/-! ### 5. Dynamical Finite-Size Scaling Function and Bulk Limit (Eqs. (2.5)–(2.6), Footnote 4) -/

section PeriodicScalingAndBulkLimit

/-- **Equation (2.6)**: Dynamical finite-size scaling function
$F_C^{\mathrm{per}}(\mathfrak{u}, \mathfrak{v}) = \int_0^1 \vartheta_3(\frac{\pi}{2} w +
\frac{\pi}{2} \frac{\mathfrak{u}}{\mathfrak{v}}, e^{-\pi^2 / \mathfrak{v}^2})\,\mathrm{d}w$
in terms of $\mathfrak{u} = |x| / \sqrt{t}$ and $\mathfrak{v} = N / \sqrt{t}$. -/
@[expose] noncomputable def periodicScalingFn (u v : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..(1 : ℝ),
    jacobiThetaThree (Real.pi / 2 * w + Real.pi / 2 * (u / v)) (Real.exp (-Real.pi ^ 2 / v ^ 2))

/-- Definitional unfolding of `periodicScalingFn`. -/
lemma periodicScalingFn_def (u v : ℝ) :
    periodicScalingFn u v =
      ∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * w + Real.pi / 2 * (u / v))
          (Real.exp (-Real.pi ^ 2 / v ^ 2)) := rfl

/-- Evaluation of `periodicScalingFn`. -/
@[simp]
lemma periodicScalingFn_apply (u v : ℝ) :
    periodicScalingFn u v =
      ∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * w + Real.pi / 2 * (u / v))
          (Real.exp (-Real.pi ^ 2 / v ^ 2)) := rfl

/-- **Equation (2.5)–(2.6)**: Physical periodic correlator evaluated at the dynamical
finite-size scaling variables $\mathfrak{u} = |x| / \sqrt{t}$ and
$\mathfrak{v} = N / \sqrt{t}$. -/
@[expose] noncomputable def periodicScalingCorrelator (N t x : ℝ) : ℝ :=
  periodicScalingFn (|x| / Real.sqrt t) (N / Real.sqrt t)

/-- Definitional unfolding of `periodicScalingCorrelator`. -/
lemma periodicScalingCorrelator_def (N t x : ℝ) :
    periodicScalingCorrelator N t x =
      periodicScalingFn (|x| / Real.sqrt t) (N / Real.sqrt t) := rfl

/-- Evaluation of `periodicScalingCorrelator`. -/
@[simp]
lemma periodicScalingCorrelator_apply (N t x : ℝ) :
    periodicScalingCorrelator N t x =
      periodicScalingFn (|x| / Real.sqrt t) (N / Real.sqrt t) := rfl

/-- **Equations (2.5)–(2.6)**: For a disordered initial state ($C_0 \equiv 0$), the physical
periodic correlator `periodicCorrelator N (fun _ ↦ 0) t x` equals
`periodicScalingCorrelator N t x` for all $N > 0$, $t > 0$, and $x \in \mathbb{R}$. -/
theorem periodicCorrelator_zero_init_eq_periodicScalingCorrelator {N : ℝ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    periodicCorrelator N (fun _ ↦ 0) t x = periodicScalingCorrelator N t x := by
  rw [periodicCorrelator_apply, periodicCorrelatorAux_apply,
    periodicScalingCorrelator_apply, periodicScalingFn_apply]
  simp only [zero_mul, add_zero]
  rw [intervalIntegral.integral_const_mul]
  have hsub : (∫ x' in (0 : ℝ)..N,
      jacobiThetaThree (Real.pi / 2 * ((|x| + x') / N))
        (Real.exp (-Real.pi ^ 2 * t / N ^ 2))) =
      N * ∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * ((|x| + N * w) / N))
          (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) := by
    have h := intervalIntegral.integral_comp_mul_left
      (f := fun x' ↦ jacobiThetaThree (Real.pi / 2 * ((|x| + x') / N))
        (Real.exp (-Real.pi ^ 2 * t / N ^ 2)))
      (a := (0 : ℝ)) (b := (1 : ℝ)) hN.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  rw [hsub]
  have hpref : 1 / (2 * N) * (2 * (N *
      ∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * ((|x| + N * w) / N))
          (Real.exp (-Real.pi ^ 2 * t / N ^ 2)))) =
      ∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * ((|x| + N * w) / N))
          (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) := by field_simp [hN.ne']
  rw [hpref]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine intervalIntegral.integral_congr fun w _ ↦ ?_
  have harg1 : Real.pi / 2 * ((|x| + N * w) / N) =
      Real.pi / 2 * w + Real.pi / 2 * ((|x| / Real.sqrt t) / (N / Real.sqrt t)) := by
    field_simp [hN.ne', hst]; ring
  have harg2 : -Real.pi ^ 2 * t / N ^ 2 = -Real.pi ^ 2 / (N / Real.sqrt t) ^ 2 := by
    rw [div_pow, Real.sq_sqrt ht.le]; field_simp [hN.ne', ht.ne']
  rw [harg1, harg2]

/-- **Corrected Equation (2.6)**: Representation of the periodic finite-size scaling correlator
in terms of $\vartheta_2$:
$$F_C^{\mathrm{per}}\!\left(\frac{|x|}{\sqrt{t}}, \frac{N}{\sqrt{t}}\right)
= 1 - 2 \int_0^{|x|/N} \vartheta_2\!\left(\pi v, e^{-4\pi^2 t / N^2}\right)\,\mathrm{d}v.$$ -/
theorem periodicScalingCorrelator_eq_one_sub_two_mul_integral_jacobiThetaTwo {N : ℝ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    periodicScalingCorrelator N t x =
      1 - 2 * ∫ v in (0 : ℝ)..(|x| / N),
        jacobiThetaTwo (Real.pi * v) (Real.exp (-4 * Real.pi ^ 2 * t / N ^ 2)) := by
  rw [periodicScalingCorrelator_apply, periodicScalingFn_apply]
  set s : ℝ := t / N ^ 2
  have hs : 0 < s := by positivity
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hcongr : (∫ w in (0 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * w + Real.pi / 2 * ((|x| / Real.sqrt t) / (N / Real.sqrt t)))
        (Real.exp (-Real.pi ^ 2 / (N / Real.sqrt t) ^ 2))) =
      ∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * (w + |x| / N)) (Real.exp (-Real.pi ^ 2 * s)) := by
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    have h1 : Real.pi / 2 * w + Real.pi / 2 * ((|x| / Real.sqrt t) / (N / Real.sqrt t)) =
        Real.pi / 2 * (w + |x| / N) := by field_simp [hN.ne', hst]
    have h2 : -Real.pi ^ 2 / (N / Real.sqrt t) ^ 2 = -Real.pi ^ 2 * s := by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt ht.le]; field_simp [hN.ne', ht.ne']
    rw [h1, h2]
  rw [hcongr, integral_jacobiThetaThree_eq_sub_integral_jacobiThetaTwo hs (|x| / N)]
  have hexp : -4 * Real.pi ^ 2 * s = -4 * Real.pi ^ 2 * t / N ^ 2 := by dsimp only [s]; ring
  rw [hexp]

private lemma jacobiThetaThree_eq_gaussianLatticeSum {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (y : ℝ) :
    jacobiThetaThree (Real.pi / 2 * y) (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) =
      (N / Real.sqrt (Real.pi * t)) *
        ∑' n : ℤ, Real.exp (-((2 * (n : ℝ) - y) * N) ^ 2 / (4 * t)) := by
  set c : ℝ := y / 2
  set s : ℝ := Real.sqrt (t / (2 * N ^ 2))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = t / (2 * N ^ 2) := Real.sq_sqrt (by positivity)
  have hpois := Real.gaussianLatticeSum_eq_cosineSeries c s
  rw [Real.gaussianLatticeSum_def, abs_of_pos hs] at hpois
  have hseries :
      (1 + 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) *
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * c)) =
      jacobiThetaThree (Real.pi / 2 * y) (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) := by
    rw [jacobiThetaThree_eq_one_add_two_mul_tsum]
    congr 2
    refine tsum_congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 1
    · congr 1; rw [hs_sq]; push_cast; field_simp [hN.ne']
    · congr 1; dsimp only [c]; push_cast; ring
  have hpref_mul : (N / Real.sqrt (Real.pi * t)) * (Real.sqrt (2 * Real.pi) * s) = 1 := by
    dsimp only [s]
    rw [← Real.sqrt_mul (by positivity)]
    have hinside : 2 * Real.pi * (t / (2 * N ^ 2)) = (Real.pi * t) / N ^ 2 := by
      field_simp [hN.ne']
    rw [hinside, Real.sqrt_div (by positivity), Real.sqrt_sq hN.le]
    have hrt : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hN.ne', hrt]
  rw [hseries] at hpois
  have hmul := congrArg (fun z ↦ (N / Real.sqrt (Real.pi * t)) * z) hpois
  rw [← mul_assoc, hpref_mul, one_mul] at hmul
  rw [← hmul]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1; rw [hs_sq]; dsimp only [c]; field_simp [hN.ne', ht.ne']; ring

private lemma zero_mode_integral_eq_erf_sub {N t x : ℝ} (hN : 0 < N) (ht : 0 < t) :
    (N / Real.sqrt (Real.pi * t)) *
      (∫ w in (0 : ℝ)..(1 : ℝ), Real.exp (-((2 * (0 : ℤ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) =
      TauCeti.Real.erf ((|x| + N) / (2 * Real.sqrt t)) -
        TauCeti.Real.erf (|x| / (2 * Real.sqrt t)) := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcongr :
      (∫ w in (0 : ℝ)..(1 : ℝ), Real.exp (-((2 * (0 : ℤ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) =
      ∫ w in (0 : ℝ)..(1 : ℝ),
        Real.exp (-((N / (2 * Real.sqrt t)) * w + |x| / (2 * Real.sqrt t)) ^ 2) := by
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    congr 1; simp only [Int.cast_zero, mul_zero, zero_sub]
    have hsq : (2 * Real.sqrt t) ^ 2 = 4 * t := by
      calc (2 * Real.sqrt t) ^ 2 = 4 * (Real.sqrt t) ^ 2 := by ring
        _ = 4 * t := by rw [Real.sq_sqrt ht.le]
    have hnum : (N / (2 * Real.sqrt t) * w + |x| / (2 * Real.sqrt t)) ^ 2 =
        ((w + |x| / N) * N) ^ 2 / (2 * Real.sqrt t) ^ 2 := by field_simp [hN.ne', hst]
    rw [hnum, hsq]; ring
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ ↦ Real.exp (-u ^ 2)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := N / (2 * Real.sqrt t)) (d := |x| / (2 * Real.sqrt t)) (by positivity)
  rw [hsub, smul_eq_mul]
  have ha : (N / (2 * Real.sqrt t)) * 0 + |x| / (2 * Real.sqrt t) = |x| / (2 * Real.sqrt t) := by
    ring
  have hb : (N / (2 * Real.sqrt t)) * 1 + |x| / (2 * Real.sqrt t) =
      (|x| + N) / (2 * Real.sqrt t) := by ring
  rw [ha, hb]
  set A : ℝ := |x| / (2 * Real.sqrt t)
  set B : ℝ := (|x| + N) / (2 * Real.sqrt t)
  have hint_ab : (∫ u in A..B, Real.exp (-u ^ 2)) =
      (∫ u in (0 : ℝ)..B, Real.exp (-u ^ 2)) - ∫ u in (0 : ℝ)..A, Real.exp (-u ^ 2) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((Real.continuous_exp.comp (continuous_id.pow 2).neg).intervalIntegrable 0 A)
      ((Real.continuous_exp.comp (continuous_id.pow 2).neg).intervalIntegrable A B)
    dsimp only [Function.comp_apply, Pi.neg_apply, Pi.pow_apply, id_eq] at h
    linarith
  rw [hint_ab, TauCeti.Real.erf_def B, TauCeti.Real.erf_def A]
  have hpref : (N / Real.sqrt (Real.pi * t)) * ((N / (2 * Real.sqrt t))⁻¹) =
      2 / Real.sqrt Real.pi := by
    rw [Real.sqrt_mul Real.pi_pos.le]; field_simp [hN.ne', hst, hpi]
  rw [← mul_assoc, hpref]; ring

private lemma nonzero_mode_sq_ge {N x w : ℝ} (hN : 2 * |x| ≤ N) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {n : ℤ} (hn : n ≠ 0) :
    ((n : ℝ) ^ 2 * N ^ 2) / 4 ≤ ((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hN0 : 0 ≤ N := by linarith
  have hshift_nonneg : 0 ≤ w * N + |x| := by positivity
  have hshift_le : w * N + |x| ≤ 3 * N / 2 := by nlinarith
  have hrew : (2 * (n : ℝ) - (w + |x| / N)) * N = 2 * (n : ℝ) * N - (w * N + |x|) := by
    by_cases hNz : N = 0
    · have hx_eq : x = 0 := abs_eq_zero.mp (by linarith); subst hNz hx_eq; simp
    · field_simp [hNz]
  rw [hrew]
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have h1 : 2 * (n : ℝ) * N - (w * N + |x|) ≤ (n : ℝ) * N / 2 := by nlinarith
    have h2 : (n : ℝ) * N / 2 ≤ 0 := by nlinarith
    have hsq : ((n : ℝ) * N / 2) ^ 2 ≤ (2 * (n : ℝ) * N - (w * N + |x|)) ^ 2 := by nlinarith
    linarith [show ((n : ℝ) * N / 2) ^ 2 = ((n : ℝ) ^ 2 * N ^ 2) / 4 by ring]
  · exact absurd rfl hn
  · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hpos
    have h1 : (n : ℝ) * N / 2 ≤ 2 * (n : ℝ) * N - (w * N + |x|) := by nlinarith
    have h2 : 0 ≤ (n : ℝ) * N / 2 := by nlinarith
    have hsq : ((n : ℝ) * N / 2) ^ 2 ≤ (2 * (n : ℝ) * N - (w * N + |x|)) ^ 2 := by nlinarith
    linarith [show ((n : ℝ) * N / 2) ^ 2 = ((n : ℝ) ^ 2 * N ^ 2) / 4 by ring]

private lemma nonzero_modes_tail_bound {N t x w : ℝ} (hN1 : 1 ≤ N) (hNx : 2 * |x| ≤ N)
    (ht : 0 < t) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |(N / Real.sqrt (Real.pi * t)) *
        ∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))| ≤
      (2 * N / Real.sqrt (Real.pi * t)) *
        (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t)))) := by
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hr_pos : 0 < Real.exp (-N ^ 2 / (16 * t)) := Real.exp_pos _
  have hr_lt_one : Real.exp (-N ^ 2 / (16 * t)) < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hN)) (by positivity))
  have hterm_le : ∀ n : ℤ,
      (if n = 0 then (0 : ℝ) else Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) ≤
        if n = 0 then (0 : ℝ) else Real.exp (-(n : ℝ) ^ 2 * N ^ 2 / (16 * t)) := by
    intro n; split_ifs with hn
    · exact le_rfl
    · refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right (neg_le_neg (nonzero_mode_sq_ge hNx hw0 hw1 hn))
        (by positivity : (0 : ℝ) ≤ 4 * t)
      linarith [show -((n : ℝ) ^ 2 * N ^ 2 / 4) / (4 * t) = -(n : ℝ) ^ 2 * N ^ 2 / (16 * t) by ring]
  have hgeom_le : ∀ k : ℕ,
      Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) ≤
        Real.exp (-N ^ 2 / (16 * t)) * Real.exp (-N ^ 2 / (16 * t)) ^ k := by
    intro k; rw [← pow_succ', ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ N ^ 2 / (16 * t))
    linarith [show -((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t) =
        -(((k + 1 : ℕ) : ℝ) ^ 2 * (N ^ 2 / (16 * t))) by ring,
      show ((k + 1 : ℕ) : ℝ) * (-N ^ 2 / (16 * t)) =
        -(((k + 1 : ℕ) : ℝ) * (N ^ 2 / (16 * t))) by ring]
  have hsum_nat : Summable fun k : ℕ ↦ Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
    ((summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left
      (Real.exp (-N ^ 2 / (16 * t)))).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hgeom_le
  have hsum_int : Summable fun n : ℤ ↦ Real.exp (-(n : ℝ) ^ 2 * N ^ 2 / (16 * t)) := by
    refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div
      0 0 (by positivity : 0 < 16 * t / N ^ 2)).congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_zero]; congr 1; field_simp [hN.ne', ht.ne']
  have hsum_ite : Summable fun n : ℤ ↦
      if n = 0 then (0 : ℝ) else Real.exp (-(n : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
    hsum_int.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun n ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
  have htsum_ite_le :
      (∑' n : ℤ, if n = 0 then (0 : ℝ) else Real.exp (-(n : ℝ) ^ 2 * N ^ 2 / (16 * t))) ≤
        2 * ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) := by
    have hsplit_zero := hsum_int.tsum_eq_add_tsum_ite (0 : ℤ)
    have hsum_nat_pos : Summable fun n : ℕ ↦ Real.exp (-((n : ℤ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
      hsum_int.comp_injective Nat.cast_injective
    have hsum_nat_neg :
        Summable fun n : ℕ ↦ Real.exp (-((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
      hsum_int.comp_injective (fun a b h ↦ by omega)
    have hpos_eq : (∑' n : ℕ, Real.exp (-((n : ℤ) : ℝ) ^ 2 * N ^ 2 / (16 * t))) =
        Real.exp (-(0 : ℤ) ^ 2 * N ^ 2 / (16 * t)) +
          ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
      hsum_nat_pos.tsum_eq_zero_add
    have hneg_eq : (∑' n : ℕ, Real.exp (-((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2 * N ^ 2 / (16 * t))) =
        ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
      tsum_congr fun k ↦ by push_cast; congr 2; ring
    simp only [Nat.cast_add, Nat.cast_one] at hneg_eq
    rw [tsum_of_nat_of_neg_add_one hsum_nat_pos hsum_nat_neg, hpos_eq, hneg_eq] at hsplit_zero
    simp only [Nat.cast_add, Nat.cast_one] at hsplit_zero ⊢
    linarith
  have htsum_geom :
      (∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * N ^ 2 / (16 * t))) ≤
        Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t))) := by
    have hle := hsum_nat.tsum_le_tsum hgeom_le
      ((summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left (Real.exp (-N ^ 2 / (16 * t))))
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one] at hle
    simpa only [div_eq_mul_inv] using hle
  have htsum_nonneg : 0 ≤ ∑' n : ℤ, if n = 0 then (0 : ℝ) else
      Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) :=
    tsum_nonneg fun n ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
  have htsum_le1 :
      (∑' n : ℤ, if n = 0 then (0 : ℝ) else
        Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) ≤
      ∑' n : ℤ, if n = 0 then (0 : ℝ) else Real.exp (-(n : ℝ) ^ 2 * N ^ 2 / (16 * t)) :=
    (hsum_ite.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      hterm_le).tsum_le_tsum hterm_le hsum_ite
  rw [abs_of_nonneg (mul_nonneg (by positivity) htsum_nonneg)]
  calc (N / Real.sqrt (Real.pi * t)) *
        (∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t)))
      ≤ (N / Real.sqrt (Real.pi * t)) *
          (2 * (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t))))) := by
        gcongr
        exact htsum_le1.trans (htsum_ite_le.trans
          (mul_le_mul_of_nonneg_left htsum_geom (by norm_num)))
    _ = (2 * N / Real.sqrt (Real.pi * t)) *
          (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t)))) := by ring

private lemma tendsto_tail_bound_atTop {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto
      (fun N : ℝ ↦ (2 * N / Real.sqrt (Real.pi * t)) *
        (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t)))))
      Filter.atTop (nhds 0) := by
  have hquad : Filter.Tendsto (fun N : ℝ ↦ N ^ 2 / (16 * t)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have hexp_zero : Filter.Tendsto (fun N : ℝ ↦ Real.exp (-N ^ 2 / (16 * t)))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun N : ℝ ↦ -(N ^ 2 / (16 * t))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hquad
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun N ↦ by simp [neg_div]
  have hdenom : Filter.Tendsto (fun N : ℝ ↦ 1 - Real.exp (-N ^ 2 / (16 * t)))
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hexp_zero
  have hnum : Filter.Tendsto (fun N : ℝ ↦ N * Real.exp (-N ^ 2 / (16 * t)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop Filter.tendsto_id :
      Filter.Tendsto (fun N : ℝ ↦ (16 * t) / N) Filter.atTop (nhds 0))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN1
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hN.le (Real.exp_pos _).le)]
    have hexp_ge : 1 + N ^ 2 / (16 * t) ≤ Real.exp (N ^ 2 / (16 * t)) := by
      linarith [Real.add_one_le_exp (N ^ 2 / (16 * t))]
    have hrew : N * Real.exp (-N ^ 2 / (16 * t)) = N / Real.exp (N ^ 2 / (16 * t)) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    have hmul_eq : (16 * t) * (1 + N ^ 2 / (16 * t)) = 16 * t + N ^ 2 := by field_simp [ht.ne']
    rw [hrew, div_le_div_iff₀ (Real.exp_pos _) hN]
    have h1 : (16 * t) * (1 + N ^ 2 / (16 * t)) ≤ (16 * t) * Real.exp (N ^ 2 / (16 * t)) :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    nlinarith [sq_nonneg N]
  have hfull : Filter.Tendsto
      (fun N : ℝ ↦ (2 / Real.sqrt (Real.pi * t)) *
        ((N * Real.exp (-N ^ 2 / (16 * t))) / (1 - Real.exp (-N ^ 2 / (16 * t)))))
      Filter.atTop (nhds ((2 / Real.sqrt (Real.pi * t)) * (0 / 1))) :=
    tendsto_const_nhds.mul (hnum.div hdenom one_ne_zero)
  simp only [zero_div, mul_zero] at hfull
  exact hfull.congr fun N ↦ by ring

/-- **Footnote 4**: In the thermodynamic/bulk limit $N \to \infty$ at fixed $t > 0$ and
$x \in \mathbb{R}$, the periodic finite-size scaling correlator converges to the infinite-system
Glauber–Ising correlation function $\mathrm{erfc}(|x| / (2\sqrt{t}))$. -/
theorem tendsto_periodicScalingCorrelator_atTop {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Filter.Tendsto (fun N : ℝ ↦ periodicScalingCorrelator N t x)
      Filter.atTop (nhds (TauCeti.Real.erfc (|x| / (2 * Real.sqrt t)))) := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  set g₁ : ℝ → ℝ := fun N ↦
    TauCeti.Real.erf ((|x| + N) / (2 * Real.sqrt t)) - TauCeti.Real.erf (|x| / (2 * Real.sqrt t))
  set g₂ : ℝ → ℝ := fun N ↦ periodicScalingCorrelator N t x - g₁ N
  have hg₁ : Filter.Tendsto g₁ Filter.atTop
      (nhds (1 - TauCeti.Real.erf (|x| / (2 * Real.sqrt t)))) := by
    have hb : Filter.Tendsto (fun N : ℝ ↦ (|x| + N) / (2 * Real.sqrt t))
        Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_left Filter.atTop |x| Filter.tendsto_id).atTop_div_const
        (by positivity)
    exact (TauCeti.Real.tendsto_erf_atTop.comp hb).sub tendsto_const_nhds
  have hg₂ : Filter.Tendsto g₂ Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_tail_bound_atTop ht)
    filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * |x|))] with N hN_ge
    have hN1 : 1 ≤ N := (max_le_iff.mp hN_ge).1
    have hNx : 2 * |x| ≤ N := (max_le_iff.mp hN_ge).2
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    dsimp only [g₂, g₁]
    rw [periodicScalingCorrelator_apply, periodicScalingFn_apply]
    have hrew : (∫ w in (0 : ℝ)..(1 : ℝ),
        jacobiThetaThree (Real.pi / 2 * w + Real.pi / 2 * ((|x| / Real.sqrt t) / (N / Real.sqrt t)))
          (Real.exp (-Real.pi ^ 2 / (N / Real.sqrt t) ^ 2))) =
        (N / Real.sqrt (Real.pi * t)) *
          ∫ w in (0 : ℝ)..(1 : ℝ),
            ∑' n : ℤ, Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      have h1 : Real.pi / 2 * w + Real.pi / 2 * ((|x| / Real.sqrt t) / (N / Real.sqrt t)) =
          Real.pi / 2 * (w + |x| / N) := by field_simp [hN.ne', hst]
      have h2 : -Real.pi ^ 2 / (N / Real.sqrt t) ^ 2 = -Real.pi ^ 2 * t / N ^ 2 := by
        rw [div_pow, Real.sq_sqrt ht.le]; field_simp [hN.ne', ht.ne']
      rw [h1, h2, jacobiThetaThree_eq_gaussianLatticeSum hN ht (w + |x| / N)]
    rw [hrew]
    have hsplit_tsum : ∀ w : ℝ,
        (∑' n : ℤ, Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) =
          Real.exp (-((2 * (0 : ℤ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) +
            ∑' n : ℤ, if n = 0 then (0 : ℝ) else
              Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) := by
      intro w
      have hsum : Summable fun n : ℤ ↦
          Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) := by
        refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div
          0 ((w + |x| / N) / 2) (by positivity : 0 < t / N ^ 2)).congr fun n ↦ ?_
        simp only [pow_zero, one_mul]; congr 1; field_simp [hN.ne', ht.ne']; ring
      exact hsum.tsum_eq_add_tsum_ite (0 : ℤ)
    simp_rw [hsplit_tsum]
    have hint0 : IntervalIntegrable
        (fun w : ℝ ↦ Real.exp (-((2 * (0 : ℤ) - (w + |x| / N)) * N) ^ 2 / (4 * t)))
        volume 0 1 :=
      (Real.continuous_exp.comp
        ((((continuous_const.sub (continuous_id.add continuous_const)).mul
          continuous_const).pow 2).neg.div_const _)).intervalIntegrable 0 1
    have hint_tail : IntervalIntegrable
        (fun w : ℝ ↦ ∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) volume 0 1 := by
      have hfull_cont : Continuous fun w : ℝ ↦ (Real.sqrt (Real.pi * t) / N) *
          jacobiThetaThree (Real.pi / 2 * (w + |x| / N)) (Real.exp (-Real.pi ^ 2 * t / N ^ 2)) := by
        have hX : 0 < Real.pi * t / N ^ 2 := by positivity
        have hc := (continuous_jacobiThetaThree_exp_neg_pi_mul hX).comp
          (show Continuous fun w : ℝ ↦ Real.pi / 2 * (w + |x| / N) by fun_prop)
        refine continuous_const.mul (hc.congr fun w ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [show -Real.pi * (Real.pi * t / N ^ 2) = -Real.pi ^ 2 * t / N ^ 2 by ring]
      have hfull_eq : (fun w : ℝ ↦ (Real.sqrt (Real.pi * t) / N) *
            jacobiThetaThree (Real.pi / 2 * (w + |x| / N)) (Real.exp (-Real.pi ^ 2 * t / N ^ 2))) =
          fun w : ℝ ↦ ∑' n : ℤ, Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) := by
        ext w; rw [jacobiThetaThree_eq_gaussianLatticeSum hN ht (w + |x| / N), ← mul_assoc]
        have hrt : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hN.ne', hrt]
      rw [hfull_eq] at hfull_cont
      have hdiff : (fun w : ℝ ↦ ∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) =
          fun w : ℝ ↦
            (∑' n : ℤ, Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))) -
              Real.exp (-((2 * (0 : ℤ) - (w + |x| / N)) * N) ^ 2 / (4 * t)) := by
        ext w; linarith [hsplit_tsum w]
      rw [hdiff]; exact (hfull_cont.intervalIntegrable 0 1).sub hint0
    rw [intervalIntegral.integral_add hint0 hint_tail, mul_add,
      zero_mode_integral_eq_erf_sub hN ht, add_sub_cancel_left,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N / Real.sqrt (Real.pi * t))]
    have hint_bound :
        |∫ w in (0 : ℝ)..(1 : ℝ),
            ∑' n : ℤ, if n = 0 then (0 : ℝ) else
              Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))| ≤
          2 * (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t)))) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        2 * (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t))))) fun w hw ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hw
        have hb := nonzero_modes_tail_bound hN1 hNx ht hw.1.le hw.2
        rw [Real.norm_eq_abs]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N / Real.sqrt (Real.pi * t))] at hb
        have hpref_pos : 0 < N / Real.sqrt (Real.pi * t) := by positivity
        have hrhs : 2 * N / Real.sqrt (Real.pi * t) *
            (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t)))) =
            (N / Real.sqrt (Real.pi * t)) *
              (2 * (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t))))) := by ring
        rw [hrhs] at hb
        exact le_of_mul_le_mul_left hb hpref_pos
      simpa [Real.norm_eq_abs] using hle
    calc (N / Real.sqrt (Real.pi * t)) *
          |∫ w in (0 : ℝ)..(1 : ℝ),
            ∑' n : ℤ, if n = 0 then (0 : ℝ) else
              Real.exp (-((2 * (n : ℝ) - (w + |x| / N)) * N) ^ 2 / (4 * t))|
        ≤ (N / Real.sqrt (Real.pi * t)) *
            (2 * (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t))))) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
      _ = (2 * N / Real.sqrt (Real.pi * t)) *
            (Real.exp (-N ^ 2 / (16 * t)) / (1 - Real.exp (-N ^ 2 / (16 * t)))) := by ring
  have hsum := hg₁.add hg₂
  rw [add_zero, ← TauCeti.Real.erfc_def] at hsum
  exact hsum.congr fun N ↦ by dsimp only [g₂]; ring
end PeriodicScalingAndBulkLimit
end Papers.arxiv_2606_16848
