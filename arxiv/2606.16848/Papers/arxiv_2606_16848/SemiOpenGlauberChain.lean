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

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuum Semi-Open Glauber–Ising Chain: PDE, Symmetries, and Fourier Decomposition

Formalization of Section 2.2 (Equations (2.2.1)–(2.2.5)) and Appendix A (Equations (A.1)–(A.10))
of Malte Henkel's *Exact solution of the Glauber-Ising model on the finite-length semi-open chain*
(`arXiv:2606.16848v2`), under standard Lean axioms:

1. **Semi-open continuum heat PDE & boundary conditions — Equation (2.2.1)**:
   `IsSemiOpenHeatCorrelator` encoding $\partial_t C(t; x) = \frac{1}{2} \partial_x^2 C(t; x)$ with
   $C(t; 0) = 1$ and $C(t; N) = 0$.
2. **Spatial-symmetry continuation & linear decomposition — Equations (2.2.2)–(2.2.4), (A.1)**:
   `SemiOpenContinuationSymm` ($C(t; -x) = 2 - C(t; x)$, $C(t; N) = 0$) and the anti-symmetric
   remainder $B(t; x) = C(t; x) - (1 - x / N)$ vanishing at $0$ and $\pm N$.
3. **Fourier sine coefficients & mode evolution — Equations (2.2.5), (A.2)**:
   `semiOpenSineCoeff`, halving to $[0, N]$ for odd remainders, and exponential decay of
   mode amplitudes $b_k(t) = b_k(0) e^{-\frac{1}{2} (\pi k / N)^2 t}$.
4. **Appendix A Fourier-series decomposition — Equations (A.5)–(A.10)**:
   elementary sine integrals, series terms `semiOpenTermOne`, `semiOpenTermTwo`,
   `semiOpenTermThree`, and reduction of $T_1 + T_3$ and $T_2$ to Jacobi $\vartheta_3$ integrals.

## Source correspondence

* Equation (2.2.1), lines 392–394 (`Glauber-semiouvert.tex`): `IsSemiOpenHeatCorrelator`.
* Equations (2.2.2)–(2.2.4) and (A.1), lines 400–411, 689–691 (`Glauber-semiouvert.tex`):
  `SemiOpenContinuationSymm`, `semiOpenRemainder`, `SemiOpenContinuationSymm.zero_eq`,
  `SemiOpenContinuationSymm.neg_length_eq`, `semiOpenRemainder_zero`, `semiOpenRemainder_length`,
  `semiOpenRemainder_neg_length`, `semiOpenRemainder_neg`.
* Equations (2.2.5) and (A.2), lines 415–417, 694–696 (`Glauber-semiouvert.tex`):
  `semiOpenSineCoeff`, `semiOpenSineCoeff_eq_two_div_integral_zero_length`,
  `hasDerivAt_semiOpenSineMode`.
* Equations (A.5)–(A.10), lines 709–784 (`Glauber-semiouvert.tex`):
  `integral_zero_one_sin_pi_mul_nat`, `integral_neg_one_one_mul_sin_pi_mul_nat`,
  `semiOpenTermOne`, `semiOpenTermTwo`, `semiOpenTermThree`,
  `semiOpenTermOne_add_semiOpenTermThree`, `semiOpenTermTwo_eq`.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped Real Interval

namespace Papers.arxiv_2606_16848

/-! ### 1. Semi-Open Continuum Heat PDE & Boundary Conditions (Equation (2.2.1)) -/

section SemiOpenPDE

/-- **Equation (2.2.1)**: A time-dependent spatial correlation function $C(t; x)$ on a semi-open
chain of length $N$ solves the 1D continuum heat equation
$\partial_t C(t; x) = \frac{1}{2} \partial_x^2 C(t; x)$ for $t > 0$ with boundary conditions
$C(t; 0) = 1$ and $C(t; N) = 0$. -/
@[expose] def IsSemiOpenHeatCorrelator (N : ℝ) (C : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x : ℝ,
    DifferentiableAt ℝ (fun z ↦ C t z) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C t z) y) x ∧
    HasDerivAt (fun s ↦ C s x)
      ((1 / 2) * deriv (fun y ↦ deriv (fun z ↦ C t z) y) x) t) ∧
  (∀ t > 0, C t 0 = 1 ∧ C t N = 0)

/-- Definitional unfolding of `IsSemiOpenHeatCorrelator`. -/
lemma isSemiOpenHeatCorrelator_def (N : ℝ) (C : ℝ → ℝ → ℝ) :
    IsSemiOpenHeatCorrelator N C =
      ((∀ t > 0, ∀ x : ℝ,
        DifferentiableAt ℝ (fun z ↦ C t z) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C t z) y) x ∧
        HasDerivAt (fun s ↦ C s x)
          ((1 / 2) * deriv (fun y ↦ deriv (fun z ↦ C t z) y) x) t) ∧
      (∀ t > 0, C t 0 = 1 ∧ C t N = 0)) := rfl

/-- Characterization of `IsSemiOpenHeatCorrelator`. -/
lemma isSemiOpenHeatCorrelator_iff {N : ℝ} {C : ℝ → ℝ → ℝ} :
    IsSemiOpenHeatCorrelator N C ↔
      (∀ t > 0, ∀ x : ℝ,
        DifferentiableAt ℝ (fun z ↦ C t z) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C t z) y) x ∧
        HasDerivAt (fun s ↦ C s x)
          ((1 / 2) * deriv (fun y ↦ deriv (fun z ↦ C t z) y) x) t) ∧
      (∀ t > 0, C t 0 = 1 ∧ C t N = 0) := Iff.rfl

example (N : ℝ) : ¬ IsSemiOpenHeatCorrelator N (fun _ x ↦ if x = 0 then 1 else 0) := by
  intro h
  have hcont : ContinuousAt (fun z : ℝ ↦ if z = 0 then (1 : ℝ) else 0) 0 :=
    (h.1 1 zero_lt_one 0).1.continuousAt
  have h0 : (if (0 : ℝ) = 0 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn
  have hlim := hcont.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [h0] at hlim
  have hzero : ((fun z : ℝ ↦ if z = 0 then (1 : ℝ) else 0) ∘
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) = fun _ ↦ 0 := by
    ext n
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (div_ne_zero one_ne_zero (by positivity))
  rw [hzero] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

end SemiOpenPDE

/-! ### 2. Spatial-Symmetry Continuation & Decomposition (Eqs. (2.2.2)–(2.2.4), (A.1)) -/

section SpatialSymmetry

/-- **Equation (2.2.2)**: Spatial continuation symmetry $f(-x) = 2 - f(x)$ and right-end
vanishing $f(N) = 0$ on a semi-open segment of length $N$. -/
@[expose] def SemiOpenContinuationSymm (N : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, f (-x) = 2 - f x) ∧ f N = 0

/-- Definitional unfolding of `SemiOpenContinuationSymm`. -/
lemma semiOpenContinuationSymm_def (N : ℝ) (f : ℝ → ℝ) :
    SemiOpenContinuationSymm N f = ((∀ x : ℝ, f (-x) = 2 - f x) ∧ f N = 0) := rfl

/-- Characterization of `SemiOpenContinuationSymm`. -/
lemma semiOpenContinuationSymm_iff {N : ℝ} {f : ℝ → ℝ} :
    SemiOpenContinuationSymm N f ↔ (∀ x : ℝ, f (-x) = 2 - f x) ∧ f N = 0 := Iff.rfl

/-- **Equation (2.2.2)**: The reflection symmetry $f(-x) = 2 - f(x)$ forces $f(0) = 1$. -/
theorem SemiOpenContinuationSymm.zero_eq {N : ℝ} {f : ℝ → ℝ}
    (hf : SemiOpenContinuationSymm N f) : f 0 = 1 := by
  have h := hf.1 0
  rw [neg_zero] at h
  linarith

/-- Evaluating $f(-x) = 2 - f(x)$ at $x = N$ gives $f(-N) = 2$. -/
theorem SemiOpenContinuationSymm.neg_length_eq {N : ℝ} {f : ℝ → ℝ}
    (hf : SemiOpenContinuationSymm N f) : f (-N) = 2 := by
  rw [hf.1 N, hf.2, sub_zero]

/-- **Equation (2.2.2)**: Remainder $B(x) = f(x) - (1 - x / N)$ after subtracting the
stationary linear profile $1 - x / N$. -/
@[expose] noncomputable def semiOpenRemainder (N : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - (1 - x / N)

/-- Definitional unfolding of `semiOpenRemainder`. -/
lemma semiOpenRemainder_def (N : ℝ) (f : ℝ → ℝ) :
    semiOpenRemainder N f = fun x ↦ f x - (1 - x / N) := rfl

/-- Pointwise evaluation of `semiOpenRemainder`. -/
@[simp]
lemma semiOpenRemainder_apply (N : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    semiOpenRemainder N f x = f x - (1 - x / N) := rfl

/-- **Equation (2.2.3)**: $B(0) = 0$. -/
theorem semiOpenRemainder_zero {N : ℝ} {f : ℝ → ℝ}
    (hf : SemiOpenContinuationSymm N f) : semiOpenRemainder N f 0 = 0 := by
  simp [hf.zero_eq]

/-- **Equation (2.2.3)**: $B(N) = 0$ for $N \ne 0$. -/
theorem semiOpenRemainder_length {N : ℝ} (hN : N ≠ 0) {f : ℝ → ℝ}
    (hf : SemiOpenContinuationSymm N f) : semiOpenRemainder N f N = 0 := by
  simp [hf.2, div_self hN]

/-- **Equation (2.2.3)**: $B(-N) = 0$ for $N \ne 0$. -/
theorem semiOpenRemainder_neg_length {N : ℝ} (hN : N ≠ 0) {f : ℝ → ℝ}
    (hf : SemiOpenContinuationSymm N f) : semiOpenRemainder N f (-N) = 0 := by
  simp [hf.neg_length_eq, neg_div, div_self hN]
  ring

/-- **Equations (2.2.4) and (A.1)**: Anti-symmetry $B(-x) = -B(x)$ of the remainder. -/
theorem semiOpenRemainder_neg {N : ℝ} {f : ℝ → ℝ}
    (hf : SemiOpenContinuationSymm N f) (x : ℝ) :
    semiOpenRemainder N f (-x) = -semiOpenRemainder N f x := by
  simp only [semiOpenRemainder_apply, hf.1 x, neg_div]
  ring

end SpatialSymmetry

/-! ### 3. Fourier Sine Coefficients & Mode Evolution (Equations (2.2.5), (A.2)) -/

section FourierModes

/-- **Equation (2.2.5)**: $k$-th Fourier sine coefficient
$b_k = \frac{1}{N} \int_{-N}^{N} B(x) \sin\bigl(\frac{\pi}{N} k x\bigr)\,\mathrm{d}x$. -/
@[expose] noncomputable def semiOpenSineCoeff (N : ℝ) (B : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / N) * ∫ x in (-N)..N, B x * Real.sin (Real.pi / N * (k : ℝ) * x)

/-- Definitional unfolding of `semiOpenSineCoeff`. -/
lemma semiOpenSineCoeff_def (N : ℝ) (B : ℝ → ℝ) (k : ℕ) :
    semiOpenSineCoeff N B k =
      (1 / N) * ∫ x in (-N)..N, B x * Real.sin (Real.pi / N * (k : ℝ) * x) := rfl

/-- For an odd function $B(-x) = -B(x)$, the symmetric Fourier sine integral over $[-N, N]$
doubles the half-interval integral over $[0, N]$. -/
theorem semiOpenSineCoeff_eq_two_div_integral_zero_length (N : ℝ) {B : ℝ → ℝ}
    (hodd : ∀ x : ℝ, B (-x) = -B x) (k : ℕ)
    (hint : IntervalIntegrable
      (fun x ↦ B x * Real.sin (Real.pi / N * (k : ℝ) * x)) volume 0 N) :
    semiOpenSineCoeff N B k =
      (2 / N) * ∫ x in (0 : ℝ)..N, B x * Real.sin (Real.pi / N * (k : ℝ) * x) := by
  let g : ℝ → ℝ := fun x ↦ B x * Real.sin (Real.pi / N * (k : ℝ) * x)
  have heven : ∀ x : ℝ, g (-x) = g x := fun x ↦ by
    simp only [g, hodd x, mul_neg, Real.sin_neg]
    ring
  have hint_neg : IntervalIntegrable g volume (-N) 0 := by
    have h1 := hint.comp_sub_left 0
    simp only [zero_sub, neg_zero] at h1
    exact h1.symm.congr fun x _ ↦ heven x
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_neg hint
  have hneg_eq : (∫ x in (-N)..(0 : ℝ), g x) = ∫ x in (0 : ℝ)..N, g x := by
    have hcomp := intervalIntegral.integral_comp_neg g (a := -N) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun x _ ↦ (heven x).symm
  rw [semiOpenSineCoeff_def]
  change (1 / N) * ∫ x in (-N)..N, g x = (2 / N) * ∫ x in (0 : ℝ)..N, g x
  rw [← hsplit, hneg_eq]
  ring

/-- **Equation (A.2)**: Each Fourier sine mode evolves according to
$\partial_t b_k(t) = -\frac{1}{2} \left(\frac{\pi k}{N}\right)^2 b_k(t)$, solved by
$b_k(t) = b_k(0) \exp\bigl(-\frac{1}{2} (\pi k / N)^2 t\bigr)$. -/
theorem hasDerivAt_semiOpenSineMode (N : ℝ) (k : ℕ) (b₀ t : ℝ) :
    HasDerivAt (fun s ↦ b₀ * Real.exp (-(1 / 2) * (Real.pi * (k : ℝ) / N) ^ 2 * s))
      (-(1 / 2) * (Real.pi * (k : ℝ) / N) ^ 2 *
        (b₀ * Real.exp (-(1 / 2) * (Real.pi * (k : ℝ) / N) ^ 2 * t))) t := by
  let lam : ℝ := -(1 / 2) * (Real.pi * (k : ℝ) / N) ^ 2
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  refine ((hlin.exp).const_mul b₀).congr_deriv ?_
  dsimp only [lam]
  ring

end FourierModes

/-! ### 4. Appendix A Fourier-Series Decomposition (Equations (A.5)–(A.10)) -/

section AppendixADecomposition

/-- **Appendix A (line 736)**: Elementary sine integral
$\int_0^1 \sin(\pi k u)\,\mathrm{d}u = 0$ for even $k \ge 1$ and $2 / (\pi k)$ for odd $k \ge 1$. -/
theorem integral_zero_one_sin_pi_mul_nat (k : ℕ) (hk : k ≠ 0) :
    (∫ u in (0 : ℝ)..(1 : ℝ), Real.sin (Real.pi * (k : ℝ) * u)) =
      if Even k then 0 else 2 / (Real.pi * (k : ℝ)) := by
  have hk0 : Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hk)
  have hderiv : ∀ u ∈ [[(0 : ℝ), (1 : ℝ)]],
      HasDerivAt (fun t ↦ -Real.cos (Real.pi * (k : ℝ) * t) / (Real.pi * (k : ℝ)))
        (Real.sin (Real.pi * (k : ℝ) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t ↦ Real.pi * (k : ℝ) * t) (Real.pi * (k : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (Real.pi * (k : ℝ))
    have h2 := ((Real.hasDerivAt_cos (Real.pi * (k : ℝ) * u)).comp u h1).neg
    refine (h2.div_const (Real.pi * (k : ℝ))).congr_deriv ?_
    field_simp [hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  rw [mul_one, mul_zero, Real.cos_zero,
    show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h), he.neg_one_pow]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ho)), ho.neg_one_pow]
    ring

/-- **Appendix A (line 750)**: Elementary weighted sine integral
$\int_{-1}^1 u \sin(\pi k u)\,\mathrm{d}u = -\frac{2}{\pi k} (-1)^k$ for $k \ge 1$. -/
theorem integral_neg_one_one_mul_sin_pi_mul_nat (k : ℕ) (hk : k ≠ 0) :
    (∫ u in (-1 : ℝ)..(1 : ℝ), u * Real.sin (Real.pi * (k : ℝ) * u)) =
      -2 / (Real.pi * (k : ℝ)) * (-1 : ℝ) ^ k := by
  let a : ℝ := Real.pi * (k : ℝ)
  have ha0 : a ≠ 0 := mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hk)
  have hderiv : ∀ u ∈ [[(-1 : ℝ), (1 : ℝ)]],
      HasDerivAt (fun t ↦ Real.sin (a * t) / a ^ 2 - t * Real.cos (a * t) / a)
        (u * Real.sin (a * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have hsin := ((Real.hasDerivAt_sin (a * u)).comp u hlin).div_const (a ^ 2)
    have hcos := (Real.hasDerivAt_cos (a * u)).comp u hlin
    have hprod := ((hasDerivAt_id u).mul hcos).div_const a
    refine (hsin.sub hprod).congr_deriv ?_
    simp only [Function.comp_apply, id_eq, one_mul]
    field_simp [ha0]
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ u * Real.sin (a * u)) volume (-1) 1 :=
    (continuous_id.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha_pi : a = (k : ℝ) * Real.pi := by dsimp only [a]; ring
  rw [mul_one, mul_neg_one, Real.sin_neg, Real.cos_neg, ha_pi,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

/-- **Equations (A.5c)–(A.6)**: First Fourier series contribution $T_1(N, t, x)$ in Appendix A. -/
@[expose] noncomputable def semiOpenTermOne (N t x : ℝ) : ℝ :=
  -(2 / N) * ∫ x' in (0 : ℝ)..N,
    ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
      Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x)

/-- Definitional unfolding of `semiOpenTermOne`. -/
lemma semiOpenTermOne_def (N t x : ℝ) :
    semiOpenTermOne N t x =
      -(2 / N) * ∫ x' in (0 : ℝ)..N,
        ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
          Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
            Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x) := rfl

/-- **Equations (A.5c)–(A.10)**: Second (initial-condition) Fourier series contribution
$T_2(N, C_0, t, x)$ in Appendix A. -/
@[expose] noncomputable def semiOpenTermTwo (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(1 / N) * ∫ x' in (0 : ℝ)..N, C₀ x' *
    ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
      (Real.cos (Real.pi / N * (x' + x) * ((n + 1 : ℕ) : ℝ)) -
        Real.cos (Real.pi / N * (x' - x) * ((n + 1 : ℕ) : ℝ)))

/-- Definitional unfolding of `semiOpenTermTwo`. -/
lemma semiOpenTermTwo_def (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    semiOpenTermTwo N C₀ t x =
      -(1 / N) * ∫ x' in (0 : ℝ)..N, C₀ x' *
        ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
          (Real.cos (Real.pi / N * (x' + x) * ((n + 1 : ℕ) : ℝ)) -
            Real.cos (Real.pi / N * (x' - x) * ((n + 1 : ℕ) : ℝ))) := rfl

/-- **Equations (A.5c)–(A.7)**: Third Fourier series contribution $T_3(N, t, x)$ in Appendix A. -/
@[expose] noncomputable def semiOpenTermThree (N t x : ℝ) : ℝ :=
  (1 / N) * ∫ x' in (-N)..N, (x' / N) *
    ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
      Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x)

/-- Definitional unfolding of `semiOpenTermThree`. -/
lemma semiOpenTermThree_def (N t x : ℝ) :
    semiOpenTermThree N t x =
      (1 / N) * ∫ x' in (-N)..N, (x' / N) *
        ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
          Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
            Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x) := rfl

private lemma summable_semiOpenMode_exp {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    Summable fun n : ℕ ↦
      Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) := by
  have hs : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
  have heq : (fun n : ℕ ↦
      Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t)) =
      fun n : ℕ ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * t / (2 * N ^ 2))) := by
    ext n; congr 1; field_simp [hN.ne']
  rw [heq]; exact Real.summable_exp_neg_pi_mul_sq_nat hs

private lemma norm_mode_sin_mul_sin_le (N t x' x : ℝ) (n : ℕ) :
    ‖Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x)‖ ≤
      Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x')| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
  calc Real.exp _ * |Real.sin _| * |Real.sin _| ≤ Real.exp _ * 1 * 1 := by gcongr
    _ = Real.exp _ := by ring

private lemma hasSum_semiOpenTermOne {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      if Even (n + 1) then (0 : ℝ) else
        -(4 / Real.pi) *
          Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (1 / ((n + 1 : ℕ) : ℝ)) * Real.sin (Real.pi * x / N * ((n + 1 : ℕ) : ℝ)))
      (semiOpenTermOne N t x) := by
  have hdom := summable_semiOpenMode_exp hN ht
  have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := N) (μ := volume)
    (F := fun n x' ↦
      Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x))
    (fun n _ ↦ Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t))
    (fun n ↦ (Continuous.aestronglyMeasurable
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        continuous_const)).restrict)
    (fun n ↦ ae_of_all _ fun x' _ ↦ norm_mode_sin_mul_sin_le N t x' x n)
    (ae_of_all _ fun _ _ ↦ hdom) (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun x' _ ↦
      Summable.hasSum (hdom.of_norm_bounded fun n ↦ norm_mode_sin_mul_sin_le N t x' x n))
  have hscaled := hhas.mul_left (-(2 / N))
  rw [← semiOpenTermOne_def] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * u)) (a := (0 : ℝ)) (b := N) hN.ne'
  simp only [zero_div, div_self hN.ne', smul_eq_mul] at hcomp
  have hfun : (fun x' : ℝ ↦ Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N))) =
      fun x' : ℝ ↦ Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') := by ext x'; congr 1; ring
  rw [hfun, integral_zero_one_sin_pi_mul_nat (n + 1) (Nat.succ_ne_zero n)] at hcomp
  rw [hcomp]
  split_ifs with he
  · ring
  · rw [show -(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t =
        -Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 by field_simp [hN.ne'],
      show Real.pi / N * ((n + 1 : ℕ) : ℝ) * x =
        Real.pi * x / N * ((n + 1 : ℕ) : ℝ) by ring]
    field_simp [hN.ne', Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]; ring

private lemma hasSum_semiOpenTermThree {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      -(2 / Real.pi) *
        Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) *
        (1 / ((n + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (n + 1) *
        Real.sin (Real.pi * x / N * ((n + 1 : ℕ) : ℝ)))
      (semiOpenTermThree N t x) := by
  have hdom := summable_semiOpenMode_exp hN ht
  have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -N) (b := N) (μ := volume)
    (F := fun n x' ↦
      (x' / N) * (Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x)))
    (fun n _ ↦ Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t))
    (fun n ↦ (Continuous.aestronglyMeasurable
      ((continuous_id.div_const N).mul
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          continuous_const))).restrict)
    (fun n ↦ ae_of_all _ fun x' hx' ↦ by
      rw [uIoc_of_le (by linarith)] at hx'
      have hx'_abs : |x' / N| ≤ 1 := by
        rw [abs_div, abs_of_pos hN, div_le_one hN, abs_le]; exact ⟨hx'.1.le, hx'.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hx'_abs (norm_mode_sin_mul_sin_le N t x' x n) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    (ae_of_all _ fun _ _ ↦ hdom) (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun x' _ ↦
      (Summable.hasSum (hdom.of_norm_bounded fun n ↦ norm_mode_sin_mul_sin_le N t x' x n)).mul_left
        (x' / N))
  have hscaled := hhas.mul_left (1 / N)
  rw [← semiOpenTermThree_def] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  have hrew : (fun x' : ℝ ↦
      (x' / N) * (Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') *
        Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x))) =
      fun x' : ℝ ↦
        (Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
          Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x)) *
          ((x' / N) * Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x')) := by ext x'; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ u * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * u)) (a := -N) (b := N) hN.ne'
  simp only [neg_div, div_self hN.ne', smul_eq_mul] at hcomp
  have hfun : (fun x' : ℝ ↦ (x' / N) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N))) =
      fun x' : ℝ ↦ (x' / N) * Real.sin (Real.pi / N * ((n + 1 : ℕ) : ℝ) * x') := by
    ext x'; congr 2; ring
  rw [hfun, integral_neg_one_one_mul_sin_pi_mul_nat (n + 1) (Nat.succ_ne_zero n)] at hcomp
  rw [hcomp, show -(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t =
      -Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 by field_simp [hN.ne'],
    show Real.pi / N * ((n + 1 : ℕ) : ℝ) * x = Real.pi * x / N * ((n + 1 : ℕ) : ℝ) by ring]
  field_simp [hN.ne', Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma hasSum_semiOpenTermOne_add_semiOpenTermThree {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (x : ℝ) :
    HasSum (fun n : ℕ ↦
      -(2 / Real.pi) *
        Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) *
        (1 / ((n + 1 : ℕ) : ℝ)) * Real.sin (Real.pi * x / N * ((n + 1 : ℕ) : ℝ)))
      (semiOpenTermOne N t x + semiOpenTermThree N t x) := by
  refine ((hasSum_semiOpenTermOne hN ht x).add (hasSum_semiOpenTermThree hN ht x)).congr_fun
    fun n ↦ ?_
  rcases Nat.even_or_odd (n + 1) with he | ho
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h), he.neg_one_pow]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ho)), ho.neg_one_pow]
    ring

/-- **Equation (A.8)**: Series representation of $T_1 + T_3$ for $N > 0$ and $t > 0$. -/
theorem semiOpenTermOne_add_semiOpenTermThree_eq_tsum {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (x : ℝ) :
    semiOpenTermOne N t x + semiOpenTermThree N t x =
      -(2 / Real.pi) * ∑' n : ℕ,
        Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (1 / ((n + 1 : ℕ) : ℝ)) * Real.sin (Real.pi * x / N * ((n + 1 : ℕ) : ℝ)) := by
  rw [← (hasSum_semiOpenTermOne_add_semiOpenTermThree hN ht x).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- **Equation (A.9)**: Reduction of $T_1 + T_3$ to a Jacobi $\vartheta_3$ integral for $N > 0$
and $t > 0$:
$$T_1 + T_3 = \frac{x}{N} - \frac{1}{N} \int_0^x
\vartheta_3\left(\frac{\pi}{2}\frac{x'}{N}, e^{-\pi^2 t / (2 N^2)}\right)\,\mathrm{d}x'.$$ -/
theorem semiOpenTermOne_add_semiOpenTermThree {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    semiOpenTermOne N t x + semiOpenTermThree N t x =
      x / N - (1 / N) * ∫ x' in (0 : ℝ)..x,
        jacobiThetaThree (Real.pi / 2 * (x' / N)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) := by
  let s : ℝ := t / (2 * N ^ 2)
  have hs : 0 < s := div_pos ht (by positivity)
  have hpi : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hq : -Real.pi ^ 2 * t / (2 * N ^ 2) = -Real.pi ^ 2 * s := by
    dsimp only [s]; field_simp [hN.ne']
  have hdom : Summable fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [show (fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2)) =
      fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * s)) by
        ext n; congr 2; ring]
    exact (Real.summable_exp_neg_pi_mul_sq_nat hpi).mul_left 2
  have hhas_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := x) (μ := volume)
    (F := fun n x' ↦
      2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N)))
    (fun n _ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2))
    (fun n ↦ (Continuous.aestronglyMeasurable
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.div_const N))))).restrict)
    (fun n ↦ ae_of_all _ fun x' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (ae_of_all _ fun _ _ ↦ hdom) (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun x' _ ↦ by
      have hsum : Summable fun n : ℕ ↦
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * s)) *
            Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N / 2)) := by
        refine (Real.summable_exp_neg_pi_mul_sq_nat hpi).of_norm_bounded fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      have hhs : HasSum (fun n : ℕ ↦
          2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N)))
          (jacobiThetaThree (Real.pi / 2 * (x' / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) - 1) := by
        rw [hq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs (x' / N),
          Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hpi (x' / N / 2), add_sub_cancel_left]
        refine (hsum.hasSum.mul_left 2).congr_fun fun n ↦ ?_
        rw [← mul_assoc]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
      exact hhs)
  have hscaled := hhas_int.mul_left (-(1 / N))
  have hterm : ∀ n : ℕ,
      -(1 / N) * (∫ x' in (0 : ℝ)..x,
        2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N))) =
      -(2 / Real.pi) *
        Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) *
        (1 / ((n + 1 : ℕ) : ℝ)) * Real.sin (Real.pi * x / N * ((n + 1 : ℕ) : ℝ)) := by
    intro n
    rw [intervalIntegral.integral_const_mul]
    let c : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) / N
    have hc0 : c ≠ 0 := div_ne_zero
      (mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) hN.ne'
    have hderiv : ∀ x' ∈ [[(0 : ℝ), x]],
        HasDerivAt (fun z ↦ Real.sin (c * z) / c)
          (Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (x' / N))) x' := by
      intro x' _
      have h1 : HasDerivAt (fun z : ℝ ↦ c * z) c x' := by
        simpa using (hasDerivAt_id x').const_mul c
      refine (((Real.hasDerivAt_sin (c * x')).comp x' h1).div_const c).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc0]; congr 1; dsimp only [c]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.div_const N))).intervalIntegrable 0 x)]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
    rw [← hq]; dsimp only [c]
    rw [show Real.pi * ((n + 1 : ℕ) : ℝ) / N * x = Real.pi * x / N * ((n + 1 : ℕ) : ℝ) by ring]
    field_simp [hN.ne', Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  simp_rw [hterm] at hscaled
  have heq := (hasSum_semiOpenTermOne_add_semiOpenTermThree hN ht x).unique hscaled
  have hint1 : IntervalIntegrable
      (fun x' ↦ jacobiThetaThree (Real.pi / 2 * (x' / N))
        (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) volume 0 x :=
    (((continuous_jacobiTheta₂Cos hpi).comp ((continuous_id.div_const N).div_const 2)).congr
      fun x' ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [hq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs (x' / N)]).intervalIntegrable 0 x
  have hsub := intervalIntegral.integral_sub hint1 (intervalIntegrable_const (c := 1))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsub
  rw [heq, hsub]; ring

/-- **Equation (A.10)**: Reduction of $T_2$ to a Jacobi $\vartheta_3$ integral for $N > 0$ and
$t > 0$:
$$T_2 = -\frac{1}{2N} \int_0^N C_0(x') \left[
\vartheta_3\left(\frac{\pi}{2}\frac{x + x'}{N}, e^{-\pi^2 t / (2 N^2)}\right) -
\vartheta_3\left(\frac{\pi}{2}\frac{x - x'}{N}, e^{-\pi^2 t / (2 N^2)}\right)\right]
\,\mathrm{d}x'.$$ -/
theorem semiOpenTermTwo_eq {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (C₀ : ℝ → ℝ) (x : ℝ) :
    semiOpenTermTwo N C₀ t x =
      -(1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
          jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) := by
  have hdom := summable_semiOpenMode_exp hN ht
  rw [semiOpenTermTwo_def]
  have hint_eq :
      (∫ x' in (0 : ℝ)..N, C₀ x' *
        ∑' n : ℕ, Real.exp (-(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t) *
          (Real.cos (Real.pi / N * (x' + x) * ((n + 1 : ℕ) : ℝ)) -
            Real.cos (Real.pi / N * (x' - x) * ((n + 1 : ℕ) : ℝ)))) =
      (1 / 2) * ∫ x' in (0 : ℝ)..N, C₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
          jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    rw [jacobiThetaThree_eq_one_add_two_mul_tsum, jacobiThetaThree_eq_one_add_two_mul_tsum]
    have hs_cos : ∀ a : ℝ, Summable fun n : ℕ ↦
        Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)) ^ ((n + 1) ^ 2) *
          Real.cos (2 * ((n + 1 : ℕ) : ℝ) * (Real.pi / 2 * (a / N))) := fun a ↦ by
      refine hdom.of_norm_bounded fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _), ← Real.exp_nat_mul,
        show (((n + 1) ^ 2 : ℕ) : ℝ) * (-Real.pi ^ 2 * t / (2 * N ^ 2)) =
          -(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t by
            push_cast; field_simp [hN.ne'] ]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← (hs_cos (x + x')).tsum_sub (hs_cos (x - x')),
      mul_left_comm (1 / 2 : ℝ) (C₀ x'), ← mul_assoc (1 / 2 : ℝ) 2,
      one_div_mul_cancel two_ne_zero, one_mul]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [← mul_sub, ← Real.exp_nat_mul,
      show (((n + 1) ^ 2 : ℕ) : ℝ) * (-Real.pi ^ 2 * t / (2 * N ^ 2)) =
        -(1 / 2) * (Real.pi * ((n + 1 : ℕ) : ℝ) / N) ^ 2 * t by
          push_cast; field_simp [hN.ne'] ,
      show 2 * ((n + 1 : ℕ) : ℝ) * (Real.pi / 2 * ((x + x') / N)) =
        Real.pi / N * (x' + x) * ((n + 1 : ℕ) : ℝ) by ring,
      show 2 * ((n + 1 : ℕ) : ℝ) * (Real.pi / 2 * ((x - x') / N)) =
        -(Real.pi / N * (x' - x) * ((n + 1 : ℕ) : ℝ)) by ring, Real.cos_neg]
  rw [hint_eq]; ring

end AppendixADecomposition

end Papers.arxiv_2606_16848
