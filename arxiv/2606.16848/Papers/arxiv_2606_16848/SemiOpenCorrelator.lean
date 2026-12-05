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

public import Papers.arxiv_2606_16848.SemiOpenGlauberChain
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Continuum Semi-Open Glauber–Ising Chain: Exact Correlator, Bulk Limit, and Scaling Ansatz

Formalization of Sections 2.2 (Equations (2.2.6)–(2.2.7a)) and 2.3 (Equations (2.3.1)–(2.3.3))
of Malte Henkel's *Exact solution of the Glauber-Ising model on the finite-length semi-open chain*
(`arXiv:2606.16848v2`), under standard Lean axioms:

1. **Exact semi-open correlation function & infinite-size limit — Equations (2.2.6), (2.2.7a)**:
   `semiOpenCorrelatorAux`, `semiOpenCorrelator`, `semiOpenScalingFn`,
   `semiOpenScalingCorrelator`, verification of `SemiOpenContinuationSymm` and
   `IsSemiOpenHeatCorrelator`, and the bulk limit $C_\infty(t; x) = \mathrm{erfc}(|x| / \sqrt{2t})$.
2. **Approximate single-variable scaling ansatz — Equations (2.3.1)–(2.3.3)**:
   `approxScalingAnsatz`, `approxSemiOpenCorrelator`, second-order ODE
   $F''(\mathfrak{u}) + \mathfrak{u} F'(\mathfrak{u}) = 0$ with $F(0) = 1$ and
   $F(N / \sqrt{t}) = 0$, Gaussian integral and $\mathrm{erfc}$ ratio forms, and the
   $N \to \infty$ limit $\mathrm{erfc}(|x| / \sqrt{2t})$.

## Source correspondence

* Equations (2.2.6) and (2.2.7a), lines 420–445, 476 (`Glauber-semiouvert.tex`):
  `semiOpenCorrelatorAux`, `semiOpenCorrelator`, `semiOpenScalingFn`,
  `semiOpenScalingCorrelator`, `semiOpenCorrelatorAux_eq_decomp`,
  `semiOpenContinuationSymm_semiOpenCorrelatorAux`,
  `isSemiOpenHeatCorrelator_semiOpenCorrelatorAux`,
  `semiOpenCorrelator_zero_init_eq_semiOpenScalingCorrelator`,
  `semiOpenScalingCorrelator_eq_semiOpenScalingFn`, `tendsto_semiOpenScalingCorrelator_atTop`.
* Equations (2.3.1)–(2.3.3), lines 493–511 (`Glauber-semiouvert.tex`):
  `approxScalingAnsatz`, `approxSemiOpenCorrelator`, `hasDerivAt_approxScalingODE`,
  `approxSemiOpenCorrelator_eq_integral_ratio`, `approxSemiOpenCorrelator_eq_erfc_ratio`,
  `tendsto_approxSemiOpenCorrelator_atTop`.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped Real Interval

namespace Papers.arxiv_2606_16848

/-! ### 1. Exact Semi-Open Correlator, Heat PDE & Bulk Limit (Equations (2.2.6), (2.2.7a)) -/

section SemiOpenCorrelator

/-- **Equation (2.2.6) (analytically continued)**: Exact semi-open correlation function
$C(t; x)$ prior to the $|x|$ reflection reduction. -/
@[expose] noncomputable def semiOpenCorrelatorAux (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  1 - (∫ u in (0 : ℝ)..(x / N),
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) +
    (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
      (jacobiThetaThree (Real.pi / 2 * ((x - x') / N)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
        jacobiThetaThree (Real.pi / 2 * ((x + x') / N)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))))

/-- Definitional unfolding of `semiOpenCorrelatorAux`. -/
lemma semiOpenCorrelatorAux_def (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    semiOpenCorrelatorAux N C₀ t x =
      1 - (∫ u in (0 : ℝ)..(x / N),
            jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) +
        (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
          (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
            jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) := rfl

/-- **Equation (2.2.6)**: Physical semi-open correlation function
$C(t; x) = C_{\mathrm{aux}}(t; |x|)$ on $[-N, N]$. -/
@[expose] noncomputable def semiOpenCorrelator (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  semiOpenCorrelatorAux N C₀ t |x|

/-- Definitional unfolding of `semiOpenCorrelator`. -/
lemma semiOpenCorrelator_def (N : ℝ) (C₀ : ℝ → ℝ) (t x : ℝ) :
    semiOpenCorrelator N C₀ t x = semiOpenCorrelatorAux N C₀ t |x| := rfl

/-- **Equation (2.2.7a) (two-variable finite-size scaling function)**:
$F_C^{\mathrm{semi}}(u, v) = 1 - \int_0^{u/v} \vartheta_3\bigl(\frac{\pi}{2} w,
e^{-\pi^2 / (2 v^2)}\bigr)\,\mathrm{d}w$. -/
@[expose] noncomputable def semiOpenScalingFn (u v : ℝ) : ℝ :=
  1 - ∫ w in (0 : ℝ)..(u / v),
    jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 / (2 * v ^ 2)))

/-- Definitional unfolding of `semiOpenScalingFn`. -/
lemma semiOpenScalingFn_def (u v : ℝ) :
    semiOpenScalingFn u v =
      1 - ∫ w in (0 : ℝ)..(u / v),
        jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 / (2 * v ^ 2))) := rfl

/-- **Equation (2.2.7a)**: Leading scaling semi-open correlation function
$C^{\mathrm{semi}}(t; x) = 1 - \int_0^{|x|/N} \vartheta_3\bigl(\frac{\pi}{2} w,
e^{-\pi^2 t / (2 N^2)}\bigr)\,\mathrm{d}w$. -/
@[expose] noncomputable def semiOpenScalingCorrelator (N t x : ℝ) : ℝ :=
  1 - ∫ w in (0 : ℝ)..(|x| / N),
    jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))

/-- Definitional unfolding of `semiOpenScalingCorrelator`. -/
lemma semiOpenScalingCorrelator_def (N t x : ℝ) :
    semiOpenScalingCorrelator N t x =
      1 - ∫ w in (0 : ℝ)..(|x| / N),
        jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) := rfl

/-- **Appendix A (Eqs. (A.5c), (A.9), (A.10), (2.2.6))**: Agreement between the Fourier-series
decomposition $1 - x / N + T_1 + T_2 + T_3$ and `semiOpenCorrelatorAux` for $N > 0$ and $t > 0$. -/
theorem semiOpenCorrelatorAux_eq_decomp {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (C₀ : ℝ → ℝ) (x : ℝ) :
    semiOpenCorrelatorAux N C₀ t x =
      1 - x / N + semiOpenTermOne N t x + semiOpenTermTwo N C₀ t x +
        semiOpenTermThree N t x := by
  have h13 := semiOpenTermOne_add_semiOpenTermThree hN ht x
  have h2 := semiOpenTermTwo_eq hN ht C₀ x
  have hcomp := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))))
    (a := (0 : ℝ)) (b := x) hN.ne'
  simp only [zero_div, smul_eq_mul] at hcomp
  have hfirst : (1 / N) * ∫ x' in (0 : ℝ)..x,
        jacobiThetaThree (Real.pi / 2 * (x' / N)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) =
      ∫ u in (0 : ℝ)..(x / N),
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) := by
    rw [hcomp]; field_simp [hN.ne']
  have hsecond :
      -(1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
          jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) =
      (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
          jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x' _ ↦ by ring
  rw [semiOpenCorrelatorAux_def, ← hfirst, ← hsecond,
    show 1 - x / N + semiOpenTermOne N t x + semiOpenTermTwo N C₀ t x +
        semiOpenTermThree N t x =
      1 - x / N + (semiOpenTermOne N t x + semiOpenTermThree N t x) +
        semiOpenTermTwo N C₀ t x by ring,
    h13, h2]; ring

/-- **Equations (2.2.1)–(2.2.2)**: For $N > 0$ and $t > 0$, `semiOpenCorrelatorAux N C₀ t`
satisfies the semi-open spatial reflection symmetry $C(t; -x) = 2 - C(t; x)$ and right-end
vanishing $C(t; N) = 0$. -/
theorem semiOpenContinuationSymm_semiOpenCorrelatorAux {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (C₀ : ℝ → ℝ) :
    SemiOpenContinuationSymm N (semiOpenCorrelatorAux N C₀ t) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [semiOpenCorrelatorAux_def, neg_div]
    have h1 : (∫ u in (0 : ℝ)..(-(x / N)),
          jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) =
        -∫ u in (0 : ℝ)..(x / N),
          jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) := by
      have hev : (∫ u in (0 : ℝ)..(-(x / N)),
            jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) =
          ∫ u in (0 : ℝ)..(-(x / N)),
            jacobiThetaThree (Real.pi / 2 * (-u)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [mul_neg, jacobiThetaThree_neg_left]
      have hcomp := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ jacobiThetaThree (Real.pi / 2 * u)
          (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) (a := (0 : ℝ)) (b := -(x / N))
      simp only [neg_zero, neg_neg] at hcomp
      rw [hev, hcomp, intervalIntegral.integral_symm]
    have h2 : (∫ x' in (0 : ℝ)..N, C₀ x' *
          (jacobiThetaThree (Real.pi / 2 * ((-x - x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
            jacobiThetaThree (Real.pi / 2 * ((-x + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))))) =
        -∫ x' in (0 : ℝ)..N, C₀ x' *
          (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
            jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      rw [show Real.pi / 2 * ((-x - x') / N) = -(Real.pi / 2 * ((x + x') / N)) by ring,
        show Real.pi / 2 * ((-x + x') / N) = -(Real.pi / 2 * ((x - x') / N)) by ring,
        jacobiThetaThree_neg_left, jacobiThetaThree_neg_left]
      ring
    rw [h1, h2]; ring
  · rw [semiOpenCorrelatorAux_def, div_self hN.ne']
    let s : ℝ := t / (2 * N ^ 2)
    have hs : 0 < s := div_pos ht (by positivity)
    have hq : -Real.pi ^ 2 * t / (2 * N ^ 2) = -Real.pi ^ 2 * s := by
      dsimp only [s]; field_simp [hN.ne']
    have h1 : (∫ u in (0 : ℝ)..(1 : ℝ),
          jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) = 1 := by
      rw [hq]; exact integral_jacobiThetaThree_zero_one hs
    have h2 : (∫ x' in (0 : ℝ)..N, C₀ x' *
          (jacobiThetaThree (Real.pi / 2 * ((N - x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) -
            jacobiThetaThree (Real.pi / 2 * ((N + x') / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))))) = 0 := by
      refine (intervalIntegral.integral_congr fun x' _ ↦ ?_).trans
        intervalIntegral.integral_zero
      have ha : Real.pi / 2 * ((N - x') / N) = -(Real.pi / 2 * ((N + x') / N)) + Real.pi := by
        field_simp [hN.ne']; ring
      rw [ha, jacobiThetaThree_add_pi, jacobiThetaThree_neg_left, sub_self, mul_zero]
    rw [h1, h2]; ring

private lemma summable_succ_pow_two_mul_exp {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  have hpiX : 0 < Real.pi * X := mul_pos Real.pi_pos hX
  refine ((Real.summable_exp_neg_pi_mul_sq_nat (half_pos hX)).mul_left
    (2 / (Real.pi * X))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  let c : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (X / 2)
  have hle : c * Real.exp (-c) ≤ 1 := by
    have h1 := Real.add_one_le_exp c
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos c), one_mul]; linarith
  have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) = Real.exp (-c) * Real.exp (-c) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
  have hmul2 : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c) ≤ 2 / (Real.pi * X) := by
    rw [le_div_iff₀ hpiX]
    have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c) * (Real.pi * X) = 2 * (c * Real.exp (-c)) := by
      dsimp only [c]; ring
    linarith
  rw [hexp, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hmul2 (Real.exp_pos (-c)).le).trans_eq
    (by dsimp only [c]; ring)

private lemma summable_succ_mul_exp {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  refine (summable_succ_pow_two_mul_exp hX).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [sq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

private lemma hasDerivAt_jacobiTheta₂Cos_deriv_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (deriv (Real.jacobiTheta₂Cos X))
      (-8 * Real.pi ^ 2 * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) Y := by
  rw [show deriv (Real.jacobiTheta₂Cos X) = fun y : ℝ ↦
      -4 * Real.pi * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) from
    funext fun y ↦ Real.deriv_jacobiTheta₂Cos_right hX y]
  have hsumY : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := by
    refine (summable_succ_mul_exp hX).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have htsum : HasDerivAt
      (fun z : ℝ ↦ ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z))
      (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          (2 * Real.pi) * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) Y :=
    hasDerivAt_tsum
      (g' := fun (n : ℕ) (y : ℝ) ↦
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          (2 * Real.pi) * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
      ((summable_succ_pow_two_mul_exp hX).mul_right (2 * Real.pi))
      (fun n y ↦ by
        have h1 : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z)
            (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) y := by
          simpa using (hasDerivAt_id y).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
        refine (((Real.hasDerivAt_sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)).comp y h1).const_mul
          (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X))).congr_deriv ?_
        ring)
      (fun n y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      hsumY Y
  refine (htsum.const_mul (-4 * Real.pi)).congr_deriv ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

private lemma jacobiTheta₂Cos_heat_eq {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun x : ℝ ↦ Real.jacobiTheta₂Cos x Y) X =
      (1 / (4 * Real.pi)) * deriv (deriv (Real.jacobiTheta₂Cos X)) Y := by
  rw [Real.deriv_jacobiTheta₂Cos_left hX Y, (hasDerivAt_jacobiTheta₂Cos_deriv_right hX Y).deriv]
  field_simp [Real.pi_ne_zero]
  rw [mul_comm _ (4 : ℝ), ← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num]
  exact congrArg (fun s : ℝ ↦ -(8 * s)) (tsum_congr fun n ↦ by ring)

private lemma tsum_succ_pow_two_mul_exp_anti {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (h : X₁ ≤ X₂) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₂)) ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₁) :=
  (summable_succ_pow_two_mul_exp (hX₁.trans_le h)).tsum_le_tsum (fun n ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left h
        (by positivity : (0 : ℝ) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)
      linarith)) (sq_nonneg _)) (summable_succ_pow_two_mul_exp hX₁)

private lemma abs_deriv_jacobiTheta₂Cos_right_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (Real.jacobiTheta₂Cos X) Y| ≤
      4 * Real.pi * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  have hpi : 0 < 4 * Real.pi := by have := Real.pi_pos; positivity
  rw [Real.deriv_jacobiTheta₂Cos_right hX Y, abs_mul,
    show |-4 * Real.pi| = 4 * Real.pi by rw [abs_of_neg (by linarith)]; ring]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  have hterm : ∀ n : ℕ,
      ‖((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)‖ ≤
        ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hnorm := (summable_succ_mul_exp hX).of_norm_bounded hterm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm.norm).trans
    (hnorm.norm.tsum_le_tsum hterm (summable_succ_mul_exp hX))

private lemma abs_deriv_deriv_jacobiTheta₂Cos_right_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (deriv (Real.jacobiTheta₂Cos X)) Y| ≤
      8 * Real.pi ^ 2 * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  have hpi : 0 < 8 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
  rw [(hasDerivAt_jacobiTheta₂Cos_deriv_right hX Y).deriv, abs_mul,
    show |-8 * Real.pi ^ 2| = 8 * Real.pi ^ 2 by rw [abs_of_neg (by linarith)]; ring]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  have hterm : ∀ n : ℕ,
      ‖((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)‖ ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hnorm := (summable_succ_pow_two_mul_exp hX).of_norm_bounded hterm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm.norm).trans
    (hnorm.norm.tsum_le_tsum hterm (summable_succ_pow_two_mul_exp hX))

private lemma hasDerivAt_thetaKernel_t {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) (w / 2))
      ((Real.pi / (2 * N ^ 2)) *
        deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X (w / 2)) (Real.pi * t / (2 * N ^ 2))) t := by
  have hX : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / (2 * N ^ 2)) (Real.pi / (2 * N ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * N ^ 2)
  refine ((Real.hasDerivAt_jacobiTheta₂Cos_left hX (w / 2)).comp t hlin).congr_deriv ?_
  rw [Real.deriv_jacobiTheta₂Cos_left hX (w / 2)]; ring

private lemma hasDerivAt_thetaKernel_x {N X : ℝ} (hX : 0 < X) (a x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.jacobiTheta₂Cos X ((z - a) / (2 * N)))
      ((1 / (2 * N)) * deriv (Real.jacobiTheta₂Cos X) ((x - a) / (2 * N))) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ (z - a) / (2 * N)) (1 / (2 * N)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (2 * N)
  refine ((Real.hasDerivAt_jacobiTheta₂Cos_right hX ((x - a) / (2 * N))).comp x hlin).congr_deriv ?_
  rw [Real.deriv_jacobiTheta₂Cos_right hX ((x - a) / (2 * N))]; ring

private lemma hasDerivAt_thetaKernel_xx {N X : ℝ} (hX : 0 < X) (a x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ deriv (Real.jacobiTheta₂Cos X) ((z - a) / (2 * N)))
      ((1 / (2 * N)) * deriv (deriv (Real.jacobiTheta₂Cos X)) ((x - a) / (2 * N))) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ (z - a) / (2 * N)) (1 / (2 * N)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (2 * N)
  refine ((hasDerivAt_jacobiTheta₂Cos_deriv_right
    hX ((x - a) / (2 * N))).comp x hlin).congr_deriv ?_
  rw [(hasDerivAt_jacobiTheta₂Cos_deriv_right hX ((x - a) / (2 * N))).deriv, mul_comm]

private lemma continuous_thetaDiff_x {N : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Continuous fun x' : ℝ ↦ f ((x - x') / (2 * N)) - f ((x + x') / (2 * N)) :=
  (hf.comp ((continuous_const.sub continuous_id).div_const (2 * N))).sub
    (hf.comp ((continuous_const.add continuous_id).div_const (2 * N)))

private lemma continuous_tsum_trig_series (c : ℝ) {a : ℕ → ℝ} (ha : Summable a)
    (ha_nonneg : ∀ n, 0 ≤ a n) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_le : ∀ z, |f z| ≤ 1) :
    Continuous fun Y : ℝ ↦
      c * ∑' n : ℕ, a n * f (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  continuous_const.mul (continuous_tsum
    (fun n ↦ continuous_const.mul (hf_cont.comp (continuous_const.mul continuous_id))) ha
    fun n Y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nonneg n)]
      exact mul_le_of_le_one_right (ha_nonneg n) (hf_le _))

private lemma continuous_deriv_jacobiTheta₂Cos_left {X : ℝ} (hX : 0 < X) :
    Continuous fun Y : ℝ ↦ deriv (fun x : ℝ ↦ Real.jacobiTheta₂Cos x Y) X :=
  (continuous_tsum_trig_series (-2 * Real.pi) (summable_succ_pow_two_mul_exp hX)
    (fun _ ↦ by positivity) Real.continuous_cos Real.abs_cos_le_one).congr fun Y ↦
      (Real.deriv_jacobiTheta₂Cos_left hX Y).symm

private lemma continuous_deriv_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) :
    Continuous (deriv (Real.jacobiTheta₂Cos X)) :=
  (continuous_tsum_trig_series (-4 * Real.pi) (summable_succ_mul_exp hX)
    (fun _ ↦ by positivity) Real.continuous_sin Real.abs_sin_le_one).congr fun Y ↦
      (Real.deriv_jacobiTheta₂Cos_right hX Y).symm

private lemma continuous_deriv_deriv_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) :
    Continuous (deriv (deriv (Real.jacobiTheta₂Cos X))) :=
  (continuous_tsum_trig_series (-8 * Real.pi ^ 2) (summable_succ_pow_two_mul_exp hX)
    (fun _ ↦ by positivity) Real.continuous_cos Real.abs_cos_le_one).congr fun Y ↦
      ((hasDerivAt_jacobiTheta₂Cos_deriv_right hX Y).deriv).symm

private lemma hasDerivAt_integral_thetaDiff {N : ℝ} (hN : 0 ≤ N) {C₀ : ℝ → ℝ}
    (hC₀ : IntervalIntegrable C₀ volume 0 N) (u v : ℝ → ℝ → ℝ) {y₀ B : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds y₀) (hu_cont : ∀ y ∈ s, Continuous (u y))
    (hv_cont : Continuous (v y₀)) (hB : ∀ y ∈ s, ∀ x' : ℝ, |v y x'| ≤ B)
    (huv : ∀ x' : ℝ, ∀ y ∈ s, HasDerivAt (fun z ↦ u z x') (v y x') y) :
    HasDerivAt (fun z ↦ ∫ x' in (0 : ℝ)..N, C₀ x' * u z x')
      (∫ x' in (0 : ℝ)..N, C₀ x' * v y₀ x') y₀ := by
  have hC₀_meas : AEStronglyMeasurable C₀ (volume.restrict (Ι 0 N)) := by
    rw [uIoc_of_le hN]; exact hC₀.aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x' ↦ C₀ x' * u z x') (F' := fun z x' ↦ C₀ x' * v z x')
    (bound := fun x' ↦ |C₀ x'| * B) (a := (0 : ℝ)) (b := N) (x₀ := y₀) (s := s) hs
    (Filter.eventually_of_mem hs fun y hy ↦
      AEStronglyMeasurable.mul hC₀_meas (hu_cont y hy).aestronglyMeasurable)
    (hC₀.mul_continuousOn (hu_cont y₀ (mem_of_mem_nhds hs)).continuousOn)
    (AEStronglyMeasurable.mul hC₀_meas hv_cont.aestronglyMeasurable)
    (ae_of_all _ fun x' _ y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB y hy x') (abs_nonneg _))
    (hC₀.norm.mul_const B)
    (ae_of_all _ fun x' _ y hy ↦ (huv x' y hy).const_mul (C₀ x'))).2

private lemma hasDerivAt_I1_x {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ u in (0 : ℝ)..(z / N),
        Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (u / 2))
      ((1 / N) * Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (x / (2 * N))) x := by
  have hXt : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
  have hcont : Continuous fun u : ℝ ↦ Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (u / 2) :=
    (continuous_jacobiTheta₂Cos hXt).comp (continuous_id.div_const 2)
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (x / N))
    (hcont.stronglyMeasurableAtFilter volume (nhds (x / N))) hcont.continuousAt
  refine (hftc.comp x (by simpa using (hasDerivAt_id x).div_const N)).congr_deriv ?_
  rw [div_div, mul_comm N 2]; ring

private lemma hasDerivAt_I1_t {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(x / N),
        Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) (u / 2))
      ((1 / (4 * N ^ 2)) *
        deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))) (x / (2 * N))) t := by
  let X₀ : ℝ := Real.pi * (t / 2) / (2 * N ^ 2)
  have hX₀ : 0 < X₀ := div_pos (mul_pos Real.pi_pos (half_pos ht)) (by positivity)
  have hXt : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
  let B : ℝ := (Real.pi / (2 * N ^ 2)) *
    (2 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀))
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u ↦ Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) (u / 2))
    (F' := fun s u ↦ (Real.pi / (2 * N ^ 2)) *
      deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X (u / 2)) (Real.pi * s / (2 * N ^ 2)))
    (bound := fun _ ↦ B) (a := (0 : ℝ)) (b := x / N) (x₀ := t) (s := Ioi (t / 2))
    (Ioi_mem_nhds (half_lt_self ht))
    (Filter.eventually_of_mem (Ioi_mem_nhds (half_lt_self ht)) fun s (hs : t / 2 < s) ↦
      ((continuous_jacobiTheta₂Cos
        (div_pos (mul_pos Real.pi_pos ((half_pos ht).trans hs)) (by positivity))).comp
        (continuous_id.div_const 2)).aestronglyMeasurable)
    (((continuous_jacobiTheta₂Cos hXt).comp
      (continuous_id.div_const 2)).intervalIntegrable 0 (x / N))
    ((continuous_const.mul ((continuous_deriv_jacobiTheta₂Cos_left hXt).comp
      (continuous_id.div_const 2))).aestronglyMeasurable)
    (ae_of_all _ fun u _ s hs ↦ by
      have hXs : 0 < Real.pi * s / (2 * N ^ 2) :=
        div_pos (mul_pos Real.pi_pos ((half_pos ht).trans hs)) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / (2 * N ^ 2))]
      exact mul_le_mul_of_nonneg_left ((Real.abs_deriv_jacobiTheta₂Cos_left_le hXs (u / 2)).trans
        (mul_le_mul_of_nonneg_left (tsum_succ_pow_two_mul_exp_anti hX₀
          (by dsimp only [X₀]; gcongr; exact hs.le)) (by positivity))) (by positivity))
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun u _ s hs ↦ hasDerivAt_thetaKernel_t hN ((half_pos ht).trans hs) u)
  refine hdom.2.congr_deriv ?_
  have hderiv_u : ∀ u ∈ [[(0 : ℝ), x / N]],
      HasDerivAt (fun v : ℝ ↦ (1 / (4 * N ^ 2)) * deriv (Real.jacobiTheta₂Cos
        (Real.pi * t / (2 * N ^ 2))) (v / 2))
        ((Real.pi / (2 * N ^ 2)) *
          deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X (u / 2)) (Real.pi * t / (2 * N ^ 2))) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ ↦ v / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const 2
    refine (((hasDerivAt_jacobiTheta₂Cos_deriv_right hXt (u / 2)).comp u hlin).const_mul
      (1 / (4 * N ^ 2))).congr_deriv ?_
    rw [jacobiTheta₂Cos_heat_eq hXt (u / 2),
      (hasDerivAt_jacobiTheta₂Cos_deriv_right hXt (u / 2)).deriv]
    field_simp [Real.pi_ne_zero]
    exact congrArg Neg.neg (tsum_congr fun n ↦ by ring)
  have hint_u : IntervalIntegrable
      (fun u : ℝ ↦ (Real.pi / (2 * N ^ 2)) *
        deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X (u / 2)) (Real.pi * t / (2 * N ^ 2)))
      volume 0 (x / N) :=
    (continuous_const.mul ((continuous_deriv_jacobiTheta₂Cos_left hXt).comp
      (continuous_id.div_const 2))).intervalIntegrable 0 (x / N)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u]
  have hzero : deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))) (0 / 2) = 0 := by
    rw [zero_div, Real.deriv_jacobiTheta₂Cos_right hXt 0]; simp
  rw [hzero, mul_zero, sub_zero, div_div, mul_comm N 2]

private lemma hasDerivAt_I1_xx {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ deriv (fun z : ℝ ↦ ∫ u in (0 : ℝ)..(z / N),
        Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (u / 2)) y)
      ((1 / (2 * N ^ 2)) *
        deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))) (x / (2 * N))) x := by
  have hXt : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ ∫ u in (0 : ℝ)..(z / N),
        Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (u / 2)) y) =
      fun y : ℝ ↦ (1 / N) * Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (y / (2 * N)) from
    funext fun y ↦ (hasDerivAt_I1_x hN ht y).deriv]
  have hlin2 : HasDerivAt (fun y : ℝ ↦ y / (2 * N)) (1 / (2 * N)) x := by
    simpa using (hasDerivAt_id x).div_const (2 * N)
  refine (((Real.hasDerivAt_jacobiTheta₂Cos_right hXt (x / (2 * N))).comp x hlin2).const_mul
    (1 / N)).congr_deriv ?_
  rw [Real.deriv_jacobiTheta₂Cos_right hXt (x / (2 * N))]
  ring

private lemma hasDerivAt_I2_t {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    {C₀ : ℝ → ℝ} (hC₀ : IntervalIntegrable C₀ volume 0 N) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ x' in (0 : ℝ)..N, C₀ x' *
        (Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) ((x - x') / (2 * N)) -
          Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) ((x + x') / (2 * N))))
      (∫ x' in (0 : ℝ)..N, C₀ x' *
        ((Real.pi / (2 * N ^ 2)) *
          (deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x - x') / (2 * N)))
              (Real.pi * t / (2 * N ^ 2)) -
            deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x + x') / (2 * N)))
              (Real.pi * t / (2 * N ^ 2))))) t := by
  let X₀ : ℝ := Real.pi * (t / 2) / (2 * N ^ 2)
  have hX₀ : 0 < X₀ := div_pos (mul_pos Real.pi_pos (half_pos ht)) (by positivity)
  have hXt : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
  exact hasDerivAt_integral_thetaDiff hN.le hC₀
    (fun s x' ↦ Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) ((x - x') / (2 * N)) -
      Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) ((x + x') / (2 * N)))
    (fun s x' ↦ (Real.pi / (2 * N ^ 2)) *
      (deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x - x') / (2 * N)))
          (Real.pi * s / (2 * N ^ 2)) -
        deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x + x') / (2 * N)))
          (Real.pi * s / (2 * N ^ 2))))
    (B := (Real.pi / (2 * N ^ 2)) *
      (4 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀)))
    (Ioi_mem_nhds (half_lt_self ht))
    (fun s (hs : t / 2 < s) ↦ continuous_thetaDiff_x
      (continuous_jacobiTheta₂Cos (div_pos (mul_pos Real.pi_pos ((half_pos ht).trans hs))
        (by positivity))) x)
    (continuous_const.mul (continuous_thetaDiff_x (continuous_deriv_jacobiTheta₂Cos_left hXt) x))
    (fun s (hs : t / 2 < s) x' ↦ by
      have hXs : 0 < Real.pi * s / (2 * N ^ 2) :=
        div_pos (mul_pos Real.pi_pos ((half_pos ht).trans hs)) (by positivity)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / (2 * N ^ 2))]
      have hb := fun Y ↦ (Real.abs_deriv_jacobiTheta₂Cos_left_le hXs Y).trans
        (mul_le_mul_of_nonneg_left (tsum_succ_pow_two_mul_exp_anti hX₀
          (by dsimp only [X₀]; gcongr)) (by positivity))
      have hsub := abs_sub
        (deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x - x') / (2 * N)))
          (Real.pi * s / (2 * N ^ 2)))
        (deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x + x') / (2 * N)))
          (Real.pi * s / (2 * N ^ 2)))
      have hb1 := hb ((x - x') / (2 * N)); have hb2 := hb ((x + x') / (2 * N))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (fun x' s (hs : t / 2 < s) ↦ by
      have hs_pos : 0 < s := (half_pos ht).trans hs
      have h1 := hasDerivAt_thetaKernel_t hN hs_pos ((x - x') / N)
      have h2 := hasDerivAt_thetaKernel_t hN hs_pos ((x + x') / N)
      simp only [div_div, mul_comm N 2] at h1 h2
      exact (h1.sub h2).congr_deriv (mul_sub _ _ _).symm)

private lemma hasDerivAt_I2_x {N X : ℝ} (hN : 0 < N) (hX : 0 < X)
    {C₀ : ℝ → ℝ} (hC₀ : IntervalIntegrable C₀ volume 0 N) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ x' in (0 : ℝ)..N, C₀ x' *
        (Real.jacobiTheta₂Cos X ((z - x') / (2 * N)) -
          Real.jacobiTheta₂Cos X ((z + x') / (2 * N))))
      (∫ x' in (0 : ℝ)..N, C₀ x' *
        ((1 / (2 * N)) *
          (deriv (Real.jacobiTheta₂Cos X) ((x - x') / (2 * N)) -
            deriv (Real.jacobiTheta₂Cos X) ((x + x') / (2 * N))))) x :=
  hasDerivAt_integral_thetaDiff hN.le hC₀
    (fun z x' ↦ Real.jacobiTheta₂Cos X ((z - x') / (2 * N)) -
      Real.jacobiTheta₂Cos X ((z + x') / (2 * N)))
    (fun z x' ↦ (1 / (2 * N)) *
      (deriv (Real.jacobiTheta₂Cos X) ((z - x') / (2 * N)) -
        deriv (Real.jacobiTheta₂Cos X) ((z + x') / (2 * N))))
    (B := (1 / (2 * N)) *
      (8 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X)))
    univ_mem (fun z _ ↦ continuous_thetaDiff_x (continuous_jacobiTheta₂Cos hX) z)
    (continuous_const.mul (continuous_thetaDiff_x (continuous_deriv_jacobiTheta₂Cos_right hX) x))
    (fun z _ x' ↦ by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * N))]
      have hsub := abs_sub (deriv (Real.jacobiTheta₂Cos X) ((z - x') / (2 * N)))
        (deriv (Real.jacobiTheta₂Cos X) ((z + x') / (2 * N)))
      have hb1 := abs_deriv_jacobiTheta₂Cos_right_le hX ((z - x') / (2 * N))
      have hb2 := abs_deriv_jacobiTheta₂Cos_right_le hX ((z + x') / (2 * N))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (fun x' z _ ↦ by
      have h1 := hasDerivAt_thetaKernel_x (N := N) hX x' z
      have h2 := hasDerivAt_thetaKernel_x (N := N) hX (-x') z
      simp only [sub_neg_eq_add] at h2
      exact (h1.sub h2).congr_deriv (mul_sub _ _ _).symm)

private lemma hasDerivAt_I2_xx {N X : ℝ} (hN : 0 < N) (hX : 0 < X)
    {C₀ : ℝ → ℝ} (hC₀ : IntervalIntegrable C₀ volume 0 N) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ deriv (fun z : ℝ ↦ ∫ x' in (0 : ℝ)..N, C₀ x' *
        (Real.jacobiTheta₂Cos X ((z - x') / (2 * N)) -
          Real.jacobiTheta₂Cos X ((z + x') / (2 * N)))) y)
      (∫ x' in (0 : ℝ)..N, C₀ x' *
        ((1 / (4 * N ^ 2)) *
          (deriv (deriv (Real.jacobiTheta₂Cos X)) ((x - x') / (2 * N)) -
            deriv (deriv (Real.jacobiTheta₂Cos X)) ((x + x') / (2 * N))))) x := by
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ ∫ x' in (0 : ℝ)..N, C₀ x' *
        (Real.jacobiTheta₂Cos X ((z - x') / (2 * N)) -
          Real.jacobiTheta₂Cos X ((z + x') / (2 * N)))) y) =
      fun y : ℝ ↦ ∫ x' in (0 : ℝ)..N, C₀ x' *
        ((1 / (2 * N)) *
          (deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
            deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N)))) from
    funext fun y ↦ (hasDerivAt_I2_x hN hX hC₀ y).deriv]
  exact hasDerivAt_integral_thetaDiff hN.le hC₀
    (fun y x' ↦ (1 / (2 * N)) *
      (deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
        deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))))
    (fun y x' ↦ (1 / (4 * N ^ 2)) *
      (deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)) -
        deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))))
    (B := (1 / (4 * N ^ 2)) *
      (16 * Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X)))
    univ_mem
    (fun y _ ↦ continuous_const.mul
      (continuous_thetaDiff_x (continuous_deriv_jacobiTheta₂Cos_right hX) y))
    (continuous_const.mul
      (continuous_thetaDiff_x (continuous_deriv_deriv_jacobiTheta₂Cos_right hX) x))
    (fun y _ x' ↦ by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * N ^ 2))]
      have hsub := abs_sub (deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)))
        (deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N)))
      have hb1 := abs_deriv_deriv_jacobiTheta₂Cos_right_le hX ((y - x') / (2 * N))
      have hb2 := abs_deriv_deriv_jacobiTheta₂Cos_right_le hX ((y + x') / (2 * N))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (fun x' y _ ↦ by
      have h1 := hasDerivAt_thetaKernel_xx (N := N) hX x' y
      have h2 := hasDerivAt_thetaKernel_xx (N := N) hX (-x') y
      simp only [sub_neg_eq_add] at h2
      exact ((h1.sub h2).const_mul (1 / (2 * N))).congr_deriv
        (by rw [← mul_sub, ← mul_assoc]; congr 1; ring))

private lemma semiOpenCorrelatorAux_eq_jacobiTheta₂Cos {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (C₀ : ℝ → ℝ) (x : ℝ) :
    semiOpenCorrelatorAux N C₀ t x =
      1 - (∫ u in (0 : ℝ)..(x / N),
            Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) (u / 2)) +
        (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
          (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) ((x - x') / (2 * N)) -
            Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2)) ((x + x') / (2 * N))) := by
  let s : ℝ := t / (2 * N ^ 2)
  have hs : 0 < s := div_pos ht (by positivity)
  have hq : -Real.pi ^ 2 * t / (2 * N ^ 2) = -Real.pi ^ 2 * s := by
    dsimp only [s]; field_simp [hN.ne']
  have hpis : Real.pi * s = Real.pi * t / (2 * N ^ 2) := by dsimp only [s]; ring
  rw [semiOpenCorrelatorAux_def]
  congr 1
  · congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [hq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs u, hpis]
  · congr 1
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    rw [hq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs ((x - x') / N),
      jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs ((x + x') / N), hpis]
    simp only [div_div, mul_comm N 2]

/-- **Equation (2.2.1)**: For any chain length $N > 0$ and interval-integrable initial profile
$C_0$, `semiOpenCorrelatorAux N C₀` satisfies the 1D continuum heat equation
$\partial_t C(t; x) = \frac{1}{2} \partial_x^2 C(t; x)$ for $t > 0$ and boundary conditions
$C(t; 0) = 1$, $C(t; N) = 0$. -/
theorem isSemiOpenHeatCorrelator_semiOpenCorrelatorAux {N : ℝ} (hN : 0 < N)
    {C₀ : ℝ → ℝ} (hC₀ : IntervalIntegrable C₀ volume 0 N) :
    IsSemiOpenHeatCorrelator N (semiOpenCorrelatorAux N C₀) := by
  refine ⟨fun t ht x ↦ ?_, fun t ht ↦ ?_⟩
  · have hXt : 0 < Real.pi * t / (2 * N ^ 2) := div_pos (mul_pos Real.pi_pos ht) (by positivity)
    let I₁ : ℝ → ℝ → ℝ := fun s y ↦
      ∫ u in (0 : ℝ)..(y / N), Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) (u / 2)
    let I₂ : ℝ → ℝ → ℝ := fun s y ↦
      ∫ x' in (0 : ℝ)..N, C₀ x' *
        (Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) ((y - x') / (2 * N)) -
          Real.jacobiTheta₂Cos (Real.pi * s / (2 * N ^ 2)) ((y + x') / (2 * N)))
    have h_eq_t : ∀ᶠ s in nhds t,
        semiOpenCorrelatorAux N C₀ s x = 1 - I₁ s x + (1 / (2 * N)) * I₂ s x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact semiOpenCorrelatorAux_eq_jacobiTheta₂Cos hN hs C₀ x
    have hd_t := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_I1_t hN ht x)).add
      ((hasDerivAt_I2_t hN ht hC₀ x).const_mul (1 / (2 * N)))
    have hd_x := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_I1_x hN ht x)).add
      ((hasDerivAt_I2_x hN hXt hC₀ x).const_mul (1 / (2 * N)))
    have h_d1_x : ∀ y : ℝ,
        deriv (fun z ↦ 1 - I₁ t z + (1 / (2 * N)) * I₂ t z) y =
          0 - deriv (fun z ↦ I₁ t z) y + (1 / (2 * N)) * deriv (fun z ↦ I₂ t z) y := by
      intro y
      have hd1 := hasDerivAt_I1_x hN ht y; have hd2 := hasDerivAt_I2_x hN hXt hC₀ y
      have hd_all :=
        (((hasDerivAt_const y (1 : ℝ)).sub hd1).add (hd2.const_mul (1 / (2 * N)))).deriv
      change deriv (fun z ↦ 1 - I₁ t z + (1 / (2 * N)) * I₂ t z) y = _ at hd_all
      rw [hd_all, hd1.deriv, hd2.deriv]
    have h_d2_x : HasDerivAt (fun y ↦ deriv (fun z ↦ 1 - I₁ t z + (1 / (2 * N)) * I₂ t z) y)
        (0 - (1 / (2 * N ^ 2)) *
            deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))) (x / (2 * N)) +
          (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, C₀ x' *
            ((1 / (4 * N ^ 2)) *
              (deriv (deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))))
                  ((x - x') / (2 * N)) -
                deriv (deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))))
                  ((x + x') / (2 * N))))) x := by
      rw [funext h_d1_x]
      exact ((hasDerivAt_const x (0 : ℝ)).sub (hasDerivAt_I1_xx hN ht x)).add
        ((hasDerivAt_I2_xx hN hXt hC₀ x).const_mul (1 / (2 * N)))
    rw [show (fun z ↦ semiOpenCorrelatorAux N C₀ t z) =
        fun z ↦ 1 - I₁ t z + (1 / (2 * N)) * I₂ t z from
      funext fun y ↦ semiOpenCorrelatorAux_eq_jacobiTheta₂Cos hN ht C₀ y]
    refine ⟨hd_x.differentiableAt, h_d2_x.differentiableAt, ?_⟩
    rw [h_d2_x.deriv]
    refine (hd_t.congr_of_eventuallyEq h_eq_t).congr_deriv ?_
    have hheat_int :
        (∫ x' in (0 : ℝ)..N, C₀ x' *
          ((Real.pi / (2 * N ^ 2)) *
            (deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x - x') / (2 * N)))
                (Real.pi * t / (2 * N ^ 2)) -
              deriv (fun X : ℝ ↦ Real.jacobiTheta₂Cos X ((x + x') / (2 * N)))
                (Real.pi * t / (2 * N ^ 2))))) =
        (1 / 2) * ∫ x' in (0 : ℝ)..N, C₀ x' *
          ((1 / (4 * N ^ 2)) *
            (deriv (deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))))
                ((x - x') / (2 * N)) -
              deriv (deriv (Real.jacobiTheta₂Cos (Real.pi * t / (2 * N ^ 2))))
                ((x + x') / (2 * N)))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      rw [jacobiTheta₂Cos_heat_eq hXt ((x - x') / (2 * N)),
        jacobiTheta₂Cos_heat_eq hXt ((x + x') / (2 * N))]
      field_simp [Real.pi_ne_zero, hN.ne']
    rw [hheat_int]; ring
  · have hsym := semiOpenContinuationSymm_semiOpenCorrelatorAux hN ht C₀
    exact ⟨hsym.zero_eq, hsym.2⟩

/-- **Equation (2.2.7a)**: For an uncorrelated initial state $C_0 \equiv 0$, the exact
semi-open correlation function `semiOpenCorrelator` reduces to `semiOpenScalingCorrelator`. -/
theorem semiOpenCorrelator_zero_init_eq_semiOpenScalingCorrelator (N t x : ℝ) :
    semiOpenCorrelator N (fun _ ↦ 0) t x = semiOpenScalingCorrelator N t x := by
  simp [semiOpenCorrelator_def, semiOpenCorrelatorAux_def, semiOpenScalingCorrelator_def]

/-- **Equation (2.2.7a) (dynamical finite-size scaling form)**:
$C^{\mathrm{semi}}(t; x) = F_C^{\mathrm{semi}}(|x| / \sqrt{t}, N / \sqrt{t})$ for $t > 0$. -/
theorem semiOpenScalingCorrelator_eq_semiOpenScalingFn {t : ℝ} (ht : 0 < t) (N x : ℝ) :
    semiOpenScalingCorrelator N t x =
      semiOpenScalingFn (|x| / Real.sqrt t) (N / Real.sqrt t) := by
  rw [semiOpenScalingCorrelator_def, semiOpenScalingFn_def]
  have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  rw [div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr ht),
    show -Real.pi ^ 2 / (2 * (N / Real.sqrt t) ^ 2) = -Real.pi ^ 2 * t / (2 * N ^ 2) by
      rw [div_pow, hst]; field_simp [ht.ne'] ]

/-- **Section 2.2 (lines 476)**: In the infinite-system limit $N \to \infty$ at fixed
$t > 0$ and $x \in \mathbb{R}$, the semi-open correlation function converges to the bulk
complementary error function $C_\infty(t; x) = \mathrm{erfc}(|x| / \sqrt{2t})$. -/
theorem tendsto_semiOpenScalingCorrelator_atTop {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Filter.Tendsto (fun N : ℝ ↦ semiOpenScalingCorrelator N t x) Filter.atTop
      (nhds (TauCeti.Real.erfc (|x| / Real.sqrt (2 * t)))) := by
  have h2t : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have h2pit : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have herf :
      (2 / Real.sqrt (2 * Real.pi * t)) * ∫ y in (0 : ℝ)..|x|, Real.exp (-y ^ 2 / (2 * t)) =
        TauCeti.Real.erf (|x| / Real.sqrt (2 * t)) := by
    rw [TauCeti.Real.erf_def]
    have hcomp := intervalIntegral.integral_comp_div
      (fun z : ℝ ↦ Real.exp (-z ^ 2)) (a := (0 : ℝ)) (b := |x|) h2t.ne'
    simp only [zero_div, smul_eq_mul] at hcomp
    rw [show (fun y : ℝ ↦ Real.exp (-(y / Real.sqrt (2 * t)) ^ 2)) =
      fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * t)) by
        ext y; congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]; ring] at hcomp
    rw [hcomp, show Real.sqrt (2 * Real.pi * t) = Real.sqrt Real.pi * Real.sqrt (2 * t) by
      rw [show 2 * Real.pi * t = Real.pi * (2 * t) by ring, Real.sqrt_mul Real.pi_nonneg] ]
    field_simp [Real.pi_ne_zero, h2t.ne']
  let err : ℝ → ℝ := fun N ↦
    |x| * (2 / Real.sqrt (2 * Real.pi * t)) *
      (2 * (Real.exp (-N ^ 2 / (2 * t)) / (1 - Real.exp (-N ^ 2 / (2 * t)))))
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun N : ℝ ↦ Real.exp (-N ^ 2 / (2 * t))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_pow_atTop (by norm_num))).atBot_div_const (by positivity))
    have hquot := hexp.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num)
    simpa [err] using (hquot.const_mul 2).const_mul (|x| * (2 / Real.sqrt (2 * Real.pi * t)))
  have hbound : ∀ᶠ N : ℝ in Filter.atTop,
      ‖semiOpenScalingCorrelator N t x - TauCeti.Real.erfc (|x| / Real.sqrt (2 * t))‖ ≤ err N := by
    filter_upwards [Filter.eventually_ge_atTop (|x| + 1)] with N hN_ge
    have hN : 0 < N := by linarith [abs_nonneg x]
    let s : ℝ := t / (2 * N ^ 2)
    have hs : 0 < s := div_pos ht (by positivity)
    let X : ℝ := Real.pi * s
    have hX : 0 < X := mul_pos Real.pi_pos hs
    have hq : -Real.pi ^ 2 * t / (2 * N ^ 2) = -Real.pi ^ 2 * s := by
      dsimp only [s]; field_simp [hN.ne']
    have hpref : X ^ (-(1 / 2 : ℝ)) = N * (2 / Real.sqrt (2 * Real.pi * t)) := by
      rw [show X = Real.pi * t / (2 * N ^ 2) by dsimp only [X, s]; ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
        show 2 * N ^ 2 = (Real.sqrt 2 * N) ^ 2 by rw [mul_pow, Real.sq_sqrt (by norm_num)],
        Real.sqrt_sq (by positivity), inv_div,
        show Real.sqrt (2 * Real.pi * t) = Real.sqrt 2 * Real.sqrt (Real.pi * t) by
          rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sqrt_mul (by norm_num)] ]
      have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
      calc Real.sqrt 2 * N / Real.sqrt (Real.pi * t)
          = N * ((Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt (Real.pi * t))) := by
            field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
              Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos ht)]
        _ = N * (2 / (Real.sqrt 2 * Real.sqrt (Real.pi * t))) := by rw [← h2]
    have hpoisson_pt : ∀ y : ℝ,
        jacobiThetaThree (Real.pi / 2 * (y / N)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) =
          N * (2 / Real.sqrt (2 * Real.pi * t)) *
            ∑' n : ℤ, Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t)) := fun y ↦ by
      rw [hq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs (y / N),
        Real.jacobiTheta₂Cos_eq_poisson hX (y / N / 2), hpref]
      congr 1; refine tsum_congr fun n ↦ ?_
      congr 1; dsimp only [X, s]; field_simp [Real.pi_ne_zero, hN.ne', ht.ne']
    have hint_eq :
        (∫ w in (0 : ℝ)..(|x| / N),
          jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) =
        (2 / Real.sqrt (2 * Real.pi * t)) *
          ∫ y in (0 : ℝ)..|x|, ∑' n : ℤ,
            Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t)) := by
      have hcomp := intervalIntegral.integral_comp_div
        (fun w : ℝ ↦ jacobiThetaThree (Real.pi / 2 * w)
          (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) (a := (0 : ℝ)) (b := |x|) hN.ne'
      simp only [zero_div, smul_eq_mul] at hcomp
      rw [show (∫ w in (0 : ℝ)..(|x| / N),
            jacobiThetaThree (Real.pi / 2 * w) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2)))) =
          N⁻¹ * ∫ y in (0 : ℝ)..|x|,
            jacobiThetaThree (Real.pi / 2 * (y / N))
              (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) by rw [hcomp]; field_simp [hN.ne'] ]
      simp_rw [hpoisson_pt]; rw [intervalIntegral.integral_const_mul]; field_simp [hN.ne']
    let r : ℝ := Real.exp (-N ^ 2 / (2 * t))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith) (by positivity))
    let tail : ℝ → ℝ := fun y ↦
      (∑' n : ℤ, Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t))) -
        Real.exp (-y ^ 2 / (2 * t))
    have htail_bounds :
        ∀ y ∈ Set.Icc (0 : ℝ) |x|, 0 ≤ tail y ∧ tail y ≤ 2 * (r / (1 - r)) := by
      intro y hy
      let g : ℤ → ℝ := fun n ↦ Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t))
      have hdom_shift : ∀ (m : ℤ) (k : ℕ), N * ((k + 1 : ℕ) : ℝ) ≤ |2 * N * (m : ℝ) - y| →
          g m ≤ r ^ (k + 1) := by
        intro m k hlin
        dsimp only [g, r]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have h1 : (N * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * N * (m : ℝ) - y) ^ 2 := by
          rw [← sq_abs (2 * N * (m : ℝ) - y)]
          exact pow_le_pow_left₀ (mul_nonneg hN.le (by positivity)) hlin 2
        have hsq : N ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ (2 * N * (m : ℝ) - y) ^ 2 := by
          nlinarith [sq_nonneg N]
        have hdiv : -((2 * N * (m : ℝ) - y) ^ 2) / (2 * t) ≤
            -(N ^ 2 * ((k + 1 : ℕ) : ℝ) / (2 * t)) := by
          rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
        push_cast at hdiv ⊢
        linarith [show ((k : ℝ) + 1) * (-N ^ 2 / (2 * t)) =
          -(N ^ 2 * ((k : ℝ) + 1) / (2 * t)) by ring]
      have hpos_dom : ∀ k : ℕ, g (k + 1 : ℕ) ≤ r ^ (k + 1) := fun k ↦ by
        refine hdom_shift (k + 1 : ℕ) k ?_
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hlin : N * ((k + 1 : ℕ) : ℝ) ≤ 2 * N * ((k + 1 : ℕ) : ℝ) - y := by nlinarith [hy.2]
        push_cast at hlin ⊢
        rwa [abs_of_nonneg (by linarith [mul_pos hN (by positivity : (0 : ℝ) < (k : ℝ) + 1)])]
      have hneg_dom : ∀ k : ℕ, g (-(k + 1 : ℕ) : ℤ) ≤ r ^ (k + 1) := fun k ↦ by
        refine hdom_shift (-(k + 1 : ℕ) : ℤ) k ?_
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hlin : N * ((k + 1 : ℕ) : ℝ) ≤ 2 * N * ((k + 1 : ℕ) : ℝ) + y := by nlinarith [hy.1]
        have heq : |2 * N * ((-(k + 1 : ℕ) : ℤ) : ℝ) - y| = 2 * N * ((k + 1 : ℕ) : ℝ) + y := by
          have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [show 2 * N * ((-(k + 1 : ℕ) : ℤ) : ℝ) - y = -(2 * N * ((k + 1 : ℕ) : ℝ) + y) by
            push_cast; ring, abs_neg,
            abs_of_nonneg (by linarith [hy.1, mul_pos hN hpos])]
        rwa [heq]
      have hgeom_sum : Summable fun k : ℕ ↦ r ^ (k + 1) :=
        (summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective
      have hsum_pos := hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpos_dom
      have hsum_neg := hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hneg_dom
      have hsum_nat : Summable fun k : ℕ ↦ g k :=
        (summable_nat_add_iff 1).mp (by simpa [g] using hsum_pos)
      have hsplit : (∑' n : ℤ, g n) =
          Real.exp (-y ^ 2 / (2 * t)) +
            ((∑' k : ℕ, g (k + 1 : ℕ)) + ∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ)) := by
        rw [tsum_of_nat_of_neg_add_one hsum_nat (by simpa [g] using hsum_neg),
          hsum_nat.tsum_eq_zero_add]
        have hg0 : g 0 = Real.exp (-y ^ 2 / (2 * t)) := by
          simp [g, even_two, Even.neg_pow]
        have hneg_eq : (∑' n : ℕ, g (-((n : ℤ) + 1))) = ∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ) :=
          tsum_congr fun k ↦ by congr 1
        simp only [Nat.cast_zero, hg0, hneg_eq, add_assoc]
      have htail_eq : tail y = (∑' k : ℕ, g (k + 1 : ℕ)) + ∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ) := by
        change (∑' n : ℤ, g n) - Real.exp (-y ^ 2 / (2 * t)) = _; linarith
      have hgeom_val : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
        rw [show (fun k : ℕ ↦ r ^ (k + 1)) = fun k : ℕ ↦ r * r ^ k from funext (pow_succ' r),
          tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, ← div_eq_mul_inv]
      refine ⟨?_, ?_⟩
      · rw [htail_eq]
        exact add_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
          (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
      · rw [htail_eq]
        have h1 := hsum_pos.tsum_le_tsum hpos_dom hgeom_sum
        have h2 := hsum_neg.tsum_le_tsum hneg_dom hgeom_sum
        linarith
    have hcont_sum : Continuous fun y : ℝ ↦
        ∑' n : ℤ, Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t)) := by
      have hpref0 : N * (2 / Real.sqrt (2 * Real.pi * t)) ≠ 0 := by positivity
      rw [show (fun y : ℝ ↦ ∑' n : ℤ, Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t))) =
        fun y : ℝ ↦ (N * (2 / Real.sqrt (2 * Real.pi * t)))⁻¹ *
          jacobiThetaThree (Real.pi / 2 * (y / N)) (Real.exp (-Real.pi ^ 2 * t / (2 * N ^ 2))) from
        funext fun y ↦ by rw [hpoisson_pt y, inv_mul_cancel_left₀ hpref0] ]
      exact continuous_const.mul
        (((continuous_jacobiTheta₂Cos hX).comp ((continuous_id.div_const N).div_const 2)).congr
          fun y ↦ by
            simp only [Function.comp_apply, id_eq]
            rw [hq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs (y / N)])
    have hcont_g0 : Continuous fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * t)) :=
      Real.continuous_exp.comp ((continuous_pow 2).neg.div_const (2 * t))
    have hint_tail : IntervalIntegrable tail volume 0 |x| :=
      (hcont_sum.sub hcont_g0).intervalIntegrable 0 |x|
    have hint_split :
        (∫ y in (0 : ℝ)..|x|, ∑' n : ℤ, Real.exp (-((2 * N * (n : ℝ) - y) ^ 2) / (2 * t))) =
        (∫ y in (0 : ℝ)..|x|, Real.exp (-y ^ 2 / (2 * t))) + ∫ y in (0 : ℝ)..|x|, tail y := by
      rw [← intervalIntegral.integral_add (hcont_g0.intervalIntegrable 0 |x|) hint_tail]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [tail]; ring
    have hint_tail_ge : 0 ≤ ∫ y in (0 : ℝ)..|x|, tail y :=
      intervalIntegral.integral_nonneg (abs_nonneg x) fun y hy ↦ (htail_bounds y hy).1
    have hint_tail_le : (∫ y in (0 : ℝ)..|x|, tail y) ≤ |x| * (2 * (r / (1 - r))) := by
      have hle := intervalIntegral.integral_mono_on (abs_nonneg x) hint_tail
        (intervalIntegrable_const (c := 2 * (r / (1 - r)))) fun y hy ↦ (htail_bounds y hy).2
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    have hdiff_eq :
        semiOpenScalingCorrelator N t x - TauCeti.Real.erfc (|x| / Real.sqrt (2 * t)) =
          -((2 / Real.sqrt (2 * Real.pi * t)) * ∫ y in (0 : ℝ)..|x|, tail y) := by
      rw [semiOpenScalingCorrelator_def, hint_eq, hint_split, TauCeti.Real.erfc_def, ← herf]; ring
    rw [Real.norm_eq_abs, hdiff_eq, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) hint_tail_ge)]
    dsimp only [err, r]
    exact (mul_le_mul_of_nonneg_left hint_tail_le (by positivity)).trans_eq (by ring)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

end SemiOpenCorrelator

/-! ### 2. Approximate Single-Variable Scaling Ansatz (Equations (2.3.1)–(2.3.3)) -/

section ApproximateScaling

/-- **Equations (2.3.1)–(2.3.2)**: Single-variable scaling ansatz
$F(\mathfrak{u}) = 1 - \mathrm{erf}(\mathfrak{u} / \sqrt{2}) / \mathrm{erf}(N / \sqrt{2t})$
solving $F''(\mathfrak{u}) + \mathfrak{u} F'(\mathfrak{u}) = 0$ with $F(0) = 1$ and
$F(N / \sqrt{t}) = 0$. -/
@[expose] noncomputable def approxScalingAnsatz (N t u : ℝ) : ℝ :=
  1 - TauCeti.Real.erf (u / Real.sqrt 2) / TauCeti.Real.erf (N / Real.sqrt (2 * t))

/-- Definitional unfolding of `approxScalingAnsatz`. -/
lemma approxScalingAnsatz_def (N t u : ℝ) :
    approxScalingAnsatz N t u =
      1 - TauCeti.Real.erf (u / Real.sqrt 2) / TauCeti.Real.erf (N / Real.sqrt (2 * t)) := rfl

/-- **Equation (2.3.3)**: Approximate semi-open correlation function
$C^{\mathrm{scal}}(t; x) = 1 - \mathrm{erf}(|x| / \sqrt{2t}) / \mathrm{erf}(N / \sqrt{2t})$. -/
@[expose] noncomputable def approxSemiOpenCorrelator (N t x : ℝ) : ℝ :=
  1 - TauCeti.Real.erf (|x| / Real.sqrt (2 * t)) / TauCeti.Real.erf (N / Real.sqrt (2 * t))

/-- Definitional unfolding of `approxSemiOpenCorrelator`. -/
lemma approxSemiOpenCorrelator_def (N t x : ℝ) :
    approxSemiOpenCorrelator N t x =
      1 - TauCeti.Real.erf (|x| / Real.sqrt (2 * t)) /
        TauCeti.Real.erf (N / Real.sqrt (2 * t)) := rfl

/-- **Equation (2.3.1)**: Reduction of `approxSemiOpenCorrelator` to `approxScalingAnsatz`
evaluated at $\mathfrak{u} = |x| / \sqrt{t}$ for $t > 0$. -/
theorem approxSemiOpenCorrelator_eq_approxScalingAnsatz {t : ℝ} (ht : 0 < t) (N x : ℝ) :
    approxSemiOpenCorrelator N t x = approxScalingAnsatz N t (|x| / Real.sqrt t) := by
  rw [approxSemiOpenCorrelator_def, approxScalingAnsatz_def]
  congr 2; rw [div_div, ← Real.sqrt_mul ht.le, mul_comm t 2]

/-- Left boundary value $F(0) = 1$ of `approxScalingAnsatz`. -/
theorem approxScalingAnsatz_zero (N t : ℝ) :
    approxScalingAnsatz N t 0 = 1 := by
  simp [approxScalingAnsatz_def, TauCeti.Real.erf_zero]

/-- Right boundary value $F(N / \sqrt{t}) = 0$ of `approxScalingAnsatz` for $N > 0$ and $t > 0$. -/
theorem approxScalingAnsatz_boundary {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    approxScalingAnsatz N t (N / Real.sqrt t) = 0 := by
  rw [approxScalingAnsatz_def]
  have harg : (N / Real.sqrt t) / Real.sqrt 2 = N / Real.sqrt (2 * t) := by
    rw [div_div, ← Real.sqrt_mul ht.le, mul_comm t 2]
  have herf : TauCeti.Real.erf (N / Real.sqrt (2 * t)) ≠ 0 :=
    (TauCeti.Real.erf_pos (div_pos hN (Real.sqrt_pos.mpr (by positivity)))).ne'
  rw [harg, div_self herf, sub_self]

/-- First derivative of `approxScalingAnsatz` in the scaling variable $\mathfrak{u}$. -/
theorem hasDerivAt_approxScalingAnsatz (N t u : ℝ) :
    HasDerivAt (approxScalingAnsatz N t)
      (-(Real.sqrt 2 / (Real.sqrt Real.pi * TauCeti.Real.erf (N / Real.sqrt (2 * t)))) *
        Real.exp (-u ^ 2 / 2)) u := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hlin : HasDerivAt (fun v : ℝ ↦ v / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  refine ((hasDerivAt_const u (1 : ℝ)).sub (((TauCeti.Real.hasDerivAt_erf
    (u / Real.sqrt 2)).comp u hlin).div_const
      (TauCeti.Real.erf (N / Real.sqrt (2 * t))))).congr_deriv ?_
  have hsq : (u / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  rw [zero_sub, hsq, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]
  calc -(2 / Real.sqrt Real.pi * Real.exp (-u ^ 2 / 2) * (1 / Real.sqrt 2) /
          TauCeti.Real.erf (N / Real.sqrt (2 * t)))
      = -((Real.sqrt 2 * Real.sqrt 2) / Real.sqrt Real.pi * Real.exp (-u ^ 2 / 2) *
          (1 / Real.sqrt 2) / TauCeti.Real.erf (N / Real.sqrt (2 * t))) := by rw [← h2]
    _ = -(Real.sqrt 2 / (Real.sqrt Real.pi * TauCeti.Real.erf (N / Real.sqrt (2 * t)))) *
          Real.exp (-u ^ 2 / 2) := by field_simp [hs2]

/-- **Equation (2.3.2)**: The scaling ansatz $F(\mathfrak{u})$ satisfies the second-order ODE
$F''(\mathfrak{u}) + \mathfrak{u} F'(\mathfrak{u}) = 0$. -/
theorem hasDerivAt_approxScalingODE (N t u : ℝ) :
    HasDerivAt (fun v ↦ deriv (approxScalingAnsatz N t) v)
      (-u * deriv (approxScalingAnsatz N t) u) u := by
  let c : ℝ := -(Real.sqrt 2 / (Real.sqrt Real.pi * TauCeti.Real.erf (N / Real.sqrt (2 * t))))
  have hderiv_eq : deriv (approxScalingAnsatz N t) = fun v ↦ c * Real.exp (-v ^ 2 / 2) :=
    funext fun v ↦ (hasDerivAt_approxScalingAnsatz N t v).deriv
  rw [hderiv_eq]
  have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have hquad : HasDerivAt (fun v : ℝ ↦ -v ^ 2 / 2) (-u) u :=
    ((hsq.neg).div_const 2).congr_deriv (by ring)
  exact ((hquad.exp).const_mul c).congr_deriv (by ring)

/-- **Equation (2.3.3) (first equality)**: Ratio of half-Gaussian integrals
$C^{\mathrm{scal}}(t; x) = 1 - \frac{\int_0^{|x|/\sqrt{t}} e^{-u'^2/2}\,\mathrm{d}u'}
{\int_0^{N/\sqrt{t}} e^{-u'^2/2}\,\mathrm{d}u'}$ for $N > 0$ and $t > 0$. -/
theorem approxSemiOpenCorrelator_eq_integral_ratio {N t : ℝ} (_hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    approxSemiOpenCorrelator N t x =
      1 - (∫ u in (0 : ℝ)..(|x| / Real.sqrt t), Real.exp (-u ^ 2 / 2)) /
        (∫ u in (0 : ℝ)..(N / Real.sqrt t), Real.exp (-u ^ 2 / 2)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have herf_eq : ∀ a : ℝ,
      TauCeti.Real.erf (a / Real.sqrt (2 * t)) =
        (2 / Real.sqrt Real.pi / Real.sqrt 2) *
          ∫ u in (0 : ℝ)..(a / Real.sqrt t), Real.exp (-u ^ 2 / 2) := by
    intro a
    rw [TauCeti.Real.erf_def]
    have hcomp := intervalIntegral.integral_comp_div
      (fun z : ℝ ↦ Real.exp (-z ^ 2)) (a := (0 : ℝ)) (b := a / Real.sqrt t) hs2.ne'
    simp only [zero_div, smul_eq_mul] at hcomp
    have harg : (a / Real.sqrt t) / Real.sqrt 2 = a / Real.sqrt (2 * t) := by
      rw [div_div, ← Real.sqrt_mul ht.le, mul_comm t 2]
    have hfun : (fun u : ℝ ↦ Real.exp (-(u / Real.sqrt 2) ^ 2)) =
        (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by
      ext u; congr 1; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [harg, hfun] at hcomp
    rw [hcomp]; field_simp [hs2.ne']
  rw [approxSemiOpenCorrelator_def, herf_eq |x|, herf_eq N]
  congr 1; exact mul_div_mul_left _ _ (by positivity)

/-- **Equation (2.3.3) (second equality)**: Complementary error function ratio
$C^{\mathrm{scal}}(t; x) = \frac{\mathrm{erfc}(|x| / \sqrt{2t}) - \mathrm{erfc}(N / \sqrt{2t})}
{1 - \mathrm{erfc}(N / \sqrt{2t})}$ for $N > 0$ and $t > 0$. -/
theorem approxSemiOpenCorrelator_eq_erfc_ratio {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (x : ℝ) :
    approxSemiOpenCorrelator N t x =
      (TauCeti.Real.erfc (|x| / Real.sqrt (2 * t)) -
          TauCeti.Real.erfc (N / Real.sqrt (2 * t))) /
        (1 - TauCeti.Real.erfc (N / Real.sqrt (2 * t))) := by
  have herf_pos : 0 < TauCeti.Real.erf (N / Real.sqrt (2 * t)) :=
    TauCeti.Real.erf_pos (div_pos hN (Real.sqrt_pos.mpr (by positivity)))
  rw [approxSemiOpenCorrelator_def, TauCeti.Real.erfc_def, TauCeti.Real.erfc_def]
  have hden : 1 - (1 - TauCeti.Real.erf (N / Real.sqrt (2 * t))) ≠ 0 := by linarith
  field_simp [herf_pos.ne', hden]; ring

/-- **Section 2.3 (line 511)**: As $N \to \infty$ at fixed $t > 0$ and $x \in \mathbb{R}$,
$C^{\mathrm{scal}}(t; x) \to \mathrm{erfc}(|x| / \sqrt{2t})$. -/
theorem tendsto_approxSemiOpenCorrelator_atTop {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Filter.Tendsto (fun N : ℝ ↦ approxSemiOpenCorrelator N t x) Filter.atTop
      (nhds (TauCeti.Real.erfc (|x| / Real.sqrt (2 * t)))) := by
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have herf : Filter.Tendsto (fun N : ℝ ↦ TauCeti.Real.erf (N / Real.sqrt (2 * t)))
      Filter.atTop (nhds 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (Filter.tendsto_id.atTop_div_const hs)
  have hlim : Filter.Tendsto
      (fun N : ℝ ↦ 1 - TauCeti.Real.erf (|x| / Real.sqrt (2 * t)) /
        TauCeti.Real.erf (N / Real.sqrt (2 * t)))
      Filter.atTop (nhds (1 - TauCeti.Real.erf (|x| / Real.sqrt (2 * t)) / 1)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div herf one_ne_zero)
  simpa only [approxSemiOpenCorrelator_def, div_one, ← TauCeti.Real.erfc_def] using hlim

end ApproximateScaling

end Papers.arxiv_2606_16848
