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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Coagulation–Diffusion Process and Exact Empty-Interval Probabilities

Formalization of Section 3, Appendix B, and Appendix C of Malte Henkel's *Exact solution of the
Glauber-Ising model on the finite-length semi-open chain* (`arXiv:2606.16848v2`), under standard
Lean axioms:

1. **Coagulation–diffusion empty-interval PDE and exact solution (Equations (3.1)–(3.2))**:
   predicate `IsCoagulationEmptyInterval` for $\partial_t E(t, x) = 2 D \partial_x^2 E(t, x)$
   with $E(t, 0) = 1$ and $E(t, N) = 0$, definition of the Jacobi $\vartheta_3$ integral solution
   `emptyIntervalProb`, boundary values, and proof that `emptyIntervalProb` solves the PDE for
   $D = 1$.
2. **Time-dependent particle concentration and Appendix B integration by parts
   (Equations (3.3)–(3.5), Appendix B)**: definition of `coagulationConcentration` via
   $c(t) = -\partial_x E(t, x)|_{x=0}$, reduction to the Krebs et al. zero-initial-empty-interval
   formula, and integration by parts expressing $c(t)$ in terms of the left-bounded empty-interval
   probability $P(0, x) = -\partial_x E(0, x)$.
3. **Truncated Poissonian equilibrium and reversible coagulation–decoagulation (Equation (3.6),
   Appendix C)**: infinite-volume exponential distribution `infPoissonEmptyProb`, finite-ring
   truncated Poissonian distributions `truncPoissonLeftEmptyProb` and `truncPoissonEmptyProb`,
   verification of the stationary reversible coagulation–decoagulation equation
   $2 \partial_x^2 E_{\mathrm{eq}} + v \partial_x E_{\mathrm{eq}} = 0$, and unique inversion
   $v = v(c_0, L)$ for $c_0 > 1 / L$.
4. **Hole-statistics initial condition, $\vartheta_4$ concentration integral, and long-time
   scaling decay (Equations (3.7)–(3.8), Appendix C)**: power-law hole distributions
   `holeStatEmptyProb` and `holeStatLeftEmptyProb`, change of variables $w = 1 - u$ relating
   $c(t)$ to $\vartheta_4$, and Jacobi modular transformation yielding the long-time decay
   $c(t) \simeq (2\pi t)^{-1/2}$ as $N \to \infty$.

## Source correspondence

* Equations (3.1)–(3.2), lines 572–592 (`Glauber-semiouvert.tex`): `IsCoagulationEmptyInterval`,
  `emptyIntervalProb`, `isCoagulationEmptyInterval_emptyIntervalProb`.
* Equations (3.3)–(3.5) and Appendix B, lines 595–619, 795–858 (`Glauber-semiouvert.tex`):
  `coagulationConcentration`, `hasDerivAt_emptyIntervalProb_zero`,
  `coagulationConcentration_zero_init`, `coagulationConcentration_eq_integral_leftEmptyProb`.
* Equation (3.6) and Appendix C, lines 621–626, 898–927 (`Glauber-semiouvert.tex`):
  `infPoissonEmptyProb`, `truncPoissonLeftEmptyProb`, `truncPoissonEmptyProb`,
  `reversibleStationaryODE_truncPoissonEmptyProb`, `existsUnique_decoagRate_of_gt_inv_length`.
* Equations (3.7)–(3.8) and Appendix C, lines 630–636, 929–934 (`Glauber-semiouvert.tex`):
  `holeStatEmptyProb`, `holeStatLeftEmptyProb`, `holeStatEmptyProb_eq_exp`,
  `integral_holeStatLeftEmptyProb_eq_holeStatEmptyProb`,
  `coagulationConcentration_holeStat_eq_jacobiThetaFour`,
  `coagulationConcentration_zero_init_modular`,
  `tendsto_coagulationConcentration_zero_init_atTop`.
-/

public section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real Interval

namespace Papers.arxiv_2606_16848

/-! ### 1. Coagulation–Diffusion Empty-Interval PDE and Exact Solution (Equations (3.1)–(3.2)) -/

section EmptyIntervalPDE

/-- **Equation (3.1)**: Continuum coagulation–diffusion equation of motion
$\partial_t E(t, x) = 2 D \partial_x^2 E(t, x)$ for $t > 0$ with spatial $C^1$/second-order
differentiability and ring boundary conditions $E(t, 0) = 1$ and $E(t, N) = 0$. -/
@[expose] def IsCoagulationEmptyInterval (D N : ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x : ℝ,
    DifferentiableAt ℝ (fun z ↦ E t z) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ E t z) y) x ∧
    HasDerivAt (fun s ↦ E s x)
      (2 * D * deriv (fun y ↦ deriv (fun z ↦ E t z) y) x) t) ∧
  (∀ t > 0, E t 0 = 1 ∧ E t N = 0)

/-- Definitional unfolding of `IsCoagulationEmptyInterval`. -/
lemma isCoagulationEmptyInterval_def (D N : ℝ) (E : ℝ → ℝ → ℝ) :
    IsCoagulationEmptyInterval D N E =
      ((∀ t > 0, ∀ x : ℝ,
        DifferentiableAt ℝ (fun z ↦ E t z) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ E t z) y) x ∧
        HasDerivAt (fun s ↦ E s x)
          (2 * D * deriv (fun y ↦ deriv (fun z ↦ E t z) y) x) t) ∧
      (∀ t > 0, E t 0 = 1 ∧ E t N = 0)) := rfl

/-- Characterization of `IsCoagulationEmptyInterval`. -/
lemma isCoagulationEmptyInterval_iff {D N : ℝ} {E : ℝ → ℝ → ℝ} :
    IsCoagulationEmptyInterval D N E ↔
      (∀ t > 0, ∀ x : ℝ,
        DifferentiableAt ℝ (fun z ↦ E t z) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ E t z) y) x ∧
        HasDerivAt (fun s ↦ E s x)
          (2 * D * deriv (fun y ↦ deriv (fun z ↦ E t z) y) x) t) ∧
      (∀ t > 0, E t 0 = 1 ∧ E t N = 0) := Iff.rfl

example (D N : ℝ) : ¬ IsCoagulationEmptyInterval D N (fun _ x ↦ if x = 0 then 1 else 0) := by
  intro h
  obtain ⟨δ, hδ, h'⟩ := Metric.mem_nhds_iff.mp
    ((h.1 1 zero_lt_one 0).1.continuousAt
      (Ioi_mem_nhds (by simp : (0 : ℝ) < if (0 : ℝ) = 0 then (1 : ℝ) else 0)))
  have hz := h' (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ)
  simp only [Set.mem_preimage, Set.mem_Ioi] at hz
  split_ifs at hz <;> linarith

/-- **Equation (3.2)**: Exact empty-interval probability $E(t, x)$ on a periodic ring of size $N$
at diffusion constant $D = 1$, expressed in terms of $\vartheta_3$ and initial profile $E_0$. -/
@[expose] noncomputable def emptyIntervalProb (N : ℝ) (E₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  1 - (∫ u in (0 : ℝ)..(x / N),
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) +
    (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N,
      E₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)))

/-- Definitional unfolding of `emptyIntervalProb`. -/
lemma emptyIntervalProb_def (N : ℝ) (E₀ : ℝ → ℝ) (t x : ℝ) :
    emptyIntervalProb N E₀ t x =
      1 - (∫ u in (0 : ℝ)..(x / N),
            jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) +
        (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N,
          E₀ x' *
            (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
                (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
              jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
                (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) := rfl

private lemma jacobiThetaThree_ring_eq_jacobiTheta₂Cos {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (u : ℝ) :
    jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) =
      Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2) (u / 2) := by
  have hs : 0 < 2 * t / N ^ 2 := div_pos (by positivity) (sq_pos_of_pos hN)
  have heq : -2 * Real.pi ^ 2 * t / N ^ 2 = -Real.pi ^ 2 * (2 * t / N ^ 2) := by ring
  have hpi : Real.pi * (2 * t / N ^ 2) = 2 * Real.pi * t / N ^ 2 := by ring
  rw [heq, jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs u, hpi]

private lemma hasDerivAt_deriv_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (deriv (Real.jacobiTheta₂Cos X))
      (4 * Real.pi * deriv (fun x : ℝ ↦ Real.jacobiTheta₂Cos x Y) X) Y := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ -4 * Real.pi * (((n + 1 : ℕ) : ℝ) *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
    Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
  let g' : ℕ → ℝ → ℝ := fun n y ↦ -8 * Real.pi ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
    Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
  let u : ℕ → ℝ := fun n ↦
    8 * Real.pi ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X))
  have hu : Summable u := (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX).mul_left
    (8 * Real.pi ^ 2)
  have hg : ∀ n y, y ∈ (univ : Set ℝ) → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) y := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id y).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
    exact (hlin.sin.const_mul _).const_mul _ |>.congr_deriv (by simp only [g']; ring)
  have hg' : ∀ n y, y ∈ (univ : Set ℝ) → ‖g' n y‖ ≤ u n := fun n y _ ↦ by
    have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
      by positivity
    simp only [g', u, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 8),
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 2), abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _))
      (by positivity)
  have hsum_g : Summable fun n : ℕ ↦ g n Y := by
    have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := by
      have h1' : Summable fun n : ℕ ↦
          ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
        (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hX).congr fun _ ↦ by simp
      refine h1'.of_norm_bounded fun n ↦ ?_
      have hp : 0 < ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
        by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)
    simpa only [g] using h1.mul_left (-4 * Real.pi)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hg hg'
    (mem_univ Y) hsum_g (mem_univ Y)
  refine (htsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [Real.deriv_jacobiTheta₂Cos_right hX y]
    simp only [g, tsum_mul_left]
  · rw [Real.deriv_jacobiTheta₂Cos_left hX Y]
    simp only [g', tsum_mul_left]
    ring

private lemma continuous_deriv_jacobiTheta₂Cos_left {X : ℝ} (hX : 0 < X) :
    Continuous fun Y : ℝ ↦ deriv (fun x : ℝ ↦ Real.jacobiTheta₂Cos x Y) X := by
  have heq : (fun Y : ℝ ↦ deriv (fun x : ℝ ↦ Real.jacobiTheta₂Cos x Y) X) =
      fun Y ↦ -2 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := by
    ext Y; exact Real.deriv_jacobiTheta₂Cos_left hX Y
  rw [heq]
  refine continuous_const.mul (continuous_tsum
    (fun n ↦ continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX) fun n Y ↦ ?_)
  have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
    by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)

private lemma deriv_jacobiTheta₂Cos_right_zero {X : ℝ} (hX : 0 < X) :
    deriv (Real.jacobiTheta₂Cos X) 0 = 0 := by
  rw [Real.deriv_jacobiTheta₂Cos_right hX 0]
  simp

private lemma deriv_jacobiTheta₂Cos_right_neg {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (Real.jacobiTheta₂Cos X) (-Y) = -deriv (Real.jacobiTheta₂Cos X) Y := by
  rw [Real.deriv_jacobiTheta₂Cos_right hX (-Y), Real.deriv_jacobiTheta₂Cos_right hX Y]
  have hsin : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (-Y))) =
      -∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [mul_neg, Real.sin_neg]
    ring
  rw [hsin]
  ring

private lemma abs_deriv_jacobiTheta₂Cos_right_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (Real.jacobiTheta₂Cos X) Y| ≤ 4 * Real.pi * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [Real.deriv_jacobiTheta₂Cos_right hX Y, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hX).congr fun _ ↦ by simp only [pow_one]
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n ↦ ?_) ?_ hsum)
  · refine hsum.of_norm_bounded fun n ↦ ?_
    have hp : 0 < ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
      by positivity
    simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)
  · have hp : 0 < ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
      by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)
  · refine hsum.of_norm_bounded fun n ↦ ?_
    have hp : 0 < ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
      by positivity
    simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)

private lemma abs_deriv_jacobiTheta₂Cos_left_le_of_le {X₀ X : ℝ} (hX₀ : 0 < X₀) (hXX₀ : X₀ ≤ X)
    (Y : ℝ) :
    |deriv (fun x : ℝ ↦ Real.jacobiTheta₂Cos x Y) X| ≤ 2 * Real.pi * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀) := by
  have hX : 0 < X := hX₀.trans_le hXX₀
  refine (Real.abs_deriv_jacobiTheta₂Cos_left_le hX Y).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX).tsum_le_tsum (fun n ↦ ?_)
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX₀)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

/-- Boundary values $E(t, 0) = 1$ and $E(t, N) = 0$ for `emptyIntervalProb` ($N > 0, t > 0$). -/
theorem emptyIntervalProb_boundary {N : ℝ} (hN : 0 < N) (E₀ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    emptyIntervalProb N E₀ t 0 = 1 ∧ emptyIntervalProb N E₀ t N = 0 := by
  constructor
  · simp only [emptyIntervalProb_def, zero_div, intervalIntegral.integral_same, sub_zero, zero_sub,
      zero_add, neg_div]
    have hzero : (∫ x' in (0 : ℝ)..N, E₀ x' *
        (jacobiThetaThree (Real.pi / 2 * -(x' / N)) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * (x' / N)) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)))) =
        0 := by
      have heq : (fun x' : ℝ ↦ E₀ x' *
          (jacobiThetaThree (Real.pi / 2 * -(x' / N)) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
            jacobiThetaThree (Real.pi / 2 * (x' / N))
              (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)))) = fun _ ↦ 0 := by
        ext x'
        rw [mul_neg, jacobiThetaThree_neg_left, sub_self, mul_zero]
      rw [heq, intervalIntegral.integral_zero]
    rw [hzero, mul_zero, add_zero]
  · simp only [emptyIntervalProb_def, div_self hN.ne']
    have hs : 0 < 2 * t / N ^ 2 := div_pos (by positivity) (sq_pos_of_pos hN)
    have heq : -2 * Real.pi ^ 2 * t / N ^ 2 = -Real.pi ^ 2 * (2 * t / N ^ 2) := by ring
    rw [heq, integral_jacobiThetaThree_zero_one hs, sub_self]
    have hzero : (∫ x' in (0 : ℝ)..N, E₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((N - x') / N))
            (Real.exp (-Real.pi ^ 2 * (2 * t / N ^ 2))) -
          jacobiThetaThree (Real.pi / 2 * ((N + x') / N))
            (Real.exp (-Real.pi ^ 2 * (2 * t / N ^ 2))))) = 0 := by
      have heq' : (fun x' : ℝ ↦ E₀ x' *
          (jacobiThetaThree (Real.pi / 2 * ((N - x') / N))
              (Real.exp (-Real.pi ^ 2 * (2 * t / N ^ 2))) -
            jacobiThetaThree (Real.pi / 2 * ((N + x') / N))
              (Real.exp (-Real.pi ^ 2 * (2 * t / N ^ 2))))) = fun _ ↦ 0 := by
        ext x'
        have harg : Real.pi / 2 * ((N + x') / N) =
            -(Real.pi / 2 * ((N - x') / N)) + Real.pi := by
          field_simp [hN.ne']
          ring
        rw [harg, jacobiThetaThree_add_pi, jacobiThetaThree_neg_left, sub_self, mul_zero]
      rw [heq', intervalIntegral.integral_zero]
    rw [hzero, mul_zero, add_zero]

private lemma hasDerivAt_emptyIntervalProb_fst_x {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∫ u in (0 : ℝ)..(y / N),
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)))
      ((1 / N) * Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2) (x / (2 * N))) x := by
  have hX : 0 < 2 * Real.pi * t / N ^ 2 := div_pos (by positivity) (sq_pos_of_pos hN)
  have hcont : Continuous fun u : ℝ ↦
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) := by
    refine ((continuous_jacobiTheta₂Cos hX).comp (continuous_id.div_const 2)).congr fun u ↦ ?_
    exact (jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht u).symm
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 (x / N))
    (hcont.stronglyMeasurableAtFilter volume (𝓝 (x / N))) hcont.continuousAt
  have hlin : HasDerivAt (fun y : ℝ ↦ y / N) (1 / N) x := by
    simpa using (hasDerivAt_id x).div_const N
  refine (hint.comp x hlin).congr_deriv ?_
  rw [jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht (x / N)]
  have harg : x / N / 2 = x / (2 * N) := by ring
  rw [harg]
  ring

private lemma hasDerivAt_emptyIntervalProb_snd_x {N : ℝ} (hN : 0 < N) {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∫ x' in (0 : ℝ)..N, E₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((y - x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * ((y + x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))))
      (∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / (2 * N)) *
        (deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) ((x - x') / (2 * N)) -
          deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) ((x + x') / (2 * N))))) x := by
  let X : ℝ := 2 * Real.pi * t / N ^ 2
  have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
  let F : ℝ → ℝ → ℝ := fun y x' ↦ E₀ x' *
    (Real.jacobiTheta₂Cos X ((y - x') / (2 * N)) -
      Real.jacobiTheta₂Cos X ((y + x') / (2 * N)))
  let F' : ℝ → ℝ → ℝ := fun y x' ↦ E₀ x' * ((1 / (2 * N)) *
    (deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
      deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))))
  let C : ℝ := 4 * Real.pi * ∑' n : ℕ,
    ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X)
  have hcont_K : ∀ y : ℝ, Continuous fun x' : ℝ ↦
      Real.jacobiTheta₂Cos X ((y - x') / (2 * N)) -
        Real.jacobiTheta₂Cos X ((y + x') / (2 * N)) := fun y ↦
    ((continuous_jacobiTheta₂Cos hX).comp
        ((continuous_const.sub continuous_id).div_const _)).sub
      ((continuous_jacobiTheta₂Cos hX).comp
        ((continuous_const.add continuous_id).div_const _))
  have hcont_K' : ∀ y : ℝ, Continuous fun x' : ℝ ↦
      (1 / (2 * N)) *
        (deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
          deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))) := fun y ↦ by
    have hd : Continuous (deriv (Real.jacobiTheta₂Cos X)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_deriv_jacobiTheta₂Cos_right hX z).continuousAt
    exact continuous_const.mul
      ((hd.comp ((continuous_const.sub continuous_id).div_const _)).sub
        (hd.comp ((continuous_const.add continuous_id).div_const _)))
  have hdiff : ∀ y : ℝ, ∀ x' : ℝ, HasDerivAt (fun z ↦ F z x') (F' y x') y := fun y x' ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - x') / (2 * N)) (1 / (2 * N)) y := by
      simpa using ((hasDerivAt_id y).sub_const x').div_const (2 * N)
    have h2 : HasDerivAt (fun z : ℝ ↦ (z + x') / (2 * N)) (1 / (2 * N)) y := by
      simpa using ((hasDerivAt_id y).add_const x').div_const (2 * N)
    have hd1 := ((Real.hasDerivAt_jacobiTheta₂Cos_right hX _).differentiableAt.hasDerivAt).comp y h1
    have hd2 := ((Real.hasDerivAt_jacobiTheta₂Cos_right hX _).differentiableAt.hasDerivAt).comp y h2
    refine ((hd1.sub hd2).const_mul (E₀ x')).congr_deriv ?_
    simp only [F']
    ring
  have hioc : Ι (0 : ℝ) N = Ioc 0 N := uIoc_of_le hN.le
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := F) (F' := F') (x₀ := x) (bound := fun x' ↦ ‖E₀ x'‖ * (1 / N * C))
    univ_mem
    (Eventually.of_forall fun y ↦ by
      rw [hioc]; exact (hE₀.mul_continuousOn (hcont_K y).continuousOn).1.aestronglyMeasurable)
    (hE₀.mul_continuousOn (hcont_K x).continuousOn)
    (by rw [hioc]; exact (hE₀.mul_continuousOn (hcont_K' x).continuousOn).1.aestronglyMeasurable)
    (ae_of_all _ fun x' _ y _ ↦ by
      simp only [F', Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos (by positivity : 0 < 1 / (2 * N))]
      have htri : |deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
          deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))| ≤ 2 * C := by
        calc |deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
              deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))|
            ≤ |deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N))| +
                |deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))| := abs_sub _ _
          _ ≤ C + C := add_le_add (abs_deriv_jacobiTheta₂Cos_right_le hX _)
                (abs_deriv_jacobiTheta₂Cos_right_le hX _)
          _ = 2 * C := by ring
      calc 1 / (2 * N) * |deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
            deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))|
          ≤ 1 / (2 * N) * (2 * C) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 1 / N * C := by field_simp [hN.ne'])
    (hE₀.norm.mul_const _)
    (ae_of_all _ fun x' _ y _ ↦ hdiff y x')
  refine hdom.2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  refine intervalIntegral.integral_congr fun x' _ ↦ ?_
  simp only [F, X, jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht]
  have h1 : (y - x') / N / 2 = (y - x') / (2 * N) := by ring
  have h2 : (y + x') / N / 2 = (y + x') / (2 * N) := by ring
  rw [h1, h2]

private lemma hasDerivAt_emptyIntervalProb_x {N : ℝ} (hN : 0 < N) {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ emptyIntervalProb N E₀ t y)
      (-(1 / N) * Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2) (x / (2 * N)) +
        (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / (2 * N)) *
          (deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) ((x - x') / (2 * N)) -
            deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) ((x + x') / (2 * N))))) x := by
  have h1 := hasDerivAt_emptyIntervalProb_fst_x hN ht x
  have h2 := hasDerivAt_emptyIntervalProb_snd_x hN hE₀ ht x
  refine (((hasDerivAt_const x (1 : ℝ)).sub h1).add (h2.const_mul (1 / (2 * N)))).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_emptyIntervalProb_x {N : ℝ} (hN : 0 < N) {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun z ↦ emptyIntervalProb N E₀ t z) y)
      (-(1 / (2 * N ^ 2)) *
          deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x / (2 * N)) +
        (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / (4 * N ^ 2)) *
          (deriv (deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2))) ((x - x') / (2 * N)) -
            deriv (deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)))
              ((x + x') / (2 * N))))) x := by
  let X : ℝ := 2 * Real.pi * t / N ^ 2
  have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
  have h1 : HasDerivAt
      (fun y : ℝ ↦ -(1 / N) * Real.jacobiTheta₂Cos X (y / (2 * N)))
      (-(1 / (2 * N ^ 2)) * deriv (Real.jacobiTheta₂Cos X) (x / (2 * N))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y / (2 * N)) (1 / (2 * N)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * N)
    have hd := ((Real.hasDerivAt_jacobiTheta₂Cos_right hX _).differentiableAt.hasDerivAt).comp
      x hlin
    refine (hd.const_mul (-(1 / N))).congr_deriv ?_
    field_simp [hN.ne']
  let G : ℝ → ℝ → ℝ := fun y x' ↦ E₀ x' * ((1 / (2 * N)) *
    (deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
      deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))))
  let G' : ℝ → ℝ → ℝ := fun y x' ↦ E₀ x' * ((1 / (4 * N ^ 2)) *
    (deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)) -
      deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))))
  let C₂ : ℝ := 4 * Real.pi * (2 * Real.pi * ∑' n : ℕ,
    ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X))
  have hcont_d1 : ∀ y : ℝ, Continuous fun x' : ℝ ↦
      (1 / (2 * N)) *
        (deriv (Real.jacobiTheta₂Cos X) ((y - x') / (2 * N)) -
          deriv (Real.jacobiTheta₂Cos X) ((y + x') / (2 * N))) := fun y ↦ by
    have hd : Continuous (deriv (Real.jacobiTheta₂Cos X)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_deriv_jacobiTheta₂Cos_right hX z).continuousAt
    exact continuous_const.mul
      ((hd.comp ((continuous_const.sub continuous_id).div_const _)).sub
        (hd.comp ((continuous_const.add continuous_id).div_const _)))
  have hcont_d2 : ∀ y : ℝ, Continuous fun x' : ℝ ↦
      (1 / (4 * N ^ 2)) *
        (deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)) -
          deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))) := fun y ↦ by
    have hd2 : Continuous (deriv (deriv (Real.jacobiTheta₂Cos X))) := by
      have heq : deriv (deriv (Real.jacobiTheta₂Cos X)) =
          fun z ↦ 4 * Real.pi * deriv (fun s : ℝ ↦ Real.jacobiTheta₂Cos s z) X := by
        ext z; exact (hasDerivAt_deriv_jacobiTheta₂Cos_right hX z).deriv
      rw [heq]
      exact continuous_const.mul (continuous_deriv_jacobiTheta₂Cos_left hX)
    exact continuous_const.mul
      ((hd2.comp ((continuous_const.sub continuous_id).div_const _)).sub
        (hd2.comp ((continuous_const.add continuous_id).div_const _)))
  have hdiff : ∀ y : ℝ, ∀ x' : ℝ, HasDerivAt (fun z ↦ G z x') (G' y x') y := fun y x' ↦ by
    have hlin1 : HasDerivAt (fun z : ℝ ↦ (z - x') / (2 * N)) (1 / (2 * N)) y := by
      simpa using ((hasDerivAt_id y).sub_const x').div_const (2 * N)
    have hlin2 : HasDerivAt (fun z : ℝ ↦ (z + x') / (2 * N)) (1 / (2 * N)) y := by
      simpa using ((hasDerivAt_id y).add_const x').div_const (2 * N)
    have hd1 := (hasDerivAt_deriv_jacobiTheta₂Cos_right hX _).comp y hlin1
    have hd2 := (hasDerivAt_deriv_jacobiTheta₂Cos_right hX _).comp y hlin2
    refine (((hd1.sub hd2).const_mul (1 / (2 * N))).const_mul (E₀ x')).congr_deriv ?_
    simp only [G', (hasDerivAt_deriv_jacobiTheta₂Cos_right hX _).deriv]
    field_simp [hN.ne']
    ring
  have hioc : Ι (0 : ℝ) N = Ioc 0 N := uIoc_of_le hN.le
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := G) (F' := G') (x₀ := x) (bound := fun x' ↦ ‖E₀ x'‖ * (1 / (2 * N ^ 2) * C₂))
    univ_mem
    (Eventually.of_forall fun y ↦ by
      rw [hioc]; exact (hE₀.mul_continuousOn (hcont_d1 y).continuousOn).1.aestronglyMeasurable)
    (hE₀.mul_continuousOn (hcont_d1 x).continuousOn)
    (by rw [hioc]; exact (hE₀.mul_continuousOn (hcont_d2 x).continuousOn).1.aestronglyMeasurable)
    (ae_of_all _ fun x' _ y _ ↦ by
      simp only [G', Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos (by positivity : 0 < 1 / (4 * N ^ 2))]
      have hbnd : ∀ z : ℝ, |deriv (deriv (Real.jacobiTheta₂Cos X)) z| ≤ C₂ := fun z ↦ by
        rw [(hasDerivAt_deriv_jacobiTheta₂Cos_right hX z).deriv, abs_mul,
          abs_of_pos (by positivity : 0 < 4 * Real.pi)]
        exact mul_le_mul_of_nonneg_left (Real.abs_deriv_jacobiTheta₂Cos_left_le hX z)
          (by positivity)
      have htri : |deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)) -
          deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))| ≤ 2 * C₂ := by
        calc |deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)) -
              deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))|
            ≤ |deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N))| +
                |deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))| := abs_sub _ _
          _ ≤ C₂ + C₂ := add_le_add (hbnd _) (hbnd _)
          _ = 2 * C₂ := by ring
      calc 1 / (4 * N ^ 2) * |deriv (deriv (Real.jacobiTheta₂Cos X)) ((y - x') / (2 * N)) -
            deriv (deriv (Real.jacobiTheta₂Cos X)) ((y + x') / (2 * N))|
          ≤ 1 / (4 * N ^ 2) * (2 * C₂) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 1 / (2 * N ^ 2) * C₂ := by field_simp [hN.ne']; ring)
    (hE₀.norm.mul_const _)
    (ae_of_all _ fun x' _ y _ ↦ hdiff y x')
  refine (h1.add (hdom.2.const_mul (1 / (2 * N)))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  exact (hasDerivAt_emptyIntervalProb_x hN hE₀ ht y).deriv

private lemma hasDerivAt_emptyIntervalProb_fst_t {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(x / N),
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * s / N ^ 2)))
      ((1 / N ^ 2) * deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x / (2 * N))) t := by
  let X₀ : ℝ := Real.pi * t / N ^ 2
  have hX₀ : 0 < X₀ := div_pos (by positivity) (sq_pos_of_pos hN)
  have hsum_nn : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀) :=
    tsum_nonneg fun n ↦ by positivity
  let F : ℝ → ℝ → ℝ := fun s u ↦ Real.jacobiTheta₂Cos (2 * Real.pi * s / N ^ 2) (u / 2)
  let F' : ℝ → ℝ → ℝ := fun s u ↦ (2 * Real.pi / N ^ 2) *
    deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z (u / 2)) (2 * Real.pi * s / N ^ 2)
  let C : ℝ := (2 * Real.pi / N ^ 2) * (2 * Real.pi * ∑' n : ℕ,
    ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀))
  have hs_mem : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  have hpos_ball : ∀ s ∈ Metric.ball t (t / 2), 0 < s ∧ X₀ ≤ 2 * Real.pi * s / N ^ 2 := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : t / 2 < s := by linarith
    refine ⟨by linarith, ?_⟩
    dsimp only [X₀]
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hN)]
    nlinarith [Real.pi_pos]
  have hcont_F : ∀ s : ℝ, 0 < s → Continuous (F s) := fun s hs ↦
    (continuous_jacobiTheta₂Cos (div_pos (by positivity) (sq_pos_of_pos hN))).comp
      (continuous_id.div_const 2)
  have hcont_F' : ∀ s : ℝ, 0 < s → Continuous (F' s) := fun s hs ↦
    continuous_const.mul
      ((continuous_deriv_jacobiTheta₂Cos_left
          (div_pos (by positivity) (sq_pos_of_pos hN))).comp
        (continuous_id.div_const 2))
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball t (t / 2)) (F := F) (F' := F') (x₀ := t)
    (bound := fun _ ↦ C)
    hs_mem
    (by
      filter_upwards [hs_mem] with s hs
      exact (hcont_F s (hpos_ball s hs).1).aestronglyMeasurable.restrict)
    ((hcont_F t ht).intervalIntegrable 0 (x / N))
    (hcont_F' t ht).aestronglyMeasurable.restrict
    (ae_of_all _ fun u _ s hs ↦ by
      simp only [F', Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi / N ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (abs_deriv_jacobiTheta₂Cos_left_le_of_le hX₀ (hpos_ball s hs).2 (u / 2))
        (div_nonneg (by positivity) (sq_nonneg N)))
    intervalIntegrable_const
    (ae_of_all _ fun u _ s hs ↦ by
      have hs_pos := (hpos_ball s hs).1
      have hX : 0 < 2 * Real.pi * s / N ^ 2 :=
        div_pos (by positivity) (sq_pos_of_pos hN)
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r / N ^ 2) (2 * Real.pi / N ^ 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).div_const (N ^ 2)
      have hd :=
        ((Real.hasDerivAt_jacobiTheta₂Cos_left hX (u / 2)).differentiableAt.hasDerivAt).comp
          s hlin
      refine hd.congr_deriv ?_
      simp only [F']
      ring)
  have hftc : (∫ u in (0 : ℝ)..(x / N), F' t u) =
      (1 / N ^ 2) * deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x / (2 * N)) := by
    let X : ℝ := 2 * Real.pi * t / N ^ 2
    have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
    have hderiv_u : ∀ u ∈ [[(0 : ℝ), x / N]],
        HasDerivAt (fun w : ℝ ↦ (1 / N ^ 2) * deriv (Real.jacobiTheta₂Cos X) (w / 2))
          (F' t u) u := by
      intro u _
      have hlin : HasDerivAt (fun w : ℝ ↦ w / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const 2
      have hd := ((hasDerivAt_deriv_jacobiTheta₂Cos_right hX (u / 2)).comp u hlin).const_mul
        (1 / N ^ 2)
      refine hd.congr_deriv ?_
      simp only [F', X]
      field_simp [hN.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u
      ((hcont_F' t ht).intervalIntegrable 0 (x / N))]
    simp only [zero_div, deriv_jacobiTheta₂Cos_right_zero hX, mul_zero, sub_zero, X]
    have harg : x / N / 2 = x / (2 * N) := by ring
    rw [harg]
  have hevent : (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(x / N), F s u) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ u in (0 : ℝ)..(x / N),
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * s / N ^ 2)) := by
    filter_upwards [hs_mem] with s hs
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact (jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN (hpos_ball s hs).1 u).symm
  rw [hftc] at hdom
  exact hdom.2.congr_of_eventuallyEq hevent.symm

private lemma hasDerivAt_emptyIntervalProb_snd_t {N : ℝ} (hN : 0 < N) {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 N) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ x' in (0 : ℝ)..N, E₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * s / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * s / N ^ 2))))
      (∫ x' in (0 : ℝ)..N, E₀ x' * ((2 * Real.pi / N ^ 2) *
        (deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x - x') / (2 * N)))
            (2 * Real.pi * t / N ^ 2) -
          deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x + x') / (2 * N)))
            (2 * Real.pi * t / N ^ 2)))) t := by
  let X₀ : ℝ := Real.pi * t / N ^ 2
  have hX₀ : 0 < X₀ := div_pos (by positivity) (sq_pos_of_pos hN)
  have hsum_nn : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀) :=
    tsum_nonneg fun n ↦ by positivity
  let F : ℝ → ℝ → ℝ := fun s x' ↦ E₀ x' *
    (Real.jacobiTheta₂Cos (2 * Real.pi * s / N ^ 2) ((x - x') / (2 * N)) -
      Real.jacobiTheta₂Cos (2 * Real.pi * s / N ^ 2) ((x + x') / (2 * N)))
  let F' : ℝ → ℝ → ℝ := fun s x' ↦ E₀ x' * ((2 * Real.pi / N ^ 2) *
    (deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x - x') / (2 * N)))
        (2 * Real.pi * s / N ^ 2) -
      deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x + x') / (2 * N)))
        (2 * Real.pi * s / N ^ 2)))
  let C : ℝ := (2 * Real.pi / N ^ 2) * (2 * Real.pi * ∑' n : ℕ,
    ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀))
  have hs_mem : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  have hpos_ball : ∀ s ∈ Metric.ball t (t / 2), 0 < s ∧ X₀ ≤ 2 * Real.pi * s / N ^ 2 := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : t / 2 < s := by linarith
    refine ⟨by linarith, ?_⟩
    dsimp only [X₀]
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hN)]
    nlinarith [Real.pi_pos]
  have hcont_K : ∀ s : ℝ, 0 < s → Continuous fun x' : ℝ ↦
      Real.jacobiTheta₂Cos (2 * Real.pi * s / N ^ 2) ((x - x') / (2 * N)) -
        Real.jacobiTheta₂Cos (2 * Real.pi * s / N ^ 2) ((x + x') / (2 * N)) := fun s hs ↦ by
    have hX : 0 < 2 * Real.pi * s / N ^ 2 := div_pos (by positivity) (sq_pos_of_pos hN)
    exact ((continuous_jacobiTheta₂Cos hX).comp
        ((continuous_const.sub continuous_id).div_const _)).sub
      ((continuous_jacobiTheta₂Cos hX).comp
        ((continuous_const.add continuous_id).div_const _))
  have hcont_K' : ∀ s : ℝ, 0 < s → Continuous fun x' : ℝ ↦
      (2 * Real.pi / N ^ 2) *
        (deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x - x') / (2 * N)))
            (2 * Real.pi * s / N ^ 2) -
          deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x + x') / (2 * N)))
            (2 * Real.pi * s / N ^ 2)) := fun s hs ↦ by
    have hX : 0 < 2 * Real.pi * s / N ^ 2 := div_pos (by positivity) (sq_pos_of_pos hN)
    have hd_cont := continuous_deriv_jacobiTheta₂Cos_left hX
    exact continuous_const.mul
      ((hd_cont.comp ((continuous_const.sub continuous_id).div_const _)).sub
        (hd_cont.comp ((continuous_const.add continuous_id).div_const _)))
  have hioc : Ι (0 : ℝ) N = Ioc 0 N := uIoc_of_le hN.le
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t (t / 2)) (F := F) (F' := F') (x₀ := t)
    (bound := fun x' ↦ ‖E₀ x'‖ * (2 * C))
    hs_mem
    (by
      filter_upwards [hs_mem] with s hs
      rw [hioc]
      exact (hE₀.mul_continuousOn
        (hcont_K s (hpos_ball s hs).1).continuousOn).1.aestronglyMeasurable)
    (hE₀.mul_continuousOn (hcont_K t ht).continuousOn)
    (by
      rw [hioc]
      exact (hE₀.mul_continuousOn (hcont_K' t ht).continuousOn).1.aestronglyMeasurable)
    (ae_of_all _ fun x' _ s hs ↦ by
      simp only [F', Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / N ^ 2)]
      have hb1 := abs_deriv_jacobiTheta₂Cos_left_le_of_le hX₀ (hpos_ball s hs).2
        ((x - x') / (2 * N))
      have hb2 := abs_deriv_jacobiTheta₂Cos_left_le_of_le hX₀ (hpos_ball s hs).2
        ((x + x') / (2 * N))
      have htri : |deriv (fun z ↦ Real.jacobiTheta₂Cos z ((x - x') / (2 * N)))
            (2 * Real.pi * s / N ^ 2) -
          deriv (fun z ↦ Real.jacobiTheta₂Cos z ((x + x') / (2 * N)))
            (2 * Real.pi * s / N ^ 2)| ≤
          2 * (2 * Real.pi * ∑' n : ℕ,
            ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀)) :=
        (abs_sub _ _).trans (by linarith [hb1, hb2])
      calc (2 * Real.pi / N ^ 2) *
            |deriv (fun z ↦ Real.jacobiTheta₂Cos z ((x - x') / (2 * N)))
                (2 * Real.pi * s / N ^ 2) -
              deriv (fun z ↦ Real.jacobiTheta₂Cos z ((x + x') / (2 * N)))
                (2 * Real.pi * s / N ^ 2)|
          ≤ (2 * Real.pi / N ^ 2) *
              (2 * (2 * Real.pi * ∑' n : ℕ,
                ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X₀))) :=
            mul_le_mul_of_nonneg_left htri (div_nonneg (by positivity) (sq_nonneg N))
        _ = 2 * C := by dsimp only [C]; ring)
    (hE₀.norm.mul_const _)
    (ae_of_all _ fun x' _ s hs ↦ by
      have hs_pos := (hpos_ball s hs).1
      have hX : 0 < 2 * Real.pi * s / N ^ 2 :=
        div_pos (by positivity) (sq_pos_of_pos hN)
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r / N ^ 2) (2 * Real.pi / N ^ 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).div_const (N ^ 2)
      have hd1 := ((Real.hasDerivAt_jacobiTheta₂Cos_left hX
        ((x - x') / (2 * N))).differentiableAt.hasDerivAt).comp s hlin
      have hd2 := ((Real.hasDerivAt_jacobiTheta₂Cos_left hX
        ((x + x') / (2 * N))).differentiableAt.hasDerivAt).comp s hlin
      refine ((hd1.sub hd2).const_mul (E₀ x')).congr_deriv ?_
      simp only [F']
      ring)
  have hevent : (fun s : ℝ ↦ ∫ x' in (0 : ℝ)..N, F s x') =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ x' in (0 : ℝ)..N, E₀ x' *
        (jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * s / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * s / N ^ 2))) := by
    filter_upwards [hs_mem] with s hs
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    simp only [F, jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN (hpos_ball s hs).1]
    have h1 : (x - x') / N / 2 = (x - x') / (2 * N) := by ring
    have h2 : (x + x') / N / 2 = (x + x') / (2 * N) := by ring
    rw [h1, h2]
  exact hdom.2.congr_of_eventuallyEq hevent.symm

/-- **Equations (3.1)–(3.2)**: For any $N > 0$ and interval-integrable initial profile $E_0$,
`emptyIntervalProb N E₀` solves the coagulation–diffusion empty-interval PDE
$\partial_t E(t, x) = 2 \partial_x^2 E(t, x)$ ($D = 1$) with $E(t, 0) = 1$ and $E(t, N) = 0$. -/
theorem isCoagulationEmptyInterval_emptyIntervalProb {N : ℝ} (hN : 0 < N) {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 N) :
    IsCoagulationEmptyInterval 1 N (emptyIntervalProb N E₀) := by
  refine ⟨fun t ht x ↦ ?_, fun t ht ↦ emptyIntervalProb_boundary hN E₀ ht⟩
  refine ⟨(hasDerivAt_emptyIntervalProb_x hN hE₀ ht x).differentiableAt,
    (hasDerivAt_deriv_emptyIntervalProb_x hN hE₀ ht x).differentiableAt, ?_⟩
  have h1 := hasDerivAt_emptyIntervalProb_fst_t hN ht x
  have h2 := hasDerivAt_emptyIntervalProb_snd_t hN hE₀ ht x
  have hxx := (hasDerivAt_deriv_emptyIntervalProb_x hN hE₀ ht x).deriv
  rw [hxx]
  let X : ℝ := 2 * Real.pi * t / N ^ 2
  have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
  have heq_int : (∫ x' in (0 : ℝ)..N, E₀ x' * ((2 * Real.pi / N ^ 2) *
      (deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x - x') / (2 * N))) X -
        deriv (fun z : ℝ ↦ Real.jacobiTheta₂Cos z ((x + x') / (2 * N))) X))) =
      2 * (∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / (4 * N ^ 2)) *
        (deriv (deriv (Real.jacobiTheta₂Cos X)) ((x - x') / (2 * N)) -
          deriv (deriv (Real.jacobiTheta₂Cos X)) ((x + x') / (2 * N))))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    rw [(hasDerivAt_deriv_jacobiTheta₂Cos_right hX ((x - x') / (2 * N))).deriv,
      (hasDerivAt_deriv_jacobiTheta₂Cos_right hX ((x + x') / (2 * N))).deriv]
    field_simp [hN.ne']
  refine (((hasDerivAt_const t (1 : ℝ)).sub h1).add (h2.const_mul (1 / (2 * N)))).congr_deriv ?_
  dsimp only [X] at heq_int
  rw [heq_int]
  ring

end EmptyIntervalPDE

/-! ### 2. Particle Concentration and Appendix B Integration by Parts (Equations (3.3)–(3.5)) -/

section Concentration

/-- **Equation (3.3)**: Time-dependent particle concentration $c(t) = -\partial_x E(t, x)|_{x=0}$
in the coagulation–diffusion process on a periodic ring of size $N$. -/
@[expose] noncomputable def coagulationConcentration (N : ℝ) (E₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / N) * jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) +
    (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N,
      E₀ x' * deriv (fun x ↦
        jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) 0

/-- Definitional unfolding of `coagulationConcentration`. -/
lemma coagulationConcentration_def (N : ℝ) (E₀ : ℝ → ℝ) (t : ℝ) :
    coagulationConcentration N E₀ t =
      (1 / N) * jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) +
        (1 / (2 * N)) * ∫ x' in (0 : ℝ)..N,
          E₀ x' * deriv (fun x ↦
            jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
                (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
              jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
                (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) 0 := rfl

private lemma deriv_theta_kernel_zero {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (x' : ℝ) :
    deriv (fun x : ℝ ↦
      jacobiThetaThree (Real.pi / 2 * ((x + x') / N)) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
        jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
          (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) 0 =
      (1 / N) * deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x' / (2 * N)) := by
  let X : ℝ := 2 * Real.pi * t / N ^ 2
  have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
  have heq : (fun x : ℝ ↦
      jacobiThetaThree (Real.pi / 2 * ((x + x') / N)) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
        jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
          (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) =
      fun x : ℝ ↦ Real.jacobiTheta₂Cos X ((x + x') / (2 * N)) -
        Real.jacobiTheta₂Cos X ((x - x') / (2 * N)) := by
    ext x
    simp only [X, jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht]
    have h1 : (x + x') / N / 2 = (x + x') / (2 * N) := by ring
    have h2 : (x - x') / N / 2 = (x - x') / (2 * N) := by ring
    rw [h1, h2]
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + x') / (2 * N)) (1 / (2 * N)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).add_const x').div_const (2 * N)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - x') / (2 * N)) (1 / (2 * N)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).sub_const x').div_const (2 * N)
  have hd1 := ((Real.hasDerivAt_jacobiTheta₂Cos_right hX _).differentiableAt.hasDerivAt).comp
    (0 : ℝ) h1
  have hd2 := ((Real.hasDerivAt_jacobiTheta₂Cos_right hX _).differentiableAt.hasDerivAt).comp
    (0 : ℝ) h2
  have hd := hd1.sub hd2
  change HasDerivAt (fun x : ℝ ↦
    Real.jacobiTheta₂Cos X ((x + x') / (2 * N)) - Real.jacobiTheta₂Cos X ((x - x') / (2 * N))) _ 0
    at hd
  rw [hd.deriv]
  simp only [zero_add, zero_sub, neg_div, deriv_jacobiTheta₂Cos_right_neg hX]
  field_simp [hN.ne']
  ring

/-- **Equation (3.3)**: Spatial derivative of `emptyIntervalProb N E₀ t` at $x = 0$ equals
`-coagulationConcentration N E₀ t`. -/
theorem hasDerivAt_emptyIntervalProb_zero {N : ℝ} (hN : 0 < N) {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ emptyIntervalProb N E₀ t x) (-coagulationConcentration N E₀ t) 0 := by
  have hx := hasDerivAt_emptyIntervalProb_x hN hE₀ ht 0
  refine hx.congr_deriv ?_
  have h0 : jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) =
      Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2) (0 / (2 * N)) := by
    simpa [mul_zero, zero_div] using jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht 0
  rw [coagulationConcentration_def, h0]
  simp only [zero_div, zero_sub, zero_add]
  have hint : (∫ x' in (0 : ℝ)..N, E₀ x' *
      deriv (fun x : ℝ ↦
        jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
          jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
            (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) 0) =
      ∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / N) *
        deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x' / (2 * N))) :=
    intervalIntegral.integral_congr fun x' _ ↦ by rw [deriv_theta_kernel_zero hN ht x']
  rw [hint]
  have hint2 : (∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / (2 * N)) *
      (deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (-x' / (2 * N)) -
        deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x' / (2 * N))))) =
      -(∫ x' in (0 : ℝ)..N, E₀ x' * ((1 / N) *
        deriv (Real.jacobiTheta₂Cos (2 * Real.pi * t / N ^ 2)) (x' / (2 * N)))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    have hneg : -x' / (2 * N) = -(x' / (2 * N)) := by ring
    rw [hneg, deriv_jacobiTheta₂Cos_right_neg (div_pos (by positivity) (sq_pos_of_pos hN))]
    field_simp [hN.ne']
    ring
  rw [hint2]
  ring

/-- Reduction of `coagulationConcentration` for the initially occupied lattice $E_0 \equiv 0$
to Krebs et al. eq. (6.7). -/
theorem coagulationConcentration_zero_init (N t : ℝ) :
    coagulationConcentration N (fun _ ↦ 0) t =
      (1 / N) * jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) := by
  simp [coagulationConcentration_def]

/-- **Equation (3.5) / Appendix B Equation (B.5)**: Integration by parts expressing the particle
concentration $c(t)$ in terms of the initial left-bounded empty-interval probability density
$P_0(x) = -\partial_x E_0(x)$ with $E_0(x) = \int_x^N P_0(y)\,\mathrm{d}y$ and
$\int_0^N P_0(y)\,\mathrm{d}y = 1$. -/
theorem coagulationConcentration_eq_integral_leftEmptyProb {N : ℝ} (hN : 0 < N) {t : ℝ}
    (ht : 0 < t) {P₀ : ℝ → ℝ} (hP₀ : ContinuousOn P₀ (Set.Icc 0 N))
    (hnorm : ∫ y in (0 : ℝ)..N, P₀ y = 1) :
    coagulationConcentration N (fun x ↦ ∫ y in x..N, P₀ y) t =
      ∫ u in (0 : ℝ)..(1 : ℝ),
        P₀ (N * u) *
          jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) := by
  let X : ℝ := 2 * Real.pi * t / N ^ 2
  have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
  let P₀_ext : ℝ → ℝ := fun y ↦ P₀ (max 0 (min N y))
  have hP₀_ext_cont : Continuous P₀_ext :=
    hP₀.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun y ↦
      ⟨le_max_left _ _, max_le hN.le (min_le_left _ _)⟩
  have hP₀_ext_mem : ∀ y ∈ Set.Icc 0 N, P₀_ext y = P₀ y := fun y hy ↦ by
    simp only [P₀_ext, min_eq_right hy.2, max_eq_right hy.1]
  let E₀_ext : ℝ → ℝ := fun x ↦ ∫ y in x..N, P₀_ext y
  let g : ℝ → ℝ := fun x' ↦ Real.jacobiTheta₂Cos X (x' / (2 * N))
  let g' : ℝ → ℝ := fun x' ↦ (1 / (2 * N)) * deriv (Real.jacobiTheta₂Cos X) (x' / (2 * N))
  have hE₀_congr : ∀ x ∈ Set.Icc 0 N, (∫ y in x..N, P₀ y) = E₀_ext x := by
    intro x hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy
    exact (hP₀_ext_mem y ⟨hx.1.trans hy.1, hy.2⟩).symm
  have hE₀_ext_0 : E₀_ext 0 = 1 := by
    rw [← hE₀_congr 0 ⟨le_rfl, hN.le⟩, hnorm]
  have hE₀_ext_N : E₀_ext N = 0 := intervalIntegral.integral_same
  have hg_0 : g 0 = jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) := by
    simpa [g, X, mul_zero, zero_div] using (jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht 0).symm
  have hu_deriv : ∀ x ∈ [[(0 : ℝ), N]], HasDerivAt E₀_ext (-P₀_ext x) x := by
    intro x _
    exact intervalIntegral.integral_hasDerivAt_left
      (hP₀_ext_cont.intervalIntegrable x N)
      (hP₀_ext_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hP₀_ext_cont.continuousAt
  have hv_deriv : ∀ x ∈ [[(0 : ℝ), N]], HasDerivAt g (g' x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ y / (2 * N)) (1 / (2 * N)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * N)
    have hd := ((Real.hasDerivAt_jacobiTheta₂Cos_right hX _).differentiableAt.hasDerivAt).comp
      x hlin
    refine hd.congr_deriv ?_
    simp only [g']
    ring
  have hg'_cont : Continuous g' :=
    continuous_const.mul
      ((continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_deriv_jacobiTheta₂Cos_right hX z).continuousAt).comp
        (continuous_id.div_const _))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hP₀_ext_cont.neg.intervalIntegrable 0 N) (hg'_cont.intervalIntegrable 0 N)
  rw [hE₀_ext_N, hE₀_ext_0, hg_0, zero_mul, one_mul, zero_sub] at hibp
  have hint_eq : (∫ x' in (0 : ℝ)..N,
      (∫ y in x'..N, P₀ y) *
        deriv (fun x ↦
          jacobiThetaThree (Real.pi / 2 * ((x + x') / N))
              (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
            jacobiThetaThree (Real.pi / 2 * ((x - x') / N))
              (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) 0) =
      2 * ∫ x' in (0 : ℝ)..N, E₀_ext x' * g' x' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x' hx' ↦ ?_
    rw [uIcc_of_le hN.le] at hx'
    rw [hE₀_congr x' hx', deriv_theta_kernel_zero hN ht x']
    simp only [g', X]
    ring
  rw [coagulationConcentration_def, hint_eq, hibp]
  have hsub_neg : (∫ x' in (0 : ℝ)..N, (-P₀_ext x') * g x') =
      -∫ x' in (0 : ℝ)..N, P₀ x' * g x' := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x' hx' ↦ ?_
    rw [uIcc_of_le hN.le] at hx'
    rw [hP₀_ext_mem x' hx']
    ring
  rw [hsub_neg]
  have hcancel : (1 / N) * jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) +
      (1 / (2 * N)) * (2 * (-jacobiThetaThree 0 (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) -
        -∫ x' in (0 : ℝ)..N, P₀ x' * g x')) =
      N⁻¹ * ∫ x' in (0 : ℝ)..N, P₀ x' * g x' := by
    field_simp [hN.ne']
    ring
  rw [hcancel]
  have hscale := intervalIntegral.integral_comp_mul_left (fun x' ↦ P₀ x' * g x') hN.ne'
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  rw [← hscale]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [g, X, jacobiThetaThree_ring_eq_jacobiTheta₂Cos hN ht]
  congr 2
  field_simp [hN.ne']

end Concentration

/-! ### 3. Truncated Poissonian Equilibrium and Reversible Coagulation–Decoagulation -/

section TruncatedPoisson

/-- **Equation (C.3)**: Infinite-volume equilibrium empty-interval probability
$E_{\mathrm{eq}}(x) = e^{-c_{\mathrm{eq}} x}$ for independent particles at concentration
$c_{\mathrm{eq}}$. -/
@[expose] noncomputable def infPoissonEmptyProb (c_eq x : ℝ) : ℝ :=
  Real.exp (-c_eq * x)

/-- Definitional unfolding of `infPoissonEmptyProb`. -/
lemma infPoissonEmptyProb_def (c_eq x : ℝ) :
    infPoissonEmptyProb c_eq x = Real.exp (-c_eq * x) := rfl

/-- Boundary value $E_{\mathrm{eq}}(0) = 1$ for `infPoissonEmptyProb`. -/
@[simp]
theorem infPoissonEmptyProb_zero (c_eq : ℝ) :
    infPoissonEmptyProb c_eq 0 = 1 := by
  simp [infPoissonEmptyProb]

/-- Spatial derivative $\partial_x E_{\mathrm{eq}}(x) = -c_{\mathrm{eq}} e^{-c_{\mathrm{eq}} x}$
for `infPoissonEmptyProb`. -/
theorem hasDerivAt_infPoissonEmptyProb (c_eq x : ℝ) :
    HasDerivAt (infPoissonEmptyProb c_eq) (-c_eq * Real.exp (-c_eq * x)) x := by
  have heq : infPoissonEmptyProb c_eq = fun s : ℝ ↦ Real.exp (-c_eq * s) := rfl
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ -c_eq * t) (-c_eq) x := by
    simpa using (hasDerivAt_id x).const_mul (-c_eq)
  refine h1.exp.congr_deriv ?_
  ring

/-- **Equation (C.3)**: Improper integral $\int_x^\infty c_{\mathrm{eq}} e^{-c_{\mathrm{eq}} x'}\,
\mathrm{d}x' = e^{-c_{\mathrm{eq}} x}$ for $c_{\mathrm{eq}} > 0$. -/
theorem integral_Ioi_infPoissonLeftEmptyProb {c_eq : ℝ} (hc : 0 < c_eq) (x : ℝ) :
    (∫ x' in Set.Ioi x, c_eq * Real.exp (-c_eq * x')) = infPoissonEmptyProb c_eq x := by
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-c_eq * s)) (c_eq * Real.exp (-c_eq * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -c_eq * s) (-c_eq) t := by
      simpa using (hasDerivAt_id t).const_mul (-c_eq)
    refine h1.exp.neg.congr_deriv ?_
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ c_eq * Real.exp (-c_eq * t)) (Set.Ioi x) :=
    (exp_neg_integrableOn_Ioi x hc).const_mul c_eq
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-c_eq * s)) atTop (nhds 0) := by
    have hbot : Tendsto (fun s : ℝ ↦ -c_eq * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hbot).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, zero_sub, neg_neg,
    infPoissonEmptyProb_def]

/-- **Equation (3.6) / Appendix C**: Truncated Poissonian left-bounded empty-interval
probability density $P(0, x) = c_{\mathrm{eq}} e^{-c_{\mathrm{eq}} x} /
(1 - e^{-c_{\mathrm{eq}} N})$ on a finite ring of size $N$. -/
@[expose] noncomputable def truncPoissonLeftEmptyProb (c_eq N x : ℝ) : ℝ :=
  c_eq * Real.exp (-c_eq * x) / (1 - Real.exp (-c_eq * N))

/-- Definitional unfolding of `truncPoissonLeftEmptyProb`. -/
lemma truncPoissonLeftEmptyProb_def (c_eq N x : ℝ) :
    truncPoissonLeftEmptyProb c_eq N x =
      c_eq * Real.exp (-c_eq * x) / (1 - Real.exp (-c_eq * N)) := rfl

/-- **Equation (3.6) / Appendix C**: Truncated Poissonian empty-interval probability
$E(0, x) = (e^{-c_{\mathrm{eq}} x} - e^{-c_{\mathrm{eq}} N}) / (1 - e^{-c_{\mathrm{eq}} N})$ on
a finite ring of size $N$. -/
@[expose] noncomputable def truncPoissonEmptyProb (c_eq N x : ℝ) : ℝ :=
  (Real.exp (-c_eq * x) - Real.exp (-c_eq * N)) / (1 - Real.exp (-c_eq * N))

/-- Definitional unfolding of `truncPoissonEmptyProb`. -/
lemma truncPoissonEmptyProb_def (c_eq N x : ℝ) :
    truncPoissonEmptyProb c_eq N x =
      (Real.exp (-c_eq * x) - Real.exp (-c_eq * N)) / (1 - Real.exp (-c_eq * N)) := rfl

/-- Boundary value $E(0, 0) = 1$ for `truncPoissonEmptyProb` ($c_{\mathrm{eq}} > 0, N > 0$). -/
theorem truncPoissonEmptyProb_zero {c_eq N : ℝ} (hc : 0 < c_eq) (hN : 0 < N) :
    truncPoissonEmptyProb c_eq N 0 = 1 := by
  have hden : 1 - Real.exp (-(c_eq * N)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  simp [truncPoissonEmptyProb_def, div_self hden]

/-- Boundary value $E(0, N) = 0$ for `truncPoissonEmptyProb`. -/
@[simp]
theorem truncPoissonEmptyProb_length (c_eq N : ℝ) :
    truncPoissonEmptyProb c_eq N N = 0 := by
  simp [truncPoissonEmptyProb]

/-- Initial density value $P(0, 0) = c_{\mathrm{eq}} / (1 - e^{-c_{\mathrm{eq}} N})$ for
`truncPoissonLeftEmptyProb`. -/
theorem truncPoissonLeftEmptyProb_zero (c_eq N : ℝ) :
    truncPoissonLeftEmptyProb c_eq N 0 = c_eq / (1 - Real.exp (-c_eq * N)) := by
  simp [truncPoissonLeftEmptyProb]

/-- **Equation (C.5)**: Integrating `truncPoissonLeftEmptyProb` from $x$ to $N$ yields
`truncPoissonEmptyProb c_eq N x`. -/
theorem integral_truncPoissonLeftEmptyProb_eq_truncPoissonEmptyProb {c_eq N : ℝ} (hc : 0 < c_eq)
    (hN : 0 < N) (x : ℝ) :
    (∫ x' in x..N, truncPoissonLeftEmptyProb c_eq N x') = truncPoissonEmptyProb c_eq N x := by
  have hden : 1 - Real.exp (-c_eq * N) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hderiv : ∀ t ∈ [[x, N]],
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-c_eq * s) / (1 - Real.exp (-c_eq * N)))
        (truncPoissonLeftEmptyProb c_eq N t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -c_eq * s) (-c_eq) t := by
      simpa using (hasDerivAt_id t).const_mul (-c_eq)
    refine (h1.exp.neg.div_const (1 - Real.exp (-c_eq * N))).congr_deriv ?_
    simp only [truncPoissonLeftEmptyProb_def]
    ring
  have hcont : Continuous (truncPoissonLeftEmptyProb c_eq N) := by
    unfold truncPoissonLeftEmptyProb
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x N),
    truncPoissonEmptyProb_def]
  field_simp [hden]
  ring

/-- Normalization $\int_0^N P(0, x)\,\mathrm{d}x = 1$ for `truncPoissonLeftEmptyProb`
($c_{\mathrm{eq}} > 0, N > 0$). -/
theorem integral_truncPoissonLeftEmptyProb_zero_length {c_eq N : ℝ} (hc : 0 < c_eq) (hN : 0 < N) :
    (∫ x in (0 : ℝ)..N, truncPoissonLeftEmptyProb c_eq N x) = 1 := by
  rw [integral_truncPoissonLeftEmptyProb_eq_truncPoissonEmptyProb hc hN 0,
    truncPoissonEmptyProb_zero hc hN]

/-- **Equations (C.6)–(C.7)**: For $v \ne 0$ and $L > 0$, the stationary profile
$E_{\mathrm{eq}}(x) = \mathrm{truncPoissonEmptyProb}\,(v / 2)\,L\,x$ solves the reversible
coagulation–decoagulation stationary ODE $2 \partial_x^2 E_{\mathrm{eq}}(x) +
v \partial_x E_{\mathrm{eq}}(x) = 0$ with $E_{\mathrm{eq}}(0) = 1$ and $E_{\mathrm{eq}}(L) = 0$. -/
theorem reversibleStationaryODE_truncPoissonEmptyProb {v L : ℝ} (hv : v ≠ 0) (hL : 0 < L) :
    (∀ x : ℝ,
      2 * deriv (deriv (truncPoissonEmptyProb (v / 2) L)) x +
        v * deriv (truncPoissonEmptyProb (v / 2) L) x = 0) ∧
    truncPoissonEmptyProb (v / 2) L 0 = 1 ∧
    truncPoissonEmptyProb (v / 2) L L = 0 := by
  set d : ℝ := 1 - Real.exp (-(v / 2 * L))
  have hd : d ≠ 0 := by
    dsimp only [d]
    rw [sub_ne_zero, ne_comm, ← Real.exp_zero, Real.exp_injective.ne_iff]
    exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hv two_ne_zero) hL.ne')
  have hd1 : ∀ x : ℝ, HasDerivAt (truncPoissonEmptyProb (v / 2) L)
      (-(v / 2) * Real.exp (-(v / 2) * x) / d) x := by
    intro x
    have heq : truncPoissonEmptyProb (v / 2) L =
        fun s : ℝ ↦ (Real.exp (-(v / 2) * s) - Real.exp (-(v / 2) * L)) / d := by
      ext s
      simp [truncPoissonEmptyProb_def, d, neg_mul]
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ -(v / 2) * s) (-(v / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(v / 2))
    refine ((h1.exp.sub_const _).div_const d).congr_deriv ?_
    ring
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv (truncPoissonEmptyProb (v / 2) L))
      ((v / 2) ^ 2 * Real.exp (-(v / 2) * x) / d) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ ↦ -(v / 2) * s) (-(v / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(v / 2))
    refine (((h1.exp.const_mul (-(v / 2))).div_const d).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hd1 y).deriv)).congr_deriv ?_
    ring
  refine ⟨fun x ↦ ?_, ?_, truncPoissonEmptyProb_length (v / 2) L⟩
  · rw [(hd2 x).deriv, (hd1 x).deriv]
    field_simp [hd]
    ring
  · have hd' : 1 - Real.exp (-(v / 2) * L) ≠ 0 := by simpa [neg_mul] using hd
    simp only [truncPoissonEmptyProb_def, mul_zero, Real.exp_zero]
    exact div_self hd'

/-- **Appendix C (inversion $v = v(c_0, L)$)**: For every chain length $L > 0$ and initial
concentration $c_0 > 1 / L$, there exists a unique decoagulation rate $v > 0$ such that
$(v / 2) / (1 - e^{-v L / 2}) = c_0$. -/
theorem existsUnique_decoagRate_of_gt_inv_length {L c₀ : ℝ} (hL : 0 < L) (hc₀ : 1 / L < c₀) :
    ∃! v : ℝ, 0 < v ∧ (v / 2) / (1 - Real.exp (-v * L / 2)) = c₀ := by
  let φ : ℝ → ℝ := fun y ↦ y / (1 - Real.exp (-y))
  have hden_pos : ∀ y : ℝ, 0 < y → 0 < 1 - Real.exp (-y) := fun y hy ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
  have hφ_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt φ ((1 - Real.exp (-y) - y * Real.exp (-y)) / (1 - Real.exp (-y)) ^ 2) y := by
    intro y hy
    have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
    have hden_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp.const_sub 1
    refine (hnum.div hden_d (hden_pos y hy).ne').congr_deriv ?_
    ring
  have hφ_strict : StrictMonoOn φ (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro y hy
      exact (hφ_deriv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(hφ_deriv y hy).deriv]
      refine div_pos ?_ (sq_pos_of_pos (hden_pos y hy))
      have hexp : y + 1 < Real.exp y := Real.add_one_lt_exp hy.ne'
      have hmul : Real.exp y * (1 - Real.exp (-y) - y * Real.exp (-y)) =
          Real.exp y - 1 - y := by
        have h1 : Real.exp y * Real.exp (-y) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (-1 - y) * h1
      have hpos_prod : 0 < Real.exp y * (1 - Real.exp (-y) - y * Real.exp (-y)) := by linarith
      exact pos_of_mul_pos_right hpos_prod (Real.exp_pos y).le
  have hquad_bound : ∀ y : ℝ, 0 ≤ y → y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) := by
    let h : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - (t - t ^ 2 / 2)
    have hh_mono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
        (fun t _ ↦ (Differentiable.differentiableAt (by fun_prop)).differentiableWithinAt) ?_
      intro t _
      have hd : HasDerivAt h (Real.exp (-t) - (1 - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp.const_sub 1
        have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
          have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (hasDerivAt_id t).sub hsq
        exact h1.sub h2
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
    intro y hy
    have h0 : h 0 ≤ h y := hh_mono Set.self_mem_Ici hy hy
    simp only [h, neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0
    linarith
  set M : ℝ := c₀ * L
  have hM : 1 < M := (div_lt_iff₀ hL).mp hc₀
  set y₁ : ℝ := min 1 (2 * (1 - 1 / M))
  have hy₁_pos : 0 < y₁ := lt_min zero_lt_one (by
    have : 0 < 1 - 1 / M := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hM)).mpr hM)
    positivity)
  have hy₁_le_one : y₁ ≤ 1 := min_le_left _ _
  have hy₁_le_M : y₁ ≤ 2 * (1 - 1 / M) := min_le_right _ _
  have hφ_y₁ : φ y₁ ≤ M := by
    have h1 : 1 / M ≤ 1 - y₁ / 2 := by linarith
    have h2 : y₁ / M ≤ y₁ - y₁ ^ 2 / 2 := by
      have hmul : y₁ * (1 / M) ≤ y₁ * (1 - y₁ / 2) := mul_le_mul_of_nonneg_left h1 hy₁_pos.le
      have e1 : y₁ * (1 / M) = y₁ / M := by ring
      have e2 : y₁ * (1 - y₁ / 2) = y₁ - y₁ ^ 2 / 2 := by ring
      linarith
    have h3 : y₁ / M ≤ 1 - Real.exp (-y₁) := h2.trans (hquad_bound y₁ hy₁_pos.le)
    rw [div_le_iff₀ (hden_pos y₁ hy₁_pos)]
    have h4 : y₁ ≤ M * (1 - Real.exp (-y₁)) := by
      have := mul_le_mul_of_nonneg_left h3 (zero_lt_one.trans hM).le
      rwa [mul_div_cancel₀ _ (zero_lt_one.trans hM).ne'] at this
    linarith
  set y₂ : ℝ := M + 1
  have hy₂_pos : 0 < y₂ := by linarith
  have hφ_y₂ : M ≤ φ y₂ := by
    have hden_lt : 1 - Real.exp (-y₂) < 1 := sub_lt_self 1 (Real.exp_pos _)
    have h1 : y₂ ≤ φ y₂ := by
      rw [le_div_iff₀ (hden_pos y₂ hy₂_pos)]
      nlinarith
    linarith
  have hy₁_le_y₂ : y₁ ≤ y₂ := by linarith
  have hcont_Icc : ContinuousOn φ (Set.Icc y₁ y₂) := fun y hy ↦
    (hφ_deriv y (hy₁_pos.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy₁_le_y₂ hcont_Icc ⟨hφ_y₁, hφ_y₂⟩
  have hy_pos : 0 < y := hy₁_pos.trans_le hy_mem.1
  refine ⟨2 * y / L, ⟨by positivity, ?_⟩, ?_⟩
  · have harg : -(2 * y / L) * L / 2 = -y := by field_simp [hL.ne']
    rw [harg]
    have hφy : y / (1 - Real.exp (-y)) = c₀ * L := hy_eq
    calc (2 * y / L / 2) / (1 - Real.exp (-y))
        = (y / (1 - Real.exp (-y))) / L := by field_simp [hL.ne']
      _ = (c₀ * L) / L := by rw [hφy]
      _ = c₀ := mul_div_cancel_right₀ c₀ hL.ne'
  · rintro v' ⟨hv', hv'_eq⟩
    have hv'y : v' * L / 2 ∈ Set.Ioi (0 : ℝ) := mul_pos (mul_pos hv' hL) (by norm_num)
    have hy_mem_Ioi : y ∈ Set.Ioi (0 : ℝ) := hy_pos
    have heq_φ : φ (v' * L / 2) = φ y := by
      dsimp only [φ] at hy_eq ⊢
      rw [hy_eq]
      have h1 : (v' * L / 2) / (1 - Real.exp (-(v' * L / 2))) =
          ((v' / 2) / (1 - Real.exp (-v' * L / 2))) * L := by field_simp [hL.ne']
      rw [h1, hv'_eq]
    have hsame : v' * L / 2 = y := hφ_strict.injOn hv'y hy_mem_Ioi heq_φ
    field_simp [hL.ne'] at hsame ⊢
    linarith

end TruncatedPoisson

/-! ### 4. Hole-Statistics Initial Condition, $\vartheta_4$ Concentration, and Long-Time Decay -/

section HoleStatisticsAndScaling

/-- **Equation (3.7) / Equation (C.8)**: Hole-statistics initial empty-interval probability
$E(0, x) = (1 - x / N)^{c_0 N}$, agreeing with $\exp(c_0 N \ln(1 - x / N))$ for $x < N$
and satisfying $E(0, N) = 0$ for $c_0 > 0, N > 0$. -/
@[expose] noncomputable def holeStatEmptyProb (c₀ N x : ℝ) : ℝ :=
  (1 - x / N) ^ (c₀ * N)

/-- Definitional unfolding of `holeStatEmptyProb`. -/
lemma holeStatEmptyProb_def (c₀ N x : ℝ) :
    holeStatEmptyProb c₀ N x = (1 - x / N) ^ (c₀ * N) := rfl

/-- **Equation (3.7) / Equation (C.8)**: Hole-statistics initial left-bounded empty-interval
probability density $P(0, x) = c_0 (1 - x / N)^{c_0 N - 1}$. -/
@[expose] noncomputable def holeStatLeftEmptyProb (c₀ N x : ℝ) : ℝ :=
  c₀ * (1 - x / N) ^ (c₀ * N - 1)

/-- Definitional unfolding of `holeStatLeftEmptyProb`. -/
lemma holeStatLeftEmptyProb_def (c₀ N x : ℝ) :
    holeStatLeftEmptyProb c₀ N x = c₀ * (1 - x / N) ^ (c₀ * N - 1) := rfl

/-- **Equation (3.7) / Equation (C.8)**: On $x < N$ ($N > 0$), `holeStatEmptyProb` agrees with
$\exp(c_0 N \ln(1 - x / N))$. -/
theorem holeStatEmptyProb_eq_exp {c₀ N x : ℝ} (hN : 0 < N) (hx : x < N) :
    holeStatEmptyProb c₀ N x = Real.exp (c₀ * N * Real.log (1 - x / N)) := by
  have hpos : 0 < 1 - x / N := sub_pos.mpr ((div_lt_one hN).mpr hx)
  rw [holeStatEmptyProb_def, Real.rpow_def_of_pos hpos, mul_comm (Real.log _)]

/-- Boundary value $E(0, 0) = 1$ for `holeStatEmptyProb`. -/
@[simp]
theorem holeStatEmptyProb_zero (c₀ N : ℝ) :
    holeStatEmptyProb c₀ N 0 = 1 := by
  simp [holeStatEmptyProb_def]

/-- Boundary value $E(0, N) = 0$ for `holeStatEmptyProb` ($c_0 > 0, N > 0$). -/
theorem holeStatEmptyProb_length {c₀ N : ℝ} (hc₀ : 0 < c₀) (hN : 0 < N) :
    holeStatEmptyProb c₀ N N = 0 := by
  simp [holeStatEmptyProb_def, div_self hN.ne', Real.zero_rpow (mul_pos hc₀ hN).ne']

/-- Initial density value $P(0, 0) = c_0$ for `holeStatLeftEmptyProb`. -/
@[simp]
theorem holeStatLeftEmptyProb_zero (c₀ N : ℝ) :
    holeStatLeftEmptyProb c₀ N 0 = c₀ := by
  simp [holeStatLeftEmptyProb_def]

/-- **Equation (C.8)**: Spatial derivative $-\partial_x E(0, x) = P(0, x)$ for the hole-statistics
initial distribution ($N > 0, x < N$). -/
theorem hasDerivAt_holeStatEmptyProb (c₀ : ℝ) {N x : ℝ} (hN : 0 < N) (hx : x < N) :
    HasDerivAt (holeStatEmptyProb c₀ N) (-holeStatLeftEmptyProb c₀ N x) x := by
  have hpos : 0 < 1 - x / N := sub_pos.mpr ((div_lt_one hN).mpr hx)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t / N) (-1 / N) x :=
    (((hasDerivAt_id x).div_const N).const_sub 1).congr_deriv (by ring)
  refine (h1.rpow_const (Or.inl hpos.ne')).congr_deriv ?_
  simp only [holeStatLeftEmptyProb_def]
  field_simp [hN.ne']

/-- Integrating `holeStatLeftEmptyProb` from $x$ to $N$ ($x \le N, c_0 > 0, N > 0$) yields
`holeStatEmptyProb c₀ N x`. -/
theorem integral_holeStatLeftEmptyProb_eq_holeStatEmptyProb {c₀ N : ℝ} (hc₀ : 0 < c₀) (hN : 0 < N)
    {x : ℝ} (_hx : x ≤ N) :
    (∫ x' in x..N, holeStatLeftEmptyProb c₀ N x') = holeStatEmptyProb c₀ N x := by
  simp only [holeStatLeftEmptyProb_def, intervalIntegral.integral_const_mul]
  have ha : (-1 / N) ≠ 0 := div_ne_zero (by norm_num) hN.ne'
  have hsub := intervalIntegral.integral_comp_mul_add
    (fun u : ℝ ↦ u ^ (c₀ * N - 1)) ha (1 : ℝ) (a := x) (b := N)
  have heq : (fun x' : ℝ ↦ ((-1 / N) * x' + 1) ^ (c₀ * N - 1)) =
      fun x' : ℝ ↦ (1 - x' / N) ^ (c₀ * N - 1) := by
    ext x'; congr 1; ring
  rw [heq] at hsub
  have hstart : -1 / N * x + 1 = 1 - x / N := by ring
  have hend : -1 / N * N + 1 = 0 := by field_simp [hN.ne']; ring
  rw [hstart, hend] at hsub
  have hr : -1 < c₀ * N - 1 := by linarith [mul_pos hc₀ hN]
  rw [hsub, integral_rpow (Or.inl hr)]
  have hexp : c₀ * N - 1 + 1 = c₀ * N := by ring
  have hcn : c₀ * N ≠ 0 := (mul_pos hc₀ hN).ne'
  rw [hexp, Real.zero_rpow hcn, zero_sub, holeStatEmptyProb_def]
  simp only [smul_eq_mul]
  field_simp [hN.ne', hcn]

/-- Normalization $\int_0^N P(0, x)\,\mathrm{d}x = 1$ for `holeStatLeftEmptyProb`
($c_0 > 0, N > 0$). -/
theorem integral_holeStatLeftEmptyProb_zero_length {c₀ N : ℝ} (hc₀ : 0 < c₀) (hN : 0 < N) :
    (∫ x in (0 : ℝ)..N, holeStatLeftEmptyProb c₀ N x) = 1 := by
  rw [integral_holeStatLeftEmptyProb_eq_holeStatEmptyProb hc₀ hN hN.le,
    holeStatEmptyProb_zero]

/-- **Equation (3.8)**: Under the hole-statistics initial distribution ($c_0 > 0, N > 0$), the
concentration integral reduces via $w = 1 - u$ to the Jacobi $\vartheta_4$ integral
$c_0 \int_0^1 w^{c_0 N - 1} \vartheta_4(\frac{\pi}{2} w, e^{-2\pi^2 t / N^2})\,\mathrm{d}w$. -/
theorem coagulationConcentration_holeStat_eq_jacobiThetaFour (c₀ : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    (∫ u in (0 : ℝ)..(1 : ℝ),
        holeStatLeftEmptyProb c₀ N (N * u) *
          jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) =
      c₀ * ∫ w in (0 : ℝ)..(1 : ℝ),
        w ^ (c₀ * N - 1) *
          jacobiThetaFour (Real.pi / 2 * w) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) := by
  have hrewrite : (∫ u in (0 : ℝ)..(1 : ℝ),
      holeStatLeftEmptyProb c₀ N (N * u) *
        jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2))) =
      c₀ * ∫ u in (0 : ℝ)..(1 : ℝ),
        (1 - u) ^ (c₀ * N - 1) *
          jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [holeStatLeftEmptyProb_def, mul_div_cancel_left₀ u hN.ne']
    ring
  rw [hrewrite]
  congr 1
  let q : ℝ := Real.exp (-2 * Real.pi ^ 2 * t / N ^ 2)
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (1 - u) ^ (c₀ * N - 1) * jacobiThetaThree (Real.pi / 2 * u) q) (1 : ℝ)
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun w _ ↦ ?_
  rw [sub_sub_cancel, jacobiThetaThree_half_pi_mul_one_sub w q]

/-- **Section 3 (modular scaling identity)**: Applying Jacobi's imaginary transformation to
the zero-initial-empty-interval concentration yields
$c(t) = (2\pi t)^{-1/2} \vartheta_3(0, e^{-N^2 / (2 t)})$ for all $N > 0$ and $t > 0$. -/
theorem coagulationConcentration_zero_init_modular {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    coagulationConcentration N (fun _ ↦ 0) t =
      (1 / Real.sqrt (2 * Real.pi * t)) * jacobiThetaThree 0 (Real.exp (-N ^ 2 / (2 * t))) := by
  rw [coagulationConcentration_zero_init]
  let X : ℝ := 2 * Real.pi * t / N ^ 2
  have hX : 0 < X := div_pos (by positivity) (sq_pos_of_pos hN)
  have hinvX : 0 < 1 / X := one_div_pos.mpr hX
  have heq1 : -2 * Real.pi ^ 2 * t / N ^ 2 = -Real.pi * X := by dsimp only [X]; ring
  have heq2 : -N ^ 2 / (2 * t) = -Real.pi * (1 / X) := by
    dsimp only [X]
    field_simp [hN.ne', ht.ne', Real.pi_ne_zero]
  rw [heq1, heq2, jacobiThetaThree_zero_exp_neg_pi_mul hX,
    jacobiThetaThree_zero_exp_neg_pi_mul hinvX]
  have hmod := Real.jacobiTheta₃_inv hX
  have htheta : Real.jacobiTheta₃ X = (1 / Real.sqrt X) * Real.jacobiTheta₃ (1 / X) := by
    rw [hmod, ← mul_assoc, one_div_mul_cancel (Real.sqrt_pos.mpr hX).ne', one_mul]
  rw [htheta]
  have hpref : (1 / N) * (1 / Real.sqrt X) = 1 / Real.sqrt (2 * Real.pi * t) := by
    dsimp only [X]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN.le]
    field_simp [hN.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * t)).ne']
  rw [← mul_assoc, hpref]

/-- **Section 3 (long-time / infinite-volume decay)**: For fixed $t > 0$, as $N \to \infty$
the zero-initial-empty-interval concentration converges to $(2\pi t)^{-1/2}$. -/
theorem tendsto_coagulationConcentration_zero_init_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℝ ↦ coagulationConcentration N (fun _ ↦ 0) t) atTop
      (nhds (1 / Real.sqrt (2 * Real.pi * t))) := by
  have hc : 0 < 1 / (2 * Real.pi * t) := one_div_pos.mpr (by positivity)
  obtain ⟨C, hC_pos, hC⟩ := Real.exists_riemannPsi_le_mul_exp hc
  have hev : (fun N : ℝ ↦ coagulationConcentration N (fun _ ↦ 0) t) =ᶠ[atTop]
      fun N : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * t)) *
        (1 + 2 * Real.riemannPsi (N ^ 2 / (2 * Real.pi * t))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [coagulationConcentration_zero_init_modular hN ht]
    have hY : 0 < N ^ 2 / (2 * Real.pi * t) := div_pos (sq_pos_of_pos hN) (by positivity)
    have heq : -N ^ 2 / (2 * t) = -Real.pi * (N ^ 2 / (2 * Real.pi * t)) := by
      field_simp [ht.ne', Real.pi_ne_zero]
    rw [heq, jacobiThetaThree_zero_exp_neg_pi_mul hY,
      Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hY]
  rw [tendsto_congr' hev]
  have htend_Y : Tendsto (fun N : ℝ ↦ N ^ 2 / (2 * Real.pi * t)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have htend_exp : Tendsto (fun N : ℝ ↦ C * Real.exp (-Real.pi * (N ^ 2 / (2 * Real.pi * t))))
      atTop (nhds 0) := by
    have hbot : Tendsto (fun N : ℝ ↦ -Real.pi * (N ^ 2 / (2 * Real.pi * t))) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) htend_Y
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul C
  have htend_psi : Tendsto (fun N : ℝ ↦ Real.riemannPsi (N ^ 2 / (2 * Real.pi * t)))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
      (Eventually.of_forall fun N ↦ Real.riemannPsi_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN1
    refine hC _ ?_
    have hsq : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hsq (by positivity)
  simpa using ((htend_psi.const_mul 2).const_add 1).const_mul
    (1 / Real.sqrt (2 * Real.pi * t))

end HoleStatisticsAndScaling

end Papers.arxiv_2606_16848
