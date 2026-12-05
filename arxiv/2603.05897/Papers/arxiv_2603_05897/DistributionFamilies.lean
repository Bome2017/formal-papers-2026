module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.TransferFunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Distributional Families and Transfer Index Calculations

Formalization under standard Lean axioms of the one-dimensional exponential family, the
one-dimensional Pareto family, and the $d$-dimensional symmetric product Pareto family from
Section 3.3 and Appendix B of Petr Zamolodtchikov's preprint *A Minimax Theory of Nonparametric
Regression Under Covariate Shift* (`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».expDensity`, `Papers.«arxiv-2603.05897».expMeasure`,
  `Papers.«arxiv-2603.05897».isProbabilityMeasure_expMeasure`,
  `Papers.«arxiv-2603.05897».hasLebesgueDensity_expMeasure`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_expMeasure_two_mul`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_expMeasure_of_le_of_one_le`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_expMeasure_of_one_le`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_expMeasure_pair_two_mul`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_expMeasure_pair_of_one_le_max`,
  `Papers.«arxiv-2603.05897».not_inLocalMassClass_expMeasure_of_exp_lt_two`,
  `Papers.«arxiv-2603.05897».not_inLocalMassClass_expMeasure_half`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_expMeasure`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_expMeasure_self`: 1D exponential family.
* `Papers.«arxiv-2603.05897».paretoDensity`, `Papers.«arxiv-2603.05897».paretoMeasure`,
  `Papers.«arxiv-2603.05897».isProbabilityMeasure_paretoMeasure`,
  `Papers.«arxiv-2603.05897».hasLebesgueDensity_paretoMeasure`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_paretoMeasure`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_paretoMeasure_pair`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_paretoMeasure`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_paretoMeasure_self`: 1D Pareto family.
* `Papers.«arxiv-2603.05897».symProdParetoDensity`,
  `Papers.«arxiv-2603.05897».symProdParetoMeasure`,
  `Papers.«arxiv-2603.05897».isProbabilityMeasure_symProdParetoMeasure`,
  `Papers.«arxiv-2603.05897».hasLebesgueDensity_symProdParetoMeasure`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_symProdParetoMeasure`,
  `Papers.«arxiv-2603.05897».symProdParetoDensity_le_of_le_abs`,
  `Papers.«arxiv-2603.05897».le_symProdParetoDensity_of_abs_le`,
  `Papers.«arxiv-2603.05897».symProdParetoDensity_closedBall_bounds`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_symProdParetoMeasure`,
  `Papers.«arxiv-2603.05897».exists_symProdPareto_inLocalMassClass_and_boundedIndicesClass`:
  $d$-dimensional symmetric product Pareto family.

## Source correspondence

From `main.tex`: Section 3.3 (`\label{ex.pareto}`,
`\label{ex.exponential}`) and Appendix B (`\label{lem.example.exponential}`,
`\label{lem.pareto}`).

## Source notes

* `\label{ex.pareto}` / `\label{lem.pareto}`: joint regularity uses $\alpha_P \wedge \alpha_Q$
  instead of $\alpha_P \vee \alpha_Q$; formalized with $\max \alpha_P \alpha_Q$.
* `\label{ex.exponential}` / `\label{lem.example.exponential}`: for $0 < \lambda$ with
  $e^\lambda < 2$ (e.g., $\lambda = 1/2$), $\mathcal{P}(\lambda, e^\lambda)$ is empty in
  dimension $1$; formalized with $\theta = 2 e^\lambda$ ($\lambda > 0$), $\theta = e^\lambda$
  ($1 \le \lambda$), and `not_inLocalMassClass_expMeasure_half`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2603_05897

private lemma rpow_inv_rpow {x y : ℝ} (hx : 0 ≤ x) : (x⁻¹) ^ y = x ^ (-y) := by
  rw [Real.inv_rpow hx, ← Real.rpow_neg hx]

/-! ### 1. One-dimensional exponential family -/

section ExponentialFamily

/-- Density of `Exp(λ)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def expDensity (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then lam * Real.exp (-lam * x 0) else 0

/-- Definitional unfolding of `expDensity`. -/
lemma expDensity_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    expDensity lam x = if 0 ≤ x 0 then lam * Real.exp (-lam * x 0) else 0 := rfl

/-- Exponential distribution `Exp(λ)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def expMeasure (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (expDensity lam x))

/-- Definitional unfolding of `expMeasure`. -/
lemma expMeasure_def (lam : ℝ) :
    expMeasure lam = volume.withDensity (fun x ↦ ENNReal.ofReal (expDensity lam x)) := rfl

/-- `expMeasure lam` is a probability measure for `lam > 0`. -/
theorem isProbabilityMeasure_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (expMeasure lam) := by
  refine isProbabilityMeasure_coord0_Ioi (c := 0) (fun t ↦ lam * Real.exp (-lam * t))
    (by simp only [expMeasure_def, expDensity_def]) (fun t _ ↦ by positivity)
    ((exp_neg_integrableOn_Ioi 0 hlam).const_mul lam) ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]; simp [hlam.ne']

/-- `expMeasure lam` has a Lebesgue density for `lam > 0`. -/
theorem hasLebesgueDensity_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    HasLebesgueDensity 1 (expMeasure lam) :=
  ⟨isProbabilityMeasure_expMeasure hlam, withDensity_absolutelyContinuous _ _⟩

private lemma support_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    (expMeasure lam).support = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by
  rw [expMeasure_def]; simp only [expDensity_def]
  refine support_coord0_Ici (c := 0)
    (fun t ↦ if 0 ≤ t then lam * Real.exp (-lam * t) else 0)
    (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge) (fun a b ha _ ↦ ?_)
  refine ⟨lam * Real.exp (-lam * b), by positivity, fun t ht ↦ ?_⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans ht.1) h]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hlam.le

private lemma expMeasure_closedBall_real {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 ≤ x 0) {r : ℝ} (hr : 0 < r) :
    (expMeasure lam).real (Metric.closedBall x r) =
      Real.exp (-lam * max 0 (x 0 - r)) - Real.exp (-lam * (x 0 + r)) := by
  rw [expMeasure_def]; simp only [expDensity_def]
  rw [measureReal_closedBall_coord0_Ici (g := fun t ↦ lam * Real.exp (-lam * t))
    (fun t _ ↦ by positivity) x hx hr (by fun_prop)]
  let a : ℝ := max 0 (x 0 - r); let b : ℝ := x 0 + r
  have hab : a ≤ b := max_le (by linarith) (by linarith)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ -Real.exp (-lam * u)) (lam * Real.exp (-lam * t)) t := fun t _ ↦
    (((hasDerivAt_id t).const_mul (-lam)).exp).neg.congr_deriv (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]; ring

private lemma two_mul_lt_exp_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    2 * u < Real.exp u - Real.exp (-u) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (Real.exp t + Real.exp (-t) - 2) (interior (Set.Ici 0)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      exact (((Real.hasDerivAt_exp t).sub h1).sub
        ((hasDerivAt_id t).const_mul 2)).hasDerivWithinAt.congr_deriv (by ring)
  have hpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < Real.exp t + Real.exp (-t) - 2 := fun t ht ↦ by
    rw [interior_Ici] at ht
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul : Real.exp (-t) * (Real.exp t - 1) ^ 2 = Real.exp t + Real.exp (-t) - 2 := by
      calc Real.exp (-t) * (Real.exp t - 1) ^ 2
          = (Real.exp (-t) * Real.exp t) * Real.exp t - 2 * (Real.exp (-t) * Real.exp t) +
              Real.exp (-t) := by ring
        _ = Real.exp t + Real.exp (-t) - 2 := by rw [hexp]; ring
    rw [← hmul]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
  have hlt := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (by fun_prop) hf_deriv hpos
    Set.self_mem_Ici (Set.mem_Ici.mpr hu.le) hu
  simp only [f, neg_zero, Real.exp_zero, sub_self, mul_zero] at hlt; linarith

private lemma exp_sub_exp_neg_div_monoOn :
    MonotoneOn (fun u : ℝ ↦ (Real.exp u - Real.exp (-u)) / u) (Set.Ioi 0) := by
  let h : ℝ → ℝ := fun u ↦ u * (Real.exp u + Real.exp (-u)) - (Real.exp u - Real.exp (-u))
  have hh_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt h (t * (Real.exp t - Real.exp (-t))) (interior (Set.Ici 0)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      exact (((hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add h1)).sub
        ((Real.hasDerivAt_exp t).sub h1)).hasDerivWithinAt.congr_deriv
        (by dsimp only [Pi.add_apply, id_eq]; ring)
  have hh_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hh_deriv
    fun t ht ↦ by
      rw [interior_Ici] at ht; have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      exact mul_nonneg ht0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  let g : ℝ → ℝ := fun u ↦ (Real.exp u - Real.exp (-u)) / u
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun u hu ↦ (Set.mem_Ioi.mp hu).ne'
  have hg_deriv : ∀ t ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt g (h t / t ^ 2) (interior (Set.Ioi 0)) t := fun t ht ↦ by
    rw [interior_Ioi] at ht; have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact (((Real.hasDerivAt_exp t).sub h1).div
      (hasDerivAt_id t) ht_ne).hasDerivWithinAt.congr_deriv
      (by dsimp only [h]; simp only [Pi.sub_apply, id_eq]; field_simp [ht_ne]; ring)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hg_cont hg_deriv fun t ht ↦ by
    rw [interior_Ioi] at ht; have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hm := hh_mono Set.self_mem_Ici (Set.mem_Ici.mpr ht0) ht0
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0] at hm; exact div_nonneg hm (sq_nonneg t)

private lemma inLocalMassClass_expMeasure_aux {lam0 lam θ : ℝ} (hlam0 : 0 < lam0)
    (hle : lam0 ≤ lam) (hθ_pos : 0 < θ) (hexp_le : Real.exp lam0 ≤ θ)
    (hupper : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (Real.exp (lam0 * r) - Real.exp (-lam0 * r)) / (lam0 * r) ≤ θ) :
    InLocalMassClass lam θ (expMeasure lam0) := by
  have hlam : 0 < lam := hlam0.trans_le hle
  refine ⟨isProbabilityMeasure_expMeasure hlam0, hlam, hθ_pos, expDensity lam0, ?_, ?_, rfl,
    fun x hx ↦ ?_, fun x hx r hr ↦ ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
      (measurable_const.mul (coord0Equiv.measurable.const_mul (-lam0)).exp) measurable_const
  · intro x; rw [expDensity_def]; split_ifs with hx0
    · refine ⟨by positivity, ?_⟩
      calc lam0 * Real.exp (-lam0 * x 0)
          ≤ lam0 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hlam0.le
        _ ≤ lam := by linarith
    · exact ⟨le_rfl, hlam.le⟩
  · rw [support_expMeasure hlam0] at hx; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  · rw [support_expMeasure hlam0] at hx; have hx0 : 0 ≤ x 0 := hx
    rw [pow_one, expMeasure_closedBall_real hlam0 hx0 hr.1, expDensity_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    constructor
    · have h1 : Real.exp (-lam0 * x 0) ≤ Real.exp (-lam0 * max 0 (x 0 - r)) :=
        Real.exp_le_exp.mpr (by nlinarith [max_le hx0 (sub_le_self (x 0) hr.1.le)])
      have h2 : lam0 * r * Real.exp (-lam0 * r) ≤ 1 - Real.exp (-lam0 * r) := by
        have hmul : (lam0 * r + 1) * Real.exp (-lam0 * r) ≤ 1 :=
          calc (lam0 * r + 1) * Real.exp (-lam0 * r)
              ≤ Real.exp (lam0 * r) * Real.exp (-lam0 * r) :=
                mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, show lam0 * r + -lam0 * r = 0 by ring, Real.exp_zero]
        linarith
      have h3 : θ⁻¹ ≤ Real.exp (-lam0 * r) := by
        rw [show -lam0 * r = -(lam0 * r) by ring, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr (by nlinarith [hr.2])).trans hexp_le)
      calc θ⁻¹ * (lam0 * Real.exp (-lam0 * x 0)) * r
          ≤ Real.exp (-lam0 * r) * (lam0 * Real.exp (-lam0 * x 0)) * r := by gcongr; exact hr.1.le
        _ = Real.exp (-lam0 * x 0) * (lam0 * r * Real.exp (-lam0 * r)) := by ring
        _ ≤ Real.exp (-lam0 * x 0) * (1 - Real.exp (-lam0 * r)) := by gcongr
        _ = Real.exp (-lam0 * x 0) - Real.exp (-lam0 * (x 0 + r)) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-lam0 * max 0 (x 0 - r)) - Real.exp (-lam0 * (x 0 + r)) := by linarith
    · have h1 : Real.exp (-lam0 * max 0 (x 0 - r)) ≤ Real.exp (-lam0 * (x 0 - r)) :=
        Real.exp_le_exp.mpr (by nlinarith [le_max_right 0 (x 0 - r)])
      have h2 : Real.exp (-lam0 * (x 0 - r)) - Real.exp (-lam0 * (x 0 + r)) =
          (lam0 * Real.exp (-lam0 * x 0)) * r *
            ((Real.exp (lam0 * r) - Real.exp (-lam0 * r)) / (lam0 * r)) := by
        rw [show -lam0 * (x 0 - r) = -lam0 * x 0 + lam0 * r by ring,
          show -lam0 * (x 0 + r) = -lam0 * x 0 + (-lam0 * r) by ring, Real.exp_add, Real.exp_add]
        field_simp [hlam0.ne', hr.1.ne']
      calc Real.exp (-lam0 * max 0 (x 0 - r)) - Real.exp (-lam0 * (x 0 + r))
          ≤ Real.exp (-lam0 * (x 0 - r)) - Real.exp (-lam0 * (x 0 + r)) := by linarith
        _ = (lam0 * Real.exp (-lam0 * x 0)) * r *
              ((Real.exp (lam0 * r) - Real.exp (-lam0 * r)) / (lam0 * r)) := h2
        _ ≤ (lam0 * Real.exp (-lam0 * x 0)) * r * θ := mul_le_mul_of_nonneg_left (hupper r hr)
            (mul_nonneg (mul_nonneg hlam0.le (Real.exp_pos _).le) hr.1.le)
        _ = θ * (lam0 * Real.exp (-lam0 * x 0)) * r := by ring

/-- For all `λ > 0`, `expMeasure λ ∈ InLocalMassClass λ (2 * Real.exp λ)`. -/
theorem inLocalMassClass_expMeasure_two_mul {lam : ℝ} (hlam : 0 < lam) :
    InLocalMassClass lam (2 * Real.exp lam) (expMeasure lam) := by
  refine inLocalMassClass_expMeasure_aux hlam le_rfl (by positivity)
    (by linarith [Real.exp_pos lam]) fun r hr ↦ ?_
  have h1 : 1 - Real.exp (-(2 * (lam * r))) ≤ 2 * (lam * r) := by
    linarith [Real.add_one_le_exp (-(2 * (lam * r)))]
  have heq : Real.exp (lam * r) - Real.exp (-lam * r) =
      Real.exp (lam * r) * (1 - Real.exp (-(2 * (lam * r)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [div_le_iff₀ (mul_pos hlam hr.1), heq]
  calc Real.exp (lam * r) * (1 - Real.exp (-(2 * (lam * r))))
      ≤ Real.exp (lam * r) * (2 * (lam * r)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp lam * (2 * (lam * r)) := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hr.2]))
        (mul_nonneg zero_le_two (mul_nonneg hlam.le hr.1.le))
    _ = 2 * Real.exp lam * (lam * r) := by ring

/-- When `1 ≤ λ` and `0 < λ₀ ≤ λ`, `expMeasure λ₀ ∈ InLocalMassClass λ (Real.exp λ)`. -/
theorem inLocalMassClass_expMeasure_of_le_of_one_le {lam0 lam : ℝ} (hlam0 : 0 < lam0)
    (hle : lam0 ≤ lam) (h1 : 1 ≤ lam) :
    InLocalMassClass lam (Real.exp lam) (expMeasure lam0) := by
  refine inLocalMassClass_expMeasure_aux hlam0 hle (Real.exp_pos lam)
    (Real.exp_le_exp.mpr hle) fun r hr ↦ ?_
  have hmono := exp_sub_exp_neg_div_monoOn (mul_pos hlam0 hr.1) (show 0 < lam by linarith)
    (by nlinarith [hr.2])
  have hbound : (Real.exp lam - Real.exp (-lam)) / lam ≤ Real.exp lam := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-lam), Real.exp_pos lam]
  simpa [neg_mul] using hmono.trans hbound

/-- For `1 ≤ λ`, `expMeasure λ ∈ InLocalMassClass λ (Real.exp λ)`. -/
theorem inLocalMassClass_expMeasure_of_one_le {lam : ℝ} (hlam : 1 ≤ lam) :
    InLocalMassClass lam (Real.exp lam) (expMeasure lam) :=
  inLocalMassClass_expMeasure_of_le_of_one_le (by linarith) le_rfl hlam

/-- Joint membership of `(expMeasure λP, expMeasure λQ)` in
`InLocalMassClass (max λP λQ) (2 * Real.exp (max λP λQ))`. -/
theorem inLocalMassClass_expMeasure_pair_two_mul {lamP lamQ : ℝ} (hP : 0 < lamP)
    (hQ : 0 < lamQ) :
    InLocalMassClass (max lamP lamQ) (2 * Real.exp (max lamP lamQ)) (expMeasure lamP) ∧
      InLocalMassClass (max lamP lamQ) (2 * Real.exp (max lamP lamQ)) (expMeasure lamQ) :=
  ⟨(inLocalMassClass_expMeasure_two_mul hP).mono (le_max_left _ _)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_left _ _)) zero_le_two),
    (inLocalMassClass_expMeasure_two_mul hQ).mono (le_max_right _ _)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right _ _)) zero_le_two)⟩

/-- Joint membership of `(expMeasure λP, expMeasure λQ)` in
`InLocalMassClass (max λP λQ) (Real.exp (max λP λQ))` when `1 ≤ max λP λQ`. -/
theorem inLocalMassClass_expMeasure_pair_of_one_le_max {lamP lamQ : ℝ} (hP : 0 < lamP)
    (hQ : 0 < lamQ) (hmax : 1 ≤ max lamP lamQ) :
    InLocalMassClass (max lamP lamQ) (Real.exp (max lamP lamQ)) (expMeasure lamP) ∧
      InLocalMassClass (max lamP lamQ) (Real.exp (max lamP lamQ)) (expMeasure lamQ) :=
  ⟨inLocalMassClass_expMeasure_of_le_of_one_le hP (le_max_left _ _) hmax,
    inLocalMassClass_expMeasure_of_le_of_one_le hQ (le_max_right _ _) hmax⟩

/-- Counterexample: `expMeasure λ ∉ InLocalMassClass λ (Real.exp λ)` when `Real.exp λ < 2`. -/
theorem not_inLocalMassClass_expMeasure_of_exp_lt_two {lam : ℝ} (hlam : 0 < lam)
    (hlt : Real.exp lam < 2) : ¬ InLocalMassClass lam (Real.exp lam) (expMeasure lam) := by
  intro hP
  have he_meas : Measurable (expDensity lam) :=
    Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
      (measurable_const.mul (coord0Equiv.measurable.const_mul (-lam)).exp) measurable_const
  have hae : (fun x ↦ ENNReal.ofReal (localDensity hP x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (expDensity lam x) := by
    have h1 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp (measurable_localDensity hP)).aemeasurable
    have h2 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp he_meas).aemeasurable
    dsimp only [Function.comp_def] at h1 h2
    rw [← withDensity_localDensity hP] at h1; rw [← expMeasure_def] at h2; exact h1.symm.trans h2
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (1 : ℝ) 2}
  have hS_vol : volume S = 1 := by
    change volume (coord0Equiv ⁻¹' Set.Ioo (1 : ℝ) 2) = 1
    rw [volume_preserving_coord0Equiv.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo]; norm_num
  have hex : ∃ x ∈ S, ENNReal.ofReal (localDensity hP x) = ENNReal.ofReal (expDensity lam x) := by
    by_contra hno; push Not at hno
    exact absurd (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae))
      (by rw [hS_vol]; norm_num)
  rcases hex with ⟨x, hxS, hxe⟩; have hx0_gt : 1 < x 0 := hxS.1
  have hx_supp : x ∈ (expMeasure lam).support := by
    rw [support_expMeasure hlam]; exact (zero_lt_one.trans hx0_gt).le
  have hexp_pos : 0 < expDensity lam x := by
    rw [expDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd (zero_lt_one.trans hx0_gt).le h]
    positivity
  have hpx_eq : localDensity hP x = expDensity lam x :=
    (ENNReal.ofReal_eq_ofReal_iff (localDensity_nonneg hP x) hexp_pos.le).mp hxe
  have hball := localMass_upper hP hx_supp (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [pow_one, expMeasure_closedBall_real hlam (zero_lt_one.trans hx0_gt).le (by norm_num),
    max_eq_right (by linarith)] at hball
  have hfac : Real.exp (-lam * (x 0 - 1 / 2)) - Real.exp (-lam * (x 0 + 1 / 2)) =
      (expDensity lam x / lam) * (Real.exp (lam * (1 / 2)) - Real.exp (-(lam * (1 / 2)))) := by
    rw [expDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd (zero_lt_one.trans hx0_gt).le h,
      show -lam * (x 0 - 1 / 2) = -lam * x 0 + lam * (1 / 2) by ring,
      show -lam * (x 0 + 1 / 2) = -lam * x 0 + (-(lam * (1 / 2))) by ring,
      Real.exp_add, Real.exp_add]; field_simp [hlam.ne']
  have hgt_two := two_mul_lt_exp_sub_exp_neg (mul_pos hlam (by norm_num : (0 : ℝ) < 1 / 2))
  rw [hfac, ← hpx_eq] at hball
  have hlt1 : 2 * localDensity hP x * (1 / 2) <
      (localDensity hP x / lam) * (Real.exp (lam * (1 / 2)) - Real.exp (-(lam * (1 / 2)))) := by
    calc 2 * localDensity hP x * (1 / 2) = (localDensity hP x / lam) * (2 * (lam * (1 / 2))) := by
          rw [hpx_eq]; field_simp [hlam.ne']
      _ < _ := mul_lt_mul_of_pos_left hgt_two (div_pos (hpx_eq ▸ hexp_pos) hlam)
  have hlt2 : Real.exp lam * localDensity hP x * (1 / 2) < 2 * localDensity hP x * (1 / 2) := by
    nlinarith [hpx_eq ▸ hexp_pos]
  linarith [hball, hlt1, hlt2]

/-- At `λ = 1 / 2`, `expMeasure (1 / 2) ∉ InLocalMassClass (1 / 2) (Real.exp (1 / 2))`. -/
theorem not_inLocalMassClass_expMeasure_half :
    ¬ InLocalMassClass (1 / 2) (Real.exp (1 / 2)) (expMeasure (1 / 2)) := by
  refine not_inLocalMassClass_expMeasure_of_exp_lt_two (by norm_num) ?_
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]

/-- Exact integrability index of `(expMeasure λP, expMeasure λQ)` is `ENNReal.ofReal (λQ / λP)`. -/
theorem integrabilityIndex_expMeasure {lamP lamQ : ℝ} (hP : 0 < lamP) (hQ : 0 < lamQ) :
    integrabilityIndex (expMeasure lamP) (expMeasure lamQ) = ENNReal.ofReal (lamQ / lamP) := by
  have _hQ_prob := isProbabilityMeasure_expMeasure hQ
  have htf : ∀ γ : ℝ, transferFn (expMeasure lamP) (expMeasure lamQ) γ =
      ENNReal.ofReal (lamQ * lamP ^ (-γ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((γ * lamP - lamQ) * t)) ∂volume := by
    intro γ
    let p : ℝ → ℝ := fun t ↦ lamP * Real.exp (-lamP * t)
    let q : ℝ → ℝ := fun t ↦ lamQ * Real.exp (-lamQ * t)
    rw [expMeasure_def, expMeasure_def]; simp only [expDensity_def]
    rw [transferFn_coord0_Ioi (c := 0) (p := p) (q := q) (by fun_prop) (by fun_prop)
      (fun t _ ↦ by dsimp [p]; positivity) (fun t _ ↦ by dsimp [q]; positivity) γ]
    have hm : Measurable fun t : ℝ ↦ Real.exp ((γ * lamP - lamQ) * t) := by fun_prop
    rw [show ENNReal.ofReal (lamQ * lamP ^ (-γ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((γ * lamP - lamQ) * t)) ∂volume =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lamQ * lamP ^ (-γ)) *
          ENNReal.ofReal (Real.exp ((γ * lamP - lamQ) * t)) ∂volume
      from (lintegral_const_mul (ENNReal.ofReal (lamQ * lamP ^ (-γ)))
        (ENNReal.measurable_ofReal.comp hm)).symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hp_val : (p t)⁻¹ ^ γ = lamP ^ (-γ) * Real.exp (γ * lamP * t) := by
      dsimp [p]
      rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), rpow_inv_rpow hP.le,
        ← Real.exp_neg, ← Real.exp_mul]; congr 2; ring
    rw [hp_val]; dsimp [q]
    rw [show lamQ * Real.exp (-lamQ * t) * (lamP ^ (-γ) * Real.exp (γ * lamP * t)) =
        (lamQ * lamP ^ (-γ)) * (Real.exp (-lamQ * t) * Real.exp (γ * lamP * t)) by ring,
      ← Real.exp_add]; ring_nf
  refine integrabilityIndex_eq_ofReal_of_crit (by positivity) ?_ fun γ hγ ↦ ?_
  · rw [htf (lamQ / lamP)]
    have hexp0 : (lamQ / lamP) * lamP - lamQ = 0 := by field_simp [hP.ne']; ring
    simp_rw [hexp0, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
    rw [setLIntegral_const, Real.volume_Ioi, one_mul]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [htf (γ : ℝ)]
    have hneg : 0 < lamQ - (γ : ℝ) * lamP := by linarith [(lt_div_iff₀ hP).mp hγ]
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (((γ : ℝ) * lamP - lamQ) * t)) (Set.Ioi 0) := by
      convert exp_neg_integrableOn_Ioi 0 hneg using 1; ext t; ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Self-integrability index of `expMeasure λ` is `1` for `λ > 0`. -/
theorem integrabilityIndex_expMeasure_self {lam : ℝ} (hlam : 0 < lam) :
    integrabilityIndex (expMeasure lam) (expMeasure lam) = 1 := by
  rw [integrabilityIndex_expMeasure hlam hlam, div_self hlam.ne', ENNReal.ofReal_one]

end ExponentialFamily

/-! ### 2. One-dimensional Pareto family -/

section ParetoFamily

/-- Density of `Par(α, σ)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def paretoDensity (α σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then (α / σ) * (1 + x 0 / σ) ^ (-(α + 1)) else 0

/-- Definitional unfolding of `paretoDensity`. -/
lemma paretoDensity_def (α σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    paretoDensity α σ x = if 0 ≤ x 0 then (α / σ) * (1 + x 0 / σ) ^ (-(α + 1)) else 0 := rfl

/-- One-dimensional Pareto distribution `Par(α, σ)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def paretoMeasure (α σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (paretoDensity α σ x))

/-- Definitional unfolding of `paretoMeasure`. -/
lemma paretoMeasure_def (α σ : ℝ) :
    paretoMeasure α σ = volume.withDensity (fun x ↦ ENNReal.ofReal (paretoDensity α σ x)) := rfl

private lemma integral_Ioi_pareto1D {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ (α / σ) * (1 + t / σ) ^ (-(α + 1))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (α / σ) * (1 + t / σ) ^ (-(α + 1)) = 1 := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u ↦ -(1 + u / σ) ^ (-α)) ((α / σ) * (1 + t / σ) ^ (-(α + 1))) t :=
    fun t ht ↦ by
      have hbase : 0 < 1 + t / σ := by have : 0 ≤ t := ht; positivity
      have hd1 : HasDerivAt (fun u ↦ 1 + u / σ) (1 / σ) t := by
        simpa [one_div] using ((hasDerivAt_id t).div_const σ).const_add 1
      refine ((hd1.rpow_const (p := -α) (Or.inl hbase.ne')).neg).congr_deriv ?_
      rw [show -α - 1 = -(α + 1) by ring]; ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (α / σ) * (1 + t / σ) ^ (-(α + 1)) := fun t ht ↦ by
    have : 0 ≤ t := (Set.mem_Ioi.mp ht).le; positivity
  have htend : Tendsto (fun u : ℝ ↦ -(1 + u / σ) ^ (-α)) atTop (𝓝 (-0)) :=
    ((tendsto_rpow_neg_atTop hα).comp
      (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const hσ))).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp

/-- `paretoMeasure α σ` is a probability measure for `α, σ > 0`. -/
theorem isProbabilityMeasure_paretoMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    IsProbabilityMeasure (paretoMeasure α σ) := by
  obtain ⟨hint, heq⟩ := integral_Ioi_pareto1D hα hσ
  exact isProbabilityMeasure_coord0_Ioi (c := 0) (fun t ↦ (α / σ) * (1 + t / σ) ^ (-(α + 1)))
    (by simp only [paretoMeasure_def, paretoDensity_def]) (fun t _ ↦ by positivity) hint heq

/-- `paretoMeasure α σ` has a Lebesgue density for `α, σ > 0`. -/
theorem hasLebesgueDensity_paretoMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    HasLebesgueDensity 1 (paretoMeasure α σ) :=
  ⟨isProbabilityMeasure_paretoMeasure hα hσ, withDensity_absolutelyContinuous _ _⟩

private lemma support_paretoMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (paretoMeasure α σ).support = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by
  rw [paretoMeasure_def]; simp only [paretoDensity_def]
  refine support_coord0_Ici (c := 0)
    (fun t ↦ if 0 ≤ t then (α / σ) * (1 + t / σ) ^ (-(α + 1)) else 0)
    (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge) (fun a b ha hab ↦ ?_)
  have hb0 : 0 ≤ b := ha.trans hab.le
  refine ⟨(α / σ) * (1 + b / σ) ^ (-(α + 1)), by positivity, fun t ht ↦ ?_⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans ht.1) h]
  have ht0 : 0 ≤ t := ha.trans ht.1
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact ht.2) (by linarith))
    (by positivity)

private lemma pareto_rpow_step {α σ u v : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v + 1) :
    (1 + σ⁻¹) ^ (-(α + 1)) * (1 + v / σ) ^ (-(α + 1)) ≤ (1 + u / σ) ^ (-(α + 1)) := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  calc 1 + u / σ ≤ 1 + (v + 1) / σ := by gcongr
    _ = 1 + σ⁻¹ + v / σ := by rw [add_div, inv_eq_one_div]; ring
    _ ≤ (1 + σ⁻¹) * (1 + v / σ) := by
        linarith [show (1 + σ⁻¹) * (1 + v / σ) = 1 + σ⁻¹ + v / σ + σ⁻¹ * (v / σ) by ring,
          show 0 ≤ σ⁻¹ * (v / σ) by positivity]

/-- Local mass regularity:
`paretoMeasure α σ ∈ InLocalMassClass (α / σ) (2 * (1 + σ⁻¹) ^ (α + 1))`. -/
theorem inLocalMassClass_paretoMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    InLocalMassClass (α / σ) (2 * (1 + σ⁻¹) ^ (α + 1)) (paretoMeasure α σ) := by
  let D : ℝ := α / σ; let θ : ℝ := 2 * (1 + σ⁻¹) ^ (α + 1)
  have hD_pos : 0 < D := by positivity
  have hθ_pos : 0 < θ := by positivity
  refine ⟨isProbabilityMeasure_paretoMeasure hα hσ, hD_pos, hθ_pos, paretoDensity α σ, ?_, ?_, rfl,
    fun x hx ↦ ?_, fun x hx r hr ↦ ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
      (((measurable_const.add (coord0Equiv.measurable.div_const σ)).pow_const _).const_mul _)
      measurable_const
  · intro x; rw [paretoDensity_def]; split_ifs with hx0
    · refine ⟨by positivity, ?_⟩
      have hle1 : (1 + x 0 / σ) ^ (-(α + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg hx0 hσ.le]) (by linarith)
      calc (α / σ) * (1 + x 0 / σ) ^ (-(α + 1)) ≤ (α / σ) * 1 :=
            mul_le_mul_of_nonneg_left hle1 hD_pos.le
        _ = D := mul_one _
    · exact ⟨le_rfl, hD_pos.le⟩
  · rw [support_paretoMeasure hα hσ] at hx; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  · rw [support_paretoMeasure hα hσ] at hx; have hx0 : 0 ≤ x 0 := hx
    let p : ℝ → ℝ := fun t ↦ (α / σ) * (1 + t / σ) ^ (-(α + 1))
    have hp_cont : ContinuousOn p (Set.Icc (max 0 (x 0 - r)) (x 0 + r)) :=
      ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by have : 0 ≤ t := (le_max_left 0 (x 0 - r)).trans ht.1; positivity))
    rw [pow_one, paretoMeasure_def]; simp only [paretoDensity_def]
    rw [measureReal_closedBall_coord0_Ici (g := p) (fun t ht ↦ by dsimp [p]; positivity)
      x hx0 hr.1 hp_cont, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    let a : ℝ := max 0 (x 0 - r); let b : ℝ := x 0 + r
    have ha0 : 0 ≤ a := le_max_left 0 (x 0 - r)
    have hab : a ≤ b := max_le (by linarith [hr.1]) (by linarith [hr.1])
    have hp_int : IntegrableOn p (Set.Icc a b) := hp_cont.integrableOn_Icc
    change θ⁻¹ * p (x 0) * r ≤ ∫ t in Set.Icc a b, p t ∧ ∫ t in Set.Icc a b, p t ≤ θ * p (x 0) * r
    constructor
    · have hsub : Set.Icc (x 0) b ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (max_le hx0 (by linarith [hr.1])) le_rfl
      have hratio : (1 + σ⁻¹) ^ (-(α + 1)) * p (x 0) ≤ p b := by
        dsimp [p, b]; rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (pareto_rpow_step hα hσ (by linarith [hr.1]) hx0 (by linarith [hr.2])) hD_pos.le
      have hconst : ∫ _ in Set.Icc (x 0) b, p b = p b * r := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [hr.1])]
        simp [b, smul_eq_mul, mul_comm]
      have hle_sub : p b * r ≤ ∫ t in Set.Icc (x 0) b, p t := by
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hp_int.mono_set hsub)
          measurableSet_Icc fun t ht ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by have : 0 ≤ t := hx0.trans ht.1; positivity)
              (by gcongr; exact ht.2) (by linarith)) hD_pos.le
      have hsub_le : ∫ t in Set.Icc (x 0) b, p t ≤ ∫ t in Set.Icc a b, p t :=
        setIntegral_mono_set hp_int (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
          have : 0 ≤ t := ha0.trans ht.1; dsimp [p]; positivity) hsub.eventuallySubset
      have htheta_inv : θ⁻¹ ≤ (1 + σ⁻¹) ^ (-(α + 1)) := by
        dsimp [θ]; rw [Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity)
          (by linarith [Real.rpow_pos_of_pos (by positivity : 0 < 1 + σ⁻¹) (α + 1)])
      calc θ⁻¹ * p (x 0) * r ≤ (1 + σ⁻¹) ^ (-(α + 1)) * p (x 0) * r := by gcongr; exact hr.1.le
        _ ≤ p b * r := by gcongr; exact hr.1.le
        _ ≤ ∫ t in Set.Icc a b, p t := hle_sub.trans hsub_le
    · have hpa_le : p a ≤ (1 + σ⁻¹) ^ (α + 1) * p (x 0) := by
        dsimp [p]; rw [mul_left_comm, mul_le_mul_iff_right₀ hD_pos]
        have hle := pareto_rpow_step hα hσ hx0 ha0
          (by linarith [le_max_right (0 : ℝ) (x 0 - r), hr.2])
        calc (1 + a / σ) ^ (-(α + 1))
            = (1 + σ⁻¹) ^ (α + 1) * ((1 + σ⁻¹) ^ (-(α + 1)) * (1 + a / σ) ^ (-(α + 1))) := by
              rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
                one_mul]
          _ ≤ (1 + σ⁻¹) ^ (α + 1) * (1 + x 0 / σ) ^ (-(α + 1)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
      have hlen : b - a ≤ 2 * r := by dsimp [a, b]; linarith [le_max_right (0 : ℝ) (x 0 - r)]
      have hconst : ∫ _ in Set.Icc a b, p a = p a * (b - a) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab]; simp [smul_eq_mul, mul_comm]
      have hle_const : ∫ t in Set.Icc a b, p t ≤ p a * (b - a) := by
        rw [← hconst]
        refine setIntegral_mono_on hp_int (integrableOn_const (by simp)) measurableSet_Icc
          fun t ht ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact ht.1) (by linarith))
            hD_pos.le
      calc ∫ t in Set.Icc a b, p t ≤ p a * (b - a) := hle_const
        _ ≤ ((1 + σ⁻¹) ^ (α + 1) * p (x 0)) * (2 * r) :=
            mul_le_mul hpa_le hlen (sub_nonneg.mpr hab) (by positivity)
        _ = θ * p (x 0) * r := by dsimp [θ]; ring

/-- Repaired joint local-mass membership for two 1D Pareto distributions: both lie in
`InLocalMassClass (max (αP / σP) (αQ / σQ)) (2 * (1 + (min σP σQ)⁻¹) ^ (max αP αQ + 1))`. -/
theorem inLocalMassClass_paretoMeasure_pair {αP αQ σP σQ : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) :
    InLocalMassClass (max (αP / σP) (αQ / σQ))
        (2 * (1 + (min σP σQ)⁻¹) ^ (max αP αQ + 1)) (paretoMeasure αP σP) ∧
      InLocalMassClass (max (αP / σP) (αQ / σQ))
        (2 * (1 + (min σP σQ)⁻¹) ^ (max αP αQ + 1)) (paretoMeasure αQ σQ) := by
  have hmono : ∀ α σ : ℝ, 0 < α → 0 < σ → α ≤ max αP αQ → min σP σQ ≤ σ →
      2 * (1 + σ⁻¹) ^ (α + 1) ≤ 2 * (1 + (min σP σQ)⁻¹) ^ (max αP αQ + 1) := by
    intro α σ _ hσ hα_le hσ_le
    have h1 : 1 ≤ 1 + (min σP σQ)⁻¹ := by linarith [inv_pos.mpr (lt_min hσP hσQ)]
    calc 2 * (1 + σ⁻¹) ^ (α + 1) ≤ 2 * (1 + (min σP σQ)⁻¹) ^ (α + 1) := by gcongr
      _ ≤ 2 * (1 + (min σP σQ)⁻¹) ^ (max αP αQ + 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) zero_le_two
  exact ⟨(inLocalMassClass_paretoMeasure hαP hσP).mono (le_max_left _ _)
      (hmono αP σP hαP hσP (le_max_left _ _) (min_le_left _ _)),
    (inLocalMassClass_paretoMeasure hαQ hσQ).mono (le_max_right _ _)
      (hmono αQ σQ hαQ hσQ (le_max_right _ _) (min_le_right _ _))⟩

private lemma transferFn_pareto1D_eq {αP αQ σP σQ γ : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) :
    transferFn (paretoMeasure αP σP) (paretoMeasure αQ σQ) γ =
      ENNReal.ofReal ((αQ / σQ) * (αP / σP) ^ (-γ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume := by
  let p : ℝ → ℝ := fun t ↦ (αP / σP) * (1 + t / σP) ^ (-(αP + 1))
  let q : ℝ → ℝ := fun t ↦ (αQ / σQ) * (1 + t / σQ) ^ (-(αQ + 1))
  rw [paretoMeasure_def, paretoMeasure_def]; simp only [paretoDensity_def]
  rw [transferFn_coord0_Ioi (c := 0) (p := p) (q := q) (by fun_prop) (by fun_prop)
    (fun t ht ↦ by dsimp [p]; positivity) (fun t ht ↦ by dsimp [q]; positivity) γ]
  have hm : Measurable fun t : ℝ ↦
      (1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1)) := by fun_prop
  rw [show ENNReal.ofReal ((αQ / σQ) * (αP / σP) ^ (-γ)) *
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((αQ / σQ) * (αP / σP) ^ (-γ)) *
        ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume
    from (lintegral_const_mul (ENNReal.ofReal ((αQ / σQ) * (αP / σP) ^ (-γ)))
      (ENNReal.measurable_ofReal.comp hm)).symm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  have hp_val : (p t)⁻¹ ^ γ = (αP / σP) ^ (-γ) * (1 + t / σP) ^ (γ * (αP + 1)) := by
    dsimp [p]; rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
      rpow_inv_rpow (by positivity), rpow_inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [hp_val]; dsimp [q]; ring

private lemma pareto1D_lintegral_lt_top {αP αQ σP σQ γ : ℝ}
    (hαP : 0 < αP) (_hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ)
    (hγ₀ : 0 ≤ γ) (hγ : γ < αQ / (αP + 1)) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume < ⊤ := by
  let C : ℝ := max 1 (σQ / σP)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let s : ℝ := γ * (αP + 1) - (αQ + 1)
  have hs : s < -1 := by linarith [(lt_div_iff₀ (by positivity)).mp hγ]
  have hbase_int : IntegrableOn (fun t : ℝ ↦ (1 + t / σQ) ^ s) (Set.Ioi 0) := by
    have hmul : IntegrableOn (fun t : ℝ ↦ σQ ^ (-s) * (t + σQ) ^ s) (Set.Ioi 0) :=
      (integrableOn_add_rpow_Ioi_of_lt hs (by linarith)).const_mul (σQ ^ (-s))
    refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [show 1 + t / σQ = (t + σQ) / σQ by field_simp [hσQ.ne']; ring,
      Real.div_rpow (by positivity) hσQ.le, Real.rpow_neg hσQ.le, div_eq_mul_inv, mul_comm]
  have hint : IntegrableOn (fun t : ℝ ↦
      (1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) (Set.Ioi 0) := by
    refine (hbase_int.const_mul (C ^ (γ * (αP + 1)))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le; have h1Q : 0 < 1 + t / σQ := by positivity
    have hle_P : 1 + t / σP ≤ C * (1 + t / σQ) := by
      have h2 : 1 / σP ≤ C / σQ := by
        rw [div_le_div_iff₀ hσP hσQ]
        calc 1 * σQ = (σQ / σP) * σP := by field_simp [hσP.ne']
          _ ≤ C * σP := mul_le_mul_of_nonneg_right (le_max_right _ _) hσP.le
      calc 1 + t / σP = 1 + t * (1 / σP) := by ring
        _ ≤ C + t * (C / σQ) := add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left h2 ht0)
        _ = C * (1 + t / σQ) := by ring
    have hpow_le : (1 + t / σP) ^ (γ * (αP + 1)) ≤
        C ^ (γ * (αP + 1)) * (1 + t / σQ) ^ (γ * (αP + 1)) := by
      rw [← Real.mul_rpow hC.le h1Q.le]
      exact Real.rpow_le_rpow (by positivity) hle_P (by positivity)
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))
        ≤ (1 + t / σQ) ^ (-(αQ + 1)) * (C ^ (γ * (αP + 1)) * (1 + t / σQ) ^ (γ * (αP + 1))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = C ^ (γ * (αP + 1)) * (1 + t / σQ) ^ s := by
          rw [← mul_assoc, mul_comm ((1 + t / σQ) ^ (-(αQ + 1))), mul_assoc, ← Real.rpow_add h1Q]
          congr 2; dsimp [s]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
    fun t ht ↦ by have : 0 ≤ t := (Set.mem_Ioi.mp ht).le; positivity)]
  exact ENNReal.ofReal_lt_top

private lemma pareto1D_lintegral_crit_eq_top {αP αQ σP σQ : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) *
        (1 + t / σP) ^ ((αQ / (αP + 1)) * (αP + 1))) ∂volume = ⊤ := by
  let C' : ℝ := max 1 (σP / σQ)
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := C' ^ (-(αQ + 1)) * (σP / 2); have hK : 0 < K := by positivity
  by_contra! hfin
  have hfin_s : ∫⁻ t in Set.Ioi σP, ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) *
      (1 + t / σP) ^ ((αQ / (αP + 1)) * (αP + 1))) ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.Ioi_subset_Ioi hσP.le)) (lt_top_iff_ne_top.mpr hfin)
  have htop_s : ∫⁻ t in Set.Ioi σP, ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) *
      (1 + t / σP) ^ ((αQ / (αP + 1)) * (αP + 1))) ∂volume = ⊤ := by
    refine lintegral_Ioi_eq_top_of_rpow_neg_one_le hσP.le hK (by fun_prop) fun t ht ↦ ?_
    have ht_gt : σP < t := ht; have ht_pos : 0 < t := hσP.trans ht_gt
    have h1P : 0 < 1 + t / σP := by positivity
    have hle_Q : 1 + t / σQ ≤ C' * (1 + t / σP) := by
      have h2 : 1 / σQ ≤ C' / σP := by
        rw [div_le_div_iff₀ hσQ hσP]
        calc 1 * σP = (σP / σQ) * σQ := by field_simp [hσQ.ne']
          _ ≤ C' * σQ := mul_le_mul_of_nonneg_right (le_max_right _ _) hσQ.le
      calc 1 + t / σQ = 1 + t * (1 / σQ) := by ring
        _ ≤ C' + t * (C' / σP) :=
            add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left h2 ht_pos.le)
        _ = C' * (1 + t / σP) := by ring
    have hQ_pow : C' ^ (-(αQ + 1)) * (1 + t / σP) ^ (-(αQ + 1)) ≤ (1 + t / σQ) ^ (-(αQ + 1)) := by
      rw [← Real.mul_rpow hC'.le h1P.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle_Q (by linarith)
    have hprod_eq : (1 + t / σP) ^ (-(αQ + 1)) * (1 + t / σP) ^ ((αQ / (αP + 1)) * (αP + 1)) =
        (1 + t / σP) ^ (-1 : ℝ) := by
      rw [div_mul_cancel₀ αQ (by positivity), ← Real.rpow_add h1P]; congr 1; ring
    have hinv_le : (σP / 2) * t ^ (-1 : ℝ) ≤ (1 + t / σP) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      have h1P_le : 1 + t / σP ≤ 2 * t / σP := by
        have : 1 ≤ t / σP := (one_le_div hσP).mpr ht_gt.le; rw [mul_div_assoc]; linarith
      calc (σP / 2) * t⁻¹ = (2 * t / σP)⁻¹ := by field_simp [hσP.ne']
        _ ≤ (1 + t / σP)⁻¹ := inv_anti₀ h1P h1P_le
    calc K * t ^ (-1 : ℝ) = C' ^ (-(αQ + 1)) * ((σP / 2) * t ^ (-1 : ℝ)) := by dsimp [K]; ring
      _ ≤ C' ^ (-(αQ + 1)) * (1 + t / σP) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = C' ^ (-(αQ + 1)) * (1 + t / σP) ^ (-(αQ + 1)) *
            (1 + t / σP) ^ ((αQ / (αP + 1)) * (αP + 1)) := by rw [← hprod_eq]; ring
      _ ≤ (1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ ((αQ / (αP + 1)) * (αP + 1)) :=
          mul_le_mul_of_nonneg_right hQ_pow (by positivity)
  exact hfin_s.ne htop_s

/-- Exact integrability index of `(paretoMeasure αP σP, paretoMeasure αQ σQ)` is
`ENNReal.ofReal (αQ / (αP + 1))`. -/
theorem integrabilityIndex_paretoMeasure {αP αQ σP σQ : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) :
    integrabilityIndex (paretoMeasure αP σP) (paretoMeasure αQ σQ) =
      ENNReal.ofReal (αQ / (αP + 1)) := by
  have _hQ_prob := isProbabilityMeasure_paretoMeasure hαQ hσQ
  refine integrabilityIndex_eq_ofReal_of_crit (by positivity) ?_ fun γ hγ ↦ ?_
  · rw [transferFn_pareto1D_eq hαP hαQ hσP hσQ, pareto1D_lintegral_crit_eq_top hαP hαQ hσP hσQ]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [transferFn_pareto1D_eq hαP hαQ hσP hσQ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (pareto1D_lintegral_lt_top hαP hαQ hσP hσQ γ.coe_nonneg hγ)

/-- Self-integrability index of `paretoMeasure α σ` is `ENNReal.ofReal (α / (α + 1))`. -/
theorem integrabilityIndex_paretoMeasure_self {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    integrabilityIndex (paretoMeasure α σ) (paretoMeasure α σ) = ENNReal.ofReal (α / (α + 1)) :=
  integrabilityIndex_paretoMeasure hα hα hσ hσ

end ParetoFamily

/-! ### 3. $d$-dimensional symmetric product Pareto family -/

section SymProdParetoFamily

/-- Density of the $d$-dimensional symmetric product Pareto distribution. -/
@[expose] noncomputable def symProdParetoDensity (d : ℕ) (α σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (α / (2 * σ)) ^ d * ∏ i : Fin d, (1 + |x i| / σ) ^ (-(α + 1))

/-- Definitional unfolding of `symProdParetoDensity`. -/
lemma symProdParetoDensity_def (d : ℕ) (α σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    symProdParetoDensity d α σ x =
      (α / (2 * σ)) ^ d * ∏ i : Fin d, (1 + |x i| / σ) ^ (-(α + 1)) := rfl

/-- $d$-dimensional symmetric product Pareto probability measure. -/
@[expose] noncomputable def symProdParetoMeasure (d : ℕ) (α σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (symProdParetoDensity d α σ x))

/-- Definitional unfolding of `symProdParetoMeasure`. -/
lemma symProdParetoMeasure_def (d : ℕ) (α σ : ℝ) :
    symProdParetoMeasure d α σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (symProdParetoDensity d α σ x)) := rfl

private lemma ennreal_ofReal_prod_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_pi_prod_eq_pow {d : ℕ} (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin d → ℝ, ∏ i : Fin d, f (x i) ∂volume) = (∫⁻ t : ℝ, f t ∂volume) ^ d := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, lintegral_const]
    rw [MeasureTheory.volume_pi, Measure.pi_empty_univ, one_mul]
  | succ n ih =>
    have hmp :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
    have hemb :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurableEmbedding
    have hsplit : (∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), f (x i) ∂volume) =
        ∫⁻ p : ℝ × (Fin n → ℝ), f p.1 * ∏ j : Fin n, f (p.2 j)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
      have hcomp :=
        hmp.lintegral_comp_emb hemb (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f (x i))
      rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi, ← hcomp]
      refine lintegral_congr fun p ↦ ?_
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    rw [hsplit]
    have hmul := lintegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (f := f)
      (g := fun y : Fin n → ℝ ↦ ∏ j : Fin n, f (y j)) hf.aemeasurable
      (Finset.measurable_prod Finset.univ fun j _ ↦ hf.comp (measurable_pi_apply j)).aemeasurable
    rw [hmul, ih, pow_succ']

private lemma lintegral_euclideanSpace_prod_eq_pow {d : ℕ} (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, f (x i) ∂volume) =
      (∫⁻ t : ℝ, f t ∂volume) ^ d := by
  have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  simpa [Function.comp_def, lintegral_pi_prod_eq_pow f hf] using
    (PiLp.volume_preserving_ofLp (Fin d)).lintegral_comp_emb hemb
      (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f (y i))

private lemma measurable_symProdParetoDensity (d : ℕ) (α σ : ℝ) :
    Measurable (symProdParetoDensity d α σ) := by
  refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
  have hi : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  exact (measurable_const.add ((continuous_abs.measurable.comp hi).div_const σ)).pow_const _

private lemma symProdParetoDensity_pos {d : ℕ} {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < symProdParetoDensity d α σ x := by
  rw [symProdParetoDensity_def]
  exact mul_pos (pow_pos (by positivity) d)
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _)

/-- `symProdParetoMeasure d α σ` is a probability measure for `α, σ > 0`. -/
theorem isProbabilityMeasure_symProdParetoMeasure {d : ℕ} {α σ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) : IsProbabilityMeasure (symProdParetoMeasure d α σ) := by
  let f1 : ℝ → ℝ := fun t ↦ (α / (2 * σ)) * (1 + |t| / σ) ^ (-(α + 1))
  have hf1_nn : ∀ t, 0 ≤ f1 t := fun t ↦ by dsimp [f1]; positivity
  obtain ⟨hint_ioi, hint_one⟩ := integral_Ioi_pareto1D hα hσ
  have hf1_ioi_aux :
      IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * ((α / σ) * (1 + t / σ) ^ (-(α + 1))))
        (Set.Ioi 0) volume := hint_ioi.const_mul (1 / 2 : ℝ)
  have hf1_ioi : IntegrableOn (fun t : ℝ ↦ f1 |t|) (Set.Ioi 0) volume :=
    hf1_ioi_aux.congr_fun
      (fun t ht ↦ by dsimp [f1]; rw [abs_of_pos ht, abs_of_pos ht]; ring) measurableSet_Ioi
  have hf1_abs : (fun t : ℝ ↦ f1 |t|) = f1 := by ext t; dsimp [f1]; rw [abs_abs]
  have hf1_int : Integrable f1 volume := by
    rw [← hf1_abs]
    have hf1_iic : IntegrableOn (fun t : ℝ ↦ f1 |t|) (Set.Iic 0) volume := by
      have hneg := (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff
        (μ := (volume : Measure ℝ)) (f := fun t : ℝ ↦ f1 |t|) (s := Set.Ici 0)
      have hmap : (volume : Measure ℝ).map (Homeomorph.neg ℝ) = volume := Measure.map_neg_eq_self _
      have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext; simp
      have hres := (hmap ▸ hneg).mp (hf1_ioi.congr_set_ae Ioi_ae_eq_Ici.symm)
      rw [hpre] at hres
      exact hres.congr_fun (fun t _ ↦ by simp [abs_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hf1_iic.union hf1_ioi
  have hf1_integral : ∫ t : ℝ, f1 t = 1 := by
    rw [← hf1_abs, integral_comp_abs]
    have heq : ∫ t in Set.Ioi (0 : ℝ), f1 t =
        (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), (α / σ) * (1 + t / σ) ^ (-(α + 1)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        dsimp [f1]; rw [abs_of_pos ht]; ring
    rw [heq, hint_one]; norm_num
  have hl1 : ∫⁻ t : ℝ, ENNReal.ofReal (f1 t) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf1_int (Eventually.of_forall hf1_nn),
      hf1_integral, ENNReal.ofReal_one]
  refine ⟨?_⟩
  rw [symProdParetoMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (symProdParetoDensity d α σ x)) =
      fun x ↦ ∏ i : Fin d, ENNReal.ofReal (f1 (x i)) := by
    ext x
    have hpow : (α / (2 * σ)) ^ d = ∏ _ : Fin d, (α / (2 * σ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [symProdParetoDensity_def, hpow, ← Finset.prod_mul_distrib]
    exact ennreal_ofReal_prod_of_nonneg Finset.univ (fun i ↦ f1 (x i)) fun i _ ↦ hf1_nn (x i)
  rw [hprod, lintegral_euclideanSpace_prod_eq_pow (fun t ↦ ENNReal.ofReal (f1 t))
    (ENNReal.measurable_ofReal.comp (by fun_prop)), hl1, one_pow]

/-- `symProdParetoMeasure d α σ` has a Lebesgue density for `α, σ > 0`. -/
theorem hasLebesgueDensity_symProdParetoMeasure {d : ℕ} {α σ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) : HasLebesgueDensity d (symProdParetoMeasure d α σ) :=
  ⟨isProbabilityMeasure_symProdParetoMeasure hα hσ, withDensity_absolutelyContinuous _ _⟩

private lemma transferFn_symProdPareto_eq_pow {d : ℕ} {αP αQ σP σQ : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) (γ : ℝ) :
    transferFn (symProdParetoMeasure d αP σP) (symProdParetoMeasure d αQ σQ) γ =
      (2 * ENNReal.ofReal ((αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-γ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
          ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume) ^ d := by
  let fP : ℝ → ℝ := fun t ↦ (αP / (2 * σP)) * (1 + |t| / σP) ^ (-(αP + 1))
  let fQ : ℝ → ℝ := fun t ↦ (αQ / (2 * σQ)) * (1 + |t| / σQ) ^ (-(αQ + 1))
  let g1 : ℝ → ℝ := fun t ↦ (αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-γ) *
    ((1 + |t| / σQ) ^ (-(αQ + 1)) * (1 + |t| / σP) ^ (γ * (αP + 1)))
  rw [symProdParetoMeasure_def, symProdParetoMeasure_def,
    transferFn_eq_lintegral_withDensity_ofReal (measurable_symProdParetoDensity d αP σP) rfl
      (measurable_symProdParetoDensity d αQ σQ) rfl γ]
  have hpt : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (symProdParetoDensity d αQ σQ x) *
        (ENNReal.ofReal (symProdParetoDensity d αP σP x))⁻¹ ^ γ) =
      fun x ↦ ∏ i : Fin d, ENNReal.ofReal (g1 (x i)) := by
    ext x; have hp_pos := symProdParetoDensity_pos hαP hσP x
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hp_pos),
      ← ENNReal.ofReal_mul (symProdParetoDensity_pos hαQ hσQ x).le]
    have hp_eq : symProdParetoDensity d αP σP x = ∏ i : Fin d, fP (x i) := by
      have hpow : (αP / (2 * σP)) ^ d = ∏ _ : Fin d, (αP / (2 * σP)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [symProdParetoDensity_def, hpow, ← Finset.prod_mul_distrib]
    have hq_eq : symProdParetoDensity d αQ σQ x = ∏ i : Fin d, fQ (x i) := by
      have hpow : (αQ / (2 * σQ)) ^ d = ∏ _ : Fin d, (αQ / (2 * σQ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [symProdParetoDensity_def, hpow, ← Finset.prod_mul_distrib]
    have hprod_eq : symProdParetoDensity d αQ σQ x * (symProdParetoDensity d αP σP x)⁻¹ ^ γ =
        ∏ i : Fin d, g1 (x i) := by
      rw [hp_eq, hq_eq, ← Finset.prod_inv_distrib,
        real_prod_rpow Finset.univ (fun i ↦ (fP (x i))⁻¹) (fun i _ ↦ by dsimp [fP]; positivity) γ,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp [fP, fQ, g1]
      rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), rpow_inv_rpow (by positivity),
        rpow_inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp_eq : -(αP + 1) * -γ = γ * (αP + 1) := by ring
      rw [hexp_eq]; ring
    rw [hprod_eq]
    exact ennreal_ofReal_prod_of_nonneg Finset.univ (fun i ↦ g1 (x i)) fun i _ ↦ by
      dsimp [g1]; positivity
  rw [hpt, lintegral_euclideanSpace_prod_eq_pow (fun t ↦ ENNReal.ofReal (g1 t))
    (ENNReal.measurable_ofReal.comp (by fun_prop))]
  congr 1
  have hsplit : (∫⁻ t : ℝ, ENNReal.ofReal (g1 t) ∂volume) =
      (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (g1 t) ∂volume) +
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g1 t) ∂volume := by
    rw [← lintegral_add_compl (fun t ↦ ENNReal.ofReal (g1 t)) measurableSet_Iic, compl_Iic]
  have hiic : (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (g1 t) ∂volume) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g1 t) ∂volume := by
    have hcomp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun t ↦ ENNReal.ofReal (g1 t)) (Set.Ici (0 : ℝ))
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext; simp
    have hg1_neg : (fun t : ℝ ↦ ENNReal.ofReal (g1 (-t))) = fun t ↦ ENNReal.ofReal (g1 t) := by
      ext t; dsimp [g1]; rw [abs_neg]
    rw [hpre] at hcomp; change ∫⁻ t in Set.Iic 0, ENNReal.ofReal (g1 (-t)) = _ at hcomp
    rw [hg1_neg] at hcomp; rw [hcomp, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hioi : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g1 t) ∂volume) =
      ENNReal.ofReal ((αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-γ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume := by
    have hm : Measurable fun t : ℝ ↦
        (1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1)) := by fun_prop
    rw [show ENNReal.ofReal ((αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-γ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-γ)) *
          ENNReal.ofReal ((1 + t / σQ) ^ (-(αQ + 1)) * (1 + t / σP) ^ (γ * (αP + 1))) ∂volume
      from (lintegral_const_mul (ENNReal.ofReal ((αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-γ)))
        (ENNReal.measurable_ofReal.comp hm)).symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [g1]
    rw [abs_of_nonneg (Set.mem_Ioi.mp ht).le]
  rw [hsplit, hiic, ← two_mul, hioi, mul_assoc]

/-- Exact integrability index of `(symProdParetoMeasure d αP σP, symProdParetoMeasure d αQ σQ)`
is `ENNReal.ofReal (αQ / (αP + 1))` for `d ≥ 1`. -/
theorem integrabilityIndex_symProdParetoMeasure {d : ℕ} (hd : 0 < d) {αP αQ σP σQ : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) :
    integrabilityIndex (symProdParetoMeasure d αP σP) (symProdParetoMeasure d αQ σQ) =
      ENNReal.ofReal (αQ / (αP + 1)) := by
  have _hQ_prob := isProbabilityMeasure_symProdParetoMeasure (d := d) hαQ hσQ
  refine integrabilityIndex_eq_ofReal_of_crit (by positivity) ?_ fun γ hγ ↦ ?_
  · rw [transferFn_symProdPareto_eq_pow hαP hαQ hσP hσQ (αQ / (αP + 1)),
      pareto1D_lintegral_crit_eq_top hαP hαQ hσP hσQ]
    have hK_ne : 2 * ENNReal.ofReal ((αQ / (2 * σQ)) * (αP / (2 * σP)) ^ (-(αQ / (αP + 1)))) ≠ 0 :=
      (ENNReal.mul_pos two_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne').ne'
    rw [ENNReal.mul_top hK_ne, ENNReal.top_pow hd.ne']
  · rw [transferFn_symProdPareto_eq_pow hαP hαQ hσP hσQ (γ : ℝ)]
    exact ENNReal.pow_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)
      (pareto1D_lintegral_lt_top hαP hαQ hσP hσQ γ.coe_nonneg hγ))

/-- Upper bound on `symProdParetoDensity d α σ x` when `∀ i, r ≤ |x i|`. -/
theorem symProdParetoDensity_le_of_le_abs {d : ℕ} {α σ r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, r ≤ |x i|) :
    symProdParetoDensity d α σ x ≤
      (α / (2 * σ)) ^ d * (1 + r / σ) ^ (-((d : ℝ) * (α + 1))) := by
  rw [symProdParetoDensity_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod : ∏ i : Fin d, (1 + |x i| / σ) ^ (-(α + 1)) ≤
      ∏ _ : Fin d, (1 + r / σ) ^ (-(α + 1)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact hx i) (by linarith)
  refine hprod.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Lower bound on `symProdParetoDensity d α σ x` when `∀ i, |x i| ≤ R`. -/
theorem le_symProdParetoDensity_of_abs_le {d : ℕ} {α σ R : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (_hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, |x i| ≤ R) :
    (α / (2 * σ)) ^ d * (1 + R / σ) ^ (-((d : ℝ) * (α + 1))) ≤
      symProdParetoDensity d α σ x := by
  rw [symProdParetoDensity_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod : ∏ _ : Fin d, (1 + R / σ) ^ (-(α + 1)) ≤
      ∏ i : Fin d, (1 + |x i| / σ) ^ (-(α + 1)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact hx i) (by linarith)
  refine le_trans (le_of_eq ?_) hprod
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Uniform multiplicative comparison of `symProdParetoDensity d α σ` on closed balls (`r ≤ 1`). -/
theorem symProdParetoDensity_closedBall_bounds {d : ℕ} {α σ r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr1 : r ≤ 1) {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall x r) :
    (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1))) * symProdParetoDensity d α σ x ≤
        symProdParetoDensity d α σ y ∧
      symProdParetoDensity d α σ y ≤
        (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) * symProdParetoDensity d α σ x := by
  have hcoord : ∀ i : Fin d, |y i - x i| ≤ 1 := fun i ↦
    (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (y - x) i : |y i - x i| ≤ ‖y - x‖).trans
      ((Metric.mem_closedBall.mp hy).trans hr1)
  have h1s : 0 < 1 + σ⁻¹ := by positivity
  have hprod_lo : (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1))) *
      (∏ i : Fin d, (1 + |x i| / σ) ^ (-(α + 1))) ≤
      ∏ i : Fin d, (1 + |y i| / σ) ^ (-(α + 1)) := by
    have hpow : (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1))) = ∏ _ : Fin d, (1 + σ⁻¹) ^ (-(α + 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul h1s.le]; congr 1; ring
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
      pareto_rpow_step hα hσ (abs_nonneg (y i)) (abs_nonneg (x i))
        (by linarith [abs_sub_abs_le_abs_sub (y i) (x i), hcoord i])
  have hprod_hi : ∏ i : Fin d, (1 + |y i| / σ) ^ (-(α + 1)) ≤
      (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) * ∏ i : Fin d, (1 + |x i| / σ) ^ (-(α + 1)) := by
    have hpow : (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) = ∏ _ : Fin d, (1 + σ⁻¹) ^ (α + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul h1s.le, mul_comm (α + 1) (d : ℝ)]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    have hle := pareto_rpow_step hα hσ (abs_nonneg (x i)) (abs_nonneg (y i))
      (by linarith [abs_sub_abs_le_abs_sub (x i) (y i), abs_sub_comm (x i) (y i), hcoord i])
    calc (1 + |y i| / σ) ^ (-(α + 1))
        = (1 + σ⁻¹) ^ (α + 1) * ((1 + σ⁻¹) ^ (-(α + 1)) * (1 + |y i| / σ) ^ (-(α + 1))) := by
          rw [← mul_assoc, ← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (1 + σ⁻¹) ^ (α + 1) * (1 + |x i| / σ) ^ (-(α + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  rw [symProdParetoDensity_def, symProdParetoDensity_def]
  constructor
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hprod_lo (by positivity)
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hprod_hi (by positivity)

private lemma volume_closedBall_one_pos {d : ℕ} (hd : 0 < d) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have _hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpi : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hpi.le]
  exact hpi

private lemma volume_real_closedBall_euclideanSpace {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have _hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpi : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpi.le]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private lemma support_symProdParetoMeasure {d : ℕ} (hd : 0 < d) {α σ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) : (symProdParetoMeasure d α σ).support = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [Measure.mem_support_iff_forall]; intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
  set r : ℝ := min (δ / 2) 1; have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  let c : ℝ := (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1))) * symProdParetoDensity d α σ x
  have hc_pos : 0 < c := mul_pos (by positivity) (symProdParetoDensity_pos hα hσ x)
  have _hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hvol_pos : 0 < volume (Metric.closedBall x r) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hpi : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
    exact ENNReal.mul_pos (pow_ne_zero d (ENNReal.ofReal_pos.mpr hr_pos).ne')
      (ENNReal.ofReal_pos.mpr hpi).ne'
  refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hvol_pos.ne') ?_
  refine le_trans ?_ (measure_mono ((Metric.closedBall_subset_ball
    ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))).trans hsub))
  rw [symProdParetoMeasure_def, withDensity_apply _ measurableSet_closedBall, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_closedBall fun y hy ↦
    ENNReal.ofReal_le_ofReal (symProdParetoDensity_closedBall_bounds hα hσ (min_le_right _ _) hy).1

/-- Local mass regularity of `symProdParetoMeasure d α σ`. -/
theorem inLocalMassClass_symProdParetoMeasure {d : ℕ} (hd : 0 < d) {α σ D θ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hD : (α / (2 * σ)) ^ d ≤ D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ θ) :
    InLocalMassClass D θ (symProdParetoMeasure d α σ) := by
  let ω : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := volume_closedBall_one_pos hd
  have hD_pos : 0 < D := lt_of_lt_of_le (pow_pos (by positivity) d) hD
  have hθ_pos : 0 < θ :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hω_pos (le_max_left _ _)) (by positivity)) hθ
  have _hprob := isProbabilityMeasure_symProdParetoMeasure (d := d) hα hσ
  refine ⟨_hprob, hD_pos, hθ_pos, symProdParetoDensity d α σ, measurable_symProdParetoDensity d α σ,
    fun x ↦ ⟨(symProdParetoDensity_pos hα hσ x).le, ?_⟩, rfl, fun x hx ↦ ?_, fun x _ r hr ↦ ?_⟩
  · have h := symProdParetoDensity_le_of_le_abs hα hσ le_rfl (x := x) fun i ↦ abs_nonneg (x i)
    simp only [zero_div, add_zero, Real.one_rpow, mul_one] at h; exact h.trans hD
  · rw [support_symProdParetoMeasure hd hα hσ] at hx; exact absurd (Set.mem_univ x) hx
  · have _hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hvol_ne : volume (Metric.closedBall x r) ≠ ⊤ := by
      rw [EuclideanSpace.volume_closedBall]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hvol_real : volume.real (Metric.closedBall x r) = r ^ d * ω :=
      volume_real_closedBall_euclideanSpace hd x hr.1.le
    have hpx_nn : 0 ≤ symProdParetoDensity d α σ x := (symProdParetoDensity_pos hα hσ x).le
    let c_lo : ℝ := (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1))) * symProdParetoDensity d α σ x
    let c_hi : ℝ := (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) * symProdParetoDensity d α σ x
    have hlow_real : c_lo * (r ^ d * ω) ≤
        (symProdParetoMeasure d α σ).real (Metric.closedBall x r) := by
      have hlow_enn : ENNReal.ofReal c_lo * volume (Metric.closedBall x r) ≤
          symProdParetoMeasure d α σ (Metric.closedBall x r) := by
        rw [symProdParetoMeasure_def, withDensity_apply _ measurableSet_closedBall,
          ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_closedBall fun y hy ↦
          ENNReal.ofReal_le_ofReal (symProdParetoDensity_closedBall_bounds hα hσ hr.2 hy).1
      have hto := ENNReal.toReal_mono (measure_ne_top (symProdParetoMeasure d α σ) _) hlow_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hpx_nn)] at hto
      change c_lo * volume.real (Metric.closedBall x r) ≤ _ at hto; rwa [hvol_real] at hto
    have hhi_real : (symProdParetoMeasure d α σ).real (Metric.closedBall x r) ≤
        c_hi * (r ^ d * ω) := by
      have hhi_enn : symProdParetoMeasure d α σ (Metric.closedBall x r) ≤
          ENNReal.ofReal c_hi * volume (Metric.closedBall x r) := by
        rw [symProdParetoMeasure_def, withDensity_apply _ measurableSet_closedBall,
          ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_closedBall fun y hy ↦
          ENNReal.ofReal_le_ofReal (symProdParetoDensity_closedBall_bounds hα hσ hr.2 hy).2
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne) hhi_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hpx_nn)] at hto
      change _ ≤ c_hi * volume.real (Metric.closedBall x r) at hto; rwa [hvol_real] at hto
    have hpow_le : ω⁻¹ * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ θ :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hθ
    have hpow_le' : ω * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ θ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hθ
    have hinv_le : θ⁻¹ ≤ ω * (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1))) := by
      rw [Real.rpow_neg (by positivity), ← show (ω⁻¹ * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)))⁻¹ =
        ω * ((1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)))⁻¹ by rw [mul_inv, inv_inv]]
      exact inv_anti₀ (mul_pos (inv_pos.mpr hω_pos) (by positivity)) hpow_le
    have hrd_nn : 0 ≤ r ^ d := pow_nonneg hr.1.le d
    constructor
    · calc θ⁻¹ * symProdParetoDensity d α σ x * r ^ d
          ≤ (ω * (1 + σ⁻¹) ^ (-((d : ℝ) * (α + 1)))) * symProdParetoDensity d α σ x * r ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hpx_nn) hrd_nn
        _ = c_lo * (r ^ d * ω) := by dsimp [c_lo]; ring
        _ ≤ (symProdParetoMeasure d α σ).real (Metric.closedBall x r) := hlow_real
    · calc (symProdParetoMeasure d α σ).real (Metric.closedBall x r) ≤ c_hi * (r ^ d * ω) :=
            hhi_real
        _ = (ω * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1))) * symProdParetoDensity d α σ x * r ^ d := by
            dsimp [c_hi]; ring
        _ ≤ θ * symProdParetoDensity d α σ x * r ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le' hpx_nn) hrd_nn

/-- Existence of a scale `σ > 0` placing
`(symProdParetoMeasure d αP σ, symProdParetoMeasure d αQ σ)` in `InLocalMassClass D θ` and
`boundedIndicesClass`. -/
theorem exists_symProdPareto_inLocalMassClass_and_boundedIndicesClass {d : ℕ} (hd : 0 < d)
    {D θ αP αQ : ℝ} (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hαP : 0 < αP) (hαQ : 0 < αQ) :
    ∃ σ : ℝ, 0 < σ ∧
      InLocalMassClass D θ (symProdParetoMeasure d αP σ) ∧
      InLocalMassClass D θ (symProdParetoMeasure d αQ σ) ∧
      (symProdParetoMeasure d αP σ, symProdParetoMeasure d αQ σ) ∈
        boundedIndicesClass d D θ (αQ / (αP + 1)) (αQ / (αQ + 1)) := by
  let ω : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := volume_closedBall_one_pos hd
  let M₀ : ℝ := max ω ω⁻¹; have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hω_pos (le_max_left _ _)
  let M : ℝ := θ / M₀; have hM_gt : 1 < M := (one_lt_div hM₀_pos).mpr hθ
  let αMax : ℝ := max αP αQ; have hαMax_pos : 0 < αMax := lt_of_lt_of_le hαP (le_max_left _ _)
  let E : ℝ := (d : ℝ) * (αMax + 1)
  have hE_pos : 0 < E := mul_pos (Nat.cast_pos.mpr hd) (by linarith)
  let δ : ℝ := M ^ (1 / E) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hM_gt (one_div_pos.mpr hE_pos))
  let σ₁ : ℝ := αMax / (2 * D ^ (1 / (d : ℝ))); let σ₂ : ℝ := 1 / δ; let σ : ℝ := max σ₁ σ₂
  have hD_pow_pos : 0 < D ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hD _
  have hσ₁_pos : 0 < σ₁ := div_pos hαMax_pos (by positivity)
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ₁_pos (le_max_left _ _)
  have hD_bound : ∀ α : ℝ, 0 < α → α ≤ αMax → (α / (2 * σ)) ^ d ≤ D := by
    intro α _ hα_le
    have hbase : α / (2 * σ) ≤ D ^ (1 / (d : ℝ)) :=
      calc α / (2 * σ) ≤ αMax / (2 * σ₁) :=
            div_le_div₀ hαMax_pos.le hα_le (by positivity) (by linarith [le_max_left σ₁ σ₂])
        _ = D ^ (1 / (d : ℝ)) := by dsimp [σ₁]; field_simp [hD_pow_pos.ne']
    calc (α / (2 * σ)) ^ d ≤ (D ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (D ^ (1 / (d : ℝ))) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
      _ = D := by
          rw [← Real.rpow_mul hD.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'),
            Real.rpow_one]
  have hθ_bound : ∀ α : ℝ, 0 < α → α ≤ αMax → M₀ * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ θ := by
    intro α _ hα_le
    have hinv : σ⁻¹ ≤ δ := by
      rw [inv_le_iff_one_le_mul₀ hσ_pos]
      calc 1 = σ₂ * δ := by dsimp [σ₂]; field_simp [hδ_pos.ne']
        _ ≤ σ * δ := mul_le_mul_of_nonneg_right (le_max_right σ₁ σ₂) hδ_pos.le
        _ = δ * σ := mul_comm _ _
    have h1σ : 1 + σ⁻¹ ≤ M ^ (1 / E) := by dsimp [δ] at hinv; linarith
    have hpow : (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ M :=
      calc (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ (1 + σ⁻¹) ^ E :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr hσ_pos])
              (by dsimp [E]; gcongr)
        _ ≤ (M ^ (1 / E)) ^ E := Real.rpow_le_rpow (by positivity) h1σ hE_pos.le
        _ = M := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ M), one_div_mul_cancel hE_pos.ne',
              Real.rpow_one]
    calc M₀ * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ M₀ * M := mul_le_mul_of_nonneg_left hpow hM₀_pos.le
      _ = θ := by dsimp [M]; field_simp [hM₀_pos.ne']
  have hP_in := inLocalMassClass_symProdParetoMeasure hd hαP hσ_pos
    (hD_bound αP hαP (le_max_left _ _)) (hθ_bound αP hαP (le_max_left _ _))
  have hQ_in := inLocalMassClass_symProdParetoMeasure hd hαQ hσ_pos
    (hD_bound αQ hαQ (le_max_right _ _)) (hθ_bound αQ hαQ (le_max_right _ _))
  refine ⟨σ, hσ_pos, hP_in, hQ_in, hP_in, hQ_in, ?_, ?_⟩
  · rw [integrabilityIndex_symProdParetoMeasure hd hαP hαQ hσ_pos hσ_pos]
  · rw [integrabilityIndex_symProdParetoMeasure hd hαQ hαQ hσ_pos hσ_pos]

end SymProdParetoFamily

end Papers.arxiv_2603_05897
