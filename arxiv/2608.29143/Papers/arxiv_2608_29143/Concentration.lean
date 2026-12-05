module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_29143.Asymptotics
public import Papers.arxiv_2608_29143.DegreeSelection
public import Papers.arxiv_2608_29143.GaussLaguerre
public import Papers.arxiv_2608_29143.LogSpacingPrufer
public import Papers.arxiv_2608_29143.QuadratureAdjacency
public import Papers.arxiv_2608_29143.RandomizationClass

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Density

/-!
# Optimal Randomizer Concentration, Worst-Case Error Rate, and Benchmarks

This module formalizes under standard Lean axioms the moment and concentration asymptotics of the
optimal repeated-pole randomizers, the exact worst-case operator
approximation error and its quadratic large-order decay (`Section 9`), and explicit non-vacuity
benchmarks at degrees $m = 0$ and $m = 1$ from Battagliola and Peralta,
*Least Variability in a Polynomial-Square Class of Rational Kernels* (`arXiv:2608.29143`).

All moment, concentration, and worst-case operator error results are proved universally for
arbitrary sequences of global optimizers $a_* = a_m^* \in \mathcal{P}_m \setminus \{0\}$, with
specializations to the canonical choice `optPairIdx`, `optUnitMeasure`, and `optMeanOneMeasure`.

## Main declarations

* `Papers.arxiv_2608_29143.tendsto_integral_id_kernelMeasure_one_div`,
  `Papers.arxiv_2608_29143.tendsto_variance_kernelMeasure_one`,
  `Papers.arxiv_2608_29143.integral_sq_sub_one_kernelMeasure_centerRate`,
  `Papers.arxiv_2608_29143.tendsto_integral_sq_sub_one_kernelMeasure_centerRate`,
  `Papers.arxiv_2608_29143.meas_abs_sub_one_gt_kernelMeasure_centerRate_le_optVar`,
  `Papers.arxiv_2608_29143.tendsto_meas_abs_sub_one_gt_kernelMeasure_centerRate` (plus canonical
  `optPairIdx`, `optUnitMeasure`, and `optMeanOneMeasure` specializations): universal
  unit-damping mean and variance limits $\mathbb{E}[T_m^*] / (m + 2) \to 2$,
  $\mathrm{Var}(T_m^*) \to \pi^2$, and mean-square and in-probability concentration $U_m^* \to 1$
  for arbitrary sequences of global optimizers.
* `Papers.arxiv_2608_29143.worstCaseError_kernel_centerRate`,
  `Papers.arxiv_2608_29143.tendsto_sq_mul_sSup_worstCaseError_kernel_centerRate`,
  `Papers.arxiv_2608_29143.worstCaseError_optMeanOneKernel`,
  `Papers.arxiv_2608_29143.tendsto_sq_mul_worstCaseError_optMeanOneKernel`,
  `Papers.arxiv_2608_29143.tendsto_sq_mul_sSup_worstCaseError_optMeanOneKernel`,
  `Papers.arxiv_2608_29143.asymptotics_benchmark_zero`,
  `Papers.arxiv_2608_29143.asymptotics_benchmark_one`: worst-case approximation error identity
  and quadratic convergence rate of $\mathcal{A}_m^*$ for arbitrary global optimizers, together
  with concrete non-vacuity benchmarks at $m = 0$ and $m = 1$.

## Source correspondence

* `main-square-class_CME.tex` (`arXiv:2608.29143`):
  - Section 8: `variance_kernelMeasure_one_optimal`,
    `tendsto_integral_id_kernelMeasure_one_div`, `tendsto_variance_kernelMeasure_one`,
    `integral_sq_sub_one_kernelMeasure_centerRate`,
    `tendsto_integral_sq_sub_one_kernelMeasure_centerRate`,
    `meas_abs_sub_one_gt_kernelMeasure_centerRate_le_optVar`,
    `tendsto_meas_abs_sub_one_gt_kernelMeasure_centerRate`, and `optUnitMeasure` /
    `optMeanOneMeasure` specializations.
  - Section 9: `worstCaseError_kernel_centerRate`,
    `tendsto_sq_mul_sSup_worstCaseError_kernel_centerRate`, `worstCaseError_optMeanOneKernel`,
    `tendsto_sq_mul_worstCaseError_optMeanOneKernel`,
    `tendsto_sq_mul_sSup_worstCaseError_optMeanOneKernel`, `asymptotics_benchmark_zero`,
    `asymptotics_benchmark_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Optimal Randomizer Moments and Concentration (`asy:cor:moments`) -/

/-- Canonical choice of minimizing adjacent zero pair index `j_m : Fin ((m + 2) - 1)` of
`L_{m+2}`. -/
noncomputable def optPairIdx (m : ℕ) : Fin ((m + 2) - 1) :=
  Classical.choose (exists_minAdjGap_eq (by omega : 2 ≤ m + 2))

/-- Definitional expansion of `optPairIdx`. -/
theorem optPairIdx_def (m : ℕ) :
    optPairIdx m = Classical.choose (exists_minAdjGap_eq (by omega : 2 ≤ m + 2)) :=
  rfl

/-- Minimality specification `adjGap (m + 2) (optPairIdx m) = minAdjGap (m + 2)`. -/
theorem optPairIdx_spec (m : ℕ) :
    adjGap (m + 2) (optPairIdx m) = minAdjGap (m + 2) :=
  (Classical.choose_spec (exists_minAdjGap_eq (by omega : 2 ≤ m + 2))).symm

/-- Probability measure of the optimal unit-damping randomizer $T_m^*$. -/
noncomputable def optUnitMeasure (m : ℕ) : Measure ℝ :=
  kernelMeasure 1
    (deletedPairPoly (m + 2) (adjLeftIdx (optPairIdx m)) (adjRightIdx (optPairIdx m)))

/-- Definitional expansion of `optUnitMeasure`. -/
theorem optUnitMeasure_def (m : ℕ) :
    optUnitMeasure m =
      kernelMeasure 1
        (deletedPairPoly (m + 2) (adjLeftIdx (optPairIdx m)) (adjRightIdx (optPairIdx m))) :=
  rfl

/-- `optUnitMeasure m` is a probability measure for every `m : ℕ`. -/
instance isProbabilityMeasure_optUnitMeasure (m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (optUnitMeasure m) := by
  rw [optUnitMeasure_def]
  exact isProbabilityMeasure_kernelMeasure one_pos
    (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx (optPairIdx m)).ne)

/-- Probability measure of the optimal mean-one randomizer $U_m^*$. -/
noncomputable def optMeanOneMeasure (m : ℕ) : Measure ℝ :=
  kernelMeasure (optCenterRate m (optPairIdx m))
    (deletedPairPoly (m + 2) (adjLeftIdx (optPairIdx m)) (adjRightIdx (optPairIdx m)))

/-- Definitional expansion of `optMeanOneMeasure`. -/
theorem optMeanOneMeasure_def (m : ℕ) :
    optMeanOneMeasure m =
      kernelMeasure (optCenterRate m (optPairIdx m))
        (deletedPairPoly (m + 2) (adjLeftIdx (optPairIdx m)) (adjRightIdx (optPairIdx m))) :=
  rfl

/-- `optMeanOneMeasure m` is a probability measure for every `m : ℕ`. -/
instance isProbabilityMeasure_optMeanOneMeasure (m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (optMeanOneMeasure m) := by
  rw [optMeanOneMeasure_def]
  exact isProbabilityMeasure_kernelMeasure (optCenterRate_pos m (optPairIdx m))
    (deletedPairPoly_ne_zero (adjLeftIdx_lt_adjRightIdx (optPairIdx m)).ne)

/-- Closed-form variance `Var(T_{m,j}^*) = x y (y - x)^2 / (x + y)^2` of the unit-damping
optimal randomizer. -/
theorem variance_kernelMeasure_one_optimal (m : ℕ) (j : Fin ((m + 2) - 1)) :
    let n := m + 2
    let x := laguerreNode n (adjLeftIdx j)
    let y := laguerreNode n (adjRightIdx j)
    ProbabilityTheory.variance id
      (kernelMeasure 1 (deletedPairPoly n (adjLeftIdx j) (adjRightIdx j))) =
      x * y * (y - x) ^ 2 / (x + y) ^ 2 := by
  intro n x y
  have hjk := adjLeftIdx_lt_adjRightIdx j
  rw [variance_kernelMeasure one_pos (deletedPairPoly_ne_zero hjk.ne),
    momentFunctional_zero_deletedPairPoly (by omega : 2 ≤ n) hjk,
    momentFunctional_one_deletedPairPoly (by omega : 2 ≤ n) hjk,
    momentFunctional_two_deletedPairPoly (by omega : 2 ≤ n) hjk]
  have hx_ne := (laguerreNode_pos n (adjLeftIdx j)).ne'
  have hy_ne := (laguerreNode_pos n (adjRightIdx j)).ne'
  have hsum_ne :=
    (add_pos (laguerreNode_pos n (adjLeftIdx j)) (laguerreNode_pos n (adjRightIdx j))).ne'
  have hsub_ne := sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  dsimp only [n, x, y] at hx_ne hy_ne hsum_ne hsub_ne ⊢
  field_simp; ring

private lemma kernelMeasure_C_mul (lam : ℝ) {c : ℝ} (hc : c ≠ 0) (a : ℝ[X]) :
    kernelMeasure lam (Polynomial.C c * a) = kernelMeasure lam a := by
  rw [kernelMeasure_def, kernelMeasure_def]
  congr 1; ext u; rw [kernel_C_mul lam hc a u]

private lemma isOpt_optPairPoly (m : ℕ) :
    let d := deletedPairPoly (m + 2) (adjLeftIdx (optPairIdx m)) (adjRightIdx (optPairIdx m))
    d ≠ 0 ∧ d.natDegree ≤ m ∧ ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → scvObj d ≤ scvObj b := by
  obtain ⟨hne, hdeg, _, hmin⟩ :=
    isMin_deletedPairPoly_of_adjGap_eq m (optPairIdx m) (optPairIdx_spec m) one_ne_zero
  rw [Polynomial.C_1, one_mul] at hne hdeg hmin
  exact ⟨hne, hdeg.le, hmin⟩

/-- Mean scaling limit of the optimal unit-damping randomizer for any sequence of global
optimizers `a_star`: `E[T_m^*] / (m + 2) → 2` as `m → ∞`. -/
theorem tendsto_integral_id_kernelMeasure_one_div {a_star : ℕ → ℝ[X]}
    (ha : ∀ m, a_star m ≠ 0) (hadeg : ∀ m, (a_star m).natDegree ≤ m)
    (hmin : ∀ m b, b ≠ 0 → b.natDegree ≤ m → scvObj (a_star m) ≤ scvObj b) :
    Filter.Tendsto (fun m : ℕ ↦ (∫ u, u ∂kernelMeasure 1 (a_star m)) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 2) := by
  choose j C hC _ ha_eq hadj _ using fun m ↦
    (optimal_kernel_structure (ha m) (hadeg m) (hmin m)).2.2
  let x : ℕ → ℝ := fun m ↦ laguerreNode (m + 2) (adjLeftIdx (j m))
  let y : ℕ → ℝ := fun m ↦ laguerreNode (m + 2) (adjRightIdx (j m))
  have hx_lim := tendsto_optVar_left_div j hadj
  have hy_lim := tendsto_optVar_right_div j hadj
  have hquot : Filter.Tendsto
      (fun m : ℕ ↦ 2 * (x m / ((m : ℝ) + 2)) * (y m / ((m : ℝ) + 2)) /
        (x m / ((m : ℝ) + 2) + y m / ((m : ℝ) + 2)))
      Filter.atTop (𝓝 (2 * 2 * 2 / (2 + 2))) :=
    ((hx_lim.const_mul 2).mul hy_lim).div (hx_lim.add hy_lim) (by norm_num)
  rw [show (2 : ℝ) * 2 * 2 / (2 + 2) = 2 by norm_num] at hquot
  refine hquot.congr fun m ↦ ?_
  have hint_eq : ∫ u, u ∂kernelMeasure 1 (a_star m) = 2 * x m * y m / (x m + y m) := by
    rw [ha_eq m]; exact integral_id_kernelMeasure_one_optimal m (j m) (hC m)
  rw [hint_eq]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hxy_ne := (add_pos (laguerreNode_pos (m + 2) (adjLeftIdx (j m)))
    (laguerreNode_pos (m + 2) (adjRightIdx (j m)))).ne'
  dsimp only [x, y]; field_simp

/-- Mean scaling limit of `optUnitMeasure`: `E[T_m^*] / (m + 2) → 2` as `m → ∞`. -/
theorem tendsto_integral_id_optUnitMeasure_div :
    Filter.Tendsto (fun m : ℕ ↦ (∫ u, u ∂optUnitMeasure m) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 2) :=
  tendsto_integral_id_kernelMeasure_one_div
    (fun m ↦ (isOpt_optPairPoly m).1) (fun m ↦ (isOpt_optPairPoly m).2.1)
    (fun m ↦ (isOpt_optPairPoly m).2.2)

/-- Variance limit of the optimal unit-damping randomizer for any sequence of global optimizers
`a_star`: `Var(T_m^*) → π^2` as `m → ∞`. -/
theorem tendsto_variance_kernelMeasure_one {a_star : ℕ → ℝ[X]}
    (ha : ∀ m, a_star m ≠ 0) (hadeg : ∀ m, (a_star m).natDegree ≤ m)
    (hmin : ∀ m b, b ≠ 0 → b.natDegree ≤ m → scvObj (a_star m) ≤ scvObj b) :
    Filter.Tendsto (fun m : ℕ ↦ ProbabilityTheory.variance id (kernelMeasure 1 (a_star m)))
      Filter.atTop (𝓝 (Real.pi ^ 2)) := by
  choose j C hC _ ha_eq hadj _ using fun m ↦
    (optimal_kernel_structure (ha m) (hadeg m) (hmin m)).2.2
  let x : ℕ → ℝ := fun m ↦ laguerreNode (m + 2) (adjLeftIdx (j m))
  let y : ℕ → ℝ := fun m ↦ laguerreNode (m + 2) (adjRightIdx (j m))
  have hx_lim := tendsto_optVar_left_div j hadj
  have hy_lim := tendsto_optVar_right_div j hadj
  have hsub_lim := tendsto_optVar_sub j hadj
  have hprod : Filter.Tendsto
      (fun m : ℕ ↦
        ((x m / ((m : ℝ) + 2)) * (y m / ((m : ℝ) + 2)) /
          (x m / ((m : ℝ) + 2) + y m / ((m : ℝ) + 2)) ^ 2) *
        (y m - x m) ^ 2)
      Filter.atTop (𝓝 ((2 * 2 / (2 + 2) ^ 2) * (2 * Real.pi) ^ 2)) :=
    ((hx_lim.mul hy_lim).div ((hx_lim.add hy_lim).pow 2) (by norm_num)).mul (hsub_lim.pow 2)
  rw [show (2 * 2 / (2 + 2) ^ 2) * (2 * Real.pi) ^ 2 = Real.pi ^ 2 by ring] at hprod
  refine hprod.congr fun m ↦ ?_
  rw [ha_eq m, kernelMeasure_C_mul 1 (hC m), variance_kernelMeasure_one_optimal m (j m)]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hxy_ne := (add_pos (laguerreNode_pos (m + 2) (adjLeftIdx (j m)))
    (laguerreNode_pos (m + 2) (adjRightIdx (j m)))).ne'
  dsimp only [x, y]; field_simp

/-- Variance limit of `optUnitMeasure`: `Var(T_m^*) → π^2` as `m → ∞`. -/
theorem tendsto_variance_optUnitMeasure :
    Filter.Tendsto (fun m : ℕ ↦ ProbabilityTheory.variance id (optUnitMeasure m))
      Filter.atTop (𝓝 (Real.pi ^ 2)) :=
  tendsto_variance_kernelMeasure_one
    (fun m ↦ (isOpt_optPairPoly m).1) (fun m ↦ (isOpt_optPairPoly m).2.1)
    (fun m ↦ (isOpt_optPairPoly m).2.2)

/-- Second-moment concentration identity `E[(U_m^* - 1)^2] = optVar m` for any degree-`m` global
optimizer `a_star`. -/
theorem integral_sq_sub_one_kernelMeasure_centerRate {m : ℕ} {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → scvObj a_star ≤ scvObj b) :
    ∫ u, (u - 1) ^ 2 ∂kernelMeasure (centerRate a_star) a_star = optVar m := by
  have hprob : IsProbabilityMeasure (kernelMeasure (centerRate a_star) a_star) :=
    isProbabilityMeasure_kernelMeasure (centerRate_pos ha) ha
  have hmean := integral_id_kernelMeasure_centerRate ha
  have hvar : ProbabilityTheory.variance id (kernelMeasure (centerRate a_star) a_star) =
      ∫ u, (u - 1) ^ 2 ∂kernelMeasure (centerRate a_star) a_star := by
    rw [variance_eq_integral aemeasurable_id]
    change ∫ ω, (ω - ∫ x, x ∂kernelMeasure (centerRate a_star) a_star) ^ 2
      ∂kernelMeasure (centerRate a_star) a_star = _
    rw [hmean]
  rw [← hvar, variance_kernelMeasure_centerRate ha]
  exact (optimal_kernel_structure ha hadeg hmin).2.2.choose_spec.choose_spec.2.2.2.2

/-- Second-moment concentration identity `E[(U_m^* - 1)^2] = optVar m` for `optMeanOneMeasure`. -/
theorem integral_sq_sub_one_optMeanOneMeasure (m : ℕ) :
    ∫ u, (u - 1) ^ 2 ∂optMeanOneMeasure m = optVar m :=
  integral_sq_sub_one_kernelMeasure_centerRate (isOpt_optPairPoly m).1
    (isOpt_optPairPoly m).2.1 (isOpt_optPairPoly m).2.2

/-- Concentration in mean square `E[(U_m^* - 1)^2] → 0` for any sequence of global optimizers
`a_star`. -/
theorem tendsto_integral_sq_sub_one_kernelMeasure_centerRate {a_star : ℕ → ℝ[X]}
    (ha : ∀ m, a_star m ≠ 0) (hadeg : ∀ m, (a_star m).natDegree ≤ m)
    (hmin : ∀ m b, b ≠ 0 → b.natDegree ≤ m → scvObj (a_star m) ≤ scvObj b) :
    Filter.Tendsto
      (fun m : ℕ ↦ ∫ u, (u - 1) ^ 2 ∂kernelMeasure (centerRate (a_star m)) (a_star m))
      Filter.atTop (𝓝 0) := by
  refine tendsto_optVar.congr fun m ↦ ?_
  exact (integral_sq_sub_one_kernelMeasure_centerRate (ha m) (hadeg m) (hmin m)).symm

/-- Concentration in mean square of `optMeanOneMeasure`: `E[(U_m^* - 1)^2] → 0` as `m → ∞`. -/
theorem tendsto_integral_sq_sub_one_optMeanOneMeasure :
    Filter.Tendsto (fun m : ℕ ↦ ∫ u, (u - 1) ^ 2 ∂optMeanOneMeasure m)
      Filter.atTop (𝓝 0) :=
  tendsto_integral_sq_sub_one_kernelMeasure_centerRate
    (fun m ↦ (isOpt_optPairPoly m).1) (fun m ↦ (isOpt_optPairPoly m).2.1)
    (fun m ↦ (isOpt_optPairPoly m).2.2)

private lemma measurable_kernel' (lam : ℝ) (a : ℝ[X]) : Measurable (kernel lam a) := by
  rw [funext (kernel_def lam a)]
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have ha_meas : Measurable (fun u : ℝ ↦ a.eval (lam * u)) :=
    (a.continuous.comp (continuous_const.mul continuous_id)).measurable
  fun_prop

private lemma integrable_kernelMeasure_of_measurable {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ[X]) {g : ℝ → ℝ} (_hg : Measurable g)
    (hint : IntegrableOn (fun u : ℝ ↦ kernel lam a u * g u) (Set.Ioi 0)) :
    Integrable g (kernelMeasure lam a) := by
  rw [kernelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_kernel' lam a).aemeasurable (ae_of_all _ (kernel_nonneg hlam.le a))]
  simp only [smul_eq_mul]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨(integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio 0) volume).congr_fun
    (fun u (hu : u < 0) ↦ by dsimp only; rw [kernel_def, ite_eq_right (not_le.mpr hu), zero_mul])
    measurableSet_Iio, hint⟩

private lemma integrable_sq_kernelMeasure_pos {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    Integrable (fun u : ℝ ↦ u ^ 2) (kernelMeasure lam a) := by
  refine integrable_kernelMeasure_of_measurable hlam a (by fun_prop) ?_
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ (lam * u) ^ 2 * Real.exp (-(lam * u)) * (a.eval (lam * u)) ^ 2) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff
      (fun z : ℝ ↦ z ^ 2 * Real.exp (-z) * (a.eval z) ^ 2) 0 hlam, mul_zero]
    exact integrableOn_pow_mul_exp_neg_mul_sq 2 a
  refine IntegrableOn.congr_fun (hint_u.const_mul (1 / (lam * momentFunctional 0 a)))
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [kernel_def, ite_eq_left hu.le]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hQ_ne : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  field_simp

/-- Chebyshev tail bound for the optimal mean-one randomizer associated with any degree-`m` global
optimizer `a_star`. -/
theorem meas_abs_sub_one_gt_kernelMeasure_centerRate_le_optVar {m : ℕ} {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → scvObj a_star ≤ scvObj b)
    {ε : ℝ} (hε : 0 < ε) :
    (kernelMeasure (centerRate a_star) a_star { u : ℝ | ε < |u - 1| }).toReal ≤
      optVar m / ε ^ 2 := by
  set μ := kernelMeasure (centerRate a_star) a_star
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_kernelMeasure (centerRate_pos ha) ha
  have hint_id : Integrable (fun u : ℝ ↦ u) μ :=
    Integrable.of_integral_ne_zero
      (by rw [integral_id_kernelMeasure_centerRate ha]; exact one_ne_zero)
  have hint_sq : Integrable (fun u : ℝ ↦ (u - 1) ^ 2) μ := by
    rw [show (fun u : ℝ ↦ (u - 1) ^ 2) = fun u : ℝ ↦ u ^ 2 - 2 * u + 1 by ext u; ring]
    exact ((integrable_sq_kernelMeasure_pos (centerRate_pos ha) ha).sub
      (hint_id.const_mul 2)).add (integrable_const 1)
  have hcheb := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun u : ℝ ↦ sq_nonneg (u - 1)) hint_sq (ε ^ 2)
  rw [integral_sq_sub_one_kernelMeasure_centerRate ha hadeg hmin] at hcheb
  have hsub : { u : ℝ | ε < |u - 1| } ⊆ { u : ℝ | ε ^ 2 ≤ (u - 1) ^ 2 } := fun u hu ↦ by
    rw [Set.mem_ofPred_eq] at hu ⊢; rw [← sq_abs (u - 1)]
    exact pow_le_pow_left₀ hε.le hu.le 2
  have hmeas_le := ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _)
    (MeasureTheory.measure_mono hsub)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀' hε2]
  exact (mul_le_mul_of_nonneg_left hmeas_le hε2.le).trans hcheb

/-- Chebyshev tail bound for `optMeanOneMeasure`. -/
theorem meas_abs_sub_one_gt_le_optVar (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (optMeanOneMeasure m { u : ℝ | ε < |u - 1| }).toReal ≤ optVar m / ε ^ 2 :=
  meas_abs_sub_one_gt_kernelMeasure_centerRate_le_optVar (isOpt_optPairPoly m).1
    (isOpt_optPairPoly m).2.1 (isOpt_optPairPoly m).2.2 hε

/-- Concentration in probability of the optimal mean-one randomizer for any sequence of global
optimizers `a_star`. -/
theorem tendsto_meas_abs_sub_one_gt_kernelMeasure_centerRate {a_star : ℕ → ℝ[X]}
    (ha : ∀ m, a_star m ≠ 0) (hadeg : ∀ m, (a_star m).natDegree ≤ m)
    (hmin : ∀ m b, b ≠ 0 → b.natDegree ≤ m → scvObj (a_star m) ≤ scvObj b)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (kernelMeasure (centerRate (a_star m)) (a_star m) { u : ℝ | ε < |u - 1| }).toReal)
      Filter.atTop (𝓝 0) := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦ optVar m / ε ^ 2) Filter.atTop (𝓝 0) := by
    simpa using tendsto_optVar.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun m ↦ meas_abs_sub_one_gt_kernelMeasure_centerRate_le_optVar (ha m) (hadeg m) (hmin m) hε)

/-- Concentration in probability of `optMeanOneMeasure`. -/
theorem tendsto_meas_abs_sub_one_gt_optMeanOneMeasure {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun m : ℕ ↦ (optMeanOneMeasure m { u : ℝ | ε < |u - 1| }).toReal)
      Filter.atTop (𝓝 0) :=
  tendsto_meas_abs_sub_one_gt_kernelMeasure_centerRate
    (fun m ↦ (isOpt_optPairPoly m).1) (fun m ↦ (isOpt_optPairPoly m).2.1)
    (fun m ↦ (isOpt_optPairPoly m).2.2) hε

/-! ### Section 2: Worst-Case Approximation Rate and Non-Vacuity Benchmarks -/

private lemma integral_kernelMeasure_eq_randomizationOp {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ[X])
    (h : ℝ → ℝ) (t₀ : ℝ) :
    ∫ u, h (t₀ * u) ∂kernelMeasure lam a = randomizationOp (kernel lam a) h t₀ := by
  rw [kernelMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (measurable_kernel' lam a).aemeasurable
      (ae_of_all _ (kernel_nonneg hlam a))]
  simp only [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0),
    integral_Ici_eq_integral_Ioi]
  · rw [randomizationOp_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _
  · intro u hu
    rw [Set.mem_Ici, not_le] at hu
    rw [kernel_def, ite_eq_right (not_le.mpr hu), zero_mul]

private lemma ae_nonneg_kernelMeasure (lam : ℝ) (a : ℝ[X]) :
    ∀ᵐ u ∂kernelMeasure lam a, 0 ≤ u := by
  rw [MeasureTheory.ae_iff]
  change kernelMeasure lam a {u : ℝ | ¬ 0 ≤ u} = 0
  rw [show {u : ℝ | ¬ 0 ≤ u} = Set.Iio (0 : ℝ) by ext u; simp [not_le], kernelMeasure_def,
    MeasureTheory.withDensity_apply _ measurableSet_Iio]
  exact MeasureTheory.setLIntegral_eq_zero measurableSet_Iio fun u (hu : u < 0) ↦ by
    simp [kernel_def, ite_eq_right (not_le.mpr hu)]

/-- Exact worst-case approximation error over `C^2([0, ∞))` functions with `‖h''‖_∞ ≤ 1` for the
mean-one randomization operator associated with any degree-`m` global optimizer `a_star`. -/
theorem worstCaseError_kernel_centerRate {m : ℕ} {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → scvObj a_star ≤ scvObj b)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    sSup { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
      v = |randomizationOp (kernel (centerRate a_star) a_star) h t₀ - h t₀| } =
      t₀ ^ 2 / 2 * optVar m := by
  set μ := kernelMeasure (centerRate a_star) a_star
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_kernelMeasure (centerRate_pos ha) ha
  have hvar : ProbabilityTheory.variance id μ = optVar m := by
    rw [variance_kernelMeasure_centerRate ha]
    exact (optimal_kernel_structure ha hadeg hmin).2.2.choose_spec.choose_spec.2.2.2.2
  have hset :
      { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
        (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
        v = |randomizationOp (kernel (centerRate a_star) a_star) h t₀ - h t₀| } =
      { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
        (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
        v = |∫ u, h (t₀ * u) ∂μ - h t₀| } := by
    ext v; simp only [Set.mem_ofPred_eq, μ,
      integral_kernelMeasure_eq_randomizationOp (centerRate_pos ha).le a_star]
  rw [hset]
  exact (sSup_abs_integral_sub_eq_variance (μ := μ) (U := fun u : ℝ ↦ u)
    aemeasurable_id (ae_nonneg_kernelMeasure (centerRate a_star) a_star)
    (integral_id_kernelMeasure_centerRate ha)
    (integrable_sq_kernelMeasure_pos (centerRate_pos ha) ha) ht₀).trans (by rw [← hvar]; rfl)

/-- Exact worst-case approximation error of `optMeanOneKernel m (optPairIdx m)`. -/
theorem worstCaseError_optMeanOneKernel (m : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    sSup { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
      v = |randomizationOp (optMeanOneKernel m (optPairIdx m)) h t₀ - h t₀| } =
      t₀ ^ 2 / 2 * optVar m :=
  worstCaseError_kernel_centerRate (isOpt_optPairPoly m).1
    (isOpt_optPairPoly m).2.1 (isOpt_optPairPoly m).2.2 ht₀

/-- Sharp quadratic convergence rate `m^2 * ((t₀^2 / 2) * optVar m) → t₀^2 * π^2 / 8`. -/
theorem tendsto_sq_mul_worstCaseError_optMeanOneKernel {t₀ : ℝ} :
    Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (t₀ ^ 2 / 2 * optVar m))
      Filter.atTop (𝓝 (t₀ ^ 2 * Real.pi ^ 2 / 8)) := by
  have h1 := tendsto_sq_mul_optVar.const_mul (t₀ ^ 2 / 2)
  rw [show (t₀ ^ 2 / 2) * (Real.pi ^ 2 / 4) = t₀ ^ 2 * Real.pi ^ 2 / 8 by ring] at h1
  exact h1.congr fun m ↦ by ring

/-- Sharp quadratic convergence rate of the worst-case supremum error over `C^2([0, ∞))`
functions with `‖h''‖_∞ ≤ 1` for any sequence of global optimizers `a_star`. -/
theorem tendsto_sq_mul_sSup_worstCaseError_kernel_centerRate {a_star : ℕ → ℝ[X]}
    (ha : ∀ m, a_star m ≠ 0) (hadeg : ∀ m, (a_star m).natDegree ≤ m)
    (hmin : ∀ m b, b ≠ 0 → b.natDegree ≤ m → scvObj (a_star m) ≤ scvObj b)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        sSup { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
          (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
          v = |randomizationOp (kernel (centerRate (a_star m)) (a_star m)) h t₀ - h t₀| })
      Filter.atTop (𝓝 (t₀ ^ 2 * Real.pi ^ 2 / 8)) :=
  tendsto_sq_mul_worstCaseError_optMeanOneKernel.congr
    fun m ↦ by rw [worstCaseError_kernel_centerRate (ha m) (hadeg m) (hmin m) ht₀]

/-- Sharp quadratic convergence rate of the worst-case supremum error for `optMeanOneKernel`. -/
theorem tendsto_sq_mul_sSup_worstCaseError_optMeanOneKernel {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        sSup { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
          (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
          v = |randomizationOp (optMeanOneKernel m (optPairIdx m)) h t₀ - h t₀| })
      Filter.atTop (𝓝 (t₀ ^ 2 * Real.pi ^ 2 / 8)) :=
  tendsto_sq_mul_worstCaseError_optMeanOneKernel.congr
    fun m ↦ by rw [worstCaseError_optMeanOneKernel m ht₀]

private lemma eval_genLaguerre_zero_three' (x : ℝ) :
    (Polynomial.genLaguerre ℝ 0 3).eval x = 1 - 3 * x + 3 / 2 * x ^ 2 - 1 / 6 * x ^ 3 := by
  have h2 := congrArg (Polynomial.eval x) (Polynomial.genLaguerre_mul_add_two ℝ 0 0)
  simp only [CharP.cast_eq_zero, zero_add, mul_zero, Polynomial.genLaguerre_zero,
    Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one] at h2
  have h2_eq : (Polynomial.genLaguerre ℝ 0 2).eval x = 1 - 2 * x + 1 / 2 * x ^ 2 := by
    ring_nf at h2
    linarith
  have h3 := congrArg (Polynomial.eval x) (Polynomial.genLaguerre_mul_add_two ℝ 0 1)
  simp only [Nat.cast_one, add_zero, Polynomial.genLaguerre_one, zero_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3
  rw [h2_eq] at h3
  ring_nf at h3 ⊢
  linarith

private lemma laguerreNode_three_bounds :
    (1 / 4 : ℝ) < laguerreNode 3 ⟨0, by decide⟩ ∧ laguerreNode 3 ⟨0, by decide⟩ < 1 / 2 ∧
    (9 / 4 : ℝ) < laguerreNode 3 ⟨1, by decide⟩ ∧ laguerreNode 3 ⟨1, by decide⟩ < 5 / 2 ∧
    (6 : ℝ) < laguerreNode 3 ⟨2, by decide⟩ ∧ laguerreNode 3 ⟨2, by decide⟩ < 19 / 3 := by
  let a : Fin 3 → ℝ | ⟨0, _⟩ => 1 / 4 | ⟨1, _⟩ => 9 / 4 | ⟨2, _⟩ => 6
  let b : Fin 3 → ℝ | ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩ => 5 / 2 | ⟨2, _⟩ => 19 / 3
  have hex : ∀ i : Fin 3, ∃ y ∈ Set.Ioo (a i) (b i),
      (Polynomial.genLaguerre ℝ 0 3).eval y = 0 := fun i ↦ by
    have hcont := (Polynomial.genLaguerre ℝ 0 3).continuous.continuousOn (s := Set.Icc (a i) (b i))
    fin_cases i
    · refine intermediate_value_Ioo' (by norm_num) hcont ⟨?_, ?_⟩ <;>
        simp [a, b, eval_genLaguerre_zero_three'] <;> norm_num
    · refine intermediate_value_Ioo (by norm_num) hcont ⟨?_, ?_⟩ <;>
        simp [a, b, eval_genLaguerre_zero_three'] <;> norm_num
    · refine intermediate_value_Ioo' (by norm_num) hcont ⟨?_, ?_⟩ <;>
        simp [a, b, eval_genLaguerre_zero_three'] <;> norm_num
  choose y hy_Ioo hy_zero using hex
  have hroot : ∀ i : Fin 3, ∃ r : Fin 3, laguerreNode 3 r = y i := fun i ↦
    (mem_roots_laguerre_iff 3).mp
      ((Polynomial.mem_roots (Polynomial.genLaguerre_ne_zero ℝ 0 3)).mpr (hy_zero i))
  obtain ⟨r₀, hr₀⟩ := hroot ⟨0, by decide⟩
  obtain ⟨r₁, hr₁⟩ := hroot ⟨1, by decide⟩
  obtain ⟨r₂, hr₂⟩ := hroot ⟨2, by decide⟩
  have hy01 : y ⟨0, by decide⟩ < y ⟨1, by decide⟩ := by
    dsimp only [a, b] at *; linarith [(hy_Ioo ⟨0, by decide⟩).2, (hy_Ioo ⟨1, by decide⟩).1]
  have hy12 : y ⟨1, by decide⟩ < y ⟨2, by decide⟩ := by
    dsimp only [a, b] at *; linarith [(hy_Ioo ⟨1, by decide⟩).2, (hy_Ioo ⟨2, by decide⟩).1]
  have h01 : (r₀ : ℕ) < (r₁ : ℕ) :=
    (strictMono_laguerreNode 3).lt_iff_lt.mp (by rw [hr₀, hr₁]; exact hy01)
  have h12 : (r₁ : ℕ) < (r₂ : ℕ) :=
    (strictMono_laguerreNode 3).lt_iff_lt.mp (by rw [hr₁, hr₂]; exact hy12)
  have h2lt : (r₂ : ℕ) < 3 := r₂.isLt
  have hr0_eq : r₀ = ⟨0, by decide⟩ := Fin.ext (show (r₀ : ℕ) = 0 by omega)
  have hr1_eq : r₁ = ⟨1, by decide⟩ := Fin.ext (show (r₁ : ℕ) = 1 by omega)
  have hr2_eq : r₂ = ⟨2, by decide⟩ := Fin.ext (show (r₂ : ℕ) = 2 by omega)
  have h0 := hy_Ioo ⟨0, by decide⟩
  have h1 := hy_Ioo ⟨1, by decide⟩
  have h2 := hy_Ioo ⟨2, by decide⟩
  rw [← hr₀, hr0_eq] at h0; rw [← hr₁, hr1_eq] at h1; rw [← hr₂, hr2_eq] at h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-- Non-vacuity benchmark at degree `m = 0`: unit optimal variance, unique minimizing index,
unit centering rate, and unit-rate exponential specialization. -/
theorem asymptotics_benchmark_zero :
    optVar 0 = 1 ∧
      optPairIdx 0 = ⟨0, by decide⟩ ∧
      optCenterRate 0 (optPairIdx 0) = 1 ∧
      (∀ u : ℝ, optMeanOneKernel 0 (optPairIdx 0) u = if 0 ≤ u then Real.exp (-u) else 0) ∧
      (∫ u, u ∂optMeanOneMeasure 0 = 1) ∧
      ProbabilityTheory.variance id (optMeanOneMeasure 0) = 1 := by
  refine ⟨optVar_zero, Fin.ext (by omega), optCenterRate_zero _,
    optMeanOneKernel_zero_eq_exp _, ?_, ?_⟩
  · rw [optMeanOneMeasure_def]; exact integral_id_kernelMeasure_optMeanOneKernel 0 (optPairIdx 0)
  · rw [optMeanOneMeasure_def,
      variance_kernelMeasure_optMeanOneKernel_eq_optVar 0 (optPairIdx 0) (optPairIdx_spec 0),
      optVar_zero]

/-- Non-vacuity benchmark at degree `m = 1`: exhibits the explicit degree-1 polynomial
`a₁ = X - C (laguerreNode 3 ⟨0, _⟩)` realizing `optVar 1`, verifying `a₁ ≠ 0`, `a₁.natDegree = 1`,
`optVar 1 < 1 / 3` (strictly below the order-3 Erlang variance), and nonnegativity of the shifted
quadratic form on `P_1`. -/
theorem asymptotics_benchmark_one :
    let j₁ : Fin ((1 + 2) - 1) := ⟨1, by decide⟩
    let a₁ : ℝ[X] := Polynomial.X - Polynomial.C (laguerreNode 3 ⟨0, by decide⟩)
    a₁ ≠ 0 ∧
      a₁.natDegree = 1 ∧
      optPairIdx 1 = j₁ ∧
      scvObj a₁ = optVar 1 ∧
      (∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 1 → scvObj a₁ ≤ scvObj b) ∧
      optVar 1 < 1 / 3 ∧
      (∀ b : ℝ[X], b.natDegree ≤ 1 →
        0 ≤ shiftedQuadForm 3 (adjLeftIdx j₁) (adjRightIdx j₁) b) := by
  intro j₁ a₁
  obtain ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩ := laguerreNode_three_bounds
  set x₀ := laguerreNode 3 ⟨0, by decide⟩
  set x₁ := laguerreNode 3 ⟨1, by decide⟩
  set x₂ := laguerreNode 3 ⟨2, by decide⟩
  let j₀ : Fin ((1 + 2) - 1) := ⟨0, by decide⟩
  have hgap0_gt : (1 / 3 : ℝ) < adjGap 3 j₀ := by
    rw [adjGap_def, show adjLeftIdx j₀ = ⟨0, by decide⟩ from rfl,
      show adjRightIdx j₀ = ⟨1, by decide⟩ from rfl]
    simp_rw [← laguerreNode_def]
    change (1 / 3 : ℝ) < (x₁ - x₀) ^ 2 / (4 * x₀ * x₁)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [show (49 / 16 : ℝ) < (x₁ - x₀) ^ 2 by nlinarith,
      show 4 * x₀ * x₁ < 5 by nlinarith]
  have hgap1_lt : adjGap 3 j₁ < 1 / 3 := by
    rw [adjGap_def, show adjLeftIdx j₁ = ⟨1, by decide⟩ from rfl,
      show adjRightIdx j₁ = ⟨2, by decide⟩ from rfl]
    simp_rw [← laguerreNode_def]
    change (x₂ - x₁) ^ 2 / (4 * x₁ * x₂) < 1 / 3
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show (x₂ - x₁) ^ 2 < 2401 / 144 by nlinarith,
      show 54 < 4 * x₁ * x₂ by nlinarith]
  have hj_eq : optPairIdx 1 = j₁ := by
    have hlt_0 : adjGap 3 (optPairIdx 1) < adjGap 3 j₀ :=
      (optPairIdx_spec 1).symm ▸ (minAdjGap_le (by decide) j₁).trans_lt (hgap1_lt.trans hgap0_gt)
    rcases h : optPairIdx 1 with ⟨k, hk⟩
    interval_cases k
    · exact absurd ((Fin.ext (congrArg Fin.val h) : optPairIdx 1 = j₀) ▸ hlt_0) (lt_irrefl _)
    · rfl
  have hadj1 : adjGap (1 + 2) j₁ = minAdjGap (1 + 2) := hj_eq ▸ optPairIdx_spec 1
  have ha₁_eq : a₁ =
      Polynomial.C (-6 : ℝ) * deletedPairPoly (1 + 2) (adjLeftIdx j₁) (adjRightIdx j₁) := by
    refine mul_left_cancel₀ (quadPairPoly_ne_zero 3 (adjLeftIdx j₁) (adjRightIdx j₁)) ?_
    change quadPairPoly 3 (adjLeftIdx j₁) (adjRightIdx j₁) * a₁ =
      quadPairPoly 3 (adjLeftIdx j₁) (adjRightIdx j₁) *
        (Polynomial.C (-6 : ℝ) * deletedPairPoly 3 (adjLeftIdx j₁) (adjRightIdx j₁))
    rw [mul_left_comm, quadPairPoly_mul_deletedPairPoly (adjLeftIdx_lt_adjRightIdx j₁).ne]
    have hmonic : monicLaguerre 3 = Polynomial.C (-6 : ℝ) * Polynomial.genLaguerre ℝ 0 3 := by
      rw [monicLaguerre_def]; norm_num
    have hnodal : monicLaguerre 3 = a₁ * quadPairPoly 3 (adjLeftIdx j₁) (adjRightIdx j₁) := by
      rw [monicLaguerre_eq_nodal 3, quadPairPoly_def,
        show adjLeftIdx j₁ = 1 from rfl, show adjRightIdx j₁ = 2 from rfl]
      exact (Fin.prod_univ_three _).trans (mul_assoc _ _ _)
    rw [← hmonic, hnodal, mul_comm]
  obtain ⟨ha_ne, ha_deg, hscv, hmin⟩ :=
    isMin_deletedPairPoly_of_adjGap_eq 1 j₁ hadj1 (by norm_num : (-6 : ℝ) ≠ 0)
  rw [← ha₁_eq] at ha_ne ha_deg hscv hmin
  exact ⟨ha_ne, ha_deg, hj_eq, hscv, hmin,
    by rw [optVar_eq_minAdjGap 1, ← hadj1]; exact hgap1_lt,
    fun b hb ↦ shiftedQuadForm_nonneg_of_succ_sub_two (by decide : 2 ≤ 3) rfl hb⟩

end Papers.arxiv_2608_29143

end
