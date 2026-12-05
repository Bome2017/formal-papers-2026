module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2606_29523.StabilityAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Experiment Models and Analytical Test Properties for SPIDeC

This module formalizes the analytical test models, exact solutions, invariance results,
equilibrium characterizations, and analytical performance metrics from Section 6 (Tests 1--5) of
`arXiv:2606.29523v1` under standard Lean axioms (omitting empirical MATLAB timings, error tables,
and plots):

1. **Test 1 (Replicator dynamics & EOC)**: `replicatorField`, the probability simplex
   `probSimplex` and relative interior `probSimplexInterior`, forward invariance of both sets
   under the replicator flow (`replicator_simplex_invariant`), exact closed-form trajectory
   `replicatorConstSol` for constant fitness (`isODESolutionOn_replicatorConstSol`,
   `replicatorConstSol_mem_probSimplexInterior`), `experimentalOrderOfConvergence`, and the
   4-species test parameters.
2. **Test 2 (Holling Type II predator--prey system)**: `hollingField` and unconditional positive
   forward invariance `isPositiveInvariant_hollingField` for `0 < ε` and `0 ≤ T`, together with
   the stiff oscillatory parameters and unconditional SPIDeC positivity.
3. **Test 3 (Diagonal linear semigroup reproduction)**: `test3DiagRates` and exact discrete
   semigroup reproduction `test3_exact_semigroup` via `spidecTrajectory_diagLinear_eq`, plus
   vanishing theoretical maximum error on the stiffest component and the `h * λ = -100` pairs.
4. **Test 4 (Nonlinear logarithmic contractivity system)**: `test4ContractField`, inward-pointing
   boundary lower bound `test4ContractField_inward_boundary`, positive forward invariance
   `isPositiveInvariant_test4ContractField` for `0 ≤ β < 1` and `0 ≤ T`, logarithmic contraction
   factor, and sweep distance gap.
5. **Test 5 (Chemotaxis PDE reaction systems & efficiency index)**: `mimuraTsujikawaReaction` and
   `mimuraTsujikawaEquilibrium_spec`, `momosReaction` and `momosEquilibrium_spec`, and the
   normalized efficiency index `normalizedEfficiencyIndex` with its bounds `0 < η ≤ 1`.

## Main declarations

* `Papers.arxiv_2606_29523.replicatorField`, `probSimplex`, `probSimplexInterior`,
  `replicator_simplex_invariant`, `replicatorConstSol`, `isODESolutionOn_replicatorConstSol`,
  `replicatorConstSol_mem_probSimplexInterior`, `experimentalOrderOfConvergence`: Test 1
  replicator system and EOC metric.
* `Papers.arxiv_2606_29523.hollingField`, `isPositiveInvariant_hollingField`: Test 2 Holling
  Type II predator--prey system and positive invariance.
* `Papers.arxiv_2606_29523.test3DiagRates`, `test3_exact_semigroup`,
  `test3_stiff_component_exact`: Test 3 diagonal linear system and exact semigroup preservation.
* `Papers.arxiv_2606_29523.test4ContractField`, `test4ContractField_inward_boundary`,
  `isPositiveInvariant_test4ContractField`: Test 4 nonlinear contractivity system.
* `Papers.arxiv_2606_29523.mimuraTsujikawaReaction`, `mimuraTsujikawaEquilibrium_spec`,
  `momosReaction`, `momosEquilibrium_spec`, `normalizedEfficiencyIndex`: Test 5 reaction
  equilibria and normalized efficiency index.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`), Section 6:
  - Test 1:
    `replicatorField`, `probSimplex`, `probSimplexInterior`, `replicator_simplex_invariant`,
    `replicatorConstSol`, `isODESolutionOn_replicatorConstSol`,
    `replicatorConstSol_mem_probSimplexInterior`, `experimentalOrderOfConvergence`.
  - Test 2: `hollingField`,
    `isPositiveInvariant_hollingField`.
  - Test 3: `test3DiagRates`, `test3_exact_semigroup`,
    `test3_stiff_component_exact`, `test3StiffPairs`.
  - Test 4: `test4ContractField`,
    `test4ContractField_inward_boundary`, `isPositiveInvariant_test4ContractField`,
    `logContractionFactor`, `sweepDistanceGap`.
  - Test 5:
    `mimuraTsujikawaReaction`, `mimuraTsujikawaEquilibrium`, `mimuraTsujikawaEquilibrium_spec`,
    `momosReaction`, `momosEquilibrium`, `momosEquilibrium_spec`,
    `normalizedEfficiencyIndex`, `normalizedEfficiencyIndex_pos`,
    `normalizedEfficiencyIndex_le_one`.

## Formalization Notes

None in the analytical test models and claims formalized from Section 6.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset Filter
open scoped Topology

/-! ### Shared Calculus Helpers for ODE Invariance -/

private lemma hasDerivAt_pi_of {ι : Type*} {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i : ι, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  have h : HasFDerivAt (fun s i ↦ f s i)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f' i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt
  simpa [ContinuousLinearMap.pi_apply, ContinuousLinearMap.smulRight_apply] using h.hasDerivAt

private lemma continuousOn_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {A : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma eq_const_on_Icc_of_hasDerivAt_zero {F : ℝ → ℝ} {T : ℝ}
    (hF_cont : ContinuousOn F (Set.Icc 0 T))
    (hF_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt F 0 s) :
    ∀ t ∈ Set.Icc 0 T, F t = F 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) ht_pos
      (hF_cont.mono (Set.Icc_subset_Icc_right ht.2))
      fun s hs ↦ hF_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hsub : (F t - F 0) / (t - 0) = 0 := hc.symm
    rw [sub_zero] at hsub
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right ht_pos.ne')

private lemma eq_mul_exp_integral_of_hasDerivAt_mul {y g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hy_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt y (y s * g s) s) :
    ∀ t ∈ Set.Icc 0 T, y t = y 0 * Real.exp (∫ s in (0 : ℝ)..t, g s) := by
  let I : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  let F : ℝ → ℝ := fun s ↦ y s * Real.exp (-I s)
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hint : MeasureTheory.IntegrableOn g (Set.uIcc 0 T) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hT]
      exact hg_cont.integrableOn_Icc
    simpa only [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) hint
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    hy_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hF_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt F 0 s := fun s hs ↦ by
    have hInt_s : IntervalIntegrable g MeasureTheory.volume 0 s :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hmeas : StronglyMeasurableAtFilter g (𝓝 s) MeasureTheory.volume :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hcont_at : ContinuousAt g s := hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hI_deriv : HasDerivAt I (g s) s :=
      intervalIntegral.integral_hasDerivAt_right hInt_s hmeas hcont_at
    have hexp_deriv : HasDerivAt (fun τ ↦ Real.exp (-I τ)) (Real.exp (-I s) * (-g s)) s :=
      hI_deriv.fun_neg.exp
    have hmul := (hy_deriv s hs).mul hexp_deriv
    refine hmul.congr_deriv ?_
    ring
  intro t ht
  have hFt : F t = F 0 := eq_const_on_Icc_of_hasDerivAt_zero hF_cont hF_deriv t ht
  dsimp only [F, I] at hFt
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hFt
  calc y t = y t * Real.exp (-∫ u in (0 : ℝ)..t, g u) * Real.exp (∫ u in (0 : ℝ)..t, g u) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y 0 * Real.exp (∫ u in (0 : ℝ)..t, g u) := by rw [hFt]

private lemma coord_hasDerivAt_of_isODESolutionOn {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T s : ℝ}
    (hy : IsODESolutionOn f y T) (hs : s ∈ Set.Ioo 0 T) (i : Fin N) :
    HasDerivAt (fun τ ↦ y τ i) (f (y s) i) s := by
  have hy_deriv : HasDerivAt y (f (y s)) s :=
    ((isODESolutionOn_iff.mp hy).2 s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    hy_deriv

/-! ### Test 1: Replicator Dynamics, Simplex Invariance, and EOC -/

/-- Replicator vector field `\label{eq:replicator}`:
`f_i(y) = y_i * (fit y i - ∑ j, y j * fit y j)`. -/
noncomputable def replicatorField {N : ℕ} (fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ y i * (fit y i - ∑ j : Fin N, y j * fit y j))

theorem replicatorField_def {N : ℕ} (fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    replicatorField fit y =
      WithLp.toLp 2 (fun i ↦ y i * (fit y i - ∑ j : Fin N, y j * fit y j)) := by rfl

@[simp, grind =]
theorem replicatorField_apply {N : ℕ} (fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    replicatorField fit y i = y i * (fit y i - ∑ j : Fin N, y j * fit y j) := by rfl

/-- Closed `(N - 1)`-dimensional probability simplex `Δ^{N-1} ⊆ EuclideanSpace ℝ (Fin N)`. -/
def probSimplex (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | (∀ i : Fin N, 0 ≤ y i) ∧ ∑ i : Fin N, y i = 1}

theorem probSimplex_def (N : ℕ) :
    probSimplex N =
      {y : EuclideanSpace ℝ (Fin N) | (∀ i : Fin N, 0 ≤ y i) ∧ ∑ i : Fin N, y i = 1} := by
  rfl

@[simp, grind =]
theorem mem_probSimplex_iff {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ probSimplex N ↔ (∀ i : Fin N, 0 ≤ y i) ∧ ∑ i : Fin N, y i = 1 := by rfl

/-- Relative interior `int(Δ^{N-1}) = Δ^{N-1} ∩ ℝ₊^N` of the probability simplex. -/
def probSimplexInterior (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  probSimplex N ∩ strictPosOrthant N

theorem probSimplexInterior_def (N : ℕ) :
    probSimplexInterior N = probSimplex N ∩ strictPosOrthant N := by rfl

@[simp, grind =]
theorem mem_probSimplexInterior_iff {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ probSimplexInterior N ↔ (∀ i : Fin N, 0 < y i) ∧ ∑ i : Fin N, y i = 1 := by
  constructor
  · rintro ⟨⟨_, hsum⟩, hy_pos⟩
    exact ⟨mem_strictPosOrthant_iff.mp hy_pos, hsum⟩
  · rintro ⟨hy_pos, hsum⟩
    exact ⟨⟨fun i ↦ (hy_pos i).le, hsum⟩, mem_strictPosOrthant_iff.mpr hy_pos⟩

theorem probSimplexInterior_subset_probSimplex (N : ℕ) :
    probSimplexInterior N ⊆ probSimplex N :=
  Set.inter_subset_left

theorem probSimplexInterior_subset_strictPosOrthant (N : ℕ) :
    probSimplexInterior N ⊆ strictPosOrthant N :=
  Set.inter_subset_right

/-- Exact exponential integrating-factor identity for each coordinate of a replicator
trajectory. -/
theorem replicator_coord_eq_mul_exp {N : ℕ}
    {fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy : IsODESolutionOn (replicatorField fit) y T)
    (hfit : ContinuousOn (fun t ↦ fit (y t)) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin N) :
    y t i =
      y 0 i * Real.exp (∫ s in (0 : ℝ)..t, fit (y s) i - ∑ j : Fin N, y s j * fit (y s) j) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy).1
  have hy_coord : ContinuousOn (fun s ↦ y s i) (Set.Icc 0 T) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy_cont
  have hfit_coord : ∀ j : Fin N, ContinuousOn (fun s ↦ fit (y s) j) (Set.Icc 0 T) := fun j ↦
    (continuous_apply j).comp_continuousOn hfit
  have hg_cont :
      ContinuousOn (fun s ↦ fit (y s) i - ∑ j : Fin N, y s j * fit (y s) j) (Set.Icc 0 T) := by
    refine (hfit_coord i).sub (continuousOn_sum_finset _ fun j _ ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hy_cont).mul (hfit_coord j)
  refine eq_mul_exp_integral_of_hasDerivAt_mul hT hy_coord hg_cont (fun s hs ↦ ?_) t ht
  simpa only [replicatorField_apply] using coord_hasDerivAt_of_isODESolutionOn hy hs i

/-- Conservation of total mass `∑ i, y_i(t) = 1` along any replicator solution starting on the
unit-sum hyperplane `∑ i, y_i(0) = 1`. -/
theorem replicator_sum_eq_one {N : ℕ}
    {fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy : IsODESolutionOn (replicatorField fit) y T)
    (hfit : ContinuousOn (fun t ↦ fit (y t)) (Set.Icc 0 T))
    (hsum₀ : ∑ i : Fin N, y 0 i = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i : Fin N, y t i = 1 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy).1
  have hfit_coord : ∀ j : Fin N, ContinuousOn (fun s ↦ fit (y s) j) (Set.Icc 0 T) := fun j ↦
    (continuous_apply j).comp_continuousOn hfit
  let S : ℝ → ℝ := fun s ↦ ∑ i : Fin N, y s i - 1
  let avg : ℝ → ℝ := fun s ↦ -(∑ j : Fin N, y s j * fit (y s) j)
  have hS_cont : ContinuousOn S (Set.Icc 0 T) :=
    (continuousOn_sum_finset _ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy_cont).sub continuousOn_const
  have havg_cont : ContinuousOn avg (Set.Icc 0 T) :=
    (continuousOn_sum_finset _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hy_cont).mul
        (hfit_coord j)).neg
  have hS_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt S (S s * avg s) s := fun s hs ↦ by
    have hsum_deriv : HasDerivAt (fun τ ↦ ∑ i : Fin N, y τ i)
        (∑ i : Fin N, y s i * (fit (y s) i - ∑ j : Fin N, y s j * fit (y s) j)) s := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      simpa only [replicatorField_apply] using coord_hasDerivAt_of_isODESolutionOn hy hs i
    refine (hsum_deriv.sub_const (1 : ℝ)).congr_deriv ?_
    simp only [S, avg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hSt := eq_mul_exp_integral_of_hasDerivAt_mul hT hS_cont havg_cont hS_deriv t ht
  have hS0 : S 0 = 0 := by simp [S, hsum₀]
  rw [hS0, zero_mul] at hSt
  exact sub_eq_zero.mp hSt

/-- Forward invariance of the closed probability simplex `probSimplex N` under the replicator
ODE `\label{eq:replicator}`. -/
theorem replicator_closed_simplex_invariant {N : ℕ}
    {fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy : IsODESolutionOn (replicatorField fit) y T)
    (hfit : ContinuousOn (fun t ↦ fit (y t)) (Set.Icc 0 T))
    (hy₀ : y 0 ∈ probSimplex N) :
    ∀ t ∈ Set.Icc 0 T, y t ∈ probSimplex N := by
  intro t ht
  rw [mem_probSimplex_iff] at hy₀ ⊢
  refine ⟨fun i ↦ ?_, replicator_sum_eq_one hy hfit hy₀.2 ht⟩
  rw [replicator_coord_eq_mul_exp hy hfit ht i]
  exact mul_nonneg (hy₀.1 i) (Real.exp_pos _).le

/-- Forward invariance of the probability simplex interior `probSimplexInterior N` under the
replicator ODE `\label{eq:replicator}`. -/
theorem replicator_simplex_invariant {N : ℕ}
    {fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy : IsODESolutionOn (replicatorField fit) y T)
    (hfit : ContinuousOn (fun t ↦ fit (y t)) (Set.Icc 0 T))
    (hy₀ : y 0 ∈ probSimplexInterior N) :
    ∀ t ∈ Set.Icc 0 T, y t ∈ probSimplexInterior N := by
  intro t ht
  rw [mem_probSimplexInterior_iff] at hy₀ ⊢
  refine ⟨fun i ↦ ?_, replicator_sum_eq_one hy hfit hy₀.2 ht⟩
  rw [replicator_coord_eq_mul_exp hy hfit ht i]
  exact mul_pos (hy₀.1 i) (Real.exp_pos _)

/-- For a continuous fitness map `fit`, `strictPosOrthant N` is forward invariant under
`replicatorField fit`. -/
theorem isPositiveInvariant_replicatorField {N : ℕ}
    {fit : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (hfit : Continuous fit) (T : ℝ) :
    IsPositiveInvariant (replicatorField fit) T := by
  rw [isPositiveInvariant_def]
  intro y₀ hy₀ y hy0 hy_ode t ht
  rw [mem_strictPosOrthant_iff] at hy₀ ⊢
  intro i
  have hfit_on : ContinuousOn (fun s ↦ fit (y s)) (Set.Icc 0 T) :=
    hfit.comp_continuousOn (isODESolutionOn_iff.mp hy_ode).1
  rw [replicator_coord_eq_mul_exp hy_ode hfit_on ht i, hy0]
  exact mul_pos (hy₀ i) (Real.exp_pos _)

/-- Exact closed-form solution `\label{eq:exact_sol}` of the constant-fitness replicator system:
`y_i(t) = y_i^0 * exp(fit_i * t) / ∑_j y_j^0 * exp(fit_j * t)`. -/
noncomputable def replicatorConstSol {N : ℕ} (fit : Fin N → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ y₀ i * Real.exp (fit i * t) / ∑ j : Fin N, y₀ j * Real.exp (fit j * t))

theorem replicatorConstSol_def {N : ℕ} (fit : Fin N → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    replicatorConstSol fit y₀ t =
      WithLp.toLp 2
        (fun i ↦ y₀ i * Real.exp (fit i * t) / ∑ j : Fin N, y₀ j * Real.exp (fit j * t)) := by
  rfl

@[simp, grind =]
theorem replicatorConstSol_apply {N : ℕ} (fit : Fin N → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) (i : Fin N) :
    replicatorConstSol fit y₀ t i =
      y₀ i * Real.exp (fit i * t) / ∑ j : Fin N, y₀ j * Real.exp (fit j * t) := by rfl

@[simp]
theorem replicatorConstSol_zero {N : ℕ} (fit : Fin N → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hsum : ∑ j : Fin N, y₀ j = 1) :
    replicatorConstSol fit y₀ 0 = y₀ := by
  ext i
  simp [hsum]

private lemma sum_mul_exp_pos_of_mem_probSimplex {N : ℕ} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ probSimplex N) (fit : Fin N → ℝ) (t : ℝ) :
    0 < ∑ j : Fin N, y₀ j * Real.exp (fit j * t) := by
  rw [mem_probSimplex_iff] at hy₀
  have hex_pos : ∃ j : Fin N, 0 < y₀ j := by
    by_contra! hle
    have hsum0 : ∑ j : Fin N, y₀ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hle j) (hy₀.1 j)
    linarith [hy₀.2]
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ y₀ j * Real.exp (fit j * t) :=
    fun j _ ↦ mul_nonneg (hy₀.1 j) (Real.exp_pos _).le
  exact lt_of_lt_of_le (mul_pos hj₀ (Real.exp_pos _))
    (Finset.single_le_sum hnonneg (Finset.mem_univ j₀))

/-- For `y₀ ∈ probSimplex N`, `replicatorConstSol fit y₀ t` stays in `probSimplex N` for all
`t : ℝ`. -/
theorem replicatorConstSol_mem_probSimplex {N : ℕ} (fit : Fin N → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ probSimplex N) (t : ℝ) :
    replicatorConstSol fit y₀ t ∈ probSimplex N := by
  have hD_pos : 0 < ∑ j : Fin N, y₀ j * Real.exp (fit j * t) :=
    sum_mul_exp_pos_of_mem_probSimplex hy₀ fit t
  rw [mem_probSimplex_iff] at hy₀ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [replicatorConstSol_apply]
    exact div_nonneg (mul_nonneg (hy₀.1 i) (Real.exp_pos _).le) hD_pos.le
  · simp_rw [replicatorConstSol_apply, ← Finset.sum_div]
    exact div_self hD_pos.ne'

/-- For `y₀ ∈ probSimplexInterior N`, `replicatorConstSol fit y₀ t` stays in
`probSimplexInterior N` for all `t : ℝ`. -/
theorem replicatorConstSol_mem_probSimplexInterior {N : ℕ} (fit : Fin N → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ probSimplexInterior N) (t : ℝ) :
    replicatorConstSol fit y₀ t ∈ probSimplexInterior N := by
  have hD_pos : 0 < ∑ j : Fin N, y₀ j * Real.exp (fit j * t) :=
    sum_mul_exp_pos_of_mem_probSimplex (probSimplexInterior_subset_probSimplex N hy₀) fit t
  rw [mem_probSimplexInterior_iff] at hy₀ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [replicatorConstSol_apply]
    exact div_pos (mul_pos (hy₀.1 i) (Real.exp_pos _)) hD_pos
  · simp_rw [replicatorConstSol_apply, ← Finset.sum_div]
    exact div_self hD_pos.ne'

/-- `replicatorConstSol fit y₀` solves the constant-fitness replicator ODE on `[0, T]` for every
`y₀ ∈ probSimplex N`. -/
theorem isODESolutionOn_replicatorConstSol {N : ℕ} (fit : Fin N → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ probSimplex N) (T : ℝ) :
    IsODESolutionOn (replicatorField (fun _ ↦ fit)) (replicatorConstSol fit y₀) T := by
  have hderiv : ∀ t : ℝ, HasDerivAt (replicatorConstSol fit y₀)
      (replicatorField (fun _ ↦ fit) (replicatorConstSol fit y₀ t)) t := fun t ↦ by
    let D : ℝ → ℝ := fun s ↦ ∑ j : Fin N, y₀ j * Real.exp (fit j * s)
    let D' : ℝ → ℝ := fun s ↦ ∑ j : Fin N, fit j * (y₀ j * Real.exp (fit j * s))
    have hD_pos : 0 < D t := sum_mul_exp_pos_of_mem_probSimplex hy₀ fit t
    have hterm_deriv : ∀ j : Fin N, HasDerivAt (fun s ↦ y₀ j * Real.exp (fit j * s))
        (fit j * (y₀ j * Real.exp (fit j * t))) t := fun j ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ fit j * s) (fit j) t := by
        simpa using (hasDerivAt_id t).const_mul (fit j)
      exact (harg.exp.const_mul (y₀ j)).congr_deriv (by ring)
    have hD_deriv : HasDerivAt D (D' t) t := HasDerivAt.fun_sum fun j _ ↦ hterm_deriv j
    have hpi : HasDerivAt
        (fun s (i : Fin N) ↦ y₀ i * Real.exp (fit i * s) / D s)
        (fun i : Fin N ↦
          replicatorField (fun _ ↦ fit) (replicatorConstSol fit y₀ t) i) t := by
      refine hasDerivAt_pi_of fun i ↦ ?_
      refine ((hterm_deriv i).div hD_deriv hD_pos.ne').congr_deriv ?_
      rw [replicatorField_apply]
      simp only [replicatorConstSol_apply]
      have hne : D t ≠ 0 := hD_pos.ne'
      have hsum_eq : (∑ j : Fin N, (y₀ j * Real.exp (fit j * t) / D t) * fit j) =
          D' t / D t := by
        simp only [D', div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq]
      dsimp only [D] at hne ⊢
      have hne' : (∑ x : Fin N, y₀ x * Real.exp (t * fit x)) ≠ 0 := by
        simpa only [mul_comm t] using hne
      field_simp [hne, hne']
    have hcomp := (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
    have hfun : ((EuclideanSpace.equiv (Fin N) ℝ).symm ∘
        fun s i ↦ y₀ i * Real.exp (fit i * s) / D s) = replicatorConstSol fit y₀ := by
      ext s i; rfl
    have hval : ((EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ replicatorField (fun _ ↦ fit) (replicatorConstSol fit y₀ t) i)) =
        replicatorField (fun _ ↦ fit) (replicatorConstSol fit y₀ t) := by
      ext i; rfl
    exact hval ▸ hfun ▸ hcomp
  rw [isODESolutionOn_iff]
  exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
    fun t _ ↦ (hderiv t).hasDerivWithinAt⟩

/-- Mean discrete `ℓ^∞` grid error `E(h) = (1 / N_t) ∑_{n=0}^{N_t} ‖y^n - y(t_n)‖_∞`. -/
noncomputable def gridMeanSupError {N : ℕ}
    (yNum yExact : ℕ → EuclideanSpace ℝ (Fin N)) (Nt : ℕ) : ℝ :=
  (1 / (Nt : ℝ)) * ∑ n ∈ Finset.range (Nt + 1), ‖(yNum n - yExact n).ofLp‖

/-- Experimental order of convergence `EOC = log_2(E(2h) / E(h))`. -/
noncomputable def experimentalOrderOfConvergence (e2h eh : ℝ) : ℝ :=
  Real.logb 2 (e2h / eh)

theorem experimentalOrderOfConvergence_def (e2h eh : ℝ) :
    experimentalOrderOfConvergence e2h eh = Real.logb 2 (e2h / eh) := by rfl

/-- Exact order recovery: if `E(h) = C * h ^ p` with `C > 0` and `h > 0`, then
`experimentalOrderOfConvergence (C * (2 * h) ^ p) (C * h ^ p) = p`. -/
theorem experimentalOrderOfConvergence_pow {C h : ℝ} (hC : 0 < C) (hh : 0 < h) (p : ℕ) :
    experimentalOrderOfConvergence (C * (2 * h) ^ p) (C * h ^ p) = (p : ℝ) := by
  rw [experimentalOrderOfConvergence_def]
  have hrat : (C * (2 * h) ^ p) / (C * h ^ p) = (2 : ℝ) ^ p := by
    rw [mul_pow]
    field_simp [hC.ne', (pow_pos hh p).ne']
  rw [hrat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Fitness vector `[15, 5, -10, 20]ᵀ` for Test 1. -/
def test1Fitness : Fin 4 → ℝ := ![15, 5, -10, 20]

/-- Initial condition `(1/40)[7, 11, 9, 13]ᵀ` for Test 1. -/
noncomputable def test1Init : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![7 / 40, 11 / 40, 9 / 40, 13 / 40]

theorem test1Init_mem_probSimplexInterior : test1Init ∈ probSimplexInterior 4 := by
  rw [mem_probSimplexInterior_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [test1Init]
  · simp only [Fin.sum_univ_four, test1Init]
    norm_num

theorem isODESolutionOn_test1 :
    IsODESolutionOn (replicatorField fun _ ↦ test1Fitness)
      (replicatorConstSol test1Fitness test1Init) 1 :=
  isODESolutionOn_replicatorConstSol test1Fitness
    (probSimplexInterior_subset_probSimplex 4 test1Init_mem_probSimplexInterior) 1

theorem test1_spidec_positive {M : ℕ} (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk n : ℕ) :
    spidecTrajectory (replicatorField fun _ ↦ test1Fitness) τ h Nk test1Init n ∈
      strictPosOrthant 4 :=
  spidecTrajectory_mem_strictPosOrthant _ τ h Nk
    (probSimplexInterior_subset_strictPosOrthant 4 test1Init_mem_probSimplexInterior) n

/-! ### Test 2: Holling Type II Predator--Prey System -/

/-- Holling Type II predator--prey vector field:
`f₁(y) = (a ε y₁ + (a - b) y₁ y₂) / (ε + y₂)`,
`f₂(y) = ((d - c) y₁ y₂ - c ε y₂) / (ε + y₁)`. -/
noncomputable def hollingField (a b c d ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(a * ε * y 0 + (a - b) * y 0 * y 1) / (ε + y 1),
    ((d - c) * y 0 * y 1 - c * ε * y 1) / (ε + y 0)]

theorem hollingField_def (a b c d ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hollingField a b c d ε y = WithLp.toLp 2 ![(a * ε * y 0 + (a - b) * y 0 * y 1) / (ε + y 1),
      ((d - c) * y 0 * y 1 - c * ε * y 1) / (ε + y 0)] := by rfl

@[simp, grind =]
theorem hollingField_apply_zero (a b c d ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hollingField a b c d ε y 0 = (a * ε * y 0 + (a - b) * y 0 * y 1) / (ε + y 1) := by rfl

@[simp, grind =]
theorem hollingField_apply_one (a b c d ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hollingField a b c d ε y 1 = ((d - c) * y 0 * y 1 - c * ε * y 1) / (ε + y 0) := by rfl

private lemma exists_first_nonpos_exit {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hy₀ : y 0 ∈ strictPosOrthant N)
    (ht_bad : ∃ t ∈ Set.Icc 0 T, ¬ y t ∈ strictPosOrthant N) :
    ∃ t₁ ∈ Set.Icc 0 T, 0 < t₁ ∧ (∀ s ∈ Set.Ico 0 t₁, y s ∈ strictPosOrthant N) ∧
      (∀ i : Fin N, 0 ≤ y t₁ i) ∧ (∃ i : Fin N, y t₁ i = 0) := by
  let S : Set ℝ := {s ∈ Set.Icc 0 T | ¬ y s ∈ strictPosOrthant N}
  have hS_ne : S.Nonempty := ht_bad
  have hS_closed_coord : ∀ i : Fin N,
      IsClosed {s ∈ Set.Icc 0 T | y s i ≤ 0} := fun i ↦ by
    have hcont_i : ContinuousOn (fun s ↦ y s i) (Set.Icc 0 T) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy_cont
    exact hcont_i.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_eq : S = ⋃ i : Fin N, {s ∈ Set.Icc 0 T | y s i ≤ 0} := by
    ext s
    simp [S, mem_strictPosOrthant_iff]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    refine IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T))
      (isClosed_iUnion_of_finite hS_closed_coord) ?_
    intro s hs
    rw [Set.mem_iUnion] at hs
    rcases hs with ⟨i, hi⟩
    exact hi.1
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_compact.sInf_mem hS_ne
  have ht₁_pos : 0 < t₁ := by
    have hle : 0 ≤ t₁ := ht₁_mem.1.1
    refine hle.lt_of_ne ?_
    intro h0
    rw [← h0] at ht₁_mem
    exact ht₁_mem.2 hy₀
  have hico_pos : ∀ s ∈ Set.Ico 0 t₁, y s ∈ strictPosOrthant N := by
    intro s hs
    by_contra hs_bad
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hs_bad⟩
    exact absurd (csInf_le hS_compact.bddBelow hs_mem) (not_le_of_gt hs.2)
  have hnonneg : ∀ i : Fin N, 0 ≤ y t₁ i := fun i ↦ by
    have : (𝓝[Set.Ico 0 t₁] t₁).NeBot := right_nhdsWithin_Ico_neBot ht₁_pos
    have hsub : Set.Ico 0 t₁ ⊆ Set.Icc 0 T :=
      fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩
    have hcont_i : ContinuousWithinAt (fun s ↦ y s i) (Set.Ico 0 t₁) t₁ :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy_cont t₁
        ht₁_mem.1).mono hsub
    have hev : ∀ᶠ s in 𝓝[Set.Ico 0 t₁] t₁, 0 ≤ y s i :=
      eventually_nhdsWithin_of_forall fun s hs ↦
        (mem_strictPosOrthant_iff.mp (hico_pos s hs) i).le
    exact ge_of_tendsto hcont_i hev
  have hex_zero : ∃ i : Fin N, y t₁ i = 0 := by
    have hnot := ht₁_mem.2
    rw [mem_strictPosOrthant_iff, not_forall] at hnot
    rcases hnot with ⟨i, hi⟩
    exact ⟨i, le_antisymm (not_lt.mp hi) (hnonneg i)⟩
  exact ⟨t₁, ht₁_mem.1, ht₁_pos, hico_pos, hnonneg, hex_zero⟩

/-- Positive forward invariance of `strictPosOrthant 2` for `hollingField a b c d ε`
whenever `0 < ε` and `0 ≤ T`. -/
theorem isPositiveInvariant_hollingField (a b c d : ℝ) {ε : ℝ} (hε : 0 < ε) {T : ℝ}
    (_hT : 0 ≤ T) :
    IsPositiveInvariant (hollingField a b c d ε) T := by
  rw [isPositiveInvariant_def]
  intro y₀ hy₀ y hy0 hy_ode t ht
  by_contra hbad
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
  have hy0_pos : y 0 ∈ strictPosOrthant 2 := hy0 ▸ hy₀
  obtain ⟨t₁, ht₁_mem, ht₁_pos, hico_pos, hnonneg, hex_zero⟩ :=
    exists_first_nonpos_exit hy_cont hy0_pos ⟨t, ht, hbad⟩
  have hsub : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁_mem.2
  have hy_nonneg_on : ∀ s ∈ Set.Icc 0 t₁, ∀ i : Fin 2, 0 ≤ y s i := fun s hs i ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact hnonneg i
    · exact (mem_strictPosOrthant_iff.mp (hico_pos s ⟨hs.1, hlt⟩) i).le
  have hden1_pos : ∀ s ∈ Set.Icc 0 t₁, 0 < ε + y s 1 := fun s hs ↦ by
    linarith [hy_nonneg_on s hs 1]
  have hden0_pos : ∀ s ∈ Set.Icc 0 t₁, 0 < ε + y s 0 := fun s hs ↦ by
    linarith [hy_nonneg_on s hs 0]
  have hy_cont_0 : ContinuousOn (fun s ↦ y s 0) (Set.Icc 0 t₁) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn hy_cont).mono hsub
  have hy_cont_1 : ContinuousOn (fun s ↦ y s 1) (Set.Icc 0 t₁) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn hy_cont).mono hsub
  let g₀ : ℝ → ℝ := fun s ↦ (a * ε + (a - b) * y s 1) / (ε + y s 1)
  let g₁ : ℝ → ℝ := fun s ↦ ((d - c) * y s 0 - c * ε) / (ε + y s 0)
  have hg₀_cont : ContinuousOn g₀ (Set.Icc 0 t₁) :=
    (continuousOn_const.add (continuousOn_const.mul hy_cont_1)).div
      (continuousOn_const.add hy_cont_1) fun s hs ↦ (hden1_pos s hs).ne'
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 t₁) :=
    ((continuousOn_const.mul hy_cont_0).sub continuousOn_const).div
      (continuousOn_const.add hy_cont_0) fun s hs ↦ (hden0_pos s hs).ne'
  have hy₀_deriv : ∀ s ∈ Set.Ioo 0 t₁, HasDerivAt (fun τ ↦ y τ 0) (y s 0 * g₀ s) s :=
    fun s hs ↦ by
      have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht₁_mem.2⟩
      refine (coord_hasDerivAt_of_isODESolutionOn hy_ode hsT 0).congr_deriv ?_
      rw [hollingField_apply_zero]
      dsimp only [g₀]
      ring
  have hy₁_deriv : ∀ s ∈ Set.Ioo 0 t₁, HasDerivAt (fun τ ↦ y τ 1) (y s 1 * g₁ s) s :=
    fun s hs ↦ by
      have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht₁_mem.2⟩
      refine (coord_hasDerivAt_of_isODESolutionOn hy_ode hsT 1).congr_deriv ?_
      rw [hollingField_apply_one]
      dsimp only [g₁]
      ring
  have hval0 : y t₁ 0 = y 0 0 * Real.exp (∫ s in (0 : ℝ)..t₁, g₀ s) :=
    eq_mul_exp_integral_of_hasDerivAt_mul ht₁_pos.le hy_cont_0 hg₀_cont hy₀_deriv t₁
      ⟨ht₁_pos.le, le_rfl⟩
  have hval1 : y t₁ 1 = y 0 1 * Real.exp (∫ s in (0 : ℝ)..t₁, g₁ s) :=
    eq_mul_exp_integral_of_hasDerivAt_mul ht₁_pos.le hy_cont_1 hg₁_cont hy₁_deriv t₁
      ⟨ht₁_pos.le, le_rfl⟩
  rcases hex_zero with ⟨i, hi⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have hpos : 0 < y t₁ 0 := by
      rw [hval0]
      exact mul_pos (mem_strictPosOrthant_iff.mp hy0_pos 0) (Real.exp_pos _)
    linarith
  · have hpos : 0 < y t₁ 1 := by
      rw [hval1]
      exact mul_pos (mem_strictPosOrthant_iff.mp hy0_pos 1) (Real.exp_pos _)
    linarith

/-- Test 2 Holling Type II vector field with `a = 4`, `b = 15`, `c = 3`, `d = 11`,
`ε = 10⁻³`. -/
noncomputable def test2HollingField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  hollingField 4 15 3 11 (1 / 1000)

/-- Test 2 initial state `y⁰ = [0.02, 4.0]ᵀ`. -/
noncomputable def test2Init : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 / 100, 4]

theorem test2Init_mem_strictPosOrthant : test2Init ∈ strictPosOrthant 2 := by
  rw [mem_strictPosOrthant_iff]
  intro i
  fin_cases i <;> simp [test2Init]

theorem isPositiveInvariant_test2HollingField : IsPositiveInvariant test2HollingField 100 :=
  isPositiveInvariant_hollingField 4 15 3 11 (by norm_num) (by norm_num)

theorem test2_spidec_positive {M : ℕ} (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk n : ℕ) :
    spidecTrajectory test2HollingField τ h Nk test2Init n ∈ strictPosOrthant 2 :=
  spidecTrajectory_mem_strictPosOrthant _ τ h Nk test2Init_mem_strictPosOrthant n

/-! ### Test 3: Exact Semigroup Reproduction on a Stiff Diagonal Linear System -/

/-- Diagonal decay rates `[λ/4, λ/2, 3λ/4, λ]` for Test 3. -/
noncomputable def test3DiagRates (lam : ℝ) : Fin 4 → ℝ :=
  ![lam / 4, lam / 2, 3 * lam / 4, lam]

theorem test3DiagRates_def (lam : ℝ) :
    test3DiagRates lam = ![lam / 4, lam / 2, 3 * lam / 4, lam] := by rfl

@[simp, grind =]
theorem test3DiagRates_zero (lam : ℝ) : test3DiagRates lam 0 = lam / 4 := by rfl

@[simp, grind =]
theorem test3DiagRates_one (lam : ℝ) : test3DiagRates lam 1 = lam / 2 := by rfl

@[simp, grind =]
theorem test3DiagRates_two (lam : ℝ) : test3DiagRates lam 2 = 3 * lam / 4 := by rfl

@[simp, grind =]
theorem test3DiagRates_three (lam : ℝ) : test3DiagRates lam 3 = lam := by rfl

theorem test3DiagRates_neg_of_neg {lam : ℝ} (hlam : lam < 0) (i : Fin 4) :
    test3DiagRates lam i < 0 := by
  fin_cases i <;> simp <;> linarith

/-- Exact discrete semigroup reproduction for Test 3: for any admissible
SPIDeC nodes `τ`, step size `h`, and sweep count `Nk`, the SPIDeC trajectory on
`diagLinearField (test3DiagRates lam)` equals `diagLinearSol (test3DiagRates lam) y₀ (n * h)`. -/
theorem test3_exact_semigroup {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : IsSPIDeCNodes τ)
    (lam h : ℝ) (Nk : ℕ) (y₀ : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    spidecTrajectory (diagLinearField (test3DiagRates lam)) τ h Nk y₀ n =
      diagLinearSol (test3DiagRates lam) y₀ (n * h) :=
  spidecTrajectory_diagLinear_eq hτ.injective (isSPIDeCNodes_iff.mp hτ).2.2
    (test3DiagRates lam) h Nk y₀ n

/-- Vanishing theoretical error on the stiffest component (`i = 3`, rate `λ`) when `y₀ 3 = 1`,
reflecting `E_∞(h, λ) = 0` in exact arithmetic. -/
theorem test3_stiff_component_exact {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : IsSPIDeCNodes τ)
    (lam h : ℝ) (Nk : ℕ) {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ 3 = 1) (n : ℕ) :
    |spidecTrajectory (diagLinearField (test3DiagRates lam)) τ h Nk y₀ n 3 -
        Real.exp (lam * (n * h))| = 0 := by
  rw [test3_exact_semigroup hτ lam h Nk y₀ n, diagLinearSol_apply, hy₀, one_mul,
    test3DiagRates_three, mul_comm (n * h) lam, sub_self, abs_zero]

theorem isPositiveInvariant_test3 (lam T : ℝ) :
    IsPositiveInvariant (diagLinearField (test3DiagRates lam)) T :=
  isPositiveInvariant_diagLinearField (test3DiagRates lam) T

/-- The seven `(h, λ)` stiff test pairs satisfying `h * λ = -100` in Test 3. -/
noncomputable def test3StiffPairs : List (ℝ × ℝ) :=
  [(10, -10), (5, -20), (4, -25), (5 / 2, -40), (2, -50), (5 / 4, -80), (1, -100)]

theorem test3StiffPairs_spec :
    ∀ p ∈ test3StiffPairs, 0 < p.1 ∧ p.2 < 0 ∧ p.1 * p.2 = -100 := by
  intro p hp
  simp only [test3StiffPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ### Test 4: Nonlinear Logarithmic Contractivity System -/

/-- Two-dimensional nonlinear contractivity test system:
`f₁(y) = -α y₁ + β sin(y₂) + exp(-y₁²)`, `f₂(y) = -α y₂ - β sin(y₁) + exp(-y₂²)`. -/
noncomputable def test4ContractField (α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-α * y 0 + β * Real.sin (y 1) + Real.exp (-(y 0 ^ 2)),
    -α * y 1 - β * Real.sin (y 0) + Real.exp (-(y 1 ^ 2))]

theorem test4ContractField_def (α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    test4ContractField α β y =
      WithLp.toLp 2 ![-α * y 0 + β * Real.sin (y 1) + Real.exp (-(y 0 ^ 2)),
        -α * y 1 - β * Real.sin (y 0) + Real.exp (-(y 1 ^ 2))] := by rfl

@[simp, grind =]
theorem test4ContractField_apply_zero (α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    test4ContractField α β y 0 =
      -α * y 0 + β * Real.sin (y 1) + Real.exp (-(y 0 ^ 2)) := by rfl

@[simp, grind =]
theorem test4ContractField_apply_one (α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    test4ContractField α β y 1 =
      -α * y 1 - β * Real.sin (y 0) + Real.exp (-(y 1 ^ 2)) := by rfl

/-- Boundary inward-pointing lower bound: along either coordinate
axis (`y i = 0`), `1 - |β| ≤ test4ContractField α β y i`. -/
theorem test4ContractField_inward_boundary (α β : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (hy : y i = 0) :
    1 - |β| ≤ test4ContractField α β y i := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have hsin : |β * Real.sin (y 1)| ≤ |β| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_sin_le_one (y 1))
    have hlb : -|β| ≤ β * Real.sin (y 1) := (abs_le.mp hsin).1
    rw [test4ContractField_apply_zero, hy]
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero]
    linarith
  · have hsin : |β * Real.sin (y 0)| ≤ |β| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_sin_le_one (y 0))
    have hub : β * Real.sin (y 0) ≤ |β| := (abs_le.mp hsin).2
    rw [test4ContractField_apply_one, hy]
    simp only [mul_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero]
    linarith

/-- Nonnegative-`β` boundary inward-pointing lower bound `1 - β ≤ test4ContractField α β y i`
when `0 ≤ β` and `y i = 0`. -/
theorem test4ContractField_inward_boundary_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (hy : y i = 0) :
    1 - β ≤ test4ContractField α β y i := by
  simpa [abs_of_nonneg hβ] using test4ContractField_inward_boundary α β y i hy

/-- Right-hand boundary limit along the `y₁ = 0` axis:
`lim_{x → 0⁺} f₁(x, c) = 1 + β sin(c) ≥ 1 - |β|`. -/
theorem test4ContractField_tendsto_zero (α β c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ test4ContractField α β (WithLp.toLp 2 ![x, c]) 0) (𝓝[>] 0)
      (𝓝 (1 + β * Real.sin c)) := by
  have hcont : Continuous (fun x : ℝ ↦ -α * x + β * Real.sin c + Real.exp (-(x ^ 2))) :=
    ((continuous_const.mul continuous_id).add continuous_const).add
      (Real.continuous_exp.comp ((continuous_pow 2).neg))
  have hlim : Filter.Tendsto (fun x : ℝ ↦ -α * x + β * Real.sin c + Real.exp (-(x ^ 2)))
      (𝓝 0) (𝓝 (1 + β * Real.sin c)) := by
    convert hcont.tendsto 0 using 2
    ring_nf
    simp [add_comm]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall fun x ↦ ?_)
  simp [test4ContractField_apply_zero]

/-- Right-hand boundary limit along the `y₂ = 0` axis:
`lim_{x → 0⁺} f₂(c, x) = 1 - β sin(c) ≥ 1 - |β|`. -/
theorem test4ContractField_tendsto_one (α β c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ test4ContractField α β (WithLp.toLp 2 ![c, x]) 1) (𝓝[>] 0)
      (𝓝 (1 - β * Real.sin c)) := by
  have hcont : Continuous (fun x : ℝ ↦ -α * x - β * Real.sin c + Real.exp (-(x ^ 2))) :=
    ((continuous_const.mul continuous_id).sub continuous_const).add
      (Real.continuous_exp.comp ((continuous_pow 2).neg))
  have hlim : Filter.Tendsto (fun x : ℝ ↦ -α * x - β * Real.sin c + Real.exp (-(x ^ 2)))
      (𝓝 0) (𝓝 (1 - β * Real.sin c)) := by
    convert hcont.tendsto 0 using 2
    simp [sub_eq_add_neg, add_comm]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall fun x ↦ ?_)
  simp [test4ContractField_apply_one]

private lemma isPositiveInvariant_test4ContractField_of_abs_lt_one (α : ℝ) {β : ℝ}
    (hβ : |β| < 1) (T : ℝ) :
    IsPositiveInvariant (test4ContractField α β) T := by
  rw [isPositiveInvariant_def]
  intro y₀ hy₀ y hy0 hy_ode t ht
  by_contra hbad
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
  have hy0_pos : y 0 ∈ strictPosOrthant 2 := hy0 ▸ hy₀
  obtain ⟨t₁, ht₁_mem, ht₁_pos, hico_pos, _, hex_zero⟩ :=
    exists_first_nonpos_exit hy_cont hy0_pos ⟨t, ht, hbad⟩
  rcases hex_zero with ⟨i, hi_zero⟩
  have hderiv_within : HasDerivWithinAt (fun s ↦ y s i)
      (test4ContractField α β (y t₁) i) (Set.Icc 0 T) t₁ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      t₁ ((isODESolutionOn_iff.mp hy_ode).2 t₁ ht₁_mem)
  have htend_slope : Filter.Tendsto (slope (fun s ↦ y s i) t₁)
      (𝓝[Set.Icc 0 T \ {t₁}] t₁) (𝓝 (test4ContractField α β (y t₁) i)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv_within
  have hsub : Set.Ico 0 t₁ ⊆ Set.Icc 0 T \ {t₁} :=
    fun s hs ↦ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, hs.2.ne⟩
  have htend_left : Filter.Tendsto (slope (fun s ↦ y s i) t₁)
      (𝓝[Set.Ico 0 t₁] t₁) (𝓝 (test4ContractField α β (y t₁) i)) :=
    htend_slope.mono_left (nhdsWithin_mono t₁ hsub)
  have hev_nonpos : ∀ᶠ s in 𝓝[Set.Ico 0 t₁] t₁, slope (fun τ ↦ y τ i) t₁ s ≤ 0 := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    rw [slope_def_field, hi_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (mem_strictPosOrthant_iff.mp (hico_pos s hs) i).le (sub_neg.mpr hs.2).le
  have : (𝓝[Set.Ico 0 t₁] t₁).NeBot := right_nhdsWithin_Ico_neBot ht₁_pos
  have hderiv_nonpos : test4ContractField α β (y t₁) i ≤ 0 := le_of_tendsto htend_left hev_nonpos
  have hderiv_pos : 0 < test4ContractField α β (y t₁) i :=
    lt_of_lt_of_le (sub_pos.mpr hβ) (test4ContractField_inward_boundary α β (y t₁) i hi_zero)
  linarith

/-- Positive forward invariance of `strictPosOrthant 2` for `test4ContractField α β` whenever
`0 ≤ β < 1` and `0 ≤ T`. -/
theorem isPositiveInvariant_test4ContractField (α : ℝ) {β T : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (_hT : 0 ≤ T) :
    IsPositiveInvariant (test4ContractField α β) T :=
  isPositiveInvariant_test4ContractField_of_abs_lt_one α
    (by rwa [abs_of_nonneg hβ0]) T

/-- Test 4 system with `α = 1.2` and `β = 0.4`. -/
noncomputable def test4Field : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  test4ContractField (6 / 5) (2 / 5)

/-- First Test 4 initial condition `y⁰ = [1.8, 0.7]ᵀ`. -/
noncomputable def test4InitY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![9 / 5, 7 / 10]

/-- Second Test 4 initial condition `z⁰ = [1.6, 1.1]ᵀ`. -/
noncomputable def test4InitZ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![8 / 5, 11 / 10]

theorem test4Init_mem_strictPosOrthant :
    test4InitY ∈ strictPosOrthant 2 ∧ test4InitZ ∈ strictPosOrthant 2 := by
  constructor <;> rw [mem_strictPosOrthant_iff] <;> intro i <;>
    fin_cases i <;> simp [test4InitY, test4InitZ]

theorem isPositiveInvariant_test4Field : IsPositiveInvariant test4Field 50 :=
  isPositiveInvariant_test4ContractField (6 / 5) (by norm_num) (by norm_num) (by norm_num)

/-- Numerical predictor contraction factor `contr(h) = d(Φ^{h,0}(y), Φ^{h,0}(z)) / d(y, z)`. -/
noncomputable def logContractionFactor {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ)
    (h : ℝ) (y z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  logMetric (spidecStep f τ h 0 y) (spidecStep f τ h 0 z) / logMetric y z

theorem logContractionFactor_le_sqrt {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) {ν : ℝ} (hdiss : IsLogDissipative f ν) {L : NNReal}
    (hLip : LipschitzWith L (logVectorField f)) {h : ℝ} (hh : 0 ≤ h)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (hz : z ∈ strictPosOrthant N) (hyz : y ≠ z) :
    logContractionFactor f τ h y z ≤ Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) := by
  have hd_pos : 0 < logMetric y z := by
    rw [logMetric_def, norm_pos_iff, sub_ne_zero]
    exact fun hlog ↦ hyz (vecLog_injOn N hy hz hlog)
  rw [logContractionFactor, div_le_iff₀ hd_pos]
  exact spidecStep_zero_logMetric_le hτM hdiss hLip hh hy hz

/-- Sweep-to-collocation logarithmic distance gap
`gap(N_k) = |d(Φ^{h,N_k}(y), Φ^{h,N_k}(z)) - d(Ψ^h(y), Ψ^h(z))|`. -/
noncomputable def sweepDistanceGap {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) (h : ℝ) (Nk : ℕ)
    (y z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  |logMetric (spidecStep f τ h Nk y) (spidecStep f τ h Nk z) -
      logMetric (collocationMap hSol h y) (collocationMap hSol h z)|

/-! ### Test 5: Mimura--Tsujikawa, MOMOS Reaction Equilibria, and Efficiency Index -/

/-- Reaction term of the two-dimensional Mimura--Tsujikawa chemotaxis PDE:
`(q u (1 - u), k₁ u - k₂ v)`. -/
def mimuraTsujikawaReaction (q k₁ k₂ u v : ℝ) : ℝ × ℝ :=
  (q * u * (1 - u), k₁ * u - k₂ * v)

theorem mimuraTsujikawaReaction_def (q k₁ k₂ u v : ℝ) :
    mimuraTsujikawaReaction q k₁ k₂ u v = (q * u * (1 - u), k₁ * u - k₂ * v) := by rfl

/-- Homogeneous equilibrium `P* = (1, k₁ / k₂)` of the Mimura--Tsujikawa system. -/
noncomputable def mimuraTsujikawaEquilibrium (k₁ k₂ : ℝ) : ℝ × ℝ :=
  (1, k₁ / k₂)

theorem mimuraTsujikawaEquilibrium_def (k₁ k₂ : ℝ) :
    mimuraTsujikawaEquilibrium k₁ k₂ = (1, k₁ / k₂) := by rfl

/-- Positive homogeneous equilibrium specification and uniqueness for `mimuraTsujikawaReaction`. -/
theorem mimuraTsujikawaEquilibrium_spec {q k₁ k₂ : ℝ} (hq : q ≠ 0) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    0 < (mimuraTsujikawaEquilibrium k₁ k₂).1 ∧
      0 < (mimuraTsujikawaEquilibrium k₁ k₂).2 ∧
      mimuraTsujikawaReaction q k₁ k₂ (mimuraTsujikawaEquilibrium k₁ k₂).1
          (mimuraTsujikawaEquilibrium k₁ k₂).2 = (0, 0) ∧
      ∀ u v : ℝ, 0 < u → 0 < v → mimuraTsujikawaReaction q k₁ k₂ u v = (0, 0) →
        (u, v) = mimuraTsujikawaEquilibrium k₁ k₂ := by
  refine ⟨zero_lt_one, div_pos hk₁ hk₂, ?_, ?_⟩
  · simp [mimuraTsujikawaEquilibrium, mimuraTsujikawaReaction, mul_div_cancel₀ _ hk₂.ne']
  · intro u v hu _ hzero
    simp only [mimuraTsujikawaReaction, Prod.mk.injEq] at hzero
    rcases hzero with ⟨h1, h2⟩
    have hqu_ne : q * u ≠ 0 := mul_ne_zero hq hu.ne'
    have h1_u : 1 - u = 0 := (mul_eq_zero.mp h1).resolve_left hqu_ne
    have hu1 : u = 1 := by linarith
    subst hu1
    have hv : v = k₁ / k₂ := by
      rw [eq_div_iff hk₂.ne']
      linarith
    simp [mimuraTsujikawaEquilibrium, hv]

/-- Reaction ODE vector field for the spatially homogeneous Mimura--Tsujikawa model. -/
noncomputable def mimuraTsujikawaReactionField (q k₁ k₂ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(mimuraTsujikawaReaction q k₁ k₂ (y 0) (y 1)).1,
    (mimuraTsujikawaReaction q k₁ k₂ (y 0) (y 1)).2]

@[simp, grind =]
theorem mimuraTsujikawaReactionField_apply_zero (q k₁ k₂ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    mimuraTsujikawaReactionField q k₁ k₂ y 0 = q * y 0 * (1 - y 0) := by rfl

@[simp, grind =]
theorem mimuraTsujikawaReactionField_apply_one (q k₁ k₂ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    mimuraTsujikawaReactionField q k₁ k₂ y 1 = k₁ * y 0 - k₂ * y 1 := by rfl

theorem mimuraTsujikawaEquilibrium_mem_equilibriumSet {q k₁ k₂ : ℝ} (hq : q ≠ 0)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    WithLp.toLp 2 ![1, k₁ / k₂] ∈ equilibriumSet (mimuraTsujikawaReactionField q k₁ k₂) := by
  have hspec := mimuraTsujikawaEquilibrium_spec hq hk₁ hk₂
  rw [mem_equilibriumSet_iff, mem_strictPosOrthant_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hspec.1
    · exact hspec.2.1
  · ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [mimuraTsujikawaReactionField, mimuraTsujikawaEquilibrium_def] using
        congrArg Prod.fst hspec.2.2.1
    · simpa [mimuraTsujikawaReactionField, mimuraTsujikawaEquilibrium_def] using
        congrArg Prod.snd hspec.2.2.1

theorem test5_mimuraTsujikawa_equilibrium_mem :
    WithLp.toLp 2 ![1, (1 : ℝ) / 32] ∈
      equilibriumSet (mimuraTsujikawaReactionField 7 1 32) :=
  mimuraTsujikawaEquilibrium_mem_equilibriumSet (by norm_num) (by norm_num) (by norm_num)

/-- Reaction term of the two-compartment spatial MOMOS model:
`(-k₁ u - q u² + k₂ v, k₁ u - k₂ v + c)`. -/
def momosReaction (k₁ k₂ q c u v : ℝ) : ℝ × ℝ :=
  (-k₁ * u - q * u ^ 2 + k₂ * v, k₁ * u - k₂ * v + c)

theorem momosReaction_def (k₁ k₂ q c u v : ℝ) :
    momosReaction k₁ k₂ q c u v = (-k₁ * u - q * u ^ 2 + k₂ * v, k₁ * u - k₂ * v + c) := by rfl

/-- Positive homogeneous equilibrium `P* = (√(c/q), (k₁ √(c/q) + c) / k₂)` of the MOMOS
system. -/
noncomputable def momosEquilibrium (k₁ k₂ q c : ℝ) : ℝ × ℝ :=
  (Real.sqrt (c / q), (k₁ * Real.sqrt (c / q) + c) / k₂)

theorem momosEquilibrium_def (k₁ k₂ q c : ℝ) :
    momosEquilibrium k₁ k₂ q c = (Real.sqrt (c / q), (k₁ * Real.sqrt (c / q) + c) / k₂) := by
  rfl

/-- Positive homogeneous equilibrium specification and uniqueness for `momosReaction`. -/
theorem momosEquilibrium_spec {k₁ k₂ q c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 < k₂) (hq : 0 < q)
    (hc : 0 < c) :
    0 < (momosEquilibrium k₁ k₂ q c).1 ∧
      0 < (momosEquilibrium k₁ k₂ q c).2 ∧
      momosReaction k₁ k₂ q c (momosEquilibrium k₁ k₂ q c).1
          (momosEquilibrium k₁ k₂ q c).2 = (0, 0) ∧
      ∀ u v : ℝ, 0 < u → 0 < v → momosReaction k₁ k₂ q c u v = (0, 0) →
        (u, v) = momosEquilibrium k₁ k₂ q c := by
  have hcq_pos : 0 < c / q := div_pos hc hq
  have hsqrt_pos : 0 < Real.sqrt (c / q) := Real.sqrt_pos.mpr hcq_pos
  refine ⟨hsqrt_pos, div_pos (by positivity) hk₂, ?_, ?_⟩
  · simp only [momosEquilibrium, momosReaction, Prod.mk.injEq]
    have hsq : Real.sqrt (c / q) ^ 2 = c / q := Real.sq_sqrt hcq_pos.le
    rw [hsq, mul_div_cancel₀ _ hk₂.ne', mul_div_cancel₀ _ hq.ne']
    constructor <;> ring
  · intro u v hu _ hzero
    simp only [momosReaction, Prod.mk.injEq] at hzero
    rcases hzero with ⟨h1, h2⟩
    have hu_sq : u ^ 2 = c / q := by
      rw [eq_div_iff hq.ne']
      linarith
    have hu_eq : u = Real.sqrt (c / q) := by
      rw [← Real.sqrt_sq hu.le, hu_sq]
    have hv_eq : v = (k₁ * Real.sqrt (c / q) + c) / k₂ := by
      rw [eq_div_iff hk₂.ne', ← hu_eq]
      linarith
    simp [momosEquilibrium, hu_eq, hv_eq]

/-- Reaction ODE vector field for the spatially homogeneous MOMOS model. -/
noncomputable def momosReactionField (k₁ k₂ q c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(momosReaction k₁ k₂ q c (y 0) (y 1)).1,
    (momosReaction k₁ k₂ q c (y 0) (y 1)).2]

@[simp, grind =]
theorem momosReactionField_apply_zero (k₁ k₂ q c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    momosReactionField k₁ k₂ q c y 0 = -k₁ * y 0 - q * y 0 ^ 2 + k₂ * y 1 := by rfl

@[simp, grind =]
theorem momosReactionField_apply_one (k₁ k₂ q c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    momosReactionField k₁ k₂ q c y 1 = k₁ * y 0 - k₂ * y 1 + c := by rfl

theorem momosEquilibrium_mem_equilibriumSet {k₁ k₂ q c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 < k₂)
    (hq : 0 < q) (hc : 0 < c) :
    WithLp.toLp 2 ![Real.sqrt (c / q), (k₁ * Real.sqrt (c / q) + c) / k₂] ∈
      equilibriumSet (momosReactionField k₁ k₂ q c) := by
  have hspec := momosEquilibrium_spec hk₁ hk₂ hq hc
  rw [mem_equilibriumSet_iff, mem_strictPosOrthant_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hspec.1
    · exact hspec.2.1
  · ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [momosReactionField, momosEquilibrium_def] using congrArg Prod.fst hspec.2.2.1
    · simpa [momosReactionField, momosEquilibrium_def] using congrArg Prod.snd hspec.2.2.1

theorem test5_momos_equilibrium_mem :
    WithLp.toLp 2 ![Real.sqrt ((4 / 5 : ℝ) / (3 / 40)),
        ((2 / 5 : ℝ) * Real.sqrt ((4 / 5 : ℝ) / (3 / 40)) + 4 / 5) / (3 / 5)] ∈
      equilibriumSet (momosReactionField (2 / 5) (3 / 5) (3 / 40) (4 / 5)) :=
  momosEquilibrium_mem_equilibriumSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Normalized efficiency index `η = (E_min / E) * (T_min / T)`. -/
noncomputable def normalizedEfficiencyIndex (eMin e tMin t : ℝ) : ℝ :=
  (eMin / e) * (tMin / t)

theorem normalizedEfficiencyIndex_def (eMin e tMin t : ℝ) :
    normalizedEfficiencyIndex eMin e tMin t = (eMin / e) * (tMin / t) := by rfl

theorem normalizedEfficiencyIndex_pos {eMin e tMin t : ℝ} (heMin : 0 < eMin) (he : 0 < e)
    (htMin : 0 < tMin) (ht : 0 < t) :
    0 < normalizedEfficiencyIndex eMin e tMin t :=
  mul_pos (div_pos heMin he) (div_pos htMin ht)

theorem normalizedEfficiencyIndex_le_one {eMin e tMin t : ℝ}
    (he : eMin ≤ e) (he_pos : 0 < e) (htMin : 0 ≤ tMin) (ht : tMin ≤ t) (ht_pos : 0 < t) :
    normalizedEfficiencyIndex eMin e tMin t ≤ 1 := by
  have h1 : eMin / e ≤ 1 := (div_le_one he_pos).mpr he
  have h2 : tMin / t ≤ 1 := (div_le_one ht_pos).mpr ht
  rw [normalizedEfficiencyIndex_def]
  calc (eMin / e) * (tMin / t) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (div_nonneg htMin ht_pos.le) zero_le_one
    _ = 1 := one_mul 1

theorem normalizedEfficiencyIndex_eq_one_iff {eMin e tMin t : ℝ} (heMin : 0 < eMin)
    (he : eMin ≤ e) (htMin : 0 < tMin) (ht : tMin ≤ t) :
    normalizedEfficiencyIndex eMin e tMin t = 1 ↔ e = eMin ∧ t = tMin := by
  have he_pos : 0 < e := heMin.trans_le he
  have ht_pos : 0 < t := htMin.trans_le ht
  have h1 : eMin / e ≤ 1 := (div_le_one he_pos).mpr he
  have h2 : tMin / t ≤ 1 := (div_le_one ht_pos).mpr ht
  have h1_pos : 0 < eMin / e := div_pos heMin he_pos
  have h2_pos : 0 < tMin / t := div_pos htMin ht_pos
  constructor
  · intro hη
    rw [normalizedEfficiencyIndex_def] at hη
    have hge1 : 1 ≤ eMin / e := by nlinarith
    have hge2 : 1 ≤ tMin / t := by nlinarith
    have heq1 : eMin / e = 1 := le_antisymm h1 hge1
    have heq2 : tMin / t = 1 := le_antisymm h2 hge2
    exact ⟨((div_eq_one_iff_eq he_pos.ne').mp heq1).symm,
      ((div_eq_one_iff_eq ht_pos.ne').mp heq2).symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [normalizedEfficiencyIndex_def, div_self heMin.ne', div_self htMin.ne', one_mul]

/-- Across any finite nonempty collection of schemes with strictly positive errors and runtimes,
every scheme satisfies `0 < η ≤ 1`. -/
theorem normalizedEfficiencyIndex_scheme_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (err time : ι → ℝ) (herr : ∀ i, 0 < err i) (htime : ∀ i, 0 < time i) (i : ι) :
    let eMin := Finset.univ.inf' Finset.univ_nonempty err
    let tMin := Finset.univ.inf' Finset.univ_nonempty time
    0 < normalizedEfficiencyIndex eMin (err i) tMin (time i) ∧
      normalizedEfficiencyIndex eMin (err i) tMin (time i) ≤ 1 := by
  intro eMin tMin
  have heMin_pos : 0 < eMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ herr j
  have htMin_pos : 0 < tMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ htime j
  exact ⟨normalizedEfficiencyIndex_pos heMin_pos (herr i) htMin_pos (htime i),
    normalizedEfficiencyIndex_le_one (Finset.inf'_le err (Finset.mem_univ i))
      (herr i) htMin_pos.le (Finset.inf'_le time (Finset.mem_univ i)) (htime i)⟩

end Papers.arxiv_2606_29523
