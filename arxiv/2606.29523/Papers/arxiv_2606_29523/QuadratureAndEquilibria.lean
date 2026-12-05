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

public import Papers.arxiv_2606_29523.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exponential Volterra Formulation, Spectral Quadrature, and Equilibrium Preservation for SPIDeC

This module formalizes the exponential Volterra integral equation reformulation of positive
autonomous ODE systems, the deferred correction (DeC) operator representation of Stable Positive
Integral Deferred Correction (SPIDeC) sweeps, the operatorial construction and commutative diagram
of the spectral Volterra quadrature matrix, unconditional strict positivity of all SPIDeC stages
and grid iterates, and the exact characterization of discrete SPIDeC and collocation fixed points
(`arXiv:2606.29523v1`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2606_29523.odeSolution_eq_volterra_exp`,
  `odeSolution_eq_volterra_exp_of_isPositiveInvariant`: exact positive solutions satisfy
  `y_i(t) = y_i(t_0) * exp(∫_{t_0}^t (f_i(y(s)) / y_i(s)) ds)`.
* `Papers.arxiv_2606_29523.decLowEquiv`, `isIteration_spidecStage`,
  `spidecStage_eq_resolvedIter`, `decHighOp_eq_zero_iff_log_collocation`: DeC operator inversion
  equivalence for `ℒ¹`, verification that SPIDeC sweeps form a `DeferredCorrection.IsIteration`
  for `(ℒ¹, ℒ²)`, and equivalence of `ℒ²(Y) = 0` with the logarithmic collocation system.
* `Papers.arxiv_2606_29523.volterraPolyOp`, `nodalEvalOp`, `nodalInterpOp`, `nodalEvalEquiv`,
  `discreteQuadratureOp`, `quadrature_diagram_commutes`, `discreteQuadratureOp_apply_eq_mulVec`,
  `integral_poly_eq_sum_quadMatrix`: polynomial Volterra integration operator `𝒱 : ℙ_M → ℙ_{M+1}`,
  nodal evaluation isomorphism `𝒩_M`, discrete integration operator `𝒬 = 𝒩_{M+1} ∘ 𝒱 ∘ 𝒩_M⁻¹`,
  commutativity of the quadrature diagram, matrix representation via `quadMatrix τ`, and degree-`M`
  polynomial exactness.
* `Papers.arxiv_2606_29523.unconditional_positivity`,
  `equilibriumSet_subset_spidecFixedPointSet`, `spidecFixedPointSet_zero_eq_equilibriumSet`:
  unconditional strict positivity, unconditional equilibrium inclusion `ℰ ⊆ ℱ^{h,N_k}`, and exact
  predictor fixed-point equality `ℱ^{h,0} = ℰ`.
* `Papers.arxiv_2606_29523.equilibriumSet_subset_collocationFixedPointSet`,
  `collocationFixedPointSet_eq_equilibriumSet_of_node_zero`,
  `collocationFixedPointSet_eq_equilibriumSet_of_sign_consistent`,
  `collocationFixedPointSet_radauRight_eq_equilibriumSet`,
  `collocationFixedPointSet_gaussLobatto_eq_equilibriumSet`: collocation equilibrium inclusion
  `ℰ ⊆ 𝒞^h`, unconditional equality `𝒞^h = ℰ` for two-stage Lobatto-type nodes (`M = 1`,
  `τ_0 = 0`), and general equality `𝒞^h = ℰ` under positive final-row weights and sign-consistent
  per-capita growth rates (specialized to right Gauss–Radau and Gauss–Lobatto–Legendre nodes).

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`):
  - `\label{eq:VIE}`: `odeSolution_eq_volterra_exp`,
    `odeSolution_eq_volterra_exp_of_isPositiveInvariant`.
  - `\label{eq:DeC_Iteration}`,
    `\label{eq:coll_syst_SenzaL}`: `decLowOp_eq_zero_iff`, `decLowOp_spidecStage_zero`,
    `decLowEquiv`, `isIteration_spidecStage`, `spidecStage_eq_resolvedIter`,
    `decHighOp_eq_zero_iff_fixedPoint`, `decHighOp_eq_zero_iff_log_collocation`,
    `spidecStage_zero_of_node_zero`, `collocationStages_zero_of_node_zero`.
  - `\label{eq:quad_derivation}`, `\label{Diagramma}`:
    `volterraPolyOp`, `nodalEvalOp`, `nodalInterpOp`, `nodalEvalEquiv`, `discreteQuadratureOp`,
    `quadrature_diagram_commutes`, `discreteQuadratureOp_apply_eq_mulVec`,
    `integral_poly_eq_sum_quadMatrix`.
  - `\label{thm:Positivity_Unc}`, `\label{eq:Num_Positivity}`:
    `spidecStage_mem_strictPosOrthant`, `spidecStep_mem_strictPosOrthant`,
    `spidecTrajectory_mem_strictPosOrthant`, `unconditional_positivity`.
  - `\label{thm:EqSubsetFP}`, `\label{eq:Induct}`:
    `spidecStage_eq_of_mem_equilibriumSet`, `spidecStep_eq_of_mem_equilibriumSet`,
    `equilibriumSet_subset_spidecFixedPointSet`.
  - `\label{thm:Fix_Point_Corr_0}`:
    `spidecFixedPointSet_zero_eq_equilibriumSet_of_last_eq_one`,
    `spidecFixedPointSet_zero_eq_equilibriumSet`.
  - `\label{thm:EqSubsetFPCOLL}`:
    `collocationStages_eq_const_of_mem_equilibriumSet`, `collocationMap_eq_of_mem_equilibriumSet`,
    `equilibriumSet_subset_collocationFixedPointSet`.
  - `\label{thm:FP_Collocation_M1}`, `\label{eq:Colloc_M1_gen}`:
    `collocationFixedPointSet_eq_equilibriumSet_of_node_zero`.
  - `\label{thm:FP_Colloc_General}`, `\label{eq:FixedPt_Constraint}`:
    `sum_quadMatrix_last_mul_growthRate_eq_zero`,
    `collocationFixedPointSet_eq_equilibriumSet_of_sign_consistent`,
    `quadMatrix_last_pos_radauRightUnitNodes`, `quadMatrix_last_pos_gaussLobattoUnitNodes`,
    `collocationFixedPointSet_radauRight_eq_equilibriumSet`,
    `collocationFixedPointSet_gaussLobatto_eq_equilibriumSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset Polynomial

/-! ### Exponential Volterra Integral Equation Reformulation -/

private lemma hasDerivAt_log_coord_of_isODESolutionOn {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T t₀ t s : ℝ}
    (hy : IsODESolutionOn f y T) (hpos : ∀ τ ∈ Set.Icc 0 T, y τ ∈ strictPosOrthant N)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Ioo t₀ t) (i : Fin N) :
    HasDerivAt (fun τ ↦ Real.log (y τ i)) (growthRate f (y s) i) s := by
  have hs0 : 0 < s := lt_of_le_of_lt ht₀.1 hs.1
  have hsT : s < T := lt_of_lt_of_le hs.2 ht.2
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs0.le, hsT.le⟩
  have hy_deriv : HasDerivAt y (f (y s)) s :=
    ((isODESolutionOn_iff.mp hy).2 s hs_mem).hasDerivAt (Icc_mem_nhds hs0 hsT)
  have hy_coord : HasDerivAt (fun τ ↦ y τ i) (f (y s) i) s :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      hy_deriv
  rw [growthRate_apply]
  exact hy_coord.log ((mem_strictPosOrthant_iff.mp (hpos s hs_mem)) i).ne'

/-- Any strictly positive solution `y` of the autonomous system `y'(s) = f(y(s))` on `[0, T]` with
continuous right-hand side along `y` satisfies the exponential Volterra integral equation
`y_i(t) = y_i(t_0) * exp(∫_{t_0}^t (f_i(y(s)) / y_i(s)) ds)` for all `0 ≤ t_0 ≤ t ≤ T`. -/
theorem odeSolution_eq_volterra_exp {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T t₀ t : ℝ} (hy : IsODESolutionOn f y T)
    (hf : ContinuousOn (fun s ↦ f (y s)) (Set.Icc 0 T))
    (hpos : ∀ s ∈ Set.Icc 0 T, y s ∈ strictPosOrthant N)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hle : t₀ ≤ t) (i : Fin N) :
    y t i = y t₀ i * Real.exp (∫ s in t₀..t, growthRate f (y s) i) := by
  have hsub : Set.Icc t₀ t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₀.1 ht.2
  have hy_cont : ContinuousOn (fun s ↦ y s i) (Set.Icc t₀ t) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn (isODESolutionOn_iff.mp hy).1).mono
      hsub
  have hy_ne : ∀ s ∈ Set.Icc t₀ t, y s i ≠ 0 := fun s hs ↦
    ((mem_strictPosOrthant_iff.mp (hpos s (hsub hs))) i).ne'
  have hf_coord : ContinuousOn (fun s ↦ f (y s) i) (Set.Icc t₀ t) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hf).mono hsub
  have hg_cont : ContinuousOn (fun s ↦ growthRate f (y s) i) (Set.Icc t₀ t) := by
    simp_rw [growthRate_apply]
    exact fun s hs ↦ (hf_coord s hs).div (hy_cont s hs) (hy_ne s hs)
  have hint : ∫ s in t₀..t, growthRate f (y s) i = Real.log (y t i) - Real.log (y t₀ i) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hy_cont.log hy_ne)
      (fun s hs ↦ hasDerivAt_log_coord_of_isODESolutionOn hy hpos ht₀ ht hs i)
      (hg_cont.intervalIntegrable_of_Icc hle)
  have hyt₀_pos : 0 < y t₀ i := (mem_strictPosOrthant_iff.mp (hpos t₀ ht₀)) i
  have hyt_pos : 0 < y t i := (mem_strictPosOrthant_iff.mp (hpos t ht)) i
  rw [hint, Real.exp_sub, Real.exp_log hyt_pos, Real.exp_log hyt₀_pos]
  exact (mul_div_cancel₀ (y t i) hyt₀_pos.ne').symm

/-- Under positive forward invariance of `strictPosOrthant N` on `[0, T]` and continuity of `f` on
`strictPosOrthant N`, every solution starting in `strictPosOrthant N` at `t = 0` satisfies the
exponential Volterra integral equation on `[0, T]`. -/
theorem odeSolution_eq_volterra_exp_of_isPositiveInvariant {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T t₀ t : ℝ} (hInv : IsPositiveInvariant f T)
    (hf : ContinuousOn f (strictPosOrthant N)) (hy : IsODESolutionOn f y T)
    (hy₀ : y 0 ∈ strictPosOrthant N) (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    (hle : t₀ ≤ t) (i : Fin N) :
    y t i = y t₀ i * Real.exp (∫ s in t₀..t, growthRate f (y s) i) := by
  have hpos : ∀ s ∈ Set.Icc 0 T, y s ∈ strictPosOrthant N := by
    rw [isPositiveInvariant_def] at hInv
    exact hInv (y 0) hy₀ y rfl hy
  exact odeSolution_eq_volterra_exp hy (hf.comp (isODESolutionOn_iff.mp hy).1 hpos) hpos ht₀ ht
    hle i

/-! ### Deferred Correction Operator Formulation of SPIDeC -/

/-- The low-order operator `decLowOp f τ h y` vanishes at `Y` if and only if `Y` equals the
multiplicative predictor stage `spidecPredictor f τ h y`. -/
theorem decLowOp_eq_zero_iff {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    decLowOp f τ h y Y = 0 ↔ Y = spidecPredictor f τ h y := by
  simp only [funext_iff, decLowOp_apply, Pi.zero_apply, sub_eq_zero]

/-- The low-order operator `decLowOp f τ h y` vanishes at `spidecPredictor f τ h y`. -/
@[simp]
theorem decLowOp_spidecPredictor {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    decLowOp f τ h y (spidecPredictor f τ h y) = 0 := by
  rw [decLowOp_eq_zero_iff]

/-- The initial SPIDeC stage `spidecStage f τ h 0 y` solves `decLowOp f τ h y Y = 0`. -/
theorem decLowOp_spidecStage_zero {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    decLowOp f τ h y (spidecStage f τ h 0 y) = 0 := by
  rw [decLowOp_eq_zero_iff, spidecStage_zero]

/-- Explicit equivalence inverting the low-order DeC operator `decLowOp f τ h y` by translation
with `spidecPredictor f τ h y`. -/
noncomputable def decLowEquiv {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    (Fin (M + 1) → EuclideanSpace ℝ (Fin N)) ≃ (Fin (M + 1) → EuclideanSpace ℝ (Fin N)) where
  toFun := decLowOp f τ h y
  invFun Z m := Z m + spidecPredictor f τ h y m
  left_inv Y := by ext m i; simp [decLowOp_apply]
  right_inv Z := by ext m i; simp [decLowOp_apply]

@[simp]
theorem decLowEquiv_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    decLowEquiv f τ h y Y = decLowOp f τ h y Y := by rfl

@[simp]
theorem decLowEquiv_symm_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (Z : Fin (M + 1) → EuclideanSpace ℝ (Fin N))
    (m : Fin (M + 1)) :
    (decLowEquiv f τ h y).symm Z m = Z m + spidecPredictor f τ h y m := by rfl

/-- Stagewise cancellation in `ℒ¹(Y) - ℒ²(Y)` eliminating the current iterate `Y` and leaving the
difference between the sweep update and the predictor. -/
theorem decLowOp_sub_decHighOp_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N))
    (m : Fin (M + 1)) :
    (decLowOp f τ h y Y - decHighOp f τ h y Y) m =
      spidecSweepStep f τ h y Y m - spidecPredictor f τ h y m := by
  ext i
  simp only [Pi.sub_apply, PiLp.sub_apply, decLowOp_apply, decHighOp_apply]
  ring

/-- One resolved DeC step `(ℒ¹)⁻¹(ℒ¹(Y) - ℒ²(Y))` coincides with `spidecSweepStep f τ h y Y`. -/
theorem resolvedStep_decLowEquiv_eq_spidecSweepStep {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    DeferredCorrection.resolvedStep (decLowEquiv f τ h y).symm
        (decLowOp f τ h y) (decHighOp f τ h y) Y = spidecSweepStep f τ h y Y := by
  ext m i
  rw [DeferredCorrection.resolvedStep_apply, decLowEquiv_symm_apply, decLowOp_sub_decHighOp_apply,
    sub_add_cancel]

/-- For every initial value `y`, the SPIDeC stage sequence `k ↦ spidecStage f τ h k y` satisfies
the deferred correction recurrence `ℒ¹(Y_{(k+1)}) = ℒ¹(Y_{(k)}) - ℒ²(Y_{(k)})`. -/
theorem isIteration_spidecStage {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    DeferredCorrection.IsIteration (decLowOp f τ h y) (decHighOp f τ h y)
      (fun k ↦ spidecStage f τ h k y) := by
  rw [DeferredCorrection.isIteration_iff]
  intro k
  ext m i
  simp only [spidecStage_succ, Pi.sub_apply, PiLp.sub_apply, decLowOp_apply, decHighOp_apply]
  ring

/-- The SPIDeC sweep hierarchy `spidecStage f τ h k y` coincides with the abstract resolved DeC
iteration `DeferredCorrection.resolvedIter` initialized at `spidecPredictor f τ h y`. -/
theorem spidecStage_eq_resolvedIter {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (k : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    spidecStage f τ h k y =
      DeferredCorrection.resolvedIter (decLowEquiv f τ h y).symm
        (decLowOp f τ h y) (decHighOp f τ h y) (spidecPredictor f τ h y) k := by
  have hL : Function.LeftInverse (decLowEquiv f τ h y).symm (decLowOp f τ h y) := fun Y ↦ by
    ext m i; simp [decLowOp_apply]
  have heq := (isIteration_spidecStage f τ h y).eq_resolvedIter hL
  simpa only [spidecStage_zero] using congr_fun heq k

/-- A stage family `Y` solves the high-order DeC equation `decHighOp f τ h y Y = 0` if and only if
`Y` is a fixed point of `spidecSweepStep f τ h y`. -/
theorem decHighOp_eq_zero_iff_fixedPoint {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    decHighOp f τ h y Y = 0 ↔ spidecSweepStep f τ h y Y = Y := by
  simp only [funext_iff, decHighOp_apply, Pi.zero_apply, sub_eq_zero, eq_comm]

/-- For `y ∈ strictPosOrthant N` and a positive stage family `Y`, solving `decHighOp f τ h y Y = 0`
is equivalent to the component-wise logarithmic collocation system
`log(Y_{m,i}) = log(y_i) + h * ∑_j Q_{m,j} * f_i(Y_j) / Y_{j,i}`. -/
theorem decHighOp_eq_zero_iff_log_collocation {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    {Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)} (hY : IsPositiveStageFamily Y) :
    decHighOp f τ h y Y = 0 ↔
      ∀ m : Fin (M + 1), ∀ i : Fin N,
        Real.log (Y m i) =
          Real.log (y i) + h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Y j) i := by
  rw [decHighOp_eq_zero_iff_fixedPoint]
  constructor
  · intro hfp m i
    have hmi : spidecSweepStep f τ h y Y m i = Y m i := by rw [hfp]
    rw [← hmi, spidecSweepStep_apply,
      Real.log_mul ((mem_strictPosOrthant_iff.mp hy) i).ne' (Real.exp_ne_zero _), Real.log_exp]
  · intro hlog
    ext m i
    have hy_pos : 0 < y i := (mem_strictPosOrthant_iff.mp hy) i
    have hYm_pos : 0 < Y m i := (mem_strictPosOrthant_iff.mp (isPositiveStageFamily_iff.mp hY m)) i
    have hexp := congr_arg Real.exp (hlog m i)
    rw [Real.exp_log hYm_pos, Real.exp_add, Real.exp_log hy_pos] at hexp
    rw [spidecSweepStep_apply, hexp]

/-- When the first quadrature node sits at the left endpoint (`τ 0 = 0`), the predictor stage at
index `0` equals the step initial value `y`. -/
theorem spidecPredictor_zero_of_node_zero {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {τ : Fin (M + 1) → ℝ}
    (h0 : τ 0 = 0) (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    spidecPredictor f τ h y 0 = y := by
  ext i; simp [spidecPredictor_apply, h0]

/-- When `τ 0 = 0`, the initial stage `spidecStage f τ h k y 0` coincides with `y` at every sweep
`k : ℕ`. -/
theorem spidecStage_zero_of_node_zero {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {τ : Fin (M + 1) → ℝ}
    (h0 : τ 0 = 0) (h : ℝ) (k : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    spidecStage f τ h k y 0 = y := by
  cases k with
  | zero =>
    rw [spidecStage_zero]
    exact spidecPredictor_zero_of_node_zero f h0 h y
  | succ k =>
    ext i
    rw [spidecStage_succ, spidecSweepStep_apply]
    simp_rw [quadMatrix_zero_of_node_zero h0]
    simp

/-- When `τ 0 = 0`, any stage family `Y` solving `decHighOp f τ h y Y = 0` satisfies `Y 0 = y`. -/
theorem eq_initial_of_decHighOp_eq_zero_of_node_zero {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (h0 : τ 0 = 0) {h : ℝ} {y : EuclideanSpace ℝ (Fin N)}
    {Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)} (hY : decHighOp f τ h y Y = 0) :
    Y 0 = y := by
  have hfp := (decHighOp_eq_zero_iff_fixedPoint f τ h y Y).mp hY
  rw [← hfp]
  ext i
  rw [spidecSweepStep_apply]
  simp_rw [quadMatrix_zero_of_node_zero h0]
  simp

/-- Under global collocation solvability, `0 < h`, `y ∈ strictPosOrthant N`, and `τ 0 = 0`, the
first collocation stage equals `y`. -/
theorem collocationStages_zero_of_node_zero {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) (h0 : τ 0 = 0) :
    collocationStages hSol h y 0 = y :=
  eq_initial_of_decHighOp_eq_zero_of_node_zero h0 (collocationStages_spec hSol hh hy).2

/-! ### Spectral Quadrature and Discrete Volterra Integration Operator -/

private lemma antiderivPoly_mem_degreeLE (M : ℕ) (p : ℝ[X]) :
    (∑ k ∈ Finset.range (M + 1), C (p.coeff k / (k + 1 : ℝ)) * X ^ (k + 1)) ∈
      Polynomial.degreeLE ℝ (M + 1 : ℕ) := by
  rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hk))

/-- Polynomial Volterra integration operator `𝒱 : ℙ_M →ₗ[ℝ] ℙ_{M+1}` mapping `p ∈ ℙ_M` to its
unique antiderivative vanishing at `0`. -/
noncomputable def volterraPolyOp (M : ℕ) :
    Polynomial.degreeLE ℝ M →ₗ[ℝ] Polynomial.degreeLE ℝ (M + 1 : ℕ) where
  toFun p :=
    ⟨∑ k ∈ Finset.range (M + 1), C ((p : ℝ[X]).coeff k / (k + 1 : ℝ)) * X ^ (k + 1),
      antiderivPoly_mem_degreeLE M (p : ℝ[X])⟩
  map_add' p q := by
    ext1
    simp only [Submodule.coe_add, coeff_add, add_div, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    ext1
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_C_mul, coeff_C_mul,
      mul_div_assoc, Finset.mul_sum, map_mul, mul_assoc]

@[simp]
theorem volterraPolyOp_coe (M : ℕ) (p : Polynomial.degreeLE ℝ M) :
    (volterraPolyOp M p : ℝ[X]) =
      ∑ k ∈ Finset.range (M + 1), C ((p : ℝ[X]).coeff k / (k + 1 : ℝ)) * X ^ (k + 1) := by rfl

/-- Evaluating `volterraPolyOp M p` at `t` computes the exact Volterra integral
`∫ s in 0..t, p(s) ds`. -/
theorem volterraPolyOp_eval_eq_integral (M : ℕ) (p : Polynomial.degreeLE ℝ M) (t : ℝ) :
    (volterraPolyOp M p : ℝ[X]).eval t = ∫ s in (0 : ℝ)..t, (p : ℝ[X]).eval s := by
  have hp_deg : (p : ℝ[X]).natDegree < M + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp p.2))
  have hp_sum : (p : ℝ[X]) = ∑ k ∈ Finset.range (M + 1), C ((p : ℝ[X]).coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' (p : ℝ[X]) hp_deg
  have heval : ∀ s : ℝ,
      (p : ℝ[X]).eval s = ∑ k ∈ Finset.range (M + 1), (p : ℝ[X]).coeff k * s ^ k := fun s ↦ by
    conv_lhs => rw [hp_sum]
    simp [eval_finsetSum]
  simp_rw [heval]
  rw [intervalIntegral.integral_finsetSum]
  · rw [volterraPolyOp_coe, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      eval_mul, eval_C, eval_pow, eval_X, div_mul_eq_mul_div, mul_div_assoc]
  · intro k _
    exact ((continuous_pow k).const_mul _).intervalIntegrable 0 t

/-- Nodal evaluation linear map `𝒩_r : ℙ_r →ₗ[ℝ] (Fin (M + 1) → ℝ)` evaluating a polynomial of
degree at most `r` at the nodes `τ_0, …, τ_M`. -/
noncomputable def nodalEvalOp {M : ℕ} (r : ℕ) (τ : Fin (M + 1) → ℝ) :
    Polynomial.degreeLE ℝ r →ₗ[ℝ] (Fin (M + 1) → ℝ) where
  toFun p j := (p : ℝ[X]).eval (τ j)
  map_add' p q := by ext j; simp
  map_smul' c p := by ext j; simp

@[simp]
theorem nodalEvalOp_apply {M : ℕ} (r : ℕ) (τ : Fin (M + 1) → ℝ)
    (p : Polynomial.degreeLE ℝ r) (j : Fin (M + 1)) :
    nodalEvalOp r τ p j = (p : ℝ[X]).eval (τ j) := by rfl

private lemma natDegree_lagrangeBasis_le {M : ℕ} (τ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    (Lagrange.basis Finset.univ τ i).natDegree ≤ M := by
  have hcard : #(Finset.univ.erase i) = M := by simp
  calc (Lagrange.basis Finset.univ τ i).natDegree
      ≤ ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (τ i) (τ j)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hne : τ i = τ j
        · rw [hne, Lagrange.natDegree_basisDivisor_self]
          exact zero_le_one
        · exact (Lagrange.natDegree_basisDivisor_of_ne hne).le
    _ = M := by simp [hcard]

private lemma interpolate_univ_mem_degreeLE {M : ℕ} (τ : Fin (M + 1) → ℝ) (F : Fin (M + 1) → ℝ) :
    Lagrange.interpolate Finset.univ τ F ∈ Polynomial.degreeLE ℝ M := by
  rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le, Lagrange.interpolate_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_lagrangeBasis_le τ i)

/-- Lagrange nodal interpolation linear map `(Fin (M + 1) → ℝ) →ₗ[ℝ] ℙ_M` sending nodal values `F`
to `Lagrange.interpolate Finset.univ τ F`. -/
noncomputable def nodalInterpOp {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    (Fin (M + 1) → ℝ) →ₗ[ℝ] Polynomial.degreeLE ℝ M :=
  (Lagrange.interpolate Finset.univ τ).codRestrict (Polynomial.degreeLE ℝ M)
    (interpolate_univ_mem_degreeLE τ)

@[simp]
theorem nodalInterpOp_coe {M : ℕ} (τ : Fin (M + 1) → ℝ) (F : Fin (M + 1) → ℝ) :
    (nodalInterpOp τ F : ℝ[X]) = Lagrange.interpolate Finset.univ τ F := by rfl

/-- Unisolvence linear equivalence `𝒩_M : ℙ_M ≃ₗ[ℝ] (Fin (M + 1) → ℝ)` between polynomials of
degree at most `M` and nodal values at pairwise distinct nodes `τ`. -/
noncomputable def nodalEvalEquiv {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ) :
    Polynomial.degreeLE ℝ M ≃ₗ[ℝ] (Fin (M + 1) → ℝ) :=
  { nodalEvalOp M τ with
    invFun := nodalInterpOp τ
    left_inv p := by
      ext1
      rw [nodalInterpOp_coe]
      have hp_lt : (p : ℝ[X]).degree < #(Finset.univ : Finset (Fin (M + 1))) := by
        have hp_le : (p : ℝ[X]).degree ≤ M := Polynomial.mem_degreeLE.mp p.2
        refine hp_le.trans_lt ?_
        rw [Finset.card_univ, Fintype.card_fin]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self M)
      exact (Lagrange.eq_interpolate hτ.injOn hp_lt).symm
    right_inv F := by
      ext j
      exact Lagrange.eval_interpolate_at_node F hτ.injOn (Finset.mem_univ j) }

@[simp]
theorem nodalEvalEquiv_toLinearMap {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ) :
    (nodalEvalEquiv hτ).toLinearMap = nodalEvalOp M τ := by rfl

@[simp]
theorem nodalEvalEquiv_apply {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (p : Polynomial.degreeLE ℝ M) (j : Fin (M + 1)) :
    nodalEvalEquiv hτ p j = (p : ℝ[X]).eval (τ j) := by rfl

@[simp]
theorem nodalEvalEquiv_symm_toLinearMap {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) :
    (nodalEvalEquiv hτ).symm.toLinearMap = nodalInterpOp τ := by rfl

@[simp]
theorem nodalEvalEquiv_symm_coe {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (F : Fin (M + 1) → ℝ) :
    ((nodalEvalEquiv hτ).symm F : ℝ[X]) = Lagrange.interpolate Finset.univ τ F := by rfl

/-- Discrete spectral Volterra quadrature operator `𝒬 = 𝒩_{M+1} ∘ 𝒱 ∘ 𝒩_M⁻¹` mapping nodal values
of a polynomial in `ℙ_M` to the nodal values of its Volterra primitive in `ℙ_{M+1}`. -/
noncomputable def discreteQuadratureOp {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) :=
  (nodalEvalOp (M + 1) τ).comp ((volterraPolyOp M).comp (nodalEvalEquiv hτ).symm.toLinearMap)

theorem discreteQuadratureOp_def {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ) :
    discreteQuadratureOp hτ =
      (nodalEvalOp (M + 1) τ).comp
        ((volterraPolyOp M).comp (nodalEvalEquiv hτ).symm.toLinearMap) := by rfl

/-- Commutativity of the spectral quadrature diagram `𝒬 ∘ 𝒩_M = 𝒩_{M+1} ∘ 𝒱` on `ℙ_M`. -/
theorem quadrature_diagram_commutes {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ) :
    (discreteQuadratureOp hτ).comp (nodalEvalOp M τ) =
      (nodalEvalOp (M + 1) τ).comp (volterraPolyOp M) := by
  ext p m
  change nodalEvalOp (M + 1) τ (volterraPolyOp M ((nodalEvalEquiv hτ).symm (nodalEvalEquiv hτ p))) m
    = nodalEvalOp (M + 1) τ (volterraPolyOp M p) m
  rw [LinearEquiv.symm_apply_apply]

/-- The operator `discreteQuadratureOp hτ` acts on `ℝ^{M+1}` by left matrix-vector multiplication
with `quadMatrix τ`. -/
theorem discreteQuadratureOp_apply_eq_mulVec {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) (F : Fin (M + 1) → ℝ) :
    discreteQuadratureOp hτ F = Matrix.mulVec (quadMatrix τ) F := by
  ext m
  rw [discreteQuadratureOp_def, LinearMap.comp_apply, LinearMap.comp_apply, nodalEvalOp_apply,
    volterraPolyOp_eval_eq_integral, LinearEquiv.coe_toLinearMap, nodalEvalEquiv_symm_coe,
    Lagrange.interpolate_apply]
  have heval : ∀ s : ℝ,
      (∑ j : Fin (M + 1), C (F j) * Lagrange.basis Finset.univ τ j).eval s =
        ∑ j : Fin (M + 1), F j * (Lagrange.basis Finset.univ τ j).eval s := fun s ↦ by
    simp [eval_finsetSum]
  simp_rw [heval]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Matrix.mulVec, dotProduct, quadMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
  · intro j _
    exact ((Lagrange.basis Finset.univ τ j).continuous.const_mul (F j)).intervalIntegrable 0 (τ m)

/-- Degree-`M` polynomial exactness of the spectral Volterra quadrature weights: for every
`p : ℝ[X]` of degree at most `M` and every node index `m`,
`∫ s in 0..τ_m, p(s) ds = ∑ j, Q_{m,j} * p(τ_j)`. -/
theorem integral_poly_eq_sum_quadMatrix {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) {p : ℝ[X]} (hp : p.natDegree ≤ M) (m : Fin (M + 1)) :
    ∫ s in (0 : ℝ)..τ m, p.eval s = ∑ j : Fin (M + 1), quadMatrix τ m j * p.eval (τ j) := by
  let pSub : Polynomial.degreeLE ℝ M :=
    ⟨p, Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp hp)⟩
  have hdiag := congr_fun (LinearMap.congr_fun (quadrature_diagram_commutes hτ) pSub) m
  rw [LinearMap.comp_apply, discreteQuadratureOp_apply_eq_mulVec, LinearMap.comp_apply,
    nodalEvalOp_apply, volterraPolyOp_eval_eq_integral] at hdiag
  simpa [pSub, Matrix.mulVec, dotProduct] using hdiag.symm

/-! ### Unconditional Positivity of SPIDeC Stages and Iterates -/

/-- For `y ∈ strictPosOrthant N`, every predictor stage `spidecPredictor f τ h y m` lies in
`strictPosOrthant N`. -/
theorem spidecPredictor_mem_strictPosOrthant {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) (m : Fin (M + 1)) :
    spidecPredictor f τ h y m ∈ strictPosOrthant N := by
  rw [mem_strictPosOrthant_iff] at hy ⊢
  intro i; rw [spidecPredictor_apply]; exact mul_pos (hy i) (Real.exp_pos _)

/-- For `y ∈ strictPosOrthant N`, every sweep stage `spidecSweepStep f τ h y Y m` lies in
`strictPosOrthant N` regardless of the stage argument `Y` or step size `h`. -/
theorem spidecSweepStep_mem_strictPosOrthant {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) (m : Fin (M + 1)) :
    spidecSweepStep f τ h y Y m ∈ strictPosOrthant N := by
  rw [mem_strictPosOrthant_iff] at hy ⊢
  intro i; rw [spidecSweepStep_apply]; exact mul_pos (hy i) (Real.exp_pos _)

/-- Every internal SPIDeC stage `spidecStage f τ h k y m` preserves strict component-wise
positivity unconditionally in `h` and `k`. -/
theorem spidecStage_mem_strictPosOrthant {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (k : ℕ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) (m : Fin (M + 1)) :
    spidecStage f τ h k y m ∈ strictPosOrthant N := by
  cases k with
  | zero => rw [spidecStage_zero]; exact spidecPredictor_mem_strictPosOrthant f τ h hy m
  | succ k =>
    rw [spidecStage_succ]
    exact spidecSweepStep_mem_strictPosOrthant f τ h hy (spidecStage f τ h k y) m

/-- The one-step SPIDeC map `spidecStep f τ h Nk` maps `strictPosOrthant N` into itself for every
step size `h` and sweep count `Nk`. -/
theorem spidecStep_mem_strictPosOrthant {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    spidecStep f τ h Nk y ∈ strictPosOrthant N := by
  rw [spidecStep_def]; exact spidecStage_mem_strictPosOrthant f τ h Nk hy (Fin.last M)

/-- Every grid iterate `spidecTrajectory f τ h Nk y₀ n` generated from `y₀ ∈ strictPosOrthant N`
remains strictly positive for all `n : ℕ`. -/
theorem spidecTrajectory_mem_strictPosOrthant {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ strictPosOrthant N) (n : ℕ) :
    spidecTrajectory f τ h Nk y₀ n ∈ strictPosOrthant N := by
  induction n with
  | zero => rw [spidecTrajectory_zero]; exact hy₀
  | succ n ih => rw [spidecTrajectory_succ]; exact spidecStep_mem_strictPosOrthant f τ h Nk ih

/-- Unconditional positivity of SPIDeC: for any initial state `y₀ ∈ strictPosOrthant N`, step size
`h`, and sweep count `Nk`, all grid approximations `y^n` and all stage values `y_{(k)}^{n,m}`
remain in `strictPosOrthant N`. -/
theorem unconditional_positivity {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ strictPosOrthant N) :
    ∀ n : ℕ, spidecTrajectory f τ h Nk y₀ n ∈ strictPosOrthant N ∧
      ∀ k : ℕ, ∀ m : Fin (M + 1),
        spidecStage f τ h k (spidecTrajectory f τ h Nk y₀ n) m ∈ strictPosOrthant N := fun n ↦ by
  have hyn := spidecTrajectory_mem_strictPosOrthant f τ h Nk hy₀ n
  exact ⟨hyn, fun k m ↦ spidecStage_mem_strictPosOrthant f τ h k hyn m⟩

/-! ### Preservation of Continuous Equilibria and SPIDeC Fixed-Point Characterizations -/

/-- At any continuous equilibrium `y ∈ equilibriumSet f`, every SPIDeC stage at every sweep `k`
equals `y`. -/
theorem spidecStage_eq_of_mem_equilibriumSet {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (k : ℕ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ equilibriumSet f) (m : Fin (M + 1)) :
    spidecStage f τ h k y m = y := by
  rcases mem_equilibriumSet_iff.mp hy with ⟨hy_pos, hfy⟩
  have hgr : ∀ i : Fin N, growthRate f y i = 0 := fun i ↦
    (growthRate_eq_zero_iff hy_pos i).mpr (by simp [hfy])
  induction k generalizing m with
  | zero =>
    ext i
    rw [spidecStage_zero, spidecPredictor_apply, hgr i]
    simp
  | succ k ih =>
    ext i
    rw [spidecStage_succ, spidecSweepStep_apply]
    simp_rw [ih, hgr i]
    simp

/-- Every continuous equilibrium `y ∈ equilibriumSet f` is a fixed point of `spidecStep f τ h Nk`
unconditionally in `h`, `M`, and `Nk`. -/
theorem spidecStep_eq_of_mem_equilibriumSet {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ equilibriumSet f) :
    spidecStep f τ h Nk y = y := by
  rw [spidecStep_def]; exact spidecStage_eq_of_mem_equilibriumSet f τ h Nk hy (Fin.last M)

/-- Unconditional equilibrium preservation `ℰ ⊆ ℱ^{h,N_k}`: every positive equilibrium of `f` is a
positive fixed point of the SPIDeC one-step map. -/
theorem equilibriumSet_subset_spidecFixedPointSet {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) :
    equilibriumSet f ⊆ spidecFixedPointSet f τ h Nk := by
  intro y hy
  rw [mem_spidecFixedPointSet_iff (y := y)]
  exact ⟨(mem_equilibriumSet_iff.mp hy).1, spidecStep_eq_of_mem_equilibriumSet f τ h Nk hy⟩

/-- When `τ_M = 1` and `h > 0`, the fixed-point set of the zero-sweep predictor scheme coincides
with the continuous equilibrium set: `ℱ^{h,0} = ℰ`. -/
theorem spidecFixedPointSet_zero_eq_equilibriumSet_of_last_eq_one {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) {h : ℝ} (hh : 0 < h) :
    spidecFixedPointSet f τ h 0 = equilibriumSet f := by
  refine Set.Subset.antisymm ?_ (equilibriumSet_subset_spidecFixedPointSet f τ h 0)
  intro y hy
  rcases mem_spidecFixedPointSet_iff.mp hy with ⟨hy_pos, hfp⟩
  refine mem_equilibriumSet_iff.mpr ⟨hy_pos, ?_⟩
  ext i
  have hfp_i := congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hfp
  rw [spidecStep_apply, spidecStage_zero, spidecPredictor_apply, hτM, mul_one] at hfp_i
  have hyi_ne : y i ≠ 0 := ((mem_strictPosOrthant_iff.mp hy_pos) i).ne'
  have hexp : Real.exp (h * growthRate f y i) = 1 :=
    (mul_right_eq_self₀.mp hfp_i).resolve_right hyi_ne
  have hmul : h * growthRate f y i = 0 := Real.exp_injective (hexp.trans Real.exp_zero.symm)
  have hgr : growthRate f y i = 0 := (mul_eq_zero.mp hmul).resolve_left hh.ne'
  simpa using (growthRate_eq_zero_iff hy_pos i).mp hgr

/-- Fixed-point characterization for the SPIDeC predictor (`N_k = 0`) on admissible SPIDeC nodes:
for every `h > 0`, `spidecFixedPointSet f τ h 0 = equilibriumSet f`. -/
theorem spidecFixedPointSet_zero_eq_equilibriumSet {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) {h : ℝ} (hh : 0 < h) :
    spidecFixedPointSet f τ h 0 = equilibriumSet f :=
  spidecFixedPointSet_zero_eq_equilibriumSet_of_last_eq_one f (isSPIDeCNodes_iff.mp hτ).2.2 hh

/-! ### Collocation Fixed-Point Characterizations -/

/-- At any continuous equilibrium `y ∈ equilibriumSet f`, the constant stage family `fun _ ↦ y` is
strictly positive and solves `decHighOp f τ h y (fun _ ↦ y) = 0`. -/
theorem decHighOp_const_eq_zero_of_mem_equilibriumSet {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ equilibriumSet f) :
    IsPositiveStageFamily (fun _ : Fin (M + 1) ↦ y) ∧ decHighOp f τ h y (fun _ ↦ y) = 0 := by
  rcases mem_equilibriumSet_iff.mp hy with ⟨hy_pos, hfy⟩
  refine ⟨isPositiveStageFamily_iff.mpr fun _ ↦ hy_pos, ?_⟩
  rw [decHighOp_eq_zero_iff_fixedPoint]
  have hgr : ∀ i : Fin N, growthRate f y i = 0 := fun i ↦
    (growthRate_eq_zero_iff hy_pos i).mpr (by simp [hfy])
  ext m i
  rw [spidecSweepStep_apply]
  simp_rw [hgr i]
  simp

/-- Under global collocation solvability and `h > 0`, the unique collocation stage vector at any
equilibrium `y ∈ equilibriumSet f` is the constant family `fun _ ↦ y`. -/
theorem collocationStages_eq_const_of_mem_equilibriumSet {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ equilibriumSet f) :
    collocationStages hSol h y = fun _ ↦ y := by
  have hconst := decHighOp_const_eq_zero_of_mem_equilibriumSet f τ h hy
  exact (eq_collocationStages_of_sol hSol hh (mem_equilibriumSet_iff.mp hy).1 hconst.1
    hconst.2).symm

/-- Under global collocation solvability and `h > 0`, every continuous equilibrium is fixed by the
collocation map `collocationMap hSol h`. -/
theorem collocationMap_eq_of_mem_equilibriumSet {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ equilibriumSet f) :
    collocationMap hSol h y = y := by
  rw [collocationMap_def, collocationStages_eq_const_of_mem_equilibriumSet hSol hh hy]

/-- Every positive equilibrium of `f` is a collocation fixed point (`ℰ ⊆ 𝒞^h`) for every `h > 0`. -/
theorem equilibriumSet_subset_collocationFixedPointSet {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h) :
    equilibriumSet f ⊆ collocationFixedPointSet hSol h := by
  intro y hy
  rw [mem_collocationFixedPointSet_iff (y := y)]
  exact ⟨(mem_equilibriumSet_iff.mp hy).1, collocationMap_eq_of_mem_equilibriumSet hSol hh hy⟩

/-- At any collocation fixed point `y ∈ collocationFixedPointSet hSol h` with `h > 0`, the weighted
sum of stage growth rates along the final row of `quadMatrix τ` vanishes component-wise. -/
theorem sum_quadMatrix_last_mul_growthRate_eq_zero {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ collocationFixedPointSet hSol h) (i : Fin N) :
    ∑ j : Fin (M + 1), quadMatrix τ (Fin.last M) j *
      growthRate f (collocationStages hSol h y j) i = 0 := by
  rcases mem_collocationFixedPointSet_iff.mp hy with ⟨hy_pos, hfp⟩
  have hsol := (decHighOp_eq_zero_iff_fixedPoint f τ h y (collocationStages hSol h y)).mp
    (collocationStages_spec hSol hh hy_pos).2
  have hlast : spidecSweepStep f τ h y (collocationStages hSol h y) (Fin.last M) i = y i := by
    rw [hsol, ← collocationMap_apply, hfp]
  rw [spidecSweepStep_apply] at hlast
  have hyi_ne : y i ≠ 0 := ((mem_strictPosOrthant_iff.mp hy_pos) i).ne'
  have hexp :
      Real.exp (h * ∑ j : Fin (M + 1),
        quadMatrix τ (Fin.last M) j * growthRate f (collocationStages hSol h y j) i) = 1 :=
    (mul_right_eq_self₀.mp hlast).resolve_right hyi_ne
  exact (mul_eq_zero.mp (Real.exp_injective (hexp.trans Real.exp_zero.symm))).resolve_left hh.ne'

/-- Exact collocation fixed-point characterization for two-stage schemes (`M = 1`) with `τ 0 = 0`:
for admissible SPIDeC nodes `τ : Fin 2 → ℝ` with `τ 0 = 0` and any `h > 0`,
`collocationFixedPointSet hSol h = equilibriumSet f`. -/
theorem collocationFixedPointSet_eq_equilibriumSet_of_node_zero {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin 2 → ℝ}
    (hτ : IsSPIDeCNodes τ) (hτ0 : τ 0 = 0) (hSol : HasGlobalCollocationSolvability f τ)
    {h : ℝ} (hh : 0 < h) :
    collocationFixedPointSet hSol h = equilibriumSet f := by
  refine Set.Subset.antisymm ?_ (equilibriumSet_subset_collocationFixedPointSet hSol hh)
  intro y hy
  rcases mem_collocationFixedPointSet_iff.mp hy with ⟨hy_pos, hfp⟩
  refine mem_equilibriumSet_iff.mpr ⟨hy_pos, ?_⟩
  have h0 : collocationStages hSol h y 0 = y :=
    collocationStages_zero_of_node_zero hSol hh hy_pos hτ0
  have h1 : collocationStages hSol h y 1 = y := by simpa [collocationMap_def] using hfp
  have hall : ∀ j : Fin 2, collocationStages hSol h y j = y := fun j ↦ by
    fin_cases j
    · exact h0
    · exact h1
  have hrow : ∑ j : Fin 2, quadMatrix τ (Fin.last 1) j = 1 := by
    rw [sum_quadMatrix_eq_node hτ.injective (Fin.last 1), (isSPIDeCNodes_iff.mp hτ).2.2]
  ext i
  have hsum := sum_quadMatrix_last_mul_growthRate_eq_zero hSol hh hy i
  simp_rw [hall, ← Finset.sum_mul, hrow, one_mul] at hsum
  simpa using (growthRate_eq_zero_iff hy_pos i).mp hsum

/-- General collocation fixed-point characterization (`𝒞^h = ℰ`): if all final-row quadrature
weights `Q_{M,j}` are strictly positive and the per-capita growth rates along each collocation
fixed-point trajectory share the sign of `growthRate f y`, then every collocation fixed point is a
continuous equilibrium. -/
theorem collocationFixedPointSet_eq_equilibriumSet_of_sign_consistent {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h)
    (hQ : ∀ j : Fin (M + 1), 0 < quadMatrix τ (Fin.last M) j)
    (hSign : ∀ y ∈ collocationFixedPointSet hSol h, ∀ i : Fin N, ∀ j : Fin (M + 1),
      0 ≤ growthRate f (collocationStages hSol h y j) i * growthRate f y i) :
    collocationFixedPointSet hSol h = equilibriumSet f := by
  refine Set.Subset.antisymm ?_ (equilibriumSet_subset_collocationFixedPointSet hSol hh)
  intro y hy
  rcases mem_collocationFixedPointSet_iff.mp hy with ⟨hy_pos, hfp⟩
  refine mem_equilibriumSet_iff.mpr ⟨hy_pos, ?_⟩
  ext i
  have hsum := sum_quadMatrix_last_mul_growthRate_eq_zero hSol hh hy i
  have hprod_sum :
      ∑ j : Fin (M + 1), quadMatrix τ (Fin.last M) j *
        (growthRate f (collocationStages hSol h y j) i * growthRate f y i) = 0 := by
    calc ∑ j : Fin (M + 1), quadMatrix τ (Fin.last M) j *
            (growthRate f (collocationStages hSol h y j) i * growthRate f y i)
        = (∑ j : Fin (M + 1), quadMatrix τ (Fin.last M) j *
            growthRate f (collocationStages hSol h y j) i) * growthRate f y i := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hsum, zero_mul]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
      0 ≤ quadMatrix τ (Fin.last M) j *
        (growthRate f (collocationStages hSol h y j) i * growthRate f y i) :=
    fun j _ ↦ mul_nonneg (hQ j).le (hSign y hy i j)
  have hterm_last :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hprod_sum (Fin.last M) (Finset.mem_univ _)
  rw [collocationMap_def] at hfp
  rw [hfp] at hterm_last
  have hsq : growthRate f y i * growthRate f y i = 0 :=
    (mul_eq_zero.mp hterm_last).resolve_left (hQ (Fin.last M)).ne'
  simpa using (growthRate_eq_zero_iff hy_pos i).mp (mul_self_eq_zero.mp hsq)

/-- Right Legendre–Gauss–Radau unit nodes have strictly positive final-row quadrature weights
`Q_{M,j} > 0` for all `j : Fin (M + 1)`. -/
theorem quadMatrix_last_pos_radauRightUnitNodes (M : ℕ) (j : Fin (M + 1)) :
    0 < quadMatrix (Quadrature.radauRightUnitNodes M) (Fin.last M) j := by
  rw [quadMatrix_last_eq_weights (Quadrature.radauRightUnitNodes_last M) j,
    ← ButcherTableau.radauCollocation_def]
  exact ButcherTableau.radauCollocation_weights_pos M j

/-- Gauss–Lobatto–Legendre unit nodes for `1 ≤ M` have strictly positive final-row quadrature
weights `Q_{M,j} > 0` for all `j : Fin (M + 1)`. -/
theorem quadMatrix_last_pos_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    0 < quadMatrix (Quadrature.gaussLobattoUnitNodes M) (Fin.last M) j := by
  rw [quadMatrix_last_eq_weights (Quadrature.gaussLobattoUnitNodes_last hM) j,
    ButcherTableau.collocation_weights_eq_interpolatoryUnitRule,
    ← Quadrature.gaussLobattoUnitRule_def]
  exact (Quadrature.UnitRule.isPositive_iff _).mp (Quadrature.isPositive_gaussLobattoUnitRule hM) j

/-- Collocation fixed-point characterization `𝒞^h = ℰ` for right Legendre–Gauss–Radau SPIDeC nodes
under sign consistency of the stage growth rates. -/
theorem collocationFixedPointSet_radauRight_eq_equilibriumSet {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hSol : HasGlobalCollocationSolvability f (Quadrature.radauRightUnitNodes M))
    {h : ℝ} (hh : 0 < h)
    (hSign : ∀ y ∈ collocationFixedPointSet hSol h, ∀ i : Fin N, ∀ j : Fin (M + 1),
      0 ≤ growthRate f (collocationStages hSol h y j) i * growthRate f y i) :
    collocationFixedPointSet hSol h = equilibriumSet f :=
  collocationFixedPointSet_eq_equilibriumSet_of_sign_consistent hSol hh
    (quadMatrix_last_pos_radauRightUnitNodes M) hSign

/-- Collocation fixed-point characterization `𝒞^h = ℰ` for Gauss–Lobatto–Legendre SPIDeC nodes
(`1 ≤ M`) under sign consistency of the stage growth rates. -/
theorem collocationFixedPointSet_gaussLobatto_eq_equilibriumSet {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hM : 1 ≤ M)
    (hSol : HasGlobalCollocationSolvability f (Quadrature.gaussLobattoUnitNodes M))
    {h : ℝ} (hh : 0 < h)
    (hSign : ∀ y ∈ collocationFixedPointSet hSol h, ∀ i : Fin N, ∀ j : Fin (M + 1),
      0 ≤ growthRate f (collocationStages hSol h y j) i * growthRate f y i) :
    collocationFixedPointSet hSol h = equilibriumSet f :=
  collocationFixedPointSet_eq_equilibriumSet_of_sign_consistent hSol hh
    (quadMatrix_last_pos_gaussLobattoUnitNodes hM) hSign

end Papers.arxiv_2606_29523
