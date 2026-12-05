module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2605_02791.EnsembleTrajectories

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Linearized Ensemble Trajectories, Fréchet Differentiability & Complete Continuity of $D_u X$

Section 5 (`\label{sec:diff-tracking}`, `arXiv:2605.02791`) through Proposition 5.5, proved under
standard Lean axioms.

## Formalization notes

* In Lemma 5.2 (`\label{lem:traj_diff}`, `main.tex:862-881`) and Proposition 5.3 (`main.tex:954`),
  the Grönwall estimate requires the repaired exponential factors formalized in
  `trajDiffRemainder` and `norm_pointwiseTraj_add_sub_sub_lin_le`.
* In Lemma 5.4 / Proposition 5.5 (`\label{eq:bound_fund_mat}`, `main.tex:999, 1073-1075`),
  operator-norm bounds on $M_u^\theta$ and $(M_u^\theta)^{-1}$ use $L$, and Hölder bounds use
  $T^{1 - 1/q}$.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_02791
open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### 1. Shared Integral, Measure, and Linear-ODE Infrastructure -/
lemma iiIcc {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Icc a b) volume) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hf.mono_set (Icc_subset_Icc hac hdb))
lemma iiSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 ≤ r)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Icc 0 r) volume) {G : ℝ → E}
    (hG : ContinuousOn G (Icc 0 r)) : IntervalIntegrable (fun s ↦ w s • G s) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr (hw.smul_continuousOn hG isCompact_Icc)
private lemma intSumSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {r : ℝ}
    (hr : 0 ≤ r) {w : Fin k → ℝ → ℝ} (hw : ∀ i, IntegrableOn (w i) (Icc 0 r) volume)
    {G : Fin k → ℝ → E} (hG : ∀ i, ContinuousOn (G i) (Icc 0 r)) :
    IntervalIntegrable (fun s ↦ ∑ i : Fin k, w i s • G i s) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr <|
    integrable_finsetSum Finset.univ fun i _ ↦ (hw i).smul_continuousOn (hG i) isCompact_Icc
lemma iiSumSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {r : ℝ}
    (hr : 0 ≤ r) {w : Fin k → ℝ → ℝ} (hw : ∀ i, IntegrableOn (w i) (Icc 0 r) volume)
    {G : Fin k → ℝ → E} (hG : ∀ i, ContinuousOn (G i) (Icc 0 r)) :
    (∫ s in (0 : ℝ)..r, ∑ i : Fin k, w i s • G i s) =
      ∑ i : Fin k, ∫ s in (0 : ℝ)..r, w i s • G i s :=
  intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦ iiSmul hr (hw i) (hG i)
lemma ii_coord_le {T q : ℝ} {k : ℕ} (hq : 1 < q) (u : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, ∑ i : Fin k, |u s i| ≤ controlCoordL1 T u :=
  (controlCoordL1_apply T u).symm ▸ (intervalIntegral.integral_of_le ht.1).trans_le
    (setIntegral_mono_set (integrableOn_control_coord hq u) (Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Eventually.of_forall <|
        Ioc_subset_Icc_self.trans <| Icc_subset_Icc_right ht.2))
lemma intOn_coord {T : ℝ} {k : ℕ} {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) (i : Fin k) :
    IntegrableOn (fun t ↦ u t i) (Icc 0 T) volume :=
  (PiLp.proj 2 (fun _ : Fin k ↦ ℝ) i : ControlVec k →L[ℝ] ℝ).integrableOn_comp hu
private lemma intOn_sum_abs {T : ℝ} {k : ℕ} {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) :
    IntegrableOn (fun t ↦ ∑ i : Fin k, |u t i|) (Icc 0 T) volume :=
  integrable_finsetSum _ fun i _ ↦ (intOn_coord hu i).norm
private lemma memLp_control_coord_sum {T q : ℝ} {k : ℕ} (u : ControlLp T k q) :
    MemLp (fun t ↦ ∑ i : Fin k, |u t i|) (ENNReal.ofReal q) (timeMeasure T) :=
  (memLp_finsetSum' Finset.univ fun i _ ↦ ((Lp.memLp u).continuousLinearMap_comp
    (PiLp.proj 2 (fun _ : Fin k ↦ ℝ) i : ControlVec k →L[ℝ] ℝ)).norm).ae_eq
    (Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
lemma norm_sum_smul_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (v : ι → E) {B : ℝ} (hB : ∀ i ∈ s, ‖v i‖ ≤ B) :
    ‖∑ i ∈ s, w i • v i‖ ≤ B * ∑ i ∈ s, |w i| :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ (norm_smul (w i) (v i)).trans_le <|
    Real.norm_eq_abs _ ▸ mul_comm |w i| ‖v i‖ ▸ mul_le_mul_of_nonneg_right (hB i hi)
      (abs_nonneg _)).trans_eq (Finset.mul_sum ..).symm)
lemma continuousOn_extendZeroIcc {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) (y : C(Icc (0 : ℝ) T, E)) : ContinuousOn (extendZeroIcc T y) (Icc 0 T) :=
  (y.continuous.Icc_extend' (h := hT)).continuousOn.congr fun _ ht ↦
    (extendZeroIcc_of_mem y ht).trans (IccExtend_of_mem hT y ht).symm
lemma intOn_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {A : ℝ → E →L[ℝ] F} {b : ℝ → E}
    (hA : ContinuousOn A (Icc 0 T)) (hb : IntegrableOn b (Icc 0 T) volume) :
    IntegrableOn (fun s ↦ A s (b s)) (Icc 0 T) volume :=
  let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  (hb.norm.const_mul (max M 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hA.aestronglyMeasurable measurableSet_Icc).prodMk hb.aestronglyMeasurable))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ((A s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)))
lemma aestronglyMeasurable_state_comp {Θ E : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {n : ℕ} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {G : StateVec n → Θ → E}
    (hG : Measurable fun p : StateVec n × Θ ↦ G p.1 p.2) {X : Θ → StateVec n}
    (hX : AEStronglyMeasurable X μ) : AEStronglyMeasurable (fun θ ↦ G (X θ) θ) μ :=
  (hG.comp (hX.measurable_mk.prodMk measurable_id)).aestronglyMeasurable.congr
    (hX.ae_eq_mk.mono fun θ h ↦ by change G (hX.mk X θ) θ = _; rw [← h])
/-- Bundled Carathéodory ODE solution properties on `[0, T]`. -/
abbrev OdeProps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (T : ℝ) (x₀ : E) (sol : ℝ → E) : Prop :=
  ContinuousOn sol (Icc 0 T) ∧ AbsolutelyContinuousOnInterval sol 0 T ∧
  (∀ t ∈ Icc 0 T, sol t = x₀ + ∫ s in (0 : ℝ)..t, f s (sol s)) ∧
  (∀ᵐ t ∂timeMeasure T, HasDerivAt sol (f t (sol t)) t) ∧ ∀ y : ℝ → E, ContinuousOn y (Icc 0 T) →
    (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, f s (y s)) → EqOn y sol (Icc 0 T)
lemma dite_forwardSol_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {T : ℝ} {x₀ : E} {ℓ : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T ℓ) {sol : ℝ → E}
    (hdef : sol = let _ := Classical.propDecidable; if h : 0 ≤ T ∧ ∃ ℓ',
      ODE.IsCaratheodoryLipschitzOn f 0 T ℓ' then h.2.choose_spec.forwardSol x₀ else fun _ ↦ x₀) :
    EqOn sol (hf.forwardSol x₀) (Icc 0 T) := by
  let _ := Classical.propDecidable; have hex : 0 ≤ T ∧ ∃ ℓ', _ := ⟨hf.le, ℓ, hf⟩
  rw [hdef]; dsimp only; rw [dite_eq_left hex]
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hex.2.choose_spec.continuousOn_forwardSol x₀)
    (hex.2.choose_spec.forwardSol_eq_add_intervalIntegral x₀)
lemma dite_forwardSol_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {T : ℝ} {x₀ : E} {sol : ℝ → E}
    (hdef : sol = let _ := Classical.propDecidable; if h : 0 ≤ T ∧ ∃ ℓ',
      ODE.IsCaratheodoryLipschitzOn f 0 T ℓ' then h.2.choose_spec.forwardSol x₀ else fun _ ↦ x₀) :
    sol 0 = x₀ := by
  let _ := Classical.propDecidable; rw [hdef]; dsimp only
  by_cases h : 0 ≤ T ∧ ∃ ℓ', ODE.IsCaratheodoryLipschitzOn f 0 T ℓ'
  · rw [dite_eq_left h]; exact h.2.choose_spec.forwardSol_initial x₀
  · rw [dite_eq_right h]
lemma dite_ode_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {T : ℝ} {x₀ : E} {ℓ : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T ℓ) {sol : ℝ → E}
    (heq : EqOn sol (hf.forwardSol x₀) (Icc 0 T)) : OdeProps f T x₀ sol := by
  refine ⟨(hf.continuousOn_forwardSol x₀).congr heq,
    (hf.absolutelyContinuousOnInterval_forwardSol x₀).congr fun _ ht ↦
      (heq (uIcc_of_le hf.le ▸ ht)).symm, fun t ht ↦ ?_, ?_,
    fun y hy hsol ↦ (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hy hsol).trans heq.symm⟩
  · rw [heq ht]; exact (hf.forwardSol_eq_add_intervalIntegral x₀ t ht).trans <| congrArg (x₀ + ·) <|
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; rw [heq ⟨hs.1, hs.2.trans ht.2⟩]
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hf.ae_hasDerivAt_forwardSol x₀),
      show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff], show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff]]
      with t hd ht0 htT ht
    exact heq ht ▸ (hd ht).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds
      (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT)) fun _ hs ↦ heq (Ioo_subset_Icc_self hs))
private def lGrid (r : ℝ) (N j : ℕ) : ℝ := (j : ℝ) / ((N : ℝ) + 1) * r
private def lIdx (r : ℝ) (N : ℕ) (s : ℝ) : ℕ := min N ⌊((N : ℝ) + 1) * s / r⌋₊
private lemma lGrid_mem_Icc {r : ℝ} (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    lGrid r N j ∈ Icc 0 r :=
  ⟨by dsimp [lGrid]; positivity, mul_le_of_le_one_left hr <|
    (div_le_one (by positivity)).mpr (by exact_mod_cast hj.trans (Nat.le_succ N))⟩
private lemma tendsto_sum_lGrid_intervalIntegral {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {r : ℝ} (hr0 : 0 < r) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc 0 r) volume) {G : ℝ → E'} (hG : ContinuousOn G (Icc 0 r)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1),
      (∫ s in (0 : ℝ)..r, {τ | lIdx r N τ = j}.indicator w s) • G (lGrid r N j))
      atTop (𝓝 (∫ s in (0 : ℝ)..r, w s • G s)) := by
  have hsum N s : (∑ j ∈ Finset.range (N + 1), ({τ | lIdx r N τ = j}.indicator w s) •
      G (lGrid r N j)) = w s • G (lGrid r N (lIdx r N s)) :=
    (Finset.sum_eq_single (lIdx r N s) (fun _ _ hj ↦ by simp [Ne.symm hj]) fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))) h).trans (by simp)
  have hsmul N j : IntervalIntegrable (fun s ↦ ({τ | lIdx r N τ = j}.indicator w s) •
      G (lGrid r N j)) volume 0 r := (intervalIntegrable_iff_integrableOn_Icc_of_le hr0.le).mpr
    ((hw.indicator ((measurable_const.min (Nat.measurable_floor.comp ((measurable_id.const_mul
      _).div_const r))) (measurableSet_singleton j))).smul_const _)
  have hEq N : (∑ j ∈ Finset.range (N + 1), (∫ s in (0 : ℝ)..r,
      {τ | lIdx r N τ = j}.indicator w s) • G (lGrid r N j)) =
      ∫ s in (0 : ℝ)..r, w s • G (lGrid r N (lIdx r N s)) :=
    (Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_smul_const _ _).symm).trans
      ((intervalIntegral.integral_finsetSum (s := Finset.range (N + 1)) fun j _ ↦
        hsmul N j).symm.trans (intervalIntegral.integral_congr fun s _ ↦ hsum N s))
  simp_rw [hEq]; obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ ‖w s‖ * max M 0)
    (Eventually.of_forall fun N ↦ uIoc_of_le hr0.le ▸ (IntervalIntegrable.sum (Finset.range (N + 1))
      fun j _ ↦ hsmul N j).aestronglyMeasurable.congr (Eventually.of_forall fun s ↦
      (Finset.sum_apply s (Finset.range (N + 1)) _).trans (hsum N s)))
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun s _ ↦ (norm_smul _ _).trans_le <|
      mul_le_mul_of_nonneg_left ((hM _ (lGrid_mem_Icc hr0.le N (min_le_left _ _))).trans
        (le_max_left _ _)) (norm_nonneg _))
    (iiIcc (hw.norm.mul_const _) le_rfl hr0.le le_rfl) ?_
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff]] with s hsr hs
  rw [uIoc_of_le hr0.le] at hs; have hs0 : s ∈ Icc 0 r := Ioc_subset_Icc_self hs
  have hsIoo : s < r := hs.2.lt_of_ne hsr
  have hdist N : ‖lGrid r N (lIdx r N s) - s‖ ≤ r / ((N : ℝ) + 1) := by
    set u := ((N : ℝ) + 1) * s / r; have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hfl : ⌊u⌋₊ ≤ N := Nat.lt_succ_iff.mp <| Nat.floor_lt (by positivity [hs.1.le]) |>.mpr <|
      (div_lt_iff₀ hr0).mpr (by push_cast; nlinarith)
    rw [show lIdx r N s = ⌊u⌋₊ from min_eq_right hfl, Real.norm_eq_abs, abs_le,
      show lGrid r N ⌊u⌋₊ - s = ((⌊u⌋₊ : ℝ) - u) * (r / ((N : ℝ) + 1)) from by
        dsimp [lGrid, u]; field_simp]
    exact ⟨by nlinarith [Nat.lt_floor_add_one u, show 0 ≤ r / ((N : ℝ) + 1) by positivity],
      by nlinarith [Nat.floor_le (by positivity [hs.1.le] : 0 ≤ u),
        show 0 ≤ r / ((N : ℝ) + 1) by positivity]⟩
  exact tendsto_const_nhds.smul <| (hG s hs0).tendsto.comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_iff_norm_sub_tendsto_zero.mpr
      <| squeeze_zero (fun _ ↦ norm_nonneg _) hdist (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (Eventually.of_forall fun N ↦ lGrid_mem_Icc hr0.le N (min_le_left _ _))
private lemma ae_ii_sum_smul {Θ E : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {r : ℝ} (hr0 : 0 < r) {w : Fin k → ℝ → ℝ} (hw : ∀ i, IntegrableOn (w i) (Icc 0 r) volume)
    {G : Fin k → ℝ → Lp E p μ} (hG : ∀ i, ContinuousOn (G i) (Icc 0 r)) {Fθ : Fin k → Θ → ℝ → E}
    (hFθ : ∀ᵐ θ ∂μ, ∀ i, ContinuousOn (Fθ i θ) (Icc 0 r))
    (hgrid : ∀ i N, ∀ j ∈ Finset.range (N + 1),
      (G i (lGrid r N j) : Θ → E) =ᵐ[μ] fun θ ↦ Fθ i θ (lGrid r N j)) :
    ((∑ i : Fin k, ∫ s in (0 : ℝ)..r, w i s • G i s : Lp E p μ) : Θ → E) =ᵐ[μ]
      fun θ ↦ ∑ i : Fin k, ∫ s in (0 : ℝ)..r, w i s • Fθ i θ s := by
  let c i N j := ∫ s in (0 : ℝ)..r, {τ | lIdx r N τ = j}.indicator (w i) s
  have hterm (i : Fin k) : ((∫ s in (0 : ℝ)..r, w i s • G i s : Lp E p μ) : Θ → E) =ᵐ[μ]
      fun θ ↦ ∫ s in (0 : ℝ)..r, w i s • Fθ i θ s := by
    have hI (N : ℕ) : ((∑ j ∈ Finset.range (N + 1), c i N j • G i (lGrid r N j) : Lp E p μ) :
        Θ → E) =ᵐ[μ] fun θ ↦ ∑ j ∈ Finset.range (N + 1), c i N j • Fθ i θ (lGrid r N j) := by
      filter_upwards [MeasureTheory.Lp.coeFn_finsetSum (Finset.range (N + 1))
        (fun j ↦ c i N j • G i (lGrid r N j)), (ae_ball_iff (Finset.countable_toSet _)).mpr
          fun j hj ↦ (Lp.coeFn_smul (c i N j) (G i (lGrid r N j))).trans ((hgrid i N j hj).mono
            fun θ h ↦ by rw [Pi.smul_apply, h])] with θ hs hj
      rw [hs, Finset.sum_apply]; exact Finset.sum_congr rfl fun j hjm ↦ hj j hjm
    obtain ⟨ns, hns, haeB⟩ := (tendstoInMeasure_of_tendsto_Lp
      (tendsto_sum_lGrid_intervalIntegral hr0 (hw i) (hG i))).exists_seq_tendsto_ae
    filter_upwards [haeB, ae_all_iff.mpr hI, hFθ] with θ hxB hIθ hθ
    exact tendsto_nhds_unique hxB (((tendsto_sum_lGrid_intervalIntegral hr0 (hw i) (hθ i)).congr
      fun N ↦ (hIθ N).symm).comp hns.tendsto_atTop)
  filter_upwards [MeasureTheory.Lp.coeFn_finsetSum Finset.univ
    (fun i ↦ ∫ s in (0 : ℝ)..r, w i s • G i s), ae_all_iff.mpr hterm] with θ hs ht
  rw [hs, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ ht i
private lemma aestronglyMeasurable_sum_lGrid_ii {Θ E' : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {k : ℕ}
    {r : ℝ} (hr0 : 0 < r) {w : Fin k → ℝ → ℝ} (hw : ∀ i, IntegrableOn (w i) (Icc 0 r) volume)
    {H : Fin k → Θ → ℝ → E'} (hH_cont : ∀ᵐ θ ∂μ, ∀ i, ContinuousOn (H i θ) (Icc 0 r))
    (hH_meas : ∀ i, ∀ s ∈ Icc 0 r, AEStronglyMeasurable (fun θ ↦ H i θ s) μ) :
    AEStronglyMeasurable (fun θ ↦ ∑ i : Fin k, ∫ s in (0 : ℝ)..r, w i s • H i θ s) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ
    fun i _ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun j hj ↦
      (hH_meas i _ (lGrid_mem_Icc hr0.le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        ).const_smul (∫ s in (0 : ℝ)..r, {τ | lIdx r N τ = j}.indicator (w i) s))
    (hH_cont.mono fun _ hH ↦ _root_.tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_sum_lGrid_intervalIntegral hr0 (hw i) (hH i))
lemma aestronglyMeasurable_linearODE_eval {Θ E : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T q : ℝ}
    {k : ℕ} (hT : 0 ≤ T) (hq : 1 < q) (u v : ControlLp T k q) (y₀ : Θ → E)
    (hy₀ : AEStronglyMeasurable y₀ μ) (J : Fin k → Θ → ℝ → (E →L[ℝ] E))
    (G : Fin k → Θ → ℝ → E) (L : ℝ) (hL : 0 ≤ L)
    (hJ_bnd : ∀ᵐ θ ∂μ, ∀ i, ∀ s ∈ Icc 0 T, ‖J i θ s‖ ≤ L)
    (hJ_cont : ∀ᵐ θ ∂μ, ∀ i, ContinuousOn (J i θ) (Icc 0 T))
    (hJ_meas : ∀ i, ∀ s ∈ Icc 0 T, AEStronglyMeasurable (fun θ ↦ J i θ s) μ)
    (hG_cont : ∀ᵐ θ ∂μ, ∀ i, ContinuousOn (G i θ) (Icc 0 T))
    (hG_meas : ∀ i, ∀ s ∈ Icc 0 T, AEStronglyMeasurable (fun θ ↦ G i θ s) μ) (sol : Θ → ℝ → E)
    (hsol : ∀ᵐ θ ∂μ, ContinuousOn (sol θ) (Icc 0 T) ∧ ∀ r ∈ Icc 0 T, sol θ r = y₀ θ + ∫ s in
      (0 : ℝ)..r, (∑ i : Fin k, u s i • J i θ s (sol θ s) + ∑ i : Fin k, v s i • G i θ s))
    {t : ℝ} (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun θ ↦ sol θ t) μ := by
  have hu := integrableOn_control hq u; have hv := integrableOn_control hq v
  let pic : ℕ → Θ → ℝ → E := Nat.rec (fun θ _ ↦ y₀ θ) fun _ prev θ r ↦ y₀ θ + ∫ s in
    (0 : ℝ)..r, (∑ i : Fin k, u s i • J i θ s (prev θ s) + ∑ i : Fin k, v s i • G i θ s)
  have hcr θ (hJ : ∀ i, ContinuousOn (J i θ) (Icc 0 T)) (hG : ∀ i, ContinuousOn (G i θ) (Icc 0 T))
      {y : ℝ → E} (hy : ContinuousOn y (Icc 0 T)) : IntegrableOn (fun s ↦
        ∑ i : Fin k, u s i • J i θ s (y s) + ∑ i : Fin k, v s i • G i θ s) (Icc 0 T) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (intOn_coord hu i).smul_continuousOn
      ((hJ i).clm_apply hy) isCompact_Icc).add (integrable_finsetSum Finset.univ fun i _ ↦
        (intOn_coord hv i).smul_continuousOn (hG i) isCompact_Icc)
  have hcont m : ∀ᵐ θ ∂μ, ContinuousOn (pic m θ) (Icc 0 T) := Nat.rec
    (Eventually.of_forall fun _ ↦ continuousOn_const) (fun _ ih ↦ ih.and (hJ_cont.and hG_cont)
      |>.mono fun θ ⟨hy, hJ, hG⟩ ↦ continuousOn_const.add (uIcc_of_le hT ▸
        intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hcr θ hJ hG hy))) m
  have hmeas m : ∀ {r : ℝ}, r ∈ Icc 0 T → AEStronglyMeasurable (fun θ ↦ pic m θ r) μ := by
    induction m with | zero => exact fun _ ↦ hy₀ | succ m ih =>
      intro r hr; rcases hr.1.eq_or_lt with rfl | hr0; · simpa [pic] using hy₀
      have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
      refine ((hy₀.add (aestronglyMeasurable_sum_lGrid_ii hr0 (fun i ↦ (intOn_coord hu i).mono_set
        hsub) (hcont m |>.and hJ_cont |>.mono fun _ ⟨hy, hJ⟩ i ↦ ((hJ i).clm_apply hy).mono hsub)
        fun i s hs ↦ isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((hJ_meas i s ⟨hs.1, hs.2.trans hr.2⟩).prodMk (ih ⟨hs.1, hs.2.trans hr.2⟩)))).add
        (aestronglyMeasurable_sum_lGrid_ii hr0 (fun i ↦ (intOn_coord hv i).mono_set hsub)
          (hG_cont.mono fun _ hG i ↦ (hG i).mono hsub) fun i s hs ↦
            hG_meas i s ⟨hs.1, hs.2.trans hr.2⟩)).congr
        (hcont m |>.and (hJ_cont.and hG_cont) |>.mono fun θ ⟨hy, hJ, hG⟩ ↦ ?_)
      have hJc i := ((hJ i).clm_apply hy).mono hsub; have hGc i := (hG i).mono hsub
      change (y₀ θ + _) + _ = y₀ θ + ∫ s in (0 : ℝ)..r, _
      rw [intervalIntegral.integral_add (intSumSmul hr0.le (fun i ↦ (intOn_coord hu i).mono_set
          hsub) hJc) (intSumSmul hr0.le (fun i ↦ (intOn_coord hv i).mono_set hsub) hGc),
        iiSumSmul hr0.le (fun i ↦ (intOn_coord hu i).mono_set hsub) hJc,
        iiSumSmul hr0.le (fun i ↦ (intOn_coord hv i).mono_set hsub) hGc, add_assoc]
  let kw s := L * ∑ i : Fin k, |u s i|; let K r := ∫ s in (0 : ℝ)..r, kw s
  have hk_int : IntegrableOn kw (Icc 0 T) volume := (integrableOn_control_coord hq u).const_mul L
  have hk_exp : IntegrableOn (fun s ↦ kw s * Real.exp (2 * K s)) (Icc 0 T) volume :=
    hk_int.smul_continuousOn (Real.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
      uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hk_int))
      isCompact_Icc
  have hexp2 r (hr : r ∈ Icc 0 T) : (∫ s in (0 : ℝ)..r, kw s * Real.exp (2 * K s)) =
      (Real.exp (2 * K r) - 1) / 2 := by
    have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk_int
    have hΨ : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (2 * K t) / 2) 0 r :=
      (((hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_mul 2
        ).comp_of_contDiffAt (φ := fun t ↦ Real.exp t / 2) fun _ _ ↦
          (Real.contDiff_exp.div_const 2).contDiffAt).mono
        (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
    have hc : ∀ᵐ s, s ∈ uIoc 0 r → kw s * Real.exp (2 * K s) =
        deriv (fun t ↦ Real.exp (2 * K t) / 2) s := hk_i.ae_hasDerivAt_integral.mono
      fun s hs hsr ↦ by rw [uIoc_of_le hr.1] at hsr; exact ((((hs (uIcc_of_le hT ▸
        ⟨hsr.1.le, hsr.2.trans hr.2⟩) 0 left_mem_uIcc).const_mul 2).exp.div_const 2).congr_deriv
        (by ring)).deriv.symm
    rw [intervalIntegral.integral_congr_ae hc, hΨ.integral_deriv_eq_sub]
    simp only [K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hmeas m ht) ?_
  filter_upwards [ae_all_iff.mpr hcont, hJ_bnd, hJ_cont, hG_cont, hsol] with
    θ hpic_c hJb hJc hGc ⟨hsol_c, hsol_eq⟩
  obtain ⟨B0, hB0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.sub hsol_c).norm
  have hB0_nn : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0 (left_mem_Icc.mpr hT))
  have hbm m : ∀ r ∈ Icc 0 T, ‖pic m θ r - sol θ r‖ ≤ (1 / 2 : ℝ) ^ m * B0 * Real.exp (2 * K r)
      := by
    induction m with
    | zero =>
      intro r hr; rw [pow_zero, one_mul]
      have hK_nn : 0 ≤ K r := intervalIntegral.integral_nonneg hr.1 fun _ _ ↦
        mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact (by simpa [pic] using hB0 r hr : ‖pic 0 θ r - sol θ r‖ ≤ B0).trans
        (le_mul_of_one_le_right hB0_nn (Real.one_le_exp (by linarith)))
    | succ m ih =>
      intro r hr
      have hdiff : pic (m + 1) θ r - sol θ r =
          ∫ s in (0 : ℝ)..r, ∑ i : Fin k, u s i • J i θ s (pic m θ s - sol θ s) := by
        rw [hsol_eq r hr, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (iiIcc (hcr θ hJc hGc (hpic_c m)) le_rfl hr.1 hr.2)
          (iiIcc (hcr θ hJc hGc hsol_c) le_rfl hr.1 hr.2)]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub, ← map_sub]
      have hpt : ∀ᵐ s, s ∈ Ioc 0 r → ‖∑ i : Fin k, u s i • J i θ s (pic m θ s - sol θ s)‖ ≤
          ((1 / 2 : ℝ) ^ m * B0) * (kw s * Real.exp (2 * K s)) :=
        Eventually.of_forall fun s hs ↦ have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
          (norm_sum_smul_le _ _ _ fun i _ ↦ ((J i θ s).le_opNorm _).trans
            (mul_le_mul (hJb i s hsT) (ih s hsT) (norm_nonneg _) hL)).trans_eq (by dsimp [kw]; ring)
      exact (((hdiff ▸ ((intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (iiIcc
        (hk_exp.const_mul _) le_rfl hr.1 hr.2)).trans_eq ((intervalIntegral.integral_const_mul _
        _).trans (congrArg _ (hexp2 r hr)))))).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
        (by positivity))).trans_eq (by ring)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ hbm m t ht) <| by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const B0).mul_const (Real.exp (2 * K t))
lemma controlCoordL1_le_Umax {T q R : ℝ} {k : ℕ} (hT : 0 ≤ T) (hq : 1 < q)
    {u : ControlLp T k q} (hu : ‖u‖ ≤ R) :
    controlCoordL1 T u ≤ Real.sqrt k * (T ^ (1 - 1 / q) * R) :=
  have _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  (controlCoordL1_le_sqrt_mul_controlBochnerL1 (integrableOn_control hq u)).trans
    (mul_le_mul_of_nonneg_left ((controlBochnerL1_le_rpow_mul_norm hT hq u).trans
      (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hT _))) (Real.sqrt_nonneg _))
lemma weakTendsto_norm_bound {T q : ℝ} {k : ℕ} [Fact (1 ≤ ENNReal.ofReal q)]
    {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
    ∃ R, 0 ≤ R ∧ ‖uInf‖ ≤ R ∧ ∀ m, ‖uSeq m‖ ≤ R :=
  let ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
    (weakTendsto_iff.mp hw).isBounded_range_of_toWeakSpace
  ⟨max (max R₀ ‖uInf‖) 0, le_max_right _ _, (le_max_right _ _).trans (le_max_left _ _),
    fun m ↦ ((hR₀ _ (mem_range_self m)).trans (le_max_left _ _)).trans (le_max_left _ _)⟩
/-! ### 2. Smooth Field Predicate (`\label{ass:fields_C1}`) & Pointwise Linearized ODE -/
section SmoothFieldsAndPointwiseLin
variable {Θ : Type*} {n k : ℕ}
/-- Parameter-wise $C^{1,1}$ smoothness holding $\mu$-a.e. (`\label{ass:fields_C1}`). -/
def GoodSmoothParam (F : Fin k → StateVec n → Θ → StateVec n) (L' : ℝ) (θ : Θ) : Prop :=
  (∀ i : Fin k, ContDiff ℝ 1 (fun x ↦ F i x θ)) ∧ ∀ (i : Fin k) (x₁ x₂ : StateVec n),
    ‖fderiv ℝ (fun x ↦ F i x θ) x₁ - fderiv ℝ (fun x ↦ F i x θ) x₂‖ ≤ L' * ‖x₁ - x₂‖
theorem goodSmoothParam_def (F : Fin k → StateVec n → Θ → StateVec n) (L' : ℝ) (θ : Θ) :
    GoodSmoothParam F L' θ = ((∀ i : Fin k, ContDiff ℝ 1 (fun x ↦ F i x θ)) ∧ ∀ (i : Fin k)
      (x₁ x₂ : StateVec n), ‖fderiv ℝ (fun x ↦ F i x θ) x₁ - fderiv ℝ (fun x ↦ F i x θ) x₂‖ ≤
      L' * ‖x₁ - x₂‖) := by rfl
@[simp, grind =] theorem goodSmoothParam_iff {F : Fin k → StateVec n → Θ → StateVec n}
    {L' : ℝ} {θ : Θ} : GoodSmoothParam F L' θ ↔ (∀ i : Fin k, ContDiff ℝ 1 (fun x ↦ F i x θ)) ∧
    ∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖fderiv ℝ (fun x ↦ F i x θ) x₁ - fderiv ℝ (fun x ↦ F i x θ)
    x₂‖ ≤ L' * ‖x₁ - x₂‖ := by rfl
theorem SmoothFieldAssumptionsWith.ae_goodSmoothParam [MeasurableSpace Θ] {μ : Measure Θ}
    {F : Fin k → StateVec n → Θ → StateVec n} {L' : ℝ} (hFs : SmoothFieldAssumptionsWith F μ L') :
    ∀ᵐ θ ∂μ, GoodSmoothParam F L' θ :=
  let ⟨_, hc, _, hlip⟩ := smoothFieldAssumptionsWith_iff.mp hFs
  hlip.mono fun _ hθ ↦ goodSmoothParam_iff.mpr ⟨fun i ↦ hc i _, hθ⟩
/-- Mean-value bound $\|\nabla_x F_i(x, \theta)\| \le L$ from `GoodFieldParam`. -/
theorem GoodFieldParam.norm_fderiv_le {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} {θ : Θ}
    (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ) (i : Fin k) (x : StateVec n) :
    ‖fderiv ℝ (fun y ↦ F i y θ) x‖ ≤ L :=
  (norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L)
    fun x₁ x₂ ↦ by simpa [dist_eq_norm, Real.coe_toNNReal L hL] using
      (goodFieldParam_iff.mp hθ).1 i x₁ x₂)).trans_eq (Real.coe_toNNReal L hL)
/-- Second-order Taylor remainder bound on $F_i(\cdot, \theta)$. -/
theorem GoodSmoothParam.norm_sub_sub_fderiv_le {F : Fin k → StateVec n → Θ → StateVec n}
    {L' : ℝ} {θ : Θ} (hs : GoodSmoothParam F L' θ) (i : Fin k) (x₁ x₂ : StateVec n) :
    ‖F i x₂ θ - F i x₁ θ - fderiv ℝ (fun y ↦ F i y θ) x₁ (x₂ - x₁)‖ ≤
      (L' / 2) * ‖x₂ - x₁‖ ^ 2 := by
  let d := x₂ - x₁; let φ (τ : ℝ) := F i (x₁ + τ • d) θ - τ • fderiv ℝ (fun y ↦ F i y θ) x₁ d
  let ψ (τ : ℝ) := (fderiv ℝ (fun y ↦ F i y θ) (x₁ + τ • d) - fderiv ℝ (fun y ↦ F i y θ) x₁) d
  have hder τ : HasDerivAt φ (ψ τ) τ :=
    (((((hs.1 i).differentiable one_ne_zero (x₁ + τ • d)).hasFDerivAt).comp_hasDerivAt τ
      ((hasDerivAt_id τ).smul_const d |>.const_add x₁ |>.congr_deriv (one_smul ℝ d))).sub
      ((hasDerivAt_id τ).smul_const (fderiv ℝ (fun y ↦ F i y θ) x₁ d) |>.congr_deriv
        (one_smul ℝ _))).congr_deriv (by simp [ψ])
  have hint : F i x₂ θ - F i x₁ θ - fderiv ℝ (fun y ↦ F i y θ) x₁ d = ∫ τ in (0 : ℝ)..1, ψ τ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hder τ) ((((((hs.1
      i).continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul
      continuous_const))).sub continuous_const).clm_apply continuous_const).intervalIntegrable _ _)]
    simp only [φ, d, one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero]; abel
  have hid : ∫ τ in (0 : ℝ)..1, τ = 1 / 2 := by
    rw [show (fun τ : ℝ ↦ τ) = id from rfl, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ τ * τ / 2) (fun τ _ ↦ (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).div_const
        2).congr_deriv (by ring)) continuousOn_id.intervalIntegrable]; norm_num
  have hgi : IntervalIntegrable (fun τ : ℝ ↦ (L' * ‖d‖ ^ 2) * τ) volume 0 1 :=
    ((continuous_const (y := L' * ‖d‖ ^ 2)).mul (continuous_id' : Continuous fun τ : ℝ ↦ τ)
      ).intervalIntegrable 0 1
  exact hint ▸ ((intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun τ hτ ↦ ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hs.2 i (x₁ + τ • d) x₁) (norm_nonneg _))).trans_eq (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le]; ring)) hgi).trans_eq
    (by rw [intervalIntegral.integral_const_mul, hid])).trans_eq (by ring)
/-- Linearized matrix $\sum_{i=1}^k u_i(t) \nabla_x F_i(x_u^\theta(t), \theta)$. -/
def linMatrix (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : StateVec n →L[ℝ] StateVec n :=
  ∑ i : Fin k, u t i • fderiv ℝ (fun x ↦ F i x θ) (pointwiseTraj T F x₀ u θ t)
theorem linMatrix_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : linMatrix T F x₀ u θ t = ∑ i : Fin k, u t i •
    fderiv ℝ (fun x ↦ F i x θ) (pointwiseTraj T F x₀ u θ t) := by rfl
@[simp, grind =] theorem linMatrix_apply (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : linMatrix T F x₀ u θ t =
    ∑ i : Fin k, u t i • fderiv ℝ (fun x ↦ F i x θ) (pointwiseTraj T F x₀ u θ t) := by rfl
/-- Linearized forcing term $\sum_{i=1}^k v_i(t) F_i(x_u^\theta(t), \theta)$. -/
def linForcing (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u v : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : StateVec n :=
  ∑ i : Fin k, v t i • F i (pointwiseTraj T F x₀ u θ t) θ
theorem linForcing_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u v : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : linForcing T F x₀ u v θ t = ∑ i : Fin k, v t i •
    F i (pointwiseTraj T F x₀ u θ t) θ := by rfl
@[simp, grind =] theorem linForcing_apply (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : linForcing T F x₀ u v θ t =
    ∑ i : Fin k, v t i • F i (pointwiseTraj T F x₀ u θ t) θ := by rfl
/-- Right-hand side of the pointwise linearized ODE (`\label{eq:ODE_y}`). -/
def pointwiseLinRHS (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u v : ℝ → ControlVec k) (θ : Θ) (t : ℝ) (y : StateVec n) : StateVec n :=
  linMatrix T F x₀ u θ t y + linForcing T F x₀ u v θ t
theorem pointwiseLinRHS_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) (θ : Θ) (t : ℝ) (y : StateVec n) :
    pointwiseLinRHS T F x₀ u v θ t y = linMatrix T F x₀ u θ t y + linForcing T F x₀ u v θ t :=
  by rfl
@[simp, grind =] theorem pointwiseLinRHS_apply (T : ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k)
    (θ : Θ) (t : ℝ) (y : StateVec n) : pointwiseLinRHS T F x₀ u v θ t y =
    linMatrix T F x₀ u θ t y + linForcing T F x₀ u v θ t := by rfl
private lemma continuousOn_pointwiseTraj_of_intOn {T L C : ℝ} (hT : 0 ≤ T)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) {u : ℝ → ControlVec k} (hu : IntegrableOn u (Icc 0 T) volume) :
    ContinuousOn (pointwiseTraj T F x₀ u θ) (Icc 0 T) :=
  let hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ hu
  (hf.continuousOn_forwardSol (x₀ θ)).congr (pointwiseTraj_eqOn_forwardSol hf)
lemma aestronglyMeasurable_linMatrix {T L C L' : ℝ} (hT : 0 ≤ T)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) :
    AEStronglyMeasurable (linMatrix T F x₀ u θ) (volume.restrict (Icc 0 T)) :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (intOn_coord hu
    i).aestronglyMeasurable.smul ((((hs.1 i).continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_pointwiseTraj_of_intOn hT x₀ hθ hu)).aestronglyMeasurable measurableSet_Icc)
lemma norm_linMatrix_le {T L C : ℝ} (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    (x₀ : Θ → StateVec n) {θ : Θ} (hθ : GoodFieldParam F L C θ) (u : ℝ → ControlVec k) (t : ℝ) :
    ‖linMatrix T F x₀ u θ t‖ ≤ L * ∑ i : Fin k, |u t i| :=
  norm_sum_smul_le _ _ _ fun i _ ↦ hθ.norm_fderiv_le hL i _
lemma integrableOn_linForcing {T L C : ℝ} (hT : 0 ≤ T)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) {u v : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) (hv : IntegrableOn v (Icc 0 T) volume) :
    IntegrableOn (linForcing T F x₀ u v θ) (Icc 0 T) volume :=
  integrable_finsetSum Finset.univ fun i _ ↦ (intOn_coord hv i).smul_continuousOn
    ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max L 0)) (f := fun x ↦ F i x θ)
      fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right L 0)]
        exact ((goodFieldParam_iff.mp hθ).1 i x₁ x₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
      ).continuous.comp_continuousOn (continuousOn_pointwiseTraj_of_intOn hT x₀ hθ hu))
    isCompact_Icc
lemma isCaratheodoryLipschitzOn_linOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T L C : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    (x₀ : Θ → StateVec n) {θ : Θ} (hθ : GoodFieldParam F L C θ) {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) {A : ℝ → E →L[ℝ] E}
    (hAm : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    (hAn : ∀ t, ‖A t‖ ≤ ‖linMatrix T F x₀ u θ t‖) {b : ℝ → E}
    (hb : IntegrableOn b (Icc 0 T) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun t y ↦ A t y + b t) 0 T (fun t ↦ L * ∑ i : Fin k, |u t i|) :=
  have hle t : ‖A t‖ ≤ L * ∑ i : Fin k, |u t i| := (hAn t).trans (norm_linMatrix_le hL x₀ hθ u t)
  have hf := ODE.isCaratheodoryLipschitzOn_linear hT hAm (((intOn_sum_abs hu).const_mul L).mono'
    hAm.norm (Eventually.of_forall fun t ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hle t)) hb
  ⟨hf.le, (intOn_sum_abs hu).const_mul L, Eventually.of_forall fun _ ↦ by positivity,
    hf.aestronglyMeasurable, hf.integrableOn_zero, hf.ae_lipschitz.mono fun t ht x y ↦
      (ht x y).trans (mul_le_mul_of_nonneg_right (hle t) (norm_nonneg _))⟩
/-- Carathéodory-Lipschitz property of `pointwiseLinRHS` on $[0, T]$. -/
theorem isCaratheodoryLipschitzOn_pointwiseLinRHS {T L C L' : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) {u v : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) (hv : IntegrableOn v (Icc 0 T) volume) :
    ODE.IsCaratheodoryLipschitzOn (pointwiseLinRHS T F x₀ u v θ) 0 T
      (fun t ↦ L * ∑ i : Fin k, |u t i|) :=
  isCaratheodoryLipschitzOn_linOp hT hL x₀ hθ hu (aestronglyMeasurable_linMatrix hT x₀ hθ hs hu)
    (fun _ ↦ le_rfl) (integrableOn_linForcing hT x₀ hθ hu hv)
/-- Pointwise linearized trajectory $y_{u,v}^\theta : \mathbb{R} \to \mathbb{R}^n$ (`eq:ODE_y`). -/
def pointwiseLinTraj (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u v : ℝ → ControlVec k) (θ : Θ) : ℝ → StateVec n := let _ := Classical.propDecidable
  if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (pointwiseLinRHS T F x₀ u v θ) 0 T ℓ then
    h.2.choose_spec.forwardSol 0 else fun _ ↦ 0
theorem pointwiseLinTraj_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) (θ : Θ) : pointwiseLinTraj T F x₀ u v θ =
    (let _ := Classical.propDecidable
      if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (pointwiseLinRHS T F x₀ u v θ) 0 T ℓ then
        h.2.choose_spec.forwardSol 0 else fun _ ↦ 0) := by rfl
@[simp, grind =] theorem pointwiseLinTraj_zero (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) (θ : Θ) :
    pointwiseLinTraj T F x₀ u v θ 0 = 0 := dite_forwardSol_zero (pointwiseLinTraj_def ..)
section PointwiseLinProps
variable {T L C L' q : ℝ} {F : Fin k → StateVec n → Θ → StateVec n} {x₀ : Θ → StateVec n} {θ : Θ}
private lemma plinProps (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u v : ControlLp T k q) :
    OdeProps (pointwiseLinRHS T F x₀ u v θ) T 0 (pointwiseLinTraj T F x₀ u v θ) :=
  let hf := isCaratheodoryLipschitzOn_pointwiseLinRHS hT hL x₀ hθ hs (integrableOn_control hq u)
    (integrableOn_control hq v)
  dite_ode_props hf (dite_forwardSol_eqOn hf (pointwiseLinTraj_def ..))
theorem continuousOn_pointwiseLinTraj (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u v : ControlLp T k q) :
    ContinuousOn (pointwiseLinTraj T F x₀ u v θ) (Icc 0 T) := (plinProps hT hL hθ hs hq u v).1
theorem absolutelyContinuousOnInterval_pointwiseLinTraj (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u v : ControlLp T k q) : AbsolutelyContinuousOnInterval (pointwiseLinTraj T F x₀ u v θ) 0 T :=
  (plinProps hT hL hθ hs hq u v).2.1
theorem pointwiseLinTraj_eq_add_intervalIntegral (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u v : ControlLp T k q) : ∀ t ∈ Icc 0 T, pointwiseLinTraj T F x₀ u v θ t = ∫ s in (0 : ℝ)..t,
    pointwiseLinRHS T F x₀ u v θ s (pointwiseLinTraj T F x₀ u v θ s) := fun t ht ↦ by
  simpa only [zero_add] using (plinProps hT hL hθ hs hq u v).2.2.1 t ht
theorem ae_hasDerivAt_pointwiseLinTraj (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u v : ControlLp T k q) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (pointwiseLinTraj T F x₀ u v θ)
      (pointwiseLinRHS T F x₀ u v θ t (pointwiseLinTraj T F x₀ u v θ t)) t :=
  (plinProps hT hL hθ hs hq u v).2.2.2.1
theorem eqOn_pointwiseLinTraj_of_eq_add_intervalIntegral (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u v : ControlLp T k q) {y : ℝ → StateVec n} (hy : ContinuousOn y (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, y t = ∫ s in (0 : ℝ)..t, pointwiseLinRHS T F x₀ u v θ s (y s)) :
    EqOn y (pointwiseLinTraj T F x₀ u v θ) (Icc 0 T) :=
  (plinProps hT hL hθ hs hq u v).2.2.2.2 y hy fun t ht ↦ by simpa only [zero_add] using hsol t ht
/-- Measurability of $\theta \mapsto y_{u,v}^\theta(t)$ for $t \in [0, T]$. -/
theorem measurable_pointwiseLinTraj_eval [MeasurableSpace Θ] {μ : Measure Θ} (hT : 0 ≤ T)
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ)
    (hx₀ : AEStronglyMeasurable x₀ μ) (hq : 1 < q) (u v : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun θ ↦ pointwiseLinTraj T F x₀ u v θ t) μ := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hgood := hFLC.ae_goodFieldParam.and hFsL'.ae_goodSmoothParam
  refine aestronglyMeasurable_linearODE_eval hT hq u v (fun _ ↦ 0) aestronglyMeasurable_const
    (fun i θ s ↦ fderiv ℝ (fun x ↦ F i x θ) (pointwiseTraj T F x₀ u θ s))
    (fun i θ s ↦ F i (pointwiseTraj T F x₀ u θ s) θ) L hL
    (hFLC.ae_goodFieldParam.mono fun _ hθ i s _ ↦ hθ.norm_fderiv_le hL i _)
    (hgood.mono fun _ ⟨hθ, hs⟩ i ↦ ((hs.1 i).continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_pointwiseTraj hT x₀ hθ hq u))
    (fun i _ hs ↦ aestronglyMeasurable_state_comp (G := fun x θ ↦ fderiv ℝ (fun y ↦ F i y θ) x)
      ((smoothFieldAssumptionsWith_iff.mp hFsL').2.2.1 i)
      (measurable_pointwiseTraj_eval hT hF hx₀ hq u hs))
    (hgood.mono fun _ ⟨hθ, hs⟩ i ↦ (hs.1 i).continuous.comp_continuousOn
      (continuousOn_pointwiseTraj hT x₀ hθ hq u))
    (fun i _ hs ↦ aestronglyMeasurable_state_comp (G := fun x θ ↦ F i x θ)
      ((fieldAssumptionsWith_iff.mp hFLC).2.2.1 i)
      (measurable_pointwiseTraj_eval hT hF hx₀ hq u hs)) (fun θ r ↦ pointwiseLinTraj T F x₀ u v θ r)
    (hgood.mono fun θ ⟨hθ, hs⟩ ↦ ⟨continuousOn_pointwiseLinTraj hT hL hθ hs hq u v, fun r hr ↦ by
      rw [zero_add, pointwiseLinTraj_eq_add_intervalIntegral hT hL hθ hs hq u v r hr]
      simp [pointwiseLinRHS_apply, linMatrix_apply, linForcing_apply]⟩) ht
/-- Pointwise Grönwall growth estimate on $y_{u,v}^\theta$. -/
theorem norm_pointwiseLinTraj_le (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u v : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖pointwiseLinTraj T F x₀ u v θ t‖ ≤ (C + L * (‖x₀ θ‖ + C *
    controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u)) * Real.exp (L * controlCoordL1 T u) *
    controlCoordL1 T v := by
  by_cases hk : k = 0
  · subst hk; simpa [pointwiseLinRHS_apply, controlCoordL1_apply] using
      pointwiseLinTraj_eq_add_intervalIntegral hT hL hθ hs hq u v t ht
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans ((goodFieldParam_iff.mp hθ).2 ⟨0, Nat.pos_of_ne_zero hk⟩)
  have hf := isCaratheodoryLipschitzOn_pointwiseLinRHS hT hL x₀ hθ hs (integrableOn_control hq u)
    (integrableOn_control hq v)
  have hsub := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ (0 : StateVec n))
    (x₂ := fun _ ↦ (0 : StateVec n)) hf (continuousOn_pointwiseLinTraj hT hL hθ hs hq u v)
    continuousOn_const (by simp [IntegrableOn]) (fun r hr ↦ by
      simpa only [pointwiseLinTraj_zero, zero_add] using
        pointwiseLinTraj_eq_add_intervalIntegral hT hL hθ hs hq u v r hr) (fun _ _ ↦ by simp) t ht
  simp only [pointwiseLinTraj_zero, sub_zero, norm_zero, zero_add] at hsub
  set B := C + L * (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u)
  have hB0 : 0 ≤ B := by have _ := controlCoordL1_nonneg T u; positivity
  have hlin : ∫ s in (0 : ℝ)..t, ‖pointwiseLinRHS T F x₀ u v θ s 0‖ ≤ B * controlCoordL1 T v :=
    ((intervalIntegral.integral_mono_on ht.1 (iiIcc hf.integrableOn_zero.norm le_rfl ht.1 ht.2)
      (iiIcc ((integrableOn_control_coord hq v).const_mul B) le_rfl ht.1 ht.2) fun s hsi ↦ by
        simp only [pointwiseLinRHS_apply, map_zero, zero_add, linForcing_apply]
        exact norm_sum_smul_le _ _ _ fun i _ ↦ ((hθ.norm_le i _).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (norm_pointwiseTraj_le hT x₀ hθ hq u ⟨hsi.1,
            hsi.2.trans ht.2⟩) hL))).trans_eq (by dsimp [B]; ring)).trans_eq
      (intervalIntegral.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
      (ii_coord_le hq v ht) hB0)
  have hexp : Real.exp (∫ s in (0 : ℝ)..t, L * ∑ i : Fin k, |u s i|) ≤
      Real.exp (L * controlCoordL1 T u) := Real.exp_le_exp.mpr <|
    (intervalIntegral.integral_const_mul L _).symm ▸
      mul_le_mul_of_nonneg_left (ii_coord_le hq u ht) hL
  exact (hsub.trans (mul_le_mul hlin hexp (Real.exp_nonneg _)
    (mul_nonneg hB0 (controlCoordL1_nonneg T v)))).trans_eq (by ring)
end PointwiseLinProps
end SmoothFieldsAndPointwiseLin

/-! ### 3. Banach-Space Linearized Field $\mathcal{G}_{u,v}$ and Trajectory $Y^{u,v}$ -/
section EnsembleLinearized
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {n k : ℕ}
/-- Banach-space linearized ensemble vector field $\mathcal{G}_{u,v}(t, Y)$
(`eq:def_diff_field_Banach`). -/
def ensembleLinField (T : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k)
    (t : ℝ) (Y : EnsembleLp Θ μ n p₀) : EnsembleLp Θ μ n p₀ :=
  let X := extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) t
  (∑ i : Fin k, u t i • toLpOrZero (ENNReal.ofReal p₀) μ
    (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y θ))) +
  (∑ i : Fin k, v t i • toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X θ) θ))
theorem ensembleLinField_def (T : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k)
    (t : ℝ) (Y : EnsembleLp Θ μ n p₀) : ensembleLinField T μ p₀ F x₀ u v t Y =
    let X := extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) t
    (∑ i : Fin k, u t i • toLpOrZero (ENNReal.ofReal p₀) μ
      (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y θ))) +
    (∑ i : Fin k, v t i • toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X θ) θ)) := by rfl
@[simp, grind =] theorem ensembleLinField_apply (T : ℝ) (μ : Measure Θ) (p₀ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) (t : ℝ) (Y : EnsembleLp Θ μ n p₀) :
    ensembleLinField T μ p₀ F x₀ u v t Y = (∑ i : Fin k, u t i • toLpOrZero (ENNReal.ofReal p₀) μ
      (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) t θ)
        (Y θ))) + (∑ i : Fin k, v t i • toLpOrZero (ENNReal.ofReal p₀) μ
      (fun θ ↦ F i (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) t θ) θ)) := by rfl
/-- Continuous linearized ensemble trajectory $Y^{u,v} \in C^0([0, T], L^{p_0}_\mu)$
(`eq:diff_eq_Y`). -/
def ensembleLinTraj (T : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) :
    C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀) := let _ := Classical.propDecidable
  if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (ensembleLinField T μ p₀ F x₀ u v) 0 T ℓ
    then ⟨fun t : Icc (0 : ℝ) T ↦ h.2.choose_spec.forwardSol 0 t.1,
      (h.2.choose_spec.continuousOn_forwardSol 0).comp_continuous continuous_subtype_val
        Subtype.prop⟩ else ContinuousMap.const _ 0
theorem ensembleLinTraj_def (T : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) :
    ensembleLinTraj T μ p₀ F x₀ u v = (let _ := Classical.propDecidable
      if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (ensembleLinField T μ p₀ F x₀ u v) 0 T ℓ
        then ⟨fun t : Icc (0 : ℝ) T ↦ h.2.choose_spec.forwardSol 0 t.1,
          (h.2.choose_spec.continuousOn_forwardSol 0).comp_continuous continuous_subtype_val
            Subtype.prop⟩ else ContinuousMap.const _ 0) := by rfl
private lemma ensembleLinTraj_apply_eq_forwardSol {T p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} {x₀ : Θ → StateVec n} {u v : ℝ → ControlVec k}
    {ℓ : ℝ → ℝ} (hf : ODE.IsCaratheodoryLipschitzOn (ensembleLinField T μ p₀ F x₀ u v) 0 T ℓ)
    (t : Icc (0 : ℝ) T) : ensembleLinTraj T μ p₀ F x₀ u v t = hf.forwardSol 0 t.1 := by
  let _ := Classical.propDecidable; have hex : 0 ≤ T ∧ ∃ ℓ', _ := ⟨hf.le, ℓ, hf⟩
  rw [ensembleLinTraj_def]; dsimp only; rw [dite_eq_left hex]
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hex.2.choose_spec.continuousOn_forwardSol 0)
    (hex.2.choose_spec.forwardSol_eq_add_intervalIntegral 0) t.2
@[simp, grind =] theorem ensembleLinTraj_zero {T : ℝ} (hT : 0 ≤ T) (μ : Measure Θ) (p₀ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) :
    ensembleLinTraj T μ p₀ F x₀ u v ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
  let _ := Classical.propDecidable; rw [ensembleLinTraj_def]; dsimp only
  by_cases h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (ensembleLinField T μ p₀ F x₀ u v) 0 T ℓ
  · rw [dite_eq_left h]; exact h.2.choose_spec.forwardSol_initial 0
  · rw [dite_eq_right h]; rfl
/-- Bochner-Sobolev $W^{1,q}((0, T), L^{p_0}_\mu)$ linearized ensemble trajectory. -/
def ensembleLinTrajW1q (T q : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ControlLp T k q) : BochnerW1q T q (EnsembleLp Θ μ n p₀) :=
  let _ := Classical.propDecidable
  if h : 0 < T ∧ 1 < q ∧ IsLqLipschitz T q (ensembleLinField T μ p₀ F x₀ u v) then
    (existsUnique_bochnerW1q_ode h.1 h.2.1 h.2.2 0).2.choose else 0
theorem ensembleLinTrajW1q_def (T q : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u v : ControlLp T k q) : ensembleLinTrajW1q T q μ p₀ F x₀ u v =
    (let _ := Classical.propDecidable
      if h : 0 < T ∧ 1 < q ∧ IsLqLipschitz T q (ensembleLinField T μ p₀ F x₀ u v) then
        (existsUnique_bochnerW1q_ode h.1 h.2.1 h.2.2 0).2.choose else 0) := by rfl
section AnyMeasureLinearized
variable {p₀ L C L' : ℝ} {F : Fin k → StateVec n → Θ → StateVec n}
theorem memLp_fderiv_field_comp (hF : FieldAssumptionsWith F μ L C)
    (hFs : SmoothFieldAssumptionsWith F μ L') (i : Fin k) (X Y : EnsembleLp Θ μ n p₀) :
    MemLp (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y θ)) (ENNReal.ofReal p₀) μ :=
  ((Lp.memLp Y).norm.const_mul L).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((aestronglyMeasurable_state_comp (G := fun x θ ↦ fderiv ℝ (fun y ↦ F i y θ) x)
        ((smoothFieldAssumptionsWith_iff.mp hFs).2.2.1 i)
        (Lp.aestronglyMeasurable X)).prodMk (Lp.aestronglyMeasurable Y)))
    (hF.ae_goodFieldParam.mono fun _ hθ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hθ.norm_fderiv_le (fieldAssumptionsWith_iff.mp hF).1.le i _)
        (norm_nonneg _)))
private lemma norm_fderiv_toLpOrZero_sub_le
    (hF : FieldAssumptionsWith F μ L C) (hFs : SmoothFieldAssumptionsWith F μ L')
    (i : Fin k) (X Y₁ Y₂ : EnsembleLp Θ μ n p₀) :
    ‖toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y₁ θ)) -
      toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y₂ θ))‖ ≤
      L * ‖Y₁ - Y₂‖ := by
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  have h1 := memLp_fderiv_field_comp hF hFs i X Y₁; have h2 := memLp_fderiv_field_comp hF hFs i X Y₂
  rw [toLpOrZero_of_memLp h1, toLpOrZero_of_memLp h2, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top)
    <| (eLpNorm_mono_ae (h1.sub h2).aestronglyMeasurable (g := L •
      ((Y₁ - Y₂ : EnsembleLp Θ μ n p₀) : Θ → StateVec n)) (hF.ae_goodFieldParam.and
        (Lp.coeFn_sub Y₁ Y₂) |>.mono fun θ ⟨hθ, hs⟩ ↦ by
          change ‖_‖ ≤ ‖L • ((Y₁ - Y₂ : EnsembleLp Θ μ n p₀) : Θ → StateVec n) θ‖
          rw [Pi.sub_apply, ← map_sub, hs, Pi.sub_apply, norm_smul, Real.norm_of_nonneg hL]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hθ.norm_fderiv_le hL i _) (norm_nonneg _)))).trans_eq <| by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hL]).trans_eq <| by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL]
/-- Lipschitz bound on $\mathcal{G}_{u,v}(t, \cdot)$ with explicit modulus
$L \sum_{i=1}^k |u_i(t)|$. -/
theorem norm_ensembleLinField_sub_le [Fact (1 ≤ ENNReal.ofReal p₀)] {T : ℝ}
    (hF : FieldAssumptionsWith F μ L C) (hFs : SmoothFieldAssumptionsWith F μ L')
    (x₀ : Θ → StateVec n) (u v : ℝ → ControlVec k) (t : ℝ) (Y₁ Y₂ : EnsembleLp Θ μ n p₀) :
    ‖ensembleLinField T μ p₀ F x₀ u v t Y₁ - ensembleLinField T μ p₀ F x₀ u v t Y₂‖ ≤
      (L * ∑ i : Fin k, |u t i|) * ‖Y₁ - Y₂‖ := by
  simp only [ensembleLinField_apply, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    ← smul_sub]
  exact (norm_sum_smul_le Finset.univ (fun i ↦ u t i) _ fun i _ ↦
    norm_fderiv_toLpOrZero_sub_le hF hFs i _ Y₁ Y₂).trans_eq (by ring)
private lemma continuousOn_fderiv_toLpOrZero {T : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptionsWith F μ L C) (hFs : SmoothFieldAssumptionsWith F μ L')
    {X Y : ℝ → EnsembleLp Θ μ n p₀} (hX : ContinuousOn X (Icc 0 T))
    (hY : ContinuousOn Y (Icc 0 T)) (i : Fin k) : ContinuousOn (fun t ↦ toLpOrZero
    (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X t θ) (Y t θ))) (Icc 0 T) := by
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro r t ht
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hXc :=
    ((hX.comp_continuous continuous_subtype_val Subtype.prop).tendsto t).comp (ht.comp hns)
  have hYc :=
    ((hY.comp_continuous continuous_subtype_val Subtype.prop).tendsto t).comp (ht.comp hns)
  obtain ⟨ms, hms, hXae⟩ := (tendstoInMeasure_of_tendsto_Lp hXc).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let f1 j := toLpOrZero (ENNReal.ofReal p₀) μ
    (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X (r (ns (ms j))).1 θ) (Y (r (ns (ms j))).1 θ))
  let f2 j := toLpOrZero (ENNReal.ofReal p₀) μ
    (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X (r (ns (ms j))).1 θ) (Y t.1 θ))
  let gLp := toLpOrZero (ENNReal.ofReal p₀) μ
    (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X t.1 θ) (Y t.1 θ))
  have ht1 : Tendsto (fun j ↦ f1 j - f2 j) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa [f1, f2] using norm_fderiv_toLpOrZero_sub_le hF hFs i _ _ (Y t.1))
      (by simpa using
        ((tendsto_iff_norm_sub_tendsto_zero.mp (hYc.comp hms.tendsto_atTop)).const_mul L))
  have ht2 : Tendsto (fun j ↦ f2 j) atTop (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (l := atTop)
      (C := Real.toNNReal (2 * L)) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun j ↦ (memLp_fderiv_field_comp hF hFs i _ _).aestronglyMeasurable)
      (Lp.memLp (Y t.1)) (Eventually.of_forall fun j ↦ hF.ae_goodFieldParam.mono fun θ hθ ↦ by
        have h1 : ‖fderiv ℝ (fun x ↦ F i x θ) (X (r (ns (ms j))).1 θ) (Y t.1 θ) -
            fderiv ℝ (fun x ↦ F i x θ) (X t.1 θ) (Y t.1 θ)‖ ≤ (2 * L) * ‖Y t.1 θ‖ :=
          (norm_sub_le _ _).trans ((add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hθ.norm_fderiv_le hL i _) (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              (hθ.norm_fderiv_le hL i _) (norm_nonneg _)))).trans_eq (by ring))
        rw [← ofReal_norm]; refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]; rfl)
      (hFs.ae_goodSmoothParam.and hXae |>.mono fun θ ⟨hs, hXθ⟩ ↦ by
        simpa only [Function.comp_def] using (isBoundedBilinearMap_apply.continuous.tendsto
          (fderiv ℝ (fun x ↦ F i x θ) (X t.1 θ), Y t.1 θ)).comp
            ((((hs.1 i).continuous_fderiv one_ne_zero).tendsto _ |>.comp hXθ).prodMk_nhds
              (tendsto_const_nhds (x := Y t.1 θ))))
    refine ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdom).congr fun j ↦ ?_
    simp only [Function.comp_def, f2, gLp,
      toLpOrZero_of_memLp (memLp_fderiv_field_comp hF hFs i _ _), ← MemLp.toLp_sub, Lp.norm_toLp]
  simpa using ht1.add ht2
end AnyMeasureLinearized
section ProbLinearized
variable [IsProbabilityMeasure μ] {T q p₀ : ℝ} {F : Fin k → StateVec n → Θ → StateVec n}
  {x₀ : Θ → StateVec n}
private lemma continuousOn_field_toLpOrZero {L C : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptionsWith F μ L C) {X : ℝ → EnsembleLp Θ μ n p₀} {s : Set ℝ}
    (hX : ContinuousOn X s) (i : Fin k) :
    ContinuousOn (fun t ↦ toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X t θ) θ)) s :=
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal L)
    (f := fun X : EnsembleLp Θ μ n p₀ ↦ toLpOrZero (ENNReal.ofReal p₀) μ
      (fun θ ↦ F i (X θ) θ)) fun X₁ X₂ ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hL] using
        norm_field_toLpOrZero_sub_le hF i X₁ X₂).continuous).comp_continuousOn hX
/-- $L^q$-Carathéodory property of $\mathcal{G}_{u,v}$ (`prop:existence_diff_ODE_Banach`). -/
theorem isLqCaratheodory_ensembleLinField [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n)
    (u v : ControlLp T k q) : IsLqCaratheodory T q (ensembleLinField T μ p₀ F x₀ u v) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hC := (fieldAssumptionsWith_iff.mp hFLC).2.1.le; let Xpath := ensembleTraj T μ p₀ F x₀ u
  let pr i := (PiLp.proj 2 (fun _ : Fin k ↦ ℝ) i : ControlVec k →L[ℝ] ℝ)
  refine isLqCaratheodory_iff.mpr ⟨Eventually.of_forall fun t ↦ (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (L * ∑ i : Fin k, |u t i|)) fun Y₁ Y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hL
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
      exact norm_ensembleLinField_sub_le hFLC hFsL' x₀ u v t Y₁ Y₂).continuous,
    fun Y ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hT : 0 ≤ T
    · have hX_c := continuousOn_extendZeroIcc hT Xpath
      refine ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ((pr
        i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul
        ((continuousOn_fderiv_toLpOrZero hFLC hFsL' hX_c continuousOn_const i).aestronglyMeasurable
          measurableSet_Icc)).add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        ((pr i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).smul
          ((continuousOn_field_toLpOrZero hFLC hX_c i).aestronglyMeasurable measurableSet_Icc))
        ).congr (Eventually.of_forall fun t ↦ (ensembleLinField_apply ..).symm)
    · exact (aestronglyMeasurable_zero_measure (f := fun t ↦ ensembleLinField T μ p₀ F x₀ u v t Y)
        ).mono_measure (Measure.restrict_eq_zero.mpr (by rw [Icc_eq_empty hT, measure_empty])).le
  · let M := C + L * ‖Xpath‖
    refine ⟨fun t ↦ (L * c) * (∑ i : Fin k, |u t i|) + M * (∑ i : Fin k, |v t i|),
      Eventually.of_forall fun _ ↦ by positivity,
      ((memLp_control_coord_sum u).const_mul (L * c)).add ((memLp_control_coord_sum v).const_mul M),
      fun Y hY ↦ Eventually.of_forall fun t ↦ ?_⟩
    have hf_le (i : Fin k) :
        ‖toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ)
          (extendZeroIcc T Xpath t θ) (Y θ))‖ ≤ L * c := by
      simpa using (norm_fderiv_toLpOrZero_sub_le hFLC hFsL' i _ Y 0).trans
        (mul_le_mul_of_nonneg_left (by simpa using hY) hL)
    rw [ensembleLinField_apply]; exact (norm_add_le _ _).trans (add_le_add
      ((norm_sum_smul_le Finset.univ (fun i ↦ u t i) _ fun i _ ↦ hf_le i).trans_eq (by ring))
      (norm_sum_smul_le Finset.univ (fun i ↦ v t i) _ fun i _ ↦
        (norm_field_toLpOrZero_le hFLC i _).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (norm_extendZeroIcc_le T Xpath t) hL) C)))
/-- $L^q$-Lipschitz property of $\mathcal{G}_{u,v}$ (`prop:existence_diff_ODE_Banach`). -/
theorem isLqLipschitz_ensembleLinField [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n)
    (u v : ControlLp T k q) : IsLqLipschitz T q (ensembleLinField T μ p₀ F x₀ u v) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  exact isLqLipschitz_iff.mpr ⟨isLqCaratheodory_ensembleLinField hF hFs x₀ u v,
    fun t ↦ L * ∑ i : Fin k, |u t i|, Eventually.of_forall fun _ ↦ by positivity,
    (memLp_control_coord_sum u).const_mul L,
    Eventually.of_forall fun t Y₁ Y₂ ↦ norm_ensembleLinField_sub_le hFLC hFsL' x₀ u v t Y₁ Y₂⟩
theorem ensembleLinTraj_eq_add_intervalIntegral (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p₀)] (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ)
    (x₀ : Θ → StateVec n) (u v : ControlLp T k q) (t : Icc (0 : ℝ) T) :
    ensembleLinTraj T μ p₀ F x₀ u v t = ∫ s in (0 : ℝ)..t.1,
      ensembleLinField T μ p₀ F x₀ u v s (extendZeroIcc T (ensembleLinTraj T μ p₀ F x₀ u v) s)
    := by
  obtain ⟨_, _, hf⟩ := (isLqLipschitz_ensembleLinField (p₀ := p₀) hF hFs x₀ u v
    ).exists_isCaratheodoryLipschitzOn hT hq.le; rw [ensembleLinTraj_apply_eq_forwardSol hf t]
  simpa only [zero_add] using (hf.forwardSol_eq_add_intervalIntegral 0 t.1 t.2).trans
    (congrArg (0 + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.2.1] at hs; rw [extendZeroIcc_of_mem _ ⟨hs.1, hs.2.trans t.2.2⟩,
        ensembleLinTraj_apply_eq_forwardSol hf ⟨s, hs.1, hs.2.trans t.2.2⟩]))
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_ensembleLinTraj (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p₀)] (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ)
    (x₀ : Θ → StateVec n) (u v : ControlLp T k q) :
    AbsolutelyContinuousOnInterval (extendZeroIcc T (ensembleLinTraj T μ p₀ F x₀ u v)) 0 T ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt (extendZeroIcc T (ensembleLinTraj T μ p₀ F x₀ u v))
        (ensembleLinField T μ p₀ F x₀ u v t
          (extendZeroIcc T (ensembleLinTraj T μ p₀ F x₀ u v) t)) t := by
  obtain ⟨_, _, hf⟩ := (isLqLipschitz_ensembleLinField (p₀ := p₀) hF hFs x₀ u v
    ).exists_isCaratheodoryLipschitzOn hT hq.le; let Y := ensembleLinTraj T μ p₀ F x₀ u v
  rw [ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (hf.integrableOn_comp (continuousOn_extendZeroIcc hT Y))]
  intro t ht; rw [extendZeroIcc_of_mem Y ht, extendZeroIcc_of_mem Y (left_mem_Icc.mpr hT),
    ensembleLinTraj_zero hT, zero_add]
  exact ensembleLinTraj_eq_add_intervalIntegral hT hq hF hFs x₀ u v ⟨t, ht⟩
theorem ensembleLinTraj_unique (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) {u v : ControlLp T k q}
    {Y : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀)} (hY : ∀ t : Icc (0 : ℝ) T, Y t = ∫ s in
      (0 : ℝ)..t.1, ensembleLinField T μ p₀ F x₀ u v s (extendZeroIcc T Y s)) :
    Y = ensembleLinTraj T μ p₀ F x₀ u v := by
  obtain ⟨_, _, hf⟩ := (isLqLipschitz_ensembleLinField (p₀ := p₀) hF hFs x₀ u v
    ).exists_isCaratheodoryLipschitzOn hT hq.le; exact ContinuousMap.ext fun t ↦ by
    have h1 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (continuousOn_extendZeroIcc hT Y)
      (fun s hs ↦ by rw [extendZeroIcc_of_mem Y hs, zero_add]; exact hY ⟨s, hs⟩) t.2
    rwa [extendZeroIcc_of_mem Y t.2, ← ensembleLinTraj_apply_eq_forwardSol hf t] at h1
theorem bochnerW1qPrev_and_deriv_ensembleLinTrajW1q (hT : 0 < T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n)
    (u v : ControlLp T k q) :
    ((bochnerW1qPrev (ensembleLinTrajW1q T q μ p₀ F x₀ u v) : ℝ → EnsembleLp Θ μ n p₀)
      =ᵐ[volume.restrict (Ioo 0 T)] extendZeroIcc T (ensembleLinTraj T μ p₀ F x₀ u v)) ∧
    ((bochnerW1qDeriv (ensembleLinTrajW1q T q μ p₀ F x₀ u v) : ℝ → ℝ →L[ℝ] EnsembleLp Θ μ n p₀)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (ensembleLinField T μ p₀ F x₀ u v t
          (extendZeroIcc T (ensembleLinTraj T μ p₀ F x₀ u v) t))) := by
  let _ := Classical.propDecidable
  have hc : 0 < T ∧ 1 < q ∧ IsLqLipschitz T q (ensembleLinField T μ p₀ F x₀ u v) :=
    ⟨hT, hq, isLqLipschitz_ensembleLinField (p₀ := p₀) hF hFs x₀ u v⟩
  rw [ensembleLinTrajW1q_def]; dsimp only; rw [dite_eq_left hc]
  obtain ⟨y, hy0, hy_ac, _, hprev, hderiv⟩ :=
    (existsUnique_bochnerW1q_ode hc.1 hc.2.1 hc.2.2 0).2.choose_spec.1
  obtain ⟨_, _, hf⟩ := hc.2.2.exists_isCaratheodoryLipschitzOn hT.le hq.le
  let Y := (existsUnique_bochnerW1q_ode hc.1 hc.2.1 hc.2.2 0).2.choose
  have hsol : ∀ t : Icc (0 : ℝ) T, y t = ∫ s in (0 : ℝ)..t.1,
      ensembleLinField T μ p₀ F x₀ u v s (extendZeroIcc T y s) := fun t ↦ by
    have hftc := (((TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev (mu := volume)
      (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) (p := ENNReal.ofReal q) _ Y).hasWeakLineDerivOn 1
      ).congr_ae_deriv (hderiv.mono fun r hr ↦ by
        change (bochnerW1qDeriv Y : ℝ → ℝ →L[ℝ] EnsembleLp Θ μ n p₀) r 1 = _; rw [hr]; simp)
      ).integral_eq_sub ((hf.integrableOn_comp (continuousOn_extendZeroIcc hT.le y)).mono_set
        Ioo_subset_Icc_self) (uIcc_of_le hT.le ▸ hy_ac.continuousOn) hprev
      (left_mem_Icc.mpr hT.le) t.2
    rw [extendZeroIcc_of_mem y t.2, extendZeroIcc_of_mem y (left_mem_Icc.mpr hT.le), hy0,
      sub_zero] at hftc
    exact hftc.symm
  obtain rfl : y = ensembleLinTraj T μ p₀ F x₀ u v := ensembleLinTraj_unique hT.le hq hF hFs hsol
  exact ⟨hprev, hderiv⟩
/-- Pointwise $\mu$-a.e. identification $Y^{u,v}_t(\theta) = y_{u,v}^\theta(t)$
(`eq:pointwise_Y`). -/
theorem coeFn_ensembleLinTraj_ae (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ)
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u v : ControlLp T k q) (t : Icc (0 : ℝ) T) :
    (ensembleLinTraj T μ p₀ F x₀ u v t : Θ → StateVec n) =ᵐ[μ] fun θ ↦
      pointwiseLinTraj T F x₀ u v θ t.1 := by
  rcases hT.eq_or_lt with rfl | hTpos
  · rw [show t = ⟨0, left_mem_Icc.mpr le_rfl⟩ from Subtype.ext (le_antisymm t.2.2 t.2.1),
      ensembleLinTraj_zero le_rfl]
    filter_upwards [Lp.coeFn_zero (StateVec n) (ENNReal.ofReal p₀) μ] with θ hθ
    simp [pointwiseLinTraj_zero]
  rcases initialDataAssumption_iff.mp hx₀ with ⟨_, hx₀_mem⟩
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hgood := hFLC.ae_goodFieldParam.and hFsL'.ae_goodSmoothParam
  let p := ENNReal.ofReal p₀; let U := controlCoordL1 T u; let V := controlCoordL1 T v
  let pt := pointwiseTraj T F x₀ u; let ptLin := pointwiseLinTraj T F x₀ u v
  let My θ := (C + L * (‖x₀ θ‖ + C * U) * Real.exp (L * U)) * Real.exp (L * U) * V
  have hU0 := controlCoordL1_nonneg T u; have hV0 := controlCoordL1_nonneg T v
  have hC := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
  have hMy_mem : MemLp My p μ := (((memLp_const C).add (((hx₀_mem.norm.add (memLp_const
    (C * U))).const_mul L).mul_const _)).mul_const _).mul_const _
  have hpt_mem {r : ℝ} (hr : r ∈ Icc 0 T) : MemLp (fun θ ↦ ptLin θ r) p μ := hMy_mem.mono'
    (measurable_pointwiseLinTraj_eval hTpos.le hF hFs hx₀_mem.aestronglyMeasurable hq u v hr)
    (hgood.mono fun _ ⟨hθ, hs⟩ ↦ norm_pointwiseLinTraj_le hTpos.le hL hθ hs hq u v hr)
  let Y_fun r := toLpOrZero p μ (fun θ ↦ ptLin θ r)
  have hcand_ae {r : ℝ} (hr : r ∈ Icc 0 T) : (Y_fun r : Θ → StateVec n) =ᵐ[μ] fun θ ↦ ptLin θ r
      := coeFn_toLpOrZero (hpt_mem hr)
  have hcand_cont : ContinuousOn Y_fun (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro r₀
    have heq (s : Icc (0 : ℝ) T) : Y_fun s.1 = (hpt_mem s.2).toLp _ :=
      toLpOrZero_of_memLp (hpt_mem s.2)
    change Tendsto (fun s : Icc (0 : ℝ) T ↦ Y_fun s.1) (𝓝 r₀) (𝓝 (Y_fun r₀.1))
    simp_rw [heq]; rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun s ↦ (hpt_mem s.2).aestronglyMeasurable) hMy_mem
      (Eventually.of_forall fun s ↦ hgood.mono fun θ ⟨hθ, hs⟩ ↦ by
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe]; push_cast
        rw [Real.norm_of_nonneg (by dsimp [My]; positivity)]
        exact (norm_sub_le _ _).trans (by
          linarith [norm_pointwiseLinTraj_le (x₀ := x₀) hTpos.le hL hθ hs hq u v s.2,
            norm_pointwiseLinTraj_le (x₀ := x₀) hTpos.le hL hθ hs hq u v r₀.2]))
      (hgood.mono fun _ ⟨hθ, hs⟩ ↦ (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_pointwiseLinTraj (x₀ := x₀) hTpos.le hL hθ hs hq u v)).tendsto r₀)
  let Y_cand : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀) :=
    ⟨fun r ↦ Y_fun r.1, hcand_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hcand_sol (r : Icc (0 : ℝ) T) : Y_cand r = ∫ s in (0 : ℝ)..r.1, ensembleLinField T μ p₀ F x₀
      u v s (extendZeroIcc T Y_cand s) := by
    rcases r.2.1.eq_or_lt with hr0 | hr0
    · obtain rfl : r = ⟨0, left_mem_Icc.mpr hTpos.le⟩ := Subtype.ext hr0.symm
      simp only [intervalIntegral.integral_same]; refine Lp.ext ?_
      filter_upwards [hcand_ae (left_mem_Icc.mpr hTpos.le),
        Lp.coeFn_zero (StateVec n) p μ] with θ h1 h2
      change (Y_fun 0 : Θ → StateVec n) θ = _; rw [h1, h2]; exact pointwiseLinTraj_zero ..
    · let Xpath := ensembleTraj T μ p₀ F x₀ u
      have hsub : Icc 0 r.1 ⊆ Icc 0 T := Icc_subset_Icc_right r.2.2
      have hX_c := (continuousOn_extendZeroIcc hTpos.le Xpath).mono hsub
      let G1 i s := toLpOrZero p μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ)
        (extendZeroIcc T Xpath s θ) (Y_fun s θ))
      let G2 i s := toLpOrZero p μ (fun θ ↦ F i (extendZeroIcc T Xpath s θ) θ)
      have hG1_c i := continuousOn_fderiv_toLpOrZero hFLC hFsL' hX_c (hcand_cont.mono hsub) i
      have hG2_c i := continuousOn_field_toLpOrZero hFLC hX_c i
      have hu_r i := (intOn_coord (integrableOn_control hq u) i).mono_set hsub
      have hv_r i := (intOn_coord (integrableOn_control hq v) i).mono_set hsub
      have hJc {θ} (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) i :
          ContinuousOn (fun s ↦ fderiv ℝ (fun x ↦ F i x θ) (pt θ s) (ptLin θ s)) (Icc 0 r.1) :=
        ((((hs.1 i).continuous_fderiv one_ne_zero).comp_continuousOn
          ((continuousOn_pointwiseTraj hTpos.le x₀ hθ hq u).mono hsub)).clm_apply
          ((continuousOn_pointwiseLinTraj (x₀ := x₀) hTpos.le hL hθ hs hq u v).mono hsub))
      have hFc {θ} (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) i :
          ContinuousOn (fun s ↦ F i (pt θ s) θ) (Icc 0 r.1) :=
        (hs.1 i).continuous.comp_continuousOn
          ((continuousOn_pointwiseTraj hTpos.le x₀ hθ hq u).mono hsub)
      have ht1_ae := ae_ii_sum_smul hr0 hu_r hG1_c (hgood.mono fun _ ⟨hθ, hs⟩ ↦ hJc hθ hs)
        fun i N j hj ↦ by
          have hg := lGrid_mem_Icc hr0.le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have hgT : lGrid r.1 N j ∈ Icc 0 T := ⟨hg.1, hg.2.trans r.2.2⟩
          filter_upwards [coeFn_toLpOrZero (memLp_fderiv_field_comp hFLC hFsL' i _ _),
            coeFn_ensembleTraj_ae hTpos hq hF hx₀ u ⟨_, hgT⟩, hcand_ae hgT] with θ hG hX hY
          rw [hG, extendZeroIcc_of_mem Xpath hgT, hX, hY]
      have ht2_ae := ae_ii_sum_smul hr0 hv_r hG2_c (hgood.mono fun _ ⟨hθ, hs⟩ ↦ hFc hθ hs)
        fun i N j hj ↦ by
          have hg := lGrid_mem_Icc hr0.le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have hgT : lGrid r.1 N j ∈ Icc 0 T := ⟨hg.1, hg.2.trans r.2.2⟩
          filter_upwards [coeFn_toLpOrZero (memLp_field_comp hFLC i (extendZeroIcc T Xpath
            (lGrid r.1 N j))), coeFn_ensembleTraj_ae hTpos hq hF hx₀ u ⟨_, hgT⟩] with θ hG hX
          rw [hG, extendZeroIcc_of_mem Xpath hgT, hX]
      rw [show (∫ s in (0 : ℝ)..r.1,
            ensembleLinField T μ p₀ F x₀ u v s (extendZeroIcc T Y_cand s)) =
          (∑ i : Fin k, ∫ s in (0 : ℝ)..r.1, u s i • G1 i s) +
            ∑ i : Fin k, ∫ s in (0 : ℝ)..r.1, v s i • G2 i s from
        (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr0.le] at hs
          rw [extendZeroIcc_of_mem Y_cand ⟨hs.1, hs.2.trans r.2.2⟩, ensembleLinField_apply]; rfl
          ).trans ((intervalIntegral.integral_add (intSumSmul hr0.le hu_r hG1_c)
          (intSumSmul hr0.le hv_r hG2_c)).trans (congrArg₂ (· + ·)
            (iiSumSmul hr0.le hu_r hG1_c) (iiSumSmul hr0.le hv_r hG2_c)))]
      refine Lp.ext ?_
      filter_upwards [hcand_ae r.2,
        Lp.coeFn_add (∑ i : Fin k, ∫ s in (0 : ℝ)..r.1, u s i • G1 i s)
          (∑ i : Fin k, ∫ s in (0 : ℝ)..r.1, v s i • G2 i s),
        ht1_ae, ht2_ae, hgood] with θ hY hadd h1 h2 ⟨hθ, hs⟩
      change (Y_fun r.1 : Θ → StateVec n) θ = _
      rw [hY, hadd, Pi.add_apply, h1, h2, ← iiSumSmul hr0.le hu_r (hJc hθ hs),
        ← iiSumSmul hr0.le hv_r (hFc hθ hs), ← intervalIntegral.integral_add
        (intSumSmul hr0.le hu_r (hJc hθ hs)) (intSumSmul hr0.le hv_r (hFc hθ hs))]
      exact (pointwiseLinTraj_eq_add_intervalIntegral hTpos.le hL hθ hs hq u v r.1 r.2).trans
        (intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [pt, ptLin]
          simp only [pointwiseLinRHS_apply, linMatrix_apply, linForcing_apply,
            sum_apply, smul_apply])
  rw [← ensembleLinTraj_unique hTpos.le hq hF hFs hcand_sol]; exact hcand_ae t.2
end ProbLinearized
end EnsembleLinearized

end Papers.arxiv_2605_02791
