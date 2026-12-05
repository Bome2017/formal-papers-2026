module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12878.DrivenMeanFieldODE
public import Papers.arxiv_2603_12878.ParticleODE
public import Papers.arxiv_2603_12878.MeanFieldFixedPoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall

/-!
# Propagation of Chaos for Coupled FitzHugh–Nagumo Oscillator Populations

This module formalizes the quantitative $O(1/\sqrt{N})$ and asymptotic propagation-of-chaos
theorem for the coupled $N$-particle FitzHugh–Nagumo system and its McKean–Vlasov mean-field
limit in the dissipative cubic regime $\delta \le 0$ (`arXiv:2603.12878v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2603_12878.particle_sub_meanField_sup_bound`: deterministic pathwise Grönwall
  estimate controlling the uniform supremum error between the coupled $N$-particle trajectories and
  the mean-field trajectories by the $L^1([0, T])$ empirical-mean fluctuation.
* `Papers.arxiv_2603_12878.pocConst`, `pocConst_nonneg`, `propagation_of_chaos_bound`,
  `propagation_of_chaos`: quantitative $O(1/\sqrt{N})$ pathwise-supremum propagation of chaos and
  thermodynamic-limit convergence as $N \to +\infty$.
* `Papers.arxiv_2603_12878.propagation_of_chaos_nonvacuous_benchmark`,
  `propagation_of_chaos_nonvacuous_gaussian`: joint-hypothesis and random Gaussian
  non-vacuity instantiations on `benchmarkParams`.

## Source correspondence

* `main_2026_03_05.tex` (`arXiv:2603.12878v1`), Section 3.2.2
  Eq. `\eqref{eq:FitzHugh-Nagumo_Mean_Field}` and Appendix A (`Propagation of chaos`, lines
  401–499).
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2603_12878

private theorem continuousOn_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (S : Set α) (f : ι → α → ℝ)
    (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ s, f j x) :=
  continuousOn_univ.mp (continuousOn_sum_finset s Set.univ f fun j hj ↦ (hf j hj).continuousOn)

private theorem integrable_sum_finset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_sum_finset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ ω, (∑ j ∈ s, f j ω) ∂μ = ∑ j ∈ s, ∫ ω, f j ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ :=
      integrable_sum_finset μ s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Deterministic pathwise Grönwall bound controlling the uniform supremum error on `[0, T]`
between the coupled $N$-particle system and $N$ mean-field trajectories driven by `m` in terms of
the $L^1([0, T])$ empirical-mean fluctuation. -/
theorem particle_sub_meanField_sup_bound (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (I : Fin N → ℝ)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) (x y xhat yhat : Fin N → ℝ → ℝ)
    (hinit : ∀ j, x j 0 = xhat j 0 ∧ y j 0 = yhat j 0)
    (hx_sol : IsParticleSolution P N I x y (Set.Icc 0 T))
    (hxhat_sol : ∀ j, ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      HasDerivAt (xhat j) (meanFieldDriftX P (m ⟨t, ht⟩) (I j) (xhat j t) (yhat j t)) t ∧
      HasDerivAt (yhat j) (meanFieldDriftY P (xhat j t) (yhat j t)) t)
    (i : Fin N) :
    let L := drivenMeanFieldLipConst P T
    let C_P := L * (1 + T * L * Real.exp (L * T))
    let p := Set.projIcc 0 T hT.le
    let E_emp : ℝ → ℝ := fun s ↦ |meanField N (fun j ↦ xhat j (p s)) - m (p s)|
    (⨆ t : Set.Icc (0 : ℝ) T, |x i t.1 - xhat i t.1|) ≤ C_P * ∫ s in (0 : ℝ)..T, E_emp s ∧
      (⨆ t : Set.Icc (0 : ℝ) T, |y i t.1 - yhat i t.1|) ≤ C_P * ∫ s in (0 : ℝ)..T, E_emp s := by
  intro L C_P p E_emp
  have hL_nn : 0 ≤ L := drivenMeanFieldLipConst_nonneg P T
  have hCP_nn : 0 ≤ C_P := by dsimp only [C_P]; positivity
  rw [isParticleSolution_def] at hx_sol
  have hx_cont : ∀ j, ContinuousOn (x j) (Icc 0 T) :=
    fun j t ht ↦ (hx_sol t ht j).1.continuousAt.continuousWithinAt
  have hy_cont : ∀ j, ContinuousOn (y j) (Icc 0 T) :=
    fun j t ht ↦ (hx_sol t ht j).2.continuousAt.continuousWithinAt
  have hxhat_cont : ∀ j, ContinuousOn (xhat j) (Icc 0 T) :=
    fun j t ht ↦ (hxhat_sol j t ht).1.continuousAt.continuousWithinAt
  have hyhat_cont : ∀ j, ContinuousOn (yhat j) (Icc 0 T) :=
    fun j t ht ↦ (hxhat_sol j t ht).2.continuousAt.continuousWithinAt
  have hX_mf_contOn : ContinuousOn (fun t ↦ meanField N (fun j ↦ x j t)) (Icc 0 T) := by
    simp only [meanField_def]
    exact continuousOn_const.mul (continuousOn_sum_finset Finset.univ (Icc 0 T) _ fun j _ ↦
      hx_cont j)
  let X_mf : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ meanField N (fun j ↦ x j t.1),
      hX_mf_contOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hpw_j : ∀ j : Fin N, ∀ τ ∈ Icc 0 T,
      |x j τ - xhat j τ| + |y j τ - yhat j τ| ≤
        L * ∫ s in (0 : ℝ)..τ, |meanField N (fun k ↦ x k (p s)) - m (p s)| := by
    intro j τ hτ
    refine drivenMeanFieldODE_lipschitz_in_mean_of_sol P hδ hT X_mf m (I j)
      (hinit j).1 (hinit j).2 (fun t ht ↦ ?_) (hxhat_sol j) hτ
    have hpx := hx_sol t ht j
    simpa only [X_mf, ContinuousMap.coe_mk, particleDriftX_def, particleDriftY_def,
      meanFieldDriftX_def, meanFieldDriftY_def] using hpx
  let M : ℝ → ℝ := fun s ↦ meanField N (fun j ↦ |x j (p s) - xhat j (p s)|)
  have hM_cont : Continuous M := by
    simp only [M, meanField_def]
    refine continuous_const.mul (continuous_sum_finset Finset.univ _ fun j _ ↦ ?_)
    exact (((hx_cont j).comp_continuous continuous_subtype_val fun u ↦ u.2).sub
      ((hxhat_cont j).comp_continuous continuous_subtype_val fun u ↦ u.2)).comp
      continuous_projIcc |>.abs
  have hE_cont : Continuous E_emp := by
    simp only [E_emp, meanField_def]
    refine (continuous_const.mul (continuous_sum_finset Finset.univ _ fun j _ ↦ ?_)).sub
      (m.continuous.comp continuous_projIcc) |>.abs
    exact ((hxhat_cont j).comp_continuous continuous_subtype_val fun u ↦ u.2).comp
      continuous_projIcc
  have hME_cont : Continuous (fun s ↦ M s + E_emp s) := hM_cont.add hE_cont
  have htri : ∀ s : ℝ, |meanField N (fun j ↦ x j (p s)) - m (p s)| ≤ M s + E_emp s := by
    intro s
    have hsplit : meanField N (fun j ↦ x j (p s)) - m (p s) =
        meanField N (fun j ↦ x j (p s) - xhat j (p s)) +
        (meanField N (fun j ↦ xhat j (p s)) - m (p s)) := by
      rw [meanField_sub]
      ring
    have hM_bound : |meanField N (fun j ↦ x j (p s) - xhat j (p s))| ≤ M s := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [M, meanField_def, abs_mul, abs_inv, abs_of_pos hNpos]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hM_bound le_rfl)
  have htri_cont : Continuous (fun s ↦ |meanField N (fun j ↦ x j (p s)) - m (p s)|) := by
    simp only [meanField_def]
    refine (continuous_const.mul (continuous_sum_finset Finset.univ _ fun j _ ↦ ?_)).sub
      (m.continuous.comp continuous_projIcc) |>.abs
    exact ((hx_cont j).comp_continuous continuous_subtype_val fun u ↦ u.2).comp continuous_projIcc
  have hI_emp_nn : 0 ≤ ∫ s in (0 : ℝ)..T, E_emp s :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _
  have hM_gr : ∀ τ ∈ Icc 0 T, M τ ≤ L * (∫ s in (0 : ℝ)..T, E_emp s) +
      L * ∫ s in (0 : ℝ)..τ, M s := by
    intro τ hτ
    have hproj : p τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem hT.le hτ
    have h_int_le : ∫ s in (0 : ℝ)..τ, |meanField N (fun j ↦ x j (p s)) - m (p s)| ≤
        (∫ s in (0 : ℝ)..T, E_emp s) + ∫ s in (0 : ℝ)..τ, M s := by
      have hm1 := intervalIntegral.integral_mono_on (μ := volume) hτ.1
        (htri_cont.intervalIntegrable 0 τ) (hME_cont.intervalIntegrable 0 τ)
        fun s _ ↦ htri s
      rw [intervalIntegral.integral_add (hM_cont.intervalIntegrable 0 τ)
        (hE_cont.intervalIntegrable 0 τ)] at hm1
      have hm_tail : ∫ s in (0 : ℝ)..τ, E_emp s ≤ ∫ s in (0 : ℝ)..T, E_emp s := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hE_cont.intervalIntegrable (μ := volume) 0 τ)
          (hE_cont.intervalIntegrable (μ := volume) τ T)
        have htail : 0 ≤ ∫ s in τ..T, E_emp s :=
          intervalIntegral.integral_nonneg hτ.2 fun _ _ ↦ abs_nonneg _
        linarith
      linarith
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc M τ = (N : ℝ)⁻¹ * ∑ j : Fin N, |x j τ - xhat j τ| := by
          simp only [M, meanField_def, hproj]
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N,
            (L * ((∫ s in (0 : ℝ)..T, E_emp s) + ∫ s in (0 : ℝ)..τ, M s)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          have hj := (le_add_of_nonneg_right (abs_nonneg _)).trans (hpw_j j τ hτ)
          exact hj.trans (mul_le_mul_of_nonneg_left h_int_le hL_nn)
      _ = L * (∫ s in (0 : ℝ)..T, E_emp s) + L * ∫ s in (0 : ℝ)..τ, M s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
          field_simp
  have hM_bound := TauCeti.le_mul_exp_of_le_add_mul_integral hM_cont.continuousOn hL_nn hM_gr
  have hpt_i : ∀ t : Set.Icc (0 : ℝ) T,
      |x i t.1 - xhat i t.1| ≤ C_P * ∫ s in (0 : ℝ)..T, E_emp s ∧
      |y i t.1 - yhat i t.1| ≤ C_P * ∫ s in (0 : ℝ)..T, E_emp s := by
    intro t
    have h_int_le : ∫ s in (0 : ℝ)..t.1, |meanField N (fun j ↦ x j (p s)) - m (p s)| ≤
        (1 + T * L * Real.exp (L * T)) * ∫ s in (0 : ℝ)..T, E_emp s := by
      have hm1 := intervalIntegral.integral_mono_on (μ := volume) t.2.1
        (htri_cont.intervalIntegrable 0 t.1) (hME_cont.intervalIntegrable 0 t.1)
        fun s _ ↦ htri s
      rw [intervalIntegral.integral_add (hM_cont.intervalIntegrable 0 t.1)
        (hE_cont.intervalIntegrable 0 t.1)] at hm1
      have hM_int : ∫ s in (0 : ℝ)..t.1, M s ≤
          T * (L * (∫ r in (0 : ℝ)..T, E_emp r) * Real.exp (L * T)) := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume) t.2.1
          (hM_cont.intervalIntegrable 0 t.1)
          (intervalIntegrable_const (μ := volume) :
            IntervalIntegrable
              (fun _ ↦ L * (∫ r in (0 : ℝ)..T, E_emp r) * Real.exp (L * T)) volume 0 t.1)
          fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
            have hg := hM_bound s hsT
            rw [sub_zero] at hg
            have hexp : Real.exp (L * s) ≤ Real.exp (L * T) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT.2 hL_nn)
            exact hg.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hL_nn hI_emp_nn))
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_right t.2.2 (by positivity))
      have hm_tail : ∫ s in (0 : ℝ)..t.1, E_emp s ≤ ∫ s in (0 : ℝ)..T, E_emp s := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hE_cont.intervalIntegrable (μ := volume) 0 t.1)
          (hE_cont.intervalIntegrable (μ := volume) t.1 T)
        have htail : 0 ≤ ∫ s in t.1..T, E_emp s :=
          intervalIntegral.integral_nonneg t.2.2 fun _ _ ↦ abs_nonneg _
        linarith
      linarith
    have hsum_i := (hpw_j i t.1 t.2).trans (mul_le_mul_of_nonneg_left h_int_le hL_nn)
    have hCP_eq : L * ((1 + T * L * Real.exp (L * T)) * ∫ s in (0 : ℝ)..T, E_emp s) =
        C_P * ∫ s in (0 : ℝ)..T, E_emp s := by
      dsimp only [C_P]; ring
    rw [hCP_eq] at hsum_i
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hsum_i,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hsum_i⟩
  let fx : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ x i t.1 - xhat i t.1,
      ((hx_cont i).sub (hxhat_cont i)).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  let fy : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ y i t.1 - yhat i t.1,
      ((hy_cont i).sub (hyhat_cont i)).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hnx := ContinuousMap.norm_eq_iSup_norm fx
  simp only [fx, ContinuousMap.coe_mk, Real.norm_eq_abs] at hnx
  have hny := ContinuousMap.norm_eq_iSup_norm fy
  simp only [fy, ContinuousMap.coe_mk, Real.norm_eq_abs] at hny
  rw [← hnx, ← hny]
  refine ⟨(ContinuousMap.norm_le fx (by positivity)).mpr fun t ↦ (hpt_i t).1,
    (ContinuousMap.norm_le fy (by positivity)).mpr fun t ↦ (hpt_i t).2⟩

private theorem integral_abs_meanField_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (Z : Fin N → Ω → ℝ) (c M2 : ℝ)
    (hM2 : 0 ≤ M2) (hZ_indep : Pairwise (fun j k ↦ IndepFun (Z j) (Z k) μ))
    (hZ_mean : ∀ j, ∫ ω, Z j ω ∂μ = c) (hZ_L2 : ∀ j, MemLp (Z j) 2 μ)
    (hZ_sq : ∀ j, ∫ ω, Z j ω ^ 2 ∂μ ≤ M2) :
    ∫ ω, |meanField N (fun j ↦ Z j ω) - c| ∂μ ≤ √M2 / √N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  let W : Fin N → Ω → ℝ := fun j ω ↦ Z j ω - c
  have hW_L2 : ∀ j, MemLp (W j) 2 μ := fun j ↦ (hZ_L2 j).sub (memLp_const c)
  have hW_mean : ∀ j, ∫ ω, W j ω ∂μ = 0 := fun j ↦ by
    simp only [W]
    rw [integral_sub (hZ_L2 j |>.integrable one_le_two) (integrable_const c), hZ_mean j]
    simp
  have hW_sq : ∀ j, ∫ ω, W j ω ^ 2 ∂μ ≤ M2 := fun j ↦ by
    have h1 := (hZ_L2 j).integrable one_le_two
    have h2 := (hZ_L2 j).integrable_sq
    have h3 := h1.const_mul (-2 * c)
    have h4 : Integrable (fun _ : Ω ↦ c ^ 2) μ := integrable_const (c ^ 2)
    have h23 : Integrable (fun ω ↦ Z j ω ^ 2 + -2 * c * Z j ω) μ := h2.add h3
    have h_eq : ∀ ω, W j ω ^ 2 = Z j ω ^ 2 + -2 * c * Z j ω + c ^ 2 := fun ω ↦ by
      dsimp only [W]; ring
    have hint_expand : ∫ ω, (Z j ω ^ 2 + -2 * c * Z j ω + c ^ 2) ∂μ =
        (∫ ω, Z j ω ^ 2 ∂μ) + (-2 * c * ∫ ω, Z j ω ∂μ) + c ^ 2 := by
      rw [integral_add h23 h4, integral_add h2 h3, integral_const_mul, integral_const]
      simp
    simp_rw [h_eq]
    rw [hint_expand, hZ_mean j]
    nlinarith [sq_nonneg c, hZ_sq j]
  let S : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, W j ω
  have hS_eq : ∀ ω, meanField N (fun j ↦ Z j ω) - c = S ω := fun ω ↦ by
    simp only [S, W, meanField_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hW_sum_L2 : MemLp (fun ω ↦ ∑ j : Fin N, W j ω) 2 μ := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hW_L2 a).add ih
  have hS_L2 : MemLp S 2 μ := hW_sum_L2.const_mul (N : ℝ)⁻¹
  have hCS := sq_integral_abs_le_integral_sq μ hS_L2
  have hS_sq_eq : ∀ ω, S ω ^ 2 = (N : ℝ)⁻¹ ^ 2 * ∑ j : Fin N, ∑ k : Fin N, W j ω * W k ω :=
    fun ω ↦ by
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h_prod_int : ∀ j k : Fin N, Integrable (fun ω ↦ W j ω * W k ω) μ :=
    fun j k ↦ (hW_L2 j).integrable_mul (hW_L2 k)
  have h_cross : ∀ j k : Fin N, ∫ ω, W j ω * W k ω ∂μ ≤ if j = k then M2 else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, ← sq]
      exact hW_sq j
    · simp only [hjk, ↓reduceIte]
      have hind : IndepFun (W j) (W k) μ :=
        (hZ_indep hjk).comp (measurable_id.sub_const c) (measurable_id.sub_const c)
      rw [hind.integral_fun_mul_eq_mul_integral (hW_L2 j).aestronglyMeasurable
        (hW_L2 k).aestronglyMeasurable, hW_mean j, hW_mean k, mul_zero]
  have hS_sq_le : ∫ ω, S ω ^ 2 ∂μ ≤ M2 / N := by
    simp_rw [hS_sq_eq]
    rw [integral_const_mul, integral_sum_finset μ Finset.univ _ fun j _ ↦
      integrable_sum_finset μ Finset.univ _ fun k _ ↦ h_prod_int j k]
    have hsum : ∑ j : Fin N, ∫ ω, (∑ k : Fin N, W j ω * W k ω) ∂μ ≤
        ∑ j : Fin N, ∑ k : Fin N, (if j = k then M2 else 0) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [integral_sum_finset μ Finset.univ _ fun k _ ↦ h_prod_int j k]
      exact Finset.sum_le_sum fun k _ ↦ h_cross j k
    have hdiag : ∑ j : Fin N, ∑ k : Fin N, (if j = k then M2 else 0) = N * M2 := by
      simp
    calc (N : ℝ)⁻¹ ^ 2 * ∑ j : Fin N, ∫ ω, (∑ k : Fin N, W j ω * W k ω) ∂μ
        ≤ (N : ℝ)⁻¹ ^ 2 * (N * M2) :=
          mul_le_mul_of_nonneg_left (hsum.trans_eq hdiag) (sq_nonneg _)
      _ = M2 / N := by field_simp
  simp_rw [hS_eq]
  rw [← Real.sqrt_div hM2]
  exact Real.le_sqrt_of_sq_le (hCS.trans hS_sq_le)

private def prodAssocMeasEquiv : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ where
  toEquiv := Equiv.prodAssoc ℝ ℝ ℝ
  measurable_toFun := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  measurable_invFun := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd

private theorem indepFun_triple_of_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {x₀ y₀ I : Fin N → Ω → ℝ}
    (hx₀_meas : ∀ i, Measurable (x₀ i)) (hy₀_meas : ∀ i, Measurable (y₀ i))
    (hI_meas : ∀ i, Measurable (I i))
    (hI_indep : iIndepFun I μ)
    (hxy_indep : iIndepFun (fun i ω ↦ (x₀ i ω, y₀ i ω)) μ)
    (h_indep_xy_I : IndepFun (fun ω i ↦ (x₀ i ω, y₀ i ω)) (fun ω i ↦ I i ω) μ) :
    Pairwise (fun j k ↦
      IndepFun (fun ω ↦ (x₀ j ω, y₀ j ω, I j ω)) (fun ω ↦ (x₀ k ω, y₀ k ω, I k ω)) μ) := by
  intro j k hjk
  let X₁ : Ω → ℝ × ℝ := fun ω ↦ (x₀ j ω, y₀ j ω)
  let X₂ : Ω → ℝ × ℝ := fun ω ↦ (x₀ k ω, y₀ k ω)
  let Y₁ : Ω → ℝ := I j
  let Y₂ : Ω → ℝ := I k
  have hX₁ : Measurable X₁ := (hx₀_meas j).prodMk (hy₀_meas j)
  have hX₂ : Measurable X₂ := (hx₀_meas k).prodMk (hy₀_meas k)
  have hY₁ : Measurable Y₁ := hI_meas j
  have hY₂ : Measurable Y₂ := hI_meas k
  have hX₁₂ : IndepFun X₁ X₂ μ := hxy_indep.indepFun hjk
  have hY₁₂ : IndepFun Y₁ Y₂ μ := hI_indep.indepFun hjk
  have hXY_all : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) μ :=
    h_indep_xy_I.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
      ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hX₁Y₁ : IndepFun X₁ Y₁ μ := hXY_all.comp measurable_fst measurable_fst
  have hX₂Y₂ : IndepFun X₂ Y₂ μ := hXY_all.comp measurable_snd measurable_snd
  have h_left : IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hY₁).aemeasurable
      (hX₂.prodMk hY₂).aemeasurable]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have h_lhs : (Measure.map (fun ω ↦ (X₁ ω, Y₁ ω)) μ).prod
        (Measure.map (fun ω ↦ (X₂ ω, Y₂ ω)) μ) (s ×ˢ t) =
        ((Measure.map X₁ μ).prod (Measure.map Y₁ μ)) s *
          ((Measure.map X₂ μ).prod (Measure.map Y₂ μ)) t := by
      rw [Measure.prod_prod]
      have h_prod_1 : Measure.map (fun ω ↦ (X₁ ω, Y₁ ω)) μ =
          (Measure.map X₁ μ).prod (Measure.map Y₁ μ) :=
        indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hY₁.aemeasurable |>.mp hX₁Y₁
      have h_prod_2 : Measure.map (fun ω ↦ (X₂ ω, Y₂ ω)) μ =
          (Measure.map X₂ μ).prod (Measure.map Y₂ μ) :=
        indepFun_iff_map_prod_eq_prod_map_map hX₂.aemeasurable hY₂.aemeasurable |>.mp hX₂Y₂
      rw [h_prod_1, h_prod_2]
    rw [h_lhs]
    let e : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) :=
      { toEquiv :=
          { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
            invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
            left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ rfl }
        measurable_toFun :=
          (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
            (measurable_fst.snd.prodMk measurable_snd.snd)
        measurable_invFun :=
          (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
            (measurable_fst.snd.prodMk measurable_snd.snd) }
    have h_map_eq : (Measure.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) μ).map e.symm =
        Measure.map (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) μ := by
      rw [Measure.map_map e.symm.measurable ((hX₁.prodMk hX₂).prodMk (hY₁.prodMk hY₂))]
      rfl
    have h_prod_all : Measure.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) μ =
        (Measure.map (fun ω ↦ (X₁ ω, X₂ ω)) μ).prod (Measure.map (fun ω ↦ (Y₁ ω, Y₂ ω)) μ) :=
      indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hX₂).aemeasurable
        (hY₁.prodMk hY₂).aemeasurable |>.mp hXY_all
    have h_prod_X : Measure.map (fun ω ↦ (X₁ ω, X₂ ω)) μ =
        (Measure.map X₁ μ).prod (Measure.map X₂ μ) :=
      indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable |>.mp hX₁₂
    have h_prod_Y : Measure.map (fun ω ↦ (Y₁ ω, Y₂ ω)) μ =
        (Measure.map Y₁ μ).prod (Measure.map Y₂ μ) :=
      indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable |>.mp hY₁₂
    rw [← h_map_eq, h_prod_all, h_prod_X, h_prod_Y]
    rw [Measure.map_apply e.symm.measurable (hs.prod ht),
      Measure.prod_apply (e.symm.measurable (hs.prod ht))]
    have hms : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
        MeasurableSet (Prod.mk p ⁻¹' (e.symm ⁻¹' (s ×ˢ t))) :=
      fun p ↦ measurable_prodMk_left (e.symm.measurable (hs.prod ht))
    have hms2 : ∀ (p : (ℝ × ℝ) × (ℝ × ℝ)) (y₁ : ℝ),
        MeasurableSet (Prod.mk y₁ ⁻¹' (Prod.mk p ⁻¹' (e.symm ⁻¹' (s ×ˢ t)))) :=
      fun p y₁ ↦ measurable_prodMk_left (hms p)
    have h_inner : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
        ((Measure.map Y₁ μ).prod (Measure.map Y₂ μ))
          (Prod.mk p ⁻¹' (e.symm ⁻¹' (s ×ˢ t))) =
        ∫⁻ y₁, ∫⁻ y₂, Set.indicator s (fun _ ↦ 1) (p.1, y₁) *
          Set.indicator t (fun _ ↦ 1) (p.2, y₂) ∂(Measure.map Y₂ μ) ∂(Measure.map Y₁ μ) := by
      intro p
      rw [Measure.prod_apply (hms p)]
      refine lintegral_congr fun y₁ ↦ ?_
      rw [← setLIntegral_one, ← lintegral_indicator (hms2 p y₁)]
      refine lintegral_congr fun y₂ ↦ ?_
      by_cases h1 : (p.1, y₁) ∈ s <;> by_cases h2 : (p.2, y₂) ∈ t <;>
        simp [e, h1, h2]
    simp_rw [h_inner]
    let H : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ → ENNReal := fun q ↦
      Set.indicator s (fun _ ↦ 1) (q.1.1.1, q.1.2) *
        Set.indicator t (fun _ ↦ 1) (q.1.1.2, q.2)
    have hH_meas : Measurable H :=
      ((measurable_const.indicator hs).comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).mul
        ((measurable_const.indicator ht).comp (measurable_fst.fst.snd.prodMk measurable_snd))
    let F : ((ℝ × ℝ) × (ℝ × ℝ)) → ENNReal := fun p ↦
      ∫⁻ y₁, ∫⁻ y₂, H ((p, y₁), y₂) ∂(Measure.map Y₂ μ) ∂(Measure.map Y₁ μ)
    have hF_meas : Measurable F := hH_meas.lintegral_prod_right'.lintegral_prod_right'
    change ∫⁻ p, F p ∂((Measure.map X₁ μ).prod (Measure.map X₂ μ)) = _
    rw [MeasureTheory.lintegral_prod F hF_meas.aemeasurable]
    have h_prod_F : ∫⁻ x₁, ∫⁻ x₂, F (x₁, x₂) ∂(Measure.map X₂ μ) ∂(Measure.map X₁ μ) =
        ∫⁻ q, F q ∂((Measure.map X₁ μ).prod (Measure.map X₂ μ)) :=
      (MeasureTheory.lintegral_prod F hF_meas.aemeasurable).symm
    have hs_prod_eq : ((Measure.map X₁ μ).prod (Measure.map Y₁ μ)) s =
        ∫⁻ x₁, ∫⁻ y₁, Set.indicator s (fun _ ↦ 1) (x₁, y₁) ∂(Measure.map Y₁ μ)
          ∂(Measure.map X₁ μ) := by
      rw [Measure.prod_apply hs]
      refine lintegral_congr fun x₁ ↦ ?_
      rw [← setLIntegral_one, ← lintegral_indicator (measurable_prodMk_left hs)]
      rfl
    have ht_prod_eq : ((Measure.map X₂ μ).prod (Measure.map Y₂ μ)) t =
        ∫⁻ x₂, ∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ)
          ∂(Measure.map X₂ μ) := by
      rw [Measure.prod_apply ht]
      refine lintegral_congr fun x₂ ↦ ?_
      rw [← setLIntegral_one, ← lintegral_indicator (measurable_prodMk_left ht)]
      rfl
    rw [hs_prod_eq, ht_prod_eq]
    have h_swap : ∫⁻ x₁, ∫⁻ x₂, ∫⁻ y₁, ∫⁻ y₂,
        Set.indicator s (fun _ ↦ 1) (x₁, y₁) * Set.indicator t (fun _ ↦ 1) (x₂, y₂)
        ∂(Measure.map Y₂ μ) ∂(Measure.map Y₁ μ) ∂(Measure.map X₂ μ) ∂(Measure.map X₁ μ) =
        (∫⁻ x₁, ∫⁻ y₁, Set.indicator s (fun _ ↦ 1) (x₁, y₁) ∂(Measure.map Y₁ μ)
          ∂(Measure.map X₁ μ)) *
        (∫⁻ x₂, ∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ)
          ∂(Measure.map X₂ μ)) := by
      have h_in1 : ∀ x₁ x₂ y₁,
          ∫⁻ y₂, Set.indicator s (fun _ ↦ 1) (x₁, y₁) * Set.indicator t (fun _ ↦ 1) (x₂, y₂)
            ∂(Measure.map Y₂ μ) =
          Set.indicator s (fun _ ↦ 1) (x₁, y₁) *
            ∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ) :=
        fun x₁ x₂ y₁ ↦ lintegral_const_mul _ (by fun_prop)
      simp_rw [h_in1]
      have h_in2 : ∀ x₁ x₂,
          ∫⁻ y₁, Set.indicator s (fun _ ↦ 1) (x₁, y₁) *
            (∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ))
            ∂(Measure.map Y₁ μ) =
          (∫⁻ y₁, Set.indicator s (fun _ ↦ 1) (x₁, y₁) ∂(Measure.map Y₁ μ)) *
            (∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ)) :=
        fun x₁ x₂ ↦ lintegral_mul_const _ (by fun_prop)
      simp_rw [h_in2]
      have h_in3 : ∀ x₁,
          ∫⁻ x₂, (∫⁻ y₁, Set.indicator s (fun _ ↦ 1) (x₁, y₁) ∂(Measure.map Y₁ μ)) *
            (∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ))
            ∂(Measure.map X₂ μ) =
          (∫⁻ y₁, Set.indicator s (fun _ ↦ 1) (x₁, y₁) ∂(Measure.map Y₁ μ)) *
            (∫⁻ x₂, ∫⁻ y₂, Set.indicator t (fun _ ↦ 1) (x₂, y₂) ∂(Measure.map Y₂ μ)
              ∂(Measure.map X₂ μ)) :=
        fun x₁ ↦ lintegral_const_mul _ (by fun_prop)
      simp_rw [h_in3]
      exact lintegral_mul_const _ (by fun_prop)
    rw [← h_swap, h_prod_F]
  exact h_left.comp prodAssocMeasEquiv.measurable prodAssocMeasEquiv.measurable

private theorem identDistrib_triple_of_ident {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {x₀ y₀ I : Fin N → Ω → ℝ}
    (hx₀_meas : ∀ i, Measurable (x₀ i)) (hy₀_meas : ∀ i, Measurable (y₀ i))
    (hI_meas : ∀ i, Measurable (I i))
    (hI_gauss : ∀ i, Measure.map (I i) μ = ProbabilityTheory.gaussianReal 0 1)
    (hxy_ident : ∀ i j, IdentDistrib (fun ω ↦ (x₀ i ω, y₀ i ω)) (fun ω ↦ (x₀ j ω, y₀ j ω)) μ μ)
    (h_indep_xy_I : IndepFun (fun ω i ↦ (x₀ i ω, y₀ i ω)) (fun ω i ↦ I i ω) μ) (i j : Fin N) :
    IdentDistrib (fun ω ↦ (x₀ i ω, y₀ i ω, I i ω)) (fun ω ↦ (x₀ j ω, y₀ j ω, I j ω)) μ μ := by
  have hi_meas : Measurable (fun ω ↦ ((x₀ i ω, y₀ i ω), I i ω)) :=
    ((hx₀_meas i).prodMk (hy₀_meas i)).prodMk (hI_meas i)
  have hj_meas : Measurable (fun ω ↦ ((x₀ j ω, y₀ j ω), I j ω)) :=
    ((hx₀_meas j).prodMk (hy₀_meas j)).prodMk (hI_meas j)
  have h_left : IdentDistrib (fun ω ↦ ((x₀ i ω, y₀ i ω), I i ω))
      (fun ω ↦ ((x₀ j ω, y₀ j ω), I j ω)) μ μ := by
    refine ⟨hi_meas.aemeasurable, hj_meas.aemeasurable, ?_⟩
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hind_i : IndepFun (fun ω ↦ (x₀ i ω, y₀ i ω)) (I i) μ :=
      h_indep_xy_I.comp (measurable_pi_apply i) (measurable_pi_apply i)
    have hind_j : IndepFun (fun ω ↦ (x₀ j ω, y₀ j ω)) (I j) μ :=
      h_indep_xy_I.comp (measurable_pi_apply j) (measurable_pi_apply j)
    rw [Measure.map_apply hi_meas (hs.prod ht), Measure.map_apply hj_meas (hs.prod ht)]
    have hpre_i : (fun ω ↦ ((x₀ i ω, y₀ i ω), I i ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (x₀ i ω, y₀ i ω)) ⁻¹' s ∩ I i ⁻¹' t := rfl
    have hpre_j : (fun ω ↦ ((x₀ j ω, y₀ j ω), I j ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (x₀ j ω, y₀ j ω)) ⁻¹' s ∩ I j ⁻¹' t := rfl
    rw [hpre_i, hpre_j, hind_i.measure_inter_preimage_eq_mul s t hs ht,
      hind_j.measure_inter_preimage_eq_mul s t hs ht]
    have hxy_eq : μ ((fun ω ↦ (x₀ i ω, y₀ i ω)) ⁻¹' s) = μ ((fun ω ↦ (x₀ j ω, y₀ j ω)) ⁻¹' s) := by
      rw [← Measure.map_apply ((hx₀_meas i).prodMk (hy₀_meas i)) hs,
        ← Measure.map_apply ((hx₀_meas j).prodMk (hy₀_meas j)) hs, (hxy_ident i j).map_eq]
    have hI_eq : μ (I i ⁻¹' t) = μ (I j ⁻¹' t) := by
      rw [← Measure.map_apply (hI_meas i) ht, ← Measure.map_apply (hI_meas j) ht,
        hI_gauss i, hI_gauss j]
    rw [hxy_eq, hI_eq]
  exact h_left.comp prodAssocMeasEquiv.measurable

/-- Explicit constant `C(P, T, M₂) ≥ 0` in the quantitative $O(1/\sqrt{N})$ propagation-of-chaos
estimate, depending only on the FitzHugh–Nagumo parameters `P`, horizon `T`, and the sum
`M₂ = 𝔼[x_{0,0}²] + 𝔼[y_{0,0}²]` of initial second moments. -/
noncomputable def pocConst (P : FitzHughNagumoParams) (T M₂ : ℝ) : ℝ :=
  let T₀ := max T 0
  let L := drivenMeanFieldLipConst P T₀
  let C_T := drivenEnergyConst P T₀
  let M_sup := √C_T * (2 * max M₂ 0 + 5) * Real.exp (L * T₀)
  let K₂ := C_T * (max M₂ 0 + M_sup ^ 2 + 2)
  2 * (L * (1 + T₀ * L * Real.exp (L * T₀))) * T₀ * √K₂

/-- Nonnegativity of `pocConst P T M₂`. -/
theorem pocConst_nonneg (P : FitzHughNagumoParams) (T M₂ : ℝ) :
    0 ≤ pocConst P T M₂ := by
  dsimp only [pocConst]
  have hL : 0 ≤ drivenMeanFieldLipConst P (max T 0) := drivenMeanFieldLipConst_nonneg P _
  positivity

/-- Quantitative $O(1/\sqrt{N})$ propagation-of-chaos estimate on `[0, T]` for the coupled
$N$-particle FitzHugh–Nagumo system and $N$ independent copies of the McKean–Vlasov mean-field
solution when `P.δ ≤ 0`. -/
theorem propagation_of_chaos_bound (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {x₀ y₀ I : Fin N → Ω → ℝ}
    (hx₀_meas : ∀ i, Measurable (x₀ i)) (hy₀_meas : ∀ i, Measurable (y₀ i))
    (hI_meas : ∀ i, Measurable (I i))
    (hI_indep : iIndepFun I μ)
    (hI_gauss : ∀ i, Measure.map (I i) μ = ProbabilityTheory.gaussianReal 0 1)
    (hxy_indep : iIndepFun (fun i ω ↦ (x₀ i ω, y₀ i ω)) μ)
    (hxy_ident : ∀ i j, IdentDistrib (fun ω ↦ (x₀ i ω, y₀ i ω)) (fun ω ↦ (x₀ j ω, y₀ j ω)) μ μ)
    (h_indep_xy_I : IndepFun (fun ω i ↦ (x₀ i ω, y₀ i ω)) (fun ω i ↦ I i ω) μ)
    (hx₀_L2 : MemLp (x₀ ⟨0, hN⟩) 2 μ) (hy₀_L2 : MemLp (y₀ ⟨0, hN⟩) 2 μ)
    {x y : Fin N → Ω → ℝ → ℝ}
    (hx_init : ∀ ω i, x i ω 0 = x₀ i ω ∧ y i ω 0 = y₀ i ω)
    (hx_sol : ∀ ω, IsParticleSolution P N (fun i ↦ I i ω)
      (fun i ↦ x i ω) (fun i ↦ y i ω) (Set.Icc 0 T))
    {xhat yhat : Fin N → Ω → ℝ → ℝ}
    (hxhat_sol : ∀ i, IsMeanFieldSolution P μ
      (fun t ω ↦ xhat i ω t) (fun t ω ↦ yhat i ω t) (x₀ i) (y₀ i) (I i) T)
    (i : Fin N) :
    let err : Ω → ℝ := fun ω ↦
      (⨆ t : Set.Icc (0 : ℝ) T, |x i ω t - xhat i ω t|) +
      (⨆ t : Set.Icc (0 : ℝ) T, |y i ω t - yhat i ω t|)
    Integrable err μ ∧
      ∫ ω, err ω ∂μ ≤
        pocConst P T ((∫ ω, x₀ ⟨0, hN⟩ ω ^ 2 ∂μ) + (∫ ω, y₀ ⟨0, hN⟩ ω ^ 2 ∂μ)) / √N := by
  intro err
  have hZ_indep := indepFun_triple_of_indep μ hx₀_meas hy₀_meas hI_meas hI_indep hxy_indep
    h_indep_xy_I
  have hZ_ident := identDistrib_triple_of_ident μ hx₀_meas hy₀_meas hI_meas hI_gauss hxy_ident
    h_indep_xy_I
  have hI_L2 : ∀ j : Fin N, MemLp (I j) 2 μ := by
    intro j
    have hid : AEStronglyMeasurable (id : ℝ → ℝ) (Measure.map (I j) μ) :=
      measurable_id'.aestronglyMeasurable
    refine (memLp_map_measure_iff hid (hI_meas j).aemeasurable).mp ?_
    rw [hI_gauss j]
    exact ProbabilityTheory.memLp_id_gaussianReal 2
  have hx₀_L2_all : ∀ j : Fin N, MemLp (x₀ j) 2 μ := fun j ↦
    IdentDistrib.memLp_snd ((hxy_ident j ⟨0, hN⟩).symm.comp measurable_fst) hx₀_L2
  have hy₀_L2_all : ∀ j : Fin N, MemLp (y₀ j) 2 μ := fun j ↦
    IdentDistrib.memLp_snd ((hxy_ident j ⟨0, hN⟩).symm.comp measurable_snd) hy₀_L2
  have hx₀_int : ∀ j, Integrable (x₀ j) μ := fun j ↦ (hx₀_L2_all j).integrable one_le_two
  have hy₀_int : ∀ j, Integrable (y₀ j) μ := fun j ↦ (hy₀_L2_all j).integrable one_le_two
  have hI_int : ∀ j, Integrable (I j) μ := fun j ↦ (hI_L2 j).integrable one_le_two
  set m : C(Set.Icc (0 : ℝ) T, ℝ) :=
    meanFieldCurve P μ T (x₀ ⟨0, hN⟩) (y₀ ⟨0, hN⟩) (I ⟨0, hN⟩)
  have hm_eq_all : ∀ j : Fin N, meanFieldCurve P μ T (x₀ j) (y₀ j) (I j) = m := by
    intro j
    refine meanFieldCurve_eq_of_fixedPt P hδ μ hT (hx₀_int j) (hy₀_int j) (hI_int j) m fun t ↦ ?_
    have hcont_t := continuous_drivenMeanFieldODE_init P hδ hT m t.2
    have hid_sol : IdentDistrib
        (fun ω ↦ (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) t.1).1)
        (fun ω ↦ (drivenSol P T m (x₀ ⟨0, hN⟩ ω) (y₀ ⟨0, hN⟩ ω) (I ⟨0, hN⟩ ω) t.1).1) μ μ :=
      (hZ_ident j ⟨0, hN⟩).comp (continuous_fst.comp hcont_t).measurable
    rw [hid_sol.integral_eq]
    exact meanFieldCurve_fixedPt P hδ μ hT (hx₀_int ⟨0, hN⟩) (hy₀_int ⟨0, hN⟩)
      (hI_int ⟨0, hN⟩) t
  have hx_eq : ∀ ω t (_ : t ∈ Set.Icc 0 T) (j : Fin N),
      x j ω t = (particleSol P N T (fun k ↦ x₀ k ω) (fun k ↦ y₀ k ω) (fun k ↦ I k ω) t).1 j :=
    fun ω t ht j ↦ (particleSol_eq_of_hasDerivAt P hδ hT N _ _ _ (hx_init ω) (hx_sol ω) t ht j).1
  have hy_eq : ∀ ω t (_ : t ∈ Set.Icc 0 T) (j : Fin N),
      y j ω t = (particleSol P N T (fun k ↦ x₀ k ω) (fun k ↦ y₀ k ω) (fun k ↦ I k ω) t).2 j :=
    fun ω t ht j ↦ (particleSol_eq_of_hasDerivAt P hδ hT N _ _ _ (hx_init ω) (hx_sol ω) t ht j).2
  have hxhat_eq : ∀ (j : Fin N) (ω : Ω) t (_ : t ∈ Set.Icc 0 T),
      xhat j ω t = (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) t).1 := by
    intro j ω t ht
    have hsol := (meanFieldSolution_eq_drivenSol P hδ μ hT (hx₀_int j) (hy₀_int j) (hI_int j)
      (hxhat_sol j)).2 ω ht
    rw [hm_eq_all j] at hsol
    exact congrArg Prod.fst hsol
  have hyhat_eq : ∀ (j : Fin N) (ω : Ω) t (_ : t ∈ Set.Icc 0 T),
      yhat j ω t = (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) t).2 := by
    intro j ω t ht
    have hsol := (meanFieldSolution_eq_drivenSol P hδ μ hT (hx₀_int j) (hy₀_int j) (hI_int j)
      (hxhat_sol j)).2 ω ht
    rw [hm_eq_all j] at hsol
    exact congrArg Prod.snd hsol
  let L := drivenMeanFieldLipConst P T
  let C_P := L * (1 + T * L * Real.exp (L * T))
  let p := Set.projIcc 0 T hT.le
  let E_emp : Ω → ℝ → ℝ := fun ω s ↦
    |meanField N (fun j ↦ (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) (p s).1).1) - m (p s)|
  have hL_nn : 0 ≤ L := drivenMeanFieldLipConst_nonneg P T
  have hCP_nn : 0 ≤ C_P := by dsimp only [C_P]; positivity
  have hpw_err : ∀ ω, err ω ≤ 2 * C_P * ∫ s in (0 : ℝ)..T, E_emp ω s := by
    intro ω
    have hbound := particle_sub_meanField_sup_bound P hδ hT hN (fun j ↦ I j ω) m
      (fun j t ↦ (particleSol P N T (fun k ↦ x₀ k ω) (fun k ↦ y₀ k ω) (fun k ↦ I k ω) t).1 j)
      (fun j t ↦ (particleSol P N T (fun k ↦ x₀ k ω) (fun k ↦ y₀ k ω) (fun k ↦ I k ω) t).2 j)
      (fun j t ↦ (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) t).1)
      (fun j t ↦ (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) t).2)
      (fun j ↦ by
        simp [particleSol_zero P hδ hT, drivenSol_zero P hδ hT])
      (fun t ht j ↦ particleSol_hasDerivAt P hδ hT N _ _ _ ht j)
      (fun j t ht ↦ drivenSol_hasDerivAt P hδ hT m _ _ _ ht)
      i
    have hsup1 : (⨆ t : Set.Icc (0 : ℝ) T, |x i ω t.1 - xhat i ω t.1|) =
        ⨆ t : Set.Icc (0 : ℝ) T,
          |(particleSol P N T (fun k ↦ x₀ k ω) (fun k ↦ y₀ k ω) (fun k ↦ I k ω) t.1).1 i -
           (drivenSol P T m (x₀ i ω) (y₀ i ω) (I i ω) t.1).1| := by
      refine iSup_congr fun t ↦ ?_
      rw [hx_eq ω t.1 t.2 i, hxhat_eq i ω t.1 t.2]
    have hsup2 : (⨆ t : Set.Icc (0 : ℝ) T, |y i ω t.1 - yhat i ω t.1|) =
        ⨆ t : Set.Icc (0 : ℝ) T,
          |(particleSol P N T (fun k ↦ x₀ k ω) (fun k ↦ y₀ k ω) (fun k ↦ I k ω) t.1).2 i -
           (drivenSol P T m (x₀ i ω) (y₀ i ω) (I i ω) t.1).2| := by
      refine iSup_congr fun t ↦ ?_
      rw [hy_eq ω t.1 t.2 i, hyhat_eq i ω t.1 t.2]
    dsimp only [err]
    rw [hsup1, hsup2]
    linarith [hbound.1, hbound.2]
  let Q := (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)
  let diffX : Q → C(Set.Icc (0 : ℝ) T, ℝ) := fun q ↦
    ⟨fun t ↦ (particleSol P N T q.1 q.2.1 q.2.2 t.1).1 i -
        (drivenSol P T m (q.1 i) (q.2.1 i) (q.2.2 i) t.1).1,
      (((continuous_apply i).comp_continuousOn
        (continuous_fst.comp_continuousOn (particleSol_continuousOn P hδ hT N q.1 q.2.1 q.2.2))).sub
        (continuous_fst.comp_continuousOn
          (drivenSol_continuousOn P hδ hT m (q.1 i) (q.2.1 i) (q.2.2 i)))).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  let diffY : Q → C(Set.Icc (0 : ℝ) T, ℝ) := fun q ↦
    ⟨fun t ↦ (particleSol P N T q.1 q.2.1 q.2.2 t.1).2 i -
        (drivenSol P T m (q.1 i) (q.2.1 i) (q.2.2 i) t.1).2,
      (((continuous_apply i).comp_continuousOn
        (continuous_snd.comp_continuousOn (particleSol_continuousOn P hδ hT N q.1 q.2.1 q.2.2))).sub
        (continuous_snd.comp_continuousOn
          (drivenSol_continuousOn P hδ hT m (q.1 i) (q.2.1 i) (q.2.2 i)))).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  have hdiffX_cont : Continuous diffX := by
    refine LipschitzWith.continuous (K := particleInitLipConst P N T + drivenInitLipConst P T)
      (LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_)
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have h1 := (lipschitz_particleSol_init P hδ hT N t.1 t.2).dist_le_mul q₁ q₂
    have hp1 : |(particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).1 i -
        (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).1 i| ≤
        dist (particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1)
          (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1) := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ i).trans (le_max_left _ _)
    have h2 := (lipschitz_drivenMeanFieldODE_init P hδ hT m t.1 t.2).dist_le_mul
      (q₁.1 i, q₁.2.1 i, q₁.2.2 i) (q₂.1 i, q₂.2.1 i, q₂.2.2 i)
    have hqi : dist (q₁.1 i, q₁.2.1 i, q₁.2.2 i) (q₂.1 i, q₂.2.1 i, q₂.2.2 i) ≤ dist q₁ q₂ := by
      have hx_i : dist (q₁.1 i) (q₂.1 i) ≤ dist q₁ q₂ :=
        (dist_le_pi_dist q₁.1 q₂.1 i).trans (le_max_left _ _)
      have hy_i : dist (q₁.2.1 i) (q₂.2.1 i) ≤ dist q₁ q₂ :=
        (dist_le_pi_dist q₁.2.1 q₂.2.1 i).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hI_i : dist (q₁.2.2 i) (q₂.2.2 i) ≤ dist q₁ q₂ :=
        (dist_le_pi_dist q₁.2.2 q₂.2.2 i).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact max_le hx_i (max_le hy_i hI_i)
    have hp2 : |(drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).1 -
        (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).1| ≤
        drivenInitLipConst P T * dist q₁ q₂ := by
      have hfst : |(drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).1 -
          (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).1| ≤
          dist (drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1)
            (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1) := by
        rw [← Real.dist_eq]
        exact le_max_left _ _
      exact hfst.trans (h2.trans (mul_le_mul_of_nonneg_left hqi (NNReal.coe_nonneg _)))
    have htri_q : |(particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).1 i -
        (drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).1 -
        ((particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).1 i -
          (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).1)| ≤
        |(particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).1 i -
          (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).1 i| +
        |(drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).1 -
          (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).1| := by
      have heq : (particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).1 i -
          (drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).1 -
          ((particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).1 i -
            (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).1) =
          ((particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).1 i -
            (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).1 i) -
          ((drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).1 -
            (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).1) := by ring
      rw [heq]
      exact abs_sub _ _
    simp only [NNReal.coe_add, add_mul]
    exact htri_q.trans (add_le_add (hp1.trans h1) hp2)
  have hdiffY_cont : Continuous diffY := by
    refine LipschitzWith.continuous (K := particleInitLipConst P N T + drivenInitLipConst P T)
      (LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_)
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have h1 := (lipschitz_particleSol_init P hδ hT N t.1 t.2).dist_le_mul q₁ q₂
    have hp1 : |(particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).2 i -
        (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).2 i| ≤
        dist (particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1)
          (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1) := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ i).trans (le_max_right _ _)
    have h2 := (lipschitz_drivenMeanFieldODE_init P hδ hT m t.1 t.2).dist_le_mul
      (q₁.1 i, q₁.2.1 i, q₁.2.2 i) (q₂.1 i, q₂.2.1 i, q₂.2.2 i)
    have hqi : dist (q₁.1 i, q₁.2.1 i, q₁.2.2 i) (q₂.1 i, q₂.2.1 i, q₂.2.2 i) ≤ dist q₁ q₂ := by
      have hx_i : dist (q₁.1 i) (q₂.1 i) ≤ dist q₁ q₂ :=
        (dist_le_pi_dist q₁.1 q₂.1 i).trans (le_max_left _ _)
      have hy_i : dist (q₁.2.1 i) (q₂.2.1 i) ≤ dist q₁ q₂ :=
        (dist_le_pi_dist q₁.2.1 q₂.2.1 i).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hI_i : dist (q₁.2.2 i) (q₂.2.2 i) ≤ dist q₁ q₂ :=
        (dist_le_pi_dist q₁.2.2 q₂.2.2 i).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact max_le hx_i (max_le hy_i hI_i)
    have hp2 : |(drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).2 -
        (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).2| ≤
        drivenInitLipConst P T * dist q₁ q₂ := by
      have hsnd : |(drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).2 -
          (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).2| ≤
          dist (drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1)
            (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1) := by
        rw [← Real.dist_eq]
        exact le_max_right _ _
      exact hsnd.trans (h2.trans (mul_le_mul_of_nonneg_left hqi (NNReal.coe_nonneg _)))
    have htri_q : |(particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).2 i -
        (drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).2 -
        ((particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).2 i -
          (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).2)| ≤
        |(particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).2 i -
          (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).2 i| +
        |(drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).2 -
          (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).2| := by
      have heq : (particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).2 i -
          (drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).2 -
          ((particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).2 i -
            (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).2) =
          ((particleSol P N T q₁.1 q₁.2.1 q₁.2.2 t.1).2 i -
            (particleSol P N T q₂.1 q₂.2.1 q₂.2.2 t.1).2 i) -
          ((drivenSol P T m (q₁.1 i) (q₁.2.1 i) (q₁.2.2 i) t.1).2 -
            (drivenSol P T m (q₂.1 i) (q₂.2.1 i) (q₂.2.2 i) t.1).2) := by ring
      rw [heq]
      exact abs_sub _ _
    simp only [NNReal.coe_add, add_mul]
    exact htri_q.trans (add_le_add (hp1.trans h1) hp2)
  let q_of : Ω → Q := fun ω ↦ (fun j ↦ x₀ j ω, fun j ↦ y₀ j ω, fun j ↦ I j ω)
  have hq_meas : Measurable q_of :=
    (measurable_pi_iff.mpr hx₀_meas).prodMk
      ((measurable_pi_iff.mpr hy₀_meas).prodMk (measurable_pi_iff.mpr hI_meas))
  have herr_eq : ∀ ω, err ω = ‖diffX (q_of ω)‖ + ‖diffY (q_of ω)‖ := fun ω ↦ by
    have hnx := ContinuousMap.norm_eq_iSup_norm (diffX (q_of ω))
    simp only [diffX, ContinuousMap.coe_mk, q_of, Real.norm_eq_abs] at hnx
    have hnx' : ‖diffX (q_of ω)‖ = ⨆ t : Set.Icc (0 : ℝ) T, |x i ω t.1 - xhat i ω t.1| := by
      rw [hnx]
      refine iSup_congr fun t ↦ ?_
      rw [hx_eq ω t.1 t.2 i, hxhat_eq i ω t.1 t.2]
    have hny := ContinuousMap.norm_eq_iSup_norm (diffY (q_of ω))
    simp only [diffY, ContinuousMap.coe_mk, q_of, Real.norm_eq_abs] at hny
    have hny' : ‖diffY (q_of ω)‖ = ⨆ t : Set.Icc (0 : ℝ) T, |y i ω t.1 - yhat i ω t.1| := by
      rw [hny]
      refine iSup_congr fun t ↦ ?_
      rw [hy_eq ω t.1 t.2 i, hyhat_eq i ω t.1 t.2]
    rw [hnx', hny']
  have herr_meas : Measurable err := by
    have heq : err = fun ω ↦ ‖diffX (q_of ω)‖ + ‖diffY (q_of ω)‖ := funext herr_eq
    rw [heq]
    exact ((continuous_norm.comp hdiffX_cont).measurable.comp hq_meas).add
      ((continuous_norm.comp hdiffY_cont).measurable.comp hq_meas)
  let domJ : Fin N → Ω → ℝ := fun j ω ↦
    √(drivenEnergyConst P T) * (|x₀ j ω| + |y₀ j ω| + ‖m‖ + |I j ω| + 1)
  have hdomJ_int : ∀ j, Integrable (domJ j) μ := fun j ↦ by
    dsimp only [domJ]
    exact (((hx₀_int j).abs.add (hy₀_int j).abs).add (integrable_const ‖m‖)).add
      (hI_int j).abs |>.add (integrable_const 1) |>.const_mul _
  let B_emp : Ω → ℝ := fun ω ↦ meanField N (fun j ↦ domJ j ω) + ‖m‖
  have hB_emp_int : Integrable B_emp μ := by
    have hsum_int : Integrable (fun ω ↦ ∑ j : Fin N, domJ j ω) μ :=
      integrable_sum_finset μ Finset.univ domJ fun j _ ↦ hdomJ_int j
    simp only [B_emp, meanField_def]
    exact (hsum_int.const_mul (N : ℝ)⁻¹).add (integrable_const _)
  have hE_emp_le : ∀ ω s, E_emp ω s ≤ B_emp ω := by
    intro ω s
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmf_le : |meanField N (fun j ↦ (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) (p s).1).1)| ≤
        meanField N (fun j ↦ domJ j ω) := by
      simp only [meanField_def, abs_mul, abs_inv, abs_of_pos hNpos]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr hNpos.le)
      exact (drivenSol_abs_le P hδ hT m (x₀ j ω) (y₀ j ω) (I j ω) (p s).2).1
    exact (abs_sub _ _).trans (add_le_add hmf_le (m.norm_coe_le_norm (p s)))
  have herr_int : Integrable err μ := by
    refine Integrable.mono' (hB_emp_int.const_mul (2 * C_P * T)) herr_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have herr_nn : 0 ≤ err ω := by
      rw [herr_eq ω]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg herr_nn]
    have hint_le : ∫ s in (0 : ℝ)..T, E_emp ω s ≤ T * B_emp ω := by
      have hint_e : IntervalIntegrable (E_emp ω) volume 0 T := by
        refine Continuous.intervalIntegrable ?_ 0 T
        simp only [E_emp, meanField_def]
        refine (continuous_const.mul (continuous_sum_finset Finset.univ _ fun j _ ↦ ?_)).sub
          (m.continuous.comp continuous_projIcc) |>.abs
        exact (continuous_fst.comp_continuousOn
          (drivenSol_continuousOn P hδ hT m (x₀ j ω) (y₀ j ω) (I j ω))).comp_continuous
          (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (p s).2
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hT.le hint_e
        (intervalIntegrable_const (μ := volume) :
          IntervalIntegrable (fun _ ↦ B_emp ω) volume 0 T)
        fun s _ ↦ hE_emp_le ω s
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
    calc err ω ≤ 2 * C_P * ∫ s in (0 : ℝ)..T, E_emp ω s := hpw_err ω
      _ ≤ 2 * C_P * (T * B_emp ω) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * C_P * T * B_emp ω := by ring
  refine ⟨herr_int, ?_⟩
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have h_prod_int : Integrable (Function.uncurry E_emp) (μ.prod ν) := by
    have hmeas : Measurable (Function.uncurry E_emp) := by
      have h_comp : ∀ j : Fin N, Measurable
          (fun x : Ω × ℝ ↦ (drivenSol P T m (x₀ j x.1) (y₀ j x.1) (I j x.1) (p x.2).1).1) := by
        intro j
        let solX : (ℝ × ℝ × ℝ) → C(Set.Icc (0 : ℝ) T, ℝ) := fun q ↦
          ⟨fun t ↦ (drivenSol P T m q.1 q.2.1 q.2.2 t.1).1,
            (continuous_fst.comp_continuousOn
              (drivenSol_continuousOn P hδ hT m q.1 q.2.1 q.2.2)).comp_continuous
              continuous_subtype_val fun t ↦ t.2⟩
        have hsolX_cont : Continuous solX := by
          refine LipschitzWith.continuous (K := drivenInitLipConst P T)
            (LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_)
          rw [dist_eq_norm]
          refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
          rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
          have h1 := (lipschitz_drivenMeanFieldODE_init P hδ hT m t.1 t.2).dist_le_mul q₁ q₂
          have hfst : |(drivenSol P T m q₁.1 q₁.2.1 q₁.2.2 t.1).1 -
              (drivenSol P T m q₂.1 q₂.2.1 q₂.2.2 t.1).1| ≤
              dist (drivenSol P T m q₁.1 q₁.2.1 q₁.2.2 t.1)
                (drivenSol P T m q₂.1 q₂.2.1 q₂.2.2 t.1) := by
            rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
          exact hfst.trans h1
        have hev_cont : Continuous
            (fun y : (ℝ × ℝ × ℝ) × ℝ ↦ (drivenSol P T m y.1.1 y.1.2.1 y.1.2.2 (p y.2).1).1) :=
          continuous_eval.comp (hsolX_cont.prodMap (continuous_projIcc (h := hT.le)))
        have harg_meas : Measurable
            (fun x : Ω × ℝ ↦ ((x₀ j x.1, y₀ j x.1, I j x.1), x.2)) :=
          ((hx₀_meas j).prodMk ((hy₀_meas j).prodMk (hI_meas j))).prodMap measurable_id
        exact hev_cont.measurable.comp harg_meas
      have h_sub_meas : Measurable (fun x : Ω × ℝ ↦
          (N : ℝ)⁻¹ * ∑ j : Fin N,
            (drivenSol P T m (x₀ j x.1) (y₀ j x.1) (I j x.1) (p x.2).1).1 - m (p x.2)) :=
        ((Finset.measurable_sum Finset.univ fun j _ ↦ h_comp j).const_mul (N : ℝ)⁻¹).sub
          ((m.continuous.comp continuous_projIcc).measurable.comp measurable_snd)
      change Measurable (fun x : Ω × ℝ ↦
        |(N : ℝ)⁻¹ * ∑ j : Fin N,
          (drivenSol P T m (x₀ j x.1) (y₀ j x.1) (I j x.1) (p x.2).1).1 - m (p x.2)|)
      exact continuous_abs.measurable.comp h_sub_meas
    refine Integrable.mono' (hB_emp_int.comp_fst ν) hmeas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have h_abs : |Function.uncurry E_emp x| = E_emp x.1 x.2 := abs_of_nonneg (abs_nonneg _)
    rw [Real.norm_eq_abs, h_abs]
    exact hE_emp_le x.1 x.2
  have hint_E_ω : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, E_emp ω s) μ := by
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..T, E_emp ω s) = fun ω ↦ ∫ s, E_emp ω s ∂ν := by
      ext ω
      exact intervalIntegral.integral_of_le hT.le
    rw [heq]
    exact h_prod_int.integral_prod_left
  have hint_err_le : ∫ ω, err ω ∂μ ≤ 2 * C_P * ∫ ω, (∫ s in (0 : ℝ)..T, E_emp ω s) ∂μ := by
    calc ∫ ω, err ω ∂μ
        ≤ ∫ ω, (2 * C_P * ∫ s in (0 : ℝ)..T, E_emp ω s) ∂μ :=
          integral_mono herr_int (hint_E_ω.const_mul _) hpw_err
      _ = 2 * C_P * ∫ ω, (∫ s in (0 : ℝ)..T, E_emp ω s) ∂μ := integral_const_mul _ _
  have hfubini : (∫ ω, (∫ s in (0 : ℝ)..T, E_emp ω s) ∂μ) =
      ∫ s in Set.Ioc 0 T, (∫ ω, E_emp ω s ∂μ) := by
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..T, E_emp ω s) = fun ω ↦ ∫ s, E_emp ω s ∂ν := by
      ext ω
      exact intervalIntegral.integral_of_le hT.le
    rw [heq]
    exact integral_integral_swap h_prod_int
  set M₂ := (∫ ω, x₀ ⟨0, hN⟩ ω ^ 2 ∂μ) + (∫ ω, y₀ ⟨0, hN⟩ ω ^ 2 ∂μ)
  let M_sup := √(drivenEnergyConst P T) * (2 * max M₂ 0 + 5) * Real.exp (L * T)
  let K₂ := drivenEnergyConst P T * (max M₂ 0 + M_sup ^ 2 + 2)
  have hM2_nn : 0 ≤ M₂ := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hK2_nn : 0 ≤ K₂ := by
    have hCT := drivenEnergyConst_nonneg P T
    positivity
  have hm_norm_le : ‖m‖ ≤ M_sup := by
    have hnm := norm_meanFieldCurve_le P hδ μ hT
      (hI_meas ⟨0, hN⟩) hx₀_L2 hy₀_L2 (hI_gauss ⟨0, hN⟩)
    have hmax : max M₂ 0 = M₂ := max_eq_left hM2_nn
    simpa only [M_sup, L, hmax] using hnm
  have hs_bound : ∀ s ∈ Set.Ioc 0 T, ∫ ω, E_emp ω s ∂μ ≤ √K₂ / √N := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 T := Ioc_subset_Icc_self hs
    have hproj : p s = ⟨s, hs_icc⟩ := Set.projIcc_of_mem hT.le hs_icc
    let Z : Fin N → Ω → ℝ := fun j ω ↦ (drivenSol P T m (x₀ j ω) (y₀ j ω) (I j ω) s).1
    have hφ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ (drivenSol P T m q.1 q.2.1 q.2.2 s).1) :=
      continuous_fst.comp (continuous_drivenMeanFieldODE_init P hδ hT m hs_icc)
    have hZ_ind : Pairwise (fun j k ↦ IndepFun (Z j) (Z k) μ) := fun j k hjk ↦
      (hZ_indep hjk).comp hφ_cont.measurable hφ_cont.measurable
    have hZ_mean : ∀ j : Fin N, ∫ ω, Z j ω ∂μ = m ⟨s, hs_icc⟩ := by
      intro j
      have hid : IdentDistrib (Z j) (Z ⟨0, hN⟩) μ μ :=
        (hZ_ident j ⟨0, hN⟩).comp hφ_cont.measurable
      rw [hid.integral_eq]
      exact meanFieldCurve_fixedPt P hδ μ hT (hx₀_int ⟨0, hN⟩) (hy₀_int ⟨0, hN⟩)
        (hI_int ⟨0, hN⟩) ⟨s, hs_icc⟩
    have hZ_L2 : ∀ j : Fin N, MemLp (Z j) 2 μ := by
      intro j
      have hZ_meas : Measurable (Z j) := hφ_cont.measurable.comp
        ((hx₀_meas j).prodMk ((hy₀_meas j).prodMk (hI_meas j)))
      rw [memLp_two_iff_integrable_sq hZ_meas.aestronglyMeasurable]
      have hdom_sq : Integrable (fun ω ↦ drivenEnergyConst P T *
          (x₀ j ω ^ 2 + y₀ j ω ^ 2 + ‖m‖ ^ 2 + I j ω ^ 2 + 1)) μ :=
        ((((hx₀_L2_all j).integrable_sq.add (hy₀_L2_all j).integrable_sq).add
          (integrable_const _)).add (hI_L2 j).integrable_sq |>.add
          (integrable_const 1)).const_mul _
      refine Integrable.mono' hdom_sq (hZ_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans
        (drivenMeanFieldODE_energy_bound P hδ hT m (x₀ j ω) (y₀ j ω) (I j ω) hs_icc)
    have hZ_sq : ∀ j : Fin N, ∫ ω, Z j ω ^ 2 ∂μ ≤ K₂ := by
      intro j
      have hid_sq : IdentDistrib (fun ω ↦ Z j ω ^ 2) (fun ω ↦ Z ⟨0, hN⟩ ω ^ 2) μ μ :=
        ((hZ_ident j ⟨0, hN⟩).comp hφ_cont.measurable).comp (continuous_pow 2).measurable
      rw [hid_sq.integral_eq]
      have hA : Integrable (fun ω ↦ x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2) μ :=
        hx₀_L2.integrable_sq.add hy₀_L2.integrable_sq
      have hB : Integrable (fun ω ↦ x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2 + ‖m‖ ^ 2) μ :=
        hA.add (integrable_const _)
      have hC : Integrable (fun ω ↦
          x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2 + ‖m‖ ^ 2 + I ⟨0, hN⟩ ω ^ 2) μ :=
        hB.add (hI_L2 ⟨0, hN⟩).integrable_sq
      have hD : Integrable (fun ω ↦
          x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2 + ‖m‖ ^ 2 + I ⟨0, hN⟩ ω ^ 2 + 1) μ :=
        hC.add (integrable_const 1)
      have hdom_sq : Integrable (fun ω ↦ drivenEnergyConst P T *
          (x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2 + ‖m‖ ^ 2 + I ⟨0, hN⟩ ω ^ 2 + 1)) μ :=
        hD.const_mul _
      have hint_mono : ∫ ω, Z ⟨0, hN⟩ ω ^ 2 ∂μ ≤
          ∫ ω, drivenEnergyConst P T *
            (x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2 + ‖m‖ ^ 2 + I ⟨0, hN⟩ ω ^ 2 + 1) ∂μ :=
        integral_mono (hZ_L2 ⟨0, hN⟩).integrable_sq hdom_sq fun ω ↦
          (le_add_of_nonneg_right (sq_nonneg _)).trans
            (drivenMeanFieldODE_energy_bound P hδ hT m (x₀ ⟨0, hN⟩ ω) (y₀ ⟨0, hN⟩ ω)
              (I ⟨0, hN⟩ ω) hs_icc)
      have hI0_sq : ∫ ω, I ⟨0, hN⟩ ω ^ 2 ∂μ = 1 :=
        integral_sq_gaussianReal_std μ (hI_meas ⟨0, hN⟩) (hI_gauss ⟨0, hN⟩)
      have hrhs_eq : (∫ ω, drivenEnergyConst P T *
          (x₀ ⟨0, hN⟩ ω ^ 2 + y₀ ⟨0, hN⟩ ω ^ 2 + ‖m‖ ^ 2 + I ⟨0, hN⟩ ω ^ 2 + 1) ∂μ) =
          drivenEnergyConst P T * (M₂ + ‖m‖ ^ 2 + 2) := by
        rw [integral_const_mul, integral_add hC (integrable_const 1),
          integral_add hB (hI_L2 ⟨0, hN⟩).integrable_sq, integral_add hA (integrable_const _),
          integral_add hx₀_L2.integrable_sq hy₀_L2.integrable_sq,
          integral_const, integral_const, hI0_sq]
        have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
        simp only [smul_eq_mul, huniv, one_mul, M₂]
        ring
      have hK2_ge : drivenEnergyConst P T * (M₂ + ‖m‖ ^ 2 + 2) ≤ K₂ := by
        dsimp only [K₂]
        have hCT := drivenEnergyConst_nonneg P T
        have hm2 : ‖m‖ ^ 2 ≤ M_sup ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hm_norm_le 2
        have hm2_max : M₂ ≤ max M₂ 0 := le_max_left _ _
        gcongr
      exact hint_mono.trans (hrhs_eq.le.trans hK2_ge)
    have hlln := integral_abs_meanField_sub_le μ hN Z (m ⟨s, hs_icc⟩) K₂ hK2_nn hZ_ind
      hZ_mean hZ_L2 hZ_sq
    simpa only [E_emp, hproj, Z] using hlln
  have hint_s_le : (∫ s in Set.Ioc 0 T, ∫ ω, E_emp ω s ∂μ) ≤ T * (√K₂ / √N) := by
    have hint_fub : IntegrableOn (fun s ↦ ∫ ω, E_emp ω s ∂μ) (Set.Ioc 0 T) volume :=
      h_prod_int.integral_prod_right
    have hmono := setIntegral_mono_on hint_fub
      (integrableOn_const (C := √K₂ / √N) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hs_bound
    have hconst_eq : (∫ _s in Set.Ioc (0 : ℝ) T, √K₂ / √N) = T * (√K₂ / √N) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
    exact hmono.trans_eq hconst_eq
  have hT0 : max T 0 = T := max_eq_left hT.le
  have hpoc_eq : pocConst P T M₂ = 2 * C_P * T * √K₂ := by
    simp only [pocConst, hT0, L, C_P, M_sup, K₂]
  rw [hpoc_eq]
  calc ∫ ω, err ω ∂μ
      ≤ 2 * C_P * ∫ ω, (∫ s in (0 : ℝ)..T, E_emp ω s) ∂μ := hint_err_le
    _ = 2 * C_P * ∫ s in Set.Ioc 0 T, (∫ ω, E_emp ω s ∂μ) := by rw [hfubini]
    _ ≤ 2 * C_P * (T * (√K₂ / √N)) := mul_le_mul_of_nonneg_left hint_s_le (by positivity)
    _ = 2 * C_P * T * √K₂ / √N := by ring

/-- Propagation of chaos for the coupled FitzHugh–Nagumo oscillator population in the dissipative
cubic regime $\delta \le 0$ (`arXiv:2603.12878v1`, Appendix A): as $N \to +\infty$, each
oscillator $(x_i(t), y_i(t))$ converges in $L^1(\Omega; L^\infty([0, T]))$ to the corresponding
independent copy $(\hat{x}_i(t), \hat{y}_i(t))$ of the McKean–Vlasov mean-field solution. -/
theorem propagation_of_chaos (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T)
    (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    (ν₀ : Measure (ℝ × ℝ))
    (hν₀_1 : MemLp Prod.fst 2 ν₀) (hν₀_2 : MemLp Prod.snd 2 ν₀)
    (x₀ y₀ I : ∀ N, Fin N → Ω N → ℝ)
    (hx₀_meas : ∀ N i, Measurable (x₀ N i))
    (hy₀_meas : ∀ N i, Measurable (y₀ N i))
    (hI_meas : ∀ N i, Measurable (I N i))
    (hI_indep : ∀ N, iIndepFun (I N) (μ N))
    (hI_gauss : ∀ N i, Measure.map (I N i) (μ N) = ProbabilityTheory.gaussianReal 0 1)
    (hxy_indep : ∀ N, iIndepFun (fun i ω ↦ (x₀ N i ω, y₀ N i ω)) (μ N))
    (hxy_law : ∀ N i, Measure.map (fun ω ↦ (x₀ N i ω, y₀ N i ω)) (μ N) = ν₀)
    (h_indep_xy_I : ∀ N, IndepFun (fun ω i ↦ (x₀ N i ω, y₀ N i ω)) (fun ω i ↦ I N i ω) (μ N))
    (x y : ∀ N, Fin N → Ω N → ℝ → ℝ)
    (hx_init : ∀ N ω i, x N i ω 0 = x₀ N i ω ∧ y N i ω 0 = y₀ N i ω)
    (hx_sol : ∀ N ω, IsParticleSolution P N (fun i ↦ I N i ω)
      (fun i ↦ x N i ω) (fun i ↦ y N i ω) (Set.Icc 0 T))
    (xhat yhat : ∀ N, Fin N → Ω N → ℝ → ℝ)
    (hxhat_sol : ∀ N i, IsMeanFieldSolution P (μ N)
      (fun t ω ↦ xhat N i ω t) (fun t ω ↦ yhat N i ω t) (x₀ N i) (y₀ N i) (I N i) T)
    (idx : ∀ N, 0 < N → Fin N) :
    Filter.Tendsto
      (fun N : ℕ ↦ if h : 0 < N then
        ∫ ω, ((⨆ t : Set.Icc (0 : ℝ) T, |x N (idx N h) ω t - xhat N (idx N h) ω t|) +
          (⨆ t : Set.Icc (0 : ℝ) T, |y N (idx N h) ω t - yhat N (idx N h) ω t|)) ∂(μ N)
        else 0)
      Filter.atTop (nhds 0) := by
  let M₂ : ℝ := (∫ p : ℝ × ℝ, p.1 ^ 2 ∂ν₀) + (∫ p : ℝ × ℝ, p.2 ^ 2 ∂ν₀)
  let C : ℝ := pocConst P T M₂
  have hC_nn : 0 ≤ C := pocConst_nonneg P T M₂
  have h_upper : Filter.Tendsto (fun N : ℕ ↦ C / √N) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun N : ℕ ↦ √(N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · refine Eventually.of_forall fun N ↦ ?_
    by_cases hN : 0 < N
    · simp only [hN, ↓reduceDIte]
      exact integral_nonneg fun ω ↦ add_nonneg
        (Real.iSup_nonneg fun _ ↦ abs_nonneg _) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    · simp [hN]
  · rw [eventually_atTop]
    refine ⟨1, fun N hN1 ↦ ?_⟩
    have hN : 0 < N := hN1
    simp only [hN, ↓reduceDIte]
    have hxy_ident : ∀ i j : Fin N,
        IdentDistrib (fun ω ↦ (x₀ N i ω, y₀ N i ω))
          (fun ω ↦ (x₀ N j ω, y₀ N j ω)) (μ N) (μ N) :=
      fun i j ↦ ⟨((hx₀_meas N i).prodMk (hy₀_meas N i)).aemeasurable,
        ((hx₀_meas N j).prodMk (hy₀_meas N j)).aemeasurable,
        (hxy_law N i).trans (hxy_law N j).symm⟩
    have h0_meas : Measurable (fun ω ↦ (x₀ N ⟨0, hN⟩ ω, y₀ N ⟨0, hN⟩ ω)) :=
      (hx₀_meas N ⟨0, hN⟩).prodMk (hy₀_meas N ⟨0, hN⟩)
    have hx0_L2 : MemLp (x₀ N ⟨0, hN⟩) 2 (μ N) := by
      rw [memLp_two_iff_integrable_sq (hx₀_meas N ⟨0, hN⟩).aestronglyMeasurable]
      have hid : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
          (Measure.map (fun ω ↦ (x₀ N ⟨0, hN⟩ ω, y₀ N ⟨0, hN⟩ ω)) (μ N)) := by
        rw [hxy_law N ⟨0, hN⟩]
        exact hν₀_1.integrable_sq.aestronglyMeasurable
      refine (integrable_map_measure hid h0_meas.aemeasurable).mp ?_
      rw [hxy_law N ⟨0, hN⟩]
      exact hν₀_1.integrable_sq
    have hy0_L2 : MemLp (y₀ N ⟨0, hN⟩) 2 (μ N) := by
      rw [memLp_two_iff_integrable_sq (hy₀_meas N ⟨0, hN⟩).aestronglyMeasurable]
      have hid : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
          (Measure.map (fun ω ↦ (x₀ N ⟨0, hN⟩ ω, y₀ N ⟨0, hN⟩ ω)) (μ N)) := by
        rw [hxy_law N ⟨0, hN⟩]
        exact hν₀_2.integrable_sq.aestronglyMeasurable
      refine (integrable_map_measure hid h0_meas.aemeasurable).mp ?_
      rw [hxy_law N ⟨0, hN⟩]
      exact hν₀_2.integrable_sq
    have hx0_sq : (∫ ω, x₀ N ⟨0, hN⟩ ω ^ 2 ∂(μ N)) = ∫ p : ℝ × ℝ, p.1 ^ 2 ∂ν₀ := by
      have hid : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
          (Measure.map (fun ω ↦ (x₀ N ⟨0, hN⟩ ω, y₀ N ⟨0, hN⟩ ω)) (μ N)) := by
        rw [hxy_law N ⟨0, hN⟩]
        exact hν₀_1.integrable_sq.aestronglyMeasurable
      have hmap := (integral_map h0_meas.aemeasurable hid).symm
      rw [hxy_law N ⟨0, hN⟩] at hmap
      exact hmap
    have hy0_sq : (∫ ω, y₀ N ⟨0, hN⟩ ω ^ 2 ∂(μ N)) = ∫ p : ℝ × ℝ, p.2 ^ 2 ∂ν₀ := by
      have hid : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
          (Measure.map (fun ω ↦ (x₀ N ⟨0, hN⟩ ω, y₀ N ⟨0, hN⟩ ω)) (μ N)) := by
        rw [hxy_law N ⟨0, hN⟩]
        exact hν₀_2.integrable_sq.aestronglyMeasurable
      have hmap := (integral_map h0_meas.aemeasurable hid).symm
      rw [hxy_law N ⟨0, hN⟩] at hmap
      exact hmap
    have hbound := (propagation_of_chaos_bound P hδ (μ N) hT hN
      (hx₀_meas N) (hy₀_meas N) (hI_meas N) (hI_indep N) (hI_gauss N)
      (hxy_indep N) hxy_ident (h_indep_xy_I N) hx0_L2 hy0_L2
      (hx_init N) (hx_sol N) (hxhat_sol N) (idx N hN)).2
    rwa [hx0_sq, hy0_sq] at hbound

/-- Joint-hypothesis non-vacuity check: for every coupling strength `ε : ℝ` and population size
`N ≥ 1`, `benchmarkParams ε` together with deterministic initial data `(x₀, y₀) = (1, 0)` and
i.i.d. standard Gaussian quenched currents on `Fin N → ℝ` satisfies every hypothesis of
`existsUnique_particleSolution`, `existsUnique_meanFieldSolution`, and
`propagation_of_chaos_bound`. -/
theorem propagation_of_chaos_nonvacuous_benchmark (ε : ℝ) {N : ℕ} (hN : 0 < N) :
    let P := benchmarkParams ε
    let Ω := Fin N → ℝ
    let μ : Measure Ω := Measure.pi (fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1)
    let x₀ : Fin N → Ω → ℝ := fun _ _ ↦ 1
    let y₀ : Fin N → Ω → ℝ := fun _ _ ↦ 0
    let I : Fin N → Ω → ℝ := fun i ω ↦ ω i
    P.δ ≤ 0 ∧ IsProbabilityMeasure μ ∧
      (∀ i, Measurable (x₀ i)) ∧ (∀ i, Measurable (y₀ i)) ∧ (∀ i, Measurable (I i)) ∧
      iIndepFun I μ ∧
      (∀ i, Measure.map (I i) μ = ProbabilityTheory.gaussianReal 0 1) ∧
      iIndepFun (fun i ω ↦ (x₀ i ω, y₀ i ω)) μ ∧
      (∀ i j, IdentDistrib (fun ω ↦ (x₀ i ω, y₀ i ω)) (fun ω ↦ (x₀ j ω, y₀ j ω)) μ μ) ∧
      IndepFun (fun ω i ↦ (x₀ i ω, y₀ i ω)) (fun ω i ↦ I i ω) μ ∧
      MemLp (x₀ ⟨0, hN⟩) 2 μ ∧ MemLp (y₀ ⟨0, hN⟩) 2 μ := by
  intro P Ω μ x₀ y₀ I
  have hδ : P.δ ≤ 0 := by rw [benchmarkParams_δ]; norm_num
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hx₀_meas : ∀ i, Measurable (x₀ i) := fun _ ↦ measurable_const
  have hy₀_meas : ∀ i, Measurable (y₀ i) := fun _ ↦ measurable_const
  have hI_meas : ∀ i, Measurable (I i) := fun i ↦ measurable_pi_apply i
  have hI_indep : iIndepFun I μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id'.aemeasurable
  have hI_gauss : ∀ i, Measure.map (I i) μ = ProbabilityTheory.gaussianReal 0 1 := fun i ↦
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1) i).map_eq
  have hxy_indep : iIndepFun (fun i ω ↦ (x₀ i ω, y₀ i ω)) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hmem : ∀ i ∈ S, ((1 : ℝ), (0 : ℝ)) ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) ⁻¹' sets i) = Set.univ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact hmem
      have hprod : ∏ i ∈ S, μ ((fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) ⁻¹' sets i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hpre : ((fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) ⁻¹' sets i) = Set.univ := by
          ext ω; simp [hmem i hi]
        rw [hpre]
        simp
      rw [hinter, hprod]
      simp
    · push Not at hmem
      obtain ⟨i₀, hi₀, hnot⟩ := hmem
      have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) ⁻¹' sets i) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, hnot⟩
      have hprod : ∏ i ∈ S, μ ((fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) ⁻¹' sets i) = 0 := by
        refine Finset.prod_eq_zero hi₀ ?_
        have hpre : ((fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) ⁻¹' sets i₀) = ∅ := by
          ext ω; simp [hnot]
        rw [hpre]
        simp
      rw [hinter, hprod]
      simp
  have hxy_ident : ∀ i j,
      IdentDistrib (fun ω ↦ (x₀ i ω, y₀ i ω)) (fun ω ↦ (x₀ j ω, y₀ j ω)) μ μ :=
    fun _ _ ↦ IdentDistrib.refl (f := fun _ : Ω ↦ ((1 : ℝ), (0 : ℝ))) measurable_const.aemeasurable
  have h_indep_xy_I : IndepFun (fun ω i ↦ (x₀ i ω, y₀ i ω)) (fun ω i ↦ I i ω) μ :=
    ProbabilityTheory.indepFun_const_left (fun _ : Fin N ↦ ((1 : ℝ), (0 : ℝ)))
      (fun ω i ↦ I i ω)
  exact ⟨hδ, hμ, hx₀_meas, hy₀_meas, hI_meas, hI_indep, hI_gauss, hxy_indep, hxy_ident,
    h_indep_xy_I, memLp_const 1, memLp_const 0⟩

private theorem iIndepFun_comp_measurePreserving {Ω₁ Ω₂ ι β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {p : Ω₁ → Ω₂} (hp : MeasurePreserving p μ₁ μ₂)
    {f : ι → Ω₂ → β} (hf : ∀ i, Measurable (f i)) (hfi : iIndepFun f μ₂) :
    iIndepFun (fun i ω ↦ f i (p ω)) μ₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (p ω)) ⁻¹' sets i) =
      p ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
  have hmeas : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hsets i hi)
  rw [hpre, hp.measure_preimage hmeas.nullMeasurableSet,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hfi) S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hp.measure_preimage (hf i (hsets i hi)).nullMeasurableSet).symm

/-- Genuine random intended-domain non-vacuity check: for every coupling strength `ε : ℝ` and
horizon `T > 0`, taking `P := benchmarkParams ε`, i.i.d. standard normal initial states
`(x₀, y₀) ~ N(0, 1) × N(0, 1)` independent of i.i.d. quenched standard normal currents
`I ~ N(0, 1)` on `Ω N := (Fin N → ℝ × ℝ) × (Fin N → ℝ)`, and the canonical particle and
mean-field solutions `particleSol` and `drivenSol ... (meanFieldCurve ...)` satisfies every
hypothesis and the convergence conclusion of `propagation_of_chaos`. -/
theorem propagation_of_chaos_nonvacuous_gaussian (ε : ℝ) {T : ℝ} (hT : 0 < T)
    (idx : ∀ N, 0 < N → Fin N) :
    let P := benchmarkParams ε
    let ν₀ : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
    let Ω : ℕ → Type := fun N ↦ (Fin N → ℝ × ℝ) × (Fin N → ℝ)
    let μ : ∀ N, Measure (Ω N) := fun N ↦
      (Measure.pi fun _ : Fin N ↦ ν₀).prod
        (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1)
    let x₀ : ∀ N, Fin N → Ω N → ℝ := fun _ i ω ↦ (ω.1 i).1
    let y₀ : ∀ N, Fin N → Ω N → ℝ := fun _ i ω ↦ (ω.1 i).2
    let I : ∀ N, Fin N → Ω N → ℝ := fun _ i ω ↦ ω.2 i
    let x : ∀ N, Fin N → Ω N → ℝ → ℝ := fun N i ω t ↦
      (particleSol P N T (fun j ↦ (ω.1 j).1) (fun j ↦ (ω.1 j).2) ω.2 t).1 i
    let y : ∀ N, Fin N → Ω N → ℝ → ℝ := fun N i ω t ↦
      (particleSol P N T (fun j ↦ (ω.1 j).1) (fun j ↦ (ω.1 j).2) ω.2 t).2 i
    let xhat : ∀ N, Fin N → Ω N → ℝ → ℝ := fun N i ω t ↦
      (drivenSol P T (meanFieldCurve P (μ N) T (x₀ N i) (y₀ N i) (I N i))
        (x₀ N i ω) (y₀ N i ω) (I N i ω) t).1
    let yhat : ∀ N, Fin N → Ω N → ℝ → ℝ := fun N i ω t ↦
      (drivenSol P T (meanFieldCurve P (μ N) T (x₀ N i) (y₀ N i) (I N i))
        (x₀ N i ω) (y₀ N i ω) (I N i ω) t).2
    Filter.Tendsto
      (fun N : ℕ ↦ if h : 0 < N then
        ∫ ω, ((⨆ t : Set.Icc (0 : ℝ) T, |x N (idx N h) ω t - xhat N (idx N h) ω t|) +
          (⨆ t : Set.Icc (0 : ℝ) T, |y N (idx N h) ω t - yhat N (idx N h) ω t|)) ∂(μ N)
        else 0)
      Filter.atTop (nhds 0) := by
  intro P ν₀ Ω μ x₀ y₀ I x y xhat yhat
  have hδ : P.δ ≤ 0 := (benchmarkParams_delta_neg ε).le
  have hmp_ν₁ : MeasurePreserving Prod.fst ν₀ (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_fst
  have hmp_ν₂ : MeasurePreserving Prod.snd ν₀ (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_snd
  have hν₀_1 : MemLp Prod.fst 2 ν₀ := by
    refine (memLp_map_measure_iff measurable_id'.aestronglyMeasurable
      measurable_fst.aemeasurable).mp ?_
    rw [hmp_ν₁.map_eq]
    exact ProbabilityTheory.memLp_id_gaussianReal 2
  have hν₀_2 : MemLp Prod.snd 2 ν₀ := by
    refine (memLp_map_measure_iff measurable_id'.aestronglyMeasurable
      measurable_snd.aemeasurable).mp ?_
    rw [hmp_ν₂.map_eq]
    exact ProbabilityTheory.memLp_id_gaussianReal 2
  have hx₀_meas : ∀ N i, Measurable (x₀ N i) := fun _ i ↦
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hy₀_meas : ∀ N i, Measurable (y₀ N i) := fun _ i ↦
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  have hI_meas : ∀ N i, Measurable (I N i) := fun _ i ↦
    (measurable_pi_apply i).comp measurable_snd
  have hI_indep : ∀ N, iIndepFun (I N) (μ N) := fun N ↦
    iIndepFun_comp_measurePreserving measurePreserving_snd measurable_pi_apply
      (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id'.aemeasurable)
  have hI_gauss : ∀ N i,
      Measure.map (I N i) (μ N) = ProbabilityTheory.gaussianReal 0 1 := fun N i ↦
    ((MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1) i).comp
      measurePreserving_snd).map_eq
  have hxy_indep : ∀ N, iIndepFun (fun i ω ↦ (x₀ N i ω, y₀ N i ω)) (μ N) := fun N ↦
    iIndepFun_comp_measurePreserving measurePreserving_fst measurable_pi_apply
      (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id'.aemeasurable)
  have hxy_law : ∀ N i, Measure.map (fun ω ↦ (x₀ N i ω, y₀ N i ω)) (μ N) = ν₀ := fun N i ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν₀) i).comp
      measurePreserving_fst).map_eq
  have h_indep_xy_I : ∀ N,
      IndepFun (fun ω i ↦ (x₀ N i ω, y₀ N i ω)) (fun ω i ↦ I N i ω) (μ N) := fun N ↦ by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hinter : (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := (Set.prod_eq s t).symm
    have hmp1 : MeasurePreserving Prod.fst (μ N) (Measure.pi fun _ : Fin N ↦ ν₀) :=
      measurePreserving_fst
    have hmp2 : MeasurePreserving Prod.snd (μ N)
        (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_snd
    change (μ N) ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t)) =
      (μ N) (Prod.fst ⁻¹' s) * (μ N) (Prod.snd ⁻¹' t)
    rw [hinter, Measure.prod_prod, hmp1.measure_preimage hs.nullMeasurableSet,
      hmp2.measure_preimage ht.nullMeasurableSet]
  have hx_init : ∀ N ω i, x N i ω 0 = x₀ N i ω ∧ y N i ω 0 = y₀ N i ω := fun N ω i ↦ by
    have h0 := particleSol_zero P hδ hT N (fun j ↦ (ω.1 j).1) (fun j ↦ (ω.1 j).2) ω.2
    exact ⟨congrFun (congrArg Prod.fst h0) i, congrFun (congrArg Prod.snd h0) i⟩
  have hx_sol : ∀ N ω, IsParticleSolution P N (fun i ↦ I N i ω)
      (fun i ↦ x N i ω) (fun i ↦ y N i ω) (Set.Icc 0 T) := fun N ω ↦ by
    rw [isParticleSolution_def]
    intro t ht i
    exact particleSol_hasDerivAt P hδ hT N
      (fun j ↦ (ω.1 j).1) (fun j ↦ (ω.1 j).2) ω.2 ht i
  have hxhat_sol : ∀ N i, IsMeanFieldSolution P (μ N)
      (fun t ω ↦ xhat N i ω t) (fun t ω ↦ yhat N i ω t) (x₀ N i) (y₀ N i) (I N i) T := by
    intro N i
    have hxy_meas : Measurable (fun ω ↦ (x₀ N i ω, y₀ N i ω)) :=
      (hx₀_meas N i).prodMk (hy₀_meas N i)
    have hx0_L2 : MemLp (x₀ N i) 2 (μ N) := by
      refine (memLp_map_measure_iff measurable_fst.aestronglyMeasurable
        hxy_meas.aemeasurable).mp ?_
      rw [hxy_law N i]
      exact hν₀_1
    have hy0_L2 : MemLp (y₀ N i) 2 (μ N) := by
      refine (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
        hxy_meas.aemeasurable).mp ?_
      rw [hxy_law N i]
      exact hν₀_2
    have hI_L2 : MemLp (I N i) 2 (μ N) := by
      refine (memLp_map_measure_iff measurable_id'.aestronglyMeasurable
        (hI_meas N i).aemeasurable).mp ?_
      rw [hI_gauss N i]
      exact ProbabilityTheory.memLp_id_gaussianReal 2
    have hx0_int : Integrable (x₀ N i) (μ N) := hx0_L2.integrable one_le_two
    have hy0_int : Integrable (y₀ N i) (μ N) := hy0_L2.integrable one_le_two
    have hI_int : Integrable (I N i) (μ N) := hI_L2.integrable one_le_two
    set m := meanFieldCurve P (μ N) T (x₀ N i) (y₀ N i) (I N i)
    rw [isMeanFieldSolution_def]
    refine ⟨fun ω ↦ ?_, fun t ht ↦ ?_, ?_, fun ω t ht ↦ ?_⟩
    · have h0 := drivenSol_zero P hδ hT m (x₀ N i ω) (y₀ N i ω) (I N i ω)
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    · exact (drivenSol_integrable (μ N) P hδ hT hx0_int hy0_int hI_int m ht).1
    · have heq : Set.EqOn (fun t ↦ ∫ ω', xhat N i ω' t ∂(μ N))
          (fun t ↦ m (Set.projIcc 0 T hT.le t)) (Set.Icc 0 T) := fun t ht ↦ by
        dsimp only
        rw [Set.projIcc_of_mem hT.le ht]
        exact meanFieldCurve_fixedPt P hδ (μ N) hT hx0_int hy0_int hI_int ⟨t, ht⟩
      exact (m.continuous.comp continuous_projIcc).continuousOn.congr heq
    · have hfix : ∫ ω', xhat N i ω' t ∂(μ N) = m ⟨t, ht⟩ :=
        meanFieldCurve_fixedPt P hδ (μ N) hT hx0_int hy0_int hI_int ⟨t, ht⟩
      rw [hfix]
      exact drivenSol_hasDerivAt P hδ hT m (x₀ N i ω) (y₀ N i ω) (I N i ω) ht
  exact propagation_of_chaos P hδ hT Ω μ ν₀ hν₀_1 hν₀_2 x₀ y₀ I
    hx₀_meas hy₀_meas hI_meas hI_indep hI_gauss hxy_indep hxy_law h_indep_xy_I
    x y hx_init hx_sol xhat yhat hxhat_sol idx

end Papers.arxiv_2603_12878
