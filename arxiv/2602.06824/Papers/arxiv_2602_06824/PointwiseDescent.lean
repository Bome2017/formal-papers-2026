/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Smoothness
public import Papers.arxiv_2602_06824.SteinIdentities
public import Papers.arxiv_2602_06824.MartingaleBounds
public import Papers.arxiv_2602_06824.TrajectoryAnalysis

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Pointwise $(L_0, L_1)$ Descent Inequalities for RanSOM

Formalizes the exponential-Taylor integral and pointwise $(L_0, L_1)$-smooth conditional descent
inequalities for **RanSOM-E** (Algorithm 1) and **RanSOM-B** (Algorithm 2):

- **Exponential-Taylor integral**: `expMeasure_taylor_exp_integral` computes
  `∫ s, (∫ z in 0..s, (s - z) * exp(a * z)) ∂(expMeasure (1 / η)) = η² / (1 - a * η)`.
- **Unconstrained pointwise descent**: `ransome_descent_pointwise_step2`,
  `ransome_descent_pointwise`, `ransome_descent_pointwise_expectation`, `ransome_main_descent`,
  and `ransome_main_descent_expectation`.
- **Constrained pointwise descent**: `ransomb_trajectory_feasibility_schedule`,
  `ransomb_descent_pointwise`, `ransomb_descent_pointwise_le_two`,
  `ransomb_descent_pointwise_expectation`, and `ransomb_descent_pointwise_expectation_le_two`.

## Source correspondence

Formalizes Section 4.1 of
`preprint.tex` and Appendix C.7 of `appendix_body.tex`
(`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

section Helpers

private lemma nonempty_of_isProbabilityMeasure_pd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
  exact zero_ne_one h1

/-- Continuity of the Hessian `fderiv ℝ (gradient f)` when `f` is `C^2`. -/
lemma continuous_hess_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (gradient f)) :=
  ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    (hf.fderiv_right (m := 1) (by decide))).continuous_fderiv (by decide)

/-- Continuity of the Frank-Wolfe gradient gap over a compact set `C` when `f` is `C^2`. -/
lemma continuous_frankWolfeGapGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hC : IsCompact C)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (frankWolfeGapGrad C f) := by
  have hcont : Continuous
      (Function.uncurry fun x s : E ↦ inner ℝ (gradient f x) (x - s)) :=
    ((continuous_grad_two hf).comp continuous_fst).inner (continuous_fst.sub continuous_snd)
  exact (IsCompact.continuous_sSup hC hcont).congr fun x ↦ (frankWolfeGapGrad_def C f x).symm

/-- On a probability space, `L^r` integrability for `1 ≤ r` implies `L^1` integrability. -/
lemma integrable_of_norm_rpow_ge {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {g : Ω → E} {r : ℝ} (hr : 1 ≤ r)
    (hsm : AEStronglyMeasurable g P) (hgr : Integrable (fun ω ↦ ‖g ω‖ ^ r) P) :
    Integrable g P := by
  refine ((integrable_const (1 : ℝ)).add hgr).mono' hsm (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  by_cases h1 : ‖g ω‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg (g ω)) r]
  · push Not at h1
    have hle := Real.rpow_le_rpow_of_exponent_le h1.le hr
    rw [Real.rpow_one] at hle; linarith

/-- Composition of a continuous function with a measurable map landing a.e. in a compact set
is integrable on a probability space. -/
lemma integrable_of_continuous_comp_ae_mem {Ω X_sp F : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace X_sp] [NormedAddCommGroup F] {C : Set X_sp} (hC : IsCompact C)
    {φ : X_sp → F} (hφ : Continuous φ) {X : Ω → X_sp} (hX_sm : StronglyMeasurable X)
    (hX_ae : ∀ᵐ ω ∂P, X ω ∈ C) :
    Integrable (fun ω ↦ φ (X ω)) P := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound (hφ.comp_stronglyMeasurable hX_sm).aestronglyMeasurable M ?_
  filter_upwards [hX_ae] with ω hω
  exact hM (X ω) hω

/-- Almost-everywhere positivity of an exponential random variable. -/
lemma hasLaw_ae_pos_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} {η : ℝ} (hs : HasLaw s (ProbabilityTheory.expMeasure (1 / η)) P) :
    ∀ᵐ ω ∂P, 0 < s ω := by
  have hae : ∀ᵐ x ∂(Measure.map s P), 0 < x := by
    rw [hs.map_eq]; exact TauCeti.Probability.ae_pos_expMeasure (1 / η)
  exact MeasureTheory.ae_of_ae_map hs.aemeasurable hae

/-- Almost-everywhere `[0, 1]` membership of a `Beta(1, 1/η - 1)` random variable. -/
lemma hasLaw_ae_mem_Icc_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} {η : ℝ} (hs : HasLaw s (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) P) :
    ∀ᵐ ω ∂P, s ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : ∀ᵐ x ∂(Measure.map s P), x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hs.map_eq]; exact TauCeti.Probability.ae_mem_Icc_betaMeasure 1 (1 / η - 1)
  exact MeasureTheory.ae_of_ae_map hs.aemeasurable hae

/-- Conditional expectation of `φ ∘ s` given an independent sub-`σ`-algebra `m`. -/
lemma condExp_indep_comp_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {s : Ω → ℝ}
    (hs_law : HasLaw s μ P) (hs_meas : Measurable s)
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hs_indep : Indep (MeasurableSpace.comap s inferInstance) m P)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) :
    P[fun ω ↦ φ (s ω) | m] =ᵐ[P] fun _ ↦ ∫ x, φ x ∂μ := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap s inferInstance] (fun ω ↦ φ (s ω)) :=
    (hφ_meas.comp (comap_measurable s)).stronglyMeasurable
  have hce := MeasureTheory.condExp_indep_eq hs_meas.comap_le hm hsm hs_indep
  filter_upwards [hce] with ω hω
  exact hω.trans (hs_law.integral_comp hφ_meas.aestronglyMeasurable)

/-- Conditional expectation of `g * (φ ∘ s)` when `g` is `m`-measurable and `s ⟂ m`. -/
lemma condExp_mul_indep_comp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {s : Ω → ℝ}
    (hs_law : HasLaw s μ P) (hs_meas : Measurable s)
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hs_indep : Indep (MeasurableSpace.comap s inferInstance) m P)
    {g : Ω → ℝ} (hg_sm : StronglyMeasurable[m] g) (hg_int : Integrable g P)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable φ μ) :
    Integrable (fun ω ↦ g ω * φ (s ω)) P ∧
      P[fun ω ↦ g ω * φ (s ω) | m] =ᵐ[P] fun ω ↦ g ω * ∫ x, φ x ∂μ := by
  have hφs_int : Integrable (fun ω ↦ φ (s ω)) P := hs_law.integrable_comp hφ_int
  have hindep_fun : IndepFun g (fun ω ↦ φ (s ω)) P := by
    have h1 := ProbabilityTheory.indep_of_indep_of_le_right hs_indep hg_sm.measurable.comap_le
    have h2 : Measurable[MeasurableSpace.comap s inferInstance] (fun ω ↦ φ (s ω)) :=
      hφ_meas.comp (comap_measurable s)
    exact (ProbabilityTheory.indep_of_indep_of_le_left h1 h2.comap_le).symm
  have hmul_int : Integrable (fun ω ↦ g ω * φ (s ω)) P :=
    hindep_fun.integrable_mul hg_int hφs_int
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left (μ := P) (m := m)
    hg_sm.aestronglyMeasurable hmul_int hφs_int
  have hce := condExp_indep_comp_eq_integral hs_law hs_meas m hm hs_indep hφ_meas
  refine ⟨hmul_int, ?_⟩
  filter_upwards [hpull, hce] with ω h1 h2
  have h1' : P[fun ω' ↦ g ω' * φ (s ω') | m] ω = g ω * P[fun ω' ↦ φ (s ω') | m] ω := h1
  rw [h1', h2]

/-- Passes a conditional descent inequality `P[X₁ | m] ≤ X₀ - a G + b E + c` to expectations. -/
lemma expectation_sub_le_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X₁ X₀ G E_err : Ω → ℝ} (a b c : ℝ)
    (hX₀ : Integrable X₀ P) (hG : Integrable G P) (hE : Integrable E_err P)
    (hce : P[X₁ | m] ≤ᵐ[P] fun ω ↦ X₀ ω - a * G ω + b * E_err ω + c) :
    ∫ ω, X₁ ω ∂P - ∫ ω, X₀ ω ∂P ≤ -a * ∫ ω, G ω ∂P + b * ∫ ω, E_err ω ∂P + c := by
  have hrhs_int : Integrable (fun ω ↦ X₀ ω - a * G ω + b * E_err ω + c) P :=
    ((hX₀.sub (hG.const_mul a)).add (hE.const_mul b)).add (integrable_const c)
  have hmono := integral_mono_ae integrable_condExp hrhs_int hce
  rw [integral_condExp hm] at hmono
  have hrhs_eq : ∫ ω, (X₀ ω - a * G ω + b * E_err ω + c) ∂P =
      ∫ ω, X₀ ω ∂P - a * ∫ ω, G ω ∂P + b * ∫ ω, E_err ω ∂P + c := by
    rw [integral_add (f := fun ω ↦ X₀ ω - a * G ω + b * E_err ω) (g := fun _ ↦ c)
        ((hX₀.sub (hG.const_mul a)).add (hE.const_mul b)) (integrable_const c),
      integral_add (f := fun ω ↦ X₀ ω - a * G ω) (g := fun ω ↦ b * E_err ω)
        (hX₀.sub (hG.const_mul a)) (hE.const_mul b),
      integral_sub hX₀ (hG.const_mul a), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hrhs_eq] at hmono
  linarith

/-- Nonnegativity of `D` and `Gc` from a nonempty `RanSombTrajectory` on `C`. -/
lemma constrained_nonempty_diam_grad_nonneg {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} {η : ℕ → ℝ} {β : ℝ}
    (traj : RanSombTrajectory P ℱ C η β) {N : Seminorm ℝ E} {κ D Gc : ℝ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    {f : E → ℝ} (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc) :
    0 ≤ D ∧ 0 ≤ Gc := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_pd P
  let x₀ : E := traj.x 0 (Classical.arbitrary Ω)
  have hx₀ : x₀ ∈ C := traj.x_init _
  exact ⟨by simpa using hdiam x₀ hx₀ x₀ hx₀,
    (dualNorm_nonneg (hN.bddAbove _)).trans (hGc x₀ hx₀)⟩

end Helpers

/-! ### Exact exponential-Taylor integral -/

section ExponentialTaylorIntegral

private lemma taylor_exp_intervalIntegral_zero (s : ℝ) :
    ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (0 * z) = s ^ 2 / 2 := by
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun t : ℝ ↦ s * t - t ^ 2 / 2) ((s - z) * Real.exp (0 * z)) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ ↦ s * t) s z := by
      simpa using (hasDerivAt_id z).const_mul s
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z z := by
      simpa using (hasDerivAt_pow 2 z).div_const 2
    convert h1.sub h2 using 1; simp
  have hint : IntervalIntegrable (fun z : ℝ ↦ (s - z) * Real.exp (0 * z)) volume 0 s :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

private lemma taylor_exp_intervalIntegral_pos {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (a * z) =
      (Real.exp (a * s) - 1 - a * s) / a ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ ((s - t) / a + 1 / a ^ 2) * Real.exp (a * t)
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) s, HasDerivAt F ((s - z) * Real.exp (a * z)) z := by
    intro z _
    have hlin : HasDerivAt (fun t : ℝ ↦ (s - t) / a + 1 / a ^ 2) (-1 / a) z := by
      have hsub : HasDerivAt (fun t : ℝ ↦ s - t) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub s
      simpa using (hsub.div_const a).add_const (1 / a ^ 2)
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    convert hlin.mul hmul.exp using 1
    field_simp [ha.ne']; ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ (s - z) * Real.exp (a * z)) volume 0 s :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, zero_div, zero_add, sub_zero, mul_zero, Real.exp_zero, mul_one]
  field_simp [ha.ne']; ring

/-- Exact exponential-Taylor remainder integral for `s ~ Exp(1 / η)`:
for `0 < η`, `0 ≤ a`, and `a * η < 1`,
`∫ s, (∫ z in 0..s, (s - z) * exp(a * z)) ∂(expMeasure (1 / η)) = η ^ 2 / (1 - a * η)`. -/
theorem expMeasure_taylor_exp_integral {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a)
    (haη : a * η < 1) :
    Integrable (fun s : ℝ ↦ ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (a * z))
        (ProbabilityTheory.expMeasure (1 / η)) ∧
      ∫ s, (∫ z in (0 : ℝ)..s, (s - z) * Real.exp (a * z))
          ∂(ProbabilityTheory.expMeasure (1 / η)) =
        η ^ 2 / (1 - a * η) := by
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hfun : (fun s : ℝ ↦ ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (0 * z)) =
        fun s : ℝ ↦ s ^ 2 / 2 := funext taylor_exp_intervalIntegral_zero
    have hint : Integrable (fun s : ℝ ↦ s ^ 2 / 2) (ProbabilityTheory.expMeasure (1 / η)) :=
      (TauCeti.Probability.integrable_pow_expMeasure hr 2).div_const 2
    rw [hfun]
    refine ⟨hint, ?_⟩
    rw [integral_div, expMeasure_second_moment hη]
    simp only [zero_mul, sub_zero, div_one]; ring
  · have hfun : (fun s : ℝ ↦ ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (a * z)) =
        fun s : ℝ ↦ (Real.exp (a * s) - 1 - a * s) / a ^ 2 :=
      funext (taylor_exp_intervalIntegral_pos ha_pos)
    have hexp_int := integrable_exp_mul_expMeasure_inv hη haη
    have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure (1 / η)) :=
      integrable_const 1
    have hid_int : Integrable (fun s : ℝ ↦ a * s) (ProbabilityTheory.expMeasure (1 / η)) := by
      simpa only [pow_one] using (TauCeti.Probability.integrable_pow_expMeasure hr 1).const_mul a
    have hint : Integrable (fun s : ℝ ↦ (Real.exp (a * s) - 1 - a * s) / a ^ 2)
        (ProbabilityTheory.expMeasure (1 / η)) :=
      ((hexp_int.sub h1_int).sub hid_int).div_const (a ^ 2)
    rw [hfun]
    refine ⟨hint, ?_⟩
    rw [integral_div,
      integral_sub (f := fun s ↦ Real.exp (a * s) - 1) (g := fun s ↦ a * s)
        (hexp_int.sub h1_int) hid_int,
      integral_sub (f := fun s ↦ Real.exp (a * s)) (g := fun _ ↦ (1 : ℝ)) hexp_int h1_int,
      expMeasure_exp_moment hη haη, integral_const, probReal_univ, one_smul,
      integral_const_mul, expMeasure_first_moment hη]
    have h1m : 1 - a * η ≠ 0 := (sub_pos.2 haη).ne'
    field_simp [ha_pos.ne', h1m]; ring

end ExponentialTaylorIntegral

/-! ### Unconstrained pointwise `(L₀, L₁)` descent -/

section UnconstrainedDescent

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma ransome_next_obj_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hη : 0 < η t) (hstep : L₁ * ρ * η t < 1)
    (hf_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hgrad_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) :
    Integrable (fun ω ↦ f (traj.x (t + 1) ω)) P := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_pd P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hgn_sm : StronglyMeasurable[ℱ t] (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) :=
    ((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff)).comp_stronglyMeasurable
      (traj.x_adapted t)
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have h1_int : Integrable (fun s : ℝ ↦ s * Real.exp (L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η t)) := by
    refine (integrable_rpow_mul_exp_expMeasure hη hstep
      (by norm_num : (-1 : ℝ) < 1)).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η t)] with s _; simp
  have h2_int : Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η t)) := by
    refine (integrable_rpow_mul_exp_expMeasure hη hstep
      (by norm_num : (-1 : ℝ) < 2)).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η t)] with s _
    norm_num [Real.rpow_two]
  have h1_meas : Measurable (fun s : ℝ ↦ s * Real.exp (L₁ * ρ * s)) :=
    measurable_id.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hprod1 : Integrable (fun ω ↦
      dualNorm N (gradient f (traj.x t ω)) *
        (traj.s t ω * Real.exp (L₁ * ρ * traj.s t ω))) P :=
    (condExp_mul_indep_comp_eq (traj.step_law t) hs_meas (ℱ t) (ℱ.le t) (traj.step_indep t)
      hgn_sm hgrad_int h1_meas h1_int).1
  have hprod2 : Integrable (fun ω ↦ traj.s t ω ^ 2 * Real.exp (L₁ * ρ * traj.s t ω)) P :=
    (traj.step_law t).integrable_comp h2_int
  have hdiff_sm : StronglyMeasurable (fun ω ↦ f (traj.x (t + 1) ω) - f (traj.x t ω)) :=
    (hf.contDiff.continuous.comp_stronglyMeasurable
      ((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1)))).sub
      (hf.contDiff.continuous.comp_stronglyMeasurable ((traj.x_adapted t).mono (ℱ.le t)))
  have hdiff_int : Integrable (fun ω ↦ f (traj.x (t + 1) ω) - f (traj.x t ω)) P := by
    refine ((hprod1.const_mul ρ).add (hprod2.const_mul (L₀ * ρ ^ 2))).mono'
      hdiff_sm.aestronglyMeasurable ?_
    filter_upwards [hasLaw_ae_pos_exp (traj.step_law t)] with ω hs_pos
    have hbd := hf.abs_ray_sub_le (x := traj.x t ω) hN_zero hN (traj.lmo_spec t ω).1 hs_pos.le
    rw [← traj.x_step t ω] at hbd
    rw [Real.norm_eq_abs]; refine hbd.trans_eq ?_; simp only [Pi.add_apply]; ring
  have heq : (fun ω ↦ f (traj.x (t + 1) ω)) =
      (fun ω ↦ f (traj.x (t + 1) ω) - f (traj.x t ω)) + (fun ω ↦ f (traj.x t ω)) := by
    ext ω; simp only [Pi.add_apply, sub_add_cancel]
  exact heq ▸ hdiff_int.add hf_int

/-- **Pointwise `(L₀, L₁)` Descent Step 2 (`eq:app:desc-step2`)**:
for a `RanSomeTrajectory` under `HasPointwiseL0L1HessianBound N L₀ L₁ f`, `0 < η t`, and
`L₁ * ρ * η t < 1`, proves `f (traj.x (t + 1) ·)` is `P`-integrable and
`P[f(x_{t+1}) | ℱ t] ≤ᵐ f(x_t) + η_t ⟪∇f(x_t), d_t⟫ +`
`ρ² η_t² / (1 - L₁ ρ η_t) * (L₀ + L₁ ‖∇f(x_t)‖_*)`.
-/
theorem ransome_descent_pointwise_step2
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hη : 0 < η t) (hstep : L₁ * ρ * η t < 1)
    (hf_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hgrad_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) :
    Integrable (fun ω ↦ f (traj.x (t + 1) ω)) P ∧
      P[fun ω ↦ f (traj.x (t + 1) ω) | ℱ t] ≤ᵐ[P] fun ω ↦
        f (traj.x t ω) + η t * inner ℝ (gradient f (traj.x t ω)) (traj.d t ω) +
          ρ ^ 2 * η t ^ 2 / (1 - L₁ * ρ * η t) *
            (L₀ + L₁ * dualNorm N (gradient f (traj.x t ω))) := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_pd P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hfx1_int := ransome_next_obj_integrable hN_zero hN traj hf t hη hstep hf_int hgrad_int
  refine ⟨hfx1_int, ?_⟩
  let a : ℝ := L₁ * ρ
  have ha : 0 ≤ a := mul_nonneg hf.L1_nonneg hρ
  obtain ⟨hφ_int, hφ_val⟩ := expMeasure_taylor_exp_integral hη ha hstep
  let φ : ℝ → ℝ := fun s ↦ ∫ z in (0 : ℝ)..s, (s - z) * Real.exp (a * z)
  have hφ_cont : Continuous φ := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hfun : φ = fun s : ℝ ↦ s ^ 2 / 2 := by
        ext s; simpa [φ, ha0] using taylor_exp_intervalIntegral_zero s
      rw [hfun]; exact (continuous_pow 2).div_const 2
    · have hfun : φ = fun s : ℝ ↦ (Real.exp (a * s) - 1 - a * s) / a ^ 2 :=
        funext (taylor_exp_intervalIntegral_pos ha_pos)
      rw [hfun]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).sub (continuous_const.mul continuous_id)).div_const (a ^ 2)
  let Y₁ : Ω → ℝ := fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)
  let Y₂ : Ω → ℝ := fun ω ↦ ρ ^ 2 * (L₀ + L₁ * dualNorm N (gradient f (traj.x t ω)))
  have hY₁_sm : StronglyMeasurable[ℱ t] Y₁ :=
    (((continuous_grad_two hf.contDiff).comp continuous_fst).inner
      continuous_snd).comp_stronglyMeasurable ((traj.x_adapted t).prodMk (traj.d_adapted t))
  have hY₁_int : Integrable Y₁ P := by
    refine (hgrad_int.const_mul ρ).mono' (hY₁_sm.mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact ((abs_inner_le_dualNorm_mul hN_zero (hN.bddAbove _)).trans
      (mul_le_mul_of_nonneg_left (traj.lmo_spec t ω).1
        (dualNorm_nonneg (hN.bddAbove _)))).trans_eq (mul_comm _ _)
  have hY₂_sm : StronglyMeasurable[ℱ t] Y₂ :=
    (((((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff)).comp_stronglyMeasurable
      (traj.x_adapted t)).const_mul L₁).const_add L₀).const_mul (ρ ^ 2)
  have hY₂_int : Integrable Y₂ P :=
    ((integrable_const L₀).add (hgrad_int.const_mul L₁)).const_mul (ρ ^ 2)
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hid_exp : Integrable (fun s : ℝ ↦ s) (ProbabilityTheory.expMeasure (1 / η t)) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure (one_div_pos.2 hη) 1
  obtain ⟨hsY₁_int, hsY₁_ce⟩ := condExp_mul_indep_comp_eq (traj.step_law t) hs_meas (ℱ t)
    (ℱ.le t) (traj.step_indep t) hY₁_sm hY₁_int measurable_id hid_exp
  obtain ⟨hφY₂_int, hφY₂_ce⟩ := condExp_mul_indep_comp_eq (traj.step_law t) hs_meas (ℱ t)
    (ℱ.le t) (traj.step_indep t) hY₂_sm hY₂_int hφ_cont.measurable hφ_int
  have hae_pw : ∀ᵐ ω ∂P, f (traj.x (t + 1) ω) ≤
      (f (traj.x t ω) + Y₁ ω * traj.s t ω) + Y₂ ω * φ (traj.s t ω) := by
    filter_upwards [hasLaw_ae_pos_exp (traj.step_law t)] with ω hs_pos
    have htay := hf.taylor_ray_le (x := traj.x t ω) hN_zero hN (traj.lmo_spec t ω).1 hs_pos.le
    rw [← traj.x_step t ω] at htay; dsimp only [Y₁, Y₂, φ, a]; linarith
  have hmono := MeasureTheory.condExp_mono hfx1_int ((hf_int.add hsY₁_int).add hφY₂_int)
    hae_pw (m := ℱ t)
  have hfx_sm : StronglyMeasurable[ℱ t] (fun ω ↦ f (traj.x t ω)) :=
    hf.contDiff.continuous.comp_stronglyMeasurable (traj.x_adapted t)
  have hfx_ce := MeasureTheory.condExp_of_stronglyMeasurable (ℱ.le t) hfx_sm hf_int
  have hadd1 := MeasureTheory.condExp_add (hf_int.add hsY₁_int) hφY₂_int (ℱ t)
  have hadd2 := MeasureTheory.condExp_add hf_int hsY₁_int (ℱ t)
  filter_upwards [hmono, hadd1, hadd2, hsY₁_ce, hφY₂_ce] with ω hm ha1 ha2 hce1 hce2
  simp only [Pi.add_apply, id_eq] at hm ha1 ha2 hce1
  rw [ha1, ha2, hfx_ce, hce1, hce2, expMeasure_first_moment hη, hφ_val] at hm
  refine hm.trans_eq ?_; dsimp only [Y₁, Y₂, a]; ring

/-- **Pointwise `(L₀, L₁)` Descent Inequality for RanSOM-E (`\label{lem:app:descent}`,
`eq:app:descent`)**:
under `HasPointwiseL0L1HessianBound N L₀ L₁ f`, `0 < η t`, and `L₁ * ρ * η t ≤ 1 / 4`,
`P[f(x_{t+1}) | ℱ t] ≤ᵐ f(x_t) - (ρ η_t / 2) ‖∇f(x_t)‖_* + 2 ρ κ η_t ‖e_t‖ +`
`(2 ρ² L₀ / 2) η_t² (4/3)`.
-/
theorem ransome_descent_pointwise
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hη : 0 < η t) (hstep : L₁ * ρ * η t ≤ 1 / 4)
    (hf_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hgrad_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) :
    P[fun ω ↦ f (traj.x (t + 1) ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      f (traj.x t ω) - (ρ * η t / 2) * dualNorm N (gradient f (traj.x t ω)) +
        2 * ρ * κ * η t * ‖traj.m t ω - gradient f (traj.x t ω)‖ +
        (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 * (4 / 3) := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_pd P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  obtain ⟨_, hce⟩ := ransome_descent_pointwise_step2 hN_zero hN traj hf t hη
    (lt_of_le_of_lt hstep (by norm_num)) hf_int hgrad_int
  let u : ℝ := L₁ * ρ * η t
  have h1mu_pos : 0 < 1 - u := by dsimp [u]; linarith
  have hinv_le : 1 / (1 - u) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ h1mu_pos (by norm_num)]; dsimp [u]; linarith
  have hu_div_le : u / (1 - u) ≤ 1 / 2 := by rw [div_le_iff₀ h1mu_pos]; dsimp [u]; linarith
  filter_upwards [hce] with ω hω
  have hlmo := (traj.lmo_spec t ω).inner_true_grad_le hN_zero hN hρ
    (show traj.m t ω = gradient f (traj.x t ω) + (traj.m t ω - gradient f (traj.x t ω)) by abel)
  have hdual := hN.dualNorm_le (traj.m t ω - gradient f (traj.x t ω))
  have hinner_le : inner ℝ (gradient f (traj.x t ω)) (traj.d t ω) ≤
      -ρ * dualNorm N (gradient f (traj.x t ω)) +
        2 * ρ * κ * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hdual (by positivity : 0 ≤ 2 * ρ)]
  have hgn_nn : 0 ≤ dualNorm N (gradient f (traj.x t ω)) := dualNorm_nonneg (hN.bddAbove _)
  have hquad_split : ρ ^ 2 * η t ^ 2 / (1 - u) * (L₀ + L₁ * dualNorm N (gradient f (traj.x t ω))) =
      (ρ ^ 2 * L₀ * η t ^ 2) * (1 / (1 - u)) +
        (ρ * η t) * (u / (1 - u)) * dualNorm N (gradient f (traj.x t ω)) := by
    dsimp [u]; ring
  have hterm1 : (ρ ^ 2 * L₀ * η t ^ 2) * (1 / (1 - u)) ≤
    (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 * (4 / 3) := by
    have := mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg (mul_nonneg (sq_nonneg ρ) hf.L0_nonneg) (sq_nonneg (η t)))
    linarith
  have hterm2 : (ρ * η t) * (u / (1 - u)) * dualNorm N (gradient f (traj.x t ω)) ≤
      (ρ * η t / 2) * dualNorm N (gradient f (traj.x t ω)) := by
    have h1 := mul_le_mul_of_nonneg_left hu_div_le (mul_nonneg hρ hη.le)
    have h2 := mul_le_mul_of_nonneg_right h1 hgn_nn
    linarith
  have hinner_mul := mul_le_mul_of_nonneg_left hinner_le hη.le
  dsimp only [u] at hquad_split hterm1 hterm2; linarith

/-- **Total-Expectation Pointwise `(L₀, L₁)` Descent Inequality for RanSOM-E** (for telescoping in
Theorem `thm:app:conv-e`). -/
theorem ransome_descent_pointwise_expectation
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hη : 0 < η t) (hstep : L₁ * ρ * η t ≤ 1 / 4)
    (hf_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hgrad_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P)
    (he_int : Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) :
    ∫ ω, f (traj.x (t + 1) ω) ∂P - ∫ ω, f (traj.x t ω) ∂P ≤
      -(ρ * η t / 2) * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P +
        2 * ρ * κ * η t * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 * (4 / 3) :=
  expectation_sub_le_of_condExp (ℱ.le t) (ρ * η t / 2) (2 * ρ * κ * η t)
    ((2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 * (4 / 3)) hf_int hgrad_int he_int
    (ransome_descent_pointwise hN_zero hN traj hf t hη hstep hf_int hgrad_int)

/-- **Main-Text Unconstrained Descent Lemma (`\label{lemma:main_descent}`,**
**`preprint.tex:299-306`)**:
when `L₁ = 0` (`HasGlobalHessianBound N L₀ f`), for every `η t > 0` without any upper cap on `η t`,
`P[f(x_{t+1}) | ℱ t] - f(x_t) ≤ᵐ -(ρ η_t) ‖∇f(x_t)‖_* + 2 ρ κ η_t ‖e_t‖ + (2 ρ² L₀ / 2) η_t²`. -/
theorem ransome_main_descent
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasGlobalHessianBound N L₀ f) (t : ℕ) (hη : 0 < η t)
    (hf_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hgrad_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) :
    P[fun ω ↦ f (traj.x (t + 1) ω) | ℱ t] - (fun ω ↦ f (traj.x t ω)) ≤ᵐ[P] fun ω ↦
      -(ρ * η t) * dualNorm N (gradient f (traj.x t ω)) +
        2 * ρ * κ * η t * ‖traj.m t ω - gradient f (traj.x t ω)‖ +
        (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_pd P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hfpw : HasPointwiseL0L1HessianBound N L₀ 0 f :=
    (hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf
  obtain ⟨_, hce⟩ := ransome_descent_pointwise_step2 hN_zero hN traj hfpw t hη
    (by norm_num : (0 : ℝ) * ρ * η t < 1) hf_int hgrad_int
  filter_upwards [hce] with ω hω
  have hlmo := (traj.lmo_spec t ω).inner_true_grad_le hN_zero hN hρ
    (show traj.m t ω = gradient f (traj.x t ω) + (traj.m t ω - gradient f (traj.x t ω)) by abel)
  have hdual := hN.dualNorm_le (traj.m t ω - gradient f (traj.x t ω))
  have hinner_le : inner ℝ (gradient f (traj.x t ω)) (traj.d t ω) ≤
      -ρ * dualNorm N (gradient f (traj.x t ω)) +
        2 * ρ * κ * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hdual (by positivity : 0 ≤ 2 * ρ)]
  have hinner_mul := mul_le_mul_of_nonneg_left hinner_le hη.le
  simp only [zero_mul, sub_zero, div_one, add_zero] at hω
  change P[fun ω' ↦ f (traj.x (t + 1) ω') | ℱ t] ω - f (traj.x t ω) ≤ _
  linarith

/-- **Total-Expectation Main-Text Unconstrained Descent Lemma**:
for `HasGlobalHessianBound N L₀ f` and any `η t > 0`,
`E[f(x_{t+1})] - E[f(x_t)] ≤ -(ρ η_t) E[‖∇f(x_t)‖_*] + 2 ρ κ η_t E[‖e_t‖] + (2 ρ² L₀ / 2) η_t²`.
-/
theorem ransome_main_descent_expectation
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasGlobalHessianBound N L₀ f) (t : ℕ) (hη : 0 < η t)
    (hf_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hgrad_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P)
    (he_int : Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) :
    ∫ ω, f (traj.x (t + 1) ω) ∂P - ∫ ω, f (traj.x t ω) ∂P ≤
      -(ρ * η t) * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P +
        2 * ρ * κ * η t * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 := by
  have hce : P[fun ω ↦ f (traj.x (t + 1) ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      f (traj.x t ω) - (ρ * η t) * dualNorm N (gradient f (traj.x t ω)) +
        2 * ρ * κ * η t * ‖traj.m t ω - gradient f (traj.x t ω)‖ +
        (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 := by
    filter_upwards [ransome_main_descent hN_zero hN traj hf t hη hf_int hgrad_int] with ω hω
    change P[fun ω' ↦ f (traj.x (t + 1) ω') | ℱ t] ω - f (traj.x t ω) ≤ _ at hω
    linarith
  exact expectation_sub_le_of_condExp (ℱ.le t) (ρ * η t) (2 * ρ * κ * η t)
    ((2 * ρ ^ 2 * L₀ / 2) * η t ^ 2) hf_int hgrad_int he_int hce

end UnconstrainedDescent

/-! ### Constrained pointwise `(L₀, L₁)` descent -/

section ConstrainedDescent

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Constrained Trajectory Feasibility for General Schedules**:
along any `RanSombTrajectory` over a convex set `C`, `x_t ∈ C` holds almost surely for all `t`.
-/
theorem ransomb_trajectory_feasibility_schedule {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC : Convex ℝ C)
    {η : ℕ → ℝ} {β : ℝ} (traj : RanSombTrajectory P ℱ C η β) :
    ∀ t : ℕ, ∀ᵐ ω ∂P, traj.x t ω ∈ C := by
  intro t
  induction t with
  | zero => exact ae_of_all P traj.x_init
  | succ k ih =>
    filter_upwards [ih, hasLaw_ae_mem_Icc_beta (traj.step_law k)] with ω hxk hsk
    rw [traj.x_step k ω]
    have hcombo : traj.x k ω + traj.s k ω • (traj.v k ω - traj.x k ω) =
        (1 - traj.s k ω) • traj.x k ω + traj.s k ω • traj.v k ω := by module
    rw [hcombo]
    exact hC hxk (traj.lmo_spec k ω).1 (sub_nonneg.2 hsk.2) hsk.1 (sub_add_cancel 1 (traj.s k ω))

/-- **Pointwise `(L₀, L₁)` Descent Inequality for RanSOM-B (`\label{lem:app:descent-b}`,
`eq:app:descent-b`)**:
over a compact convex set `C` of `N`-diameter `≤ D` with gradient bound `Gc` and effective
smoothness `L = L₀ + L₁ * Gc`, for `0 < η t < 1`,
`P[f(x_{t+1}) | ℱ t] ≤ᵐ f(x_t) - η_t G_C(x_t) + 2 κ D η_t ‖e_t‖ + ((2/(1 + η_t)) L D² / 2) η_t²`.
-/
theorem ransomb_descent_pointwise
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) :
    let L := L₀ + L₁ * Gc
    P[fun ω ↦ f (traj.x (t + 1) ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      f (traj.x t ω) - η t * frankWolfeGapGrad C f (traj.x t ω) +
        2 * κ * D * η t * ‖traj.m t ω - gradient f (traj.x t ω)‖ +
        ((2 / (1 + η t)) * L * D ^ 2 / 2) * η t ^ 2 := by
  intro L
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hL_nn : 0 ≤ L := add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg hGc_nn)
  have hH : ∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L := fun z hz ↦
    (hf.hessian_le z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hGc z hz) hf.L1_nonneg))
  have hK : 0 < 1 / η t - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hx_mem := ransomb_trajectory_feasibility_schedule hC_conv traj
  have hfx_int : Integrable (fun ω ↦ f (traj.x t ω)) P :=
    integrable_of_continuous_comp_ae_mem hC_comp hf.contDiff.continuous
      ((traj.x_adapted t).mono (ℱ.le t)) (hx_mem t)
  have hfx1_int : Integrable (fun ω ↦ f (traj.x (t + 1) ω)) P :=
    integrable_of_continuous_comp_ae_mem hC_comp hf.contDiff.continuous
      ((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1))) (hx_mem (t + 1))
  let Y₁ : Ω → ℝ := fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.v t ω - traj.x t ω)
  have hY₁_sm : StronglyMeasurable[ℱ t] Y₁ :=
    (((continuous_grad_two hf.contDiff).comp continuous_fst).inner
      (continuous_snd.sub continuous_fst)).comp_stronglyMeasurable
      ((traj.x_adapted t).prodMk (traj.v_adapted t))
  have hY₁_int : Integrable Y₁ P := by
    have hcont : Continuous (fun p : E × E ↦ inner ℝ (gradient f p.1) (p.2 - p.1)) :=
      ((continuous_grad_two hf.contDiff).comp continuous_fst).inner
        (continuous_snd.sub continuous_fst)
    have hae : ∀ᵐ ω ∂P, (traj.x t ω, traj.v t ω) ∈ C ×ˢ C := by
      filter_upwards [hx_mem t] with ω hx; exact ⟨hx, (traj.lmo_spec t ω).1⟩
    exact integrable_of_continuous_comp_ae_mem (hC_comp.prod hC_comp) hcont
      (((traj.x_adapted t).mono (ℱ.le t)).prodMk ((traj.v_adapted t).mono (ℱ.le t))) hae
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hs_beta_int : Integrable (fun s : ℝ ↦ s)
      (ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 1
  have hs2_beta_int : Integrable (fun s : ℝ ↦ s ^ 2)
      (ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) :=
    TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 2
  have hs2_int : Integrable (fun ω ↦ traj.s t ω ^ 2) P :=
    (traj.step_law t).integrable_comp hs2_beta_int
  obtain ⟨hsY₁_int, hsY₁_ce⟩ := condExp_mul_indep_comp_eq (traj.step_law t) hs_meas (ℱ t)
    (ℱ.le t) (traj.step_indep t) hY₁_sm hY₁_int measurable_id hs_beta_int
  have hs2_ce := condExp_indep_comp_eq_integral (traj.step_law t) hs_meas (ℱ t) (ℱ.le t)
    (traj.step_indep t) (measurable_id.pow_const 2) (φ := fun s : ℝ ↦ s ^ 2)
  have hae_pw : ∀ᵐ ω ∂P, f (traj.x (t + 1) ω) ≤
      (f (traj.x t ω) + Y₁ ω * traj.s t ω) + (L * D ^ 2 / 2) * traj.s t ω ^ 2 := by
    filter_upwards [hx_mem t, hx_mem (t + 1)] with ω hx0 hx1
    have hquad := quad_bound_of_hessian_bound_on_convex hN_zero hN hL_nn hC_conv hf.contDiff
      hH hx0 hx1
    have hdiff : traj.x (t + 1) ω - traj.x t ω = traj.s t ω • (traj.v t ω - traj.x t ω) := by
      rw [traj.x_step t ω, add_sub_cancel_left]
    rw [hdiff, inner_smul_right, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
    have hNd2 : N (traj.v t ω - traj.x t ω) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg N _) (hdiam _ (traj.lmo_spec t ω).1 _ hx0) 2
    have hq_le : L / 2 * (traj.s t ω ^ 2 * N (traj.v t ω - traj.x t ω) ^ 2) ≤
        (L * D ^ 2 / 2) * traj.s t ω ^ 2 :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hNd2 (sq_nonneg (traj.s t ω)))
        (div_nonneg hL_nn zero_le_two)).trans_eq (by ring)
    dsimp only [Y₁]; linarith
  have hmono := MeasureTheory.condExp_mono hfx1_int
    ((hfx_int.add hsY₁_int).add (hs2_int.const_mul (L * D ^ 2 / 2))) hae_pw (m := ℱ t)
  have hfx_sm : StronglyMeasurable[ℱ t] (fun ω ↦ f (traj.x t ω)) :=
    hf.contDiff.continuous.comp_stronglyMeasurable (traj.x_adapted t)
  have hfx_ce := MeasureTheory.condExp_of_stronglyMeasurable (ℱ.le t) hfx_sm hfx_int
  have hadd1 := MeasureTheory.condExp_add (hfx_int.add hsY₁_int)
    (hs2_int.const_mul (L * D ^ 2 / 2)) (ℱ t)
  have hadd2 := MeasureTheory.condExp_add hfx_int hsY₁_int (ℱ t)
  have hsmul := MeasureTheory.condExp_smul (μ := P) (L * D ^ 2 / 2)
    (fun ω ↦ traj.s t ω ^ 2) (ℱ t)
  have hs2_mean : ∫ s, s ^ 2 ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) =
      (2 / (1 + η t)) * η t ^ 2 := by
    have hdc := betaMeasure_one_descentConst_eq hη0 hη1
    rw [descentConst_def, div_eq_iff (sq_pos_of_pos hη0).ne'] at hdc; exact hdc
  filter_upwards [hmono, hadd1, hadd2, hsY₁_ce, hsmul, hs2_ce, hx_mem t] with
      ω hm ha1 ha2 hce1 hsm hs2 hx0
  simp only [Pi.add_apply, id_eq] at hm ha1 ha2 hce1
  have hsm' : P[fun ω' ↦ (L * D ^ 2 / 2) * traj.s t ω' ^ 2 | ℱ t] ω =
      (L * D ^ 2 / 2) * P[fun ω' ↦ traj.s t ω' ^ 2 | ℱ t] ω := hsm
  rw [ha1, ha2, hfx_ce, hce1, hsm', hs2, betaMeasure_one_first_moment hη0 hη1, hs2_mean] at hm
  have hlmo := (traj.lmo_spec t ω).inner_true_grad_sub_le_frankWolfeGapGrad
    hN_zero hN hdiam (f := f) hx0
  have hdual := hN.dualNorm_le (traj.m t ω - gradient f (traj.x t ω))
  have he_nn : 0 ≤ κ * D * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by positivity
  have hY₁_le : Y₁ ω ≤ -frankWolfeGapGrad C f (traj.x t ω) +
      2 * κ * D * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by
    have h1 : dualNorm N (traj.m t ω - gradient f (traj.x t ω)) * D ≤
        κ * D * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by nlinarith
    dsimp only [Y₁]; linarith
  have hY₁_mul := mul_le_mul_of_nonneg_left hY₁_le hη0.le
  linarith

/-- **Pointwise RanSOM-B Descent Corollary with `C_s ≤ 2`**:
replaces `2 / (1 + η t)` by `2`, yielding `L * D ^ 2 * η t ^ 2`. -/
theorem ransomb_descent_pointwise_le_two
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) :
    let L := L₀ + L₁ * Gc
    P[fun ω ↦ f (traj.x (t + 1) ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      f (traj.x t ω) - η t * frankWolfeGapGrad C f (traj.x t ω) +
        2 * κ * D * η t * ‖traj.m t ω - gradient f (traj.x t ω)‖ +
        L * D ^ 2 * η t ^ 2 := by
  intro L
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hL_nn : 0 ≤ L := add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg hGc_nn)
  have hcs : (2 : ℝ) / (1 + η t) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hquad : ((2 / (1 + η t)) * L * D ^ 2 / 2) * η t ^ 2 ≤ L * D ^ 2 * η t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcs (by positivity : 0 ≤ L * D ^ 2 / 2 * η t ^ 2); linarith
  filter_upwards [ransomb_descent_pointwise hC_comp hC_conv hN_zero hN hdiam traj hf hGc
    t hη0 hη1] with ω hω
  exact hω.trans (by linarith)

/-- **Total-Expectation Pointwise `(L₀, L₁)` Descent Inequality for RanSOM-B**. -/
theorem ransomb_descent_pointwise_expectation
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1)
    (he_int : Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) :
    let L := L₀ + L₁ * Gc
    ∫ ω, f (traj.x (t + 1) ω) ∂P - ∫ ω, f (traj.x t ω) ∂P ≤
      -η t * ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P +
        2 * κ * D * η t * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        ((2 / (1 + η t)) * L * D ^ 2 / 2) * η t ^ 2 := by
  intro L
  have hx_mem := ransomb_trajectory_feasibility_schedule hC_conv traj
  have hfx_int : Integrable (fun ω ↦ f (traj.x t ω)) P :=
    integrable_of_continuous_comp_ae_mem hC_comp hf.contDiff.continuous
      ((traj.x_adapted t).mono (ℱ.le t)) (hx_mem t)
  have hgap_int : Integrable (fun ω ↦ frankWolfeGapGrad C f (traj.x t ω)) P :=
    integrable_of_continuous_comp_ae_mem hC_comp (continuous_frankWolfeGapGrad hC_comp hf.contDiff)
      ((traj.x_adapted t).mono (ℱ.le t)) (hx_mem t)
  exact expectation_sub_le_of_condExp (ℱ.le t) (η t) (2 * κ * D * η t)
    (((2 / (1 + η t)) * L * D ^ 2 / 2) * η t ^ 2) hfx_int hgap_int he_int
    (ransomb_descent_pointwise hC_comp hC_conv hN_zero hN hdiam traj hf hGc t hη0 hη1)

/-- **Total-Expectation Pointwise RanSOM-B Descent Corollary with `C_s ≤ 2`**. -/
theorem ransomb_descent_pointwise_expectation_le_two
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1)
    (he_int : Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) :
    let L := L₀ + L₁ * Gc
    ∫ ω, f (traj.x (t + 1) ω) ∂P - ∫ ω, f (traj.x t ω) ∂P ≤
      -η t * ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P +
        2 * κ * D * η t * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        L * D ^ 2 * η t ^ 2 := by
  intro L
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hL_nn : 0 ≤ L := add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg hGc_nn)
  have hcs : (2 : ℝ) / (1 + η t) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hquad : ((2 / (1 + η t)) * L * D ^ 2 / 2) * η t ^ 2 ≤ L * D ^ 2 * η t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcs (by positivity : 0 ≤ L * D ^ 2 / 2 * η t ^ 2); linarith
  exact (ransomb_descent_pointwise_expectation hC_comp hC_conv hN_zero hN hdiam traj hf hGc t
    hη0 hη1 he_int).trans (by linarith)

end ConstrainedDescent

end Papers.arxiv_2602_06824
