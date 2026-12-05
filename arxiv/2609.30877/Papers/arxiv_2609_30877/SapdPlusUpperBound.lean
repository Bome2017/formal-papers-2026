module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_30877.SapdInnerLyapunov

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# SAPD+ Outer Potential Descent and Moreau-Envelope Upper Bound

Formalizes the outer-stage expected potential descent and `O(κ * L * G * σ^2 * ε^(-4))`
Moreau-envelope stationarity upper bound for `sapdPlusAlg` over `InClassM L μ G` from Qihao Zhou,
"Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization"
(`arXiv:2609.30877v1`): trajectory decoupling (`TauCeti.measurePreserving_piSplitAt`) zeros
martingale inner products and bounds variances by `σ ^ 2`, while telescoping the proximal-point
potential yields `(1 / (K + 1)) * ∑_{k=0}^K 𝔼[‖∇Φ_{1/(2L)}(x^k)‖^2] ≤ ε^2`.

## Main declarations
* `Papers.arxiv_2609_30877.sapdPlusAlg_expectedEnvGradNorm_le`
* `Papers.arxiv_2609_30877.worstCaseEnvComplexity_inClassM_le` (`\label{eq:sapd-upper}`,
  `\label{thm:sapd-tight}` upper bound)
-/
@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877
/-! ### 1. Trajectory Independence, Uniform Selection, and Causal Martingale Lemmas -/
section CausalExpectation

private lemma runTraj_sapdPlusAlg_fst_eq {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (hY : IsBoundedBox P.Y) (L μ G σ' ε : ℝ)
    (J₁ J₂ : (sapdPlusAlg (dx := dx) (dy := dy) N hY L μ G σ' ε).Ω₀)
    (ξ : Fin N → O.Ξ) :
    runTraj O (sapdPlusAlg N hY L μ G σ' ε) (J₁, ξ) =
      runTraj O (sapdPlusAlg N hY L μ G σ' ε) (J₂, ξ) := by
  let A := sapdPlusAlg (dx := dx) (dy := dy) N hY L μ G σ' ε
  suffices hall : ∀ (m : ℕ) (hm : m < N),
      runTraj O A (J₁, ξ) ⟨m, hm⟩ = runTraj O A (J₂, ξ) ⟨m, hm⟩ from funext fun t ↦ hall t.1 t.2
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hpref : (fun s : Fin m ↦ runTraj O A (J₁, ξ) ⟨s.1, s.2.trans hm⟩) =
        fun s : Fin m ↦ runTraj O A (J₂, ξ) ⟨s.1, s.2.trans hm⟩ :=
      funext fun s ↦ ih s.1 s.2 (s.2.trans hm)
    rw [runTraj_apply, runTraj_apply, trajQueryX_def, trajQueryX_def,
      trajQueryY_def, trajQueryY_def, hpref]; rfl

private lemma integral_fintype_uniformOfFinset {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : ι → ℝ) :
    (∫ i : ι, f i ∂(Measure.uniformOfFinset (Finset.univ : Finset ι))) =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, f i := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset ι)) :=
    ⟨by simp [Measure.uniformOfFinset_apply,
      ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩
  have hreal : ∀ i : ι,
      (Measure.uniformOfFinset (Finset.univ : Finset ι)).real {i} = (Fintype.card ι : ℝ)⁻¹ :=
    fun i ↦ by
      simp [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Measure.real]
  rw [integral_fintype]; · simp [hreal, smul_eq_mul, ← Finset.mul_sum, one_div]
  · exact Integrable.of_finite

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, f ω ∂μ
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  have h2 : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const (m ^ 2)
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by funext ω; ring
  rw [hexp, integral_add h1 h2, integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  dsimp only [m] at hnonneg; nlinarith

private lemma integrable_finset_sum_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    change Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) μ at h1
    simp_rw [Finset.sum_insert ha]; exact h1

private lemma integral_finset_sum_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd := integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    change (∫ ω, f a ω + ∑ i ∈ s, f i ω ∂μ) = _ at hadd
    simp_rw [Finset.sum_insert ha]; rw [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_grad_on_closed {dx dy dz : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hdom : IsAdmissibleDomain Y)
    {g : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dz)}
    (hg : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦ g p.1 p.2)
      (Set.univ ×ˢ Y))
    {α : Type*} [MeasurableSpace α] {x : α → EuclideanSpace ℝ (Fin dx)}
    {y : α → EuclideanSpace ℝ (Fin dy)}
    (hx : Measurable x) (hy : Measurable y) (hy_mem : ∀ a, y a ∈ Y) :
    Measurable (fun a ↦ g (x a) (y a)) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) := Set.univ ×ˢ Y
  have hS : MeasurableSet S := (isClosed_univ.prod hdom.isClosed).measurableSet
  have hm : Measurable (S.piecewise (fun p ↦ g p.1 p.2) (fun _ ↦ 0)) :=
    hg.measurable_piecewise continuousOn_const hS
  have heq : (fun a ↦ g (x a) (y a)) =
      (S.piecewise (fun p ↦ g p.1 p.2) (fun _ ↦ 0)) ∘ fun a ↦ (x a, y a) := by
    funext a; simp [S, Set.piecewise, hy_mem a]
  rw [heq]; exact hm.comp (hx.prodMk hy)

private lemma piSplitAt_symm_eq_of_lt {N : ℕ} {Ξ : Type*} (s : Fin N)
    (ξ_s : Ξ) (ξRest : {j : Fin N // j ≠ s} → Ξ) {j : Fin N} (hj : j < s) :
    (Equiv.piSplitAt s (fun _ : Fin N ↦ Ξ)).symm (ξ_s, ξRest) j = ξRest ⟨j, ne_of_lt hj⟩ := by
  simp [Equiv.piSplitAt, ne_of_lt hj]

private lemma measurable_piSplitAt {N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (s : Fin N) :
    Measurable (Equiv.piSplitAt s (fun _ : Fin N ↦ Ξ)) ∧
      Measurable (Equiv.piSplitAt s (fun _ : Fin N ↦ Ξ)).symm := by
  refine ⟨(measurable_pi_apply s).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1),
    measurable_pi_iff.mpr fun j ↦ ?_⟩
  by_cases hj : j = s
  · subst hj; simpa [Equiv.piSplitAt] using measurable_fst
  · have heq : (fun p : Ξ × ({i : Fin N // i ≠ s} → Ξ) ↦
        (Equiv.piSplitAt s (fun _ : Fin N ↦ Ξ)).symm p j) = fun p ↦ p.2 ⟨j, hj⟩ := by
      funext p; simp [Equiv.piSplitAt, hj]
    rw [heq]; exact (measurable_pi_apply (⟨j, hj⟩ : {i : Fin N // i ≠ s})).comp measurable_snd

private lemma pi_causal_var_and_inner_zero {dx dy dz N : ℕ}
    {Ξ : Type} [MeasurableSpace Ξ] {μΞ : Measure Ξ} [IsProbabilityMeasure μΞ]
    {Y : Set (EuclideanSpace ℝ (Fin dy))} (s : Fin N)
    {res : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → Ξ → EuclideanSpace ℝ (Fin dz)}
    {x_q : (Fin N → Ξ) → EuclideanSpace ℝ (Fin dx)}
    {y_q : (Fin N → Ξ) → EuclideanSpace ℝ (Fin dy)}
    {v : (Fin N → Ξ) → EuclideanSpace ℝ (Fin dz)}
    (hres_m : Measurable (fun ξ ↦ res (x_q ξ) (y_q ξ) (ξ s)))
    (hvm : Measurable v) (hy_mem : ∀ ξ, y_q ξ ∈ Y)
    (hx_lt : ∀ ξ₁ ξ₂, (∀ j : Fin N, j < s → ξ₁ j = ξ₂ j) → x_q ξ₁ = x_q ξ₂)
    (hy_lt : ∀ ξ₁ ξ₂, (∀ j : Fin N, j < s → ξ₁ j = ξ₂ j) → y_q ξ₁ = y_q ξ₂)
    (hv_lt : ∀ ξ₁ ξ₂, (∀ j : Fin N, j < s → ξ₁ j = ξ₂ j) → v ξ₁ = v ξ₂)
    (hv_int : Integrable (fun ξ ↦ ‖v ξ‖ ^ 2) (Measure.pi fun _ : Fin N ↦ μΞ)) {σ : ℝ}
    (hres_int : ∀ x, ∀ y ∈ Y, Integrable (fun ξ_s ↦ res x y ξ_s) μΞ)
    (hres_zero : ∀ x, ∀ y ∈ Y, (∫ ξ_s, res x y ξ_s ∂μΞ) = 0)
    (hres_var : ∀ x, ∀ y ∈ Y,
      Integrable (fun ξ_s ↦ ‖res x y ξ_s‖ ^ 2) μΞ ∧ (∫ ξ_s, ‖res x y ξ_s‖ ^ 2 ∂μΞ) ≤ σ ^ 2) :
    let μΞN : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ μΞ
    let δ := fun ξ ↦ res (x_q ξ) (y_q ξ) (ξ s)
    Integrable (fun ξ ↦ ‖δ ξ‖ ^ 2) μΞN ∧ (∫ ξ, ‖δ ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 ∧
      Integrable (fun ξ ↦ ⟪δ ξ, v ξ⟫_ℝ) μΞN ∧ (∫ ξ, ⟪δ ξ, v ξ⟫_ℝ ∂μΞN) = 0 := by
  intro μΞN δ
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure μΞ
  let ξ₀ : Ξ := Classical.arbitrary Ξ
  let e := Equiv.piSplitAt s (fun _ : Fin N ↦ Ξ)
  let μRest : Measure ({j : Fin N // j ≠ s} → Ξ) := Measure.pi fun _ ↦ μΞ
  obtain ⟨he_m, he_symm_m⟩ := measurable_piSplitAt (Ξ := Ξ) s
  have hmp : MeasurePreserving e μΞN (μΞ.prod μRest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ μΞ) s
  have hnorm_m : Measurable (fun ξ ↦ ‖δ ξ‖ ^ 2) := hres_m.norm.pow_const 2
  have hm1 : Measurable (fun p : Ξ × ({j : Fin N // j ≠ s} → Ξ) ↦
      ENNReal.ofReal (‖δ (e.symm p)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hnorm_m.comp he_symm_m)
  have hslice_eq : ∀ (ξRest : {j : Fin N // j ≠ s} → Ξ) (ξ_s : Ξ),
      let ξ_base := e.symm (ξ₀, ξRest)
      v (e.symm (ξ_s, ξRest)) = v ξ_base ∧
      δ (e.symm (ξ_s, ξRest)) = res (x_q ξ_base) (y_q ξ_base) ξ_s := by
    intro ξRest ξ_s ξ_base
    have hlt : ∀ j : Fin N, j < s → e.symm (ξ_s, ξRest) j = ξ_base j := fun j hj ↦ by
      dsimp only [ξ_base]
      rw [piSplitAt_symm_eq_of_lt s ξ_s ξRest hj, piSplitAt_symm_eq_of_lt s ξ₀ ξRest hj]
    have hs_at : e.symm (ξ_s, ξRest) s = ξ_s := by simp [e, Equiv.piSplitAt]
    refine ⟨hv_lt _ _ hlt, ?_⟩
    simp only [δ, hx_lt _ _ hlt, hy_lt _ _ hlt, hs_at]
  have hlint_lt : ∫⁻ ξ, ENNReal.ofReal (‖δ ξ‖ ^ 2) ∂μΞN ≤ ENNReal.ofReal (σ ^ 2) := by
    have hcomp_eq : (fun ξ ↦ ENNReal.ofReal (‖δ ξ‖ ^ 2)) =
        fun ξ ↦ ENNReal.ofReal (‖δ (e.symm (e ξ))‖ ^ 2) := by funext ξ; simp
    rw [hcomp_eq, ← lintegral_map hm1 he_m, hmp.map_eq, lintegral_prod_symm _ hm1.aemeasurable]
    calc ∫⁻ ξRest, ∫⁻ ξ_s, ENNReal.ofReal (‖δ (e.symm (ξ_s, ξRest))‖ ^ 2) ∂μΞ ∂μRest
        ≤ ∫⁻ _, ENNReal.ofReal (σ ^ 2) ∂μRest := by
          refine lintegral_mono fun ξRest ↦ ?_
          let ξ_base := e.symm (ξ₀, ξRest)
          have hfun : (fun ξ_s ↦ ENNReal.ofReal (‖δ (e.symm (ξ_s, ξRest))‖ ^ 2)) =
              fun ξ_s ↦ ENNReal.ofReal (‖res (x_q ξ_base) (y_q ξ_base) ξ_s‖ ^ 2) := by
            funext ξ_s; rw [(hslice_eq ξRest ξ_s).2]
          rw [hfun]
          obtain ⟨hint1, hvar1⟩ := hres_var _ _ (hy_mem ξ_base)
          rw [← ofReal_integral_eq_lintegral_ofReal hint1
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hvar1
      _ = ENNReal.ofReal (σ ^ 2) := by simp
  have hnorm_int : Integrable (fun ξ ↦ ‖δ ξ‖ ^ 2) μΞN := by
    refine ⟨hnorm_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lt_of_le_of_lt hlint_lt ENNReal.ofReal_lt_top
  have hvar_le : (∫ ξ, ‖δ ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg σ),
      ofReal_integral_eq_lintegral_ofReal hnorm_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_lt
  have hinner_m : Measurable (fun ξ ↦ ⟪δ ξ, v ξ⟫_ℝ) :=
    continuous_inner.measurable.comp (hres_m.prodMk hvm)
  have hm2 : Measurable (fun p : Ξ × ({j : Fin N // j ≠ s} → Ξ) ↦ ⟪δ (e.symm p), v (e.symm p)⟫_ℝ) :=
    hinner_m.comp he_symm_m
  have hinner_int : Integrable (fun ξ ↦ ⟪δ ξ, v ξ⟫_ℝ) μΞN := by
    refine ((hnorm_int.add hv_int).const_mul (1 / 2)).mono' hinner_m.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    have hcs : |⟪δ ξ, v ξ⟫_ℝ| ≤ ‖δ ξ‖ * ‖v ξ‖ := abs_real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖δ ξ‖ - ‖v ξ‖)]
  have hcomp_eq : (fun ξ ↦ ⟪δ ξ, v ξ⟫_ℝ) =
      fun ξ ↦ ⟪δ (e.symm (e ξ)), v (e.symm (e ξ))⟫_ℝ := by funext ξ; simp
  have hinner_comp_int : Integrable (fun p : Ξ × ({j : Fin N // j ≠ s} → Ξ) ↦
      ⟪δ (e.symm p), v (e.symm p)⟫_ℝ) (μΞ.prod μRest) := by
    rw [← hmp.map_eq, integrable_map_measure hm2.aestronglyMeasurable he_m.aemeasurable]
    change Integrable (fun ξ ↦ ⟪δ (e.symm (e ξ)), v (e.symm (e ξ))⟫_ℝ) μΞN
    rwa [← hcomp_eq]
  have hinner_zero : (∫ ξ, ⟪δ ξ, v ξ⟫_ℝ ∂μΞN) = 0 := by
    rw [hcomp_eq, ← integral_map he_m.aemeasurable hm2.aestronglyMeasurable,
      hmp.map_eq, integral_prod_symm _ hinner_comp_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξRest ↦ ?_)
    simp only [Pi.zero_apply]
    let ξ_base := e.symm (ξ₀, ξRest)
    let v₀ := v ξ_base
    have hfun : (fun ξ_s ↦ ⟪δ (e.symm (ξ_s, ξRest)), v (e.symm (ξ_s, ξRest))⟫_ℝ) =
        fun ξ_s ↦ innerSL ℝ v₀ (res (x_q ξ_base) (y_q ξ_base) ξ_s) := by
      funext ξ_s
      rw [(hslice_eq ξRest ξ_s).1, (hslice_eq ξRest ξ_s).2,
        innerSL_apply_apply, real_inner_comm]
    rw [hfun, ContinuousLinearMap.integral_comp_comm (innerSL ℝ v₀)
      (hres_int _ _ (hy_mem ξ_base)), hres_zero _ _ (hy_mem ξ_base), map_zero]
  exact ⟨hnorm_int, hvar_le, hinner_int, hinner_zero⟩

end CausalExpectation

/-! ### 2. Outer Proximal-Point Potential Descent and Telescoping -/

section OuterDescent

private lemma sapdRunState_eq_of_steps_eq {dx dy N : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (lE uE : Fin dy → EReal)
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    {a b : ℕ} (hab : a = b) (hb : b ≤ N) :
    sapdRunState K N_in L τ_x τ_y θ lE uE a (fun i : Fin a ↦ hist ⟨i.1, by omega⟩) =
      sapdRunState K N_in L τ_x τ_y θ lE uE b (fun i : Fin b ↦ hist ⟨i.1, by omega⟩) := by
  subst hab; rfl

private def sapdStageState {dx dy N : ℕ} (K M : ℕ) (L τ_x τ_y : ℝ)
    (lE uE : Fin dy → EReal)
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (k : ℕ) (hk : k * (1 + 2 * (M + 1)) ≤ N) : SapdState dx dy :=
  sapdRunState K (M + 1) L τ_x τ_y 1 lE uE (k * (1 + 2 * (M + 1)))
    (fun i : Fin (k * (1 + 2 * (M + 1))) ↦ hist ⟨i.1, by omega⟩)

private lemma sapdStageState_spec {dx dy N : ℕ} (K M : ℕ) (L τ_x τ_y : ℝ)
    (lE uE : Fin dy → EReal)
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hN : (K + 1) * (1 + 2 * (M + 1)) ≤ N) :
    ∀ k (hk : k ≤ K + 1),
      have hsk : k * (1 + 2 * (M + 1)) ≤ N := (Nat.mul_le_mul_right _ hk).trans hN
      let st := sapdStageState K M L τ_x τ_y lE uE hist k hsk
      st.outerIdx = k ∧ st.innerIdx = 0 ∧ st.phase = 0 ∧
      st.outerHist k = st.xOuter ∧
      ∀ j (hj : j ≤ k), st.outerHist j =
        (sapdStageState K M L τ_x τ_y lE uE hist j
          ((Nat.mul_le_mul_right _ (hj.trans hk)).trans hN)).xOuter := by
  intro k hk hsk st; induction k with
  | zero =>
    have h0 : st = sapdInitState dx dy := by
      dsimp only [st, sapdStageState]
      rw [sapdRunState_eq_of_steps_eq K (M + 1) L τ_x τ_y 1 lE uE hist
        (Nat.zero_mul (1 + 2 * (M + 1))) (Nat.zero_le _)]; rfl
    refine ⟨by rw [h0]; rfl, by rw [h0]; rfl, by rw [h0]; rfl, by rw [h0]; rfl, fun j hj ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj; change st.outerHist 0 = st.xOuter; rw [h0]; rfl
  | succ m ih =>
    have hm : m ≤ K := Nat.lt_succ_iff.mp hk
    obtain ⟨ho, hi, hp, hoh, hall⟩ := ih (Nat.le_of_succ_le hk)
    have hs1 : m * (1 + 2 * (M + 1)) + (1 + 2 * (M + 1)) ≤ N := by
      have : (m + 1) * (1 + 2 * (M + 1)) = m * (1 + 2 * (M + 1)) + (1 + 2 * (M + 1)) := by ring
      omega
    have hu := sapdRunState_stage_unroll K M L τ_x τ_y lE uE hist hm hs1 ⟨ho, hi, hp⟩
    have hst_eq : st = sapdRunState K (M + 1) L τ_x τ_y 1 lE uE
        (m * (1 + 2 * (M + 1)) + (1 + 2 * (M + 1)))
        (fun i : Fin (m * (1 + 2 * (M + 1)) + (1 + 2 * (M + 1))) ↦ hist ⟨i.1, by omega⟩) :=
      sapdRunState_eq_of_steps_eq K (M + 1) L τ_x τ_y 1 lE uE hist (by ring) hs1
    rw [hst_eq]
    refine ⟨hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.2.2.1, fun j hj ↦ ?_⟩
    rcases Nat.of_le_succ hj with hle | rfl
    · rw [hu.2.2.2.2.2.2.2 j hle]; exact hall j hle
    · rw [hu.2.2.2.2.2.2.1, ← hst_eq]

private lemma norm_add_sq_le_two_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_le_two_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [sub_eq_add_neg]; simpa using norm_add_sq_le_two_mul u (-v)

private def sapdStageX {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (K M : ℕ) (L τ_x τ_y : ℝ) (lE uE : Fin dy → EReal)
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) (ω₀ : A.Ω₀)
    (hN : N = (K + 1) * (1 + 2 * (M + 1))) (k : ℕ) (ξ : Fin N → O.Ξ) :
    EuclideanSpace ℝ (Fin dx) :=
  if hk : k ≤ K + 1 then
    (sapdRunState K (M + 1) L τ_x τ_y 1 lE uE (k * (1 + 2 * (M + 1)))
      (fun i ↦ runTraj O A (ω₀, ξ)
        ⟨i.1, lt_of_lt_of_le i.2
          ((Nat.mul_le_mul_right _ hk).trans (le_of_eq hN.symm))⟩)).xOuter
  else 0

private lemma zero_sub_dualMaximizer_proxPhi_sq_le {dx dy : ℕ} {P : MinimaxProblem dx dy}
    {L μ G : ℝ} (hP : InClassM L μ G P) :
    (μ / 2) * ‖(0 : EuclideanSpace ℝ (Fin dy)) -
      dualMaximizer P.f P.Y (proxPhi P L 0)‖ ^ 2 ≤ 4 * G := by
  have hF : InClassF L μ G P := hP.inClassF
  rcases hP with ⟨hμ, hμL, hdom, hsmooth, hconc, _, _, hbdd_x, hpd⟩
  have hL : 0 < L := hμ.trans_le hμL
  let phiInf : ℝ := sInf (Set.range (primalFun P.f P.Y))
  have hbdd_phi : BddBelow (Set.range (primalFun P.f P.Y)) := hF.2.2.2.2.2.1
  have hgap0 : primalFun P.f P.Y 0 - phiInf ≤ G := hF.2.2.2.2.2.2
  set xs0 := proxPhi P L 0
  set ys0 := dualMaximizer P.f P.Y xs0
  set yStar0 := dualMaximizer P.f P.Y 0
  have hinf_xs0 : phiInf ≤ primalFun P.f P.Y xs0 := csInf_le hbdd_phi ⟨xs0, rfl⟩
  have hyStar0_le : (μ / 2) * ‖0 - yStar0‖ ^ 2 ≤ G := by
    have hconc0 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hconc.2 0) (isMaxOn_dualMaximizer hdom hsmooth hconc 0)
      (dualMaximizer_mem hdom hsmooth hconc 0) hdom.zero_mem
    rw [← primalFun_eq_eval_dualMaximizer hdom hsmooth hconc 0] at hconc0
    have hinf0 : sInf (Set.range fun x ↦ P.f x 0) ≤ P.f 0 0 :=
      csInf_le (hbdd_x 0 hdom.zero_mem) ⟨0, rfl⟩
    rw [pdGap_def, ← primalFun_def] at hpd; dsimp only [yStar0]; linarith only [hconc0, hinf0, hpd]
  have hys0_diff : (μ / 2) * ‖yStar0 - ys0‖ ^ 2 ≤ G := by
    have hp0 := primalFun_sub_prox_ge hL hdom hsmooth hconc 0
    have hnn : 0 ≤ (3 * L / 2) * ‖0 - xs0‖ ^ 2 := by positivity
    dsimp only [yStar0, ys0, xs0] at hp0 hnn hinf_xs0 ⊢; linarith only [hp0, hnn, hinf_xs0, hgap0]
  have htri : ‖(0 : EuclideanSpace ℝ (Fin dy)) - ys0‖ ^ 2 ≤
      2 * ‖0 - yStar0‖ ^ 2 + 2 * ‖yStar0 - ys0‖ ^ 2 := by
    rw [show (0 : EuclideanSpace ℝ (Fin dy)) - ys0 = (0 - yStar0) + (yStar0 - ys0) by abel]
    exact norm_add_sq_le_two_mul _ _
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ μ / 2)
  linarith only [hmul, hyStar0_le, hys0_diff]

private lemma dualMaximizer_proxPhi_diff_sq_le {dx dy : ℕ} {P : MinimaxProblem dx dy}
    {L μ : ℝ} (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x_prev x0 : EuclideanSpace ℝ (Fin dx)) :
    (μ / 2) * ‖dualMaximizer P.f P.Y (proxPhi P L x0) -
        dualMaximizer P.f P.Y (proxPhi P L x_prev)‖ ^ 2 ≤
      (moreauEnvPhi P L x0 - moreauEnvPhi P L x_prev) +
        50 * L * ‖x_prev - proxPhi P L x_prev‖ ^ 2 +
        48 * L * ‖x0 - proxPhi P L x_prev‖ ^ 2 := by
  set zp := proxPhi P L x_prev
  set z0 := proxPhi P L x0
  have hd := dualMaximizer_proxPhi_dist_sq_le hL hdom hsmooth hconc x_prev z0
  have hl := proxPhi_dist_sq_le hL hdom hsmooth hconc x_prev x0
  have hx0_xp : ‖x0 - x_prev‖ ^ 2 ≤ 2 * ‖x0 - zp‖ ^ 2 + 2 * ‖x_prev - zp‖ ^ 2 := by
    rw [show x0 - x_prev = (x0 - zp) - (x_prev - zp) by abel]; exact norm_sub_sq_le_two_mul _ _
  have hz0_zp : ‖z0 - zp‖ ^ 2 ≤ 32 * ‖x0 - zp‖ ^ 2 + 32 * ‖x_prev - zp‖ ^ 2 := by
    dsimp only [z0, zp] at hl ⊢; linarith only [hl, hx0_xp]
  have heq0 := moreauEnvPhi_eq hL hdom hsmooth hconc x0
  have heqp := moreauEnvPhi_eq hL hdom hsmooth hconc x_prev
  have hnn0 : 0 ≤ L * ‖x0 - z0‖ ^ 2 := by positivity
  have hL_mul := mul_le_mul_of_nonneg_left hz0_zp (by positivity : 0 ≤ 3 * L / 2)
  dsimp only [z0, zp] at hd heq0 heqp hnn0; linarith only [hd, heq0, heqp, hnn0, hL_mul]

private lemma sapd_inner_x_step_sq_le {dx dy : ℕ} {P : MinimaxProblem dx dy}
    {L μ τ_x RY : ℝ} (hL : 0 < L) (htx_pos : 0 < τ_x)
    (hdom : IsAdmissibleDomain P.Y) (hsmooth : IsJointlySmoothOn P.f P.Y L)
    (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (hY_diff_le : ∀ y₁ ∈ P.Y, ∀ y₂ ∈ P.Y, ‖y₁ - y₂‖ ≤ 2 * RY)
    (xk xr gm1 : EuclideanSpace ℝ (Fin dx)) {yr1 : EuclideanSpace ℝ (Fin dy)} (hyr1 : yr1 ∈ P.Y) :
    let xs := proxPhi P L xk
    let c := 1 / (1 + 2 * L * τ_x)
    let x_next := c • (xr - τ_x • gm1 + (2 * L * τ_x) • xk)
    let dx_err := gm1 - gradX P.f xr yr1
    ‖x_next - xs‖ ^ 2 ≤
      4 * c ^ 2 * (‖xr - xs‖ ^ 2 +
        τ_x ^ 2 * (3 * ‖dx_err‖ ^ 2 + 3 * L ^ 2 * ‖xr - xs‖ ^ 2 + 3 * L ^ 2 * (2 * RY) ^ 2) +
        (2 * L * τ_x) ^ 2 * ‖xk - xs‖ ^ 2) := by
  intro xs c x_next dx_err
  let ys := dualMaximizer P.f P.Y xs
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdecomp : x_next - xs = c • ((xr - xs) - τ_x • gm1 + (2 * L * τ_x) • (xk - xs)) := by
    have h1 : (1 / (1 + 2 * L * τ_x)) • ((1 + 2 * L * τ_x) • xs) = xs := by
      rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
    calc x_next - xs
        = (1 / (1 + 2 * L * τ_x)) • (xr - τ_x • gm1 + (2 * L * τ_x) • xk) -
            (1 / (1 + 2 * L * τ_x)) • ((1 + 2 * L * τ_x) • xs) := by rw [h1]
      _ = _ := by dsimp only [c]; rw [← smul_sub]; congr 1; module
  have hg_split : gm1 = dx_err + (gradX P.f xr yr1 - gradX P.f xs ys) + gradX P.f xs ys := by
    dsimp [dx_err]; module
  have hstat := gradX_proxSubObj_saddle_eq_zero hL hdom hsmooth hconc xk
  have hgrad_eq : gradX P.f xs ys = (2 * L) • (xk - xs) := by
    have : xs - xk = -(xk - xs) := by abel
    rw [this, smul_neg] at hstat; exact eq_of_sub_eq_zero hstat
  have hsimp_vec : (xr - xs) - τ_x • gm1 + (2 * L * τ_x) • (xk - xs) =
      (xr - xs) - τ_x • (dx_err + (gradX P.f xr yr1 - gradX P.f xs ys)) := by
    rw [hg_split, hgrad_eq]; module
  have hlip_g : ‖gradX P.f xr yr1 - gradX P.f xs ys‖ ≤ L * (‖xr - xs‖ + 2 * RY) := by
    have hj := hsmooth.2.2 xr xs yr1 hyr1 ys (dualMaximizer_mem hdom hsmooth hconc _)
    have h1 : ‖gradX P.f xr yr1 - gradX P.f xs ys‖ ^ 2 ≤
        ‖WithLp.toLp 2 (gradX P.f xr yr1 - gradX P.f xs ys,
          gradY P.f xr yr1 - gradY P.f xs ys)‖ ^ 2 := by
      rw [norm_toLp_prod_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 : ‖WithLp.toLp 2 (xr - xs, yr1 - ys)‖ ≤ ‖xr - xs‖ + ‖yr1 - ys‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_toLp_prod_sq]; nlinarith [norm_nonneg (xr - xs), norm_nonneg (yr1 - ys)]
    have h3 := (le_of_sq_le_sq h1 (norm_nonneg _)).trans
      (hj.trans (mul_le_mul_of_nonneg_left h2 hL.le))
    have hy := hY_diff_le yr1 hyr1 ys (dualMaximizer_mem hdom hsmooth hconc xs)
    nlinarith
  rw [hdecomp, hsimp_vec, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have hns1 := norm_sub_sq_le_two_mul (xr - xs)
    (τ_x • (dx_err + (gradX P.f xr yr1 - gradX P.f xs ys)))
  rw [norm_smul, Real.norm_of_nonneg htx_pos.le, mul_pow] at hns1
  have hns2 := norm_add_sq_le_two_mul dx_err (gradX P.f xr yr1 - gradX P.f xs ys)
  have hgl_sq : ‖gradX P.f xr yr1 - gradX P.f xs ys‖ ^ 2 ≤
      2 * L ^ 2 * ‖xr - xs‖ ^ 2 + 2 * L ^ 2 * (2 * RY) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip_g 2
    nlinarith [sq_nonneg (‖xr - xs‖ - 2 * RY)]
  have hstep1 := mul_le_mul_of_nonneg_left hns2 (sq_nonneg τ_x)
  have hstep2 := mul_le_mul_of_nonneg_left hgl_sq (sq_nonneg τ_x)
  have hstep3 : ‖xr - xs - τ_x • (dx_err + (gradX P.f xr yr1 - gradX P.f xs ys))‖ ^ 2 ≤
      4 * (‖xr - xs‖ ^ 2 +
        τ_x ^ 2 * (3 * ‖dx_err‖ ^ 2 + 3 * L ^ 2 * ‖xr - xs‖ ^ 2 + 3 * L ^ 2 * (2 * RY) ^ 2) +
        (2 * L * τ_x) ^ 2 * ‖xk - xs‖ ^ 2) := by
    linarith [(by positivity : 0 ≤ τ_x ^ 2 * ‖dx_err‖ ^ 2),
      (by positivity : 0 ≤ τ_x ^ 2 * (L ^ 2 * ‖xr - xs‖ ^ 2)),
      (by positivity : 0 ≤ τ_x ^ 2 * (L ^ 2 * (2 * RY) ^ 2)),
      sq_nonneg ‖xr - xs‖, (by positivity : 0 ≤ (2 * L * τ_x) ^ 2 * ‖xk - xs‖ ^ 2)]
  exact (mul_le_mul_of_nonneg_left hstep3 (sq_nonneg c)).trans (by linarith)

private lemma sapd_rem_expectation_bound {L σ ε τ_x τ_y mR sx sy : ℝ}
    (hL : 0 < L) (hmR : 0 < mR) (htx_pos : 0 < τ_x) (hty_pos : 0 < τ_y)
    (htx_bd : τ_x * σ ^ 2 ≤ ε ^ 2 / (65536 * L)) (hty_bd : τ_y * σ ^ 2 ≤ ε ^ 2 / (1048576 * L))
    (hsx : sx ≤ mR * σ ^ 2) (hsy : sy ≤ mR * σ ^ 2) :
    4 * ((1 / mR) * (τ_x * sx + 58 * τ_y * sy)) ≤ ε ^ 2 / (2048 * L) := by
  have hmR_ne : mR ≠ 0 := hmR.ne'
  have h1 : 4 * ((1 / mR) * (τ_x * (mR * σ ^ 2) + 58 * τ_y * (mR * σ ^ 2))) =
      4 * (τ_x * σ ^ 2 + 58 * (τ_y * σ ^ 2)) := by field_simp
  have h3 : 4 * ((1 / mR) * (τ_x * sx + 58 * τ_y * sy)) ≤
      4 * ((1 / mR) * (τ_x * (mR * σ ^ 2) + 58 * τ_y * (mR * σ ^ 2))) := by gcongr
  linarith only [h1, h3, htx_bd, hty_bd, (by positivity : 0 ≤ ε ^ 2 / (1048576 * L)),
    (by ring : ε ^ 2 / (65536 * L) = 16 * (ε ^ 2 / (1048576 * L))),
    (by ring : ε ^ 2 / (2048 * L) = 512 * (ε ^ 2 / (1048576 * L)))]

private lemma sapd_outer_pointwise_step {dx dy : ℕ} {P : MinimaxProblem dx dy}
    {L μ G τ_x τ_y : ℝ} {lE uE : Fin dy → EReal}
    (hP : InClassM L μ G P) (hG : 0 ≤ G) (htx_pos : 0 < τ_x) (hty_pos : 0 < τ_y)
    (htx_le : τ_x ≤ 1 / (8 * L)) (hty_le : τ_y ≤ 1 / (8 * L)) (hty_le_tx : τ_y ≤ τ_x)
    (hY_eq : P.Y = BoxProjection.extendedBox lE uE) (hbox : BoxProjection.IsExtendedBox lE uE)
    (M : ℕ) (hM_mul : 8192 ≤ μ * τ_y * (M + 1 : ℝ))
    (x0 x1 : EuclideanSpace ℝ (Fin dx)) (y0 y1 : EuclideanSpace ℝ (Fin dy))
    (hy0_mem : y0 ∈ P.Y) (hy1_mem : y1 ∈ P.Y)
    (g_anchor : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (g_mid g_end : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hx1_avg : x1 =
      (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), sapdInnerX L τ_x x0 x0 g_mid (t + 1))
    (hy1_avg : y1 =
      (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1),
        sapdInnerY τ_y lE uE y0 g_anchor g_end (t + 1)) :
    let phiInf := sInf (Set.range (primalFun P.f P.Y))
    let xs0 := proxPhi P L x0
    let ys0 := dualMaximizer P.f P.Y xs0
    let x_seq := sapdInnerX L τ_x x0 x0 g_mid
    let y_seq := sapdInnerY τ_y lE uE y0 g_anchor g_end
    let δx := fun t ↦ (g_mid t).1 - gradX P.f (x_seq t) (y_seq (t + 1))
    let δy := fun t ↦ sapdInnerGy g_anchor g_end t - gradY P.f (x_seq t) (y_seq t)
    let yv := sapdShadowY τ_y lE uE y0 (fun r ↦ -δy r)
    let rem : ℝ := (1 / (M + 1 : ℝ)) *
      (τ_x * (∑ t ∈ Finset.range (M + 1), ‖δx t‖ ^ 2) +
        58 * τ_y * (∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) +
        (∑ t ∈ Finset.range (M + 1), ⟪δx t, xs0 - x_seq t⟫_ℝ) +
        (∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ) +
        ⟪-δy M, y0 - y_seq M⟫_ℝ)
    (x0 = 0 → y0 = 0 →
      (1019 / 1024 : ℝ) * (moreauEnvPhi P L x1 - phiInf) +
        (5 / 1024 : ℝ) * (moreauEnvPhi P L x0 - phiInf) +
        L * ‖x1 - xs0‖ ^ 2 + (μ / 32) * ‖y1 - ys0‖ ^ 2 +
        (1 / (16 * L)) * ‖∇ (moreauEnvPhi P L) x0‖ ^ 2 + (L / 4) * ‖x0 - xs0‖ ^ 2 ≤
      (moreauEnvPhi P L x0 - phiInf) + (15 / 1024 : ℝ) * G + 5 * rem) ∧
    (∀ (x_prev : EuclideanSpace ℝ (Fin dx)), EuclideanSpace ℝ (Fin dy) →
      let xs_prev := proxPhi P L x_prev
      let ys_prev := dualMaximizer P.f P.Y xs_prev
      (1019 / 1024 : ℝ) * (moreauEnvPhi P L x1 - phiInf) +
        (5 / 1024 : ℝ) * (moreauEnvPhi P L x0 - phiInf) +
        L * ‖x1 - xs0‖ ^ 2 + (μ / 32) * ‖y1 - ys0‖ ^ 2 +
        (1 / (16 * L)) * ‖∇ (moreauEnvPhi P L) x0‖ ^ 2 + (L / 4) * ‖x0 - xs0‖ ^ 2 ≤
      ((1019 / 1024 : ℝ) * (moreauEnvPhi P L x0 - phiInf) +
        (5 / 1024 : ℝ) * (moreauEnvPhi P L x_prev - phiInf) +
        L * ‖x0 - xs_prev‖ ^ 2 + (μ / 32) * ‖y0 - ys_prev‖ ^ 2) +
        (L / 4) * ‖x_prev - xs_prev‖ ^ 2 + 5 * rem) := by
  have hP_in : InClassM L μ G P := hP; have hF : InClassF L μ G P := hP.inClassF
  rcases hP with ⟨hμ, hμL, hdom, hsmooth, hconc, _, _, _, _⟩; have hL : 0 < L := hμ.trans_le hμL
  intro phiInf xs0 ys0 x_seq y_seq δx δy yv rem
  have hys0_mem : ys0 ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc xs0
  have hinner := sapd_inner_loop_bound hμ hμL htx_pos hty_pos htx_le hty_le hdom hsmooth
    hconc hY_eq hbox M x0 x0 hy0_mem g_anchor g_mid g_end (x' := xs0) hys0_mem
  change proxSubObj P L x0 ((1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), x_seq (t + 1)) ys0 -
    proxSubObj P L x0 xs0 ((1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), y_seq (t + 1)) ≤
    (1 / (M + 1 : ℝ)) *
      (((1 / (2 * τ_x)) + L / 2) * ‖x0 - xs0‖ ^ 2 + (2 / τ_y) * ‖y0 - ys0‖ ^ 2 +
        τ_x * (∑ t ∈ Finset.range (M + 1), ‖δx t‖ ^ 2) +
        58 * τ_y * (∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) +
        (∑ t ∈ Finset.range (M + 1), ⟪δx t, xs0 - x_seq t⟫_ℝ) +
        (∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ) +
        ⟪-δy M, y0 - y_seq M⟫_ℝ) at hinner
  rw [← hx1_avg, ← hy1_avg] at hinner
  have hgap_x := saddle_primal_gap_ge hL hdom hsmooth hconc x0 x1
  have hgap_y := saddle_dual_gap_ge hdom hsmooth hconc x0 hy1_mem
  have hcoeff_x : ((1 / (2 * τ_x)) + L / 2) / (M + 1 : ℝ) ≤ L / 2048 := by
    have hinv_tx : 1 / (2 * τ_x) ≤ 1 / (2 * τ_y) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hty_le_tx])
    have hL_ty : L / 2 ≤ 1 / (2 * τ_y) := by
      rw [le_div_iff₀ (by positivity)]
      calc (L / 2) * (2 * τ_y) = L * τ_y := by ring
        _ ≤ L * (1 / (8 * L)) := by gcongr
        _ ≤ 1 := by field_simp; norm_num
    have hsum_8192 := mul_le_mul_of_nonneg_right
      (by linarith only [hinv_tx, hL_ty, (by ring : 1 / (2 * τ_y) + 1 / (2 * τ_y) = 1 / τ_y)] :
        (1 / (2 * τ_x)) + L / 2 ≤ 1 / τ_y) (by norm_num : (0 : ℝ) ≤ 8192)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 / τ_y) * 8192 ≤ μ * (M + 1 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hty_pos]; linarith only [hM_mul]
    have h2 := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ (M + 1 : ℝ))
    have h3 : (L / 2048) * (M + 1 : ℝ) * 8192 = 4 * (L * (M + 1 : ℝ)) := by ring
    linarith only [hsum_8192, h1, h2, h3, (by positivity : 0 ≤ L * (M + 1 : ℝ))]
  have hcoeff_y : (2 / τ_y) / (M + 1 : ℝ) ≤ μ / 4096 := by
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hty_pos]
    linarith only [hM_mul]
  have hx_part : (1 / (M + 1 : ℝ)) * (((1 / (2 * τ_x)) + L / 2) * ‖x0 - xs0‖ ^ 2) ≤
      (L / 2048) * ‖x0 - xs0‖ ^ 2 := by
    rw [← mul_assoc, one_div_mul_eq_div]; exact mul_le_mul_of_nonneg_right hcoeff_x (sq_nonneg _)
  have hy_part : (1 / (M + 1 : ℝ)) * ((2 / τ_y) * ‖y0 - ys0‖ ^ 2) ≤
      (μ / 4096) * ‖y0 - ys0‖ ^ 2 := by
    rw [← mul_assoc, one_div_mul_eq_div]; exact mul_le_mul_of_nonneg_right hcoeff_y (sq_nonneg _)
  have hgrad_norm : (1 / (16 * L)) * ‖∇ (moreauEnvPhi P L) x0‖ ^ 2 =
      (L / 4) * ‖x0 - xs0‖ ^ 2 := by
    rw [gradient_moreauEnvPhi hL hdom hsmooth hconc x0, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L), mul_pow]
    change (1 / (16 * L)) * ((2 * L) ^ 2 * ‖x0 - xs0‖ ^ 2) = (L / 4) * ‖x0 - xs0‖ ^ 2
    field_simp; ring
  have hinner_eq : (1 / (M + 1 : ℝ)) *
      (((1 / (2 * τ_x)) + L / 2) * ‖x0 - xs0‖ ^ 2 + (2 / τ_y) * ‖y0 - ys0‖ ^ 2 +
        τ_x * (∑ t ∈ Finset.range (M + 1), ‖δx t‖ ^ 2) +
        58 * τ_y * (∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) +
        (∑ t ∈ Finset.range (M + 1), ⟪δx t, xs0 - x_seq t⟫_ℝ) +
        (∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ) +
        ⟪-δy M, y0 - y_seq M⟫_ℝ) =
      (1 / (M + 1 : ℝ)) * (((1 / (2 * τ_x)) + L / 2) * ‖x0 - xs0‖ ^ 2) +
      (1 / (M + 1 : ℝ)) * ((2 / τ_y) * ‖y0 - ys0‖ ^ 2) + rem := by
    dsimp only [rem, xs0, x_seq, y_seq, δx, δy, yv]; ring
  have h5_inner : (5 / 2 : ℝ) * (L * ‖x1 - xs0‖ ^ 2) + (5 / 2 : ℝ) * (μ * ‖y1 - ys0‖ ^ 2) ≤
      (5 / 2048 : ℝ) * (L * ‖x0 - xs0‖ ^ 2) + (5 * μ / 4096) * ‖y0 - ys0‖ ^ 2 + 5 * rem := by
    dsimp only [ys0, xs0, x_seq, y_seq, δx, δy, yv] at hinner hgap_x
    dsimp only [ys0, xs0, x_seq, y_seq, δx, δy, yv] at hgap_y hx_part hy_part hinner_eq
    linarith only [hinner, hgap_x, hgap_y, hx_part, hy_part, hinner_eq]
  let dx1 := L * ‖x1 - xs0‖ ^ 2; let dy1 := μ * ‖y1 - ys0‖ ^ 2
  let dx0 := L * ‖x0 - xs0‖ ^ 2
  have henv_step : moreauEnvPhi P L x1 - moreauEnvPhi P L x0 ≤ dx1 - dx0 := by
    have hle := moreauEnvPhi_le hL hdom hsmooth hconc x1 xs0
    have heq := moreauEnvPhi_eq hL hdom hsmooth hconc x0
    rw [norm_sub_rev xs0 x1] at hle; dsimp only [dx1, dx0]; linarith only [hle, heq]
  rw [hgrad_norm]
  refine ⟨fun hx0 hy0 ↦ ?_, fun x_prev y_prev ↦ ?_⟩
  · have hy0_bd : (5 * μ / 4096) * ‖y0 - ys0‖ ^ 2 ≤ (15 / 1024 : ℝ) * G := by
      have hz := zero_sub_dualMaximizer_proxPhi_sq_le hP_in
      rw [hy0]; dsimp only [ys0, xs0]; rw [hx0]; linarith only [hz, hG]
    have hnn1 : 0 ≤ dx1 := by dsimp only [dx1]; positivity
    have hnn2 : 0 ≤ dy1 := by dsimp only [dy1]; positivity
    have hnn3 : 0 ≤ dx0 := by dsimp only [dx0]; positivity
    linarith only [h5_inner, henv_step, hy0_bd, hnn1, hnn2, hnn3]
  · intro xs_prev ys_prev
    let dy0 := μ * ‖y0 - ys_prev‖ ^ 2
    let dxp := L * ‖x_prev - xs_prev‖ ^ 2; let dx0p := L * ‖x0 - xs_prev‖ ^ 2
    let dΦ0p := moreauEnvPhi P L x0 - moreauEnvPhi P L x_prev
    have htri_y : ‖y0 - ys0‖ ^ 2 ≤ 2 * ‖y0 - ys_prev‖ ^ 2 + 2 * ‖ys0 - ys_prev‖ ^ 2 := by
      rw [show y0 - ys0 = (y0 - ys_prev) - (ys0 - ys_prev) by abel]
      exact norm_sub_sq_le_two_mul _ _
    have hy0_split : (5 * μ / 4096) * ‖y0 - ys0‖ ^ 2 ≤
        (5 / 2048 : ℝ) * dy0 + (5 / 2048 : ℝ) * (μ * ‖ys0 - ys_prev‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left htri_y (by positivity : 0 ≤ 5 * μ / 4096)
      dsimp only [dy0]
      linarith only [h1, (by ring :
        (5 * μ / 4096) * (2 * ‖y0 - ys_prev‖ ^ 2 + 2 * ‖ys0 - ys_prev‖ ^ 2) =
        (5 / 2048 : ℝ) * (μ * ‖y0 - ys_prev‖ ^ 2) + (5 / 2048 : ℝ) * (μ * ‖ys0 - ys_prev‖ ^ 2))]
    have hdual_sc : (5 / 2048 : ℝ) * (μ * ‖ys0 - ys_prev‖ ^ 2) ≤
        (5 / 1024 : ℝ) * dΦ0p + (250 / 1024 : ℝ) * dxp + (240 / 1024 : ℝ) * dx0p := by
      have h1 := mul_le_mul_of_nonneg_left
        (dualMaximizer_proxPhi_diff_sq_le hL hdom hsmooth hconc x_prev x0)
        (by norm_num : (0 : ℝ) ≤ 5 / 1024)
      dsimp only [dΦ0p, dxp, dx0p]
      linarith only [h1,
        (by ring : (5 / 1024 : ℝ) * ((μ / 2) * ‖ys0 - ys_prev‖ ^ 2) =
          (5 / 2048 : ℝ) * (μ * ‖ys0 - ys_prev‖ ^ 2)),
        (by ring : (5 / 1024 : ℝ) * (moreauEnvPhi P L x0 - moreauEnvPhi P L x_prev +
          50 * L * ‖x_prev - xs_prev‖ ^ 2 + 48 * L * ‖x0 - xs_prev‖ ^ 2) =
        (5 / 1024 : ℝ) * (moreauEnvPhi P L x0 - moreauEnvPhi P L x_prev) +
          (250 / 1024 : ℝ) * (L * ‖x_prev - xs_prev‖ ^ 2) +
          (240 / 1024 : ℝ) * (L * ‖x0 - xs_prev‖ ^ 2))]
    rw [show (μ / 32) * ‖y1 - ys0‖ ^ 2 = (1 / 32 : ℝ) * dy1 by dsimp only [dy1]; ring,
      show (L / 4) * ‖x0 - xs0‖ ^ 2 = (1 / 4 : ℝ) * dx0 by dsimp only [dx0]; ring,
      show (μ / 32) * ‖y0 - ys_prev‖ ^ 2 = (1 / 32 : ℝ) * dy0 by dsimp only [dy0]; ring,
      show (L / 4) * ‖x_prev - xs_prev‖ ^ 2 = (1 / 4 : ℝ) * dxp by dsimp only [dxp]; ring]
    have henv_prev : dΦ0p ≤ dx0p - dxp := by
      have hle := moreauEnvPhi_le hL hdom hsmooth hconc x0 xs_prev
      have heq := moreauEnvPhi_eq hL hdom hsmooth hconc x_prev
      rw [norm_sub_rev xs_prev x0] at hle; dsimp only [dΦ0p, dx0p, dxp]; linarith only [hle, heq]
    have hΦ0p_bd : (5 / 1024 : ℝ) * dΦ0p ≤ (5 / 1024 : ℝ) * dx0p - (5 / 1024 : ℝ) * dxp := by
      have h1 := mul_le_mul_of_nonneg_left henv_prev (by norm_num : (0 : ℝ) ≤ 5 / 1024)
      linarith only [h1, (by ring :
        (5 / 1024 : ℝ) * (dx0p - dxp) = (5 / 1024 : ℝ) * dx0p - (5 / 1024 : ℝ) * dxp)]
    have hstepA : (5 / 2 : ℝ) * dx1 + (5 / 2 : ℝ) * dy1 ≤
        (5 / 2048 : ℝ) * dx0 + (5 / 2048 : ℝ) * dy0 + (245 / 1024 : ℝ) * dxp +
          (245 / 1024 : ℝ) * dx0p + 5 * rem := by
      linarith only [h5_inner, hy0_split, hdual_sc, hΦ0p_bd]
    let dΦ0 := moreauEnvPhi P L x0 - phiInf; let dΦp := moreauEnvPhi P L x_prev - phiInf
    let dΦ10 := moreauEnvPhi P L x1 - moreauEnvPhi P L x0
    have hphi_le : (1019 / 1024 : ℝ) * (moreauEnvPhi P L x1 - phiInf) + (5 / 1024 : ℝ) * dΦ0 ≤
        (1019 / 1024 : ℝ) * dΦ0 + (5 / 1024 : ℝ) * dΦp +
          (1019 / 1024 : ℝ) * dΦ10 + (5 / 1024 : ℝ) * dx0p - (5 / 1024 : ℝ) * dxp := by
      have hid : (1019 / 1024 : ℝ) * (moreauEnvPhi P L x1 - phiInf) + (5 / 1024 : ℝ) * dΦ0 =
          (1019 / 1024 : ℝ) * dΦ0 + (5 / 1024 : ℝ) * dΦp +
            (1019 / 1024 : ℝ) * dΦ10 + (5 / 1024 : ℝ) * dΦ0p := by
        dsimp only [dΦ0, dΦp, dΦ10, dΦ0p]; ring
      linarith only [hid, hΦ0p_bd]
    have hstepB : (1019 / 1024 : ℝ) * dΦ10 + (5 / 2 : ℝ) * dx1 + (5 / 2 : ℝ) * dy1 ≤
        (1019 / 1024 : ℝ) * dx1 - (1019 / 1024 : ℝ) * dx0 + (5 / 2048 : ℝ) * dx0 +
          (5 / 2048 : ℝ) * dy0 + (245 / 1024 : ℝ) * dxp +
          (245 / 1024 : ℝ) * dx0p + 5 * rem := by
      have h1 := mul_le_mul_of_nonneg_left henv_step (by norm_num : (0 : ℝ) ≤ 1019 / 1024)
      have h2 : (1019 / 1024 : ℝ) * (dx1 - dx0) =
          (1019 / 1024 : ℝ) * dx1 - (1019 / 1024 : ℝ) * dx0 := by ring
      linarith only [hstepA, h1, h2]
    have hdiff_nn : 0 ≤ (517 / 1024 : ℝ) * dx1 + (79 / 32 : ℝ) * dy1 + (1009 / 2048 : ℝ) * dx0 +
        (59 / 2048 : ℝ) * dy0 + (16 / 1024 : ℝ) * dxp + (774 / 1024 : ℝ) * dx0p := by
      dsimp only [dx1, dy1, dx0, dy0, dxp, dx0p]; positivity
    have hring_id : ((1019 / 1024 : ℝ) * dΦ0 + (5 / 1024 : ℝ) * dΦp + dx0p +
          (1 / 32 : ℝ) * dy0 + (1 / 4 : ℝ) * dxp + 5 * rem) +
        ((1019 / 1024 : ℝ) * dΦ10 + (5 / 2 : ℝ) * dx1 + (5 / 2 : ℝ) * dy1) =
        ((1019 / 1024 : ℝ) * dΦ0 + (5 / 1024 : ℝ) * dΦp + (1019 / 1024 : ℝ) * dΦ10 +
          (5 / 1024 : ℝ) * dx0p - (5 / 1024 : ℝ) * dxp + dx1 + (1 / 32 : ℝ) * dy1 +
          (1 / 4 : ℝ) * dx0 + (1 / 4 : ℝ) * dx0) +
        ((1019 / 1024 : ℝ) * dx1 - (1019 / 1024 : ℝ) * dx0 + (5 / 2048 : ℝ) * dx0 +
          (5 / 2048 : ℝ) * dy0 + (245 / 1024 : ℝ) * dxp +
          (245 / 1024 : ℝ) * dx0p + 5 * rem) +
        ((517 / 1024 : ℝ) * dx1 + (79 / 32 : ℝ) * dy1 + (1009 / 2048 : ℝ) * dx0 +
          (59 / 2048 : ℝ) * dy0 + (16 / 1024 : ℝ) * dxp + (774 / 1024 : ℝ) * dx0p) := by ring
    linarith only [hphi_le, hstepB, hdiff_nn, hring_id]

private lemma sapd_outer_average_grad_sq_le {dx dy : ℕ} {P : MinimaxProblem dx dy}
    {L μ G σ ε : ℝ} (hP : InClassM L μ G P) (hG : 0 ≤ G) (_ : 0 ≤ σ) (hε : 0 < ε)
    (O : StochOracle P σ) :
    let K : ℕ := sapdOuterSteps L G ε; let M : ℕ := Nat.ceil (8192 / (μ * sapdTauY L σ ε))
    let N : ℕ := sapdPlusCallBudget L μ G σ ε
    let A := sapdPlusAlg (dx := dx) (dy := dy) N hP.2.2.2.2.2.1 L μ G σ ε
    let lE := sapdBoxLower hP.2.2.2.2.2.1; let uE := sapdBoxUpper hP.2.2.2.2.2.1
    let τ_x := sapdTauX L σ ε; let τ_y := sapdTauY L σ ε
    let μΞN : Measure (Fin N → O.Ξ) := Measure.pi fun _ : Fin N ↦ O.μΞ
    let xK := sapdStageX K M L τ_x τ_y lE uE O A (0 : Fin (K + 1)) rfl
    (∀ k ≤ K, Integrable (fun ξ ↦ ‖∇ (moreauEnvPhi P L) (xK k ξ)‖ ^ 2) μΞN) ∧
      (1 / (K + 1 : ℝ)) * ∑ k ∈ Finset.range (K + 1),
        (∫ ξ, ‖∇ (moreauEnvPhi P L) (xK k ξ)‖ ^ 2 ∂μΞN) ≤ ε ^ 2 := by
  intro K M N A lE uE τ_x τ_y μΞN xK
  have hP_in : InClassM L μ G P := hP; have hF : InClassF L μ G P := hP.inClassF
  rcases hP with ⟨hμ, hμL, hdom, hsmooth, hconc, hYbox, _, hbdd_x, hpd⟩
  have hL : 0 < L := hμ.trans_le hμL
  have htx_pos : 0 < τ_x := sapdTauX_pos hL hε; have hty_pos : 0 < τ_y := sapdTauY_pos hL hε
  have htx_le := sapdTauX_le_inv_eight_L (σ := σ) hL hε
  have hty_le := sapdTauY_le_inv_eight_L (σ := σ) hL hε
  have hty_le_tx := sapdTauY_le_sapdTauX (σ := σ) hL hε; have hY_eq := sapdBox_eq hYbox
  have hbox := sapdBox_isExtendedBox hYbox; have h0E := sapdBox_zero_mem hYbox
  let phiInf : ℝ := sInf (Set.range (primalFun P.f P.Y))
  have hbdd_phi := hF.2.2.2.2.2.1; have hgap0 : primalFun P.f P.Y 0 - phiInf ≤ G := hF.2.2.2.2.2.2
  obtain ⟨RY, hRY⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin dy))
    |>.mp hYbox.isBounded
  have hRY_nonneg : 0 ≤ RY := by
    have h0 := hRY hdom.zero_mem; rw [Metric.mem_closedBall, dist_self] at h0; exact h0
  have hY_norm_le : ∀ y ∈ P.Y, ‖y‖ ≤ RY := fun y hy ↦ by simpa [dist_zero_right] using hRY hy
  have hY_diff_le : ∀ y₁ ∈ P.Y, ∀ y₂ ∈ P.Y, ‖y₁ - y₂‖ ≤ 2 * RY := fun y₁ hy₁ y₂ hy₂ ↦
    (norm_sub_le y₁ y₂).trans (by linarith [hY_norm_le y₁ hy₁, hY_norm_le y₂ hy₂])
  let C_out : ℕ := 1 + 2 * (M + 1); have hN_eq : N = (K + 1) * C_out := rfl
  have hk_le : ∀ k ≤ K + 1, k * C_out ≤ N :=
    fun k hk ↦ (Nat.mul_le_mul_right _ hk).trans (le_of_eq hN_eq.symm)
  let histFn : (Fin N → O.Ξ) → Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
    fun ξ ↦ runTraj O A ((0 : Fin (K + 1)), ξ)
  have hhist_m : Measurable histFn :=
    (measurable_runTraj O A).comp (measurable_const.prodMk measurable_id)
  let stAt : (s : ℕ) → (hs : s ≤ N) → (Fin N → O.Ξ) → SapdState dx dy := fun s hs ξ ↦
    sapdRunState K (M + 1) L τ_x τ_y 1 lE uE s (fun i : Fin s ↦ histFn ξ ⟨i.1, by omega⟩)
  have hst_m : ∀ (s : ℕ) (hs : s ≤ N), Measurable (fun ξ ↦ sapdTuple (stAt s hs ξ)) := fun s hs ↦
    (measurable_sapdRunState_fields K (M + 1) L τ_x τ_y 1 lE uE s).comp
      (measurable_pi_iff.mpr fun (i : Fin s) ↦ by exact (measurable_pi_apply _).comp hhist_m)
  have hst_lt : ∀ (s : ℕ) (hs : s ≤ N) (ξ₁ ξ₂ : Fin N → O.Ξ),
      (∀ j : Fin N, j.1 < s → ξ₁ j = ξ₂ j) → stAt s hs ξ₁ = stAt s hs ξ₂ := fun s hs ξ₁ ξ₂ hlt ↦ by
    dsimp only [stAt]; congr 1; funext i
    exact runTraj_eq_of_lt O A rfl fun r hr ↦ hlt r (lt_of_le_of_lt hr i.2)
  have hst_valid : ∀ (s : ℕ) (hs : s ≤ N) (ξ : Fin N → O.Ξ),
      ValidSapdState P.Y (⋃ r : Fin s, vecSupp (histFn ξ ⟨r.1, by omega⟩).1)
        (⋃ r : Fin s, vecSupp (histFn ξ ⟨r.1, by omega⟩).2) (stAt s hs ξ) := fun s hs ξ ↦ by
    rw [hY_eq]; exact validSapdState_runState K (M + 1) L τ_x τ_y 1 zero_lt_one hbox h0E s _
  let xStage : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) :=
    fun k ξ ↦ if hk : k ≤ K + 1 then (stAt (k * C_out) (hk_le k hk) ξ).xOuter else 0
  let yStage : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dy) :=
    fun k ξ ↦ if hk : k ≤ K + 1 then (stAt (k * C_out) (hk_le k hk) ξ).yOuter else 0
  have hxStage_m : ∀ k, Measurable (xStage k) := fun k ↦ by
    dsimp only [xStage]; split_ifs with hk
    exacts [measurable_fst.comp (hst_m (k * C_out) (hk_le k hk)), measurable_const]
  have hyStage_m : ∀ k, Measurable (yStage k) := fun k ↦ by
    dsimp only [yStage]; split_ifs with hk
    exacts [measurable_fst.comp (measurable_snd.comp (hst_m (k * C_out) (hk_le k hk))),
      measurable_const]
  have hyStage_mem : ∀ k ξ, yStage k ξ ∈ P.Y := fun k ξ ↦ by
    dsimp only [yStage]; split_ifs with hk
    exacts [(hst_valid (k * C_out) (hk_le k hk) ξ).yOuter_mem, hdom.zero_mem]
  have hxStage_lt : ∀ k (hk : k ≤ K + 1) ξ₁ ξ₂,
      (∀ j : Fin N, j.1 < k * C_out → ξ₁ j = ξ₂ j) → xStage k ξ₁ = xStage k ξ₂ :=
    fun k hk ξ₁ ξ₂ hlt ↦ by
      dsimp only [xStage]; simp only [hk, ↓reduceDIte]
      exact congrArg SapdState.xOuter (hst_lt (k * C_out) (hk_le k hk) ξ₁ ξ₂ hlt)
  have hyStage_lt : ∀ k (hk : k ≤ K + 1) ξ₁ ξ₂,
      (∀ j : Fin N, j.1 < k * C_out → ξ₁ j = ξ₂ j) → yStage k ξ₁ = yStage k ξ₂ :=
    fun k hk ξ₁ ξ₂ hlt ↦ by
      dsimp only [yStage]; simp only [hk, ↓reduceDIte]
      exact congrArg SapdState.yOuter (hst_lt (k * C_out) (hk_le k hk) ξ₁ ξ₂ hlt)
  have hprox_eq : ∀ x, proxPhi P L x = x - (1 / (2 * L)) • ∇ (moreauEnvPhi P L) x := fun x ↦ by
    rw [gradient_moreauEnvPhi hL hdom hsmooth hconc x, smul_smul,
      one_div_mul_cancel (by positivity : 2 * L ≠ 0), one_smul, sub_sub_cancel]
  have hprox_cont : Continuous (proxPhi P L) := by
    rw [show proxPhi P L = fun x ↦ x - (1 / (2 * L)) • ∇ (moreauEnvPhi P L) x from funext hprox_eq]
    exact continuous_id.sub
      ((continuous_gradient_moreauEnvPhi hL hdom hsmooth hconc).const_smul (1 / (2 * L)))
  have hmoreau_cont : Continuous (moreauEnvPhi P L) := by
    rw [show moreauEnvPhi P L = fun x ↦
        primalFun P.f P.Y (proxPhi P L x) + L * ‖x - proxPhi P L x‖ ^ 2 from
      funext (moreauEnvPhi_eq hL hdom hsmooth hconc)]
    exact ((continuous_primalFun hdom hsmooth hconc).comp hprox_cont).add
      (continuous_const.mul ((continuous_id.sub hprox_cont).norm.pow 2))
  have hmoreau_ge : ∀ x, phiInf ≤ moreauEnvPhi P L x := fun x ↦ by
    have heq := moreauEnvPhi_eq hL hdom hsmooth hconc x
    have hinf : phiInf ≤ primalFun P.f P.Y (proxPhi P L x) := csInf_le hbdd_phi ⟨_, rfl⟩
    have hnn : 0 ≤ L * ‖x - proxPhi P L x‖ ^ 2 := by positivity
    linarith only [heq, hinf, hnn]
  let Ψ : ℕ → (Fin N → O.Ξ) → ℝ
    | 0, ξ => moreauEnvPhi P L (xStage 0 ξ) - phiInf
    | m + 1, ξ =>
      (1019 / 1024 : ℝ) * (moreauEnvPhi P L (xStage (m + 1) ξ) - phiInf) +
        (5 / 1024 : ℝ) * (moreauEnvPhi P L (xStage m ξ) - phiInf) +
        L * ‖xStage (m + 1) ξ - proxPhi P L (xStage m ξ)‖ ^ 2 +
        (μ / 32) * ‖yStage (m + 1) ξ - dualMaximizer P.f P.Y (proxPhi P L (xStage m ξ))‖ ^ 2
  let savedX : ℕ → (Fin N → O.Ξ) → ℝ
    | 0, _ => 0 | m + 1, ξ => (L / 4) * ‖xStage m ξ - proxPhi P L (xStage m ξ)‖ ^ 2
  let extraG : ℕ → ℝ | 0 => (15 / 1024 : ℝ) * G | _ + 1 => 0
  have hΨ_nonneg : ∀ k ξ, 0 ≤ Ψ k ξ := fun k ξ ↦ match k with
    | 0 => by have h1 := hmoreau_ge (xStage 0 ξ); dsimp only [Ψ]; linarith only [h1]
    | m + 1 => by
      have h1 := hmoreau_ge (xStage (m + 1) ξ); have h2 := hmoreau_ge (xStage m ξ)
      have h3 : 0 ≤ L * ‖xStage (m + 1) ξ - proxPhi P L (xStage m ξ)‖ ^ 2 + (μ / 32) *
          ‖yStage (m + 1) ξ - dualMaximizer P.f P.Y (proxPhi P L (xStage m ξ))‖ ^ 2 := by positivity
      dsimp only [Ψ]; linarith only [h1, h2, h3]
  have hΨ_m : ∀ k, Measurable (Ψ k) := fun k ↦ match k with
    | 0 => (hmoreau_cont.measurable.comp (hxStage_m 0)).sub measurable_const
    | m + 1 => (((measurable_const.mul
          ((hmoreau_cont.measurable.comp (hxStage_m (m + 1))).sub measurable_const)).add
        (measurable_const.mul
          ((hmoreau_cont.measurable.comp (hxStage_m m)).sub measurable_const))).add
        (measurable_const.mul (((hxStage_m (m + 1)).sub
          (hprox_cont.measurable.comp (hxStage_m m))).norm.pow_const 2))).add
        (measurable_const.mul (((hyStage_m (m + 1)).sub
          ((continuous_dualMaximizer hdom hsmooth hconc).measurable.comp
            (hprox_cont.measurable.comp (hxStage_m m)))).norm.pow_const 2))
  have hdist_of_moreau : ∀ k,
      Integrable (fun ξ ↦ moreauEnvPhi P L (xStage k ξ) - phiInf) μΞN →
      Integrable (fun ξ ↦ ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2) μΞN := fun k h_int ↦ by
    refine (h_int.const_mul (1 / L)).mono'
      (((hxStage_m k).sub (hprox_cont.measurable.comp (hxStage_m k))).norm.pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq := moreauEnvPhi_eq hL hdom hsmooth hconc (xStage k ξ)
    have hinf : phiInf ≤ primalFun P.f P.Y (proxPhi P L (xStage k ξ)) := csInf_le hbdd_phi ⟨_, rfl⟩
    have hmul : (1 / L) * (L * ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2) =
        ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 := by field_simp
    have hstep := mul_le_mul_of_nonneg_left
      (by linarith only [heq, hinf] :
        L * ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 ≤ moreauEnvPhi P L (xStage k ξ) - phiInf)
      (by positivity : 0 ≤ 1 / L)
    linarith only [hmul, hstep]
  have hstep_ind : ∀ k (hk : k ≤ K),
      Integrable (Ψ k) μΞN →
      Integrable (Ψ (k + 1)) μΞN ∧
      Integrable (fun ξ ↦ ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2) μΞN ∧
      (∫ ξ, Ψ (k + 1) ξ ∂μΞN) +
        (1 / (16 * L)) * (∫ ξ, ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2 ∂μΞN) +
        (L / 4) * (∫ ξ, ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 ∂μΞN) ≤
        (∫ ξ, Ψ k ξ ∂μΞN) + (∫ ξ, savedX k ξ ∂μΞN) + extraG k + 5 * (ε ^ 2 / (2048 * L)) := by
    intro k hk hΨk_int
    have hk1 : k ≤ K + 1 := Nat.le_succ_of_le hk
    have hk2 : k + 1 ≤ K + 1 := Nat.succ_le_succ hk
    have hmoreau_k_int : Integrable (fun ξ ↦ moreauEnvPhi P L (xStage k ξ) - phiInf) μΞN := by
      cases k with
      | zero => exact hΨk_int
      | succ m =>
        refine (hΨk_int.const_mul (1024 / 1019 : ℝ)).mono'
          ((hmoreau_cont.measurable.comp (hxStage_m (m + 1))).sub
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)
        have h1 := hmoreau_ge (xStage (m + 1) ξ); have h2 := hmoreau_ge (xStage m ξ)
        have h3 : 0 ≤ L * ‖xStage (m + 1) ξ - proxPhi P L (xStage m ξ)‖ ^ 2 := by positivity
        have h4 : 0 ≤ (μ / 32) * ‖yStage (m + 1) ξ -
            dualMaximizer P.f P.Y (proxPhi P L (xStage m ξ))‖ ^ 2 := by positivity
        rw [Real.norm_of_nonneg (by linarith only [h1])]
        dsimp only [Ψ]; linarith only [h1, h2, h3, h4]
    have hxk_dist_int := hdist_of_moreau k hmoreau_k_int
    have hsavedX_int : Integrable (savedX k) μΞN := by
      cases k with
      | zero => exact integrable_const 0
      | succ m =>
        have hmoreau_prev_int :
            Integrable (fun ξ ↦ moreauEnvPhi P L (xStage m ξ) - phiInf) μΞN := by
          refine (hΨk_int.const_mul (1024 / 5 : ℝ)).mono'
            ((hmoreau_cont.measurable.comp (hxStage_m m)).sub
              measurable_const).aestronglyMeasurable
            (Eventually.of_forall fun ξ ↦ ?_)
          have h1 := hmoreau_ge (xStage (m + 1) ξ); have h2 := hmoreau_ge (xStage m ξ)
          have h3 : 0 ≤ L * ‖xStage (m + 1) ξ - proxPhi P L (xStage m ξ)‖ ^ 2 := by positivity
          have h4 : 0 ≤ (μ / 32) * ‖yStage (m + 1) ξ -
              dualMaximizer P.f P.Y (proxPhi P L (xStage m ξ))‖ ^ 2 := by positivity
          rw [Real.norm_of_nonneg (by linarith only [h2])]
          dsimp only [Ψ]; linarith only [h1, h2, h3, h4]
        exact (hdist_of_moreau m hmoreau_prev_int).const_mul _
    let s₀ : ℕ := k * C_out
    have hs₀_N : s₀ + C_out ≤ N := by
      have heq : s₀ + C_out = (k + 1) * C_out := by dsimp [s₀]; ring
      rw [heq]; exact (Nat.mul_le_mul_right _ hk2).trans (le_of_eq hN_eq.symm)
    have : Nonempty O.Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure O.μΞ
    let ξ_arb : Fin N → O.Ξ := fun _ ↦ Classical.arbitrary O.Ξ
    have hspec_k := sapdStageState_spec K M L τ_x τ_y lE uE (histFn ξ_arb)
      (le_of_eq hN_eq.symm) k hk1
    have hcnt_k : ∀ ξ,
        (stAt s₀ (by omega) ξ).outerIdx = k ∧
        (stAt s₀ (by omega) ξ).innerIdx = 0 ∧
        (stAt s₀ (by omega) ξ).phase = 0 := by
      intro ξ
      obtain ⟨c1, c2, c3, _⟩ := sapdRunState_counters_eq K (M + 1) L τ_x τ_y 1 lE uE s₀
        (fun i : Fin s₀ ↦ histFn ξ ⟨i.1, by omega⟩)
        (fun i : Fin s₀ ↦ histFn ξ_arb ⟨i.1, by omega⟩)
      exact ⟨c1.trans hspec_k.1, c2.trans hspec_k.2.1, c3.trans hspec_k.2.2.1⟩
    let g_anchor : (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
      fun ξ ↦ histFn ξ ⟨s₀, by dsimp [C_out] at hs₀_N; omega⟩
    let g_mid : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
      fun t ξ ↦ if h : s₀ + 1 + 2 * t < N then histFn ξ ⟨s₀ + 1 + 2 * t, h⟩ else 0
    let g_end : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
      fun t ξ ↦ if h : s₀ + 2 + 2 * t < N then histFn ξ ⟨s₀ + 2 + 2 * t, h⟩ else 0
    let x_seq : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) :=
      fun t ξ ↦ sapdInnerX L τ_x (xStage k ξ) (xStage k ξ) (fun r ↦ g_mid r ξ) t
    let y_seq : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dy) :=
      fun t ξ ↦ sapdInnerY τ_y lE uE (yStage k ξ) (g_anchor ξ) (fun r ↦ g_end r ξ) t
    let δx : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) :=
      fun t ξ ↦ (g_mid t ξ).1 - gradX P.f (x_seq t ξ) (y_seq (t + 1) ξ)
    let δy : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dy) :=
      fun t ξ ↦ sapdInnerGy (g_anchor ξ) (fun r ↦ g_end r ξ) t -
        gradY P.f (x_seq t ξ) (y_seq t ξ)
    let yv : ℕ → (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dy) :=
      fun t ξ ↦ sapdShadowY τ_y lE uE (yStage k ξ) (fun r ↦ -δy r ξ) t
    let xStar : (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dx) := fun ξ ↦ proxPhi P L (xStage k ξ)
    have hunroll : ∀ ξ,
        (∀ t (ht : t ≤ M),
          let sm : Fin N := ⟨s₀ + 1 + 2 * t, by dsimp [C_out] at hs₀_N; omega⟩
          let se : Fin N := ⟨s₀ + 2 + 2 * t, by dsimp [C_out] at hs₀_N; omega⟩
          trajQueryX O A ((0 : Fin (K + 1)), ξ) sm = x_seq t ξ ∧
          trajQueryY O A ((0 : Fin (K + 1)), ξ) sm = y_seq (t + 1) ξ ∧
          trajQueryX O A ((0 : Fin (K + 1)), ξ) se = x_seq (t + 1) ξ ∧
          trajQueryY O A ((0 : Fin (K + 1)), ξ) se = y_seq (t + 1) ξ) ∧
        xStage (k + 1) ξ = (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), x_seq (t + 1) ξ ∧
        yStage (k + 1) ξ = (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), y_seq (t + 1) ξ := by
      intro ξ
      have hu := sapdRunState_stage_unroll K M L τ_x τ_y lE uE (histFn ξ) hk hs₀_N (hcnt_k ξ)
      have hst1_eq : stAt ((k + 1) * C_out)
          ((Nat.mul_le_mul_right _ hk2).trans (le_of_eq hN_eq.symm)) ξ =
          sapdRunState K (M + 1) L τ_x τ_y 1 lE uE (s₀ + C_out)
            (fun i : Fin (s₀ + C_out) ↦ histFn ξ ⟨i.1, by omega⟩) :=
        sapdRunState_eq_of_steps_eq K (M + 1) L τ_x τ_y 1 lE uE (histFn ξ)
          (by dsimp [s₀]; ring) hs₀_N
      have hx_s : ∀ t, x_seq t ξ = sapdInnerX L τ_x (stAt s₀ (by omega) ξ).xOuter
          (stAt s₀ (by omega) ξ).xOuter (fun r ↦ g_mid r ξ) t := fun t ↦ by
        dsimp only [x_seq, xStage]; rw [dite_eq_left hk1]
      have hy_s : ∀ t, y_seq t ξ = sapdInnerY τ_y lE uE (stAt s₀ (by omega) ξ).yOuter
          (g_anchor ξ) (fun r ↦ g_end r ξ) t := fun t ↦ by
        dsimp only [y_seq, yStage]; rw [dite_eq_left hk1]
      refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
      · obtain ⟨q1, q2, q3, q4⟩ := hu.1 t ht; simp_rw [hx_s, hy_s]; exact ⟨q1, q2, q3, q4⟩
      · dsimp only [xStage]; rw [dite_eq_left hk2, hst1_eq]; simp_rw [hx_s]; exact hu.2.2.2.2.1
      · dsimp only [yStage]; rw [dite_eq_left hk2, hst1_eq]; simp_rw [hy_s]; exact hu.2.2.2.2.2.1
    have hy_seq_mem : ∀ t ξ, y_seq t ξ ∈ P.Y := by
      intro t ξ; cases t with
      | zero => exact hyStage_mem k ξ
      | succ r => rw [hY_eq]; exact BoxProjection.extendedEuclideanBoxProj_mem hbox _
    have hyv_mem : ∀ t ξ, yv t ξ ∈ P.Y := by
      intro t ξ; cases t with
      | zero => exact hyStage_mem k ξ
      | succ r => rw [hY_eq]; exact BoxProjection.extendedEuclideanBoxProj_mem hbox _
    have hproj_m : Measurable (BoxProjection.extendedEuclideanBoxProj lE uE) :=
      (BoxProjection.continuous_extendedEuclideanBoxProj lE uE).measurable
    have hg_mid_m : ∀ t, Measurable (g_mid t) := fun t ↦ by
      dsimp only [g_mid]; split_ifs with h
      · exact (measurable_pi_apply ⟨s₀ + 1 + 2 * t, h⟩).comp hhist_m
      · exact measurable_const
    have hg_end_m : ∀ t, Measurable (g_end t) := fun t ↦ by
      dsimp only [g_end]; split_ifs with h
      · exact (measurable_pi_apply ⟨s₀ + 2 + 2 * t, h⟩).comp hhist_m
      · exact measurable_const
    have hgy_m : ∀ t, Measurable (fun ξ ↦ sapdInnerGy (g_anchor ξ) (fun r ↦ g_end r ξ) t) := by
      intro t; cases t with
      | zero =>
        exact ((measurable_pi_apply ⟨s₀, by dsimp [C_out] at hs₀_N; omega⟩).comp hhist_m).snd
      | succ r => exact (hg_end_m r).snd
    have hx_seq_m : ∀ t, Measurable (x_seq t) := by
      intro t; induction t with
      | zero => exact hxStage_m k
      | succ r ih =>
        exact ((ih.sub ((hg_mid_m r).fst.const_smul τ_x)).add
          ((hxStage_m k).const_smul (2 * L * τ_x))).const_smul (1 / (1 + 2 * L * τ_x))
    have hy_seq_m : ∀ t, Measurable (y_seq t) := by
      intro t; induction t with
      | zero => exact hyStage_m k
      | succ r ih =>
        exact hproj_m.comp
          (ih.add ((((hgy_m r).const_smul (2 : ℕ)).sub (hgy_m (r - 1))).const_smul τ_y))
    have hδx_m : ∀ t, Measurable (δx t) := fun t ↦
      (hg_mid_m t).fst.sub (measurable_grad_on_closed hdom
        (continuousOn_gradX_of_isJointlySmoothOn hsmooth)
        (hx_seq_m t) (hy_seq_m (t + 1)) (hy_seq_mem (t + 1)))
    have hδy_m : ∀ t, Measurable (δy t) := fun t ↦
      (hgy_m t).sub (measurable_grad_on_closed hdom
        (continuousOn_gradY_of_isJointlySmoothOn hsmooth)
        (hx_seq_m t) (hy_seq_m t) (hy_seq_mem t))
    have hyv_m : ∀ t, Measurable (yv t) := by
      intro t; induction t with
      | zero => exact hyStage_m k
      | succ r ih => exact hproj_m.comp (ih.add ((hδy_m r).neg.const_smul τ_y))
    let idxY : ℕ → ℕ | 0 => s₀ | r + 1 => s₀ + 2 + 2 * r
    have hx_seq_lt : ∀ t ξ₁ ξ₂, (∀ j : Fin N, j.1 < idxY t → ξ₁ j = ξ₂ j) →
        x_seq t ξ₁ = x_seq t ξ₂ := by
      intro t; induction t with
      | zero => intro ξ₁ ξ₂ hlt; exact hxStage_lt k hk1 ξ₁ ξ₂ fun j hj ↦ hlt j hj
      | succ r ih =>
        intro ξ₁ ξ₂ hlt
        have hprev := ih ξ₁ ξ₂ fun j hj ↦ hlt j (by cases r <;> dsimp [idxY] at hj ⊢ <;> omega)
        have hxk := hxStage_lt k hk1 ξ₁ ξ₂ fun j hj ↦ hlt j (by dsimp [idxY]; omega)
        have hgm : g_mid r ξ₁ = g_mid r ξ₂ := by
          dsimp only [g_mid]; split_ifs with h
          · exact runTraj_eq_of_lt O A rfl fun j hj ↦ hlt j (by
              change j.1 ≤ s₀ + 1 + 2 * r at hj; dsimp [idxY]; omega)
          · rfl
        change (1 / (1 + 2 * L * τ_x)) •
            (x_seq r ξ₁ - τ_x • (g_mid r ξ₁).1 + (2 * L * τ_x) • xStage k ξ₁) =
          (1 / (1 + 2 * L * τ_x)) •
            (x_seq r ξ₂ - τ_x • (g_mid r ξ₂).1 + (2 * L * τ_x) • xStage k ξ₂)
        rw [hprev, hxk, hgm]
    have hgy_lt : ∀ t ξ₁ ξ₂, (∀ j : Fin N, j.1 < s₀ + 1 + 2 * t → ξ₁ j = ξ₂ j) →
        sapdInnerGy (g_anchor ξ₁) (fun r ↦ g_end r ξ₁) t =
          sapdInnerGy (g_anchor ξ₂) (fun r ↦ g_end r ξ₂) t := fun t ξ₁ ξ₂ hlt ↦ by
      cases t with
      | zero =>
        exact congrArg Prod.snd
          (runTraj_eq_of_lt O A rfl fun j hj ↦ hlt j (lt_of_le_of_lt hj (by dsimp; omega)))
      | succ r =>
        change (g_end r ξ₁).2 = (g_end r ξ₂).2
        dsimp only [g_end]; split_ifs with h
        · exact congrArg Prod.snd
            (runTraj_eq_of_lt O A rfl fun j hj ↦ hlt j (lt_of_le_of_lt hj (by dsimp; omega)))
        · rfl
    have hy_seq_lt : ∀ t ξ₁ ξ₂,
        (∀ j : Fin N, j.1 < (match t with | 0 => s₀ | r + 1 => s₀ + 1 + 2 * r) →
          ξ₁ j = ξ₂ j) → y_seq t ξ₁ = y_seq t ξ₂ := by
      intro t; induction t with
      | zero => intro ξ₁ ξ₂ hlt; exact hyStage_lt k hk1 ξ₁ ξ₂ fun j hj ↦ hlt j hj
      | succ r ih =>
        intro ξ₁ ξ₂ hlt
        have hprev := ih ξ₁ ξ₂ fun j hj ↦
          hlt j (by dsimp only; cases r <;> dsimp only at hj ⊢ <;> omega)
        have hg1 := hgy_lt r ξ₁ ξ₂ fun j hj ↦ hlt j hj
        have hg2 := hgy_lt (r - 1) ξ₁ ξ₂ fun j hj ↦ hlt j (by dsimp only; omega)
        change BoxProjection.extendedEuclideanBoxProj lE uE (y_seq r ξ₁ + τ_y •
            (2 • sapdInnerGy (g_anchor ξ₁) (fun j ↦ g_end j ξ₁) r -
              sapdInnerGy (g_anchor ξ₁) (fun j ↦ g_end j ξ₁) (r - 1))) =
          BoxProjection.extendedEuclideanBoxProj lE uE (y_seq r ξ₂ + τ_y •
            (2 • sapdInnerGy (g_anchor ξ₂) (fun j ↦ g_end j ξ₂) r -
              sapdInnerGy (g_anchor ξ₂) (fun j ↦ g_end j ξ₂) (r - 1)))
        rw [hprev, hg1, hg2]
    have hδy_le_idx : ∀ t ξ₁ ξ₂, (∀ j : Fin N, j.1 ≤ idxY t → ξ₁ j = ξ₂ j) →
        δy t ξ₁ = δy t ξ₂ := fun t ξ₁ ξ₂ hle ↦ by
      have hg := hgy_lt t ξ₁ ξ₂ fun j hj ↦ hle j (by cases t <;> dsimp [idxY] at hj ⊢ <;> omega)
      have hx := hx_seq_lt t ξ₁ ξ₂ fun j hj ↦ hle j (by cases t <;> dsimp [idxY] at hj ⊢ <;> omega)
      have hy := hy_seq_lt t ξ₁ ξ₂ fun j hj ↦ hle j (by cases t <;> dsimp [idxY] at hj ⊢ <;> omega)
      dsimp only [δy]; rw [hg, hx, hy]
    have hyv_lt_idx : ∀ t ξ₁ ξ₂, (∀ j : Fin N, j.1 < idxY t → ξ₁ j = ξ₂ j) →
        yv t ξ₁ = yv t ξ₂ := by
      intro t; induction t with
      | zero =>
        intro ξ₁ ξ₂ hlt; exact hyStage_lt k hk1 ξ₁ ξ₂ fun j hj ↦ hlt j (by dsimp [idxY]; omega)
      | succ r ih =>
        intro ξ₁ ξ₂ hlt
        have hprev := ih ξ₁ ξ₂ fun j hj ↦ hlt j (by cases r <;> dsimp [idxY] at hj ⊢ <;> omega)
        have hδ :=
          hδy_le_idx r ξ₁ ξ₂ fun j hj ↦ hlt j (by cases r <;> dsimp [idxY] at hj ⊢ <;> omega)
        change BoxProjection.extendedEuclideanBoxProj lE uE (yv r ξ₁ + τ_y • (-δy r ξ₁)) =
          BoxProjection.extendedEuclideanBoxProj lE uE (yv r ξ₂ + τ_y • (-δy r ξ₂))
        rw [hprev, hδ]
    have hx_terms : ∀ t (ht : t ≤ M),
        Integrable (fun ξ ↦ ‖x_seq t ξ - xStar ξ‖ ^ 2) μΞN →
        Integrable (fun ξ ↦ ‖δx t ξ‖ ^ 2) μΞN ∧ (∫ ξ, ‖δx t ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 ∧
        Integrable (fun ξ ↦ ⟪δx t ξ, xStar ξ - x_seq t ξ⟫_ℝ) μΞN ∧
        (∫ ξ, ⟪δx t ξ, xStar ξ - x_seq t ξ⟫_ℝ ∂μΞN) = 0 := fun t ht hx_t_int ↦ by
      let sm : Fin N := ⟨s₀ + 1 + 2 * t, by dsimp [C_out] at hs₀_N; omega⟩
      have hδx_eq : δx t = fun ξ ↦
          (O.eval (x_seq t ξ) (y_seq (t + 1) ξ) (ξ sm)).1 -
            gradX P.f (x_seq t ξ) (y_seq (t + 1) ξ) := by
        funext ξ; obtain ⟨q1, q2, _, _⟩ := (hunroll ξ).1 t ht
        have hgm : g_mid t ξ = runTraj O A ((0 : Fin (K + 1)), ξ) sm := by
          dsimp only [g_mid]; rw [dite_eq_left]
        have hev : (runTraj O A ((0 : Fin (K + 1)), ξ) sm).1 =
            (O.eval (x_seq t ξ) (y_seq (t + 1) ξ) (ξ sm)).1 := by rw [runTraj_apply, q1, q2]
        dsimp only [δx]; rw [hgm, hev]
      have hxStar_lt : ∀ ξ₁ ξ₂, (∀ j : Fin N, j < sm → ξ₁ j = ξ₂ j) → xStar ξ₁ = xStar ξ₂ :=
        fun ξ₁ ξ₂ hlt ↦ congrArg (proxPhi P L)
          (hxStage_lt k hk1 ξ₁ ξ₂ fun j hj ↦ hlt j (by
            have hj' : j.1 < k * C_out := hj; change j.1 < s₀ + 1 + 2 * t; dsimp [s₀] at *; omega))
      have hres_xm : Measurable (fun ξ ↦
          (O.eval (x_seq t ξ) (y_seq (t + 1) ξ) (ξ sm)).1 -
            gradX P.f (x_seq t ξ) (y_seq (t + 1) ξ)) :=
        ((O.measurable_eval.comp (((hx_seq_m t).prodMk (hy_seq_m (t + 1))).prodMk
          (measurable_pi_apply sm))).fst).sub
          (measurable_grad_on_closed hdom (continuousOn_gradX_of_isJointlySmoothOn hsmooth)
            (hx_seq_m t) (hy_seq_m (t + 1)) (hy_seq_mem (t + 1)))
      have hv_xint : Integrable (fun ξ ↦ ‖xStar ξ - x_seq t ξ‖ ^ 2) μΞN := by
        have hnorm_eq : (fun ξ ↦ ‖xStar ξ - x_seq t ξ‖ ^ 2) =
            fun ξ ↦ ‖x_seq t ξ - xStar ξ‖ ^ 2 := funext fun ξ ↦ by rw [norm_sub_rev]
        rw [hnorm_eq]; exact hx_t_int
      rw [hδx_eq]
      have hx_sm_lt : ∀ ξ₁ ξ₂, (∀ j : Fin N, j < sm → ξ₁ j = ξ₂ j) → x_seq t ξ₁ = x_seq t ξ₂ :=
        fun ξ₁ ξ₂ hlt ↦ hx_seq_lt t ξ₁ ξ₂ fun j hj ↦ hlt j (by
          change j.1 < s₀ + 1 + 2 * t; cases t <;> dsimp [idxY] at hj ⊢ <;> omega)
      exact @pi_causal_var_and_inner_zero dx dy dx N O.Ξ _ O.μΞ _ P.Y sm
        (fun x y ξ_s ↦ (O.eval x y ξ_s).1 - gradX P.f x y)
        (x_seq t) (y_seq (t + 1)) (fun ξ ↦ xStar ξ - x_seq t ξ)
        hres_xm ((hprox_cont.measurable.comp (hxStage_m k)).sub (hx_seq_m t)) (hy_seq_mem (t + 1))
        hx_sm_lt (fun ξ₁ ξ₂ hlt ↦ hy_seq_lt (t + 1) ξ₁ ξ₂ fun j hj ↦ hlt j hj)
        (fun ξ₁ ξ₂ hlt ↦ by rw [hxStar_lt ξ₁ ξ₂ hlt, hx_sm_lt ξ₁ ξ₂ hlt])
        hv_xint σ (fun x y hy ↦ (O.integrable_fst x y hy).sub (integrable_const _))
        (fun x y hy ↦ by
          rw [integral_sub (O.integrable_fst x y hy) (integrable_const _),
            O.unbiased_fst x y hy, integral_const]; simp)
        (fun x y hy ↦ ⟨((O.integrable_err_sq x y hy).mono'
            ((((O.measurable_eval_apply x y).fst.sub measurable_const).norm).pow_const
              2).aestronglyMeasurable
            (Eventually.of_forall fun ξ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              linarith [sq_nonneg ‖(O.eval x y ξ).2 - gradY P.f x y‖])),
          O.variance_fst_le x hy⟩)
    have hx_seq_int : ∀ t (ht : t ≤ M + 1),
        Integrable (fun ξ ↦ ‖x_seq t ξ - xStar ξ‖ ^ 2) μΞN := by
      have hxk_star_int : Integrable (fun ξ ↦ ‖xStage k ξ - xStar ξ‖ ^ 2) μΞN := hxk_dist_int
      intro t; induction t with
      | zero => intro _; exact hxk_star_int
      | succ r ih =>
        intro hr
        have hrM : r ≤ M := Nat.lt_succ_iff.mp hr
        have ihr := ih (Nat.le_of_succ_le hr)
        have hδr := (hx_terms r hrM ihr).1
        let c : ℝ := 1 / (1 + 2 * L * τ_x)
        have hm : Measurable (fun ξ ↦ ‖x_seq (r + 1) ξ - xStar ξ‖ ^ 2) :=
          ((hx_seq_m (r + 1)).sub (hprox_cont.measurable.comp (hxStage_m k))).norm.pow_const 2
        have hdom_int : Integrable (fun ξ ↦
            4 * c ^ 2 * (‖x_seq r ξ - xStar ξ‖ ^ 2 +
              τ_x ^ 2 * (3 * ‖δx r ξ‖ ^ 2 + 3 * L ^ 2 * ‖x_seq r ξ - xStar ξ‖ ^ 2 +
                3 * L ^ 2 * (2 * RY) ^ 2) +
              (2 * L * τ_x) ^ 2 * ‖xStage k ξ - xStar ξ‖ ^ 2)) μΞN := by
          simpa only [Pi.add_apply] using
            (((ihr.add ((((hδr.const_mul 3).add (ihr.const_mul (3 * L ^ 2))).add
              (integrable_const (3 * L ^ 2 * (2 * RY) ^ 2))) |>.const_mul (τ_x ^ 2))).add
              (hxk_star_int.const_mul ((2 * L * τ_x) ^ 2)))).const_mul (4 * c ^ 2)
        refine hdom_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sapd_inner_x_step_sq_le hL htx_pos hdom hsmooth hconc hY_diff_le
          (xStage k ξ) (x_seq r ξ) (g_mid r ξ).1 (hy_seq_mem (r + 1) ξ)
    have hy_terms : ∀ t (ht : t ≤ M),
        Integrable (fun ξ ↦ ‖δy t ξ‖ ^ 2) μΞN ∧ (∫ ξ, ‖δy t ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 ∧
        Integrable (fun ξ ↦ ⟪-δy t ξ, yv t ξ - y_seq t ξ⟫_ℝ) μΞN ∧
        (∫ ξ, ⟪-δy t ξ, yv t ξ - y_seq t ξ⟫_ℝ ∂μΞN) = 0 ∧
        (t = M → Integrable (fun ξ ↦ ⟪-δy M ξ, yStage k ξ - y_seq M ξ⟫_ℝ) μΞN ∧
          (∫ ξ, ⟪-δy M ξ, yStage k ξ - y_seq M ξ⟫_ℝ ∂μΞN) = 0) := by
      intro t ht
      let sy : Fin N := ⟨idxY t, by cases t <;> dsimp [idxY, C_out] at hs₀_N ⊢ <;> omega⟩
      have hδy_eq : δy t = fun ξ ↦
          (O.eval (x_seq t ξ) (y_seq t ξ) (ξ sy)).2 - gradY P.f (x_seq t ξ) (y_seq t ξ) := by
        funext ξ; cases t with
        | zero =>
          have hqX : trajQueryX O A ((0 : Fin (K + 1)), ξ) sy = x_seq 0 ξ := by
            obtain ⟨ho, _, hp⟩ := hcnt_k ξ
            have hst_x : (stAt s₀ (by omega) ξ).xOuter = xStage k ξ := by
              dsimp only [xStage]; rw [dite_eq_left hk1]
            change (if K < (stAt s₀ (by omega) ξ).outerIdx then 0
              else if (stAt s₀ (by omega) ξ).phase = 0 then (stAt s₀ (by omega) ξ).xOuter
              else (stAt s₀ (by omega) ξ).xCur) = xStage k ξ
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho ▸ h) (Nat.not_lt.mpr hk)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hp h), hst_x]
          have hqY : trajQueryY O A ((0 : Fin (K + 1)), ξ) sy = y_seq 0 ξ := by
            obtain ⟨ho, _, hp⟩ := hcnt_k ξ
            have hst_y : (stAt s₀ (by omega) ξ).yOuter = yStage k ξ := by
              dsimp only [yStage]; rw [dite_eq_left hk1]
            change (if K < (stAt s₀ (by omega) ξ).outerIdx then 0
              else if (stAt s₀ (by omega) ξ).phase = 0 then (stAt s₀ (by omega) ξ).yOuter
              else if (stAt s₀ (by omega) ξ).phase = 1 then (stAt s₀ (by omega) ξ).yNext
              else (stAt s₀ (by omega) ξ).yCur) = yStage k ξ
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho ▸ h) (Nat.not_lt.mpr hk)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hp h), hst_y]
          have hev : (g_anchor ξ).2 = (O.eval (x_seq 0 ξ) (y_seq 0 ξ) (ξ sy)).2 := by
            dsimp only [g_anchor, histFn]; rw [runTraj_apply, hqX, hqY]
          change (g_anchor ξ).2 - gradY P.f (x_seq 0 ξ) (y_seq 0 ξ) = _; rw [hev]
        | succ r =>
          obtain ⟨_, _, q3, q4⟩ := (hunroll ξ).1 r (Nat.le_of_succ_le ht)
          have hge : g_end r ξ = runTraj O A ((0 : Fin (K + 1)), ξ) sy := by
            dsimp only [g_end, sy, idxY]; rw [dite_eq_left]
          have hev : (runTraj O A ((0 : Fin (K + 1)), ξ) sy).2 =
              (O.eval (x_seq (r + 1) ξ) (y_seq (r + 1) ξ) (ξ sy)).2 := by
            rw [runTraj_apply]; exact congrArg₂ (fun x y ↦ (O.eval x y (ξ sy)).2) q3 q4
          change (g_end r ξ).2 - gradY P.f (x_seq (r + 1) ξ) (y_seq (r + 1) ξ) = _; rw [hge, hev]
      have hres_ym : Measurable (fun ξ ↦
          (O.eval (x_seq t ξ) (y_seq t ξ) (ξ sy)).2 - gradY P.f (x_seq t ξ) (y_seq t ξ)) :=
        ((O.measurable_eval.comp (((hx_seq_m t).prodMk (hy_seq_m t)).prodMk
          (measurable_pi_apply sy))).snd).sub
          (measurable_grad_on_closed hdom (continuousOn_gradY_of_isJointlySmoothOn hsmooth)
            (hx_seq_m t) (hy_seq_m t) (hy_seq_mem t))
      have hy_inner_aux : ∀ (w : (Fin N → O.Ξ) → EuclideanSpace ℝ (Fin dy)),
          Measurable w → (∀ ξ, w ξ ∈ P.Y) →
          (∀ ξ₁ ξ₂, (∀ j : Fin N, j < sy → ξ₁ j = ξ₂ j) → w ξ₁ = w ξ₂) →
          Integrable (fun ξ ↦ ‖δy t ξ‖ ^ 2) μΞN ∧ (∫ ξ, ‖δy t ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 ∧
          Integrable (fun ξ ↦ ⟪-δy t ξ, w ξ - y_seq t ξ⟫_ℝ) μΞN ∧
          (∫ ξ, ⟪-δy t ξ, w ξ - y_seq t ξ⟫_ℝ ∂μΞN) = 0 := by
        intro w hwm hw_mem hw_lt
        have hw_int : Integrable (fun ξ ↦ ‖w ξ - y_seq t ξ‖ ^ 2) μΞN :=
          Integrable.of_bound ((hwm.sub (hy_seq_m t)).norm.pow_const 2).aestronglyMeasurable
            ((2 * RY) ^ 2) (Eventually.of_forall fun ξ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (hY_diff_le _ (hw_mem ξ) _ (hy_seq_mem t ξ)) 2)
        rw [hδy_eq]
        obtain ⟨h1, h2, h3, h4⟩ := @pi_causal_var_and_inner_zero dx dy dy N O.Ξ _ O.μΞ _ P.Y sy
          (fun x y ξ_s ↦ (O.eval x y ξ_s).2 - gradY P.f x y)
          (x_seq t) (y_seq t) (fun ξ ↦ w ξ - y_seq t ξ)
          hres_ym (hwm.sub (hy_seq_m t)) (hy_seq_mem t)
          (fun ξ₁ ξ₂ hlt ↦ hx_seq_lt t ξ₁ ξ₂ fun j hj ↦ hlt j hj)
          (fun ξ₁ ξ₂ hlt ↦ hy_seq_lt t ξ₁ ξ₂ fun j hj ↦ hlt j (by
            change j.1 < sy.1; dsimp only [sy]
            cases t with | zero => exact hj | succ r => dsimp [idxY] at hj ⊢; omega))
          (fun ξ₁ ξ₂ hlt ↦ by
            rw [hw_lt ξ₁ ξ₂ hlt, hy_seq_lt t ξ₁ ξ₂ fun j hj ↦ hlt j (by
              change j.1 < sy.1; dsimp only [sy]
              cases t with | zero => exact hj | succ r => dsimp [idxY] at hj ⊢; omega)])
          hw_int σ (fun x y hy ↦ (O.integrable_snd x y hy).sub (integrable_const _))
          (fun x y hy ↦ by
            rw [integral_sub (O.integrable_snd x y hy) (integrable_const _),
              O.unbiased_snd x y hy, integral_const]; simp)
          (fun x y hy ↦ ⟨((O.integrable_err_sq x y hy).mono'
              ((((O.measurable_eval_apply x y).snd.sub measurable_const).norm).pow_const
                2).aestronglyMeasurable
              (Eventually.of_forall fun ξ ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                linarith [sq_nonneg ‖(O.eval x y ξ).1 - gradX P.f x y‖])),
            O.variance_snd_le x hy⟩)
        have hneg_eq : (fun ξ ↦ ⟪-((O.eval (x_seq t ξ) (y_seq t ξ) (ξ sy)).2 -
            gradY P.f (x_seq t ξ) (y_seq t ξ)), w ξ - y_seq t ξ⟫_ℝ) =
            fun ξ ↦ -⟪(O.eval (x_seq t ξ) (y_seq t ξ) (ξ sy)).2 -
              gradY P.f (x_seq t ξ) (y_seq t ξ), w ξ - y_seq t ξ⟫_ℝ :=
          funext fun ξ ↦ inner_neg_left _ _
        refine ⟨h1, h2, hneg_eq ▸ h3.neg, ?_⟩
        rw [hneg_eq, integral_neg, h4, neg_zero]
      obtain ⟨h1, h2, h3, h4⟩ := hy_inner_aux (yv t) (hyv_m t) (hyv_mem t) (hyv_lt_idx t)
      obtain ⟨_, _, h3', h4'⟩ := hy_inner_aux (yStage k) (hyStage_m k) (hyStage_mem k)
        (fun ξ₁ ξ₂ hlt ↦ hyStage_lt k hk1 ξ₁ ξ₂ fun j hj ↦ hlt j (by
          change j.1 < idxY t; cases t <;> dsimp [idxY] at hj ⊢ <;> omega))
      refine ⟨h1, h2, h3, h4, fun hteq ↦ ?_⟩; subst hteq; exact ⟨h3', h4'⟩
    -- Pointwise deterministic descent inequality on Ψ
    let remRhs : (Fin N → O.Ξ) → ℝ := fun ξ ↦
      (1 / (M + 1 : ℝ)) *
        (τ_x * (∑ t ∈ Finset.range (M + 1), ‖δx t ξ‖ ^ 2) +
          58 * τ_y * (∑ t ∈ Finset.range (M + 1), ‖δy t ξ‖ ^ 2) +
          (∑ t ∈ Finset.range (M + 1), ⟪δx t ξ, xStar ξ - x_seq t ξ⟫_ℝ) +
          (∑ t ∈ Finset.range (M + 1), ⟪-δy t ξ, yv t ξ - y_seq t ξ⟫_ℝ) +
          ⟪-δy M ξ, yStage k ξ - y_seq M ξ⟫_ℝ)
    have hM_mul : 8192 ≤ μ * τ_y * (M + 1 : ℝ) := by
      have hM0 := sapdInnerSteps_mul_ge (σ := σ) hL hμ hε
      rw [sapdInnerSteps_def, Nat.cast_add_one] at hM0; exact hM0
    have hpt_rem : ∀ ξ,
        Ψ (k + 1) ξ + (1 / (16 * L)) * ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2 +
          (L / 4) * ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 ≤
          Ψ k ξ + savedX k ξ + extraG k + 5 * remRhs ξ := by
      intro ξ
      dsimp only [remRhs, δx, δy, yv, x_seq, y_seq, xStar]
      obtain ⟨hpt0, hpt_succ⟩ := sapd_outer_pointwise_step hP_in hG htx_pos hty_pos htx_le hty_le
        hty_le_tx hY_eq hbox M hM_mul (xStage k ξ) (xStage (k + 1) ξ) (yStage k ξ)
        (yStage (k + 1) ξ) (hyStage_mem k ξ) (hyStage_mem (k + 1) ξ) (g_anchor ξ)
        (fun r ↦ g_mid r ξ) (fun r ↦ g_end r ξ) (hunroll ξ).2.1 (hunroll ξ).2.2
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hst0 : stAt (0 * C_out) (by simp) ξ = sapdInitState dx dy := by
          dsimp only [stAt]
          rw [sapdRunState_eq_of_steps_eq K (M + 1) L τ_x τ_y 1 lE uE (histFn ξ)
            (Nat.zero_mul C_out) (Nat.zero_le _)]; rfl
        have hx0_0 : xStage 0 ξ = 0 := by
          dsimp only [xStage]; rw [dite_eq_left (Nat.zero_le _), hst0]; rfl
        have hy0_0 : yStage 0 ξ = 0 := by
          dsimp only [yStage]; rw [dite_eq_left (Nat.zero_le _), hst0]; rfl
        have h0 := hpt0 (hk0 ▸ hx0_0) (hk0 ▸ hy0_0)
        rw [hk0] at h0 ⊢; dsimp only [Ψ, savedX, extraG, phiInf] at h0 ⊢
        linarith only [h0]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        have hm1 := hpt_succ (xStage m ξ) (yStage m ξ)
        rw [hm] at hm1 ⊢
        dsimp only [Ψ, savedX, extraG, phiInf, Nat.succ_eq_add_one] at hm1 ⊢
        linarith only [hm1]
    -- Integrability and expectation bounds for inner-loop sums
    have hx_mem_ok : ∀ t ∈ Finset.range (M + 1),
        Integrable (fun ξ ↦ ‖δx t ξ‖ ^ 2) μΞN ∧ (∫ ξ, ‖δx t ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 ∧
        Integrable (fun ξ ↦ ⟪δx t ξ, xStar ξ - x_seq t ξ⟫_ℝ) μΞN ∧
        (∫ ξ, ⟪δx t ξ, xStar ξ - x_seq t ξ⟫_ℝ ∂μΞN) = 0 := fun t ht ↦
      hx_terms t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
        (hx_seq_int t (Nat.le_of_lt (Finset.mem_range.mp ht)))
    have hy_mem_ok : ∀ t ∈ Finset.range (M + 1),
        Integrable (fun ξ ↦ ‖δy t ξ‖ ^ 2) μΞN ∧ (∫ ξ, ‖δy t ξ‖ ^ 2 ∂μΞN) ≤ σ ^ 2 ∧
        Integrable (fun ξ ↦ ⟪-δy t ξ, yv t ξ - y_seq t ξ⟫_ℝ) μΞN ∧
        (∫ ξ, ⟪-δy t ξ, yv t ξ - y_seq t ξ⟫_ℝ ∂μΞN) = 0 := fun t ht ↦ by
      obtain ⟨a, b, c, d, _⟩ := hy_terms t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      exact ⟨a, b, c, d⟩
    have hsum_δx_int :=
      integrable_finset_sum_fn (Finset.range (M + 1)) fun t ht ↦ (hx_mem_ok t ht).1
    have hsum_δy_int :=
      integrable_finset_sum_fn (Finset.range (M + 1)) fun t ht ↦ (hy_mem_ok t ht).1
    have hsum_ix_int :=
      integrable_finset_sum_fn (Finset.range (M + 1)) fun t ht ↦ (hx_mem_ok t ht).2.2.1
    have hsum_iy_int :=
      integrable_finset_sum_fn (Finset.range (M + 1)) fun t ht ↦ (hy_mem_ok t ht).2.2.1
    have hlast_iy_int := ((hy_terms M le_rfl).2.2.2.2 rfl).1
    have hremRhs_int : Integrable remRhs μΞN :=
      ((((hsum_δx_int.const_mul _).add (hsum_δy_int.const_mul _)).add hsum_ix_int).add
        hsum_iy_int).add hlast_iy_int |>.const_mul _
    have hgrad_sq_int : Integrable (fun ξ ↦ ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2) μΞN := by
      have heq : (fun ξ ↦ ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2) =
          fun ξ ↦ (4 * L ^ 2) * ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 := funext fun ξ ↦ by
        rw [gradient_moreauEnvPhi hL hdom hsmooth hconc, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L), mul_pow]; ring
      rw [heq]; exact hxk_dist_int.const_mul _
    have hΨk1_int : Integrable (Ψ (k + 1)) μΞN := by
      refine (((hΨk_int.add hsavedX_int).add (integrable_const (extraG k))).add
        (hremRhs_int.const_mul 5)).mono'
        (hΨ_m (k + 1)).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (hΨ_nonneg (k + 1) ξ)]
      have hnn : 0 ≤ (1 / (16 * L)) * ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2 +
          (L / 4) * ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 := by positivity
      have hpt_ξ := hpt_rem ξ; linarith only [hpt_ξ, hnn]
    have hint_mono := integral_mono
      ((hΨk1_int.add (hgrad_sq_int.const_mul (1 / (16 * L)))).add (hxk_dist_int.const_mul (L / 4)))
      (((hΨk_int.add hsavedX_int).add (integrable_const (extraG k))).add (hremRhs_int.const_mul 5))
      hpt_rem
    dsimp only [Pi.add_apply] at hint_mono
    have hlhs_eq :
        (∫ ξ, Ψ (k + 1) ξ + (1 / (16 * L)) * ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2 +
          (L / 4) * ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 ∂μΞN) =
        (∫ ξ, Ψ (k + 1) ξ ∂μΞN) +
          (1 / (16 * L)) * (∫ ξ, ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2 ∂μΞN) +
          (L / 4) * (∫ ξ, ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 ∂μΞN) := by
      erw [integral_add (hΨk1_int.add (hgrad_sq_int.const_mul _)) (hxk_dist_int.const_mul _),
        integral_add hΨk1_int (hgrad_sq_int.const_mul _)]
      rw [integral_const_mul, integral_const_mul]
    have hrhs_eq : (∫ ξ, Ψ k ξ + savedX k ξ + extraG k + 5 * remRhs ξ ∂μΞN) =
        (∫ ξ, Ψ k ξ ∂μΞN) + (∫ ξ, savedX k ξ ∂μΞN) + extraG k + 5 * (∫ ξ, remRhs ξ ∂μΞN) := by
      erw [integral_add ((hΨk_int.add hsavedX_int).add (integrable_const _))
          (hremRhs_int.const_mul _),
        integral_add (hΨk_int.add hsavedX_int) (integrable_const _),
        integral_add hΨk_int hsavedX_int]
      rw [integral_const, integral_const_mul, MeasureTheory.probReal_univ, one_smul]
    have hsum_δx_le :
        (∫ ξ, ∑ t ∈ Finset.range (M + 1), ‖δx t ξ‖ ^ 2 ∂μΞN) ≤ (M + 1 : ℝ) * σ ^ 2 := by
      rw [integral_finset_sum_fn _ fun t ht ↦ (hx_mem_ok t ht).1]
      exact (Finset.sum_le_sum fun t ht ↦ (hx_mem_ok t ht).2.1).trans (by simp)
    have hsum_δy_le :
        (∫ ξ, ∑ t ∈ Finset.range (M + 1), ‖δy t ξ‖ ^ 2 ∂μΞN) ≤ (M + 1 : ℝ) * σ ^ 2 := by
      rw [integral_finset_sum_fn _ fun t ht ↦ (hy_mem_ok t ht).1]
      exact (Finset.sum_le_sum fun t ht ↦ (hy_mem_ok t ht).2.1).trans (by simp)
    have hsum_ix_zero :
        (∫ ξ, ∑ t ∈ Finset.range (M + 1), ⟪δx t ξ, xStar ξ - x_seq t ξ⟫_ℝ ∂μΞN) = 0 := by
      rw [integral_finset_sum_fn _ fun t ht ↦ (hx_mem_ok t ht).2.2.1]
      exact Finset.sum_eq_zero fun t ht ↦ (hx_mem_ok t ht).2.2.2
    have hsum_iy_zero :
        (∫ ξ, ∑ t ∈ Finset.range (M + 1), ⟪-δy t ξ, yv t ξ - y_seq t ξ⟫_ℝ ∂μΞN) = 0 := by
      rw [integral_finset_sum_fn _ fun t ht ↦ (hy_mem_ok t ht).2.2.1]
      exact Finset.sum_eq_zero fun t ht ↦ (hy_mem_ok t ht).2.2.2
    have hlast_iy_zero : (∫ ξ, ⟪-δy M ξ, yStage k ξ - y_seq M ξ⟫_ℝ ∂μΞN) = 0 :=
      ((hy_terms M le_rfl).2.2.2.2 rfl).2
    have hexp : ∫ ξ, remRhs ξ ∂μΞN = (1 / (M + 1 : ℝ)) *
        (τ_x * (∫ ξ, ∑ t ∈ Finset.range (M + 1), ‖δx t ξ‖ ^ 2 ∂μΞN) +
          58 * τ_y * (∫ ξ, ∑ t ∈ Finset.range (M + 1), ‖δy t ξ‖ ^ 2 ∂μΞN)) := by
      have hi1 := (hsum_δx_int.const_mul τ_x).add (hsum_δy_int.const_mul (58 * τ_y))
      have hi2 := hi1.add hsum_ix_int; have hi3 := hi2.add hsum_iy_int
      dsimp only [remRhs]; rw [integral_const_mul]; congr 1
      erw [integral_add hi3 hlast_iy_int, integral_add hi2 hsum_iy_int,
        integral_add hi1 hsum_ix_int,
        integral_add (hsum_δx_int.const_mul τ_x) (hsum_δy_int.const_mul (58 * τ_y))]
      rw [integral_const_mul, integral_const_mul,
        hsum_ix_zero, hsum_iy_zero, hlast_iy_zero, add_zero, add_zero, add_zero]
    have h4_rem_le : 4 * (∫ ξ, remRhs ξ ∂μΞN) ≤ ε ^ 2 / (2048 * L) :=
      hexp ▸ sapd_rem_expectation_bound hL (by positivity : (0 : ℝ) < (M + 1 : ℝ))
        htx_pos hty_pos (sapdTauX_mul_sigma_sq_le (σ := σ) hL hε)
        (sapdTauY_mul_sigma_sq_le (σ := σ) hL hε) hsum_δx_le hsum_δy_le
    have hrem_nn : 0 ≤ ∫ ξ, remRhs ξ ∂μΞN := hexp ▸ mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg htx_pos.le (integral_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    exact ⟨hΨk1_int, hgrad_sq_int,
      by linarith only [hint_mono, hlhs_eq, hrhs_eq, h4_rem_le, hrem_nn]⟩
  have hΨ0_le : ∀ ξ, Ψ 0 ξ ≤ G := fun ξ ↦ by
    have hst0 : stAt (0 * C_out) (by simp) ξ = sapdInitState dx dy := by
      dsimp only [stAt]
      rw [sapdRunState_eq_of_steps_eq K (M + 1) L τ_x τ_y 1 lE uE (histFn ξ)
        (Nat.zero_mul C_out) (Nat.zero_le _)]; rfl
    have hx0 : xStage 0 ξ = 0 := by
      dsimp only [xStage]; rw [dite_eq_left (Nat.zero_le _), hst0]; rfl
    have hsub := primalFun_sub_moreauEnvPhi_ge hL hdom hsmooth hconc 0
    have hnn : 0 ≤ (L / 2) * ‖(0 : EuclideanSpace ℝ (Fin dx)) - proxPhi P L 0‖ ^ 2 := by positivity
    dsimp only [Ψ]; rw [hx0]; linarith only [hsub, hnn, hgap0]
  have hΨ0_int : Integrable (Ψ 0) μΞN :=
    Integrable.of_bound (hΨ_m 0).aestronglyMeasurable G
      (Eventually.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (hΨ_nonneg 0 ξ)]; exact hΨ0_le ξ)
  have hiter_int : ∀ k (hk : k ≤ K + 1), Integrable (Ψ k) μΞN := by
    intro k; induction k with
    | zero => intro _; exact hΨ0_int
    | succ m ih =>
      intro hm; exact (hstep_ind m (Nat.lt_succ_iff.mp hm) (ih (Nat.le_of_succ_le hm))).1
  let seqΨ : ℕ → ℝ := fun k ↦ ∫ ξ, Ψ k ξ ∂μΞN
  let seqD : ℕ → ℝ := fun k ↦ (L / 4) * (∫ ξ, ‖xStage k ξ - proxPhi P L (xStage k ξ)‖ ^ 2 ∂μΞN)
  rw [show xK = xStage from rfl]
  have hsum_le := Finset.sum_le_sum fun k hk ↦
    (hstep_ind k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      (hiter_int k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))).2.2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have htel : (∑ k ∈ Finset.range (K + 1), seqΨ (k + 1)) + seqΨ 0 =
      (∑ k ∈ Finset.range (K + 1), seqΨ k) + seqΨ (K + 1) := by
    rw [← Finset.sum_range_succ' seqΨ (K + 1), Finset.sum_range_succ]
  dsimp only [seqΨ] at htel
  have hsaved_le :
      (∑ k ∈ Finset.range (K + 1), ∫ ξ, savedX k ξ ∂μΞN) ≤ ∑ k ∈ Finset.range (K + 1), seqD k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_congr rfl (fun m _ ↦ integral_const_mul (L / 4) _ :
        ∀ m ∈ Finset.range K, (∫ ξ, savedX (m + 1) ξ ∂μΞN) = seqD m)]
    have hs0 : (∫ ξ, savedX 0 ξ ∂μΞN) = 0 := by simp [savedX]
    have hDK_nn : 0 ≤ seqD K := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hs0]; linarith only [hDK_nn]
  have hextra_eq : ∑ k ∈ Finset.range (K + 1), extraG k = (15 / 1024 : ℝ) * G := by
    rw [Finset.sum_range_succ']; simp [extraG]
  have hseq0 : seqΨ 0 ≤ G := (integral_mono hΨ0_int (integrable_const _) hΨ0_le).trans (by simp)
  have hseqK1 : 0 ≤ seqΨ (K + 1) := integral_nonneg fun ξ ↦ hΨ_nonneg (K + 1) ξ
  have hK_ge : 32 * L * G ≤ (K + 1 : ℝ) * ε ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity)).mp (sapdOuterSteps_ge L G ε)
    linarith only [h1, (by ring : (K + 1 : ℝ) * ε ^ 2 = (K : ℝ) * ε ^ 2 + ε ^ 2), sq_nonneg ε]
  let S := ∑ k ∈ Finset.range (K + 1), (∫ ξ, ‖∇ (moreauEnvPhi P L) (xStage k ξ)‖ ^ 2 ∂μΞN)
  have htot_bd : (1 / (16 * L)) * S ≤
      (1039 / 1024 : ℝ) * G + (K + 1 : ℝ) * (5 * (ε ^ 2 / (2048 * L))) := by
    have hcast : ((K + 1 : ℕ) : ℝ) = (K + 1 : ℝ) := by push_cast; ring
    rw [hcast, hextra_eq] at hsum_le; linarith only [hsum_le, htel, hsaved_le, hseq0, hseqK1]
  have hmul_16L : S ≤
      (16 * L) * ((1039 / 1024 : ℝ) * G + (K + 1 : ℝ) * (5 * (ε ^ 2 / (2048 * L)))) := by
    have h0 := mul_le_mul_of_nonneg_left htot_bd (by positivity : 0 ≤ 16 * L)
    rwa [show (16 * L) * ((1 / (16 * L)) * S) = S by field_simp] at h0
  have hrhs_le : (16 * L) * ((1039 / 1024 : ℝ) * G + (K + 1 : ℝ) * (5 * (ε ^ 2 / (2048 * L)))) ≤
      (K + 1 : ℝ) * ε ^ 2 := by
    have h1 : (16 * L) * ((1039 / 1024 : ℝ) * G) = (1039 / 64 : ℝ) * L * G := by ring
    have h3 : (16 * L) * ((K + 1 : ℝ) * (5 * (ε ^ 2 / (2048 * L)))) =
        (5 / 128 : ℝ) * ((K + 1 : ℝ) * ε ^ 2) := by field_simp; norm_num
    have h4 := mul_add (16 * L) ((1039 / 1024 : ℝ) * G) ((K + 1 : ℝ) * (5 * (ε ^ 2 / (2048 * L))))
    linarith only [(by positivity : 0 ≤ L * G), h1, h3, h4, hK_ge,
      (by positivity : 0 ≤ (K + 1 : ℝ) * ε ^ 2)]
  exact ⟨fun k hk ↦ (hstep_ind k hk (hiter_int k (Nat.le_succ_of_le hk))).2.1,
    by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith only [hmul_16L, hrhs_le]⟩
end OuterDescent
/-! ### 3. SAPD+ Moreau-Envelope Stationarity and Worst-Case Complexity Upper Bounds -/
/-- **SAPD+ Moreau-envelope stationarity upper bound**: for every `P ∈ InClassM L μ G` and
variance-`σ ^ 2` oracle `O`,
`sapdPlusAlg` with budget `sapdPlusCallBudget L μ G σ ε` satisfies `𝔼[‖∇Φ_{1/(2L)}(x̂^N)‖] ≤ ε`. -/
theorem sapdPlusAlg_expectedEnvGradNorm_le {dx dy : ℕ} {P : MinimaxProblem dx dy}
    {L μ G σ ε : ℝ} (hP : InClassM L μ G P) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (O : StochOracle P σ) :
    expectedEnvGradNorm L O
      (sapdPlusAlg (sapdPlusCallBudget L μ G σ ε) hP.2.2.2.2.2.1 L μ G σ ε) ≤
      ENNReal.ofReal ε := by
  have hL : 0 < L := hP.1.trans_le hP.2.1; have hdom := hP.2.2.1
  have hsmooth := hP.2.2.2.1; have hconc := hP.2.2.2.2.1
  rw [expectedEnvGradNorm_le_ofReal_iff hL hdom hsmooth hconc hε.le O]
  let K : ℕ := sapdOuterSteps L G ε; let M : ℕ := Nat.ceil (8192 / (μ * sapdTauY L σ ε))
  let N : ℕ := sapdPlusCallBudget L μ G σ ε
  let A := sapdPlusAlg (dx := dx) (dy := dy) N hP.2.2.2.2.2.1 L μ G σ ε
  let lE := sapdBoxLower hP.2.2.2.2.2.1; let uE := sapdBoxUpper hP.2.2.2.2.2.1
  let τ_x := sapdTauX L σ ε; let τ_y := sapdTauY L σ ε
  let μΞN : Measure (Fin N → O.Ξ) := Measure.pi fun _ : Fin N ↦ O.μΞ
  let xK := sapdStageX K M L τ_x τ_y lE uE O A (0 : Fin (K + 1)) rfl
  let gNorm : A.Ω₀ × (Fin N → O.Ξ) → ℝ := fun ω ↦ ‖∇ (moreauEnvPhi P L) (trajOutput O A ω)‖
  let gn : ℕ → (Fin N → O.Ξ) → ℝ := fun k ξ ↦ ‖∇ (moreauEnvPhi P L) (xK k ξ)‖
  have hgNorm_m : Measurable gNorm :=
    ((continuous_gradient_moreauEnvPhi hL hdom hsmooth hconc).measurable.comp
      (measurable_trajOutput O A)).norm
  have hout_eq : ∀ (J : Fin (K + 1)) (ξ : Fin N → O.Ξ), trajOutput O A (J, ξ) = xK J.1 ξ := by
    intro J ξ; have hJ_le : J.1 ≤ K + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp J.2)
    have htraj := runTraj_sapdPlusAlg_fst_eq O hP.2.2.2.2.2.1 L μ G σ ε J (0 : Fin (K + 1)) ξ
    have hspec := sapdStageState_spec K M L τ_x τ_y lE uE (runTraj O A ((0 : Fin (K + 1)), ξ))
      le_rfl (K + 1) le_rfl
    have hstN :
        sapdRunState K (M + 1) L τ_x τ_y 1 lE uE N (runTraj O A ((0 : Fin (K + 1)), ξ)) =
        sapdStageState K M L τ_x τ_y lE uE (runTraj O A ((0 : Fin (K + 1)), ξ)) (K + 1) le_rfl :=
      rfl
    change (sapdRunState K (sapdInnerSteps L μ σ ε) L τ_x τ_y (sapdTheta L μ σ ε) lE uE N
      (runTraj O A (J, ξ))).outerHist J.1 = xK J.1 ξ
    rw [show sapdInnerSteps L μ σ ε = M + 1 from rfl, show sapdTheta L μ σ ε = 1 from rfl,
      htraj, hstN, hspec.2.2.2.2 J.1 hJ_le]
    dsimp only [xK, sapdStageX]; rw [dite_eq_left hJ_le]; rfl
  have hslice_eq : ∀ (k : Fin (K + 1)) (ξ : Fin N → O.Ξ), gn k.1 ξ = gNorm (k, ξ) :=
    fun k ξ ↦ by dsimp only [gn, gNorm]; rw [hout_eq k ξ]
  have hslice_m : ∀ k : Fin (K + 1), Measurable (gn k.1) := fun k ↦ by
    rw [show gn k.1 = fun ξ ↦ gNorm (k, ξ) from funext (hslice_eq k)]
    exact hgNorm_m.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hslice_sq_int, hsq_avg⟩ := sapd_outer_average_grad_sq_le hP hG hσ hε O
  have hslice_int : ∀ k : Fin (K + 1), Integrable (gn k.1) μΞN := fun k ↦ by
    refine (((integrable_const (1 : ℝ)).add
      (hslice_sq_int k.1 (Nat.lt_succ_iff.mp k.2))).const_mul (1 / 2)).mono'
      (hslice_m k).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (gn k.1 ξ - 1)]
  have hgNorm_int : Integrable gNorm (trajMeasure O A) := by
    rw [trajMeasure_def, integrable_prod_iff hgNorm_m.aestronglyMeasurable]
    have _ : Finite A.Ω₀ := inferInstanceAs (Finite (Fin (K + 1)))
    have _ : MeasurableSingletonClass A.Ω₀ :=
      inferInstanceAs (MeasurableSingletonClass (Fin (K + 1)))
    refine ⟨Eventually.of_forall fun k : Fin (K + 1) ↦ ?_, Integrable.of_finite⟩
    rw [show (fun ξ ↦ gNorm (k, ξ)) = gn k.1 from funext fun ξ ↦ (hslice_eq k ξ).symm]
    exact hslice_int k
  let μ₀ : Measure (Fin (K + 1)) := Measure.uniformOfFinset (Finset.univ : Finset (Fin (K + 1)))
  have _ : IsProbabilityMeasure μ₀ := A.instIsProbabilityMeasure
  let sliceMean : Fin (K + 1) → ℝ := fun k ↦ ∫ ξ, gn k.1 ξ ∂μΞN
  have htot_eq : ∫ ω, gNorm ω ∂(trajMeasure O A) = ∫ k : Fin (K + 1), sliceMean k ∂μ₀ := by
    rw [trajMeasure_def, integral_prod gNorm hgNorm_int]
    exact integral_congr_ae (Eventually.of_forall fun k : Fin (K + 1) ↦ by
      dsimp only [sliceMean, gNorm]; simp_rw [hout_eq k]; rfl)
  have hsq_le : (∫ ω, gNorm ω ∂(trajMeasure O A)) ^ 2 ≤ ε ^ 2 := by
    calc (∫ ω, gNorm ω ∂(trajMeasure O A)) ^ 2 = (∫ k : Fin (K + 1), sliceMean k ∂μ₀) ^ 2 := by
          rw [htot_eq]
      _ ≤ ∫ k : Fin (K + 1), sliceMean k ^ 2 ∂μ₀ :=
          sq_integral_le_integral_sq_prob Integrable.of_finite Integrable.of_finite
      _ = (1 / (K + 1 : ℝ)) * ∑ k : Fin (K + 1), sliceMean k ^ 2 := by
          rw [integral_fintype_uniformOfFinset]; simp [Fintype.card_fin]
      _ ≤ (1 / (K + 1 : ℝ)) * ∑ k : Fin (K + 1), ∫ ξ, gn k.1 ξ ^ 2 ∂μΞN :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ sq_integral_le_integral_sq_prob
            (hslice_int k) (hslice_sq_int k.1 (Nat.lt_succ_iff.mp k.2))) (by positivity)
      _ = (1 / (K + 1 : ℝ)) * ∑ k ∈ Finset.range (K + 1), ∫ ξ, gn k ξ ^ 2 ∂μΞN := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ξ, gn k ξ ^ 2 ∂μΞN)]
      _ ≤ ε ^ 2 := hsq_avg
  have hmean_nonneg : 0 ≤ ∫ ω, gNorm ω ∂(trajMeasure O A) := integral_nonneg fun _ ↦ norm_nonneg _
  exact ⟨hgNorm_int, by nlinarith [sq_nonneg ((∫ ω, gNorm ω ∂(trajMeasure O A)) - ε)]⟩
/-- **Worst-case Moreau-envelope oracle complexity upper bound over `InClassM L μ G`**: for `0 ≤
G`, `0 ≤ σ`, `0 < ε`,
`worstCaseEnvComplexity (InClassM L μ G) L σ ε ≤ (sapdPlusCallBudget L μ G σ ε : ℕ∞)`. -/
theorem worstCaseEnvComplexity_inClassM_le {L μ G σ ε : ℝ}
    (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    worstCaseEnvComplexity (InClassM L μ G) L σ ε ≤ (sapdPlusCallBudget L μ G σ ε : ℕ∞) :=
  worstCaseEnvComplexity_le_of_achievable fun _ _ _ ⟨_, hf₀⟩ ↦
    ⟨sapdPlusAlg (sapdPlusCallBudget L μ G σ ε) hf₀.2.2.2.2.2.1 L μ G σ ε,
      fun _ hf O ↦ sapdPlusAlg_expectedEnvGradNorm_le hf hG hσ hε O⟩
end Papers.arxiv_2609_30877
