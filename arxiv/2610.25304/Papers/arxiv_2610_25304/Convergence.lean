module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Lodhi, "Variance Reduction Note 2:
   The Convergence of SPIDER", arXiv:2610.25304, https://arxiv.org/abs/2610.25304v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25304.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Convergence Proof of SPIDER-SFO: Error Accumulation, Descent, and Expected Stationarity

This module formalizes Section 3 of Alina Lodhi, *"Variance Reduction Note 2: The Convergence of
SPIDER"* (`arXiv:2610.25304v1`):

1. Conditional expectation disintegration for fresh independent sample batches and i.i.d.
   mini-batch variance reduction bounds.
2. **Lemma 1 (`lem:error`, `eq:error`)**: epochwise mean-square estimation error recursion
   `Q_t ≤ ν^2 + (L^2 / b) ∑_{k=s+1}^t E‖x_k - x_{k-1}‖^2 ≤ ν^2 + q δ^2 / b`.
3. **Lemma 2 (`lem:descent`, `eq:descent`)**: one-step expected descent under the clipped
   normalized update when `Q_t ≤ δ^2`:
   `E[F(x_{t+1})] ≤ E[F(x_t)] - (δ / (4 L)) E‖v_t‖ + δ^2 / (2 L)`.
4. **Theorem 1 (`thm:main`, `eq:rate`, `eq:target`)**: expected first-order stationarity rate
   `E‖∇F(x_R)‖ ≤ 4 L Δ / (δ T) + 3 δ` and `ε`-stationarity guarantee `E‖∇F(x_R)‖ ≤ ε` for
   `δ = ε / 4` and `T = max {1, ⌈4 L Δ / δ^2⌉}`.

## Main declarations

* `Papers.arxiv_2610_25304.IsIndependentBatchStream`: filtration-adapted i.i.d. sample-batch
  stream assumption (`ass:oracle`).
* `Papers.arxiv_2610_25304.spiderErrorMeanSq`,
  `Papers.arxiv_2610_25304.spiderRefreshVarianceBound`: mean-square estimation error `Q_t`
  and refresh variance bound `ν^2`.
* `Papers.arxiv_2610_25304.lemma1_error_accumulation`: Lemma 1 (`lem:error`, `eq:error`).
* `Papers.arxiv_2610_25304.pointwise_spider_descent`,
  `Papers.arxiv_2610_25304.lemma2_descent`: Lemma 2 (`lem:descent`, `eq:descent`).
* `Papers.arxiv_2610_25304.spiderTargetSteps`,
  `Papers.arxiv_2610_25304.theorem1_expected_stationarity`,
  `Papers.arxiv_2610_25304.theorem1_expected_stationarity_prod`,
  `Papers.arxiv_2610_25304.theorem1_target_accuracy`: Theorem 1 (`thm:main`, `eq:rate`,
  `eq:target`).

## Source correspondence

From `main.tex` (`arXiv:2610.25304v1`):

* Section 2 (`ass:oracle`, line 85): `IsIndependentBatchStream`.
* Section 3 (`lem:error`, `eq:error`, lines 127–163): `spiderErrorMeanSq`,
  `spiderRefreshVarianceBound`, `lemma1_error_accumulation`.
* Section 3 (`lem:descent`, `eq:descent`, lines 165–191): `pointwise_spider_descent`,
  `lemma2_descent`.
* Section 3 (`thm:main`, `eq:rate`, `eq:target`, lines 193–218): `spiderTargetSteps`,
  `theorem1_expected_stationarity`, `theorem1_expected_stationarity_prod`,
  `theorem1_target_accuracy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2610_25304

/-! ### Independent batch stream predicate and helper disintegration lemmas -/

section BatchStream

variable {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Filtration-adapted i.i.d. batch-sample stream (`ass:oracle`): at each step `t`, the batch
`ξ t : Fin κ → Ω → Ξ` is `ℱ (t + 1)`-measurable, independent of the past σ-algebra `ℱ t`,
mutually independent across batch indices `i : Fin κ`, and has component law `μ`. -/
def IsIndependentBatchStream (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μ : Measure Ξ)
    {κ : ℕ} (ξ : ℕ → Fin κ → Ω → Ξ) : Prop :=
  (∀ t : ℕ, ∀ i : Fin κ, Measurable[ℱ (t + 1)] (ξ t i)) ∧
    (∀ t : ℕ, Indep (ℱ t) (MeasurableSpace.comap (fun ω (i : Fin κ) ↦ ξ t i ω) inferInstance) P) ∧
    (∀ t : ℕ, iIndepFun (fun i : Fin κ ↦ ξ t i) P) ∧
    ∀ t : ℕ, ∀ i : Fin κ, P.map (ξ t i) = μ

/-- Characterization of `IsIndependentBatchStream`. -/
@[simp, grind =]
theorem isIndependentBatchStream_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {μ : Measure Ξ}
    {κ : ℕ} {ξ : ℕ → Fin κ → Ω → Ξ} :
    IsIndependentBatchStream ℱ P μ ξ ↔
      (∀ t : ℕ, ∀ i : Fin κ, Measurable[ℱ (t + 1)] (ξ t i)) ∧
        (∀ t : ℕ, Indep (ℱ t)
          (MeasurableSpace.comap (fun ω (i : Fin κ) ↦ ξ t i ω) inferInstance) P) ∧
        (∀ t : ℕ, iIndepFun (fun i : Fin κ ↦ ξ t i) P) ∧
        ∀ t : ℕ, ∀ i : Fin κ, P.map (ξ t i) = μ :=
  Iff.rfl

private lemma IsIndependentBatchStream.measurable_tuple {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {μ : Measure Ξ} {κ : ℕ} {ξ : ℕ → Fin κ → Ω → Ξ}
    (h : IsIndependentBatchStream ℱ P μ ξ) (t : ℕ) :
    Measurable (fun ω (i : Fin κ) ↦ ξ t i ω) :=
  measurable_pi_iff.mpr fun i ↦ (h.1 t i).mono (ℱ.le (t + 1)) le_rfl

private lemma IsIndependentBatchStream.map_tuple_eq_pi {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Ξ} {κ : ℕ} {ξ : ℕ → Fin κ → Ω → Ξ}
    (h : IsIndependentBatchStream ℱ P μ ξ) (t : ℕ) :
    P.map (fun ω (i : Fin κ) ↦ ξ t i ω) = Measure.pi (fun _ : Fin κ ↦ μ) := by
  have hm : ∀ i : Fin κ, AEMeasurable (ξ t i) P := fun i ↦
    ((h.1 t i).mono (ℱ.le (t + 1)) le_rfl).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp (h.2.2.1 t)]
  exact congrArg Measure.pi (funext fun i ↦ h.2.2.2 t i)

private lemma IsIndependentBatchStream.indep_coord {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {μ : Measure Ξ} {κ : ℕ} {ξ : ℕ → Fin κ → Ω → Ξ}
    (h : IsIndependentBatchStream ℱ P μ ξ) (t : ℕ) (i : Fin κ) :
    Indep (ℱ t) (MeasurableSpace.comap (ξ t i) inferInstance) P := by
  have hle : MeasurableSpace.comap (ξ t i) inferInstance ≤
      MeasurableSpace.comap (fun ω (j : Fin κ) ↦ ξ t j ω) inferInstance := by
    have hcomp : (ξ t i) = (fun f : Fin κ → Ξ ↦ f i) ∘ (fun ω (j : Fin κ) ↦ ξ t j ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
  exact indep_of_indep_of_le_right (h.2.1 t) hle

end BatchStream

section Disintegration

private lemma integral_comp_of_indep {Ω α β V : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → α} (hY : Measurable Y)
    {X : Ω → β} (hX : Measurable X)
    (hind : IndepFun Y X P)
    {Φ : α → β → V} (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (hint : Integrable (fun ω ↦ Φ (Y ω) (X ω)) P) :
    ∫ ω, Φ (Y ω) (X ω) ∂P = ∫ ω, (∫ z, Φ (Y ω) z ∂(P.map X)) ∂P := by
  set ν : Measure β := P.map X
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap : P.map (fun ω ↦ (Y ω, X ω)) = (P.map Y).prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mp hind
  have hint_prod : Integrable (Function.uncurry Φ) ((P.map Y).prod ν) := by
    rw [← hmap]
    exact (integrable_map_measure hΦ.aestronglyMeasurable
      (hY.prodMk hX).aemeasurable).mpr hint
  have hLHS : ∫ ω, Φ (Y ω) (X ω) ∂P = ∫ q, Function.uncurry Φ q ∂((P.map Y).prod ν) := by
    rw [← hmap]
    exact (integral_map (hY.prodMk hX).aemeasurable hΦ.aestronglyMeasurable).symm
  have hRHS : ∫ ω, (∫ z, Φ (Y ω) z ∂ν) ∂P = ∫ q, Function.uncurry Φ q ∂((P.map Y).prod ν) := by
    rw [integral_prod _ hint_prod]
    exact (integral_map hY.aemeasurable
      hΦ.integral_prod_right'.aestronglyMeasurable).symm
  exact hLHS.trans hRHS.symm

private lemma condExp_comp_of_indep {Ω α β V : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ)
    {Y : Ω → α} (hY : Measurable[ℱ k] Y)
    {X : Ω → β} (hX : Measurable X)
    (hind : Indep (ℱ k) (MeasurableSpace.comap X inferInstance) P)
    {Φ : α → β → V} (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (hint : Integrable (fun ω ↦ Φ (Y ω) (X ω)) P) :
    P[fun ω ↦ Φ (Y ω) (X ω) | ℱ k] =ᵐ[P] fun ω ↦ ∫ z, Φ (Y ω) z ∂(P.map X) := by
  set ν : Measure β := P.map X
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hY_meas : Measurable[mΩ] Y := hY.mono (ℱ.le k) le_rfl
  have hind_YX : IndepFun Y X P := indep_of_indep_of_le_left hind hY.comap_le
  have hmap_YX : P.map (fun ω ↦ (Y ω, X ω)) = (P.map Y).prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hX.aemeasurable).mp hind_YX
  have hint_prod : Integrable (Function.uncurry Φ) ((P.map Y).prod ν) := by
    rw [← hmap_YX]
    exact (integrable_map_measure hΦ.aestronglyMeasurable
      (hY_meas.prodMk hX).aemeasurable).mpr hint
  have hint_left : Integrable (fun y ↦ ∫ z, Φ y z ∂ν) (P.map Y) := hint_prod.integral_prod_left
  have hint_rhs : Integrable (fun ω ↦ ∫ z, Φ (Y ω) z ∂ν) P :=
    (integrable_map_measure hint_left.aestronglyMeasurable hY_meas.aemeasurable).mp hint_left
  have hsm_rhs : StronglyMeasurable[ℱ k] (fun ω ↦ ∫ z, Φ (Y ω) z ∂ν) :=
    hΦ.integral_prod_right'.comp_measurable hY
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hint
    (fun s _ _ ↦ hint_rhs.integrableOn (s := s))
    (fun s hs _ ↦ ?_) hsm_rhs.aestronglyMeasurable).symm
  obtain ⟨W, hW_def⟩ :
      ∃ f : Ω → ℝ × α, f = fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, Y ω) := ⟨_, rfl⟩
  have hW : Measurable[ℱ k] W := by
    rw [hW_def]
    exact (measurable_const.indicator hs).prodMk hY
  have hW_meas : Measurable[mΩ] W := hW.mono (ℱ.le k) le_rfl
  have hind_WX : IndepFun W X P := indep_of_indep_of_le_left hind hW.comap_le
  obtain ⟨Ψ, hΨ_def⟩ :
      ∃ f : (ℝ × α) → β → V, f = fun p z ↦ p.1 • Φ p.2 z := ⟨_, rfl⟩
  have hΨ_sm : StronglyMeasurable (Function.uncurry Ψ) := by
    have hcomp : Function.uncurry Ψ =
        fun q : (ℝ × α) × β ↦ q.1.1 • Function.uncurry Φ (q.1.2, q.2) := by
      ext q; rw [hΨ_def]; rfl
    rw [hcomp]
    exact (stronglyMeasurable_id.comp_measurable (measurable_fst.comp measurable_fst)).smul
      (hΦ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hΨ_omega : (fun ω ↦ Ψ (W ω) (X ω)) = s.indicator (fun ω ↦ Φ (Y ω) (X ω)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hΨ_def, hW_def, hω]
  have hint_Ψ_omega : Integrable (fun ω ↦ Ψ (W ω) (X ω)) P := by
    rw [hΨ_omega]
    exact hint.indicator (ℱ.le k s hs)
  have hcomp := integral_comp_of_indep hW_meas hX hind_WX hΨ_sm hint_Ψ_omega
  have hinner_eq : (fun ω ↦ ∫ z, Ψ (W ω) z ∂ν) =
      s.indicator (fun ω ↦ ∫ z, Φ (Y ω) z ∂ν) := by
    ext ω
    simp only [hΨ_def, integral_smul]
    by_cases hω : ω ∈ s <;> simp [hW_def, hω]
  rw [← integral_indicator (ℱ.le k s hs), ← integral_indicator (ℱ.le k s hs), ← hΨ_omega,
    ← hinner_eq]
  exact hcomp.symm

private lemma integrable_inner_of_memLp {Ω₀ E : Type*} {m₀ : MeasurableSpace Ω₀}
    {μ₀ : Measure Ω₀} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Ω₀ → E} (hU : MemLp U 2 μ₀) (hV : MemLp V 2 μ₀) :
    Integrable (fun z ↦ ⟪U z, V z⟫) μ₀ := by
  have hdom : Integrable (fun z ↦ (‖U z‖ ^ 2 + ‖V z‖ ^ 2) / 2) μ₀ :=
    ((hU.integrable_norm_pow (by norm_num)).add (hV.integrable_norm_pow (by norm_num))).div_const 2
  refine hdom.mono' ((hU.aestronglyMeasurable).inner hV.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (U z) (V z)
  nlinarith [sq_nonneg (‖U z‖ - ‖V z‖)]

private lemma integral_inner_eq_zero_of_indepFun {Ω₀ E : Type*} {m₀ : MeasurableSpace Ω₀}
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Ω₀ → E} (hU : MemLp U 2 μ₀) (hV : MemLp V 2 μ₀)
    (hind : IndepFun U V μ₀) (hV_zero : ∫ z, V z ∂μ₀ = 0) :
    ∫ z, ⟪U z, V z⟫ ∂μ₀ = 0 := by
  have hinner_cont : Continuous (fun p : E × E ↦ ⟪p.1, p.2⟫) := continuous_inner
  have hmap : μ₀.map (fun z ↦ (U z, V z)) = (μ₀.map U).prod (μ₀.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hind
  have hint_prod : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) ((μ₀.map U).prod (μ₀.map V)) := by
    rw [← hmap]
    exact (integrable_map_measure hinner_cont.aestronglyMeasurable
      (hU.aemeasurable.prodMk hV.aemeasurable)).mpr (integrable_inner_of_memLp hU hV)
  have heq : ∫ z, ⟪U z, V z⟫ ∂μ₀ =
      ∫ p : E × E, ⟪p.1, p.2⟫ ∂((μ₀.map U).prod (μ₀.map V)) := by
    rw [← hmap]
    exact (integral_map (hU.aemeasurable.prodMk hV.aemeasurable)
      hinner_cont.aestronglyMeasurable).symm
  rw [heq, integral_prod _ hint_prod]
  have hinner_zero : ∀ x : E, ∫ y : E, ⟪x, y⟫ ∂(μ₀.map V) = 0 := fun x ↦ by
    have hcomm := (innerSL ℝ x).integral_comp_comm
      ((integrable_map_measure aestronglyMeasurable_id hV.aemeasurable).mpr
        (hV.integrable one_le_two))
    have hV_map : ∫ y : E, y ∂(μ₀.map V) = 0 := by
      change ∫ y : E, id y ∂(μ₀.map V) = 0
      rw [integral_map hV.aemeasurable aestronglyMeasurable_id]
      exact hV_zero
    simp only [innerSL_apply_apply, id_eq] at hcomm
    rw [hcomm, hV_map, inner_zero_right]
  simp [hinner_zero]

private lemma integral_pi_miniBatch_mean_zero {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] (κ : ℕ) {u : Ξ → E}
    (hu_L2 : MemLp u 2 μ) (hu_zero : ∫ ξ₀, u ξ₀ ∂μ = 0) :
    ∫ z : Fin κ → Ξ, (κ : ℝ)⁻¹ • ∑ i : Fin κ, u (z i) ∂(Measure.pi (fun _ : Fin κ ↦ μ)) = 0 := by
  set πμ : Measure (Fin κ → Ξ) := Measure.pi (fun _ : Fin κ ↦ μ)
  have hcoord_int : ∀ i : Fin κ, Integrable (fun z : Fin κ → Ξ ↦ u (z i)) πμ := fun i ↦
    (measurePreserving_eval (fun _ : Fin κ ↦ μ) i).integrable_comp_of_integrable
      (hu_L2.integrable one_le_two)
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  have hterm : ∀ i : Fin κ, ∫ z : Fin κ → Ξ, u (z i) ∂πμ = 0 := fun i ↦ by
    have hmap_eval : πμ.map (Function.eval i) = μ :=
      (measurePreserving_eval (fun _ : Fin κ ↦ μ) i).map_eq
    have hu_aesm : AEStronglyMeasurable u (πμ.map (Function.eval i)) := by
      rw [hmap_eval]; exact hu_L2.aestronglyMeasurable
    have h0 := hu_zero
    rw [← hmap_eval, integral_map (measurable_pi_apply i).aemeasurable hu_aesm] at h0
    exact h0
  simp [hterm]

private lemma integral_pi_norm_miniBatch_sq_le {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] (κ : ℕ) {u : Ξ → E} {C : ℝ}
    (hu_L2 : MemLp u 2 μ) (hu_zero : ∫ ξ₀, u ξ₀ ∂μ = 0)
    (hu_var : ∫ ξ₀, ‖u ξ₀‖ ^ 2 ∂μ ≤ C) :
    ∫ z : Fin κ → Ξ, ‖(κ : ℝ)⁻¹ • ∑ i : Fin κ, u (z i)‖ ^ 2
        ∂(Measure.pi (fun _ : Fin κ ↦ μ)) ≤
      (κ : ℝ)⁻¹ * C := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  · set πμ : Measure (Fin κ → Ξ) := Measure.pi (fun _ : Fin κ ↦ μ)
    have hcoord_L2 : ∀ i : Fin κ, MemLp (fun z : Fin κ → Ξ ↦ u (z i)) 2 πμ := fun i ↦ by
      have hmap_eval : πμ.map (Function.eval i) = μ :=
        (measurePreserving_eval (fun _ : Fin κ ↦ μ) i).map_eq
      have hu_map : MemLp u 2 (πμ.map (Function.eval i)) := by
        rwa [hmap_eval]
      exact (memLp_map_measure_iff hu_map.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hu_map
    have hcoord_zero : ∀ i : Fin κ, ∫ z : Fin κ → Ξ, u (z i) ∂πμ = 0 := fun i ↦ by
      have hmap_eval : πμ.map (Function.eval i) = μ :=
        (measurePreserving_eval (fun _ : Fin κ ↦ μ) i).map_eq
      have hu_aesm : AEStronglyMeasurable u (πμ.map (Function.eval i)) := by
        rw [hmap_eval]; exact hu_L2.aestronglyMeasurable
      have h0 := hu_zero
      rw [← hmap_eval, integral_map (measurable_pi_apply i).aemeasurable hu_aesm] at h0
      exact h0
    have hcoord_var : ∀ i : Fin κ, ∫ z : Fin κ → Ξ, ‖u (z i)‖ ^ 2 ∂πμ ≤ C := fun i ↦ by
      have hmap_eval : πμ.map (Function.eval i) = μ :=
        (measurePreserving_eval (fun _ : Fin κ ↦ μ) i).map_eq
      have hu_sq_aesm :
          AEStronglyMeasurable (fun ξ₀ ↦ ‖u ξ₀‖ ^ 2) (πμ.map (Function.eval i)) := by
        rw [hmap_eval]
        exact (hu_L2.integrable_norm_pow (by norm_num)).aestronglyMeasurable
      have hv := hu_var
      rw [← hmap_eval, integral_map (measurable_pi_apply i).aemeasurable hu_sq_aesm] at hv
      exact hv
    have hcoord_indep : iIndepFun (fun (i : Fin κ) (z : Fin κ → Ξ) ↦ u (z i)) πμ :=
      iIndepFun_pi fun i ↦ hu_L2.aemeasurable
    have hinner_int : ∀ i j : Fin κ, Integrable (fun z : Fin κ → Ξ ↦ ⟪u (z i), u (z j)⟫) πμ :=
      fun i j ↦ integrable_inner_of_memLp (hcoord_L2 i) (hcoord_L2 j)
    have hexpand :
        (fun z : Fin κ → Ξ ↦ ‖∑ i : Fin κ, u (z i)‖ ^ 2) =
          fun z : Fin κ → Ξ ↦ ∑ i : Fin κ, ∑ j : Fin κ, ⟪u (z i), u (z j)⟫ := by
      ext z
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    have hsum_int :
        ∫ z : Fin κ → Ξ, ‖∑ i : Fin κ, u (z i)‖ ^ 2 ∂πμ =
          ∑ i : Fin κ, ∑ j : Fin κ, ∫ z : Fin κ → Ξ, ⟪u (z i), u (z j)⟫ ∂πμ := by
      rw [hexpand, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hinner_int i j]
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun j _ ↦ hinner_int i j
    have hsum_le :
        ∫ z : Fin κ → Ξ, ‖∑ i : Fin κ, u (z i)‖ ^ 2 ∂πμ ≤ (κ : ℝ) * C := by
      rw [hsum_int]
      have hdiag :
          ∑ i : Fin κ, ∑ j : Fin κ, ∫ z : Fin κ → Ξ, ⟪u (z i), u (z j)⟫ ∂πμ =
            ∑ i : Fin κ, ∫ z : Fin κ → Ξ, ‖u (z i)‖ ^ 2 ∂πμ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          exact integral_inner_eq_zero_of_indepFun (hcoord_L2 i) (hcoord_L2 j)
            (hcoord_indep.indepFun hji.symm) (hcoord_zero j)
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiag]
      calc ∑ i : Fin κ, ∫ z : Fin κ → Ξ, ‖u (z i)‖ ^ 2 ∂πμ
          ≤ ∑ _i : Fin κ, C := Finset.sum_le_sum fun i _ ↦ hcoord_var i
        _ = (κ : ℝ) * C := by simp
    have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
    have hscale :
        (fun z : Fin κ → Ξ ↦ ‖(κ : ℝ)⁻¹ • ∑ i : Fin κ, u (z i)‖ ^ 2) =
          fun z : Fin κ → Ξ ↦ ((κ : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin κ, u (z i)‖ ^ 2 := by
      ext z
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le), mul_pow]
    rw [hscale, integral_const_mul]
    calc ((κ : ℝ)⁻¹) ^ 2 * ∫ z : Fin κ → Ξ, ‖∑ i : Fin κ, u (z i)‖ ^ 2 ∂πμ
        ≤ ((κ : ℝ)⁻¹) ^ 2 * ((κ : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (κ : ℝ)⁻¹ * C := by field_simp [hκ_pos.ne']

end Disintegration

/-! ### Square-integrability and integrability invariants along SPIDER-SFO -/

section TrajectoryRegularity

variable {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

omit [CompleteSpace E] in
private lemma memLp_sample_eval_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L) {t : ℕ}
    {X : Ω → E} {R : ℝ} (hX_meas : Measurable[ℱ t] X) (hX_bd : ∀ ω, ‖X ω‖ ≤ R)
    {S : Ω → Ξ} (hS_meas : Measurable S)
    (hind : Indep (ℱ t) (MeasurableSpace.comap S inferInstance) P)
    (hS_map : P.map S = μ) :
    MemLp (fun ω ↦ g (X ω) (S ω)) 2 P := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hX_m : Measurable X := hX_meas.mono (ℱ.le t) le_rfl
  have hsm : AEStronglyMeasurable (fun ω ↦ g (X ω) (S ω)) P :=
    (horacle.stronglyMeasurable_uncurry.comp_measurable (hX_m.prodMk hS_meas)).aestronglyMeasurable
  have hind_XS : IndepFun X S P := indep_of_indep_of_le_left hind hX_meas.comap_le
  have hmap_XS : P.map (fun ω ↦ (X ω, S ω)) = (P.map X).prod μ := by
    rw [← hS_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_m.aemeasurable hS_meas.aemeasurable).mp hind_XS
  set C₀ : ℝ := ∫ ξ₀, ‖g 0 ξ₀‖ ^ 2 ∂μ
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (hX_bd (Classical.arbitrary Ω))
  have hnorm_sq_sm : StronglyMeasurable (fun p : E × Ξ ↦ ‖Function.uncurry g p‖ ^ 2) :=
    horacle.stronglyMeasurable_uncurry.norm.pow 2
  have hslice_int : ∀ x : E, Integrable (fun ξ₀ ↦ ‖g x ξ₀‖ ^ 2) μ := fun x ↦
    (horacle.memLp x).integrable_norm_pow (by norm_num)
  have hslice_le : ∀ x : E, ‖x‖ ≤ R → ∫ ξ₀, ‖g x ξ₀‖ ^ 2 ∂μ ≤ 2 * L ^ 2 * R ^ 2 + 2 * C₀ := by
    intro x hx
    have hpt : ∀ ξ₀, ‖g x ξ₀‖ ^ 2 ≤ 2 * ‖g x ξ₀ - g 0 ξ₀‖ ^ 2 + 2 * ‖g 0 ξ₀‖ ^ 2 := fun ξ₀ ↦ by
      have htri : ‖g x ξ₀‖ ≤ ‖g x ξ₀ - g 0 ξ₀‖ + ‖g 0 ξ₀‖ := by
        simpa using norm_add_le (g x ξ₀ - g 0 ξ₀) (g 0 ξ₀)
      have hsq : ‖g x ξ₀‖ ^ 2 ≤ (‖g x ξ₀ - g 0 ξ₀‖ + ‖g 0 ξ₀‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg (by positivity)]; exact htri)
      nlinarith [sq_nonneg (‖g x ξ₀ - g 0 ξ₀‖ - ‖g 0 ξ₀‖)]
    have h1_int : Integrable (fun ξ₀ ↦ 2 * ‖g x ξ₀ - g 0 ξ₀‖ ^ 2) μ :=
      (((horacle.memLp x).sub (horacle.memLp 0)).integrable_norm_pow (by norm_num)).const_mul 2
    have h2_int : Integrable (fun ξ₀ ↦ 2 * ‖g 0 ξ₀‖ ^ 2) μ :=
      ((horacle.memLp 0).integrable_norm_pow (by norm_num)).const_mul 2
    have hdom : Integrable (fun ξ₀ ↦ 2 * ‖g x ξ₀ - g 0 ξ₀‖ ^ 2 + 2 * ‖g 0 ξ₀‖ ^ 2) μ :=
      h1_int.add h2_int
    calc ∫ ξ₀, ‖g x ξ₀‖ ^ 2 ∂μ
        ≤ ∫ ξ₀, (2 * ‖g x ξ₀ - g 0 ξ₀‖ ^ 2 + 2 * ‖g 0 ξ₀‖ ^ 2) ∂μ :=
          integral_mono (hslice_int x) hdom hpt
      _ = 2 * ∫ ξ₀, ‖g x ξ₀ - g 0 ξ₀‖ ^ 2 ∂μ + 2 * C₀ := by
          rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
      _ ≤ 2 * (L ^ 2 * ‖x - 0‖ ^ 2) + 2 * C₀ := by
          linarith [horacle.meanSquareSmooth x 0]
      _ ≤ 2 * L ^ 2 * R ^ 2 + 2 * C₀ := by
          rw [sub_zero]
          have hsq : ‖x‖ ^ 2 ≤ R ^ 2 :=
            sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg hR_nn]; exact hx)
          nlinarith [sq_nonneg L]
  have hprod_int : Integrable (fun p : E × Ξ ↦ ‖Function.uncurry g p‖ ^ 2) ((P.map X).prod μ) := by
    refine (integrable_prod_iff hnorm_sq_sm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · have hae : ∀ᵐ x ∂(P.map X), ‖x‖ ≤ R :=
        (ae_map_iff hX_m.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
          (Eventually.of_forall hX_bd)
      filter_upwards [hae] with x _
      exact hslice_int x
    · have hae : ∀ᵐ x ∂(P.map X), ‖x‖ ≤ R :=
        (ae_map_iff hX_m.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
          (Eventually.of_forall hX_bd)
      have hdom : Integrable (fun _ : E ↦ 2 * L ^ 2 * R ^ 2 + 2 * C₀) (P.map X) :=
        integrable_const _
      refine hdom.mono' (hnorm_sq_sm.norm.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [hae] with x hx
      have hnorm_in : ∫ y : Ξ, ‖‖Function.uncurry g (x, y)‖ ^ 2‖ ∂μ =
          ∫ y : Ξ, ‖Function.uncurry g (x, y)‖ ^ 2 ∂μ := by
        congr 1 with y
        exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hnorm_in,
        Real.norm_of_nonneg (integral_nonneg fun y ↦ sq_nonneg ‖Function.uncurry g (x, y)‖)]
      exact hslice_le x hx
  have hint_sq : Integrable (fun ω ↦ ‖g (X ω) (S ω)‖ ^ 2) P := by
    rw [← hmap_XS] at hprod_int
    exact (integrable_map_measure hnorm_sq_sm.aestronglyMeasurable
      (hX_m.prodMk hS_meas).aemeasurable).mp hprod_int
  exact (memLp_two_iff_integrable_sq_norm hsm).mpr hint_sq

omit [CompleteSpace E] in
private lemma memLp_spider_invariants {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L) (hδ : 0 < δ)
    (q B b : ℕ) (x₀ : E) {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ) :
    ∀ t : ℕ,
      MemLp (spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t) 2 P ∧
      MemLp (spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t) 2 P ∧
      Integrable (fun ω ↦ F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)) P := by
  have hsmooth := horacle.hasLipschitzGrad
  have hsm := stronglyMeasurable_spiderTrajectory exactRefresh hsmooth.continuous_grad
    horacle.stronglyMeasurable_uncurry horacle.pos hδ q B b x₀ hζ.1 hξ.1
  have hx_bd : ∀ t : ℕ, ∀ ω : Ω,
      ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ≤
        ‖x₀‖ + (t : ℝ) * (δ / L) := fun t ω ↦ by
    have h1 := norm_spiderIterate_sub_zero_le exactRefresh gradF g horacle.pos hδ q B b x₀ ζ ξ t ω
    have h2 : ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ≤
        ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω - x₀‖ + ‖x₀‖ := by
      simpa using norm_add_le
        (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω - x₀) x₀
    linarith
  have hgrad_L2 : ∀ t : ℕ,
      MemLp (fun ω ↦ gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)) 2 P := by
    intro t
    refine MemLp.of_bound
      ((hsmooth.continuous_grad.comp_stronglyMeasurable
        (hsm t).1).mono (ℱ.le t)).aestronglyMeasurable
      (‖gradF 0‖ + L * (‖x₀‖ + (t : ℝ) * (δ / L))) (ae_of_all _ fun ω ↦ ?_)
    have hlip := hsmooth.lipschitz (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) 0
    rw [sub_zero] at hlip
    have htri : ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ≤
        ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) - gradF 0‖ +
          ‖gradF 0‖ := by
      simpa using norm_add_le
        (gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) - gradF 0) (gradF 0)
    nlinarith [hx_bd t ω, horacle.nonneg]
  have hobj_int : ∀ t : ℕ,
      Integrable (fun ω ↦ F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)) P := by
    intro t
    set R : ℝ := ‖x₀‖ + (t : ℝ) * (δ / L)
    refine Integrable.of_bound
      ((hsmooth.continuous.comp_stronglyMeasurable (hsm t).1).mono (ℱ.le t)).aestronglyMeasurable
      (|F 0| + ‖gradF 0‖ * R + (L / 2) * R ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsand := hsmooth.abs_sub_sub_inner_le 0
      (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)
    rw [sub_zero] at hsand
    have hcs := abs_real_inner_le_norm (gradF 0)
      (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)
    have htri : |F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)| ≤
        |F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) - F 0 -
          ⟪gradF 0, spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω⟫| +
        |F 0 + ⟪gradF 0, spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω⟫| := by
      simpa only [sub_add_add_cancel, sub_add_cancel] using
        abs_add_le
          (F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) - F 0 -
            ⟪gradF 0, spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω⟫)
          (F 0 + ⟪gradF 0, spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω⟫)
    have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (hx_bd t ω)
    have hsq : ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg hR_nn]; exact hx_bd t ω)
    nlinarith [abs_add_le (F 0) ⟪gradF 0, spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω⟫,
      hx_bd t ω, norm_nonneg (gradF 0), horacle.nonneg]
  intro t
  induction t with
  | zero =>
    have hv₀ : MemLp (spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ 0) 2 P := by
      cases exactRefresh
      · have heq : spiderEstimator false gradF g L δ q B b x₀ ζ ξ 0 =
            fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B, g x₀ (ζ 0 i ω) :=
          funext (spiderEstimator_zero_online gradF g L δ q B b x₀ ζ ξ)
        rw [heq]
        refine (memLp_finsetSum Finset.univ fun i _ ↦ ?_).const_smul (B : ℝ)⁻¹
        exact memLp_sample_eval_of_indep horacle (t := 0) measurable_const
          (fun _ ↦ le_rfl) ((hζ.1 0 i).mono (ℱ.le 1) le_rfl)
          (hζ.indep_coord 0 i) (hζ.2.2.2 0 i)
      · have heq : spiderEstimator true gradF g L δ q B b x₀ ζ ξ 0 = fun _ ↦ gradF x₀ :=
          funext (spiderEstimator_zero_exact gradF g L δ q B b x₀ ζ ξ)
        rw [heq]
        exact memLp_const (gradF x₀)
    exact ⟨hv₀, hv₀.sub (hgrad_L2 0), hobj_int 0⟩
  | succ m ih =>
    have hv_m1 : MemLp (spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1)) 2 P := by
      by_cases hmod : (m + 1) % q = 0
      · have heq : spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) =
            fun ω ↦ if exactRefresh then
              gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω)
            else (B : ℝ)⁻¹ • ∑ i : Fin B,
              g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ζ (m + 1) i ω) :=
          funext (spiderEstimator_of_dvd exactRefresh gradF g L δ q B b x₀ ζ ξ hmod)
        rw [heq]
        cases exactRefresh
        · have heq' :
              (fun ω ↦ if false = true then
                gradF (spiderIterate false gradF g L δ q B b x₀ ζ ξ (m + 1) ω)
              else (B : ℝ)⁻¹ • ∑ i : Fin B,
                g (spiderIterate false gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ζ (m + 1) i ω)) =
              fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B,
                g (spiderIterate false gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ζ (m + 1) i ω) := by
            ext ω; simp
          rw [heq']
          refine (memLp_finsetSum Finset.univ fun i _ ↦ ?_).const_smul (B : ℝ)⁻¹
          exact memLp_sample_eval_of_indep horacle (t := m + 1) (hsm (m + 1)).1.measurable
            (hx_bd (m + 1)) ((hζ.1 (m + 1) i).mono (ℱ.le (m + 2)) le_rfl)
            (hζ.indep_coord (m + 1) i) (hζ.2.2.2 (m + 1) i)
        · simpa using hgrad_L2 (m + 1)
      · have heq : spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) =
            fun ω ↦ spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ m ω +
              (b : ℝ)⁻¹ • ∑ i : Fin b,
                (g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ξ (m + 1) i ω) -
                  g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ m ω) (ξ (m + 1) i ω)) :=
          funext (spiderEstimator_succ_of_not_dvd exactRefresh gradF g L δ q B b x₀ ζ ξ hmod)
        rw [heq]
        refine ih.1.add ((memLp_finsetSum Finset.univ fun i _ ↦ ?_).const_smul (b : ℝ)⁻¹)
        have hterm1 := memLp_sample_eval_of_indep horacle (t := m + 1) (hsm (m + 1)).1.measurable
          (hx_bd (m + 1)) ((hξ.1 (m + 1) i).mono (ℱ.le (m + 2)) le_rfl)
          (hξ.indep_coord (m + 1) i) (hξ.2.2.2 (m + 1) i)
        have hterm2 := memLp_sample_eval_of_indep horacle (t := m + 1)
          ((hsm m).1.mono (ℱ.mono (Nat.le_succ m))).measurable
          (hx_bd m) ((hξ.1 (m + 1) i).mono (ℱ.le (m + 2)) le_rfl)
          (hξ.indep_coord (m + 1) i) (hξ.2.2.2 (m + 1) i)
        exact hterm1.sub hterm2
    exact ⟨hv_m1, hv_m1.sub (hgrad_L2 (m + 1)), hobj_int (m + 1)⟩

end TrajectoryRegularity

/-! ### Lemma 1: Error accumulation within an epoch (`lem:error`) -/

section Lemma1Error

variable {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

/-- Mean-square gradient estimation error `Q_t = ∫ ω, ‖e_t ω‖ ^ 2 ∂P` (Section 3). -/
def spiderErrorMeanSq (P : Measure Ω) (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    (t : ℕ) : ℝ :=
  ∫ ω, ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2 ∂P

/-- Refresh mean-square error bound `ν^2`: `σ^2 / B` in the online setting (`exactRefresh = false`)
and `0` for an exact finite-sum refresh (`exactRefresh = true`) (Section 3). -/
def spiderRefreshVarianceBound (exactRefresh : Bool) (σ : ℝ) (B : ℕ) : ℝ :=
  if exactRefresh then 0 else σ ^ 2 / (B : ℝ)

/-- Definitional expansion of `spiderRefreshVarianceBound`. -/
theorem spiderRefreshVarianceBound_def (exactRefresh : Bool) (σ : ℝ) (B : ℕ) :
    spiderRefreshVarianceBound exactRefresh σ B =
      if exactRefresh then 0 else σ ^ 2 / (B : ℝ) :=
  rfl

private lemma spiderErrorMeanSq_le_refresh_of_dvd {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ σ : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L)
    (hvar : exactRefresh = false → HasBoundedGradientVariance gradF g μ σ)
    (hδ : 0 < δ) {q B b : ℕ} (hB : exactRefresh = false → 1 ≤ B) (x₀ : E)
    {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    {k : ℕ} (hk : k % q = 0) :
    spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ k ≤
      spiderRefreshVarianceBound exactRefresh σ B := by
  have hinv := memLp_spider_invariants exactRefresh horacle hδ q B b x₀ hζ hξ
  have hsm := stronglyMeasurable_spiderTrajectory exactRefresh
    horacle.hasLipschitzGrad.continuous_grad horacle.stronglyMeasurable_uncurry
    horacle.pos hδ q B b x₀ hζ.1 hξ.1
  cases exactRefresh with
  | true =>
    have he0 : spiderError true gradF g L δ q B b x₀ ζ ξ k = 0 := by
      ext ω
      simp [spiderError_def, spiderEstimator_of_dvd true gradF g L δ q B b x₀ ζ ξ hk ω]
    simp [spiderErrorMeanSq, spiderRefreshVarianceBound, he0]
  | false =>
    obtain ⟨_, hσ_bd⟩ := hvar rfl
    have hB1 : 1 ≤ B := hB rfl
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    let xk : Ω → E := spiderIterate false gradF g L δ q B b x₀ ζ ξ k
    let ζk : Ω → (Fin B → Ξ) := fun ω i ↦ ζ k i ω
    let Φ : E → (Fin B → Ξ) → ℝ := fun x z ↦
      ‖(B : ℝ)⁻¹ • ∑ i : Fin B, (g x (z i) - gradF x)‖ ^ 2
    have hΦ_sm : StronglyMeasurable (Function.uncurry Φ) := by
      have hgrad_c : Continuous gradF := horacle.hasLipschitzGrad.continuous_grad
      have hsum_eq :
          (fun q : E × (Fin B → Ξ) ↦ ∑ i : Fin B, (g q.1 (q.2 i) - gradF q.1)) =
            ∑ i ∈ Finset.univ, fun q : E × (Fin B → Ξ) ↦ g q.1 (q.2 i) - gradF q.1 := by
        ext q; simp
      have hinner_sm : StronglyMeasurable
          (fun q : E × (Fin B → Ξ) ↦ ∑ i : Fin B, (g q.1 (q.2 i) - gradF q.1)) := by
        rw [hsum_eq]
        refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
        exact (horacle.stronglyMeasurable_uncurry.comp_measurable
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).sub
          (hgrad_c.stronglyMeasurable.comp_measurable measurable_fst)
      exact (hinner_sm.const_smul (B : ℝ)⁻¹).norm.pow 2
    have he_eq :
        (fun ω ↦ ‖spiderError false gradF g L δ q B b x₀ ζ ξ k ω‖ ^ 2) =
          fun ω ↦ Φ (xk ω) (ζk ω) := by
      ext ω
      dsimp only [Φ, xk, ζk]
      rw [spiderError_def, spiderEstimator_of_dvd false gradF g L δ q B b x₀ ζ ξ hk ω]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 2
      have hgrad_avg : gradF (spiderIterate false gradF g L δ q B b x₀ ζ ξ k ω) =
          (B : ℝ)⁻¹ • ∑ _i : Fin B,
            gradF (spiderIterate false gradF g L δ q B b x₀ ζ ξ k ω) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul]
      conv_lhs => rw [hgrad_avg]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    have hint_e : Integrable (fun ω ↦ ‖spiderError false gradF g L δ q B b x₀ ζ ξ k ω‖ ^ 2) P :=
      (hinv k).2.1.integrable_norm_pow (by norm_num)
    have hint_Φ : Integrable (fun ω ↦ Φ (xk ω) (ζk ω)) P := by
      rwa [← he_eq]
    have hcond := condExp_comp_of_indep (Y := xk) (X := ζk) (Φ := Φ) ℱ k
      (hsm k).1.measurable (hζ.measurable_tuple k) (hζ.2.1 k) hΦ_sm hint_Φ
    have hpt_bd : ∀ x : E, ∫ z : Fin B → Ξ, Φ x z ∂(P.map ζk) ≤ σ ^ 2 / (B : ℝ) := by
      intro x
      dsimp only [ζk]
      rw [hζ.map_tuple_eq_pi k]
      have hu_L2 : MemLp (fun ξ₀ ↦ g x ξ₀ - gradF x) 2 μ :=
        (horacle.memLp x).sub (memLp_const (gradF x))
      have hu_zero : ∫ ξ₀, (g x ξ₀ - gradF x) ∂μ = 0 := by
        rw [integral_sub ((horacle.memLp x).integrable one_le_two) (integrable_const _),
          horacle.unbiased x, integral_const, probReal_univ, one_smul, sub_self]
      have hres := integral_pi_norm_miniBatch_sq_le B hu_L2 hu_zero (hσ_bd x)
      rwa [div_eq_inv_mul]
    rw [spiderErrorMeanSq, spiderRefreshVarianceBound]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [he_eq, ← integral_condExp (ℱ.le k)]
    have hae_le : P[fun ω ↦ Φ (xk ω) (ζk ω) | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (B : ℝ) := by
      filter_upwards [hcond] with ω hω
      rw [hω]
      exact hpt_bd (xk ω)
    calc ∫ ω, P[fun ω ↦ Φ (xk ω) (ζk ω) | ℱ k] ω ∂P
        ≤ ∫ _ω : Ω, σ ^ 2 / (B : ℝ) ∂P :=
          integral_mono_ae integrable_condExp (integrable_const _) hae_le
      _ = σ ^ 2 / (B : ℝ) := by simp

private lemma spiderErrorMeanSq_succ_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L) (hδ : 0 < δ)
    {q B b : ℕ} (hb : 1 ≤ b) (x₀ : E)
    {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    {k : ℕ} (hk : (k + 1) % q ≠ 0) :
    spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) ≤
      spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ k +
        (L ^ 2 / (b : ℝ)) *
          ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) ω -
            spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω‖ ^ 2 ∂P := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hinv := memLp_spider_invariants exactRefresh horacle hδ q B b x₀ hζ hξ
  have hsm := stronglyMeasurable_spiderTrajectory exactRefresh
    horacle.hasLipschitzGrad.continuous_grad horacle.stronglyMeasurable_uncurry
    horacle.pos hδ q B b x₀ hζ.1 hξ.1
  have hePrev_L2 := (hinv k).2.1
  have heCurr_L2 := (hinv (k + 1)).2.1
  have hxPrev_sm := (hsm k).1
  have hxCurr_sm := (hsm (k + 1)).1
  have hvPrev_sm := (hsm k).2
  have hstep_all :=
    norm_spiderIterate_succ_sub_le exactRefresh gradF g horacle.pos hδ q B b x₀ ζ ξ k
  have halg : ∀ (vP : E) (g1 g2 : Fin b → E) (d1 d2 : E),
      vP + (b : ℝ)⁻¹ • ∑ i : Fin b, (g1 i - g2 i) - d1 =
        (vP - d2) + (b : ℝ)⁻¹ • ∑ i : Fin b, ((g1 i - g2 i) - (d1 - d2)) := by
    intro vP g1 g2 d1 d2
    have hconst : (b : ℝ)⁻¹ • ∑ _i : Fin b, (d1 - d2) = d1 - d2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
    calc vP + (b : ℝ)⁻¹ • ∑ i : Fin b, (g1 i - g2 i) - d1
        = (vP - d2) + ((b : ℝ)⁻¹ • ∑ i : Fin b, (g1 i - g2 i) - (d1 - d2)) := by abel
      _ = (vP - d2) + ((b : ℝ)⁻¹ • ∑ i : Fin b, (g1 i - g2 i) -
            (b : ℝ)⁻¹ • ∑ _i : Fin b, (d1 - d2)) := by rw [hconst]
      _ = (vP - d2) + (b : ℝ)⁻¹ • ∑ i : Fin b, ((g1 i - g2 i) - (d1 - d2)) := by
            rw [← smul_sub, ← Finset.sum_sub_distrib]
  have heCurr_eq_raw :
      spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) =
        spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ k +
          fun ω ↦ (b : ℝ)⁻¹ • ∑ i : Fin b,
            ((g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) ω) (ξ (k + 1) i ω) -
              g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω) (ξ (k + 1) i ω)) -
              (gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) ω) -
                gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω))) := by
    ext ω
    simp only [Pi.add_apply, spiderError_def,
      spiderEstimator_succ_of_not_dvd exactRefresh gradF g L δ q B b x₀ ζ ξ hk ω]
    exact halg _ _ _ _ _
  rw [spiderErrorMeanSq, spiderErrorMeanSq]
  generalize hxCurr : spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) = xCurr at *
  generalize hxPrev : spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k = xPrev at *
  generalize hePrev : spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ k = ePrev at *
  generalize heCurr : spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ (k + 1) = eCurr at *
  generalize hvPrev : spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ k = vPrev at *
  let ξk1 : Ω → (Fin b → Ξ) := fun ω i ↦ ξ (k + 1) i ω
  let Z : Ω → E := fun ω ↦
    (b : ℝ)⁻¹ • ∑ i : Fin b,
      ((g (xCurr ω) (ξk1 ω i) - g (xPrev ω) (ξk1 ω i)) - (gradF (xCurr ω) - gradF (xPrev ω)))
  have hZ_L2 : MemLp Z 2 P := by
    have heq' : Z = eCurr - ePrev := by
      rw [heCurr_eq_raw, add_sub_cancel_left]
    rw [heq']
    exact heCurr_L2.sub hePrev_L2
  have hePrev_meas : StronglyMeasurable[ℱ (k + 1)] ePrev := by
    have heq : ePrev = fun ω ↦ vPrev ω - gradF (xPrev ω) := by
      rw [← hePrev, ← hvPrev, ← hxPrev]; rfl
    rw [heq]
    exact hvPrev_sm.sub
      (horacle.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
        (hxPrev_sm.mono (ℱ.mono (Nat.le_succ k))))
  let ΦZ : (E × E) → (Fin b → Ξ) → E := fun p z ↦
    (b : ℝ)⁻¹ • ∑ i : Fin b, ((g p.2 (z i) - g p.1 (z i)) - (gradF p.2 - gradF p.1))
  have hΦZ_sm : StronglyMeasurable (Function.uncurry ΦZ) := by
    have hgrad_c : Continuous gradF := horacle.hasLipschitzGrad.continuous_grad
    have hsum_eq :
        (fun q : (E × E) × (Fin b → Ξ) ↦
          ∑ i : Fin b, ((g q.1.2 (q.2 i) - g q.1.1 (q.2 i)) - (gradF q.1.2 - gradF q.1.1))) =
          ∑ i ∈ Finset.univ, fun q : (E × E) × (Fin b → Ξ) ↦
            (g q.1.2 (q.2 i) - g q.1.1 (q.2 i)) - (gradF q.1.2 - gradF q.1.1) := by
      ext q; simp
    have hinner_sm : StronglyMeasurable
        (fun q : (E × E) × (Fin b → Ξ) ↦
          ∑ i : Fin b, ((g q.1.2 (q.2 i) - g q.1.1 (q.2 i)) - (gradF q.1.2 - gradF q.1.1))) := by
      rw [hsum_eq]
      refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
      have hg2 : StronglyMeasurable (fun q : (E × E) × (Fin b → Ξ) ↦ g q.1.2 (q.2 i)) :=
        horacle.stronglyMeasurable_uncurry.comp_measurable
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
      have hg1 : StronglyMeasurable (fun q : (E × E) × (Fin b → Ξ) ↦ g q.1.1 (q.2 i)) :=
        horacle.stronglyMeasurable_uncurry.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
      have hgr : StronglyMeasurable (fun q : (E × E) × (Fin b → Ξ) ↦ gradF q.1.2 - gradF q.1.1) :=
        (hgrad_c.stronglyMeasurable.comp_measurable (measurable_snd.comp measurable_fst)).sub
          (hgrad_c.stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_fst))
      exact (hg2.sub hg1).sub hgr
    exact hinner_sm.const_smul (b : ℝ)⁻¹
  have hY_meas : Measurable[ℱ (k + 1)] (fun ω ↦ (xPrev ω, xCurr ω)) :=
    (hxPrev_sm.mono (ℱ.mono (Nat.le_succ k))).measurable.prodMk hxCurr_sm.measurable
  have hZ_eq_ΦZ : Z = fun ω ↦ ΦZ (xPrev ω, xCurr ω) (ξk1 ω) := rfl
  have hZ_cond_zero : P[Z | ℱ (k + 1)] =ᵐ[P] 0 := by
    have hcond := condExp_comp_of_indep (Y := fun ω ↦ (xPrev ω, xCurr ω))
      (X := ξk1) (Φ := ΦZ) ℱ (k + 1) hY_meas (hξ.measurable_tuple (k + 1))
      (hξ.2.1 (k + 1)) hΦZ_sm (hZ_L2.integrable one_le_two)
    rw [hZ_eq_ΦZ]
    filter_upwards [hcond] with ω hω
    change P[fun ω' ↦ ΦZ (xPrev ω', xCurr ω') (ξk1 ω') | ℱ (k + 1)] ω = 0
    rw [hω]
    dsimp only [ξk1]
    rw [hξ.map_tuple_eq_pi (k + 1)]
    refine integral_pi_miniBatch_mean_zero b
      (((horacle.memLp (xCurr ω)).sub (horacle.memLp (xPrev ω))).sub (memLp_const _)) ?_
    dsimp only [ΦZ]
    simp only [Pi.sub_apply]
    rw [integral_sub
        (f := fun ξ₀ ↦ g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀)
        (g := fun _ ↦ gradF (xCurr ω) - gradF (xPrev ω))
        (((horacle.memLp (xCurr ω)).sub (horacle.memLp (xPrev ω))).integrable one_le_two)
        (integrable_const _),
      integral_sub ((horacle.memLp (xCurr ω)).integrable one_le_two)
        ((horacle.memLp (xPrev ω)).integrable one_le_two),
      horacle.unbiased (xCurr ω), horacle.unbiased (xPrev ω),
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_sq_cond :
      P[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ (k + 1)] ≤ᵐ[P]
        fun ω ↦ (L ^ 2 / (b : ℝ)) * ‖xCurr ω - xPrev ω‖ ^ 2 := by
    have hcond := condExp_comp_of_indep (Y := fun ω ↦ (xPrev ω, xCurr ω))
      (X := ξk1) (Φ := fun p z ↦ ‖ΦZ p z‖ ^ 2) ℱ (k + 1) hY_meas
      (hξ.measurable_tuple (k + 1))
      (hξ.2.1 (k + 1)) (((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable hΦZ_sm)
      (hZ_L2.integrable_norm_pow (by norm_num))
    rw [hZ_eq_ΦZ]
    filter_upwards [hcond] with ω hω
    change P[fun ω' ↦ ‖ΦZ (xPrev ω', xCurr ω') (ξk1 ω')‖ ^ 2 | ℱ (k + 1)] ω ≤
      (L ^ 2 / (b : ℝ)) * ‖xCurr ω - xPrev ω‖ ^ 2
    rw [hω]
    dsimp only [ξk1]
    rw [hξ.map_tuple_eq_pi (k + 1)]
    have hu_L2 : MemLp (fun ξ₀ ↦ (g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀) -
        (gradF (xCurr ω) - gradF (xPrev ω))) 2 μ :=
      ((horacle.memLp (xCurr ω)).sub (horacle.memLp (xPrev ω))).sub (memLp_const _)
    have hu_zero : ∫ ξ₀, ((g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀) -
        (gradF (xCurr ω) - gradF (xPrev ω))) ∂μ = 0 := by
      rw [integral_sub
          (f := fun ξ₀ ↦ g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀)
          (g := fun _ ↦ gradF (xCurr ω) - gradF (xPrev ω))
          (((horacle.memLp (xCurr ω)).sub (horacle.memLp (xPrev ω))).integrable one_le_two)
          (integrable_const _),
        integral_sub ((horacle.memLp (xCurr ω)).integrable one_le_two)
          ((horacle.memLp (xPrev ω)).integrable one_le_two),
        horacle.unbiased (xCurr ω), horacle.unbiased (xPrev ω),
        integral_const, probReal_univ, one_smul, sub_self]
    have hu_var : ∫ ξ₀, ‖(g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀) -
        (gradF (xCurr ω) - gradF (xPrev ω))‖ ^ 2 ∂μ ≤ L ^ 2 * ‖xCurr ω - xPrev ω‖ ^ 2 := by
      have hexp :
          (fun ξ₀ ↦ ‖(g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀) -
              (gradF (xCurr ω) - gradF (xPrev ω))‖ ^ 2) =
            fun ξ₀ ↦ (‖g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀‖ ^ 2 -
              2 * ⟪g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀, gradF (xCurr ω) - gradF (xPrev ω)⟫) +
              ‖gradF (xCurr ω) - gradF (xPrev ω)‖ ^ 2 := by
        ext ξ₀; rw [norm_sub_sq_real]
      have hdiff_L2 := (horacle.memLp (xCurr ω)).sub (horacle.memLp (xPrev ω))
      have hsq_int : Integrable (fun ξ₀ ↦ ‖g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀‖ ^ 2) μ :=
        hdiff_L2.integrable_norm_pow (by norm_num)
      have hcross_int : Integrable
          (fun ξ₀ ↦ 2 * ⟪g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀, gradF (xCurr ω) - gradF (xPrev ω)⟫)
          μ :=
        (integrable_inner_of_memLp hdiff_L2 (memLp_const _)).const_mul 2
      have hcross_zero :
          ∫ ξ₀, ⟪g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀, gradF (xCurr ω) - gradF (xPrev ω)⟫ ∂μ =
            ‖gradF (xCurr ω) - gradF (xPrev ω)‖ ^ 2 := by
        have hcomm := (innerSL ℝ (gradF (xCurr ω) - gradF (xPrev ω))).integral_comp_comm
          (hdiff_L2.integrable one_le_two)
        have hdiff_int : ∫ ξ₀, (g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀) ∂μ =
            gradF (xCurr ω) - gradF (xPrev ω) := by
          rw [integral_sub ((horacle.memLp (xCurr ω)).integrable one_le_two)
              ((horacle.memLp (xPrev ω)).integrable one_le_two),
            horacle.unbiased (xCurr ω), horacle.unbiased (xPrev ω)]
        simp only [innerSL_apply_apply, Pi.sub_apply,
          real_inner_comm _ (gradF (xCurr ω) - gradF (xPrev ω))] at hcomm
        rw [hcomm, hdiff_int, real_inner_self_eq_norm_sq]
      rw [hexp, integral_add (f := fun ξ₀ ↦ ‖g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀‖ ^ 2 -
            2 * ⟪g (xCurr ω) ξ₀ - g (xPrev ω) ξ₀, gradF (xCurr ω) - gradF (xPrev ω)⟫)
          (g := fun _ ↦ ‖gradF (xCurr ω) - gradF (xPrev ω)‖ ^ 2)
          (hsq_int.sub hcross_int) (integrable_const _),
        integral_sub hsq_int hcross_int, integral_const_mul, hcross_zero, integral_const,
        probReal_univ, one_smul]
      nlinarith [horacle.meanSquareSmooth (xCurr ω) (xPrev ω),
        sq_nonneg ‖gradF (xCurr ω) - gradF (xPrev ω)‖]
    have hbd := integral_pi_norm_miniBatch_sq_le b hu_L2 hu_zero hu_var
    calc ∫ z : Fin b → Ξ, ‖ΦZ (xPrev ω, xCurr ω) z‖ ^ 2 ∂(Measure.pi fun _ ↦ μ)
        ≤ (b : ℝ)⁻¹ * (L ^ 2 * ‖xCurr ω - xPrev ω‖ ^ 2) := hbd
      _ = (L ^ 2 / (b : ℝ)) * ‖xCurr ω - xPrev ω‖ ^ 2 := by ring
  have hcond_step := condExp_norm_add_sq_ae_le_of_condExp_zero
    (ℱ := ℱ) (μ := P) hePrev_meas hePrev_L2 hZ_L2 hZ_cond_zero
    (EventuallyEq.of_eq heCurr_eq_raw) hZ_sq_cond
  have hx_diff_int : Integrable (fun ω ↦ ‖xCurr ω - xPrev ω‖ ^ 2) P := by
    refine Integrable.of_bound
      (((hxCurr_sm.sub (hxPrev_sm.mono (ℱ.mono (Nat.le_succ k)))).mono
        (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable
      ((δ / L) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg (div_nonneg hδ.le horacle.nonneg)]
      exact hstep_all ω)
  rw [← integral_condExp (ℱ.le (k + 1))]
  have hrhs_int : Integrable (fun ω ↦ ‖ePrev ω‖ ^ 2 +
      (L ^ 2 / (b : ℝ)) * ‖xCurr ω - xPrev ω‖ ^ 2) P :=
    (hePrev_L2.integrable_norm_pow (by norm_num)).add (hx_diff_int.const_mul _)
  calc ∫ ω, P[fun ω ↦ ‖eCurr ω‖ ^ 2 | ℱ (k + 1)] ω ∂P
      ≤ ∫ ω, (‖ePrev ω‖ ^ 2 + (L ^ 2 / (b : ℝ)) * ‖xCurr ω - xPrev ω‖ ^ 2) ∂P :=
        integral_mono_ae integrable_condExp hrhs_int hcond_step
    _ = ∫ ω, ‖ePrev ω‖ ^ 2 ∂P +
          (L ^ 2 / (b : ℝ)) * ∫ ω, ‖xCurr ω - xPrev ω‖ ^ 2 ∂P := by
        rw [integral_add (f := fun ω ↦ ‖ePrev ω‖ ^ 2)
            (g := fun ω ↦ (L ^ 2 / (b : ℝ)) * ‖xCurr ω - xPrev ω‖ ^ 2)
            (hePrev_L2.integrable_norm_pow (by norm_num)) (hx_diff_int.const_mul _),
          integral_const_mul]

/-- **Lemma 1 (`lem:error`, `eq:error`, Error accumulation within an epoch)**:
for `1 ≤ q`, `1 ≤ b`, and `1 ≤ B` (in the online setting `exactRefresh = false`), writing
`s = ProbabilityTheory.spiderRefreshIndex q t` for the most recent refresh index at or before `t`,
1. `Q_t ≤ ν^2 + (L^2 / b) ∑ k ∈ Finset.Ioc s t, ∫ ω, ‖x_k ω - x_{k-1} ω‖^2 ∂P`, and
2. `Q_t ≤ ν^2 + q * δ^2 / b`. -/
theorem lemma1_error_accumulation {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ σ : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L)
    (hvar : exactRefresh = false → HasBoundedGradientVariance gradF g μ σ)
    (hδ : 0 < δ) {q B b : ℕ} (hq : 1 ≤ q) (hB : exactRefresh = false → 1 ≤ B) (hb : 1 ≤ b)
    (x₀ : E) {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    (t : ℕ) :
    spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤
        spiderRefreshVarianceBound exactRefresh σ B +
          (L ^ 2 / (b : ℝ)) *
            ∑ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
              ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
                spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P ∧
      spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤
        spiderRefreshVarianceBound exactRefresh σ B + (q : ℝ) * δ ^ 2 / (b : ℝ) := by
  have hpart1 :
      spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤
        spiderRefreshVarianceBound exactRefresh σ B +
          (L ^ 2 / (b : ℝ)) *
            ∑ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
              ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
                spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P := by
    induction t with
    | zero =>
      have h0 := spiderErrorMeanSq_le_refresh_of_dvd exactRefresh horacle hvar hδ hB x₀ hζ hξ
        (k := 0) (Nat.zero_mod q)
      simpa [spiderRefreshIndex_zero] using h0
    | succ m ih =>
      by_cases hmod : (m + 1) % q = 0
      · have hm1 :=
          spiderErrorMeanSq_le_refresh_of_dvd exactRefresh horacle hvar hδ hB x₀ hζ hξ hmod
        simpa [spiderRefreshIndex_of_dvd hmod] using hm1
      · have hstep := spiderErrorMeanSq_succ_le exactRefresh horacle hδ hb x₀ hζ hξ hmod
        rw [spiderRefreshIndex_succ_of_not_dvd hmod,
          Finset.sum_Ioc_succ_top (spiderRefreshIndex_le q m), Nat.add_sub_cancel]
        linarith
  refine ⟨hpart1, hpart1.trans ?_⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hL_ne : L ≠ 0 := horacle.pos.ne'
  have hterm_le : ∀ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
      ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
        spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P ≤
      (δ / L) ^ 2 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : (k - 1) + 1 = k := by omega
    calc ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
            spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P
        ≤ ∫ _ω : Ω, (δ / L) ^ 2 ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
            (ae_of_all _ fun ω ↦ ?_)
          have hstep := norm_spiderIterate_succ_sub_le exactRefresh gradF g horacle.pos hδ q B b
            x₀ ζ ξ (k - 1) ω
          rw [hk1] at hstep
          exact sq_le_sq.mpr (by
            rw [abs_norm, abs_of_nonneg (div_nonneg hδ.le horacle.nonneg)]
            exact hstep)
      _ = (δ / L) ^ 2 := by simp
  have hsum_le :
      ∑ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
        ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
          spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P ≤
        (q : ℝ) * (δ / L) ^ 2 := by
    calc ∑ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
          ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
            spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P
        ≤ ∑ _k ∈ Finset.Ioc (spiderRefreshIndex q t) t, (δ / L) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = ((t - spiderRefreshIndex q t : ℕ) : ℝ) * (δ / L) ^ 2 := by
          simp [Nat.card_Ioc]
      _ ≤ (q : ℝ) * (δ / L) ^ 2 := by
          have hlen : (t - spiderRefreshIndex q t : ℕ) ≤ q :=
            (sub_spiderRefreshIndex_lt hq t).le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (sq_nonneg _)
  have hmul :
      (L ^ 2 / (b : ℝ)) *
        ∑ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
          ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
            spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P ≤
      (q : ℝ) * δ ^ 2 / (b : ℝ) := by
    calc (L ^ 2 / (b : ℝ)) *
          ∑ k ∈ Finset.Ioc (spiderRefreshIndex q t) t,
            ∫ ω, ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω -
              spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (k - 1) ω‖ ^ 2 ∂P
        ≤ (L ^ 2 / (b : ℝ)) * ((q : ℝ) * (δ / L) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg (sq_nonneg L) hb_pos.le)
      _ = (q : ℝ) * δ ^ 2 / (b : ℝ) := by field_simp [hL_ne, hb_pos.ne']
  linarith

end Lemma1Error

/-! ### Lemma 2: Descent with a controlled estimator (`lem:descent`) -/

section Lemma2Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma div_max_two_mul_ge_sub {r δ : ℝ} (hδ : 0 < δ) :
    r - δ ≤ r ^ 2 / max r (2 * δ) := by
  rcases le_total r (2 * δ) with hle | hge
  · rw [max_eq_right hle, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r - δ), sq_nonneg δ]
  · rw [max_eq_left hge, sq, mul_div_cancel_right₀ r (lt_of_lt_of_le (by positivity) hge).ne']
    linarith

/-- **Pointwise SPIDER-SFO descent inequality (`lem:descent` proof)**: for `TauCeti.HasLipschitzGrad
L F gradF` with `0 < L` and `0 < δ`, setting `x' = spiderNextIterate L δ x v` and
`e = v - gradF x`:
1. `F x' ≤ F x - (spiderStepsize L δ v / 4) * ‖v‖ ^ 2 + (1 / (4 * L)) * ‖e‖ ^ 2`, and
2. `F x' ≤ F x - (δ / (4 * L)) * ‖v‖ + δ ^ 2 / (4 * L) + (1 / (4 * L)) * ‖e‖ ^ 2`. -/
theorem pointwise_spider_descent {L δ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L) (hδ : 0 < δ) (x v : E) :
    F (spiderNextIterate L δ x v) ≤
        F x - (spiderStepsize L δ v / 4) * ‖v‖ ^ 2 + (1 / (4 * L)) * ‖v - gradF x‖ ^ 2 ∧
      F (spiderNextIterate L δ x v) ≤
        F x - (δ / (4 * L)) * ‖v‖ + δ ^ 2 / (4 * L) + (1 / (4 * L)) * ‖v - gradF x‖ ^ 2 := by
  set α : ℝ := spiderStepsize L δ v
  set e : E := v - gradF x
  have hα_pos : 0 < α := spiderStepsize_pos hL hδ v
  have hα_le : α ≤ 1 / (2 * L) := spiderStepsize_le_inv_two_mul hL hδ v
  have hdesc := hF.apply_le_add_inner_add_div_norm_sq x (spiderNextIterate L δ x v)
  have hdiff : spiderNextIterate L δ x v - x = -(α • v) := by
    rw [spiderNextIterate_def, sub_sub_cancel_left]
  have hgrad_eq : gradF x = v - e := by
    simp [e]
  rw [hdiff, hgrad_eq, inner_neg_right, inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le] at hdesc
  have hcs : ⟪e, v⟫ ≤ (‖e‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    have h1 := real_inner_le_norm e v
    nlinarith [sq_nonneg (‖e‖ - ‖v‖)]
  have hα_cs : α * ⟪e, v⟫ ≤ (α / 2) * ‖e‖ ^ 2 + (α / 2) * ‖v‖ ^ 2 := by
    nlinarith
  have hα_sq : (L / 2) * (α * ‖v‖) ^ 2 ≤ (α / 4) * ‖v‖ ^ 2 := by
    have h1 : L * α ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hα_le hL.le
      calc L * α ≤ L * (1 / (2 * L)) := this
        _ = 1 / 2 := by field_simp [hL.ne']
    have h2 : (L / 2) * (α * ‖v‖) ^ 2 = (L * α) * (α * ‖v‖ ^ 2 / 2) := by ring
    rw [h2]
    nlinarith [sq_nonneg ‖v‖]
  have he_coeff : (α / 2) * ‖e‖ ^ 2 ≤ (1 / (4 * L)) * ‖e‖ ^ 2 := by
    have h1 : α / 2 ≤ 1 / (4 * L) := by
      calc α / 2 ≤ (1 / (2 * L)) / 2 := div_le_div_of_nonneg_right hα_le zero_le_two
        _ = 1 / (4 * L) := by ring
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hstep1 :
      F (spiderNextIterate L δ x v) ≤ F x - (α / 4) * ‖v‖ ^ 2 + (1 / (4 * L)) * ‖e‖ ^ 2 := by
    linarith
  refine ⟨hstep1, ?_⟩
  have hnorm_ge : (δ / L) * (‖v‖ - δ) ≤ α * ‖v‖ ^ 2 := by
    have hαv : α * ‖v‖ ^ 2 = (δ / L) * (‖v‖ ^ 2 / max ‖v‖ (2 * δ)) := by
      simp only [α, spiderStepsize_def]
      ring
    rw [hαv]
    exact mul_le_mul_of_nonneg_left (div_max_two_mul_ge_sub hδ)
      (div_nonneg hδ.le hL.le)
  have hquarter : (δ / (4 * L)) * ‖v‖ - δ ^ 2 / (4 * L) ≤ (α / 4) * ‖v‖ ^ 2 := by
    have h1 : (δ / (4 * L)) * ‖v‖ - δ ^ 2 / (4 * L) = (1 / 4) * ((δ / L) * (‖v‖ - δ)) := by ring
    rw [h1]
    linarith
  linarith

/-- **Lemma 2 (`lem:descent`, `eq:descent`, Descent with a controlled estimator)**:
if `Q_t ≤ δ^2`, then
`∫ ω, F (x_{t+1} ω) ∂P ≤ ∫ ω, F (x_t ω) ∂P - (δ / (4 * L)) * ∫ ω, ‖v_t ω‖ ∂P + δ^2 / (2 * L)`. -/
theorem lemma2_descent {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E}
    {L δ : ℝ} (horacle : IsStochasticGradientOracle F gradF g μ L) (hδ : 0 < δ)
    (q B b : ℕ) (x₀ : E) {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    {t : ℕ} (hQt : spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤ δ ^ 2) :
    ∫ ω, F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω) ∂P ≤
      ∫ ω, F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) ∂P -
        (δ / (4 * L)) *
          ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P +
        δ ^ 2 / (2 * L) := by
  have hinv := memLp_spider_invariants exactRefresh horacle hδ q B b x₀ hζ hξ
  have hv_int : Integrable
      (fun ω ↦ ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖) P :=
    ((hinv t).1.integrable one_le_two).norm
  have he_sq_int : Integrable
      (fun ω ↦ ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2) P :=
    (hinv t).2.1.integrable_norm_pow (by norm_num)
  have hrhs_int : Integrable
      (fun ω ↦ F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) -
        (δ / (4 * L)) * ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ +
        δ ^ 2 / (4 * L) +
        (1 / (4 * L)) * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2) P :=
    (((hinv t).2.2.sub (hv_int.const_mul _)).add (integrable_const _)).add
      (he_sq_int.const_mul _)
  have hpt : ∀ ω,
      F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω) ≤
        F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) -
          (δ / (4 * L)) * ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ +
          δ ^ 2 / (4 * L) +
          (1 / (4 * L)) * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2 := by
    intro ω
    rw [spiderIterate_succ]
    exact (pointwise_spider_descent horacle.hasLipschitzGrad horacle.pos hδ _ _).2
  have hint_le :
      ∫ ω, F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω) ∂P ≤
        ∫ ω, (F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) -
          (δ / (4 * L)) * ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ +
          δ ^ 2 / (4 * L) +
          (1 / (4 * L)) * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2) ∂P :=
    integral_mono (hinv (t + 1)).2.2 hrhs_int hpt
  rw [integral_add
      (f := fun ω ↦ F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) -
        (δ / (4 * L)) * ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ +
        δ ^ 2 / (4 * L))
      (g := fun ω ↦ (1 / (4 * L)) * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2)
      (((hinv t).2.2.sub (hv_int.const_mul _)).add (integrable_const _))
      (he_sq_int.const_mul _),
    integral_add
      (f := fun ω ↦ F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) -
        (δ / (4 * L)) * ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖)
      (g := fun _ ↦ δ ^ 2 / (4 * L))
      ((hinv t).2.2.sub (hv_int.const_mul _)) (integrable_const _),
    integral_sub
      (f := fun ω ↦ F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω))
      (g := fun ω ↦ (δ / (4 * L)) * ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖)
      (hinv t).2.2 (hv_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hint_le
  have hL_pos : 0 < L := horacle.pos
  have he_term : (1 / (4 * L)) * spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤
      δ ^ 2 / (4 * L) := by
    calc (1 / (4 * L)) * spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t
        ≤ (1 / (4 * L)) * δ ^ 2 :=
          mul_le_mul_of_nonneg_left hQt (by positivity)
      _ = δ ^ 2 / (4 * L) := by ring
  have hcomb : δ ^ 2 / (4 * L) + δ ^ 2 / (4 * L) = δ ^ 2 / (2 * L) := by ring
  dsimp only [spiderErrorMeanSq] at he_term
  linarith

end Lemma2Descent

/-! ### Theorem 1: Expected stationarity (`thm:main`) -/

section Theorem1Main

variable {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

/-- Horizon choice `T = max {1, ⌈4 * L * Δ / δ^2⌉}` in Theorem 1 (`eq:target`). -/
def spiderTargetSteps (L Δ δ : ℝ) : ℕ :=
  max 1 ⌈4 * L * Δ / δ ^ 2⌉₊

/-- Definitional expansion of `spiderTargetSteps`. -/
theorem spiderTargetSteps_def (L Δ δ : ℝ) :
    spiderTargetSteps L Δ δ = max 1 ⌈4 * L * Δ / δ ^ 2⌉₊ :=
  rfl

/-- `spiderTargetSteps L Δ δ` is always at least `1`. -/
theorem one_le_spiderTargetSteps (L Δ δ : ℝ) : 1 ≤ spiderTargetSteps L Δ δ :=
  le_max_left 1 _

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma avg_norm_grad_le_of_error_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ FStar : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L) (hFStar : ∀ x : E, FStar ≤ F x)
    (hδ : 0 < δ) {T q B b : ℕ} (hT : 1 ≤ T) (x₀ : E)
    {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    (hQ_all : ∀ t : ℕ, spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤ δ ^ 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ∂P ≤
      4 * L * (F x₀ - FStar) / (δ * (T : ℝ)) + 3 * δ := by
  have hL_pos : 0 < L := horacle.pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hinv := memLp_spider_invariants exactRefresh horacle hδ q B b x₀ hζ hξ
  have htel :
      ∫ ω, F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ T ω) ∂P ≤
        F x₀ - (δ / (4 * L)) *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P +
          (T : ℝ) * (δ ^ 2 / (2 * L)) := by
    induction T, hT using Nat.le_induction with
    | base =>
      have hd0 := lemma2_descent exactRefresh horacle hδ q B b x₀ hζ hξ (hQ_all 0)
      simpa [spiderIterate_zero] using hd0
    | succ m hm ih =>
      have hdm := lemma2_descent exactRefresh horacle hδ q B b x₀ hζ hξ (hQ_all m)
      have ih' := ih (Nat.cast_pos.mpr hm)
      rw [Finset.sum_range_succ]
      push_cast
      ring_nf at ih' hdm ⊢
      linarith
  have hFT_ge : FStar ≤ ∫ ω, F (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ T ω) ∂P := by
    have h1 := integral_mono (integrable_const FStar) (hinv T).2.2 fun ω ↦ hFStar _
    simpa using h1
  have hv_sum_le :
      (δ / (4 * L)) *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P ≤
        (F x₀ - FStar) + (T : ℝ) * (δ ^ 2 / (2 * L)) := by
    linarith
  have hv_avg_le :
      (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P ≤
        4 * L * (F x₀ - FStar) / (δ * (T : ℝ)) + 2 * δ := by
    have hscale : 0 < (4 * L) / (δ * (T : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hv_sum_le hscale.le
    have hLHS :
        (4 * L) / (δ * (T : ℝ)) *
          ((δ / (4 * L)) *
            ∑ t ∈ Finset.range T,
              ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P) =
        (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P := by
      field_simp [hL_pos.ne', hδ.ne', hT_pos.ne']
    have hRHS :
        (4 * L) / (δ * (T : ℝ)) * ((F x₀ - FStar) + (T : ℝ) * (δ ^ 2 / (2 * L))) =
          4 * L * (F x₀ - FStar) / (δ * (T : ℝ)) + 2 * δ := by
      field_simp [hL_pos.ne', hδ.ne', hT_pos.ne']
      ring
    linarith
  have hgrad_step : ∀ t : ℕ,
      ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ∂P ≤
        ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P + δ := by
    intro t
    have he_L2 := (hinv t).2.1
    have hv_int : Integrable
        (fun ω ↦ ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖) P :=
      ((hinv t).1.integrable one_le_two).norm
    have he_int : Integrable
        (fun ω ↦ ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖) P :=
      (he_L2.integrable one_le_two).norm
    have hgrad_eq :
        (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖) =
          fun ω ↦ ‖(spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t -
            spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t) ω‖ := by
      ext ω; simp [spiderError_def]
    have hgrad_int : Integrable
        (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖) P := by
      rw [hgrad_eq]
      exact (((hinv t).1.sub he_L2).integrable one_le_two).norm
    have htri : ∀ ω,
        ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ≤
          ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ +
            ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ := fun ω ↦ by
      have hsub : gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) =
          spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω -
            spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω := by
        simp [spiderError_def]
      rw [hsub]
      exact norm_sub_le _ _
    have hint1 :
        ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ∂P ≤
          ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P +
            ∫ ω, ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P := by
      have h := integral_mono hgrad_int (hv_int.add he_int) htri
      simp only [Pi.add_apply] at h
      rwa [integral_add
        (f := fun ω ↦ ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖)
        (g := fun ω ↦ ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖)
        hv_int he_int] at h
    have hcs :
        (∫ ω, ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P) ^ 2 ≤
          spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t := by
      set c : ℝ := ∫ ω, ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P
      have hvar_nn : 0 ≤ ∫ ω,
          (‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ - c) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp :
          (fun ω ↦ (‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ - c) ^ 2) =
            fun ω ↦
              (‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2 -
                2 * c * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖) + c ^ 2 := by
        ext ω; ring
      have hsq_int := he_L2.integrable_norm_pow (by norm_num)
      rw [hexp,
        integral_add
          (f := fun ω ↦ ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2 -
            2 * c * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖)
          (g := fun _ ↦ c ^ 2)
          (hsq_int.sub (he_int.const_mul (2 * c))) (integrable_const _),
        integral_sub
          (f := fun ω ↦ ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ^ 2)
          (g := fun ω ↦ 2 * c * ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖)
          hsq_int (he_int.const_mul (2 * c)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
      dsimp only [c, spiderErrorMeanSq] at hvar_nn ⊢
      nlinarith
    have he_le_δ : ∫ ω, ‖spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P ≤ δ := by
      have habs := sq_le_sq.mp (hcs.trans (hQ_all t))
      rwa [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), abs_of_nonneg hδ.le] at habs
    linarith
  have hsum_grad :
      ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ∂P ≤
      ∑ t ∈ Finset.range T,
        ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P + (T : ℝ) * δ := by
    calc ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ∂P
        ≤ ∑ t ∈ Finset.range T,
            (∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P + δ) :=
          Finset.sum_le_sum fun t _ ↦ hgrad_step t
      _ = ∑ t ∈ Finset.range T,
            ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P + (T : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)‖ ∂P
      ≤ (T : ℝ)⁻¹ *
          (∑ t ∈ Finset.range T,
            ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P + (T : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left hsum_grad (inv_nonneg.mpr hT_pos.le)
    _ = (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ∂P + δ := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    _ ≤ 4 * L * (F x₀ - FStar) / (δ * (T : ℝ)) + 3 * δ := by linarith

/-- **Theorem 1 (`thm:main`, `eq:rate`, Expected stationarity rate)**:
let `Δ = F x₀ - FStar`. Under Assumption 1 (`ass:oracle`), if `ν^2 + q * δ^2 / b ≤ δ^2` and
`R : Ω → Fin T` is measurable, uniformly distributed on `Fin T`, and independent of the
trajectory norms, then `∫ ω, ‖gradF (x (R ω) ω)‖ ∂P ≤ 4 * L * Δ / (δ * T) + 3 * δ`. -/
theorem theorem1_expected_stationarity {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ σ FStar : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L)
    (hvar : exactRefresh = false → HasBoundedGradientVariance gradF g μ σ)
    (hFStar : ∀ x : E, FStar ≤ F x)
    (hδ : 0 < δ) {T q B b : ℕ} (hT : 1 ≤ T) (hq : 1 ≤ q)
    (hB : exactRefresh = false → 1 ≤ B) (hb : 1 ≤ b)
    (hbudget : spiderRefreshVarianceBound exactRefresh σ B + (q : ℝ) * δ ^ 2 / (b : ℝ) ≤ δ ^ 2)
    (x₀ : E) {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    {R : Ω → Fin T} (hR_meas : Measurable R)
    (hR_unif : ∀ k : Fin T, P {ω | R ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹))
    (hR_indep : ∀ k : Fin T,
      IndepFun R (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω)‖) P) :
    ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (R ω) ω)‖ ∂P ≤
      4 * L * (F x₀ - FStar) / (δ * (T : ℝ)) + 3 * δ := by
  have hQ_all : ∀ t : ℕ, spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤ δ ^ 2 :=
    fun t ↦
      (lemma1_error_accumulation exactRefresh horacle hvar hδ hq hB hb x₀ hζ hξ t).2.trans hbudget
  have hinv := memLp_spider_invariants exactRefresh horacle hδ q B b x₀ hζ hξ
  have hV_int : ∀ k < T,
      Integrable (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω)‖) P := by
    intro k _
    have hgrad_eq :
        (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω)‖) =
          fun ω ↦ ‖(spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ k -
            spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ k) ω‖ := by
      ext ω; simp [spiderError_def]
    rw [hgrad_eq]
    exact (((hinv k).1.sub (hinv k).2.1).integrable one_le_two).norm
  have hstop := integral_stopping_eq_weighted_avg
    (V := fun k ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω)‖)
    hR_meas (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T)) hR_unif hV_int hR_indep
  rw [hstop, ← Finset.mul_sum]
  exact avg_norm_grad_le_of_error_le exactRefresh horacle hFStar hδ hT x₀ hζ hξ hQ_all

/-- Product-measure formulation of Theorem 1 (`eq:rate`) with the random stopping index
distributed under `uniformFinMeasure T hT`. -/
theorem theorem1_expected_stationarity_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L δ σ FStar : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L)
    (hvar : exactRefresh = false → HasBoundedGradientVariance gradF g μ σ)
    (hFStar : ∀ x : E, FStar ≤ F x)
    (hδ : 0 < δ) {T q B b : ℕ} (hT : 1 ≤ T) (hq : 1 ≤ q)
    (hB : exactRefresh = false → 1 ≤ B) (hb : 1 ≤ b)
    (hbudget : spiderRefreshVarianceBound exactRefresh σ B + (q : ℝ) * δ ^ 2 / (b : ℝ) ≤ δ ^ 2)
    (x₀ : E) {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ) :
    ∫ p : Ω × Fin T,
        ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ p.2 p.1)‖
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      4 * L * (F x₀ - FStar) / (δ * (T : ℝ)) + 3 * δ := by
  have hQ_all : ∀ t : ℕ, spiderErrorMeanSq P exactRefresh gradF g L δ q B b x₀ ζ ξ t ≤ δ ^ 2 :=
    fun t ↦
      (lemma1_error_accumulation exactRefresh horacle hvar hδ hq hB hb x₀ hζ hξ t).2.trans hbudget
  have hinv := memLp_spider_invariants exactRefresh horacle hδ q B b x₀ hζ hξ
  have hV_int : ∀ k < T,
      Integrable (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω)‖) P := by
    intro k _
    have hgrad_eq :
        (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ k ω)‖) =
          fun ω ↦ ‖(spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ k -
            spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ k) ω‖ := by
      ext ω; simp [spiderError_def]
    rw [hgrad_eq]
    exact (((hinv k).1.sub (hinv k).2.1).integrable one_le_two).norm
  rw [integral_prod_uniformFinMeasure hT hV_int]
  exact avg_norm_grad_le_of_error_le exactRefresh horacle hFStar hδ hT x₀ hζ hξ hQ_all

/-- **Theorem 1 (`thm:main`, `eq:target`, Target `ε`-stationarity)**:
for any target accuracy `ε > 0`, choosing `δ = ε / 4` and
`T = spiderTargetSteps L (F x₀ - FStar) δ = max {1, ⌈4 * L * Δ / δ^2⌉}` ensures
`∫ ω, ‖gradF (x (R ω) ω)‖ ∂P ≤ ε`. -/
theorem theorem1_target_accuracy {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (exactRefresh : Bool) {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {L σ FStar ε : ℝ}
    (horacle : IsStochasticGradientOracle F gradF g μ L)
    (hvar : exactRefresh = false → HasBoundedGradientVariance gradF g μ σ)
    (hFStar : ∀ x : E, FStar ≤ F x) (hε : 0 < ε)
    {q B b : ℕ} (hq : 1 ≤ q) (hB : exactRefresh = false → 1 ≤ B) (hb : 1 ≤ b)
    (x₀ : E)
    (hbudget :
      spiderRefreshVarianceBound exactRefresh σ B + (q : ℝ) * (ε / 4) ^ 2 / (b : ℝ) ≤
        (ε / 4) ^ 2)
    {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : IsIndependentBatchStream ℱ P μ ζ) (hξ : IsIndependentBatchStream ℱ P μ ξ)
    {R : Ω → Fin (spiderTargetSteps L (F x₀ - FStar) (ε / 4))}
    (hR_meas : Measurable R)
    (hR_unif : ∀ k : Fin (spiderTargetSteps L (F x₀ - FStar) (ε / 4)),
      P {ω | R ω = k} = ENNReal.ofReal ((spiderTargetSteps L (F x₀ - FStar) (ε / 4) : ℝ)⁻¹))
    (hR_indep : ∀ k : Fin (spiderTargetSteps L (F x₀ - FStar) (ε / 4)),
      IndepFun R
        (fun ω ↦ ‖gradF (spiderIterate exactRefresh gradF g L (ε / 4) q B b x₀ ζ ξ k ω)‖) P) :
    ∫ ω, ‖gradF (spiderIterate exactRefresh gradF g L (ε / 4) q B b x₀ ζ ξ (R ω) ω)‖ ∂P ≤
      ε := by
  set δ : ℝ := ε / 4
  set Δ : ℝ := F x₀ - FStar
  set T : ℕ := spiderTargetSteps L Δ δ
  have hδ : 0 < δ := by positivity
  have hT : 1 ≤ T := one_le_spiderTargetSteps L Δ δ
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrate := theorem1_expected_stationarity exactRefresh horacle hvar hFStar hδ hT hq hB hb
    hbudget x₀ hζ hξ hR_meas hR_unif hR_indep
  have hT_ge : 4 * L * Δ / δ ^ 2 ≤ (T : ℝ) := by
    have hceil : 4 * L * Δ / δ ^ 2 ≤ (⌈4 * L * Δ / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈4 * L * Δ / δ ^ 2⌉₊ : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 ⌈4 * L * Δ / δ ^ 2⌉₊)
    exact hceil.trans hle
  have hterm1 : 4 * L * Δ / (δ * (T : ℝ)) ≤ δ := by
    rw [div_le_iff₀ (mul_pos hδ hT_pos)]
    have h1 : 4 * L * Δ ≤ (T : ℝ) * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hT_ge
    nlinarith
  have h4δ : δ + 3 * δ = ε := by dsimp only [δ]; ring
  linarith

end Theorem1Main

end Papers.arxiv_2610_25304
