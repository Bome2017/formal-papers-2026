module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.BandContraction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrated Active Discrepancy and Inactive Starting-Band Estimates

Layerwise active discrepancy bound (Step 1 of `prop:fixed-band`,
`eq:active-discrepancy-preabsorb`) and inactive starting-band bound (Step 2 of `prop:fixed-band`,
`eq:inactive-average`), averaged over $\theta \in (1, 2)$, formalized in Lean with standard Lean
axioms.

## Main declarations

- `activeDiscrepancyLayerBound`, `activeDiscrepancyLayerBound_def`: layerwise $\mathcal{F}_\theta$
  upper bound on $D_{\mathcal{E}_\theta}$ for $\ell \ge 64$.
- `localTVDiscrepancy_activeEvent_le_layerBound`, `integrableOn_activeDiscrepancyLayerBound`,
  `activeDiscrepancyLayerBound_integral_le`: pointwise discrepancy bound, integrability on $(1, 2)$,
  and integrated Step 1 estimate (`eq:active-discrepancy-preabsorb`).
- `inactiveBandMassBound`, `inactiveBandMassBound_def`: near-region and reciprocal-martingale
  tail upper bound on $\overline{A}_\theta(\ell)$.
- `inactiveBandMass_le_layerBound`, `integrableOn_inactiveBandMassBound`,
  `inactiveBandMassBound_integral_le`: pointwise inactive bound, integrability on $(1, 2)$, and
  integrated Step 2 estimate (`eq:inactive-average`).

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Section 3.1, Proof of Proposition `prop:fixed-band`, Steps 1–2).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section BandLayerBounds

private lemma revFiltration_le_bl (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma measurable_reverseProcess_bl {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (t : ℝ) : Measurable (reverseProcess T M f t) :=
  (measurable_reverseProcess_revFiltration T M f t).mono (revFiltration_le_bl n M t) le_rfl

private lemma measurable_powerCoupledProcess_bl {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) :
    Measurable (powerCoupledProcess T M f θ To ℓ To) :=
  (measurable_powerCoupledProcess_revFiltration T M f hθTo le_rfl ℓ).mono
    (revFiltration_le_bl n M To) le_rfl

private lemma revJumpRate_le_M_bl {n : ℕ} {a To T M t : ℝ} {f : (Fin n → Bool) → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a) (hM : kappa a ≤ M)
    (ht : t ≤ To) (hf : ∀ z, 0 < f z) (i : Fin n) (x : Fin n → Bool) :
    revJumpRate T t f i x ≤ M :=
  (revJumpRate_le ha0 ha1 hT ht hf i x).trans
    ((half_le_self (zero_lt_one.trans (one_lt_kappa ha0 ha1)).le).trans hM)

private lemma sum_inv_succ_sq_range_le (k : ℕ) :
    ∑ r ∈ Finset.range k, ((r : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  have h1 : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1), ((r : ℝ) + 1)⁻¹ ^ 2 ≤ 2 - ((m : ℝ) + 1)⁻¹ := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : ((m : ℝ) + 2)⁻¹ ^ 2 ≤ ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 2)⁻¹ := by
        have hdiff : ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 2)⁻¹ = (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ := by
          field_simp; ring
        rw [hdiff, inv_pow]
        exact inv_anti₀ (mul_pos hm1 hm2) (by nlinarith)
      have h12 : ((↑(m + 1) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [h12]
      linarith
  cases k with
  | zero => simp
  | succ m => exact (h1 m).trans (sub_le_self 2 (by positivity))

private def activeLayerEvent {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ ℓ : ℝ) (r : ℕ) : Set (CubePoissonSpace n) :=
  {ω | thetaGap T θ f ℓ (reverseProcess T M f θ ω) ∈ Set.Ico (r : ℝ) ((r : ℝ) + 1)}

private def activeTailEvent {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ ℓ : ℝ) (m : ℕ) : Set (CubePoissonSpace n) :=
  {ω | (m : ℝ) ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω)}

private lemma prob_activeLayerEvent_eq_logBandMass {n : ℕ} {a T M θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = 2 - Real.log a) (hM : kappa a ≤ M)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) (ℓ : ℝ) {r : ℕ} (hr : 10 ≤ r) :
    (cubePoissonMeasure (heatDensityMeasure T f) T M).real (activeLayerEvent T M f θ ℓ r) =
      logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ))) := by
  classical
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hT_nonneg : 0 ≤ T := by linarith
  have hθT : θ ≤ T := by linarith
  have hMpos : 0 < M := (zero_lt_one.trans (one_lt_kappa ha0 ha1)).trans_le hM
  have hM_rate : ∀ t ∈ Set.Icc 0 θ, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    revJumpRate_le_M_bl ha0 ha1 hT hM (ht.2.trans hθ2) hf i x
  let μ₀ := heatDensityMeasure T f
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_heatDensityMeasure (fun x ↦ (hf x).le) hf1 hT_nonneg
  let μ := cubePoissonMeasure μ₀ T M
  let S : Set (Fin n → Bool) := {x | thetaGap T θ f ℓ x ∈ Set.Ico (r : ℝ) ((r : ℝ) + 1)}
  let ψ : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ S then 1 else 0
  have hVθ_m := measurable_reverseProcess_bl T M f θ
  have hA_m : MeasurableSet (activeLayerEvent T M f θ ℓ r) :=
    ((Measurable.of_discrete (f := thetaGap T θ f ℓ)).comp hVθ_m) measurableSet_Ico
  have hL : μ.real (activeLayerEvent T M f θ ℓ r) =
      ∫ ω, ψ (reverseProcess T M f θ ω) ∂μ := by
    rw [show μ.real (activeLayerEvent T M f θ ℓ r) =
        ∫ ω, (activeLayerEvent T M f θ ℓ r).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
      rw [integral_indicator_const (1 : ℝ) hA_m, smul_eq_mul, mul_one]]
    congr 1; ext ω; dsimp only [ψ]
    by_cases hω : ω ∈ activeLayerEvent T M f θ ℓ r
    · have hxS : reverseProcess T M f θ ω ∈ S := hω
      rw [Set.indicator_of_mem hω]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hxS h).symm
    · have hxS : reverseProcess T M f θ ω ∉ S := hω
      rw [Set.indicator_of_notMem hω]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hxS).symm
  rw [hL, law_reverseProcess_eq_heatDensityMeasure hθ0 hθT hMpos hf hf1 hM_rate ψ,
    logBandMass_apply]
  congr 1; ext x
  have hiff : x ∈ S ↔
      Real.log (heatFlow (T - θ) f x) ∈ Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ)) := by
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc, thetaGap_def, revLogDensity_def]
    have hr0 : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    constructor
    · rintro ⟨h1, h2⟩
      have hmax : max 0 (ℓ - Real.log (heatFlow (T - θ) f x)) =
          ℓ - Real.log (heatFlow (T - θ) f x) :=
        max_eq_right (by linarith [le_max_iff.mp h1 |>.resolve_left (by linarith)])
      rw [hmax] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hsub : (r : ℝ) ≤ ℓ - Real.log (heatFlow (T - θ) f x) := by linarith
      rw [max_eq_right (by linarith)]
      exact ⟨hsub, by linarith⟩
  dsimp only [ψ]
  by_cases hx : x ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul,
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hx) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hx)]

private lemma localTVDiscrepancy_mono_union_le {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] (T M : ℝ) (f : (Fin n → Bool) → ℝ) {θ To : ℝ} (hθTo : θ ≤ To)
    (ℓ : ℝ) {s : Finset ℕ} {E : ℕ → Set (CubePoissonSpace n)}
    {E_tail A : Set (CubePoissonSpace n)}
    (hEm : ∀ r ∈ s, MeasurableSet (E r)) (hEtm : MeasurableSet E_tail)
    (hdisj : (↑s : Set ℕ).PairwiseDisjoint E)
    (hdisj_tail : ∀ r ∈ s, Disjoint (E r) E_tail)
    (hun : A = (⋃ r ∈ s, E r) ∪ E_tail) :
    localTVDiscrepancy μ₀ T M f θ To ℓ A ≤
      (∑ r ∈ s, localTVDiscrepancy μ₀ T M f θ To ℓ (E r)) +
        localTVDiscrepancy μ₀ T M f θ To ℓ E_tail := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  have hVTo_m := measurable_reverseProcess_bl T M f To
  have hWTo_m := measurable_powerCoupledProcess_bl T M f hθTo ℓ
  have hC0 : 0 ≤ (∑ r ∈ s, localTVDiscrepancy μ₀ T M f θ To ℓ (E r)) +
      localTVDiscrepancy μ₀ T M f θ To ℓ E_tail :=
    add_nonneg (Finset.sum_nonneg fun r _ ↦ localTVDiscrepancy_nonneg μ₀ T M f θ To ℓ (E r))
      (localTVDiscrepancy_nonneg μ₀ T M f θ To ℓ E_tail)
  refine localTVDiscrepancy_le_of_forall μ₀ T M f θ To ℓ A hC0 fun B ↦ ?_
  let BW : Set (CubePoissonSpace n) := (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B
  let BV : Set (CubePoissonSpace n) := (reverseProcess T M f To) ⁻¹' B
  have hBW_m : MeasurableSet BW := hWTo_m (Set.toFinite B).measurableSet
  have hBV_m : MeasurableSet BV := hVTo_m (Set.toFinite B).measurableSet
  have hdisj_un : Disjoint (⋃ r ∈ s, E r) E_tail :=
    Set.disjoint_iUnion_left.mpr fun r ↦ Set.disjoint_iUnion_left.mpr fun hr ↦ hdisj_tail r hr
  have hW_eq : μ.real (A ∩ BW) = (∑ r ∈ s, μ.real (E r ∩ BW)) + μ.real (E_tail ∩ BW) := by
    have hsplit : A ∩ BW = (⋃ r ∈ s, (E r ∩ BW)) ∪ (E_tail ∩ BW) := by
      ext ω; simp only [hun, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun ⟨r, hr, hEr⟩ ↦ Or.inl ⟨r, hr, hEr, h2⟩)
          (fun hEt ↦ Or.inr ⟨hEt, h2⟩),
        fun h ↦ h.elim (fun ⟨r, hr, hEr, h2⟩ ↦ ⟨Or.inl ⟨r, hr, hEr⟩, h2⟩)
          (fun ⟨hEt, h2⟩ ↦ ⟨Or.inr hEt, h2⟩)⟩
    rw [hsplit, measureReal_union (μ := μ)
        ((hdisj_un.mono_left (Set.iUnion_mono fun r ↦ Set.iUnion_mono fun _ ↦
          Set.inter_subset_left)).mono_right Set.inter_subset_left)
        (hEtm.inter hBW_m) (measure_ne_top μ _) (measure_ne_top μ _),
      measureReal_biUnion_finset (fun r₁ hr₁ r₂ hr₂ hne ↦
        (hdisj hr₁ hr₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun r hr ↦ (hEm r hr).inter hBW_m)]
  have hV_eq : μ.real (A ∩ BV) = (∑ r ∈ s, μ.real (E r ∩ BV)) + μ.real (E_tail ∩ BV) := by
    have hsplit : A ∩ BV = (⋃ r ∈ s, (E r ∩ BV)) ∪ (E_tail ∩ BV) := by
      ext ω; simp only [hun, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun ⟨r, hr, hEr⟩ ↦ Or.inl ⟨r, hr, hEr, h2⟩)
          (fun hEt ↦ Or.inr ⟨hEt, h2⟩),
        fun h ↦ h.elim (fun ⟨r, hr, hEr, h2⟩ ↦ ⟨Or.inl ⟨r, hr, hEr⟩, h2⟩)
          (fun ⟨hEt, h2⟩ ↦ ⟨Or.inr hEt, h2⟩)⟩
    rw [hsplit, measureReal_union (μ := μ)
        ((hdisj_un.mono_left (Set.iUnion_mono fun r ↦ Set.iUnion_mono fun _ ↦
          Set.inter_subset_left)).mono_right Set.inter_subset_left)
        (hEtm.inter hBV_m) (measure_ne_top μ _) (measure_ne_top μ _),
      measureReal_biUnion_finset (fun r₁ hr₁ r₂ hr₂ hne ↦
        (hdisj hr₁ hr₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun r hr ↦ (hEm r hr).inter hBV_m)]
  rw [hW_eq, hV_eq, show (∑ r ∈ s, μ.real (E r ∩ BW)) + μ.real (E_tail ∩ BW) -
      ((∑ r ∈ s, μ.real (E r ∩ BV)) + μ.real (E_tail ∩ BV)) =
      (∑ r ∈ s, (μ.real (E r ∩ BW) - μ.real (E r ∩ BV))) +
        (μ.real (E_tail ∩ BW) - μ.real (E_tail ∩ BV)) by
      rw [Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r _ ↦
        abs_measureReal_inter_sub_le_localTVDiscrepancy μ₀ T M f θ To ℓ (E r) B))
    (abs_measureReal_inter_sub_le_localTVDiscrepancy μ₀ T M f θ To ℓ E_tail B))

private lemma localTVDiscrepancy_on_thetaGap_ge_le {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hθ1 : To - θ ≤ 1)
    (hM : kappa a ≤ M) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A)
    (hAE : A ⊆ activeEvent T M f θ ℓ) {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ ω ∈ A, c ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω)) :
    localTVDiscrepancy μ₀ T M f θ To ℓ A ≤
      (15 * constK a * (c + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * (c + 1)⁻¹ ^ 2) *
        (cubePoissonMeasure μ₀ T M).real A := by
  let μ := cubePoissonMeasure μ₀ T M
  have hAm := revFiltration_le_bl n M θ A hA
  have hk1 := one_lt_kappa ha0 ha1
  have hk0 : 0 < kappa a := zero_lt_one.trans hk1
  have hL1 := one_le_lambdaConst ha0 ha1
  have hL0 : 0 < lambdaConst a := zero_lt_one.trans_le hL1
  have hc1 : 0 < c + 1 := by linarith
  have hP0 : 0 ≤ μ.real A := measureReal_nonneg
  have hVθ_m := measurable_reverseProcess_bl T M f θ
  have hr1_int : Integrable (fun ω ↦ (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹) μ := by
    classical
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun x ↦ (thetaGap T θ f ℓ x + 1)⁻¹)).comp
        hVθ_m).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω) := thetaGap_nonneg _ _ _ _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hr2_int : Integrable
      (fun ω ↦ (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2) μ := by
    classical
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun x ↦ (thetaGap T θ f ℓ x + 1)⁻¹ ^ 2)).comp
        hVθ_m).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω) := thetaGap_nonneg _ _ _ _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    nlinarith [show 0 ≤ (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ by positivity]
  have hI1 : (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ∂μ) ≤
      (c + 1)⁻¹ * μ.real A := by
    calc (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ∂μ)
        ≤ ∫ _ in A, (c + 1)⁻¹ ∂μ := by
          refine setIntegral_mono_on hr1_int.integrableOn (integrable_const _).integrableOn hAm
            fun ω hω ↦ ?_
          exact inv_anti₀ hc1 (by linarith [hgap ω hω])
      _ = (c + 1)⁻¹ * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hI2 : (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2 ∂μ) ≤
      (c + 1)⁻¹ ^ 2 * μ.real A := by
    calc (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2 ∂μ)
        ≤ ∫ _ in A, (c + 1)⁻¹ ^ 2 ∂μ := by
          refine setIntegral_mono_on hr2_int.integrableOn (integrable_const _).integrableOn hAm
            fun ω hω ↦ ?_
          have hinv : (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ≤ (c + 1)⁻¹ :=
            inv_anti₀ hc1 (by linarith [hgap ω hω])
          have hnn : 0 ≤ (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ := by
            have := thetaGap_nonneg T θ f ℓ (reverseProcess T M f θ ω); positivity
          nlinarith
      _ = (c + 1)⁻¹ ^ 2 * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  let U : ℝ := 25 * (kappa a / lambdaConst a) * (c + 1)⁻¹
  let V : ℝ := 25 * (kappa a - 1) * (c + 1)⁻¹ ^ 2
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hk1.le)) (sq_nonneg _)
  have hS_le : scoreEnergyOn μ₀ T M f θ To ℓ A ≤ (U + V) * μ.real A := by
    have hsc := scoreEnergyOn_le μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hA hAE
    have h1 : 25 * (kappa a / lambdaConst a) *
        (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ∂μ) ≤ U * μ.real A := by
      calc 25 * (kappa a / lambdaConst a) *
            (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ∂μ)
          ≤ (25 * (kappa a / lambdaConst a)) * ((c + 1)⁻¹ * μ.real A) :=
            mul_le_mul_of_nonneg_left hI1 (by positivity)
        _ = U * μ.real A := by dsimp only [U]; ring
    have h2 : 25 * (kappa a - 1) *
        (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2 ∂μ) ≤ V * μ.real A := by
      calc 25 * (kappa a - 1) *
            (∫ ω in A, (thetaGap T θ f ℓ (reverseProcess T M f θ ω) + 1)⁻¹ ^ 2 ∂μ)
          ≤ (25 * (kappa a - 1)) * ((c + 1)⁻¹ ^ 2 * μ.real A) :=
            mul_le_mul_of_nonneg_left hI2 (mul_nonneg (by norm_num) (sub_nonneg.mpr hk1.le))
        _ = V * μ.real A := by dsimp only [V]; ring
    linarith
  have hsqrt_le : Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * μ.real A) ≤
      (Real.sqrt U + Real.sqrt V) * μ.real A := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS_le hP0)
    have hadd : Real.sqrt (U + V) ≤ Real.sqrt U + Real.sqrt V := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hU0, Real.sq_sqrt hV0, Real.sqrt_nonneg U, Real.sqrt_nonneg V]
    rw [mul_assoc, ← sq, Real.sqrt_mul (add_nonneg hU0 hV0), Real.sqrt_sq hP0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hadd hP0)
  have hsqrtU : 3 * kappa a * lambdaConst a * Real.sqrt U =
      15 * constK a * (c + 1) ^ (-(1 / 2 : ℝ)) := by
    have hUeq : U = (5 * Real.sqrt (kappa a / lambdaConst a) * Real.sqrt (c + 1)⁻¹) ^ 2 := by
      dsimp only [U]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [hUeq, Real.sqrt_sq (by positivity), Real.sqrt_div hk0.le,
      Real.sqrt_inv, Real.rpow_neg hc1.le, ← Real.sqrt_eq_rpow]
    have hKeq : constK a = kappa a * Real.sqrt (kappa a) * Real.sqrt (lambdaConst a) := by
      rw [constK_def, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0,
        Real.rpow_one, ← Real.sqrt_eq_rpow (kappa a)]
    have hLsq : Real.sqrt (lambdaConst a) * Real.sqrt (lambdaConst a) = lambdaConst a :=
      Real.mul_self_sqrt hL0.le
    rw [hKeq]
    field_simp [(Real.sqrt_pos.mpr hL0).ne']
    nlinarith [hLsq]
  have hsqrtV : 3 * kappa a * lambdaConst a * Real.sqrt V ≤
      15 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹ := by
    have hV_le : V ≤ (5 * kappa a * (c + 1)⁻¹) ^ 2 := by
      dsimp only [V]
      have hκ_le : kappa a - 1 ≤ kappa a ^ 2 := by nlinarith
      nlinarith [sq_nonneg (c + 1)⁻¹]
    have h1 := Real.sqrt_le_sqrt hV_le
    rw [Real.sqrt_sq (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * kappa a * lambdaConst a)
    refine h2.trans_eq (by ring)
  have hlin : 10 * kappa a * lambdaConst a ^ 2 * (U + V) ≤
      250 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹ +
      250 * kappa a ^ 2 * lambdaConst a ^ 2 * (c + 1)⁻¹ ^ 2 := by
    have ht1 : 10 * kappa a * lambdaConst a ^ 2 * U =
        250 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹ := by
      dsimp only [U]; field_simp [hL0.ne']; ring
    have ht2 : 10 * kappa a * lambdaConst a ^ 2 * V ≤
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * (c + 1)⁻¹ ^ 2 := by
      dsimp only [V]
      have hκ_le : kappa a - 1 ≤ kappa a := by linarith
      nlinarith [sq_nonneg (lambdaConst a), sq_nonneg (c + 1)⁻¹]
    linarith
  have hdisc := localTVDiscrepancy_le μ₀ ha0 ha1 hT hθ0 hθTo hθ1 hM hf ℓ hA
  have hterm1 :
      3 * kappa a * lambdaConst a * Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * μ.real A) ≤
      (15 * constK a * (c + 1) ^ (-(1 / 2 : ℝ)) +
        15 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹) * μ.real A := by
    calc 3 * kappa a * lambdaConst a * Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * μ.real A)
        ≤ 3 * kappa a * lambdaConst a * ((Real.sqrt U + Real.sqrt V) * μ.real A) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (3 * kappa a * lambdaConst a * Real.sqrt U +
            3 * kappa a * lambdaConst a * Real.sqrt V) * μ.real A := by ring
      _ ≤ (15 * constK a * (c + 1) ^ (-(1 / 2 : ℝ)) +
            15 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹) * μ.real A :=
          mul_le_mul_of_nonneg_right (add_le_add hsqrtU.le hsqrtV) hP0
  have hterm2 : 10 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A ≤
      (250 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * (c + 1)⁻¹ ^ 2) * μ.real A := by
    calc 10 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A
        ≤ 10 * kappa a * lambdaConst a ^ 2 * ((U + V) * μ.real A) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
      _ = (10 * kappa a * lambdaConst a ^ 2 * (U + V)) * μ.real A := by ring
      _ ≤ (250 * kappa a ^ 2 * lambdaConst a * (c + 1)⁻¹ +
            250 * kappa a ^ 2 * lambdaConst a ^ 2 * (c + 1)⁻¹ ^ 2) * μ.real A :=
          mul_le_mul_of_nonneg_right hlin hP0
  linarith

/-- Explicit $\mathcal{F}_\theta$-layerwise upper bound on the active total variation discrepancy
$D_{\mathcal{E}_\theta}$ for $\ell \ge 64$ (Step 1 of `prop:fixed-band`). -/
@[expose] def activeDiscrepancyLayerBound {n : ℕ} (a T : ℝ) (f : (Fin n → Bool) → ℝ)
    (ℓ θ : ℝ) : ℝ :=
  let m := Nat.floor (ℓ / 2)
  (∑ r ∈ Finset.Ico 10 m,
    (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
      265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
      250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
      logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ)))) +
  (15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
    265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
    250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2)

/-- Definitional unfolding of `activeDiscrepancyLayerBound`. -/
lemma activeDiscrepancyLayerBound_def {n : ℕ} (a T : ℝ) (f : (Fin n → Bool) → ℝ)
    (ℓ θ : ℝ) :
    activeDiscrepancyLayerBound a T f ℓ θ =
      let m := Nat.floor (ℓ / 2)
      (∑ r ∈ Finset.Ico 10 m,
        (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
          250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
          logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ)))) +
      (15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2) := rfl

theorem localTVDiscrepancy_activeEvent_le_layerBound {n : ℕ} {a T M θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = 2 - Real.log a) (hM : kappa a ≤ M)
    (hθ1 : 1 < θ) (hθ2 : θ < 2) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) {ℓ : ℝ} (hℓ : 64 ≤ ℓ) :
    localTVDiscrepancy (heatDensityMeasure T f) T M f θ 2 ℓ
        (activeEvent T M f θ ℓ) ≤
      activeDiscrepancyLayerBound a T f ℓ θ := by
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hT0 : 0 ≤ T := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hθTo : θ ≤ 2 := hθ2.le
  have hθsub : 2 - θ ≤ 1 := by linarith
  let μ₀ := heatDensityMeasure T f
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_heatDensityMeasure (fun x ↦ (hf x).le) hf1 hT0
  let μ := cubePoissonMeasure μ₀ T M
  let m := Nat.floor (ℓ / 2)
  have hm32 : 32 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm10 : 10 ≤ m := by omega
  have hEr_meas : ∀ r : ℕ, MeasurableSet[revFiltration n M θ] (activeLayerEvent T M f θ ℓ r) :=
    fun r ↦ let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M θ
      ((Measurable.of_discrete (f := thetaGap T θ f ℓ)).comp
        (measurable_reverseProcess_revFiltration T M f θ)) measurableSet_Ico
  have hEt_meas : MeasurableSet[revFiltration n M θ] (activeTailEvent T M f θ ℓ m) :=
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M θ
    measurableSet_le measurable_const
      ((Measurable.of_discrete (f := thetaGap T θ f ℓ)).comp
        (measurable_reverseProcess_revFiltration T M f θ))
  have hpart : activeEvent T M f θ ℓ =
      (⋃ r ∈ Finset.Ico 10 m, activeLayerEvent T M f θ ℓ r) ∪ activeTailEvent T M f θ ℓ m := by
    ext ω; simp only [activeEvent_def, activeLayerEvent, activeTailEvent, Set.mem_union,
      Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, Set.mem_ofPred_eq, exists_prop]
    set R := thetaGap T θ f ℓ (reverseProcess T M f θ ω)
    constructor
    · intro hR10
      by_cases hRm : (m : ℝ) ≤ R
      · exact Or.inr hRm
      · push Not at hRm
        let r := Nat.floor R
        refine Or.inl ⟨r, ⟨Nat.le_floor (by exact_mod_cast hR10), ?_⟩,
          Nat.floor_le (thetaGap_nonneg _ _ _ _ _), Nat.lt_floor_add_one R⟩
        by_contra hrm; push Not at hrm
        have h1 : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hrm
        linarith [Nat.floor_le (thetaGap_nonneg T θ f ℓ (reverseProcess T M f θ ω))]
    · rintro (⟨r, ⟨hr10, _⟩, ⟨hrR, _⟩⟩ | hmR)
      · have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
        exact hr10'.trans hrR
      · have hm10' : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
        exact hm10'.trans hmR
  have hdisj : (↑(Finset.Ico 10 m) : Set ℕ).PairwiseDisjoint (activeLayerEvent T M f θ ℓ) := by
    intro r₁ _ r₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have h1' : thetaGap T θ f ℓ (reverseProcess T M f θ ω) ∈ Set.Ico (r₁ : ℝ) ((r₁ : ℝ) + 1) := h1
    have h2' : thetaGap T θ f ℓ (reverseProcess T M f θ ω) ∈ Set.Ico (r₂ : ℝ) ((r₂ : ℝ) + 1) := h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h12 : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1'.2, h2'.1]
    · have h12 : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2'.2, h1'.1]
  have hdisj_tail : ∀ r ∈ Finset.Ico 10 m,
      Disjoint (activeLayerEvent T M f θ ℓ r) (activeTailEvent T M f θ ℓ m) := fun r hr ↦ by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have h1' : thetaGap T θ f ℓ (reverseProcess T M f θ ω) < (r : ℝ) + 1 := h1.2
    have h2' : (m : ℝ) ≤ thetaGap T θ f ℓ (reverseProcess T M f θ ω) := h2
    have hrm : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hr).2
    linarith
  have hsum_bd := localTVDiscrepancy_mono_union_le μ₀ T M f hθTo ℓ
    (fun r _ ↦ revFiltration_le_bl n M θ _ (hEr_meas r))
    (revFiltration_le_bl n M θ _ hEt_meas) hdisj hdisj_tail hpart
  have hlayer_le : ∀ r ∈ Finset.Ico 10 m,
      localTVDiscrepancy μ₀ T M f θ 2 ℓ (activeLayerEvent T M f θ ℓ r) ≤
        (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
          250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
          logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ))) := fun r hr ↦ by
    have hr10 : 10 ≤ r := (Finset.mem_Ico.mp hr).1
    have hsub : activeLayerEvent T M f θ ℓ r ⊆ activeEvent T M f θ ℓ := fun ω hω ↦ by
      have h10 : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
      exact h10.trans hω.1
    have hle := localTVDiscrepancy_on_thetaGap_ge_le μ₀ ha0 ha1 hT hθ0 hθTo hθsub hM hf ℓ
      (hEr_meas r) hsub (Nat.cast_nonneg r) (fun _ hω ↦ hω.1)
    rwa [prob_activeLayerEvent_eq_logBandMass ha0 ha1 hT hM hθ0 hθTo hf hf1 ℓ hr10] at hle
  have htail_le : localTVDiscrepancy μ₀ T M f θ 2 ℓ (activeTailEvent T M f θ ℓ m) ≤
      15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 := by
    have hk1 := one_lt_kappa ha0 ha1
    have hk0 : 0 < kappa a := zero_lt_one.trans hk1
    have hL0 : 0 < lambdaConst a := zero_lt_one.trans_le (one_le_lambdaConst ha0 ha1)
    have hK0 : 0 < constK a := zero_lt_one.trans (one_lt_constK ha0 ha1)
    have hsub : activeTailEvent T M f θ ℓ m ⊆ activeEvent T M f θ ℓ := fun ω hω ↦ by
      have h10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
      exact h10.trans hω
    have hle := localTVDiscrepancy_on_thetaGap_ge_le μ₀ ha0 ha1 hT hθ0 hθTo hθsub hM hf ℓ
      hEt_meas hsub (Nat.cast_nonneg m) (fun _ hω ↦ hω)
    have hP1 : μ.real (activeTailEvent T M f θ ℓ m) ≤ 1 := measureReal_le_one
    have hc_nn : 0 ≤ 15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 := by positivity
    exact hle.trans (mul_le_of_le_one_right hc_nn hP1)
  rw [activeDiscrepancyLayerBound_def]
  exact hsum_bd.trans (add_le_add (Finset.sum_le_sum hlayer_le) htail_le)

theorem integrableOn_activeDiscrepancyLayerBound {n : ℕ} {a T : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = 2 - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) (ℓ : ℝ) :
    IntegrableOn (activeDiscrepancyLayerBound a T f ℓ) (Set.Ioo (1 : ℝ) 2) volume := by
  let m := Nat.floor (ℓ / 2)
  have h1 : IntegrableOn (fun θ ↦ ∑ r ∈ Finset.Ico 10 m,
      (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
        logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ))))
      (Set.Ioo (1 : ℝ) 2) volume :=
    integrable_finsetSum (Finset.Ico 10 m) fun r _ ↦
      (integrableOn_Ioo_one_two_logBandMass ha0 ha1 hT hf hf1 measurableSet_Ioc).const_mul _
  have h2 : IntegrableOn (fun _ : ℝ ↦
      15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2)
      (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  exact (h1.add h2).congr_fun
    (fun θ _ ↦ (activeDiscrepancyLayerBound_def a T f ℓ θ).symm) measurableSet_Ioo

theorem activeDiscrepancyLayerBound_integral_le {n : ℕ} {a T : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = 2 - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) {ℓ : ℝ} (hℓ : 64 ≤ ℓ) :
    (∫ θ in Set.Ioo (1 : ℝ) 2, activeDiscrepancyLayerBound a T f ℓ θ) ≤
      6000 * constK a / Real.sqrt ℓ +
      52000 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ +
      97000 * kappa a ^ 2 * lambdaConst a ^ 2 / ℓ := by
  let m := Nat.floor (ℓ / 2)
  have hm32 : 32 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ ℓ / 2 := Nat.floor_le (by linarith)
  have hm_lt : ℓ / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (ℓ / 2)
  have hℓ0 : 0 < ℓ := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have he_lt : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hk1 := one_lt_kappa ha0 ha1
  have hk0 : 0 < kappa a := zero_lt_one.trans hk1
  have hL0 : 0 < lambdaConst a := zero_lt_one.trans_le (one_le_lambdaConst ha0 ha1)
  have hK0 : 0 < constK a := zero_lt_one.trans (one_lt_constK ha0 ha1)
  have h_sum_int : ∀ r ∈ Finset.Ico 10 m,
      IntegrableOn (fun θ ↦
        (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
          250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
          logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ))))
        (Set.Ioo (1 : ℝ) 2) volume := fun r _ ↦
    (integrableOn_Ioo_one_two_logBandMass ha0 ha1 hT hf hf1 measurableSet_Ioc).const_mul _
  have h_sum_le : (∫ θ in Set.Ioo (1 : ℝ) 2, ∑ r ∈ Finset.Ico 10 m,
      (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
        logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ)))) ≤
      (192 / ℓ) * ∑ r ∈ Finset.Ico 10 m,
        (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
          250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) := by
    rw [integral_finsetSum _ h_sum_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_lt : r < m := (Finset.mem_Ico.mp hr).2
    have hr1_le : (r : ℝ) + 1 ≤ ℓ / 2 := by
      have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr_lt
      linarith
    have hr_gt2 : 2 < ℓ - (r : ℝ) - 1 := by linarith
    have hint_r :
        (∫ θ in Set.Ioo (1 : ℝ) 2,
          logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ)))) ≤
          32 * Real.exp 1 / (ℓ - (r : ℝ) - 1) := by
      simpa only [show ℓ - (r : ℝ) - 1 + 1 = ℓ - (r : ℝ) by ring] using
        integral_Ioo_one_two_logBandMass_le ha0 ha1 hT hf hf1 hr_gt2
    have hdiv_r : 32 * Real.exp 1 / (ℓ - (r : ℝ) - 1) ≤ 192 / ℓ := by
      have h1 : ℓ / 2 ≤ ℓ - (r : ℝ) - 1 := by linarith
      calc 32 * Real.exp 1 / (ℓ - (r : ℝ) - 1)
          ≤ 32 * 3 / (ℓ / 2) := div_le_div₀ (by positivity) (by linarith) (by linarith) h1
        _ = 192 / ℓ := by ring
    rw [integral_const_mul, mul_comm (192 / ℓ)]
    exact mul_le_mul_of_nonneg_left (hint_r.trans hdiv_r) (by positivity)
  have hIco_sub : Finset.Ico 10 m ⊆ Finset.range m := fun r hr ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
  have h1_Ico : ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt ℓ := by
    calc ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ))
        ≤ ∑ r ∈ Finset.range m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
            fun r _ _ ↦ Real.rpow_nonneg (by positivity) _
      _ ≤ 2 * Real.sqrt (m : ℝ) := sum_rpow_neg_half_le m
      _ ≤ 2 * Real.sqrt ℓ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
          (by norm_num)
  have h2_Ico : ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ ≤ Real.log (Real.exp 1 * ℓ) := by
    calc ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹
        ≤ ∑ r ∈ Finset.range m, ((r : ℝ) + 1)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun r _ _ ↦ by positivity
      _ ≤ Real.log (Real.exp 1 * (m : ℝ)) := sum_inv_succ_le m hm1
      _ ≤ Real.log (Real.exp 1 * ℓ) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) he_pos.le)
  have h3_Ico : ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ ^ 2 ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ sq_nonneg _).trans
      (sum_inv_succ_sq_range_le m)
  have hsplit_sum : ∑ r ∈ Finset.Ico 10 m,
      (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) =
      15 * constK a * ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
      265 * kappa a ^ 2 * lambdaConst a * ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ +
      250 * kappa a ^ 2 * lambdaConst a ^ 2 * ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ ^ 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsqrt_rel : Real.sqrt ℓ / ℓ = 1 / Real.sqrt ℓ := by
    have hsq := Real.mul_self_sqrt hℓ0.le
    field_simp [hℓ0.ne', hsqrt_pos.ne']; linarith [hsq]
  have h_sum_bd : (192 / ℓ) * ∑ r ∈ Finset.Ico 10 m,
      (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) ≤
      5760 * constK a / Real.sqrt ℓ +
      50880 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ +
      96000 * kappa a ^ 2 * lambdaConst a ^ 2 / ℓ := by
    rw [hsplit_sum]
    have ht1 : (192 / ℓ) * (15 * constK a * ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤
        5760 * constK a / Real.sqrt ℓ := by
      have hm1 := mul_le_mul_of_nonneg_left h1_Ico (by positivity : 0 ≤ (192 / ℓ) * (15 * constK a))
      calc (192 / ℓ) * (15 * constK a * ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
          = ((192 / ℓ) * (15 * constK a)) *
              ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ ((192 / ℓ) * (15 * constK a)) * (2 * Real.sqrt ℓ) := hm1
        _ = 5760 * constK a * (Real.sqrt ℓ / ℓ) := by ring
        _ = 5760 * constK a / Real.sqrt ℓ := by rw [hsqrt_rel]; ring
    have ht2 : (192 / ℓ) * (265 * kappa a ^ 2 * lambdaConst a *
          ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹) ≤
        50880 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ := by
      have hm2 := mul_le_mul_of_nonneg_left h2_Ico
        (by positivity : 0 ≤ (192 / ℓ) * (265 * kappa a ^ 2 * lambdaConst a))
      calc (192 / ℓ) * (265 * kappa a ^ 2 * lambdaConst a * ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹)
          = ((192 / ℓ) * (265 * kappa a ^ 2 * lambdaConst a)) *
              ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ := by ring
        _ ≤ ((192 / ℓ) * (265 * kappa a ^ 2 * lambdaConst a)) * Real.log (Real.exp 1 * ℓ) := hm2
        _ = 50880 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ := by ring
    have ht3 : (192 / ℓ) * (250 * kappa a ^ 2 * lambdaConst a ^ 2 *
          ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ ^ 2) ≤
        96000 * kappa a ^ 2 * lambdaConst a ^ 2 / ℓ := by
      have hm3 := mul_le_mul_of_nonneg_left h3_Ico
        (by positivity : 0 ≤ (192 / ℓ) * (250 * kappa a ^ 2 * lambdaConst a ^ 2))
      calc (192 / ℓ) * (250 * kappa a ^ 2 * lambdaConst a ^ 2 *
            ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ ^ 2)
          = ((192 / ℓ) * (250 * kappa a ^ 2 * lambdaConst a ^ 2)) *
              ∑ r ∈ Finset.Ico 10 m, ((r : ℝ) + 1)⁻¹ ^ 2 := by ring
        _ ≤ ((192 / ℓ) * (250 * kappa a ^ 2 * lambdaConst a ^ 2)) * 2 := hm3
        _ = 96000 * kappa a ^ 2 * lambdaConst a ^ 2 / ℓ := by ring
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add ht1 ht2) ht3
  have htail_const : (∫ _ in Set.Ioo (1 : ℝ) 2,
      (15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2)) =
      15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
      265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
      250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  have htail_bd : 15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
      265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
      250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 ≤
      240 * constK a / Real.sqrt ℓ +
      1120 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ +
      1000 * kappa a ^ 2 * lambdaConst a ^ 2 / ℓ := by
    have hm1_inv : ((m : ℝ) + 1)⁻¹ ≤ 2 / ℓ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) hℓ0]; linarith
    have hm1_rhalf : ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 / Real.sqrt ℓ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]
      calc (1 : ℝ) / Real.sqrt ((m : ℝ) + 1) ≤ 1 / Real.sqrt (ℓ / 2) :=
            div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith))
              (Real.sqrt_le_sqrt hm_lt.le)
        _ ≤ 2 / Real.sqrt ℓ := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hsqrt_pos]
            have h1 : Real.sqrt ℓ ^ 2 ≤ (2 * Real.sqrt (ℓ / 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hℓ0.le, Real.sq_sqrt (by linarith)]; linarith
            linarith [le_of_sq_le_sq h1 (by positivity)]
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 * ℓ) := by
      rw [Real.log_mul he_pos.ne' hℓ0.ne', Real.log_exp]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ ℓ)]
    have hm1_sq : ((m : ℝ) + 1)⁻¹ ^ 2 ≤ 4 / ℓ := by
      have hsq : ((m : ℝ) + 1)⁻¹ ^ 2 ≤ (2 / ℓ) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hm1_inv
      have h4 : (2 / ℓ) ^ 2 ≤ 4 / ℓ := by
        calc (2 / ℓ) ^ 2 = 4 / (ℓ * ℓ) := by ring
          _ ≤ 4 / (ℓ * 1) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hℓ0 zero_lt_one)
              (mul_le_mul_of_nonneg_left (by linarith) hℓ0.le)
          _ = 4 / ℓ := by ring
      exact hsq.trans h4
    have h1 : 15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 240 * constK a / Real.sqrt ℓ := by
      calc 15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))
          ≤ 15 * constK a * (2 / Real.sqrt ℓ) :=
            mul_le_mul_of_nonneg_left hm1_rhalf (by positivity)
        _ = 30 * constK a / Real.sqrt ℓ := by ring
        _ ≤ 240 * constK a / Real.sqrt ℓ := by
            rw [div_le_div_iff_of_pos_right hsqrt_pos]; linarith
    have h2 : 265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ ≤
        1120 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ := by
      calc 265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹
          ≤ 265 * kappa a ^ 2 * lambdaConst a * (2 / ℓ) :=
            mul_le_mul_of_nonneg_left hm1_inv (by positivity)
        _ = 530 * kappa a ^ 2 * lambdaConst a / ℓ := by ring
        _ ≤ 1120 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * ℓ) / ℓ := by
            rw [div_le_div_iff_of_pos_right hℓ0]
            nlinarith [show (0 : ℝ) ≤ kappa a ^ 2 * lambdaConst a by positivity]
    have h3 : 250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 ≤
        1000 * kappa a ^ 2 * lambdaConst a ^ 2 / ℓ :=
      (mul_le_mul_of_nonneg_left hm1_sq (by positivity)).trans_eq (by ring)
    exact add_le_add (add_le_add h1 h2) h3
  have h1_int : IntegrableOn (fun θ ↦ ∑ r ∈ Finset.Ico 10 m,
      (15 * constK a * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((r : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((r : ℝ) + 1)⁻¹ ^ 2) *
        logBandMass (T - θ) f (Set.Ioc (ℓ - (r : ℝ) - 1) (ℓ - (r : ℝ))))
      (Set.Ioo (1 : ℝ) 2) volume := integrable_finsetSum _ h_sum_int
  have h2_int : IntegrableOn (fun _ : ℝ ↦
      15 * constK a * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        265 * kappa a ^ 2 * lambdaConst a * ((m : ℝ) + 1)⁻¹ +
        250 * kappa a ^ 2 * lambdaConst a ^ 2 * ((m : ℝ) + 1)⁻¹ ^ 2)
      (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  simp_rw [activeDiscrepancyLayerBound_def]
  rw [integral_add h1_int h2_int, htail_const]
  exact (add_le_add (h_sum_le.trans h_sum_bd) htail_bd).trans_eq (by ring)

/-- Explicit upper bound on the inactive band mass $\overline{A}_\theta(\ell)$ for $\ell \ge 64$
(Step 2 of `prop:fixed-band`). -/
@[expose] def inactiveBandMassBound {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ)
    (ℓ θ : ℝ) : ℝ :=
  let Kmax := Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - (ℓ + 2)))
  (∑ k ∈ Finset.range 12,
    logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1))) +
  ∑ k ∈ Finset.range Kmax,
    Real.exp (-1 - (k : ℝ)) *
      logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ)))

/-- Definitional unfolding of `inactiveBandMassBound`. -/
lemma inactiveBandMassBound_def {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (ℓ θ : ℝ) :
    inactiveBandMassBound T f ℓ θ =
      let Kmax := Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - (ℓ + 2)))
      (∑ k ∈ Finset.range 12,
        logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1))) +
      ∑ k ∈ Finset.range Kmax,
        Real.exp (-1 - (k : ℝ)) *
          logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))) := rfl

theorem inactiveBandMass_le_layerBound {n : ℕ} {a T M θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = 2 - Real.log a) (hM : kappa a ≤ M)
    (hθ1 : 1 < θ) (hθ2 : θ < 2) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) (ℓ : ℝ) :
    inactiveBandMass (heatDensityMeasure T f) T M f θ 2 ℓ ≤
      inactiveBandMassBound T f ℓ θ := by
  classical
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hT0 : 0 ≤ T := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hθTo : θ ≤ 2 := hθ2.le
  have hθT : θ ≤ T := by linarith
  have hMpos : 0 < M := (zero_lt_one.trans (one_lt_kappa ha0 ha1)).trans_le hM
  have hM_rate_0θ : ∀ t ∈ Set.Icc 0 θ, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    revJumpRate_le_M_bl ha0 ha1 hT hM (ht.2.trans hθTo) hf i x
  have hM_rate_θ2 : ∀ t ∈ Set.Icc θ 2, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    revJumpRate_le_M_bl ha0 ha1 hT hM ht.2 hf i x
  let μ₀ := heatDensityMeasure T f
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_heatDensityMeasure (fun x ↦ (hf x).le) hf1 hT0
  let μ := cubePoissonMeasure μ₀ T M
  let Kmax := Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - (ℓ + 2)))
  let BV : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T 2 f (reverseProcess T M f 2 ω) ∈ Set.Ioc ℓ (ℓ + 1)}
  let Near : ℕ → Set (CubePoissonSpace n) := fun k ↦
    {ω | revLogDensity T θ f (reverseProcess T M f θ ω) ∈
      Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)}
  let High : ℕ → Set (CubePoissonSpace n) := fun k ↦
    {ω | revLogDensity T θ f (reverseProcess T M f θ ω) ∈
      Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))}
  have hVθ_m := measurable_reverseProcess_bl T M f θ
  have hV2_m := measurable_reverseProcess_bl T M f 2
  have hNear_m : ∀ k, MeasurableSet (Near k) := fun k ↦
    ((Measurable.of_discrete (f := revLogDensity T θ f)).comp hVθ_m) measurableSet_Ioc
  have hHigh_meas : ∀ k, MeasurableSet[revFiltration n M θ] (High k) := fun k ↦
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M θ
    ((Measurable.of_discrete (f := revLogDensity T θ f)).comp
      (measurable_reverseProcess_revFiltration T M f θ)) measurableSet_Ioc
  have hHigh_m : ∀ k, MeasurableSet (High k) := fun k ↦
    revFiltration_le_bl n M θ _ (hHigh_meas k)
  have hsub_cov : (activeEvent T M f θ ℓ)ᶜ ⊆
      (⋃ k ∈ Finset.range 12, Near k) ∪ (⋃ k ∈ Finset.range Kmax, High k) := by
    intro ω hω
    have hlt := lt_revLogDensity_of_notMem_activeEvent hω
    have hbd : revLogDensity T θ f (reverseProcess T M f θ ω) ≤ (n : ℝ) * Real.log 2 :=
      revLogDensity_le_mul_log_two hf hf1 hθT _
    have hKmax_ge : (n : ℝ) * Real.log 2 ≤ ℓ + 2 + (Kmax : ℝ) := by
      have h1 : (n : ℝ) * Real.log 2 - (ℓ + 2) ≤ (Kmax : ℝ) :=
        (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith
    set v := revLogDensity T θ f (reverseProcess T M f θ ω)
    by_cases hv : v ≤ ℓ + 2
    · refine Or.inl (Set.mem_iUnion₂.mpr ?_)
      let q := Nat.floor (v - (ℓ - 10))
      have hpos : 0 < v - (ℓ - 10) := sub_pos.mpr hlt
      by_cases hint : (q : ℝ) = v - (ℓ - 10)
      · have hq1 : 1 ≤ q := by
          by_contra h0; have hq0 : q = 0 := by omega
          rw [hq0, Nat.cast_zero] at hint; linarith
        refine ⟨q - 1, Finset.mem_range.mpr ?_, ?_⟩
        · have h12 : (q : ℝ) ≤ 12 := by rw [hint]; linarith
          have hqn : q ≤ 12 := Nat.cast_le.mp h12
          omega
        · have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
          exact ⟨by linarith, by linarith⟩
      · refine ⟨q, Finset.mem_range.mpr ?_, ?_⟩
        · have hq12 : (q : ℝ) < 12 := by
            have := lt_of_le_of_ne (Nat.floor_le hpos.le) hint
            linarith
          exact Nat.cast_lt.mp hq12
        · have hlt_q := lt_of_le_of_ne (Nat.floor_le hpos.le) hint
          have hgt_q := Nat.lt_floor_add_one (v - (ℓ - 10))
          exact ⟨by linarith, by linarith⟩
    · push Not at hv
      refine Or.inr (Set.mem_iUnion₂.mpr ?_)
      let k := Nat.floor (v - (ℓ + 2))
      have hpos : 0 < v - (ℓ + 2) := sub_pos.mpr hv
      by_cases hint : (k : ℝ) = v - (ℓ + 2)
      · have hk1 : 1 ≤ k := by
          by_contra h0; have hk0 : k = 0 := by omega
          rw [hk0, Nat.cast_zero] at hint; linarith
        refine ⟨k - 1, Finset.mem_range.mpr ?_, ?_⟩
        · have hkK : (k : ℝ) ≤ (Kmax : ℝ) := by rw [hint]; linarith
          have hkn : k ≤ Kmax := Nat.cast_le.mp hkK
          omega
        · have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
          exact ⟨by linarith, by linarith⟩
      · refine ⟨k, Finset.mem_range.mpr ?_, ?_⟩
        · have hkK : (k : ℝ) < (Kmax : ℝ) := by
            have := lt_of_le_of_ne (Nat.floor_le hpos.le) hint
            linarith
          exact Nat.cast_lt.mp hkK
        · have hlt_k := lt_of_le_of_ne (Nat.floor_le hpos.le) hint
          have hgt_k := Nat.lt_floor_add_one (v - (ℓ + 2))
          exact ⟨by linarith, by linarith⟩
  have hcov_BV : (activeEvent T M f θ ℓ)ᶜ ∩ BV ⊆
      (⋃ k ∈ Finset.range 12, (Near k ∩ BV)) ∪ (⋃ k ∈ Finset.range Kmax, (High k ∩ BV)) := by
    intro ω ⟨hω1, hω2⟩
    rcases hsub_cov hω1 with hN | hH
    · obtain ⟨k, hk, hNk⟩ := Set.mem_iUnion₂.mp hN
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, hNk, hω2⟩)
    · obtain ⟨k, hk, hHk⟩ := Set.mem_iUnion₂.mp hH
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hHk, hω2⟩)
  have hNear_prob : ∀ k : ℕ, μ.real (Near k) =
      logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)) := by
    intro k
    let S : Set (Fin n → Bool) :=
      {x | revLogDensity T θ f x ∈ Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)}
    let ψ : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ S then 1 else 0
    have hL : μ.real (Near k) = ∫ ω, ψ (reverseProcess T M f θ ω) ∂μ := by
      rw [show μ.real (Near k) = ∫ ω, (Near k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
        rw [integral_indicator_const (1 : ℝ) (hNear_m k), smul_eq_mul, mul_one]]
      congr 1; ext ω; dsimp only [ψ]
      by_cases hω : ω ∈ Near k
      · have hxS : reverseProcess T M f θ ω ∈ S := hω
        rw [Set.indicator_of_mem hω]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hxS h).symm
      · have hxS : reverseProcess T M f θ ω ∉ S := hω
        rw [Set.indicator_of_notMem hω]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hxS).symm
    rw [hL, law_reverseProcess_eq_heatDensityMeasure hθ0 hθT hMpos hf hf1 hM_rate_0θ ψ,
      logBandMass_apply]
    congr 1; ext x
    have hiff : x ∈ S ↔ Real.log (heatFlow (T - θ) f x) ∈
        Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1) := by
      simp only [S, revLogDensity_def]; rfl
    dsimp only [ψ]
    by_cases hx : x ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hx) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hx)]
  have hHigh_prob : ∀ k : ℕ, μ.real (High k) =
      logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))) := by
    intro k
    let S : Set (Fin n → Bool) :=
      {x | revLogDensity T θ f x ∈ Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))}
    let ψ : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ S then 1 else 0
    have hL : μ.real (High k) = ∫ ω, ψ (reverseProcess T M f θ ω) ∂μ := by
      rw [show μ.real (High k) = ∫ ω, (High k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
        rw [integral_indicator_const (1 : ℝ) (hHigh_m k), smul_eq_mul, mul_one]]
      congr 1; ext ω; dsimp only [ψ]
      by_cases hω : ω ∈ High k
      · have hxS : reverseProcess T M f θ ω ∈ S := hω
        rw [Set.indicator_of_mem hω]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hxS h).symm
      · have hxS : reverseProcess T M f θ ω ∉ S := hω
        rw [Set.indicator_of_notMem hω]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hxS).symm
    rw [hL, law_reverseProcess_eq_heatDensityMeasure hθ0 hθT hMpos hf hf1 hM_rate_0θ ψ,
      logBandMass_apply]
    congr 1; ext x
    have hiff : x ∈ S ↔ Real.log (heatFlow (T - θ) f x) ∈
        Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ)) := by
      simp only [S, revLogDensity_def]; rfl
    dsimp only [ψ]
    by_cases hx : x ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hx) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hx)]
  have hNear_le : μ.real (⋃ k ∈ Finset.range 12, (Near k ∩ BV)) ≤
      ∑ k ∈ Finset.range 12,
        logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)) := by
    calc μ.real (⋃ k ∈ Finset.range 12, (Near k ∩ BV))
        ≤ ∑ k ∈ Finset.range 12, μ.real (Near k ∩ BV) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range 12, μ.real (Near k) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_mono Set.inter_subset_left
      _ = ∑ k ∈ Finset.range 12,
            logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ hNear_prob k
  have hHigh_le : μ.real (⋃ k ∈ Finset.range Kmax, (High k ∩ BV)) ≤
      ∑ k ∈ Finset.range Kmax, Real.exp (-1 - (k : ℝ)) *
        logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))) := by
    calc μ.real (⋃ k ∈ Finset.range Kmax, (High k ∩ BV))
        ≤ ∑ k ∈ Finset.range Kmax, μ.real (High k ∩ BV) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range Kmax, Real.exp (-1 - (k : ℝ)) * μ.real (High k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hsub_le : High k ∩ BV ⊆
              High k ∩ {ω | revLogDensity T 2 f (reverseProcess T M f 2 ω) ≤ ℓ + 1} :=
            Set.inter_subset_inter_right _ fun ω hω ↦ hω.2
          have hprob_bd := prob_revLogDensity_le_of_setIntegral μ₀ hθ0 hθTo
            (by linarith : (2 : ℝ) ≤ T) hMpos hf hM_rate_θ2 (hHigh_meas k) (ℓ + 1)
          have hint_bd : (∫ ω in High k,
              Real.exp ((ℓ + 1) - revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ) ≤
              Real.exp (-1 - (k : ℝ)) * μ.real (High k) := by
            let g_exp : (Fin n → Bool) → ℝ := fun x ↦ Real.exp ((ℓ + 1) - revLogDensity T θ f x)
            have he_int : Integrable (fun ω ↦ g_exp (reverseProcess T M f θ ω)) μ :=
              Integrable.of_bound
                ((Measurable.of_discrete (f := g_exp)).comp hVθ_m).aestronglyMeasurable
                (∑ x : Fin n → Bool, |g_exp x|)
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_eq_abs]
                  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g_exp x)) (Finset.mem_univ _))
            calc (∫ ω in High k,
                  Real.exp ((ℓ + 1) - revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ)
                ≤ ∫ _ in High k, Real.exp (-1 - (k : ℝ)) ∂μ := by
                  refine setIntegral_mono_on he_int.integrableOn
                    (integrable_const _).integrableOn (hHigh_m k) fun ω hω ↦
                    Real.exp_le_exp.mpr (by linarith [hω.1])
              _ = Real.exp (-1 - (k : ℝ)) * μ.real (High k) := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact (measureReal_mono hsub_le).trans (hprob_bd.trans hint_bd)
      _ = ∑ k ∈ Finset.range Kmax, Real.exp (-1 - (k : ℝ)) *
            logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hHigh_prob k]
  rw [inactiveBandMass_def, inactiveBandMassBound_def]
  exact ((measureReal_mono hcov_BV).trans (measureReal_union_le _ _)).trans
    (add_le_add hNear_le hHigh_le)

theorem integrableOn_inactiveBandMassBound {n : ℕ} {a T : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = 2 - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) (ℓ : ℝ) :
    IntegrableOn (inactiveBandMassBound T f ℓ) (Set.Ioo (1 : ℝ) 2) volume := by
  let Kmax := Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - (ℓ + 2)))
  have h1 : IntegrableOn (fun θ ↦ ∑ k ∈ Finset.range 12,
      logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)))
      (Set.Ioo (1 : ℝ) 2) volume :=
    integrable_finsetSum (Finset.range 12) fun k _ ↦
      integrableOn_Ioo_one_two_logBandMass ha0 ha1 hT hf hf1 measurableSet_Ioc
  have h2 : IntegrableOn (fun θ ↦ ∑ k ∈ Finset.range Kmax,
      Real.exp (-1 - (k : ℝ)) *
        logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))))
      (Set.Ioo (1 : ℝ) 2) volume :=
    integrable_finsetSum (Finset.range Kmax) fun k _ ↦
      (integrableOn_Ioo_one_two_logBandMass ha0 ha1 hT hf hf1 measurableSet_Ioc).const_mul _
  exact (h1.add h2).congr_fun
    (fun θ _ ↦ (inactiveBandMassBound_def T f ℓ θ).symm) measurableSet_Ioo

theorem inactiveBandMassBound_integral_le {n : ℕ} {a T : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = 2 - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) {ℓ : ℝ} (hℓ : 64 ≤ ℓ) :
    (∫ θ in Set.Ioo (1 : ℝ) 2, inactiveBandMassBound T f ℓ θ) ≤ 2400 / ℓ := by
  let Kmax := Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - (ℓ + 2)))
  have hℓ0 : 0 < ℓ := by linarith
  have he_lt : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1_int : ∀ k ∈ Finset.range 12,
      IntegrableOn (fun θ ↦
        logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)))
        (Set.Ioo (1 : ℝ) 2) volume := fun k _ ↦
    integrableOn_Ioo_one_two_logBandMass ha0 ha1 hT hf hf1 measurableSet_Ioc
  have h2_int : ∀ k ∈ Finset.range Kmax,
      IntegrableOn (fun θ ↦ Real.exp (-1 - (k : ℝ)) *
        logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))))
        (Set.Ioo (1 : ℝ) 2) volume := fun k _ ↦
    (integrableOn_Ioo_one_two_logBandMass ha0 ha1 hT hf hf1 measurableSet_Ioc).const_mul _
  have hNear_bd : (∫ θ in Set.Ioo (1 : ℝ) 2, ∑ k ∈ Finset.range 12,
      logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1))) ≤
      2304 / ℓ := by
    rw [integral_finsetSum _ h1_int]
    calc ∑ k ∈ Finset.range 12,
          ∫ θ in Set.Ioo (1 : ℝ) 2,
            logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1))
        ≤ ∑ _k ∈ Finset.range 12, (192 / ℓ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have hgt2 : 2 < ℓ - 10 + (k : ℝ) := by linarith
          have hlow : ℓ / 2 ≤ ℓ - 10 + (k : ℝ) := by linarith
          calc (∫ θ in Set.Ioo (1 : ℝ) 2,
                logBandMass (T - θ) f (Set.Ioc (ℓ - 10 + (k : ℝ)) (ℓ - 10 + (k : ℝ) + 1)))
              ≤ 32 * Real.exp 1 / (ℓ - 10 + (k : ℝ)) :=
                integral_Ioo_one_two_logBandMass_le ha0 ha1 hT hf hf1 hgt2
            _ ≤ 32 * 3 / (ℓ / 2) := div_le_div₀ (by positivity) (by linarith) (by linarith) hlow
            _ = 192 / ℓ := by ring
      _ = 2304 / ℓ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hgeom_sum : ∑ k ∈ Finset.range Kmax, Real.exp (-1 - (k : ℝ)) ≤ 1 := by
    have heq : (fun k : ℕ ↦ Real.exp (-1 - (k : ℝ))) =
        fun k ↦ (Real.exp 1)⁻¹ * ((Real.exp 1)⁻¹) ^ k := by
      ext k
      rw [show (-1 - (k : ℝ)) = -1 + (k : ℝ) * (-1) by ring, Real.exp_add, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_neg]
    have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hgeom : Summable (fun k : ℕ ↦ (Real.exp 1)⁻¹ * ((Real.exp 1)⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
        (inv_lt_one_of_one_lt₀ hexp_gt)).mul_left _
    have htsum : (∑' k : ℕ, (Real.exp 1)⁻¹ * ((Real.exp 1)⁻¹) ^ k) ≤ 1 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
        (inv_lt_one_of_one_lt₀ hexp_gt)]
      have h2e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have h1ne : 1 - (Real.exp 1)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hexp_gt).ne'
      rw [show (Real.exp 1)⁻¹ * (1 - (Real.exp 1)⁻¹)⁻¹ = (Real.exp 1 - 1)⁻¹ by
        field_simp [hne, h1ne]]
      exact inv_le_one_of_one_le₀ (by linarith)
    simp_rw [heq]
    exact (hgeom.sum_le_tsum (Finset.range Kmax) fun _ _ ↦ by positivity).trans htsum
  have hHigh_bd : (∫ θ in Set.Ioo (1 : ℝ) 2, ∑ k ∈ Finset.range Kmax,
      Real.exp (-1 - (k : ℝ)) *
        logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ)))) ≤
      96 / ℓ := by
    rw [integral_finsetSum _ h2_int]
    calc ∑ k ∈ Finset.range Kmax,
          ∫ θ in Set.Ioo (1 : ℝ) 2, Real.exp (-1 - (k : ℝ)) *
            logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ)))
        ≤ ∑ k ∈ Finset.range Kmax, Real.exp (-1 - (k : ℝ)) * (96 / ℓ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have hgt2 : 2 < ℓ + 2 + (k : ℝ) := by linarith
          calc (∫ θ in Set.Ioo (1 : ℝ) 2,
                logBandMass (T - θ) f (Set.Ioc (ℓ + 2 + (k : ℝ)) (ℓ + 3 + (k : ℝ))))
              ≤ 32 * Real.exp 1 / (ℓ + 2 + (k : ℝ)) := by
                simpa only [add_assoc, show (2 : ℝ) + ((k : ℝ) + 1) = 3 + (k : ℝ) by ring] using
                  integral_Ioo_one_two_logBandMass_le ha0 ha1 hT hf hf1 hgt2
            _ ≤ 32 * 3 / ℓ := div_le_div₀ (by positivity) (by linarith) hℓ0 (by linarith)
            _ = 96 / ℓ := by ring
      _ = (∑ k ∈ Finset.range Kmax, Real.exp (-1 - (k : ℝ))) * (96 / ℓ) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * (96 / ℓ) := mul_le_mul_of_nonneg_right hgeom_sum (by positivity)
      _ = 96 / ℓ := one_mul _
  simp_rw [inactiveBandMassBound_def]
  rw [integral_add (integrable_finsetSum _ h1_int) (integrable_finsetSum _ h2_int)]
  exact (add_le_add hNear_bd hHigh_bd).trans_eq (by ring)

end BandLayerBounds

end Papers.arxiv_2608_15515
