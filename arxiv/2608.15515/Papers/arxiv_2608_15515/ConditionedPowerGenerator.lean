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

public import Papers.arxiv_2608_15515.ConditionedGeneratorCalculus

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioned Power Generator under Terminal Conditioning (`lem:conditioned-power`)

Formalization of the Doob-transform conditioned Dynkin / predictable generator identity
(`lem:conditioned-power`, Eq. `eq:conditioned-power-generator`) from `arXiv:2608.15515` under
standard Lean axioms:

- `setIntegral_cond_coupledPairProcess_between`: unnormalized conditioned Dynkin identity on the
  terminal fiber $\{V_T = \zeta\}$.
- `condDynkin_coupledPairProcess_between`, `condDynkin_coupledPairProcess`: conditioned Dynkin /
  predictable generator identities under $\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$ for
  fixed-$\bar\delta$ `coupledPairProcess`.
- `condDynkin_powerCoupledPairProcess_between`, `condDynkin_powerCoupledPairProcess`: conditioned
  Dynkin / predictable generator identities under $\mathbb{P}^\zeta$ for the random-exponent
  `powerCoupledPairProcess` driven by $\bar\delta(V_\theta)$.
- `exists_dominatingRate_condDynkin_powerCoupledPairProcess`: joint compatibility witness yielding
  a uniform rate ceiling $M \ge \kappa_a$ on $[0, T]$ together with positivity of
  $\mathbb{P}(V_T = \zeta)$ and the conditioned generator identity across
  $[\theta, T_{\mathrm{o}}]$.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 4.2 and 7.2, Lemma `lem:conditioned-power`,
  Eq. `eq:conditioned-power-generator`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section ConditionedPowerGenerator

private lemma integrable_comp_finite_cpg {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite α
  exact Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hX).aestronglyMeasurable
    (∑ x : α, |g x|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ (X ω)))

private lemma continuous_sum_univ_cpg {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Unnormalized conditioned Dynkin identity on `{ω | V_T = ζ}` for `coupledPairProcess`. -/
theorem setIntegral_cond_coupledPairProcess_between {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc 0 T, ∀ i x, revJumpRate T t f i x ≤ M)
    (ℓ : ℝ) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1)
    (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    (zeta : Fin n → Bool)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ) (hτ_bounds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ To)
    (hτ₁_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₁ ω ≤ u})
    (hτ₂_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₂ ω ≤ u})
    (w : CubePoissonSpace n → ℝ)
    (hw_adapt : ∀ u ∈ Set.Icc θ To,
      @Measurable (CubePoissonSpace n) ℝ (revFiltration n M u) _
        (fun ω ↦ if τ₁ ω ≤ u then w ω else 0))
    (hw_bdd : ∃ C_w, ∀ ω, |w ω| ≤ C_w)
    (h h' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh : ∀ y, ∀ t ∈ Set.Icc θ To, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y, ContinuousOn (fun t ↦ h' t y) (Set.Icc θ To)) :
    ∫ ω in {ω | reverseProcess T M f T ω = zeta},
        w ω * (h (τ₂ ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τ₂ ω) ω) -
          h (τ₁ ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τ₁ ω) ω))
        ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc θ To, ∫ ω in {ω | reverseProcess T M f T ω = zeta},
        (if τ₁ ω < t ∧ t ≤ τ₂ ω then
          w ω * (h' t (coupledPairProcessPre T M f θ To ℓ δbar xθ t ω) +
            condJointGen T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
              (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
              (coupledProcessPre T M f θ To ℓ δbar xθ t ω)) else 0)
        ∂(cubePoissonMeasure μ₀ T M) := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let Eζ : Set (CubePoissonSpace n) := {ω | reverseProcess T M f T ω = zeta}
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hk1 := one_lt_kappa ha0 ha1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  let Z := coupledPairProcess T M f θ To ℓ δbar xθ
  let Z_lt := coupledPairProcessPre T M f θ To ℓ δbar xθ
  let V := reverseProcess T M f
  let V_lt := reverseProcessPre T M f
  let W_lt := coupledProcessPre T M f θ To ℓ δbar xθ
  have hτ₁_bds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ To := fun ω ↦ ⟨(hτ_bounds ω).1, (hτ_bounds ω).2.1.trans
    (hτ_bounds ω).2.2⟩
  have hτ₂_bds : ∀ ω, θ ≤ τ₂ ω ∧ τ₂ ω ≤ To := fun ω ↦ ⟨(hτ_bounds ω).1.trans (hτ_bounds ω).2.1,
    (hτ_bounds ω).2.2⟩
  have hτ₁_meas : Measurable τ₁ :=
    (measurable_of_stoppingTime τ₁ hτ₁_bds hτ₁_stop).mono (revSigma_le n M To) le_rfl
  have hτ₂_meas : Measurable τ₂ :=
    (measurable_of_stoppingTime τ₂ hτ₂_bds hτ₂_stop).mono (revSigma_le n M To) le_rfl
  have hw_meas : Measurable w := by
    have hw_To : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M To) _ w := by
      convert hw_adapt To ⟨hθTo, le_rfl⟩ using 1
      ext ω; simp [(hτ₁_bds ω).2]
    exact hw_To.mono (revSigma_le n M To) le_rfl
  have hZ_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦ Z p.1 p.2) :=
    measurable_coupledPairProcess T M f hθTo ℓ δbar xθ hxθ_meas
  have hZ_lt_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦ Z_lt p.1 p.2) :=
    measurable_coupledPairProcessPre T M f hθTo ℓ δbar xθ hxθ_meas
  have hh_cont : ∀ y, ContinuousOn (fun s ↦ h s y) (Set.Icc θ To) :=
    fun y ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
      fun ⟨s, hs⟩ ↦ (hh y s hs).continuousAt.comp_of_eq continuousAt_subtype_val rfl)
  obtain ⟨C_h, hC_h⟩ := exists_bound_clamp_Icc θ To h hh_cont
  obtain ⟨C_w, hC_w⟩ := hw_bdd
  have hC_w0 : 0 ≤ C_w := (abs_nonneg _).trans (hC_w default)
  have hC_h0 : 0 ≤ C_h := (abs_nonneg _).trans (hC_h θ default)
  have hVT_meas : Measurable (V T) :=
    (measurable_reverseProcess_revFiltration T M f T).mono (revSigma_le n M T) le_rfl
  have hEζ_m : MeasurableSet Eζ := hVT_meas (measurableSet_singleton zeta)
  have hτ₁_stopT : ∀ u ∈ Set.Icc θ T, MeasurableSet[revFiltration n M u] {ω | τ₁ ω ≤ u} :=
    fun u hu ↦ by
      by_cases huTo : u ≤ To
      · exact hτ₁_stop u ⟨hu.1, huTo⟩
      · have huniv : {ω | τ₁ ω ≤ u} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun ω ↦ (hτ₁_bds ω).2.trans (not_le.mp huTo).le
        rw [huniv]; exact MeasurableSet.univ
  have hτ₂_stopT : ∀ u ∈ Set.Icc θ T, MeasurableSet[revFiltration n M u] {ω | τ₂ ω ≤ u} :=
    fun u hu ↦ by
      by_cases huTo : u ≤ To
      · exact hτ₂_stop u ⟨hu.1, huTo⟩
      · have huniv : {ω | τ₂ ω ≤ u} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun ω ↦ (hτ₂_bds ω).2.trans (not_le.mp huTo).le
        rw [huniv]; exact MeasurableSet.univ
  have hMr_θT : ∀ t ∈ Set.Icc θ T, ∀ i x, revJumpRate T t f i x ≤ M :=
    fun t ht i x ↦ hM_rate t ⟨hθ0.trans ht.1, ht.2⟩ i x
  let Y₂ : CubePoissonSpace n → ℝ := fun ω ↦ w ω * h (τ₂ ω) (Z (τ₂ ω) ω)
  let Y₁ : CubePoissonSpace n → ℝ := fun ω ↦ w ω * h (τ₁ ω) (Z (τ₁ ω) ω)
  have hY₂_meas : Measurable Y₂ :=
    hw_meas.mul (measurable_stopped_eval τ₂ hτ₂_meas hτ₂_bds Z hZ_meas h hh_cont)
  have hY₁_meas : Measurable Y₁ :=
    hw_meas.mul (measurable_stopped_eval τ₁ hτ₁_meas hτ₁_bds Z hZ_meas h hh_cont)
  have hY₂_bdd : ∀ ω, |Y₂ ω| ≤ C_w * C_h := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hC_w ω) (by simpa [hτ₂_bds ω] using hC_h (τ₂ ω) (Z (τ₂ ω) ω))
      (abs_nonneg _) hC_w0
  have hY₁_bdd : ∀ ω, |Y₁ ω| ≤ C_w * C_h := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hC_w ω) (by simpa [hτ₁_bds ω] using hC_h (τ₁ ω) (Z (τ₁ ω) ω))
      (abs_nonneg _) hC_w0
  have hOS₂ := optionalStopping_terminalLikelihood μ₀ hθ0 hMpos hf hMr_θT zeta τ₂
    (fun ω ↦ ⟨(hτ₂_bds ω).1, (hτ₂_bds ω).2.trans hToT.le⟩) hτ₂_stopT Y₂ hY₂_meas
    ⟨C_w * C_h, hY₂_bdd⟩ (fun i s z ω hs _ hτs ↦ by
      have hτ₂_eq := stoppingTime_eq_of_insertPt_of_lt τ₂ hτ₂_bds hτ₂_stop i z ω hτs
      have hτ₁s : τ₁ ω < s := (hτ_bounds ω).2.1.trans_lt hτs
      have hw_eq := weight_eq_of_insertPt_of_lt hθTo τ₁ hτ₁_bds hτ₁_stop w hw_adapt i z ω hτ₁s
      have hZ_eq := coupledPairProcess_eq_of_insertPt_of_lt T M f hθTo ℓ δbar xθ hxθ_meas
        (hτ₂_bds ω).1 hτs (hτ₂_bds ω).2 i z ω
      dsimp only [Y₂, Z]; rw [hw_eq, hτ₂_eq, hZ_eq])
  have hOS₁ := optionalStopping_terminalLikelihood μ₀ hθ0 hMpos hf hMr_θT zeta τ₁
    (fun ω ↦ ⟨(hτ₁_bds ω).1, (hτ₁_bds ω).2.trans hToT.le⟩) hτ₁_stopT Y₁ hY₁_meas
    ⟨C_w * C_h, hY₁_bdd⟩ (fun i s z ω hs _ hτs ↦ by
      have hτ₁_eq := stoppingTime_eq_of_insertPt_of_lt τ₁ hτ₁_bds hτ₁_stop i z ω hτs
      have hw_eq := weight_eq_of_insertPt_of_lt hθTo τ₁ hτ₁_bds hτ₁_stop w hw_adapt i z ω hτs
      have hZ_eq := coupledPairProcess_eq_of_insertPt_of_lt T M f hθTo ℓ δbar xθ hxθ_meas
        (hτ₁_bds ω).1 hτs (hτ₁_bds ω).2 i z ω
      dsimp only [Y₁, Z]; rw [hw_eq, hτ₁_eq, hZ_eq])
  have hY₂_int : Integrable Y₂ μ :=
    Integrable.of_bound hY₂_meas.aestronglyMeasurable (C_w * C_h) (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hY₂_bdd ω)
  have hY₁_int : Integrable Y₁ μ :=
    Integrable.of_bound hY₁_meas.aestronglyMeasurable (C_w * C_h) (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hY₁_bdd ω)
  let htilde : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun s p ↦ terminalLikelihood T s f zeta p.1 * h s p
  let htilde' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ := fun s p ↦
    -(revGen T s f (terminalLikelihood T s f zeta) p.1) * h s p +
      terminalLikelihood T s f zeta p.1 * h' s p
  have hht_deriv : ∀ p, ∀ t ∈ Set.Icc θ To, HasDerivAt (fun s ↦ htilde s p) (htilde' t p) t :=
    fun ⟨u, v⟩ t ht ↦
      (hasDerivAt_terminalLikelihood_add_revGen hf (ht.2.trans hToT.le) zeta u).mul (hh (u, v) t ht)
  have hht'_cont : ∀ p, ContinuousOn (fun t ↦ htilde' t p) (Set.Icc θ To) := fun ⟨u, v⟩ ↦ by
    refine ContinuousOn.add (ContinuousOn.mul (ContinuousOn.neg ?_) (hh_cont (u, v)))
      (ContinuousOn.mul ?_ (hh'_cont (u, v)))
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      simp only [revGen_def]
      have hcont_H : ∀ x, Continuous (fun s : Set.Icc θ To ↦ terminalLikelihood T s.1 f zeta x) :=
        fun x ↦ continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
          (hasDerivAt_terminalLikelihood_add_revGen hf (hs.2.trans hToT.le) zeta
            x).continuousAt.comp_of_eq continuousAt_subtype_val rfl
      exact continuous_const.mul (continuous_sum_univ_cpg Finset.univ _ fun i _ ↦
        (continuous_edgeRatio_subtype hToT.le hf i u).mul
          ((hcont_H (flipCoord u i)).sub (hcont_H u)))
    · refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr ?_)
      rintro ⟨s, hs⟩
      exact (hasDerivAt_terminalLikelihood_add_revGen hf (hs.2.trans hToT.le) zeta
        u).continuousAt.comp_of_eq continuousAt_subtype_val rfl
  have hdyn := dynkin_coupledPairProcess μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hδ0 hδ1 xθ hxθ_meas
    τ₁ τ₂ hτ_bounds hτ₁_meas hτ₂_meas
    (fun i s z ω _ _ ↦ ⟨stoppingTime_past_iff τ₁ hτ₁_bds hτ₁_stop i z ω,
      stoppingTime_past_iff τ₂ hτ₂_bds hτ₂_stop i z ω⟩)
    w hw_meas ⟨C_w, hC_w⟩ (fun i s z ω _ _ hτ₁s _ ↦
      weight_eq_of_insertPt_of_lt hθTo τ₁ hτ₁_bds hτ₁_stop w hw_adapt i z ω hτ₁s)
    htilde htilde' hht_deriv hht'_cont
  have hH_le_one : ∀ t ≤ T, ∀ x : Fin n → Bool, |terminalLikelihood T t f zeta x| ≤ 1 := by
    intro t ht x
    have hnn := terminalLikelihood_nonneg (fun z ↦ (hf z).le) ht
      (heatFlow_pos hf (sub_nonneg.mpr ht) x) zeta
    rw [abs_of_nonneg hnn, ← sum_terminalLikelihood_eq_one hf ht x]
    exact Finset.single_le_sum (fun ζ _ ↦ terminalLikelihood_nonneg (fun z ↦ (hf z).le) ht
      (heatFlow_pos hf (sub_nonneg.mpr ht) x) ζ) (Finset.mem_univ zeta)
  have hY₂_H_int : Integrable
      (fun ω ↦ Y₂ ω * terminalLikelihood T (τ₂ ω) f zeta (V (τ₂ ω) ω)) μ :=
    (hY₂_int.bdd_mul (measurable_stopped_eval τ₂ hτ₂_meas hτ₂_bds V
      (measurable_reverseProcess T M f) (fun s x ↦ terminalLikelihood T s f zeta x)
      (fun x ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
        fun ⟨s, hs⟩ ↦ (hasDerivAt_terminalLikelihood_add_revGen hf (hs.2.trans hToT.le) zeta
          x).continuousAt.comp_of_eq continuousAt_subtype_val rfl))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using hH_le_one (τ₂ ω) ((hτ₂_bds ω).2.trans hToT.le) _)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hY₁_H_int : Integrable
      (fun ω ↦ Y₁ ω * terminalLikelihood T (τ₁ ω) f zeta (V (τ₁ ω) ω)) μ :=
    (hY₁_int.bdd_mul (measurable_stopped_eval τ₁ hτ₁_meas hτ₁_bds V
      (measurable_reverseProcess T M f) (fun s x ↦ terminalLikelihood T s f zeta x)
      (fun x ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
        fun ⟨s, hs⟩ ↦ (hasDerivAt_terminalLikelihood_add_revGen hf (hs.2.trans hToT.le) zeta
          x).continuousAt.comp_of_eq continuousAt_subtype_val rfl))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using hH_le_one (τ₁ ω) ((hτ₁_bds ω).2.trans hToT.le) _)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hLHS_eq : (∫ ω in Eζ, w ω * (h (τ₂ ω) (Z (τ₂ ω) ω) - h (τ₁ ω) (Z (τ₁ ω) ω)) ∂μ) =
      ∫ ω, w ω * (htilde (τ₂ ω) (Z (τ₂ ω) ω) - htilde (τ₁ ω) (Z (τ₁ ω) ω)) ∂μ := by
    have hsub : (∫ ω in Eζ, w ω * (h (τ₂ ω) (Z (τ₂ ω) ω) - h (τ₁ ω) (Z (τ₁ ω) ω)) ∂μ) =
        (∫ ω in Eζ, Y₂ ω ∂μ) - ∫ ω in Eζ, Y₁ ω ∂μ := by
      rw [← integral_sub hY₂_int.integrableOn hY₁_int.integrableOn]
      refine setIntegral_congr_fun hEζ_m fun ω _ ↦ ?_; dsimp only [Y₂, Y₁]; ring
    rw [hsub, hOS₂, hOS₁, ← integral_sub hY₂_H_int hY₁_H_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Y₂, Y₁, htilde]
    rw [coupledPairProcess_fst T M f (hτ₂_bds ω).1, coupledPairProcess_fst T M f (hτ₁_bds ω).1]
    ring
  rw [hLHS_eq, hdyn]
  let G_lt : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦
    if τ₁ ω < t ∧ t ≤ τ₂ ω then
      w ω * (h' t (Z_lt t ω) +
        condJointGen T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
          (fun u v ↦ h t (u, v)) (V_lt t ω) (W_lt t ω)) else 0
  let G_le : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦
    if τ₁ ω < t ∧ t ≤ τ₂ ω then
      w ω * (h' t (Z t ω) +
        condJointGen T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
          (fun u v ↦ h t (u, v)) (V t ω) (coupledProcess T M f θ To ℓ δbar xθ t ω)) else 0
  have hstep1 : (∫ t in Set.Ioc θ To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
        w ω * (htilde' t (Z_lt t ω) +
          jointGen T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω))
            (fun u v ↦ htilde t (u, v)) (V_lt t ω) (W_lt t ω)) else 0) ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω,
        terminalLikelihood T t f zeta (V_lt t ω) * G_lt t ω ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hcond : τ₁ ω < t ∧ t ≤ τ₂ ω
    · simp only [hcond, and_self, ↓reduceIte, G_lt]
      have hfst : (Z_lt t ω).1 = V_lt t ω := coupledPairProcessPre_fst T M f ht.1 To ℓ δbar xθ ω
      have hZ_lt_eq : Z_lt t ω = (V_lt t ω, W_lt t ω) := Prod.ext hfst rfl
      have hjoin := jointGen_terminalLikelihood_mul hf (ht.2.trans_lt hToT) δbar
        (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta (fun u v ↦ h t (u, v))
        (V_lt t ω) (W_lt t ω)
      dsimp only [htilde, htilde'] at hjoin ⊢
      rw [hfst, hZ_lt_eq]
      linear_combination w ω * hjoin
    · simp [hcond, G_lt]
  rw [hstep1]
  let ν : Measure ℝ := volume.restrict (Set.Ioc θ To)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hV_meas := measurable_reverseProcess T M f
  have hV_lt_meas := measurable_reverseProcessPre T M f
  obtain ⟨Ch', hCh'⟩ := exists_bound_clamp_Icc θ To h' hh'_cont
  have hCh'0 : 0 ≤ Ch' := (abs_nonneg _).trans (hCh' θ default)
  obtain ⟨Ccg, hCcg0, hCcg⟩ := exists_bound_clamp_condJointGen ha0 ha1 hT hf hδ0 hδ1 zeta h hh_cont
  let CG : ℝ := C_w * (Ch' + Ccg)
  have hCG0 : 0 ≤ CG := mul_nonneg hC_w0 (add_nonneg hCh'0 hCcg0)
  have hm_G_lt : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then G_lt p.1 p.2 else 0) :=
    measurable_clamp_condDynkin_rhs T M θ To ℓ δbar f zeta τ₁ τ₂ hτ₁_meas hτ₂_meas w hw_meas
      h h' hh_cont hh'_cont (fun p ↦ Z_lt p.1 p.2) (fun p ↦ V_lt p.1 p.2) hZ_lt_meas hV_lt_meas
  have hm_G_le : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then G_le p.1 p.2 else 0) :=
    measurable_clamp_condDynkin_rhs T M θ To ℓ δbar f zeta τ₁ τ₂ hτ₁_meas hτ₂_meas w hw_meas
      h h' hh_cont hh'_cont (fun p ↦ Z p.1 p.2) (fun p ↦ V p.1 p.2) hZ_meas hV_meas
  have hG_lt_bd : ∀ t ω, |if t ∈ Set.Icc θ To then G_lt t ω else 0| ≤ CG := fun t ω ↦ by
    dsimp only [G_lt]; split_ifs with ht hc
    · rw [abs_mul]
      exact mul_le_mul (hC_w ω) ((abs_add_le _ _).trans (add_le_add
        (by simpa [ht] using hCh' t (Z_lt t ω)) (hCcg t ht _ _ _))) (abs_nonneg _) hC_w0
    · simpa using hCG0
    · simpa using hCG0
  have hG_le_bd : ∀ t ω, |if t ∈ Set.Icc θ To then G_le t ω else 0| ≤ CG := fun t ω ↦ by
    dsimp only [G_le]; split_ifs with ht hc
    · rw [abs_mul]
      exact mul_le_mul (hC_w ω) ((abs_add_le _ _).trans (add_le_add
        (by simpa [ht] using hCh' t (Z t ω)) (hCcg t ht _ _ _))) (abs_nonneg _) hC_w0
    · simpa using hCG0
    · simpa using hCG0
  have h_pair_H : ∀ (Vp : ℝ × CubePoissonSpace n → Fin n → Bool), Measurable Vp →
      Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then terminalLikelihood T p.1 f zeta (Vp p) else 0) := fun Vp hVp ↦ by
    have hH_cont_To : ∀ x, ContinuousOn (fun s ↦ terminalLikelihood T s f zeta x) (Set.Icc θ To) :=
      fun x ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
        fun ⟨s, hs⟩ ↦ (hasDerivAt_terminalLikelihood_add_revGen hf (hs.2.trans hToT.le) zeta
          x).continuousAt.comp_of_eq continuousAt_subtype_val rfl)
    rw [show (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then terminalLikelihood T p.1 f zeta (Vp p) else 0) = fun p ↦
        ∑ x : Fin n → Bool, if Vp p = x then
          (if p.1 ∈ Set.Icc θ To then terminalLikelihood T p.1 f zeta x else 0) else 0 from
      funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
      (measurableSet_eq_fun hVp measurable_const)
      ((measurable_clamp_Icc θ To (fun s x ↦ terminalLikelihood T s f zeta x) hH_cont_To).comp
        (measurable_fst.prodMk measurable_const)) measurable_const
  let F_lt : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦
    if t ∈ Set.Icc θ To then terminalLikelihood T t f zeta (V_lt t ω) * G_lt t ω else 0
  let F_le : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦
    if t ∈ Set.Icc θ To then terminalLikelihood T t f zeta (V t ω) * G_le t ω else 0
  have hF_lt_eq : (fun p : ℝ × CubePoissonSpace n ↦ F_lt p.1 p.2) =
      (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then terminalLikelihood T p.1 f zeta (V_lt p.1 p.2) else 0) *
      (fun p : ℝ × CubePoissonSpace n ↦ if p.1 ∈ Set.Icc θ To then G_lt p.1 p.2 else 0) := by
    ext p; by_cases hp : p.1 ∈ Set.Icc θ To <;>
      simp only [F_lt, Pi.mul_apply, hp, ↓reduceIte, mul_zero]
  have hF_le_eq : (fun p : ℝ × CubePoissonSpace n ↦ F_le p.1 p.2) =
      (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then terminalLikelihood T p.1 f zeta (V p.1 p.2) else 0) *
      (fun p : ℝ × CubePoissonSpace n ↦ if p.1 ∈ Set.Icc θ To then G_le p.1 p.2 else 0) := by
    ext p; by_cases hp : p.1 ∈ Set.Icc θ To <;>
      simp only [F_le, Pi.mul_apply, hp, ↓reduceIte, mul_zero]
  have hF_lt_int : Integrable (fun p : ℝ × CubePoissonSpace n ↦ F_lt p.1 p.2) (ν.prod μ) := by
    refine Integrable.of_bound
      ((hF_lt_eq ▸ (h_pair_H _ hV_lt_meas).mul hm_G_lt).aestronglyMeasurable) CG
      (ae_of_all _ fun ⟨t, ω⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [F_lt]
    split_ifs with ht
    · rw [abs_mul]
      simpa using mul_le_mul (hH_le_one t (ht.2.trans hToT.le) _)
        (by simpa [ht] using hG_lt_bd t ω) (abs_nonneg _) zero_le_one
    · simpa using hCG0
  have hF_le_int : Integrable (fun p : ℝ × CubePoissonSpace n ↦ F_le p.1 p.2) (ν.prod μ) := by
    refine Integrable.of_bound
      ((hF_le_eq ▸ (h_pair_H _ hV_meas).mul hm_G_le).aestronglyMeasurable) CG
      (ae_of_all _ fun ⟨t, ω⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [F_le]
    split_ifs with ht
    · rw [abs_mul]
      simpa using mul_le_mul (hH_le_one t (ht.2.trans hToT.le) _)
        (by simpa [ht] using hG_le_bd t ω) (abs_nonneg _) zero_le_one
    · simpa using hCG0
  have hswap_F : (∫ t in Set.Ioc θ To, ∫ ω, terminalLikelihood T t f zeta (V_lt t ω) *
        G_lt t ω ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω, terminalLikelihood T t f zeta (V t ω) * G_le t ω ∂μ := by
    have h1 : (∫ t in Set.Ioc θ To, ∫ ω, terminalLikelihood T t f zeta (V_lt t ω) *
          G_lt t ω ∂μ) = ∫ t, ∫ ω, F_lt t ω ∂μ ∂ν :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simp only [F_lt, Set.Ioc_subset_Icc_self ht, ↓reduceIte]
    have h2 : (∫ t in Set.Ioc θ To, ∫ ω, terminalLikelihood T t f zeta (V t ω) *
          G_le t ω ∂μ) = ∫ t, ∫ ω, F_le t ω ∂μ ∂ν :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simp only [F_le, Set.Ioc_subset_Icc_self ht, ↓reduceIte]
    rw [h1, h2, integral_integral_swap (f := F_lt) hF_lt_int,
      integral_integral_swap (f := F_le) hF_le_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (reverseProcessPre_eq_ae_time T M f ω),
      ae_restrict_of_ae (coupledPairProcessPre_eq_ae_time T M f θ To ℓ δbar xθ ω)]
      with t hVt hZt
    dsimp only [F_lt, F_le, G_lt, G_le, V_lt, V, Z_lt, Z, W_lt]
    have hW_eq : coupledProcessPre T M f θ To ℓ δbar xθ t ω =
        coupledProcess T M f θ To ℓ δbar xθ t ω := congrArg Prod.snd hZt
    rw [hVt, hZt, hW_eq]
  have hcond_swap : (∫ t in Set.Ioc θ To, ∫ ω, terminalLikelihood T t f zeta (V t ω) *
        G_le t ω ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω in Eζ, G_le t ω ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htIcc := Set.Ioc_subset_Icc_self ht
    have hG_le_meas_t : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _ (G_le t) := by
      let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
      have hw_t := measurable_indicator_lt_le_of_adapt ht τ₁ τ₂ hτ₂_stop w hw_adapt
      have hZ_t := measurable_coupledPairProcess_revFiltration T M f ht.1.le ht.2 ℓ δbar xθ hxθ_meas
      have hV_t := measurable_reverseProcess_revFiltration T M f t
      have hτ_t := measurableSet_le_revStoppingTime_revFiltration T M f ht.1.le ht.2 ℓ
      let Φ : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) × Bool → ℝ := fun q ↦
        h' t q.1 + condJointGen T t f δbar q.2.2 zeta (fun u v ↦ h t (u, v)) q.2.1 q.1.2
      have hΦ_m : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _ (fun ω ↦
          Φ (Z t ω, V t ω, decide (t ≤ revStoppingTime T M f θ To ℓ ω))) := by
        refine (Measurable.of_discrete (f := Φ)).comp (hZ_t.prodMk (hV_t.prodMk ?_))
        rw [show (fun ω ↦ decide (t ≤ revStoppingTime T M f θ To ℓ ω)) =
            fun ω ↦ if t ≤ revStoppingTime T M f θ To ℓ ω then true else false from
          funext fun ω ↦ by by_cases hω : t ≤ revStoppingTime T M f θ To ℓ ω <;> simp [hω]]
        exact Measurable.ite hτ_t measurable_const measurable_const
      have hEq : G_le t = fun ω ↦ (if τ₁ ω < t ∧ t ≤ τ₂ ω then w ω else 0) *
          Φ (Z t ω, V t ω, decide (t ≤ revStoppingTime T M f θ To ℓ ω)) := by
        ext ω; dsimp only [G_le, Φ]
        by_cases hc : τ₁ ω < t ∧ t ≤ τ₂ ω
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
        · simp [hc]
      rw [hEq]; exact hw_t.mul hΦ_m
    have hce := condExp_terminalState_eq_terminalLikelihood μ₀ (hθ0.trans ht.1.le)
      (ht.2.trans hToT.le) hMpos hf
      (fun s hs ↦ hM_rate s ⟨(hθ0.trans ht.1.le).trans hs.1, hs.2⟩) zeta
    have hInd_int : Integrable (fun ω ↦ if V T ω = zeta then (1 : ℝ) else 0) μ :=
      integrable_comp_finite_cpg μ hVT_meas (fun x ↦ if x = zeta then (1 : ℝ) else 0)
    have hG_t_meas : Measurable (G_le t) := hG_le_meas_t.mono (revSigma_le n M t) le_rfl
    have hG_t_int : Integrable (G_le t) μ :=
      Integrable.of_bound hG_t_meas.aestronglyMeasurable CG (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs, htIcc] using hG_le_bd t ω)
    have hprod_int : Integrable (fun ω ↦ G_le t ω * if V T ω = zeta then (1 : ℝ) else 0) μ :=
      (hG_t_int.bdd_mul (c := (1 : ℝ))
        ((Measurable.of_discrete (f := fun x ↦ if x = zeta then (1 : ℝ) else 0)).comp
          hVT_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply]
          by_cases hω : V T ω = zeta <;> simp [hω])).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hce_mul := condExp_mul_of_stronglyMeasurable_left
      (m := revFiltration n M t) hG_le_meas_t.stronglyMeasurable hprod_int hInd_int
    have h_eq1 : (∫ ω, terminalLikelihood T t f zeta (V t ω) * G_le t ω ∂μ) =
        ∫ ω, G_le t ω * (if V T ω = zeta then (1 : ℝ) else 0) ∂μ := by
      calc (∫ ω, terminalLikelihood T t f zeta (V t ω) * G_le t ω ∂μ)
          = ∫ ω, G_le t ω * (μ[fun ω' ↦ if V T ω' = zeta then (1 : ℝ) else 0 |
              revFiltration n M t] ω) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hce] with ω hω
            rw [mul_comm, ← hω]
        _ = ∫ ω, μ[fun ω' ↦ G_le t ω' * if V T ω' = zeta then (1 : ℝ) else 0 |
              revFiltration n M t] ω ∂μ := (integral_congr_ae hce_mul).symm
        _ = ∫ ω, G_le t ω * if V T ω = zeta then (1 : ℝ) else 0 ∂μ :=
            integral_condExp (revSigma_le n M t)
    rw [h_eq1, ← integral_indicator hEζ_m]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : reverseProcess T M f T ω = zeta <;> simp [Eζ, V, hω]
  let μE : Measure (CubePoissonSpace n) := μ.restrict Eζ
  let R_lt : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦ if t ∈ Set.Icc θ To then G_lt t ω else 0
  let R_le : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦ if t ∈ Set.Icc θ To then G_le t ω else 0
  have hR_le_int : Integrable (fun p : ℝ × CubePoissonSpace n ↦ R_le p.1 p.2) (ν.prod μE) :=
    Integrable.of_bound hm_G_le.aestronglyMeasurable CG
      (ae_of_all _ fun ⟨t, ω⟩ ↦ by simpa [R_le, Real.norm_eq_abs] using hG_le_bd t ω)
  have hR_lt_int : Integrable (fun p : ℝ × CubePoissonSpace n ↦ R_lt p.1 p.2) (ν.prod μE) :=
    Integrable.of_bound hm_G_lt.aestronglyMeasurable CG
      (ae_of_all _ fun ⟨t, ω⟩ ↦ by simpa [R_lt, Real.norm_eq_abs] using hG_lt_bd t ω)
  have hswap_R : (∫ t in Set.Ioc θ To, ∫ ω in Eζ, G_le t ω ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω in Eζ, G_lt t ω ∂μ := by
    have h1 : (∫ t in Set.Ioc θ To, ∫ ω in Eζ, G_le t ω ∂μ) = ∫ t, ∫ ω, R_le t ω ∂μE ∂ν :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simp only [R_le, Set.Ioc_subset_Icc_self ht, ↓reduceIte, μE]
    have h2 : (∫ t in Set.Ioc θ To, ∫ ω in Eζ, G_lt t ω ∂μ) = ∫ t, ∫ ω, R_lt t ω ∂μE ∂ν :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simp only [R_lt, Set.Ioc_subset_Icc_self ht, ↓reduceIte, μE]
    rw [h1, h2, integral_integral_swap (f := R_le) hR_le_int,
      integral_integral_swap (f := R_lt) hR_lt_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (coupledPairProcessPre_eq_ae_time T M f θ To ℓ δbar xθ ω),
      ae_restrict_of_ae (reverseProcessPre_eq_ae_time T M f ω)] with t hZt hVt
    dsimp only [R_le, R_lt, G_le, G_lt, Z_lt, Z, V_lt, V, W_lt]
    have hW_eq : coupledProcessPre T M f θ To ℓ δbar xθ t ω =
        coupledProcess T M f θ To ℓ δbar xθ t ω := congrArg Prod.snd hZt
    rw [hZt, hVt, hW_eq]
  exact hswap_F.trans (hcond_swap.trans hswap_R)

/-- **Lemma `lem:conditioned-power` (`eq:conditioned-power-generator`)**:
Stopped Dynkin / predictable generator identity under the conditioned probability measure
$\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$ for `coupledPairProcess`. -/
theorem condDynkin_coupledPairProcess_between {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc 0 T, ∀ i x, revJumpRate T t f i x ≤ M)
    (ℓ : ℝ) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1)
    (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    (zeta : Fin n → Bool)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ) (hτ_bounds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ To)
    (hτ₁_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₁ ω ≤ u})
    (hτ₂_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₂ ω ≤ u})
    (w : CubePoissonSpace n → ℝ)
    (hw_adapt : ∀ u ∈ Set.Icc θ To,
      @Measurable (CubePoissonSpace n) ℝ (revFiltration n M u) _
        (fun ω ↦ if τ₁ ω ≤ u then w ω else 0))
    (hw_bdd : ∃ C_w, ∀ ω, |w ω| ≤ C_w)
    (h h' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh : ∀ y, ∀ t ∈ Set.Icc θ To, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y, ContinuousOn (fun t ↦ h' t y) (Set.Icc θ To)) :
    ∫ ω, w ω * (h (τ₂ ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τ₂ ω) ω) -
        h (τ₁ ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τ₁ ω) ω))
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) =
      ∫ t in Set.Ioc θ To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
        w ω * (h' t (coupledPairProcessPre T M f θ To ℓ δbar xθ t ω) +
          condJointGen T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
            (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
            (coupledProcessPre T M f θ To ℓ δbar xθ t ω)) else 0)
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) := by
  let μ := cubePoissonMeasure μ₀ T M
  let Eζ : Set (CubePoissonSpace n) := {ω | reverseProcess T M f T ω = zeta}
  rw [integral_cond_eq μ Eζ, setIntegral_cond_coupledPairProcess_between μ₀ ha0 ha1 hT hθ0 hθTo
    hM hf hM_rate ℓ hδ0 hδ1 xθ hxθ_meas zeta τ₁ τ₂ hτ_bounds hτ₁_stop hτ₂_stop w hw_adapt
    hw_bdd h h' hh hh'_cont]
  simp_rw [integral_cond_eq (cubePoissonMeasure μ₀ T M)
    {ω | reverseProcess T M f T ω = zeta}]
  rw [integral_const_mul]

/-- **Lemma `lem:conditioned-power` (`eq:conditioned-power-generator`)** on deterministic
intervals $[s, t] \subseteq [\theta, T_{\mathrm{o}}]$: for $A \in \mathcal{F}_s$ and
$h : \{0, 1\}^n \times \{0, 1\}^n \to \mathbb{R}$,
$\mathbb{E}^\zeta[\mathbf{1}_A (h(V_t, W_t) - h(V_s, W_s))] = \int_s^t \mathbb{E}^\zeta[
\mathbf{1}_A (\mathcal{L}_r^{0, \zeta} + \mathbf{1}_{\{r \le \tau\}} \mathcal{B}_r^\zeta)
h(V_{r-}, W_{r-})] \, \mathrm{d}r$. -/
theorem condDynkin_coupledPairProcess {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ s t : ℝ} (hθ0 : 0 ≤ θ) (hθs : θ ≤ s) (hst : s ≤ t)
    (htTo : t ≤ To) (hM : kappa a ≤ M) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ r ∈ Set.Icc 0 T, ∀ i x, revJumpRate T r f i x ≤ M) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    (zeta : Fin n → Bool) {A : Set (CubePoissonSpace n)}
    (hA : MeasurableSet[revFiltration n M s] A) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    ∫ ω in A, (h (reverseProcess T M f t ω) (coupledProcess T M f θ To ℓ δbar xθ t ω) -
        h (reverseProcess T M f s ω) (coupledProcess T M f θ To ℓ δbar xθ s ω))
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) =
      ∫ r in Set.Ioc s t, ∫ ω in A,
        condJointGen T r f δbar (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta h
          (reverseProcessPre T M f r ω) (coupledProcessPre T M f θ To ℓ δbar xθ r ω)
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) := by
  let Pζ := (cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]
  have hAm : MeasurableSet A := revSigma_le n M s A hA
  have hdyn := condDynkin_coupledPairProcess_between μ₀ ha0 ha1 hT hθ0 (hθs.trans (hst.trans htTo))
    hM hf hM_rate ℓ hδ0 hδ1 xθ hxθ_meas zeta (fun _ ↦ s) (fun _ ↦ t)
    (fun _ ↦ ⟨hθs, hst, htTo⟩)
    (fun u _ ↦ by by_cases hsu : s ≤ u <;> simp [hsu])
    (fun u _ ↦ by by_cases htu : t ≤ u <;> simp [htu])
    (A.indicator (fun _ ↦ (1 : ℝ)))
    (fun u _ ↦ by
      let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M u
      by_cases hsu : s ≤ u
      · simp only [hsu, ↓reduceIte]
        exact measurable_const.indicator ((revFiltration n M).mono hsu A hA)
      · simp only [hsu, ↓reduceIte]; exact measurable_const)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
    (fun _ p ↦ h p.1 p.2) (fun _ _ ↦ 0)
    (fun p _ _ ↦ hasDerivAt_const _ _) (fun _ ↦ continuousOn_const)
  have hLHS : (∫ ω in A, (h (reverseProcess T M f t ω) (coupledProcess T M f θ To ℓ δbar xθ t ω) -
        h (reverseProcess T M f s ω) (coupledProcess T M f θ To ℓ δbar xθ s ω)) ∂Pζ) =
      ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω *
        (h (coupledPairProcess T M f θ To ℓ δbar xθ t ω).1
          (coupledPairProcess T M f θ To ℓ δbar xθ t ω).2 -
         h (coupledPairProcess T M f θ To ℓ δbar xθ s ω).1
          (coupledPairProcess T M f θ To ℓ δbar xθ s ω).2) ∂Pζ := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · simp [hω, coupledPairProcess_fst T M f hθs, coupledPairProcess_fst T M f (hθs.trans hst)]
    · simp [hω]
  have hRHS : (∫ r in Set.Ioc s t, ∫ ω in A,
        condJointGen T r f δbar (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta h
          (reverseProcessPre T M f r ω) (coupledProcessPre T M f θ To ℓ δbar xθ r ω) ∂Pζ) =
      ∫ r in Set.Ioc θ To, ∫ ω, (if s < r ∧ r ≤ t then
        A.indicator (fun _ ↦ (1 : ℝ)) ω * (0 +
          condJointGen T r f δbar (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta
            (fun u v ↦ h u v) (reverseProcessPre T M f r ω)
            (coupledProcessPre T M f θ To ℓ δbar xθ r ω)) else 0) ∂Pζ := by
    have hsub : Set.Ioc s t ⊆ Set.Ioc θ To := fun r hr ↦ ⟨hθs.trans_lt hr.1, hr.2.trans htTo⟩
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hrst : r ∈ Set.Ioc s t
    · have hrθTo : r ∈ Set.Ioc θ To := hsub hrst
      simp only [Set.indicator_of_mem hrst, Set.indicator_of_mem hrθTo, hrst.1, hrst.2, and_self,
        ↓reduceIte, zero_add, ← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    · simp only [Set.indicator_of_notMem hrst]
      by_cases hrθTo : r ∈ Set.Ioc θ To
      · simp [Set.indicator_of_mem hrθTo, show ¬ (s < r ∧ r ≤ t) from hrst]
      · simp [Set.indicator_of_notMem hrθTo]
  exact hLHS.trans (hdyn.trans hRHS.symm)

/-- **Lemma `lem:conditioned-power` (`eq:conditioned-power-generator`)** for the
random-exponent power coupling `powerCoupledPairProcess` driven by $\bar\delta(V_\theta)$ under
$\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$. -/
theorem condDynkin_powerCoupledPairProcess_between {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc 0 T, ∀ i x, revJumpRate T t f i x ≤ M)
    (ℓ : ℝ) (zeta : Fin n → Bool)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ) (hτ_bounds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ To)
    (hτ₁_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₁ ω ≤ u})
    (hτ₂_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₂ ω ≤ u})
    (w : CubePoissonSpace n → ℝ)
    (hw_adapt : ∀ u ∈ Set.Icc θ To,
      @Measurable (CubePoissonSpace n) ℝ (revFiltration n M u) _
        (fun ω ↦ if τ₁ ω ≤ u then w ω else 0))
    (hw_bdd : ∃ C_w, ∀ ω, |w ω| ≤ C_w)
    (h h' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh : ∀ y, ∀ t ∈ Set.Icc θ To, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y, ContinuousOn (fun t ↦ h' t y) (Set.Icc θ To)) :
    ∫ ω, w ω * (h (τ₂ ω) (powerCoupledPairProcess T M f θ To ℓ (τ₂ ω) ω) -
        h (τ₁ ω) (powerCoupledPairProcess T M f θ To ℓ (τ₁ ω) ω))
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) =
      ∫ t in Set.Ioc θ To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
        w ω * (h' t (powerCoupledPairProcessPre T M f θ To ℓ t ω) +
          condJointGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
            (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)) else 0)
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let Pζ := μ[|{ω | reverseProcess T M f T ω = zeta}]
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hTpos : 0 < T := hθ0.trans_lt (hθTo.trans_lt hToT)
  have hk1 := one_lt_kappa ha0 ha1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  have : IsProbabilityMeasure Pζ :=
    isProbabilityMeasure_cond_terminalState μ₀ hTpos hMpos hf hM_rate zeta
  have hτ₁_bds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ To := fun ω ↦ ⟨(hτ_bounds ω).1, (hτ_bounds ω).2.1.trans
    (hτ_bounds ω).2.2⟩
  have hτ₂_bds : ∀ ω, θ ≤ τ₂ ω ∧ τ₂ ω ≤ To := fun ω ↦ ⟨(hτ_bounds ω).1.trans (hτ_bounds ω).2.1,
    (hτ_bounds ω).2.2⟩
  have hτ₁_meas : Measurable τ₁ :=
    (measurable_of_stoppingTime τ₁ hτ₁_bds hτ₁_stop).mono (revSigma_le n M To) le_rfl
  have hτ₂_meas : Measurable τ₂ :=
    (measurable_of_stoppingTime τ₂ hτ₂_bds hτ₂_stop).mono (revSigma_le n M To) le_rfl
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revSigma_le n M θ) le_rfl
  have hw_meas : Measurable w := by
    have hw_To : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M To) _ w := by
      convert hw_adapt To ⟨hθTo, le_rfl⟩ using 1
      ext ω; simp [(hτ₁_bds ω).2]
    exact hw_To.mono (revSigma_le n M To) le_rfl
  have hh_cont : ∀ y, ContinuousOn (fun s ↦ h s y) (Set.Icc θ To) :=
    fun y ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
      fun ⟨s, hs⟩ ↦ (hh y s hs).continuousAt.comp_of_eq continuousAt_subtype_val rfl)
  obtain ⟨C_h, hC_h⟩ := exists_bound_clamp_Icc θ To h hh_cont
  obtain ⟨Ch', hCh'⟩ := exists_bound_clamp_Icc θ To h' hh'_cont
  obtain ⟨C_w, hC_w⟩ := hw_bdd
  have hC_w0 : 0 ≤ C_w := (abs_nonneg _).trans (hC_w default)
  have hC_h0 : 0 ≤ C_h := (abs_nonneg _).trans (hC_h θ default)
  have hCh'0 : 0 ≤ Ch' := (abs_nonneg _).trans (hCh' θ default)
  let wx : (Fin n → Bool) → CubePoissonSpace n → ℝ :=
    fun x₀ ω ↦ if reverseProcess T M f θ ω = x₀ then w ω else 0
  have hwx_meas : ∀ x₀, Measurable (wx x₀) := fun x₀ ↦
    Measurable.ite (measurableSet_eq_fun hVθ_meas measurable_const) hw_meas measurable_const
  have hwx_adapt : ∀ x₀, ∀ u ∈ Set.Icc θ To,
      @Measurable (CubePoissonSpace n) ℝ (revFiltration n M u) _
        (fun ω ↦ if τ₁ ω ≤ u then wx x₀ ω else 0) := fun x₀ u hu ↦ by
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M u
    have hVθ_u := (measurable_reverseProcess_revFiltration T M f θ).mono
      ((revFiltration n M).mono hu.1) le_rfl
    have heq : (fun ω ↦ if τ₁ ω ≤ u then wx x₀ ω else 0) =
        fun ω ↦ if reverseProcess T M f θ ω = x₀ then (if τ₁ ω ≤ u then w ω else 0) else 0 := by
      ext ω; by_cases h1 : reverseProcess T M f θ ω = x₀ <;>
        by_cases h2 : τ₁ ω ≤ u <;> simp [wx, h1, h2]
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun hVθ_u measurable_const)
      (hw_adapt u hu) measurable_const
  have hdyn_x : ∀ x₀ : Fin n → Bool,
      (∫ ω, wx x₀ ω *
          (h (τ₂ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
            (reverseProcess T M f θ) (τ₂ ω) ω) -
          h (τ₁ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
            (reverseProcess T M f θ) (τ₁ ω) ω)) ∂Pζ) =
        ∫ t in Set.Ioc θ To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
          wx x₀ ω * (h' t (coupledPairProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
            (reverseProcess T M f θ) t ω) +
            condJointGen T t f (deltaOfState T θ f ℓ x₀)
              (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
              (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
              (coupledProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
                (reverseProcess T M f θ) t ω)) else 0) ∂Pζ := fun x₀ ↦
    condDynkin_coupledPairProcess_between μ₀ ha0 ha1 hT hθ0 hθTo hM hf hM_rate ℓ
      (deltaOfState_nonneg T θ f ℓ x₀) (deltaOfState_lt_one T θ f ℓ x₀)
      (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ) zeta τ₁ τ₂
      hτ_bounds hτ₁_stop hτ₂_stop (wx x₀) (hwx_adapt x₀)
      ⟨C_w, fun ω ↦ by dsimp only [wx]; split_ifs <;> [exact hC_w ω; simpa using hC_w0]⟩
      h h' hh hh'_cont
  have hLHS_int : ∀ x₀ : Fin n → Bool, Integrable (fun ω ↦ wx x₀ ω *
      (h (τ₂ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (τ₂ ω) ω) -
      h (τ₁ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (τ₁ ω) ω))) Pζ := fun x₀ ↦ by
    have hZ_m := measurable_coupledPairProcess T M f hθTo ℓ (deltaOfState T θ f ℓ x₀)
      (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ)
    have hm := (hwx_meas x₀).mul
      ((measurable_stopped_eval τ₂ hτ₂_meas hτ₂_bds _ hZ_m h hh_cont).sub
        (measurable_stopped_eval τ₁ hτ₁_meas hτ₁_bds _ hZ_m h hh_cont))
    refine Integrable.of_bound hm.aestronglyMeasurable (C_w * (2 * C_h)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hwx_bd : |wx x₀ ω| ≤ C_w := by
      dsimp only [wx]; split_ifs <;> [exact hC_w ω; simpa using hC_w0]
    have h2 : |h (τ₂ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (τ₂ ω) ω)| ≤ C_h := by
      have hc := hC_h (τ₂ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (τ₂ ω) ω)
      simpa [hτ₂_bds ω] using hc
    have h1 : |h (τ₁ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (τ₁ ω) ω)| ≤ C_h := by
      have hc := hC_h (τ₁ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (τ₁ ω) ω)
      simpa [hτ₁_bds ω] using hc
    exact mul_le_mul hwx_bd ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hC_w0
  let B : (Fin n → Bool) → ℝ → CubePoissonSpace n → ℝ := fun x₀ t ω ↦
    if τ₁ ω < t ∧ t ≤ τ₂ ω then
      wx x₀ ω * (h' t (coupledPairProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ) t ω) +
        condJointGen T t f (deltaOfState T θ f ℓ x₀)
          (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
          (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
          (coupledProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
            (reverseProcess T M f θ) t ω))
    else 0
  have hB_meas : ∀ x₀ : Fin n → Bool, Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then B x₀ p.1 p.2 else 0) := fun x₀ ↦
    measurable_clamp_condDynkin_rhs T M θ To ℓ (deltaOfState T θ f ℓ x₀) f zeta τ₁ τ₂ hτ₁_meas
      hτ₂_meas (wx x₀) (hwx_meas x₀) h h' hh_cont hh'_cont
      (fun p ↦ coupledPairProcessPre T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) p.1 p.2)
      (fun p ↦ reverseProcessPre T M f p.1 p.2)
      (measurable_coupledPairProcessPre T M f hθTo ℓ (deltaOfState T θ f ℓ x₀)
        (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ))
      (measurable_reverseProcessPre T M f)
  have hRHS_int_t : ∀ x₀ : Fin n → Bool, ∀ t ∈ Set.Ioc θ To, Integrable (B x₀ t) Pζ :=
    fun x₀ t ht ↦ by
      obtain ⟨Ccg, hCcg0, hCcg⟩ := exists_bound_clamp_condJointGen ha0 ha1 hT hf
        (deltaOfState_nonneg T θ f ℓ x₀) (deltaOfState_lt_one T θ f ℓ x₀) zeta h hh_cont
      have htIcc := Set.Ioc_subset_Icc_self ht
      have hm : Measurable (B x₀ t) := by
        rw [show B x₀ t = fun ω ↦ if t ∈ Set.Icc θ To then B x₀ t ω else 0 from
          funext fun ω ↦ by simp [htIcc]]
        exact (hB_meas x₀).comp (measurable_const.prodMk measurable_id)
      refine Integrable.of_bound hm.aestronglyMeasurable (C_w * (Ch' + Ccg))
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [B]; split_ifs
      · rw [abs_mul]
        have hwx_bd : |wx x₀ ω| ≤ C_w := by
          dsimp only [wx]; split_ifs <;> [exact hC_w ω; simpa using hC_w0]
        exact mul_le_mul hwx_bd ((abs_add_le _ _).trans (add_le_add
          (by simpa [htIcc] using hCh' t _) (hCcg t htIcc _ _ _))) (abs_nonneg _) hC_w0
      · rw [abs_zero]; exact mul_nonneg hC_w0 (add_nonneg hCh'0 hCcg0)
  have hRHS_int_Ioc : ∀ x₀ ∈ (Finset.univ : Finset (Fin n → Bool)),
      IntegrableOn (fun t ↦ ∫ ω, B x₀ t ω ∂Pζ) (Set.Ioc θ To) volume := fun x₀ _ ↦ by
    obtain ⟨Ccg, hCcg0, hCcg⟩ := exists_bound_clamp_condJointGen ha0 ha1 hT hf
      (deltaOfState_nonneg T θ f ℓ x₀) (deltaOfState_lt_one T θ f ℓ x₀) zeta h hh_cont
    have hm_int : Measurable (fun t ↦ ∫ ω, (if t ∈ Set.Icc θ To then B x₀ t ω else 0) ∂Pζ) :=
      (hB_meas x₀).stronglyMeasurable.integral_prod_right'.measurable
    have h_bdd : IntegrableOn (fun t ↦ ∫ ω, (if t ∈ Set.Icc θ To then B x₀ t ω else 0) ∂Pζ)
        (Set.Ioc θ To) volume := by
      refine Integrable.of_bound hm_int.aestronglyMeasurable (C_w * (Ch' + Ccg))
        (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc θ To
      · have hnorm : ‖∫ ω, B x₀ t ω ∂Pζ‖ ≤ C_w * (Ch' + Ccg) := by
          refine (norm_integral_le_of_norm_le_const (μ := Pζ) (C := C_w * (Ch' + Ccg))
            (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
          rw [Real.norm_eq_abs]; dsimp only [B]; split_ifs
          · rw [abs_mul]
            have hwx_bd : |wx x₀ ω| ≤ C_w := by
              dsimp only [wx]; split_ifs <;> [exact hC_w ω; simpa using hC_w0]
            exact mul_le_mul hwx_bd ((abs_add_le _ _).trans (add_le_add
              (by simpa [ht] using hCh' t _) (hCcg t ht _ _ _))) (abs_nonneg _) hC_w0
          · rw [abs_zero]; exact mul_nonneg hC_w0 (add_nonneg hCh'0 hCcg0)
        simpa [ht] using hnorm
      · simpa [ht] using mul_nonneg hC_w0 (add_nonneg hCh'0 hCcg0)
    exact h_bdd.congr_fun (fun t ht ↦ by simp [Set.Ioc_subset_Icc_self ht]) measurableSet_Ioc
  have hLHS_sum : (∫ ω, w ω * (h (τ₂ ω) (powerCoupledPairProcess T M f θ To ℓ (τ₂ ω) ω) -
        h (τ₁ ω) (powerCoupledPairProcess T M f θ To ℓ (τ₁ ω) ω)) ∂Pζ) =
      ∑ x₀ : Fin n → Bool, ∫ ω, wx x₀ ω *
        (h (τ₂ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ) (τ₂ ω) ω) -
        h (τ₁ ω) (coupledPairProcess T M f θ To ℓ (deltaOfState T θ f ℓ x₀)
          (reverseProcess T M f θ) (τ₁ ω) ω)) ∂Pζ := by
    rw [← integral_finsetSum Finset.univ fun x₀ _ ↦ hLHS_int x₀]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_eq_single (reverseProcess T M f θ ω)
      (fun x₀ _ hx ↦ by simp [wx, hx.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [wx, powerCoupledPairProcess_def]
  have hRHS_sum : (∫ t in Set.Ioc θ To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
        w ω * (h' t (powerCoupledPairProcessPre T M f θ To ℓ t ω) +
          condJointGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) zeta
            (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)) else 0) ∂Pζ) =
      ∑ x₀ : Fin n → Bool, ∫ t in Set.Ioc θ To, ∫ ω, B x₀ t ω ∂Pζ := by
    rw [← integral_finsetSum Finset.univ hRHS_int_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← integral_finsetSum Finset.univ fun x₀ _ ↦ hRHS_int_t x₀ t ht]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_eq_single (reverseProcess T M f θ ω)
      (fun x₀ _ hx ↦ by simp [B, wx, hx.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    dsimp only [B, wx]
    by_cases hc : τ₁ ω < t ∧ t ≤ τ₂ ω <;>
      simp [hc, powerCoupledPairProcessPre_def, powerCoupledProcessPre_def]
  rw [hLHS_sum, hRHS_sum]
  exact Finset.sum_congr rfl fun x₀ _ ↦ hdyn_x x₀

/-- **Lemma `lem:conditioned-power` (`eq:conditioned-power-generator`)** on deterministic
intervals $[s, t] \subseteq [\theta, T_{\mathrm{o}}]$ for the random-exponent coupling
`(reverseProcess, powerCoupledProcess)` under
$\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$. -/
theorem condDynkin_powerCoupledPairProcess {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ s t : ℝ} (hθ0 : 0 ≤ θ) (hθs : θ ≤ s) (hst : s ≤ t)
    (htTo : t ≤ To) (hM : kappa a ≤ M) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ r ∈ Set.Icc 0 T, ∀ i x, revJumpRate T r f i x ≤ M) (ℓ : ℝ)
    (zeta : Fin n → Bool) {A : Set (CubePoissonSpace n)}
    (hA : MeasurableSet[revFiltration n M s] A) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    ∫ ω in A, (h (reverseProcess T M f t ω) (powerCoupledProcess T M f θ To ℓ t ω) -
        h (reverseProcess T M f s ω) (powerCoupledProcess T M f θ To ℓ s ω))
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) =
      ∫ r in Set.Ioc s t, ∫ ω in A,
        condJointGen T r f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
          (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta h
          (reverseProcessPre T M f r ω) (powerCoupledProcessPre T M f θ To ℓ r ω)
        ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) := by
  let Pζ := (cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]
  have hAm : MeasurableSet A := revSigma_le n M s A hA
  have hdyn := condDynkin_powerCoupledPairProcess_between μ₀ ha0 ha1 hT hθ0
    (hθs.trans (hst.trans htTo)) hM hf hM_rate ℓ zeta (fun _ ↦ s) (fun _ ↦ t)
    (fun _ ↦ ⟨hθs, hst, htTo⟩)
    (fun u _ ↦ by by_cases hsu : s ≤ u <;> simp [hsu])
    (fun u _ ↦ by by_cases htu : t ≤ u <;> simp [htu])
    (A.indicator (fun _ ↦ (1 : ℝ)))
    (fun u _ ↦ by
      let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M u
      by_cases hsu : s ≤ u
      · simp only [hsu, ↓reduceIte]
        exact measurable_const.indicator ((revFiltration n M).mono hsu A hA)
      · simp only [hsu, ↓reduceIte]; exact measurable_const)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
    (fun _ p ↦ h p.1 p.2) (fun _ _ ↦ 0)
    (fun p _ _ ↦ hasDerivAt_const _ _) (fun _ ↦ continuousOn_const)
  have hLHS : (∫ ω in A, (h (reverseProcess T M f t ω) (powerCoupledProcess T M f θ To ℓ t ω) -
        h (reverseProcess T M f s ω) (powerCoupledProcess T M f θ To ℓ s ω)) ∂Pζ) =
      ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω *
        (h (powerCoupledPairProcess T M f θ To ℓ t ω).1
          (powerCoupledPairProcess T M f θ To ℓ t ω).2 -
         h (powerCoupledPairProcess T M f θ To ℓ s ω).1
          (powerCoupledPairProcess T M f θ To ℓ s ω).2) ∂Pζ := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · simp [hω, powerCoupledPairProcess_fst T M f hθs,
        powerCoupledPairProcess_fst T M f (hθs.trans hst), powerCoupledProcess_def]
    · simp [hω]
  have hRHS : (∫ r in Set.Ioc s t, ∫ ω in A,
        condJointGen T r f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
          (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta h
          (reverseProcessPre T M f r ω) (powerCoupledProcessPre T M f θ To ℓ r ω) ∂Pζ) =
      ∫ r in Set.Ioc θ To, ∫ ω, (if s < r ∧ r ≤ t then
        A.indicator (fun _ ↦ (1 : ℝ)) ω * (0 +
          condJointGen T r f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta (fun u v ↦ h u v)
            (reverseProcessPre T M f r ω) (powerCoupledProcessPre T M f θ To ℓ r ω))
        else 0) ∂Pζ := by
    have hsub : Set.Ioc s t ⊆ Set.Ioc θ To := fun r hr ↦ ⟨hθs.trans_lt hr.1, hr.2.trans htTo⟩
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hrst : r ∈ Set.Ioc s t
    · have hrθTo : r ∈ Set.Ioc θ To := hsub hrst
      simp only [Set.indicator_of_mem hrst, Set.indicator_of_mem hrθTo, hrst.1, hrst.2, and_self,
        ↓reduceIte, zero_add, ← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    · simp only [Set.indicator_of_notMem hrst]
      by_cases hrθTo : r ∈ Set.Ioc θ To
      · simp [Set.indicator_of_mem hrθTo, show ¬ (s < r ∧ r ≤ t) from hrst]
      · simp [Set.indicator_of_notMem hrθTo]
  exact hLHS.trans (hdyn.trans hRHS.symm)

/-- Joint compatibility witness for `lem:joint-filtration` and `lem:conditioned-power`: for
every positive density $f > 0$, there exists a uniform dominating rate ceiling $M \ge \kappa_a$
such that $\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$ is a probability measure and
`condDynkin_powerCoupledPairProcess` holds on all $[\theta, T_{\mathrm{o}}]$. -/
theorem exists_dominatingRate_condDynkin_powerCoupledPairProcess {n : ℕ}
    (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (ℓ : ℝ) (zeta : Fin n → Bool) :
    ∃ M : ℝ, kappa a ≤ M ∧ (∀ r ≤ T, ∀ i x, revJumpRate T r f i x ≤ M) ∧
      IsProbabilityMeasure
        ((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) ∧
      ∀ {s t : ℝ} (_ : θ ≤ s) (_ : s ≤ t) (_ : t ≤ To) {A : Set (CubePoissonSpace n)}
        (_ : MeasurableSet[revFiltration n M s] A) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ),
        ∫ ω in A, (h (reverseProcess T M f t ω) (powerCoupledProcess T M f θ To ℓ t ω) -
            h (reverseProcess T M f s ω) (powerCoupledProcess T M f θ To ℓ s ω))
            ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) =
          ∫ r in Set.Ioc s t, ∫ ω in A,
            condJointGen T r f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
              (decide (r ≤ revStoppingTime T M f θ To ℓ ω)) zeta h
              (reverseProcessPre T M f r ω) (powerCoupledProcessPre T M f θ To ℓ r ω)
            ∂((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) := by
  obtain ⟨M, hM, hMr⟩ := exists_dominatingRate_ge_kappa a T hf
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hTpos : 0 < T := hθ0.trans_lt (hθTo.trans_lt hToT)
  have hMpos : 0 < M := (zero_lt_one.trans (one_lt_kappa ha0 ha1)).trans_le hM
  have hMr_Icc : ∀ r ∈ Set.Icc 0 T, ∀ i x, revJumpRate T r f i x ≤ M :=
    fun r hr i x ↦ hMr r hr.2 i x
  exact ⟨M, hM, hMr, isProbabilityMeasure_cond_terminalState μ₀ hTpos hMpos hf hMr_Icc zeta,
    fun {_ _} hθs hst htTo {_} hA h ↦ condDynkin_powerCoupledPairProcess μ₀ ha0 ha1 hT hθ0 hθs
      hst htTo hM hf hMr_Icc ℓ zeta hA h⟩

end ConditionedPowerGenerator

end Papers.arxiv_2608_15515
