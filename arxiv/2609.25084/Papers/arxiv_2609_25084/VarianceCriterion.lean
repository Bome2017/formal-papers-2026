module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.ExponentialMixtures

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Averaged-Environment Variance Criterion

Formalizes Section 7 (`\eqref{eq:average}`, `\label{prop:variance}`,
`\label{cor:variancecriterion}`, `\label{prop:derivative}`, `\label{cor:reversible}`) of Shmalo
(`arXiv:2609.25084v1`):

- `averagedEnv` (`\eqref{eq:average}`): `\overline{F}_c = c⁻¹ ∫_0^c F(s) ds`.
- `averaged_environment_variance_eq` (`\label{prop:variance}`, `\eqref{eq:variance}`,
  `\eqref{eq:varianceexpansion}`, `\eqref{eq:limitdiff}`): `A_F(c) = (a² + Var(\overline{F}_c)) / 2`
  and `lim_{ε ↓ 0} (w_ε(c₂) - w_ε(c₁)) / ε² =
    (Var(\overline{F}_{c₂}) - Var(\overline{F}_{c₁})) / 2`.
- `variance_criterion` (`\label{cor:variancecriterion}`, `\eqref{eq:varianceeps}`): quantitative
  light-traffic workload reversal when `Var(\overline{F}_{c₂}) > Var(\overline{F}_{c₁})` and
  necessity of nonincreasing `c ↦ Var(\overline{F}_c)`.
- `hasDerivAt_variance_averaged` (`\label{prop:derivative}`, `\eqref{eq:varderivative}`):
  `(d/dc) Var(\overline{F}_c) = (2 / c³) ∫_0^c (2v - c) K(v) dv` and sufficiency of nonincreasing
  autocovariance `K` on `[0, ∞)`.
- `reversible_second_order_decreasing` (`\label{cor:reversible}`, `\eqref{eq:revcov}`): for any
  stationary irreducible reversible finite-state Markov intensity `F(t) = f(X_t)`, `A_F` is
  nonincreasing on `(0, ∞)`, strictly decreasing when `f` is nonconstant, and `w_ε(c₁) > w_ε(c₂)`
  for each fixed `0 < c₁ < c₂` and all sufficiently small `ε > 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval Matrix

namespace Papers.arxiv_2609_25084

/-- Time-averaged environment `\overline{F}_c = c⁻¹ ∫_0^c F(s) ds` (`\eqref{eq:average}`). -/
@[expose] def averagedEnv {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (c : ℝ) (ω : Ω_F) : ℝ :=
  (1 / c) * ∫ s in (0 : ℝ)..c, F s ω

theorem averagedEnv_def {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) :
    averagedEnv F = fun c ω ↦ (1 / c) * ∫ s in (0 : ℝ)..c, F s ω := rfl

theorem averagedEnv_apply {Ω_F : Type*} (F : ℝ → Ω_F → ℝ) (c : ℝ) (ω : Ω_F) :
    averagedEnv F c ω = (1 / c) * ∫ s in (0 : ℝ)..c, F s ω := rfl

theorem measurable_averagedEnv {Ω_F : Type*} [MeasurableSpace Ω_F]
    {F : ℝ → Ω_F → ℝ} (hF_meas : Measurable (Function.uncurry F)) (c : ℝ) :
    Measurable (averagedEnv F c) := by
  unfold averagedEnv
  by_cases hc : 0 ≤ c
  · simp_rw [intervalIntegral.integral_of_le hc]
    exact measurable_const.mul
      ((hF_meas.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Set.Ioc 0 c))).measurable)
  · have hlt : c < 0 := not_le.mp hc
    simp_rw [intervalIntegral.integral_of_ge hlt.le]
    exact measurable_const.mul
      ((hF_meas.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Set.Ioc c 0))).measurable.neg)

private lemma integral_averagedEnv_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    {M : ℝ} {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    {c : ℝ} (hc : 0 < c) :
    (∫ ω, averagedEnv F c ω ∂P_F) = ∫ ω₁, F 0 ω₁ ∂P_F := by
  let μ_s : Measure ℝ := volume.restrict (Set.Ioc 0 c)
  have hm_prod : Measurable (Function.uncurry F) := hF_stat.measurable
  have hint_prod : Integrable (Function.uncurry F) (μ_s.prod P_F) := by
    have hfin_s : IsFiniteMeasure μ_s :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const M).mono' hm_prod.aestronglyMeasurable
      (Eventually.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp [Function.uncurry]
    rw [abs_of_nonneg (hF_nonneg s ω)]
    exact hF_le s ω
  have hswap := integral_integral_swap hint_prod
  dsimp [Function.uncurry, μ_s] at hswap
  simp_rw [averagedEnv_apply, intervalIntegral.integral_of_le hc.le]
  rw [integral_const_mul, ← hswap]
  have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) c, (∫ ω, F s ω ∂P_F) = ∫ ω₁, F 0 ω₁ ∂P_F :=
    fun s _ ↦ hF_stat.integral_eq s
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, setIntegral_const,
    Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  field_simp [hc.ne']

private lemma setIntegral_Ioc_prod_Ioc_symm {c : ℝ} (hc : 0 < c) {C : ℝ → ℝ}
    (hC_meas : Measurable C) (hC_even : ∀ v : ℝ, C (-v) = C v)
    (hC_bdd : ∃ B : ℝ, ∀ v : ℝ, |C v| ≤ B) :
    (∫ p in Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c, C (p.2 - p.1)) =
      2 * c ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * C (c * u) := by
  obtain ⟨B, hB⟩ := hC_bdd
  have hfin_rect : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_rect : IntegrableOn (fun p : ℝ × ℝ ↦ C (p.2 - p.1))
      (Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c) volume := by
    refine (integrable_const B).mono'
      (hC_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; exact hB _
  let S_lt : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ c}
  let S_gt : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ c}
  let S_eq : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 = p.2 ∧ p.2 ≤ c}
  have hS_lt_meas : MeasurableSet S_lt :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hS_gt_meas : MeasurableSet S_gt :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  have hS_eq_meas : MeasurableSet S_eq :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_eq_fun measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hpart : Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c = (S_lt ∪ S_gt) ∪ S_eq := by
    ext ⟨s, t⟩
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_union, S_lt, S_gt, S_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hs0, hsc⟩, ⟨ht0, htc⟩⟩
      rcases lt_trichotomy s t with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hs0, hlt, htc⟩)
      · exact Or.inr ⟨hs0, heq, htc⟩
      · exact Or.inl (Or.inr ⟨ht0, hgt, hsc⟩)
    · rintro ((⟨hs0, hlt, htc⟩ | ⟨ht0, hgt, hsc⟩) | ⟨hs0, heq, htc⟩)
      · exact ⟨⟨hs0, hlt.le.trans htc⟩, ⟨hs0.trans hlt, htc⟩⟩
      · exact ⟨⟨ht0.trans hgt, hsc⟩, ⟨ht0, hgt.le.trans hsc⟩⟩
      · subst heq; exact ⟨⟨hs0, htc⟩, ⟨hs0, htc⟩⟩
  have hdisj1 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Set.disjoint_left]
    rintro ⟨s, t⟩ (⟨_, hlt, _⟩ | ⟨_, hgt, _⟩) ⟨_, heq, _⟩ <;> linarith
  have hdisj2 : Disjoint S_lt S_gt := by
    rw [Set.disjoint_left]
    rintro ⟨s, t⟩ ⟨_, hlt, _⟩ ⟨_, hgt, _⟩; linarith
  have hdiag_zero : volume S_eq = 0 := by
    have hsub : S_eq ⊆ {p : ℝ × ℝ | p.1 = p.2} := fun _ h ↦ h.2.1
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsec : ∀ s : ℝ, volume (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro s
      have heq : (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {s} := by
        ext t; simp [eq_comm]
      rw [heq, Real.volume_singleton]
    simp
  rw [hpart] at hint_rect ⊢
  rw [setIntegral_union hdisj1 hS_eq_meas hint_rect.left_of_union hint_rect.right_of_union,
    setIntegral_measure_zero _ hdiag_zero, add_zero,
    setIntegral_union hdisj2 hS_gt_meas hint_rect.left_of_union.left_of_union
      hint_rect.left_of_union.right_of_union]
  have hswap_gt : (∫ p in S_gt, C (p.2 - p.1)) = ∫ p in S_lt, C (p.2 - p.1) := by
    have hmp :=
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hpre : Prod.swap ⁻¹' S_lt = S_gt := by
      ext ⟨s, t⟩; simp [S_lt, S_gt]
    rw [← hpre, Measure.volume_eq_prod,
      ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding,
      ← Measure.volume_eq_prod]
    refine setIntegral_congr_fun hS_lt_meas fun ⟨s, t⟩ _ ↦ ?_
    dsimp only [Prod.swap]
    have hneg : s - t = -(t - s) := by ring
    rw [hneg, hC_even]
  rw [hswap_gt, ← two_mul]
  have h_inner_Slt :
      (∫ p in S_lt, C (p.2 - p.1)) =
        ∫ v in Set.Ioo (0 : ℝ) c, (c - v) * C v := by
    have hind_Slt :
        (∫ p in S_lt, C (p.2 - p.1)) =
          ∫ s in Set.Ioc (0 : ℝ) c, ∫ t in Set.Ioc s c, C (t - s) := by
      rw [← integral_indicator hS_lt_meas]
      have hprod_meas : MeasurableSet (Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have h_eq_ind :
          (S_lt.indicator fun p : ℝ × ℝ ↦ C (p.2 - p.1)) =
            (Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)).indicator
              (fun p : ℝ × ℝ ↦ (Set.Ioc p.1 c).indicator (fun t ↦ C (t - p.1)) p.2) := by
        ext ⟨s, t⟩
        simp only [Set.indicator_apply, S_lt, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc,
          Set.mem_univ, and_true]
        by_cases h1 : 0 < s <;> by_cases h2 : s < t <;> by_cases h3 : t ≤ c <;>
          simp only [h1, h2, h3, and_self, and_true, and_false, false_and, true_and,
            ↓reduceIte, ite_self]
        simp [show s ≤ c by linarith]
      have hint_prod : Integrable
          ((Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)).indicator
            (fun p : ℝ × ℝ ↦ (Set.Ioc p.1 c).indicator (fun t ↦ C (t - p.1)) p.2)) volume := by
        rw [← h_eq_ind, integrable_indicator_iff hS_lt_meas]
        exact hint_rect.left_of_union.left_of_union
      have hint_on : IntegrableOn
          (fun p : ℝ × ℝ ↦ (Set.Ioc p.1 c).indicator (fun t ↦ C (t - p.1)) p.2)
          (Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod, ← integrable_indicator_iff hprod_meas]
        exact hint_prod
      rw [h_eq_ind, integral_indicator hprod_meas, Measure.volume_eq_prod,
        setIntegral_prod _ hint_on]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [Measure.restrict_univ, integral_indicator measurableSet_Ioc]
    rw [hind_Slt]
    have hshift_s : ∀ s ∈ Set.Ioc (0 : ℝ) c,
        (∫ t in Set.Ioc s c, C (t - s)) = ∫ v in Set.Ioc (0 : ℝ) (c - s), C v := by
      intro s hs
      rw [← intervalIntegral.integral_of_le (by linarith [hs.2]),
        ← intervalIntegral.integral_of_le (by linarith [hs.2]),
        intervalIntegral.integral_comp_sub_right]
      simp
    rw [setIntegral_congr_fun measurableSet_Ioc hshift_s]
    let T_sv : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 ≤ c}
    have hT_meas : MeasurableSet T_sv :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    have hint_T : IntegrableOn (fun q : ℝ × ℝ ↦ C q.2) T_sv volume := by
      have hsub : T_sv ⊆ Set.Ioc 0 c ×ˢ Set.Ioc 0 c := by
        rintro ⟨s, v⟩ ⟨hs0, hv0, hsv⟩
        exact ⟨⟨hs0, by linarith⟩, ⟨hv0, by linarith⟩⟩
      have hfin_T : IsFiniteMeasure (volume.restrict T_sv) := by
        refine ⟨lt_of_le_of_lt ?_ hfin_rect.measure_univ_lt_top⟩
        rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
        exact measure_mono hsub
      refine (integrable_const B).mono'
        (hC_meas.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]; exact hB _
    have h1 : (∫ s in Set.Ioc (0 : ℝ) c, ∫ v in Set.Ioc (0 : ℝ) (c - s), C v) =
        ∫ q in T_sv, C q.2 := by
      rw [← integral_indicator hT_meas]
      have hprod_meas : MeasurableSet (Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have h_eq_ind :
          (T_sv.indicator fun q : ℝ × ℝ ↦ C q.2) =
            (Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)).indicator
              (fun q : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (c - q.1)).indicator C q.2) := by
        ext ⟨s, v⟩
        simp only [Set.indicator_apply, T_sv, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc,
          Set.mem_univ, and_true]
        by_cases h1 : 0 < s <;> by_cases h2 : 0 < v <;> by_cases h3 : s + v ≤ c <;>
          simp_all <;> split_ifs <;> linarith
      have hint_prod : Integrable
          ((Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)).indicator
            (fun q : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (c - q.1)).indicator C q.2)) volume := by
        rw [← h_eq_ind, integrable_indicator_iff hT_meas]
        exact hint_T
      have hint_on : IntegrableOn
          (fun q : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (c - q.1)).indicator C q.2)
          (Set.Ioc (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod, ← integrable_indicator_iff hprod_meas]
        exact hint_prod
      rw [h_eq_ind, integral_indicator hprod_meas, Measure.volume_eq_prod,
        setIntegral_prod _ hint_on]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [Measure.restrict_univ, integral_indicator measurableSet_Ioc]
    have h2 : (∫ q in T_sv, C q.2) =
        ∫ v in Set.Ioo (0 : ℝ) c, (c - v) * C v := by
      let T_vs : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.2 + q.1 ≤ c}
      have hT_vs_meas : MeasurableSet T_vs :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le (measurable_snd.add measurable_fst) measurable_const))
      have hmp :=
        Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      have hpre : Prod.swap ⁻¹' T_sv = T_vs := by
        ext ⟨v, s⟩; simp [T_sv, T_vs, and_left_comm, and_comm]
      have hswap_T : (∫ q in T_sv, C q.2) = ∫ q in T_vs, C q.1 := by
        rw [← hpre, Measure.volume_eq_prod,
          ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding,
          ← Measure.volume_eq_prod]
        refine setIntegral_congr_fun (hpre ▸ hT_vs_meas) fun ⟨v, s⟩ _ ↦ rfl
      rw [hswap_T, ← integral_indicator hT_vs_meas]
      have hprod_meas : MeasurableSet (Set.Ioo (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_Ioo.prod MeasurableSet.univ
      have h_eq_ind :
          (T_vs.indicator fun q : ℝ × ℝ ↦ C q.1) =
            (Set.Ioo (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)).indicator
              (fun q : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (c - q.1)).indicator (fun _ ↦ C q.1) q.2) := by
        ext ⟨v, s⟩
        simp only [Set.indicator_apply, T_vs, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc,
          Set.mem_Ioo, Set.mem_univ, and_true]
        by_cases h1 : 0 < v <;> by_cases h2 : 0 < s <;> by_cases h3 : s + v ≤ c <;>
          simp_all <;> split_ifs <;> linarith
      have hint_prod : Integrable
          ((Set.Ioo (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)).indicator
            (fun q : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (c - q.1)).indicator (fun _ ↦ C q.1) q.2))
          volume := by
        rw [← h_eq_ind, integrable_indicator_iff hT_vs_meas]
        have hsub : T_vs ⊆ Set.Ioc 0 c ×ˢ Set.Ioc 0 c := by
          rintro ⟨v, s⟩ ⟨hv0, hs0, hvs⟩
          exact ⟨⟨hv0, by linarith⟩, ⟨hs0, by linarith⟩⟩
        have hfin_T : IsFiniteMeasure (volume.restrict T_vs) := by
          refine ⟨lt_of_le_of_lt ?_ hfin_rect.measure_univ_lt_top⟩
          rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
          exact measure_mono hsub
        refine (integrable_const B).mono'
          (hC_meas.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs]; exact hB _
      have hint_on : IntegrableOn
          (fun q : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (c - q.1)).indicator (fun _ ↦ C q.1) q.2)
          (Set.Ioo (0 : ℝ) c ×ˢ (Set.univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod, ← integrable_indicator_iff hprod_meas]
        exact hint_prod
      rw [h_eq_ind, integral_indicator hprod_meas, Measure.volume_eq_prod,
        setIntegral_prod _ hint_on]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      simp only [Measure.restrict_univ, integral_indicator measurableSet_Ioc, setIntegral_const,
        Measure.real, Real.volume_Ioc, sub_zero]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hv.2.le), smul_eq_mul]
    rw [h1, h2]
  rw [h_inner_Slt, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le]
  have hscale : (∫ v in (0 : ℝ)..c, (c - v) * C v) =
      c * ∫ u in (0 : ℝ)..1, (c - c * u) * C (c * u) := by
    have h1 := intervalIntegral.integral_comp_mul_left (f := fun v ↦ (c - v) * C v)
      (a := 0) (b := 1) hc.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hscale]
  have hpull : (∫ u in (0 : ℝ)..1, (c - c * u) * C (c * u)) =
      c * ∫ u in (0 : ℝ)..1, (1 - u) * C (c * u) := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        (c - c * u) * C (c * u) = c * ((1 - u) * C (c * u)) := fun u _ ↦ by ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rw [hpull]
  ring

/-- Averaged-environment variance formula (`\label{prop:variance}`, `\eqref{eq:variance}`,
`\eqref{eq:varianceexpansion}`, `\eqref{eq:limitdiff}`): for unit service (`B ≡ 1`) and any
bounded jointly measurable stationary environment `0 ≤ F ≤ M`,
`A_F(c) = (1 / 2) 𝔼[\overline{F}_c²] = (a² + Var(\overline{F}_c)) / 2` for every `c > 0`, and
`lim_{ε ↓ 0} (w_ε(c₂) - w_ε(c₁)) / ε² = (Var(\overline{F}_{c₂}) - Var(\overline{F}_{c₁})) / 2`. -/
theorem averaged_environment_variance_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    {M : ℝ} (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M) :
    (∀ {c : ℝ}, 0 < c →
      secondOrderCoeff P_F (Measure.dirac 1) F c =
        (1 / 2) * ∫ ω, (averagedEnv F c ω) ^ 2 ∂P_F ∧
      secondOrderCoeff P_F (Measure.dirac 1) F c =
        ((∫ ω₁, F 0 ω₁ ∂P_F) ^ 2) / 2 + (1 / 2) * Var[averagedEnv F c; P_F]) ∧
    (∀ {ε c : ℝ}, 0 ≤ ε → ε * M < 1 → 0 < c →
      ∃ R : ℝ,
        meanWorkload P_F (Measure.dirac 1) F M ε c =
          (ε * (∫ ω₁, F 0 ω₁ ∂P_F)) / 2 +
            (ε ^ 2 / 2) * ((∫ ω₁, F 0 ω₁ ∂P_F) ^ 2 + Var[averagedEnv F c; P_F]) + R ∧
        0 ≤ R ∧
        R ≤ (ε ^ 3 * M ^ 3) / (2 * (1 - ε * M))) ∧
    (∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      Tendsto
        (fun ε : ℝ ↦
          (meanWorkload P_F (Measure.dirac 1) F M ε c₂ -
            meanWorkload P_F (Measure.dirac 1) F M ε c₁) / ε ^ 2)
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F])))) := by
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let C : ℝ → ℝ := fun v ↦ ∫ ω, F 0 ω * F v ω ∂P_F
  have hC_meas : Measurable C := by
    have hm_prod : Measurable (Function.uncurry fun (v : ℝ) (ω : Ω_F) ↦ F 0 ω * F v ω) :=
      (hF_stat.measurable_eval 0).comp measurable_snd |>.mul hF_stat.measurable
    exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  have hC_even : ∀ v : ℝ, C (-v) = C v := by
    intro v
    have hmem (s : ℝ) : MemLp (fun ω ↦ F s ω) 2 P_F :=
      MemLp.of_bound (hF_stat.measurable_eval s).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg s ω)]; exact hF_le s ω)
    have hcov1 := ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem (-v))
    have hcov2 := ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem v)
    have hcov3 : cov[fun ω ↦ F 0 ω, fun ω ↦ F (-v) ω; P_F] =
        cov[fun ω ↦ F 0 ω, fun ω ↦ F v ω; P_F] := by
      rw [ProbabilityTheory.covariance_comm, hF_stat.covariance_eq (-v) 0, zero_sub, neg_neg]
    dsimp [Pi.mul_apply] at hcov1 hcov2
    dsimp [C]
    rw [hF_stat.integral_eq (-v)] at hcov1
    rw [hF_stat.integral_eq v] at hcov2
    linarith
  have hC_bdd : ∀ v : ℝ, |C v| ≤ M ^ 2 := by
    intro v
    have hnn : 0 ≤ C v := integral_nonneg fun ω ↦ mul_nonneg (hF_nonneg 0 ω) (hF_nonneg v ω)
    rw [abs_of_nonneg hnn]
    calc C v ≤ ∫ _ : Ω_F, M ^ 2 ∂P_F :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun ω ↦ mul_nonneg (hF_nonneg 0 ω) (hF_nonneg v ω))
            (integrable_const _) (Eventually.of_forall fun ω ↦ by
              nlinarith [hF_nonneg 0 ω, hF_le 0 ω, hF_nonneg v ω, hF_le v ω])
      _ = M ^ 2 := by simp
  have hC_shift (s t : ℝ) : (∫ ω, F s ω * F t ω ∂P_F) = C (t - s) := by
    have hmem (u : ℝ) : MemLp (fun ω ↦ F u ω) 2 P_F :=
      MemLp.of_bound (hF_stat.measurable_eval u).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg u ω)]; exact hF_le u ω)
    have hcov1 := ProbabilityTheory.covariance_eq_sub (hmem s) (hmem t)
    have hcov2 := ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem (t - s))
    have hcov3 := hF_stat.covariance_eq s t
    dsimp [Pi.mul_apply] at hcov1 hcov2
    dsimp [C]
    rw [hF_stat.integral_eq s, hF_stat.integral_eq t] at hcov1
    rw [hF_stat.integral_eq (t - s)] at hcov2
    linarith
  have hprop1 : ∀ {c : ℝ}, 0 < c →
      secondOrderCoeff P_F (Measure.dirac 1) F c =
        (1 / 2) * ∫ ω, (averagedEnv F c ω) ^ 2 ∂P_F ∧
      secondOrderCoeff P_F (Measure.dirac 1) F c =
        (a ^ 2) / 2 + (1 / 2) * Var[averagedEnv F c; P_F] := by
    intro c hc
    let μ_s : Measure ℝ := volume.restrict (Set.Ioc 0 c)
    have hfin_s : IsFiniteMeasure μ_s :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hint_sq_prod : Integrable
        (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω_F) ↦ F p.1 ω * F p.2 ω)
        ((μ_s.prod μ_s).prod P_F) := by
      have hm_p : Measurable
          (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω_F) ↦ F p.1 ω * F p.2 ω) :=
        (hF_stat.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
          (hF_stat.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
      refine (integrable_const (M ^ 2)).mono' hm_p.aestronglyMeasurable
        (Eventually.of_forall fun ⟨⟨s, t⟩, ω⟩ ↦ ?_)
      dsimp [Function.uncurry]
      rw [abs_of_nonneg (mul_nonneg (hF_nonneg s ω) (hF_nonneg t ω))]
      nlinarith [hF_nonneg s ω, hF_le s ω, hF_nonneg t ω, hF_le t ω]
    have hsq_omega (ω : Ω_F) :
        (∫ s in Set.Ioc (0 : ℝ) c, F s ω) ^ 2 =
          ∫ p in Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c, F p.1 ω * F p.2 ω := by
      rw [sq, ← setIntegral_prod_mul, ← Measure.volume_eq_prod]
    have hswap := integral_integral_swap hint_sq_prod
    dsimp [Function.uncurry, μ_s] at hswap
    rw [Measure.prod_restrict] at hswap
    have h_int_sq :
        (∫ ω, (averagedEnv F c ω) ^ 2 ∂P_F) =
          (1 / c ^ 2) * ∫ p in Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c, C (p.2 - p.1) := by
      simp_rw [averagedEnv_apply, intervalIntegral.integral_of_le hc.le, mul_pow, hsq_omega]
      rw [integral_const_mul]
      change (1 / c) ^ 2 *
          ∫ y : Ω_F, ∫ x : ℝ × ℝ in Set.Ioc 0 c ×ˢ Set.Ioc 0 c, F x.1 y * F x.2 y
          ∂(volume.prod volume) ∂P_F = _
      rw [← hswap]
      have hinner : ∀ p ∈ Set.Ioc (0 : ℝ) c ×ˢ Set.Ioc (0 : ℝ) c,
          (∫ ω, F p.1 ω * F p.2 ω ∂P_F) = C (p.2 - p.1) :=
        fun p _ ↦ hC_shift p.1 p.2
      rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hinner, one_div,
        one_div, inv_pow, Measure.volume_eq_prod]
    rw [setIntegral_Ioc_prod_Ioc_symm hc hC_meas hC_even ⟨M ^ 2, hC_bdd⟩] at h_int_sq
    have h1 : secondOrderCoeff P_F (Measure.dirac 1) F c =
        (1 / 2) * ∫ ω, (averagedEnv F c ω) ^ 2 ∂P_F := by
      rw [secondOrderCoeff_dirac_one, h_int_sq]
      have hcongr_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          (1 - u) * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F = (1 - u) * C (c * u) := by
        intro u _
        congr 1
        have hneg : -c * u = -(c * u) := by ring
        rw [hneg]
        exact hC_even (c * u)
      conv_lhs => rw [intervalIntegral.integral_congr hcongr_u]
      set I : ℝ := ∫ u in (0 : ℝ)..1, (1 - u) * C (c * u)
      field_simp [hc.ne']
    have hmem_avg : MemLp (averagedEnv F c) 2 P_F := by
      refine MemLp.of_bound ((measurable_averagedEnv hF_stat.measurable c).aestronglyMeasurable) M
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, averagedEnv_apply, intervalIntegral.integral_of_le hc.le]
      have hnn : 0 ≤ (1 / c) * ∫ s in Set.Ioc (0 : ℝ) c, F s ω :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hF_nonneg s ω)
      rw [abs_of_nonneg hnn]
      have hle_int : (∫ s in Set.Ioc (0 : ℝ) c, F s ω) ≤ c * M := by
        have hm_s : Measurable fun s : ℝ ↦ F s ω :=
          hF_stat.measurable.comp (measurable_id.prodMk measurable_const)
        calc (∫ s in Set.Ioc (0 : ℝ) c, F s ω)
            ≤ ∫ _ in Set.Ioc (0 : ℝ) c, M :=
              setIntegral_mono_on
                ((integrable_const M).mono' hm_s.aestronglyMeasurable
                  (Eventually.of_forall fun s ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg s ω)]; exact hF_le s ω))
                (integrable_const M) measurableSet_Ioc fun s _ ↦ hF_le s ω
          _ = c * M := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal hc.le, smul_eq_mul]
      calc (1 / c) * ∫ s in Set.Ioc (0 : ℝ) c, F s ω
          ≤ (1 / c) * (c * M) := mul_le_mul_of_nonneg_left hle_int (by positivity)
        _ = M := by field_simp [hc.ne']
    have hvar_avg : Var[averagedEnv F c; P_F] = (∫ ω, (averagedEnv F c ω) ^ 2 ∂P_F) - a ^ 2 := by
      rw [ProbabilityTheory.variance_eq_sub hmem_avg]
      dsimp only [Pi.pow_apply]
      rw [integral_averagedEnv_eq P_F hF_stat hF_nonneg hF_le hc]
    refine ⟨h1, ?_⟩
    rw [h1, hvar_avg]
    ring
  refine ⟨hprop1, ?_, ?_⟩
  · intro ε c hε hstab hc
    obtain ⟨R, heq, h0, h1⟩ := workloadExpansion_unit P_F hε hM hstab hF_stat hF_nonneg hF_le c
    have hA_eq := (hprop1 hc).2
    rw [secondOrderCoeff_dirac_one] at hA_eq
    refine ⟨R, ?_, h0, h1⟩
    rw [heq, hA_eq]
    dsimp [a]
    ring
  · intro c₁ c₂ hc₁ hc₂
    let K_err : ℝ := M ^ 3 / (2 * (1 - (1 / (2 * M)) * M))
    have hden_half : 1 - (1 / (2 * M)) * M = 1 / 2 := by
      field_simp [hM.ne']; norm_num
    have hlim_zero : Tendsto (fun ε : ℝ ↦ K_err * ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ K_err * ε) (𝓝[>] 0) (𝓝 (K_err * 0)) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      simpa using h0
    have hlim_neg : Tendsto (fun ε : ℝ ↦ -(K_err * ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim_zero.neg
    have hdiff_lim :
        Tendsto
          (fun ε : ℝ ↦
            (meanWorkload P_F (Measure.dirac 1) F M ε c₂ -
              meanWorkload P_F (Measure.dirac 1) F M ε c₁) / ε ^ 2 -
              (1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]))
          (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_neg hlim_zero ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * M) by positivity)] with ε hε
        have hε_nn : 0 ≤ ε := hε.1.le
        have hstab : ε * M < 1 := by
          have : ε < 1 / (2 * M) := hε.2
          rw [lt_div_iff₀ (by positivity)] at this
          linarith
        obtain ⟨R₁, heq₁, _, hR₁⟩ :=
          workloadExpansion_unit P_F hε_nn hM hstab hF_stat hF_nonneg hF_le c₁
        obtain ⟨R₂, heq₂, hR₂, _⟩ :=
          workloadExpansion_unit P_F hε_nn hM hstab hF_stat hF_nonneg hF_le c₂
        have hA₁ := (hprop1 hc₁).2
        have hA₂ := (hprop1 hc₂).2
        rw [secondOrderCoeff_dirac_one] at hA₁ hA₂
        have hR₁_le : R₁ ≤ K_err * ε ^ 3 := by
          have hden_pos : 0 < 2 * (1 - (1 / (2 * M)) * M) := by rw [hden_half]; norm_num
          calc R₁ ≤ (ε ^ 3 * M ^ 3) / (2 * (1 - ε * M)) := hR₁
            _ ≤ (ε ^ 3 * M ^ 3) / (2 * (1 - (1 / (2 * M)) * M)) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos (by nlinarith [hε.2, hM])
            _ = K_err * ε ^ 3 := by dsimp [K_err]; ring
        have hsub :
            (meanWorkload P_F (Measure.dirac 1) F M ε c₂ -
              meanWorkload P_F (Measure.dirac 1) F M ε c₁) / ε ^ 2 -
              (1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]) =
            (R₂ - R₁) / ε ^ 2 := by
          rw [heq₁, heq₂, hA₁, hA₂]
          field_simp [hε.1.ne']
          ring
        rw [hsub]
        have hdiv_ge : -(K_err * ε ^ 3) / ε ^ 2 ≤ (R₂ - R₁) / ε ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
        have hsimp : -(K_err * ε ^ 3) / ε ^ 2 = -(K_err * ε) := by
          field_simp [hε.1.ne']
        linarith
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * M) by positivity)] with ε hε
        have hε_nn : 0 ≤ ε := hε.1.le
        have hstab : ε * M < 1 := by
          have : ε < 1 / (2 * M) := hε.2
          rw [lt_div_iff₀ (by positivity)] at this
          linarith
        obtain ⟨R₁, heq₁, hR₁, _⟩ :=
          workloadExpansion_unit P_F hε_nn hM hstab hF_stat hF_nonneg hF_le c₁
        obtain ⟨R₂, heq₂, _, hR₂⟩ :=
          workloadExpansion_unit P_F hε_nn hM hstab hF_stat hF_nonneg hF_le c₂
        have hA₁ := (hprop1 hc₁).2
        have hA₂ := (hprop1 hc₂).2
        rw [secondOrderCoeff_dirac_one] at hA₁ hA₂
        have hR₂_le : R₂ ≤ K_err * ε ^ 3 := by
          have hden_pos : 0 < 2 * (1 - (1 / (2 * M)) * M) := by rw [hden_half]; norm_num
          calc R₂ ≤ (ε ^ 3 * M ^ 3) / (2 * (1 - ε * M)) := hR₂
            _ ≤ (ε ^ 3 * M ^ 3) / (2 * (1 - (1 / (2 * M)) * M)) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos (by nlinarith [hε.2, hM])
            _ = K_err * ε ^ 3 := by dsimp [K_err]; ring
        have hsub :
            (meanWorkload P_F (Measure.dirac 1) F M ε c₂ -
              meanWorkload P_F (Measure.dirac 1) F M ε c₁) / ε ^ 2 -
              (1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]) =
            (R₂ - R₁) / ε ^ 2 := by
          rw [heq₁, heq₂, hA₁, hA₂]
          field_simp [hε.1.ne']
          ring
        rw [hsub]
        have hdiv_le : (R₂ - R₁) / ε ^ 2 ≤ (K_err * ε ^ 3) / ε ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
        have hsimp : (K_err * ε ^ 3) / ε ^ 2 = K_err * ε := by
          field_simp [hε.1.ne']
        linarith
    have hadd := hdiff_lim.add_const
      ((1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]))
    simpa using hadd

/-- Light-traffic variance criterion (`\label{cor:variancecriterion}`, `\eqref{eq:varianceeps}`):
strict increase `Var(\overline{F}_{c₂}) > Var(\overline{F}_{c₁})` yields `w_ε(c₂) > w_ε(c₁)`
whenever `ε > 0`, `ε M < 1`, and
`ε M³ / (2 (1 - ε M)) < (Var(\overline{F}_{c₂}) - Var(\overline{F}_{c₁})) / 2`;
conversely, if `w_ε(c₂) ≤ w_ε(c₁)` for all `0 < c₁ ≤ c₂` and all sufficiently small `ε > 0`,
then `c ↦ Var(\overline{F}_c)` is nonincreasing on `(0, ∞)`. -/
theorem variance_criterion {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    {M : ℝ} (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M) :
    (∀ {c₁ c₂ ε : ℝ}, 0 < c₁ → 0 < c₂ → 0 < ε → ε * M < 1 →
      (ε * M ^ 3) / (2 * (1 - ε * M)) <
        (1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]) →
      meanWorkload P_F (Measure.dirac 1) F M ε c₁ <
        meanWorkload P_F (Measure.dirac 1) F M ε c₂) ∧
    ((∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε c₁ c₂ : ℝ}, 0 < ε → ε < ε₀ → 0 < c₁ → c₁ ≤ c₂ →
        meanWorkload P_F (Measure.dirac 1) F M ε c₂ ≤
          meanWorkload P_F (Measure.dirac 1) F M ε c₁) →
      AntitoneOn (fun c : ℝ ↦ Var[averagedEnv F c; P_F]) (Set.Ioi 0)) := by
  obtain ⟨hvar_eq, _, hlim⟩ := averaged_environment_variance_eq P_F hM hF_stat hF_nonneg hF_le
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ ε hc₁ hc₂ hε hstab hgap
    have hb₁ : (∫ b : ℝ, b ∂Measure.dirac 1) = 1 := by simp
    have hb₂ : (∫ b : ℝ, b ^ 2 ∂Measure.dirac 1) = 1 := by simp
    have hΔ : (1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]) =
        secondOrderCoeff P_F (Measure.dirac 1) F c₂ -
          secondOrderCoeff P_F (Measure.dirac 1) F c₁ := by
      rw [(hvar_eq hc₁).2, (hvar_eq hc₂).2]; ring
    have hst := (signTest P_F (Measure.dirac 1)
      ((ae_dirac_iff measurableSet_Ici).mpr zero_le_one)
      (integrable_dirac (by norm_num)) (by simp) hε.le hM
      (by simpa [hb₁] using hstab) hF_stat hF_nonneg hF_le c₁ c₂).1
    rw [hb₁, hb₂, ← hΔ] at hst
    have hpos : 0 < ε ^ 2 *
        ((1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]) -
          (ε * M ^ 3 * 1 ^ 2 * 1) / (2 * (1 - ε * M * 1))) := by
      refine mul_pos (sq_pos_of_pos hε) ?_
      simpa using sub_pos.mpr hgap
    linarith
  · rintro ⟨ε₀, hε₀, hmono⟩ c₁ hc₁ c₂ hc₂ hc₁₂
    have hle_eventually :
        ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (meanWorkload P_F (Measure.dirac 1) F M ε c₂ -
            meanWorkload P_F (Measure.dirac 1) F M ε c₁) / ε ^ 2 ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmono hε.1 hε.2 (Set.mem_Ioi.mp hc₁) hc₁₂)) (sq_nonneg ε)
    have hlim_le : (1 / 2) * (Var[averagedEnv F c₂; P_F] - Var[averagedEnv F c₁; P_F]) ≤ 0 :=
      le_of_tendsto (hlim (Set.mem_Ioi.mp hc₁) (Set.mem_Ioi.mp hc₂)) hle_eventually
    linarith

/-- Derivative of the averaged-environment variance (`\label{prop:derivative}`,
`\eqref{eq:varderivative}`): when `K(t) = Cov(F(0), F(t))` is continuous,
`(d/dc) Var(\overline{F}_c) = (2 / c³) ∫_0^c (2v - c) K(v) dv` for every `c > 0`, and
nonincreasing `K` on `[0, ∞)` implies `c ↦ Var(\overline{F}_c)` is nonincreasing on `(0, ∞)`. -/
theorem hasDerivAt_variance_averaged {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    {M : ℝ} (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_msc : IsMeanSquareContinuous P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M) :
    (∀ {c : ℝ}, 0 < c →
      HasDerivAt (fun x : ℝ ↦ Var[averagedEnv F x; P_F])
        ((2 / c ^ 3) * ∫ v in (0 : ℝ)..c, (2 * v - c) *
          cov[fun ω ↦ F 0 ω, fun ω ↦ F v ω; P_F]) c) ∧
    (AntitoneOn (fun c : ℝ ↦ Var[averagedEnv F c; P_F]) (Set.Ioi 0) ↔
      ∀ c : ℝ, 0 < c →
        (∫ v in (0 : ℝ)..c, (2 * v - c) * cov[fun ω ↦ F 0 ω, fun ω ↦ F v ω; P_F]) ≤ 0) ∧
    (AntitoneOn (fun t : ℝ ↦ cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P_F]) (Set.Ici 0) →
      AntitoneOn (fun c : ℝ ↦ Var[averagedEnv F c; P_F]) (Set.Ioi 0)) := by
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let K : ℝ → ℝ := fun t ↦ cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P_F]
  have hK_cont : Continuous K :=
    hF_stat.continuous_covariance_of_bounded hF_msc (fun t ω ↦ by
      rw [abs_of_nonneg (hF_nonneg t ω)]; exact hF_le t ω)
  have hmem (s : ℝ) : MemLp (fun ω ↦ F s ω) 2 P_F :=
    MemLp.of_bound (hF_stat.measurable_eval s).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg s ω)]; exact hF_le s ω)
  obtain ⟨hvar_eq, _, _⟩ := averaged_environment_variance_eq P_F hM hF_stat hF_nonneg hF_le
  have hvar_int_K {x : ℝ} (hx : 0 < x) :
      Var[averagedEnv F x; P_F] =
        (2 / x) * (∫ v in (0 : ℝ)..x, K v) - (2 / x ^ 2) * (∫ v in (0 : ℝ)..x, v * K v) := by
    have h1 := (hvar_eq hx).2
    rw [secondOrderCoeff_dirac_one] at h1
    have hK_even (v : ℝ) : K (-v) = K v := by
      dsimp [K]
      rw [ProbabilityTheory.covariance_comm, hF_stat.covariance_eq (-v) 0, zero_sub, neg_neg]
    have hcorr (u : ℝ) : (∫ ω₁, F 0 ω₁ * F (-x * u) ω₁ ∂P_F) = a ^ 2 + K (x * u) := by
      have hcov := ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem (-x * u))
      dsimp [Pi.mul_apply] at hcov
      dsimp [K, a] at hcov ⊢
      rw [hF_stat.integral_eq (-x * u)] at hcov
      have harg : -x * u = -(x * u) := by ring
      have hev : cov[fun ω ↦ F 0 ω, fun ω ↦ F (-(x * u)) ω; P_F] =
          cov[fun ω ↦ F 0 ω, fun ω ↦ F (x * u) ω; P_F] := hK_even (x * u)
      rw [harg] at hcov
      rw [hev, ← sq] at hcov
      simp_rw [harg]
      linarith
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        (1 - u) * (∫ ω₁, F 0 ω₁ * F (-x * u) ω₁ ∂P_F) =
          (1 - u) * a ^ 2 + (1 - u) * K (x * u) := fun u _ ↦ by rw [hcorr u]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)] at h1
    have ha_int : (∫ u in (0 : ℝ)..1, (1 - u) * a ^ 2) = a ^ 2 / 2 := by
      have hcongr2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1, (1 - u) * a ^ 2 = a ^ 2 - a ^ 2 * u :=
        fun u _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr2,
        intervalIntegral.integral_sub (f := fun _ ↦ a ^ 2) (g := fun u ↦ a ^ 2 * u)
          (continuous_const.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      ring
    rw [ha_int] at h1
    have hsub_u : (∫ u in (0 : ℝ)..1, (1 - u) * K (x * u)) =
        (1 / x ^ 2) * ∫ v in (0 : ℝ)..x, (x - v) * K v := by
      have hsc := intervalIntegral.integral_comp_mul_left (f := fun v ↦ (x - v) * K v)
        (a := 0) (b := 1) hx.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsc
      have hcongr3 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          (x - x * u) * K (x * u) = x * ((1 - u) * K (x * u)) := fun u _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr3, intervalIntegral.integral_const_mul] at hsc
      calc (∫ u in (0 : ℝ)..1, (1 - u) * K (x * u))
          = x⁻¹ * (x * ∫ u in (0 : ℝ)..1, (1 - u) * K (x * u)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
        _ = x⁻¹ * (x⁻¹ * ∫ v in (0 : ℝ)..x, (x - v) * K v) := by rw [hsc]
        _ = (1 / x ^ 2) * ∫ v in (0 : ℝ)..x, (x - v) * K v := by ring
    rw [hsub_u] at h1
    have hsplit_v : (∫ v in (0 : ℝ)..x, (x - v) * K v) =
        x * (∫ v in (0 : ℝ)..x, K v) - ∫ v in (0 : ℝ)..x, v * K v := by
      have hcongr4 : ∀ v ∈ Set.uIcc (0 : ℝ) x, (x - v) * K v = x * K v - v * K v :=
        fun v _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr4,
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 x)
          (Continuous.intervalIntegrable (by fun_prop) 0 x),
        intervalIntegral.integral_const_mul]
    rw [hsplit_v] at h1
    have hvar_solve : Var[averagedEnv F x; P_F] =
        2 * ((1 / x ^ 2) * (x * (∫ v in (0 : ℝ)..x, K v) - ∫ v in (0 : ℝ)..x, v * K v)) := by
      linarith
    rw [hvar_solve]
    field_simp [hx.ne']
  have hderiv : ∀ {c : ℝ}, 0 < c →
      HasDerivAt (fun x : ℝ ↦ Var[averagedEnv F x; P_F])
        ((2 / c ^ 3) * ∫ v in (0 : ℝ)..c, (2 * v - c) * K v) c := by
    intro c hc
    let G : ℝ → ℝ := fun x ↦
      (2 / x) * (∫ v in (0 : ℝ)..x, K v) - (2 / x ^ 2) * (∫ v in (0 : ℝ)..x, v * K v)
    have hG_eq : ∀ᶠ x in 𝓝 c, Var[averagedEnv F x; P_F] = G x := by
      filter_upwards [Ioi_mem_nhds hc] with x hx
      exact hvar_int_K hx
    have hI1 : HasDerivAt (fun x : ℝ ↦ ∫ v in (0 : ℝ)..x, K v) (K c) c :=
      intervalIntegral.integral_hasDerivAt_right
        (Continuous.intervalIntegrable hK_cont 0 c)
        (hK_cont.stronglyMeasurableAtFilter volume (𝓝 c))
        hK_cont.continuousAt
    have hI2 : HasDerivAt (fun x : ℝ ↦ ∫ v in (0 : ℝ)..x, v * K v) (c * K c) c :=
      intervalIntegral.integral_hasDerivAt_right
        (Continuous.intervalIntegrable (by fun_prop) 0 c)
        ((continuous_id.mul hK_cont).stronglyMeasurableAtFilter volume (𝓝 c))
        (continuous_id.mul hK_cont).continuousAt
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 / x) (-2 / c ^ 2) c := by
      have hinv := (hasDerivAt_id c).inv hc.ne'
      simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 / x ^ 2) (-4 / c ^ 3) c := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * c) c :=
        ((hasDerivAt_id c).pow 2).congr_deriv (by simp [mul_comm])
      have hinv := hsq.inv (pow_ne_zero 2 hc.ne')
      refine (hinv.const_mul (2 : ℝ)).congr_deriv ?_
      field_simp [hc.ne']; ring
    have hG_deriv : HasDerivAt G
        ((-2 / c ^ 2) * (∫ v in (0 : ℝ)..c, K v) + (2 / c) * K c -
          ((-4 / c ^ 3) * (∫ v in (0 : ℝ)..c, v * K v) + (2 / c ^ 2) * (c * K c))) c :=
      (hd1.mul hI1).sub (hd2.mul hI2)
    refine (hG_deriv.congr_of_eventuallyEq hG_eq).congr_deriv ?_
    have hsplit_rhs : (∫ v in (0 : ℝ)..c, (2 * v - c) * K v) =
        2 * (∫ v in (0 : ℝ)..c, v * K v) - c * (∫ v in (0 : ℝ)..c, K v) := by
      have hcongr5 : ∀ v ∈ Set.uIcc (0 : ℝ) c, (2 * v - c) * K v = 2 * (v * K v) - c * K v :=
        fun v _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr5,
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 c)
          (Continuous.intervalIntegrable (by fun_prop) 0 c),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit_rhs]
    field_simp [hc.ne']
    ring
  refine ⟨hderiv, ?_, ?_⟩
  · constructor
    · intro hanti c hc
      have hd := hderiv hc
      have hnonpos : (2 / c ^ 3) * ∫ v in (0 : ℝ)..c, (2 * v - c) * K v ≤ 0 := by
        have hslope := hd.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)))
        have hlim : Tendsto
            (fun h : ℝ ↦ (Var[averagedEnv F (c + h); P_F] - Var[averagedEnv F c; P_F]) / h)
            (𝓝[>] 0) (𝓝 ((2 / c ^ 3) * ∫ v in (0 : ℝ)..c, (2 * v - c) * K v)) := by
          simpa only [smul_eq_mul, div_eq_inv_mul] using hslope
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh_pos : 0 < h := Set.mem_Ioi.mp hh
        have hc_pos : 0 < c := Set.mem_Ioi.mp hc
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hanti hc (Set.mem_Ioi.mpr (by linarith)) (by linarith))) hh_pos.le
      have hfac_pos : 0 < 2 / c ^ 3 := by positivity
      exact nonpos_of_mul_nonpos_right hnonpos hfac_pos
    · intro hint_np
      refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
      · intro c hc
        exact (hderiv hc).continuousAt.continuousWithinAt
      · intro c hc
        rw [interior_Ioi] at hc
        exact (hderiv hc).differentiableAt.differentiableWithinAt
      · intro c hc
        rw [interior_Ioi] at hc
        have hc_pos : 0 < c := Set.mem_Ioi.mp hc
        rw [(hderiv hc).deriv]
        have hfac_nn : 0 ≤ 2 / c ^ 3 := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hfac_nn (hint_np c hc)
  · intro hK_anti
    refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · intro c hc
      exact (hderiv hc).continuousAt.continuousWithinAt
    · intro c hc
      rw [interior_Ioi] at hc
      exact (hderiv hc).differentiableAt.differentiableWithinAt
    · intro c hc
      rw [interior_Ioi] at hc
      have hc_pos : 0 < c := Set.mem_Ioi.mp hc
      rw [(hderiv hc).deriv]
      have hfac_nn : 0 ≤ 2 / c ^ 3 := by positivity
      refine mul_nonpos_of_nonneg_of_nonpos hfac_nn ?_
      have hsplit : (∫ v in (0 : ℝ)..c, (2 * v - c) * K v) =
          (∫ v in (0 : ℝ)..(c / 2), (2 * v - c) * K v) +
            ∫ v in (c / 2)..c, (2 * v - c) * K v :=
        (intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by fun_prop) 0 (c / 2))
          (Continuous.intervalIntegrable (by fun_prop) (c / 2) c)).symm
      have hrefl : (∫ v in (c / 2)..c, (2 * v - c) * K v) =
          ∫ v in (0 : ℝ)..(c / 2), (c - 2 * v) * K (c - v) := by
        have h1 := intervalIntegral.integral_comp_sub_left
          (f := fun w ↦ (2 * w - c) * K w) c (a := 0) (b := c / 2)
        have hsub1 : c - c / 2 = c / 2 := by ring
        have hsub2 : c - 0 = c := by ring
        rw [hsub1, hsub2] at h1
        rw [← h1]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have harg : 2 * (c - v) - c = c - 2 * v := by ring
        rw [harg]
      rw [hsplit, hrefl, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 (c / 2))
        (Continuous.intervalIntegrable (by fun_prop) 0 (c / 2))]
      have hzero_int : (0 : ℝ) = ∫ _ in (0 : ℝ)..(c / 2), (0 : ℝ) := by simp
      conv_rhs => rw [hzero_int]
      have hc2_nn : (0 : ℝ) ≤ c / 2 := by linarith
      have hcont_sum : Continuous fun v : ℝ ↦ (2 * v - c) * K v + (c - 2 * v) * K (c - v) := by
        fun_prop
      refine intervalIntegral.integral_mono_on hc2_nn
        (hcont_sum.intervalIntegrable 0 (c / 2))
        intervalIntegrable_const fun v hv ↦ ?_
      have hcongr : (2 * v - c) * K v + (c - 2 * v) * K (c - v) =
          (2 * v - c) * (K v - K (c - v)) := by ring
      rw [hcongr]
      have h1 : 2 * v - c ≤ 0 := by linarith [hv.2]
      have h2 : K (c - v) ≤ K v :=
        hK_anti (Set.mem_Ici.mpr hv.1) (Set.mem_Ici.mpr (by linarith [hv.2])) (by linarith [hv.2])
      exact mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr h2)

/-- Reversible environments at second order (`\label{cor:reversible}`, `\eqref{eq:revcov}`):
for any stationary irreducible reversible finite-state continuous-time Markov chain with strictly
positive invariant measure `π` and bounded nonnegative observable `f : S → ℝ`, `A_F` is
nonincreasing on `(0, ∞)`; if `f` is nonconstant, `A_F` is strictly decreasing on `(0, ∞)` and
for every `0 < c₁ < c₂` there exists `ε_* > 0` such that `w_ε(c₂) < w_ε(c₁)` for all
`0 < ε < ε_*`. -/
theorem reversible_second_order_decreasing {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible)
    {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hrev : IsReversibleMeasure Q π) (hπ_pos : ∀ x : S, 0 < π x)
    {M : ℝ} (hM : 0 < M)
    {f : S → ℝ} (hf_nonneg : ∀ x : S, 0 ≤ f x) (hf_le : ∀ x : S, f x ≤ M) :
    AntitoneOn
      (secondOrderCoeff (ctmcPathMeasure Q π) (Measure.dirac 1) (fun t ω ↦ f (ctmcProcess t ω)))
      (Set.Ioi 0) ∧
    ((∃ x y : S, f x ≠ f y) →
      StrictAntiOn
        (secondOrderCoeff (ctmcPathMeasure Q π) (Measure.dirac 1) (fun t ω ↦ f (ctmcProcess t ω)))
        (Set.Ioi 0) ∧
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ < c₂ →
        ∃ ε_star : ℝ, 0 < ε_star ∧
          ∀ {ε : ℝ}, 0 < ε → ε < ε_star →
            ε * M < 1 ∧
            meanWorkload (ctmcPathMeasure Q π) (Measure.dirac 1)
                (fun t ω ↦ f (ctmcProcess t ω)) M ε c₂ <
              meanWorkload (ctmcPathMeasure Q π) (Measure.dirac 1)
                (fun t ω ↦ f (ctmcProcess t ω)) M ε c₁) := by
  have hπ_stat : π ᵥ* Q = 0 := hrev.vecMul_eq_zero hQ
  have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
  let P := ctmcPathMeasure Q π
  let F : ℝ → (ℚ → S) → ℝ := fun t ω ↦ f (ctmcProcess t ω)
  have hF_stat : IsStationaryProcess P F := isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f
  have hF_msc : IsMeanSquareContinuous P F :=
    isMeanSquareContinuous_ctmcProcess hQ hπ_prob hπ_stat f
  obtain ⟨n, α, γ, hγ_nn, hγ_pos, hK_spec⟩ :=
    exists_spectral_covariance_of_isReversibleMeasure hQ hπ_prob hrev hπ_pos f
  let K : ℝ → ℝ := fun t ↦ cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P]
  have hK_anti : AntitoneOn K (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp [K, F]
    rw [hK_spec t₁, hK_spec t₂, abs_of_nonneg (Set.mem_Ici.mp ht₁),
      abs_of_nonneg (Set.mem_Ici.mp ht₂)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [hγ_nn k]
  obtain ⟨hvar_eq, _, _⟩ := averaged_environment_variance_eq P hM hF_stat
    (fun _ _ ↦ hf_nonneg _) (fun _ _ ↦ hf_le _)
  obtain ⟨hderiv_var, _, hanti_var⟩ := hasDerivAt_variance_averaged P hM hF_stat hF_msc
    (fun _ _ ↦ hf_nonneg _) (fun _ _ ↦ hf_le _)
  have hA_anti : AntitoneOn (secondOrderCoeff P (Measure.dirac 1) F) (Set.Ioi 0) := by
    intro c₁ hc₁ c₂ hc₂ hc₁₂
    rw [(hvar_eq hc₁).2, (hvar_eq hc₂).2]
    have hv := hanti_var hK_anti hc₁ hc₂ hc₁₂
    linarith
  refine ⟨hA_anti, ?_⟩
  rintro ⟨x₀, y₀, hxy₀⟩
  have hK0_pos : 0 < K 0 := by
    have hK0_eq : K 0 = ∑ x : S, π x * (f x - ∫ ω₁, F 0 ω₁ ∂P) ^ 2 := by
      have hmem0 : MemLp (fun ω ↦ F 0 ω) 2 P :=
        MemLp.of_bound (hF_stat.measurable_eval 0).aestronglyMeasurable M
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg (ctmcProcess 0 ω))]
            exact hf_le (ctmcProcess 0 ω))
      dsimp [K]
      rw [ProbabilityTheory.covariance_self hmem0.aemeasurable,
        ProbabilityTheory.variance_eq_sub hmem0]
      dsimp only [Pi.pow_apply]
      have h1 := integral_ctmcProcess hQ hπ_prob hπ_stat
        (fun x ↦ (f x - ∫ ω₁, F 0 ω₁ ∂P) ^ 2) 0
      have h2 := integral_ctmcProcess hQ hπ_prob hπ_stat (fun x ↦ f x ^ 2) 0
      have h3 := integral_ctmcProcess hQ hπ_prob hπ_stat f 0
      dsimp [F, P] at h1 h2 h3 ⊢
      rw [h2, h3]
      have hexp : ∀ x : S, π x * (f x - ∑ y : S, π y * f y) ^ 2 =
          π x * f x ^ 2 - 2 * (∑ y : S, π y * f y) * (π x * f x) +
            (∑ y : S, π y * f y) ^ 2 * π x := fun x ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hπ_prob.sum_eq_one]
      ring
    rw [hK0_eq]
    let m_f : ℝ := ∫ ω₁, F 0 ω₁ ∂P
    have hnot_all_zero : ∃ z : S, f z ≠ m_f := by
      by_contra hall
      push Not at hall
      exact hxy₀ ((hall x₀).trans (hall y₀).symm)
    obtain ⟨z₀, hz₀⟩ := hnot_all_zero
    exact lt_of_lt_of_le
      (mul_pos (hπ_pos z₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz₀)))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ_pos x).le (sq_nonneg (f x - m_f)))
        (Finset.mem_univ z₀))
  have hex_k₀ : ∃ k₀ : Fin n, α k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hK0_zero : K 0 = 0 := by
      dsimp [K, F]
      rw [hK_spec 0]
      simp [hall]
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_k₀
  have hγk₀ : 0 < γ k₀ := hγ_pos hIrr k₀ hk₀
  have hαk₀ : 0 < α k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  have hK_strict : StrictAntiOn K (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp [K, F]
    rw [hK_spec t₁, hK_spec t₂, abs_of_nonneg (Set.mem_Ici.mp ht₁),
      abs_of_nonneg (Set.mem_Ici.mp ht₂)]
    refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · intro k _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      nlinarith [hγ_nn k]
    · exact mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (by nlinarith)) hαk₀
  have hK_cont : Continuous K :=
    hF_stat.continuous_covariance_of_bounded hF_msc (fun t ω ↦ by
      rw [abs_of_nonneg (hf_nonneg (ctmcProcess t ω))]; exact hf_le (ctmcProcess t ω))
  have hvar_strict : StrictAntiOn (fun c : ℝ ↦ Var[averagedEnv F c; P]) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
    · intro c hc
      exact (hderiv_var hc).continuousAt.continuousWithinAt
    · intro c hc
      rw [interior_Ioi] at hc
      have hc_pos : 0 < c := Set.mem_Ioi.mp hc
      rw [(hderiv_var hc).deriv]
      refine mul_neg_of_pos_of_neg (by positivity) ?_
      have hsplit : (∫ v in (0 : ℝ)..c, (2 * v - c) * K v) =
          ∫ v in (0 : ℝ)..(c / 2), (2 * v - c) * (K v - K (c - v)) := by
        have h1 : (∫ v in (0 : ℝ)..c, (2 * v - c) * K v) =
            (∫ v in (0 : ℝ)..(c / 2), (2 * v - c) * K v) +
              ∫ v in (c / 2)..c, (2 * v - c) * K v :=
          (intervalIntegral.integral_add_adjacent_intervals
            (Continuous.intervalIntegrable (by fun_prop) 0 (c / 2))
            (Continuous.intervalIntegrable (by fun_prop) (c / 2) c)).symm
        have hrefl : (∫ v in (c / 2)..c, (2 * v - c) * K v) =
            ∫ v in (0 : ℝ)..(c / 2), (c - 2 * v) * K (c - v) := by
          have h2 := intervalIntegral.integral_comp_sub_left
            (f := fun w ↦ (2 * w - c) * K w) c (a := 0) (b := c / 2)
          have hsub1 : c - c / 2 = c / 2 := by ring
          have hsub2 : c - 0 = c := by ring
          rw [hsub1, hsub2] at h2
          rw [← h2]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          have harg : 2 * (c - v) - c = c - 2 * v := by ring
          rw [harg]
        rw [h1, hrefl, ← intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (c / 2))
          (Continuous.intervalIntegrable (by fun_prop) 0 (c / 2))]
        refine intervalIntegral.integral_congr fun v _ ↦ by ring
      rw [hsplit]
      have hzero_int : (0 : ℝ) = ∫ _ in (0 : ℝ)..(c / 2), (0 : ℝ) := by simp
      conv_rhs => rw [hzero_int]
      have hc2_pos : (0 : ℝ) < c / 2 := by linarith
      have hcont_diff : Continuous fun v : ℝ ↦ (2 * v - c) * (K v - K (c - v)) := by fun_prop
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hc2_pos hcont_diff.continuousOn continuousOn_const ?_ ?_
      · intro v hv
        have h1 : 2 * v - c ≤ 0 := by linarith [hv.2]
        have h2 : K (c - v) ≤ K v :=
          hK_anti (Set.mem_Ici.mpr hv.1.le) (Set.mem_Ici.mpr (by linarith [hv.2]))
            (by linarith [hv.2])
        exact mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr h2)
      · refine ⟨c / 4, ⟨by linarith, by linarith⟩, ?_⟩
        have h1 : 2 * (c / 4) - c < 0 := by linarith
        have h2 : K (c - c / 4) < K (c / 4) :=
          hK_strict (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
        exact mul_neg_of_neg_of_pos h1 (sub_pos.mpr h2)
  have hA_strict : StrictAntiOn (secondOrderCoeff P (Measure.dirac 1) F) (Set.Ioi 0) := by
    intro c₁ hc₁ c₂ hc₂ hc₁₂
    rw [(hvar_eq hc₁).2, (hvar_eq hc₂).2]
    linarith [hvar_strict hc₁ hc₂ hc₁₂]
  refine ⟨hA_strict, ?_⟩
  intro c₁ c₂ hc₁ hc₁₂
  let Δ : ℝ :=
    secondOrderCoeff P (Measure.dirac 1) F c₁ - secondOrderCoeff P (Measure.dirac 1) F c₂
  have hΔ : 0 < Δ := sub_pos.mpr (hA_strict hc₁ (lt_trans hc₁ hc₁₂) hc₁₂)
  let ε_star : ℝ := (2 * Δ) / (M ^ 3 + 2 * Δ * M)
  have hε_star_pos : 0 < ε_star := by dsimp [ε_star]; positivity
  refine ⟨ε_star, hε_star_pos, ?_⟩
  intro ε hε_pos hε_lt
  have hε_star_le : ε_star < 1 / M := by
    dsimp [ε_star]
    rw [div_lt_div_iff₀ (by positivity) hM]
    nlinarith [sq_pos_of_pos hM]
  have hstab : ε * M < 1 := by
    have h1 := lt_trans hε_lt hε_star_le
    rw [lt_div_iff₀ hM] at h1
    exact h1
  have hb₁ : (∫ b : ℝ, b ∂Measure.dirac 1) = 1 := by simp
  have hb₂ : (∫ b : ℝ, b ^ 2 ∂Measure.dirac 1) = 1 := by simp
  refine ⟨hstab, ?_⟩
  have hst := (signTest P (Measure.dirac 1)
    ((ae_dirac_iff measurableSet_Ici).mpr zero_le_one)
    (integrable_dirac (by norm_num)) (by simp) hε_pos.le hM
    (by simpa [hb₁] using hstab) hF_stat (fun _ _ ↦ hf_nonneg _) (fun _ _ ↦ hf_le _) c₂ c₁).2
  rw [hb₁, hb₂] at hst
  simp only [one_pow, mul_one] at hst
  exact hst hΔ hε_pos hε_lt

end Papers.arxiv_2609_25084
