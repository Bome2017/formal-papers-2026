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

public import Papers.arxiv_2609_25084.ExponentialDomination

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Polynomial Workload Moments and Cox Thinning Measurability

Extends `Papers.«arxiv-2609.25084».ExponentialDomination` to prove finiteness of all polynomial
moments `E[V̂(t)^p]` and `E[V(t)^p]` (`p : ℕ`) uniformly in the modulation speed `c`, together
with almost-sure finiteness of shifted Poisson workloads and joint `AEMeasurable` regularity of
the thinned Cox marked configuration `retainedMarkedConfig F M c`.

## Main declarations

* `Papers.«arxiv-2609.25084».integrable_fullWorkload_pow`:
  finiteness of all polynomial moments `E[V̂(t)^p]` of the dominating Poisson workload.
* `Papers.«arxiv-2609.25084».ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top`:
  almost-sure finiteness of `reichWorkloadENN ((fullMarkedConfig ω).markedShift t)` at every `t`.
* `Papers.«arxiv-2609.25084».aemeasurable_retainedMarkedConfig`:
  joint `AEMeasurable` regularity of the thinned Cox marked configuration `retainedMarkedConfig`.
* `Papers.«arxiv-2609.25084».integrable_retainedWorkload_pow`:
  uniform finiteness of all polynomial moments `E[V(t)^p]` of the Cox-arrival workload.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_25084

public section

section WorkloadMoments

/-- All polynomial moments `E[V̂(t)^p]` (`p : ℕ`) of the dominating Poisson workload are finite
at every time `t : ℝ`. -/
theorem integrable_fullWorkload_pow {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1)
    (t : ℝ) (p : ℕ) :
    Integrable (fun ω ↦ (fullWorkload t ω) ^ p) (coxMeasure P_F ν_B ρ) := by
  let P := coxMeasure P_F ν_B ρ
  have hm_W0 : Measurable (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ) := by
    have heq : (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ) =
        (fun A ↦ reichWorkloadAt A 0) ∘ fullMarkedConfig := by
      ext ω; rw [fullWorkload_def]; rfl
    rw [heq]
    exact (measurable_reichWorkloadAt 0).comp measurable_fullMarkedConfig
  have hid : IdentDistrib (fullWorkload t) (fullWorkload 0) P P := by
    have hshift := (fullWorkload_identDistrib_shift P_F ν_B ρ t).comp (measurable_pi_apply 0)
    simpa only [Function.comp_def, zero_add] using hshift
  suffices h0 : Integrable (fun ω ↦ (fullWorkload 0 ω) ^ p) P by
    exact (hid.comp (measurable_id.pow_const p)).integrable_iff.mpr h0
  obtain ⟨s', hs', hexp⟩ := integrable_exp_fullWorkload P_F ν_B hB_pos hB_supp hρ hstab
  have hC_pos : 0 < (p.factorial : ℝ) / s' ^ p := by positivity
  refine (hexp.const_mul ((p.factorial : ℝ) / s' ^ p)).mono'
    (hm_W0.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  set v := fullWorkload 0 ω
  have hv : 0 ≤ v := fullWorkload_nonneg 0 ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hv p)]
  have hterm : (s' * v) ^ p / (p.factorial : ℝ) ≤ Real.exp (s' * v) :=
    Real.pow_div_factorial_le_exp (s' * v) (mul_nonneg hs'.le hv) p
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))] at hterm
  calc v ^ p = ((p.factorial : ℝ) / s' ^ p) * (s' ^ p * v ^ p) / (p.factorial : ℝ) := by
        field_simp [hs'.ne', (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne']
    _ ≤ ((p.factorial : ℝ) / s' ^ p) * (Real.exp (s' * v) * (p.factorial : ℝ)) /
          (p.factorial : ℝ) := by
        gcongr
    _ = (p.factorial : ℝ) / s' ^ p * Real.exp (s' * v) := by
        field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos p)).ne']

/-- Almost surely under `coxMeasure P_F ν_B ρ`,
`reichWorkloadENN ((fullMarkedConfig ω).markedShift t) < ⊤` at every fixed time `t : ℝ`. -/
theorem ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) (t : ℝ) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ),
      reichWorkloadENN ((fullMarkedConfig ω).markedShift t) < ⊤ := by
  let P := coxMeasure P_F ν_B ρ
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  have hP_shift : TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω : CoxSampleSpace Ω_F ↦ (fullMarkedConfig ω).markedShift t)
      (ENNReal.ofReal ρ • (volume.prod ν_B)) := by
    have hm := hP.map (f := fun p : ℝ × ℝ ↦ (p.1 - t, p.2))
      ((measurable_sub_const' t).comp measurable_fst |>.prodMk measurable_snd)
    have hInt : ((ENNReal.ofReal ρ • (volume.prod ν_B)).markedShift t) =
        ENNReal.ofReal ρ • (volume.prod ν_B) := by
      rw [Measure.markedShift_smul, Measure.markedShift_prod,
        Measure.shift_eq_self_of_isAddRightInvariant]
    simp_rw [Measure.markedShift_def] at hInt ⊢
    rwa [hInt] at hm
  have hid : IdentDistrib
      (fun ω ↦ reichWorkloadENN ((fullMarkedConfig ω).markedShift t))
      (fun ω ↦ reichWorkloadENN (fullMarkedConfig ω)) P P :=
    (hP_shift.identDistrib hP).comp measurable_reichWorkloadENN
  have h0_lt := ae_reichWorkloadENN_fullMarkedConfig_lt_top P_F ν_B hB_pos hB_supp hρ hstab
  rw [ae_iff] at h0_lt ⊢
  have hmeas_set : MeasurableSet {x : ℝ≥0∞ | ¬ x < ⊤} :=
    (measurableSet_lt measurable_id measurable_const).compl
  have hpre1 : {ω : CoxSampleSpace Ω_F |
      ¬ reichWorkloadENN ((fullMarkedConfig ω).markedShift t) < ⊤} =
      (fun ω ↦ reichWorkloadENN ((fullMarkedConfig ω).markedShift t)) ⁻¹'
        {x : ℝ≥0∞ | ¬ x < ⊤} := rfl
  rw [hpre1, hid.measure_mem_eq hmeas_set]
  exact h0_lt

/-- Joint `AEMeasurable` property of `retainedMarkedConfig F M c` on `CoxSampleSpace Ω_F`
under `coxMeasure P_F ν_B ρ`. -/
theorem aemeasurable_retainedMarkedConfig {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ)
    {F : ℝ → Ω_F → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 < M) (hF_le : ∀ t ω, F t ω ≤ M) (c : ℝ) :
    AEMeasurable (retainedMarkedConfig F M c) (coxMeasure P_F ν_B ρ) := by
  let P_raw := (coxRawIntensity ν_B ρ).poissonLaw
  have hraw : TauCeti.Probability.IsPoissonRandomMeasure P_raw
      (id : Measure ((ℝ × ℝ) × ℝ≥0) → Measure ((ℝ × ℝ) × ℝ≥0))
      (coxRawIntensity ν_B ρ) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  let B_box (n : ℕ) : Set ((ℝ × ℝ) × ℝ≥0) :=
    (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ) ×ˢ Set.Iic 1
  have hB_meas (n : ℕ) : MeasurableSet (B_box n) :=
    (measurableSet_Ioc.prod MeasurableSet.univ).prod measurableSet_Iic
  have hB_fin_raw (n : ℕ) : ∀ᵐ ξ ∂P_raw, ξ (B_box n) < ∞ := by
    refine hraw.ae_lt_top (hB_meas n) ?_
    rw [coxRawIntensity_def, Measure.prod_apply (hB_meas n)]
    have hsec : (fun p : ℝ × ℝ ↦ TauCeti.nnvolume (Prod.mk p ⁻¹' B_box n)) =
        (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ).indicator (fun _ ↦ 1) := by
      ext ⟨t, b⟩
      by_cases htb : (t, b) ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ
      · have hpre : (Prod.mk (t, b) ⁻¹' B_box n : Set ℝ≥0) = Set.Iic 1 := by
          ext u; simp [B_box, htb]
        rw [Set.indicator_of_mem htb, hpre, TauCeti.nnvolume_Iic]; simp
      · have hpre : (Prod.mk (t, b) ⁻¹' B_box n : Set ℝ≥0) = ∅ := by
          ext u; simp [B_box, htb]
        rw [Set.indicator_of_notMem htb, hpre, measure_empty]
    rw [hsec, lintegral_indicator_const (measurableSet_Ioc.prod MeasurableSet.univ) 1, one_mul,
      smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let S_pair : Set (Ω_F × ((ℝ × ℝ) × ℝ≥0)) :=
    {q | (q.2.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * q.2.1.1) q.1 / M)}
  have hS_pair : MeasurableSet S_pair := by
    refine measurableSet_le measurable_snd.snd.coe_nnreal_ennreal ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ M)
    exact hF_meas.comp
      ((measurable_const.mul measurable_snd.fst.fst).prodMk measurable_fst)
  have hSω (ω : CoxSampleSpace Ω_F) : MeasurableSet {p | (ω.1, p) ∈ S_pair} :=
    hS_pair.preimage (measurable_const.prodMk measurable_id)
  classical
  let ξ_fin (n : ℕ) (ξ : Measure ((ℝ × ℝ) × ℝ≥0)) : Measure ((ℝ × ℝ) × ℝ≥0) :=
    if ∀ k : ℕ, ξ (B_box k) < ∞ then ξ.restrict (B_box n) else 0
  have hξ_fin_meas (n : ℕ) : Measurable (ξ_fin n) := by
    have hcond_eq : {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ∀ k : ℕ, ξ (B_box k) < ∞} =
        ⋂ k : ℕ, {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ξ (B_box k) < ∞} := by
      ext ξ; simp
    have hcond : MeasurableSet {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ∀ k : ℕ, ξ (B_box k) < ∞} := by
      rw [hcond_eq]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_lt (Measure.measurable_coe (hB_meas k)) measurable_const
    refine Measurable.ite hcond ?_ measurable_const
    refine Measure.measurable_measure.mpr fun E hE ↦ ?_
    simpa only [Measure.restrict_apply hE, Function.comp_def] using
      Measure.measurable_coe (hE.inter (hB_meas n))
  have hξ_fin_isFin (n : ℕ) (ξ : Measure ((ℝ × ℝ) × ℝ≥0)) : IsFiniteMeasure (ξ_fin n ξ) := by
    refine ⟨?_⟩
    dsimp [ξ_fin]
    split_ifs with h
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact h n
    · simp
  let A_n (n : ℕ) (ω : CoxSampleSpace Ω_F) : Measure (ℝ × ℝ) :=
    ((ξ_fin n ω.2).restrict {p | (ω.1, p) ∈ S_pair}).map Prod.fst
  have hA_n_meas (n : ℕ) : Measurable (A_n n) := by
    refine (Measure.measurable_map Prod.fst measurable_fst).comp ?_
    refine Measure.measurable_measure.mpr fun E hE ↦ ?_
    have heq : (fun ω : CoxSampleSpace Ω_F ↦ ((ξ_fin n ω.2).restrict {p | (ω.1, p) ∈ S_pair}) E) =
        fun ω ↦ ∫⁻ p, E.indicator (fun p ↦ S_pair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1, p)) p
          ∂(ξ_fin n ω.2) := by
      ext ω
      rw [Measure.restrict_apply hE, ← lintegral_indicator_one (hE.inter (hSω ω))]
      refine lintegral_congr fun p ↦ ?_
      by_cases hpE : p ∈ E <;> by_cases hpS : (ω.1, p) ∈ S_pair <;> simp [hpE, hpS]
    rw [heq]
    have hm_integrand : Measurable (fun q : CoxSampleSpace Ω_F × ((ℝ × ℝ) × ℝ≥0) ↦
        E.indicator (fun p ↦ S_pair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, p)) q.2) := by
      have hm1 : Measurable (fun q : CoxSampleSpace Ω_F × ((ℝ × ℝ) × ℝ≥0) ↦
          S_pair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2)) :=
        measurable_one.indicator (hS_pair.preimage
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact hm1.indicator (hE.preimage measurable_snd)
    let κ_sub (m : ℕ) : ProbabilityTheory.Kernel (CoxSampleSpace Ω_F) ((ℝ × ℝ) × ℝ≥0) := {
      toFun := fun ω ↦ if ξ_fin n ω.2 Set.univ ≤ (m : ℝ≥0∞) then ξ_fin n ω.2 else 0
      measurable' := Measurable.ite
        (measurableSet_le (Measure.measurable_coe MeasurableSet.univ |>.comp
          ((hξ_fin_meas n).comp measurable_snd)) measurable_const)
        ((hξ_fin_meas n).comp measurable_snd) measurable_const
    }
    have hκ_fin (m : ℕ) : ProbabilityTheory.IsFiniteKernel (κ_sub m) := by
      refine ⟨(m : ℝ≥0), ENNReal.coe_lt_top, fun ω ↦ ?_⟩
      dsimp [κ_sub]
      split_ifs with h
      · exact_mod_cast h
      · simp
    have hsup_eq : (fun ω : CoxSampleSpace Ω_F ↦ ∫⁻ p,
        E.indicator (fun p ↦ S_pair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1, p)) p
          ∂(ξ_fin n ω.2)) =
        fun ω ↦ ⨆ m : ℕ, ∫⁻ p,
          E.indicator (fun p ↦ S_pair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1, p)) p
            ∂(κ_sub m ω) := by
      ext ω
      refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
      · obtain ⟨m, hm⟩ := exists_nat_ge (ξ_fin n ω.2 Set.univ).toReal
        have hm' : ξ_fin n ω.2 Set.univ ≤ (m : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal (hξ_fin_isFin n ω.2).measure_univ_lt_top.ne]
          exact (ENNReal.ofReal_le_ofReal hm).trans (by simp)
        refine le_iSup_of_le m ?_
        by_cases hle_m : ξ_fin n ω.2 Set.univ ≤ (m : ℝ≥0∞)
        · simp [κ_sub, hle_m]
        · exact False.elim (hle_m hm')
      · by_cases hle_m : ξ_fin n ω.2 Set.univ ≤ (m : ℝ≥0∞)
        · simp [κ_sub, hle_m]
        · simp [κ_sub, hle_m]
    rw [hsup_eq]
    exact Measurable.iSup fun m ↦ hm_integrand.lintegral_kernel_prod_right' (κ := κ_sub m)
  let A_lim (ω : CoxSampleSpace Ω_F) : Measure (ℝ × ℝ) :=
    A_n 0 ω + Measure.sum fun n : ℕ ↦ A_n (n + 1) ω - A_n n ω
  have hA_lim_meas : Measurable A_lim := by
    refine (hA_n_meas 0).add (Measure.measurable_measure.mpr fun E hE ↦ ?_)
    simp_rw [Measure.sum_apply _ hE]
    refine Measurable.tsum fun n ↦ ?_
    have heq_sub : (fun ω : CoxSampleSpace Ω_F ↦ (A_n (n + 1) ω - A_n n ω) E) =
        fun ω ↦ A_n (n + 1) ω E - A_n n ω E := by
      ext ω
      exact Measure.sub_apply hE (by
        dsimp [A_n]
        refine Measure.map_mono (Measure.restrict_mono Set.Subset.rfl ?_) measurable_fst
        dsimp only [ξ_fin]
        split_ifs with h
        · exact ω.2.restrict_mono_set (Set.prod_mono (Set.prod_mono
            (Set.Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast Nat.le_succ n))
              (by exact_mod_cast Nat.le_succ n))
            (Set.Subset.rfl : (Set.univ : Set ℝ) ⊆ Set.univ))
            (Set.Subset.rfl : Set.Iic (1 : ℝ≥0) ⊆ Set.Iic 1))
        · exact le_rfl)
    rw [heq_sub]
    exact (Measure.measurable_coe hE |>.comp (hA_n_meas (n + 1))).sub
      (Measure.measurable_coe hE |>.comp (hA_n_meas n))
  refine ⟨A_lim, hA_lim_meas, ?_⟩
  have hae_fin_all : ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ), ∀ k : ℕ, ω.2 (B_box k) < ∞ := by
    have hraw_all : ∀ᵐ ξ ∂P_raw, ∀ k : ℕ, ξ (B_box k) < ∞ := ae_all_iff.mpr hB_fin_raw
    rw [ae_iff] at hraw_all ⊢
    have hmp : (coxMeasure P_F ν_B ρ).map Prod.snd = P_raw := by
      rw [coxMeasure_def]; exact MeasureTheory.measurePreserving_snd.map_eq
    have hpre : {ω : CoxSampleSpace Ω_F | ¬ ∀ k : ℕ, ω.2 (B_box k) < ∞} =
        Prod.snd ⁻¹' {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ¬ ∀ k : ℕ, ξ (B_box k) < ∞} := rfl
    have hset_compl : {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ¬ ∀ k : ℕ, ξ (B_box k) < ∞} =
        (⋂ k : ℕ, {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ξ (B_box k) < ∞})ᶜ := by
      ext ξ; simp
    have hmeas_bad : MeasurableSet {ξ : Measure ((ℝ × ℝ) × ℝ≥0) | ¬ ∀ k : ℕ, ξ (B_box k) < ∞} := by
      rw [hset_compl]
      exact (MeasurableSet.iInter fun k ↦
        measurableSet_lt (Measure.measurable_coe (hB_meas k)) measurable_const).compl
    rw [hpre, ← Measure.map_apply measurable_snd hmeas_bad, hmp]
    exact hraw_all
  filter_upwards [hae_fin_all] with ω hall
  have hξ_eq (n : ℕ) : ξ_fin n ω.2 = ω.2.restrict (B_box n) := by
    dsimp [ξ_fin]
    split_ifs
    rfl
  have hA_n_eq (n : ℕ) : A_n n ω =
      (ω.2.restrict ({p | (ω.1, p) ∈ S_pair} ∩ B_box n)).map Prod.fst := by
    dsimp [A_n]
    rw [hξ_eq n, Measure.restrict_restrict (hSω ω)]
  have hmono_A (m n : ℕ) (hmn : m ≤ n) : A_n m ω ≤ A_n n ω := by
    rw [hA_n_eq m, hA_n_eq n]
    refine Measure.map_mono (ω.2.restrict_mono_set (Set.inter_subset_inter_right _ ?_))
      measurable_fst
    exact Set.prod_mono (Set.prod_mono
      (Set.Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
      (Set.Subset.rfl : (Set.univ : Set ℝ) ⊆ Set.univ))
      (Set.Subset.rfl : Set.Iic (1 : ℝ≥0) ⊆ Set.Iic 1)
  ext E hE
  dsimp [A_lim]
  rw [add_apply, Measure.sum_apply _ hE]
  have htsum_eq : (A_n 0 ω E + ∑' n : ℕ, (A_n (n + 1) ω - A_n n ω) E) =
      ⨆ n : ℕ, A_n n ω E := by
    simp_rw [Measure.sub_apply hE (hmono_A _ _ (Nat.le_succ _))]
    rw [ENNReal.tsum_eq_iSup_nat]
    have hpart (N : ℕ) :
        A_n 0 ω E + ∑ i ∈ Finset.range N, (A_n (i + 1) ω E - A_n i ω E) = A_n N ω E := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih,
          add_tsub_cancel_of_le (hmono_A k (k + 1) (Nat.le_succ k) E)]
    rw [ENNReal.add_iSup]
    exact iSup_congr hpart
  rw [htsum_eq]
  simp_rw [hA_n_eq, Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
  have hunion_B : (⋃ n : ℕ, B_box n) = Set.univ ×ˢ Set.Iic (1 : ℝ≥0) := by
    ext ⟨⟨t, b⟩, u⟩
    simp only [B_box, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      true_and, exists_and_right]
    refine ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨?_, hu⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (|t| + 1)
    exact ⟨n, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hsub_Iic1 : {p : (ℝ × ℝ) × ℝ≥0 | (ω.1, p) ∈ S_pair} ⊆ Set.univ ×ˢ Set.Iic (1 : ℝ≥0) := by
    rintro ⟨⟨t, b⟩, u⟩ hp
    simp only [S_pair, Set.mem_ofPred_eq] at hp
    have hdiv : F (c * t) ω.1 / M ≤ 1 := (div_le_one hM).mpr (hF_le _ _)
    have hu1 : (u : ℝ≥0∞) ≤ 1 := hp.trans (by simpa using ENNReal.ofReal_le_ofReal hdiv)
    exact ⟨Set.mem_univ _, by exact_mod_cast hu1⟩
  have hinter_eq : (⋃ n : ℕ, ((Prod.fst ⁻¹' E ∩ {p | (ω.1, p) ∈ S_pair}) ∩ B_box n)) =
      Prod.fst ⁻¹' E ∩ {p | (ω.1, p) ∈ S_pair} := by
    rw [← Set.inter_iUnion, hunion_B, Set.inter_eq_left.mpr
      (Set.inter_subset_right.trans hsub_Iic1)]
  have hmono_set : Monotone fun n : ℕ ↦
      (Prod.fst ⁻¹' E ∩ {p | (ω.1, p) ∈ S_pair}) ∩ B_box n := by
    intro m n hmn
    exact Set.inter_subset_inter_right (Prod.fst ⁻¹' E ∩ {p | (ω.1, p) ∈ S_pair})
      (Set.prod_mono (Set.prod_mono
        (Set.Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
        (Set.Subset.rfl : (Set.univ : Set ℝ) ⊆ Set.univ))
        (Set.Subset.rfl : Set.Iic (1 : ℝ≥0) ⊆ Set.Iic 1))
  have hsup_eq_union : (⨆ n : ℕ, ω.2 (Prod.fst ⁻¹' E ∩ ({p | (ω.1, p) ∈ S_pair} ∩ B_box n))) =
      ω.2 (Prod.fst ⁻¹' E ∩ {p | (ω.1, p) ∈ S_pair}) := by
    have heq_assoc : (fun n : ℕ ↦ ω.2 (Prod.fst ⁻¹' E ∩ ({p | (ω.1, p) ∈ S_pair} ∩ B_box n))) =
        fun n : ℕ ↦ ω.2 ((Prod.fst ⁻¹' E ∩ {p | (ω.1, p) ∈ S_pair}) ∩ B_box n) := by
      ext n; rw [Set.inter_assoc]
    rw [heq_assoc, ← hmono_set.measure_iUnion, hinter_eq]
  rw [hsup_eq_union, retainedMarkedConfig_def, Measure.map_apply measurable_fst hE,
    Measure.restrict_apply (measurable_fst hE)]
  rfl

/-- All polynomial moments `E[V(t)^p]` (`p : ℕ`) of the Cox-arrival workload `V(t)` are finite
uniformly across all modulation speeds `c`. -/
theorem integrable_retainedWorkload_pow {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF_le : ∀ t ω, F t ω ≤ M)
    (c t : ℝ) (p : ℕ) :
    Integrable (fun ω ↦ (retainedWorkload F M c t ω) ^ p) (coxMeasure P_F ν_B (ε * M)) := by
  let P := coxMeasure P_F ν_B (ε * M)
  have hm_V : AEMeasurable (retainedWorkload F M c t : CoxSampleSpace Ω_F → ℝ) P := by
    have heq : (retainedWorkload F M c t : CoxSampleSpace Ω_F → ℝ) =
        (fun A ↦ reichWorkloadAt A t) ∘ retainedMarkedConfig F M c := by
      ext ω; rw [retainedWorkload_def]; rfl
    rw [heq]
    exact (measurable_reichWorkloadAt t).comp_aemeasurable
      (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_meas hM hF_le c)
  have hdom := integrable_fullWorkload_pow P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab t p
  have hae_fin := ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab t
  refine hdom.mono' (hm_V.pow_const p).aestronglyMeasurable ?_
  filter_upwards [hae_fin] with ω hfin
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (retainedWorkload_nonneg F M c t ω) p)]
  exact pow_le_pow_left₀ (retainedWorkload_nonneg F M c t ω)
    (retainedWorkload_le_fullWorkload hM hF_le c t ω hfin) p

end WorkloadMoments

end

end Papers.arxiv_2609_25084
