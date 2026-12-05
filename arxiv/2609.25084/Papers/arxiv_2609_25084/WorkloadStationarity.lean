/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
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

public import Papers.arxiv_2609_25084.WorkloadMoments
public import Papers.arxiv_2609_25084.ShiftedDyadicApproximation
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Time-Stationarity of the Cox-Modulated Workload Process

This module establishes time-stationarity of the Cox-modulated workload process `V(t)` and its
joint stationary distribution with the modulation intensity `F(c * t)` under
`coxMeasure P_F ν_B (ε * M)`, bridging continuous-time stationarity via coupled
acceptance-thinning (`coupling_thinProfile_bound`) and shifted dyadic step-function approximation
(`integral_Ioc_abs_shiftedDyadic_tendsto_zero`).

## Main declarations

- `retainedWorkload_pair_identDistrib`: joint stationary shift invariance of
  `(F (c * t) ω.1, retainedWorkload F M c t ω)` under `coxMeasure P_F ν_B (ε * M)`.
- `retainedWorkload_identDistrib_shift`: marginal stationary shift invariance of
  `retainedWorkload F M c t` across all times `t : ℝ`.

## Source correspondence

- `main.tex`, Section 2.1–2.3 (`\label{lem:domination}`,
  `\eqref{eq:balance}`):
  `retainedWorkload_pair_identDistrib`, `retainedWorkload_identDistrib_shift`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set BoundedContinuousFunction
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

section Stationarity

/-- Time-translation by `t` on raw marked-and-uniform point atoms
`((u, b), w) ↦ ((u - t, b), w)`. -/
def rawTimeShift (t : ℝ) (p : (ℝ × ℝ) × ℝ≥0) : (ℝ × ℝ) × ℝ≥0 :=
  ((p.1.1 - t, p.1.2), p.2)

lemma measurable_rawTimeShift (t : ℝ) : Measurable (rawTimeShift t) :=
  (((measurable_sub_const' t).comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst) |>.prodMk measurable_snd)

lemma map_rawTimeShift_poissonLaw_coxRawIntensity {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (ρ t : ℝ) :
    (coxRawIntensity ν_B ρ).poissonLaw.map
        (fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦ ξ.map (rawTimeShift t)) =
      (coxRawIntensity ν_B ρ).poissonLaw := by
  let Λ := coxRawIntensity ν_B ρ
  have hP := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hP_shift : TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw
      (fun ξ : Measure ((ℝ × ℝ) × ℝ≥0) ↦ ξ.map (rawTimeShift t)) Λ := by
    have hm := hP.map (measurable_rawTimeShift t)
    have hInt : Λ.map (rawTimeShift t) = Λ := by
      let shift1 : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - t, p.2)
      have hshift1 : Measurable shift1 :=
        (measurable_fst.sub measurable_const).prodMk measurable_snd
      have hraw_eq : rawTimeShift t = Prod.map shift1 id := rfl
      dsimp only [Λ]
      rw [coxRawIntensity_def, hraw_eq, (Measure.map_prod_map (ENNReal.ofReal ρ • (volume.prod ν_B))
        TauCeti.nnvolume hshift1 measurable_id).symm, Measure.map_id]
      congr 1
      have hms : (ENNReal.ofReal ρ • (volume.prod ν_B)).markedShift t =
          ENNReal.ofReal ρ • (volume.prod ν_B) := by
        rw [Measure.markedShift_smul, Measure.markedShift_prod,
          Measure.shift_eq_self_of_isAddRightInvariant]
      simpa only [shift1, Measure.markedShift_def] using hms
    rwa [hInt] at hm
  exact hP_shift.map_eq_poissonLaw

lemma thinProfile_markedShift (M : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (ξ : Measure ((ℝ × ℝ) × ℝ≥0)) (t : ℝ) :
    (thinProfile M g ξ).markedShift t =
      thinProfile M (fun s ↦ g (s + t)) (ξ.map (rawTimeShift t)) := by
  rw [thinProfile_def, thinProfile_def]
  ext E hE
  have hE' : MeasurableSet ((fun p : ℝ × ℝ ↦ (p.1 - t, p.2)) ⁻¹' E) :=
    (((measurable_sub_const' t).comp measurable_fst).prodMk measurable_snd) hE
  have hS : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 |
      (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g (p.1.1 + t) / M)} :=
    measurableSet_le measurable_snd.coe_nnreal_ennreal
      (ENNReal.measurable_ofReal.comp
        ((hg.comp ((measurable_add_const t).comp
          (measurable_fst.comp measurable_fst))).div_const M))
  rw [Measure.markedShift_apply t _ E, Measure.map_apply measurable_fst hE',
    Measure.restrict_apply (measurable_fst hE'), Measure.map_apply measurable_fst hE,
    Measure.restrict_apply (measurable_fst hE),
    Measure.map_apply (measurable_rawTimeShift t) ((measurable_fst hE).inter hS)]
  congr 1
  ext ⟨⟨s, b⟩, u⟩
  simp [rawTimeShift, sub_add_cancel]

lemma ae_lt_top_box_coxRawIntensity {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (ρ : ℝ) (L : ℕ) :
    ∀ᵐ ξ_raw ∂(coxRawIntensity ν_B ρ).poissonLaw,
      ξ_raw ((Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) ×ˢ Set.Iic (1 : ℝ≥0)) < ∞ := by
  let B_L : Set ((ℝ × ℝ) × ℝ≥0) :=
    (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) ×ˢ Set.Iic (1 : ℝ≥0)
  have hBL_meas : MeasurableSet B_L :=
    (measurableSet_Ioc.prod MeasurableSet.univ).prod measurableSet_Iic
  have hP := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (coxRawIntensity ν_B ρ)
  refine hP.ae_lt_top hBL_meas ?_
  rw [coxRawIntensity_def, Measure.prod_apply hBL_meas]
  have hsec : (fun p : ℝ × ℝ ↦ TauCeti.nnvolume (Prod.mk p ⁻¹' B_L)) =
      (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ).indicator (fun _ ↦ 1) := by
    ext ⟨s, b⟩
    by_cases hsb : (s, b) ∈ Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ
    · have hpre : (Prod.mk (s, b) ⁻¹' B_L : Set ℝ≥0) = Set.Iic 1 := by
        ext u; simp [B_L, hsb]
      rw [Set.indicator_of_mem hsb, hpre, TauCeti.nnvolume_Iic]; simp
    · have hpre : (Prod.mk (s, b) ⁻¹' B_L : Set ℝ≥0) = ∅ := by
        ext u; simp [B_L, hsb]
      rw [Set.indicator_of_notMem hsb, hpre, measure_empty]
  rw [hsec, lintegral_indicator_const (measurableSet_Ioc.prod MeasurableSet.univ) 1,
    one_mul, smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one,
    Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma measurable_integral_thinProfile_restrict {α : Type*} [MeasurableSpace α]
    {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    {M ε : ℝ} (hM : 0 < M)
    {G : α × ℝ → ℝ} (hG_meas : Measurable G) (hG_le : ∀ a s, G (a, s) ≤ M)
    (L : ℕ) (ψ : ℝ × ℝ →ᵇ ℝ) :
    Measurable fun a : α ↦ ∫ ξ_raw, ψ (G (a, 0), reichWorkload
      ((thinProfile M (fun s ↦ G (a, s)) ξ_raw).restrict
        (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂(coxRawIntensity ν_B (ε * M)).poissonLaw := by
  classical
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  let B_L : Set ((ℝ × ℝ) × ℝ≥0) :=
    (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) ×ˢ Set.Iic (1 : ℝ≥0)
  have hBL_meas : MeasurableSet B_L :=
    (measurableSet_Ioc.prod MeasurableSet.univ).prod measurableSet_Iic
  let A_fin (q : α × Measure ((ℝ × ℝ) × ℝ≥0)) : Measure (ℝ × ℝ) :=
    (thinProfile M (fun s ↦ G (q.1, s)) (if q.2 B_L < ∞ then q.2 else 0)).restrict
      (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)
  have hA_fin_meas : Measurable A_fin := by
    refine Measure.measurable_measure.mpr fun E hE ↦ ?_
    have hEL : MeasurableSet (E ∩ Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) :=
      hE.inter (measurableSet_Ioc.prod MeasurableSet.univ)
    let S_q : Set ((α × Measure ((ℝ × ℝ) × ℝ≥0)) × ((ℝ × ℝ) × ℝ≥0)) :=
      {z | z.2.1 ∈ E ∩ Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ ∧
        (z.2.2 : ℝ≥0∞) ≤ ENNReal.ofReal (G (z.1.1, z.2.1.1) / M)}
    have hSq : MeasurableSet S_q :=
      (hEL.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd).coe_nnreal_ennreal
          (ENNReal.measurable_ofReal.comp ((hG_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp (measurable_fst.comp measurable_snd)))).div_const M)))
    have hres_meas : Measurable fun q : α × Measure ((ℝ × ℝ) × ℝ≥0) ↦ q.2.restrict B_L := by
      refine Measure.measurable_measure.mpr fun F hF ↦ ?_
      simpa only [Measure.restrict_apply hF, Function.comp_def] using
        (Measure.measurable_coe (hF.inter hBL_meas)).comp measurable_snd
    let κ_m (m : ℕ) : ProbabilityTheory.Kernel
        (α × Measure ((ℝ × ℝ) × ℝ≥0)) ((ℝ × ℝ) × ℝ≥0) := {
      toFun := fun q ↦ if q.2 B_L ≤ (m : ℝ≥0∞) then q.2.restrict B_L else 0
      measurable' := Measurable.ite
        (measurableSet_le ((Measure.measurable_coe hBL_meas).comp measurable_snd) measurable_const)
        hres_meas measurable_const
    }
    have hκ_fin (m : ℕ) : ProbabilityTheory.IsFiniteKernel (κ_m m) := by
      refine ⟨(m : ℝ≥0), ENNReal.coe_lt_top, fun q ↦ ?_⟩
      dsimp [κ_m]; split_ifs with h
      · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact_mod_cast h
      · simp
    have hsup : (fun q ↦ A_fin q E) = fun q ↦
        ⨆ m : ℕ, ∫⁻ p, S_q.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, p) ∂(κ_m m q) := by
      ext q
      dsimp [A_fin]
      rw [Measure.restrict_apply hE, thinProfile_def, Measure.map_apply measurable_fst hEL,
        Measure.restrict_apply (measurable_fst hEL)]
      have heq_set : Prod.fst ⁻¹' (E ∩ Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) ∩
          {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (G (q.1, p.1.1) / M)} =
          {p | (q, p) ∈ S_q} := rfl
      rw [heq_set]
      have hsub_BL : {p : (ℝ × ℝ) × ℝ≥0 | (q, p) ∈ S_q} ⊆ B_L := by
        rintro ⟨⟨s, b⟩, u⟩ ⟨⟨_, hsL1⟩, hu⟩
        have hu1 : (u : ℝ≥0∞) ≤ 1 :=
          hu.trans (by simpa using ENNReal.ofReal_le_ofReal ((div_le_one hM).mpr (hG_le q.1 s)))
        exact ⟨⟨hsL1.1, Set.mem_univ _⟩, by exact_mod_cast hu1⟩
      have hind_eq : (fun p : (ℝ × ℝ) × ℝ≥0 ↦ S_q.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, p)) =
          {p : (ℝ × ℝ) × ℝ≥0 | (q, p) ∈ S_q}.indicator 1 := by
        ext p
        rw [Set.indicator_apply, Set.indicator_apply]
        by_cases hp : (q, p) ∈ S_q <;> simp [hp]
      have hSq_q : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 | (q, p) ∈ S_q} :=
        hSq.preimage (measurable_const.prodMk measurable_id)
      have hlin_ind (m : ℕ) :
          (∫⁻ p, {p : (ℝ × ℝ) × ℝ≥0 | (q, p) ∈ S_q}.indicator 1 p ∂(κ_m m q)) =
            (κ_m m q) {p : (ℝ × ℝ) × ℝ≥0 | (q, p) ∈ S_q} :=
        lintegral_indicator_one hSq_q
      simp_rw [hind_eq, hlin_ind]
      dsimp [κ_m]
      refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
      · split_ifs with hlt
        · obtain ⟨m, hm⟩ := exists_nat_ge (q.2 B_L).toReal
          have hm' : q.2 B_L ≤ (m : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hlt.ne]
            exact (ENNReal.ofReal_le_ofReal hm).trans (by simp)
          refine le_iSup_of_le m ?_
          split_ifs
          rw [Measure.restrict_apply hSq_q, Set.inter_eq_left.mpr hsub_BL]
        · simp
      · split_ifs with hle_m hlt
        · rw [Measure.restrict_apply hSq_q, Set.inter_eq_left.mpr hsub_BL]
        · exact False.elim (hlt (lt_of_le_of_lt hle_m ENNReal.coe_lt_top))
        · simp
        · simp
    rw [hsup]
    exact Measurable.iSup fun m ↦
      (measurable_one.indicator hSq).lintegral_kernel_prod_right' (κ := κ_m m)
  have hjoint_meas : Measurable (fun q : α × Measure ((ℝ × ℝ) × ℝ≥0) ↦
      ψ (G (q.1, 0), reichWorkload (A_fin q))) :=
    ψ.continuous.measurable.comp
      ((hG_meas.comp (measurable_fst.prodMk measurable_const)).prodMk
        (measurable_reichWorkload.comp hA_fin_meas))
  have heq_ae : (fun a : α ↦ ∫ ξ_raw, ψ (G (a, 0), reichWorkload
        ((thinProfile M (fun s ↦ G (a, s)) ξ_raw).restrict
          (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂P_raw) =
      fun a : α ↦ ∫ ξ_raw, ψ (G (a, 0), reichWorkload (A_fin (a, ξ_raw))) ∂P_raw := by
    ext a
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top_box_coxRawIntensity (ν_B := ν_B) (ε * M) L] with ξ_raw hfin
    dsimp [A_fin, B_L]
    split_ifs
    rfl
  rw [heq_ae]
  exact hjoint_meas.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_thinProfile_of_measurable {M : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (thinProfile M g) := by
  rw [funext fun ξ_raw ↦ thinProfile_def M g ξ_raw]
  refine (Measure.measurable_map Prod.fst measurable_fst).comp ?_
  have hS : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 |
      (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g p.1.1 / M)} :=
    measurableSet_le measurable_snd.coe_nnreal_ennreal
      (ENNReal.measurable_ofReal.comp
        ((hg.comp (measurable_fst.comp measurable_fst)).div_const M))
  refine Measure.measurable_measure.mpr fun E hE ↦ ?_
  simpa only [Measure.restrict_apply hE, Function.comp_def] using
    Measure.measurable_coe (hE.inter hS)

private def shiftedStepApprox (n : ℕ) (θ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then g 0 else g (shiftedDyadicPoint n θ s)

private lemma measurable_shiftedStepApprox (n : ℕ) (θ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (shiftedStepApprox n θ g) := by
  unfold shiftedStepApprox
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (hg.comp (measurable_shiftedDyadicPoint_snd n θ))

private lemma ae_reichWorkloadENN_raw_lt_top
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1) :
    ∀ᵐ ξ_raw ∂(coxRawIntensity ν_B (ε * M)).poissonLaw,
      reichWorkloadENN
        ((ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst) < ⊤ := by
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  have hae := ae_reichWorkloadENN_fullMarkedConfig_lt_top
    (Measure.dirac ()) ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab
  have hmeas_q : MeasurableSet {q : CoxSampleSpace Unit |
      ¬ reichWorkloadENN (fullMarkedConfig q) < ⊤} :=
    (measurableSet_lt (measurable_reichWorkloadENN.comp measurable_fullMarkedConfig)
      measurable_const).compl
  rw [ae_iff] at hae ⊢
  have h0 : ((Measure.dirac ()).prod P_raw)
      {q : CoxSampleSpace Unit | ¬ reichWorkloadENN (fullMarkedConfig q) < ⊤} = 0 := hae
  rw [Measure.prod_apply hmeas_q, lintegral_dirac] at h0
  have hset : {ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) |
      ¬ reichWorkloadENN
        ((ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst) < ⊤} =
      Prod.mk () ⁻¹' {q : CoxSampleSpace Unit |
        ¬ reichWorkloadENN (fullMarkedConfig q) < ⊤} := by
    ext ξ_raw
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, fullMarkedConfig_def]
  rw [hset]
  exact h0

private lemma thinProfile_integral_tendsto_Ioc
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    (ψ : ℝ × ℝ →ᵇ ℝ) {g : ℝ → ℝ} (hg : Measurable g) (hg_le : ∀ s, g s ≤ M) :
    Tendsto (fun L : ℕ ↦ ∫ ξ_raw, ψ (g 0, reichWorkload
        ((thinProfile M g ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw) atTop
      (𝓝 (∫ ξ_raw, ψ (g 0, reichWorkload (thinProfile M g ξ_raw))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw)) := by
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  let C := ‖ψ‖
  have hψ_bound : ∀ p : ℝ × ℝ, |ψ p| ≤ C := fun p ↦ by
    rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm p
  have hae_raw_fin :=
    ae_reichWorkloadENN_raw_lt_top ν_B hB_pos hB_supp hε hM hstab
  have hI_L_meas (L : ℕ) :
      Measurable fun ξ_raw ↦ ψ (g 0, reichWorkload
        ((thinProfile M g ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) := by
    have hres_L : Measurable fun A : Measure (ℝ × ℝ) ↦
        A.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) := by
      refine Measure.measurable_measure.mpr fun E hE ↦ ?_
      simpa only [Measure.restrict_apply hE, Function.comp_def] using
        Measure.measurable_coe (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ))
    exact ψ.continuous.measurable.comp (measurable_const.prodMk
      (measurable_reichWorkload.comp (hres_L.comp (measurable_thinProfile_of_measurable hg))))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun L ↦ (hI_L_meas L).aestronglyMeasurable) (integrable_const C)
    (fun L ↦ Eventually.of_forall fun ξ_raw ↦ hψ_bound _) ?_
  filter_upwards [hae_raw_fin] with ξ_raw hfin
  have hle_raw : thinProfile M g ξ_raw ≤
      (ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst := by
    rw [thinProfile_def]
    refine Measure.map_mono (Measure.restrict_mono_set ξ_raw fun p hp ↦ ?_) measurable_fst
    have hp' : (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (g p.1.1 / M) := hp
    exact hp'.trans (by simpa using ENNReal.ofReal_le_ofReal ((div_le_one hM).mpr (hg_le p.1.1)))
  let A := thinProfile M g ξ_raw
  have hfin_g : reichWorkloadENN A < ⊤ :=
    lt_of_le_of_lt (reichWorkloadENN_mono hle_raw) hfin
  have hA_tendsto := tendsto_reichWorkload_restrict_Ioc hfin_g
  have hIoc_eq (L : ℕ) :
      reichWorkload (A.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)) =
      reichWorkload (A.restrict (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)) := by
    rw [reichWorkload_apply, reichWorkload_apply, ← reichWorkloadENN_restrict_Iic_zero,
      Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ)]
    congr 3
    ext ⟨s, b⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (Nat.cast_nonneg L)⟩⟩
  change Tendsto (fun L : ℕ ↦ ψ (g 0, reichWorkload
      (A.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))) atTop
    (𝓝 (ψ (g 0, reichWorkload A)))
  simp_rw [hIoc_eq]
  exact (ψ.continuous.tendsto (g 0, reichWorkload A)).comp
    (tendsto_const_nhds.prodMk_nhds hA_tendsto)

private lemma thinProfile_integral_Ioc_sub_le (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) (ψ : ℝ × ℝ →ᵇ ℝ) (L : ℕ)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁_nn : ∀ s, 0 ≤ g₁ s) (hg₁_le : ∀ s, g₁ s ≤ M)
    (hg₂_nn : ∀ s, 0 ≤ g₂ s) (hg₂_le : ∀ s, g₂ s ≤ M) (hg0 : g₁ 0 = g₂ 0) :
    |(∫ ξ_raw, ψ (g₁ 0, reichWorkload
        ((thinProfile M g₁ ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw) -
      ∫ ξ_raw, ψ (g₂ 0, reichWorkload
        ((thinProfile M g₂ ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw| ≤
      2 * ‖ψ‖ * ε * ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ), |g₁ s - g₂ s| := by
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  let Φ : Measure (ℝ × ℝ) → ℝ := fun A ↦
    ψ (g₁ 0, reichWorkload (A.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
  have hres_L : Measurable fun A : Measure (ℝ × ℝ) ↦
      A.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) := by
    refine Measure.measurable_measure.mpr fun E hE ↦ ?_
    simpa only [Measure.restrict_apply hE, Function.comp_def] using
      Measure.measurable_coe (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ))
  have hΦ_meas : Measurable Φ :=
    ψ.continuous.measurable.comp (measurable_const.prodMk (measurable_reichWorkload.comp hres_L))
  have hΦ_loc : ∀ A, Φ (A.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)) = Φ A := fun A ↦ by
    dsimp [Φ]
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ), Set.inter_self]
  have h2 : (∫ ξ_raw, ψ (g₂ 0, reichWorkload
      ((thinProfile M g₂ ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂P_raw) =
      ∫ ξ_raw, Φ (thinProfile M g₂ ξ_raw) ∂P_raw := by
    dsimp [Φ]; simp only [hg0]
  rw [h2]
  exact coupling_thinProfile_bound hM hε hg₁ hg₂ hg₁_nn hg₁_le hg₂_nn hg₂_le
    hΦ_meas (norm_nonneg ψ) (fun A ↦ by rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _)
    hΦ_loc

private lemma cox_pair_integral_eq_fubini {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_le : ∀ t ω, F t ω ≤ M) (c s₀ : ℝ) (ψ : ℝ × ℝ →ᵇ ℝ) :
    ∫ ω, ψ (F (c * s₀) ω.1, retainedWorkload F M c s₀ ω) ∂(coxMeasure P_F ν_B (ε * M)) =
      ∫ ω₁, ∫ ξ_raw, ψ (F (c * s₀) ω₁,
        reichWorkload (thinProfile M (fun s ↦ F (c * (s + s₀)) ω₁) ξ_raw))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw ∂P_F := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  have hm_pair : AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
      (F (c * s₀) ω.1, retainedWorkload F M c s₀ ω)) P := by
    refine ((hF_stat.measurable_eval (c * s₀)).comp measurable_fst).aemeasurable.prodMk ?_
    have heq : (retainedWorkload F M c s₀ : CoxSampleSpace Ω_F → ℝ) =
        (fun A ↦ reichWorkloadAt A s₀) ∘ retainedMarkedConfig F M c := rfl
    rw [heq]
    exact (measurable_reichWorkloadAt s₀).comp_aemeasurable
      (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c)
  have hm_fub : Integrable (fun ω : CoxSampleSpace Ω_F ↦
      ψ (F (c * s₀) ω.1, retainedWorkload F M c s₀ ω)) (P_F.prod P_raw) :=
    Integrable.of_bound (ψ.continuous.aestronglyMeasurable.comp_aemeasurable hm_pair) ‖ψ‖
      (Eventually.of_forall fun ω ↦ ψ.norm_coe_le_norm _)
  rw [coxMeasure_def, integral_prod _ hm_fub]
  refine integral_congr_ae (Eventually.of_forall fun ω₁ ↦ ?_)
  dsimp only
  have hg_meas0 : Measurable fun s ↦ F (c * s) ω₁ :=
    hF_stat.measurable.comp ((measurable_const.mul measurable_id).prodMk measurable_const)
  have hshift_eq : (fun ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) ↦
      ψ (F (c * s₀) ω₁, retainedWorkload F M c s₀ (ω₁, ξ_raw))) =
      (fun ξ_raw ↦ ψ (F (c * s₀) ω₁,
        reichWorkload (thinProfile M (fun s ↦ F (c * (s + s₀)) ω₁) ξ_raw))) ∘
        (fun ξ_raw ↦ ξ_raw.map (rawTimeShift s₀)) := by
    ext ξ_raw
    simp only [Function.comp_def, retainedWorkload_def, reichWorkloadAt_apply,
      retainedMarkedConfig_eq_thinProfile, thinProfile_markedShift M hg_meas0]
  have hmeas_inner : Measurable fun ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0) ↦
      ψ (F (c * s₀) ω₁,
        reichWorkload (thinProfile M (fun s ↦ F (c * (s + s₀)) ω₁) ξ_raw)) :=
    ψ.continuous.measurable.comp (measurable_const.prodMk
      (measurable_reichWorkload.comp (measurable_thinProfile_of_measurable
        (hF_stat.measurable.comp
          ((measurable_const.mul (measurable_id.add measurable_const)).prodMk measurable_const)))))
  rw [hshift_eq]
  have hmap_int : ∫ ξ_raw, ((fun η ↦ ψ (F (c * s₀) ω₁,
      reichWorkload (thinProfile M (fun s ↦ F (c * (s + s₀)) ω₁) η))) ∘
      (fun ξ_raw ↦ ξ_raw.map (rawTimeShift s₀))) ξ_raw ∂P_raw =
      ∫ η, ψ (F (c * s₀) ω₁,
        reichWorkload (thinProfile M (fun s ↦ F (c * (s + s₀)) ω₁) η))
        ∂(P_raw.map (fun ξ_raw ↦ ξ_raw.map (rawTimeShift s₀))) :=
    (integral_map (Measure.measurable_map _ (measurable_rawTimeShift s₀)).aemeasurable
      hmeas_inner.aestronglyMeasurable).symm
  rw [hmap_int, map_rawTimeShift_poissonLaw_coxRawIntensity]

private lemma cox_stepApprox_integral_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F)
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_le : ∀ t ω, F t ω ≤ M) (c t : ℝ) (ψ : ℝ × ℝ →ᵇ ℝ) (L n : ℕ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ ω₁, ∫ ξ_raw, ψ (shiftedStepApprox n θ (fun s ↦ F (c * (s + t)) ω₁) 0,
        reichWorkload
          ((thinProfile M (shiftedStepApprox n θ (fun s ↦ F (c * (s + t)) ω₁)) ξ_raw).restrict
            (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw ∂P_F) =
      ∫ ω₁, ∫ ξ_raw, ψ (shiftedStepApprox n θ (fun s ↦ F (c * s) ω₁) 0,
        reichWorkload ((thinProfile M (shiftedStepApprox n θ (fun s ↦ F (c * s) ω₁)) ξ_raw).restrict
          (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw ∂P_F := by
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  let I_L (g : ℝ → ℝ) : ℝ :=
    ∫ ξ_raw, ψ (g 0, reichWorkload
      ((thinProfile M g ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂P_raw
  let K_bound : ℤ := (2 * (L : ℤ) + 2) * (2 ^ n : ℤ) + 2
  let K_fin : Finset ℤ := Finset.Icc (-K_bound) K_bound
  let S_grid : Finset ℝ :=
    insert 0 (K_fin.image fun k : ℤ ↦
      c * (θ * (1 / 2 : ℝ) ^ n + (k : ℝ) * (1 / 2 : ℝ) ^ n))
  have hstep_det (g₁ g₂ : ℝ → ℝ) (hagree : ∀ x ∈ S_grid, g₁ x = g₂ x) :
      I_L (shiftedStepApprox n θ (fun s ↦ g₁ (c * s))) =
        I_L (shiftedStepApprox n θ (fun s ↦ g₂ (c * s))) := by
    have h0 : shiftedStepApprox n θ (fun s ↦ g₁ (c * s)) 0 =
        shiftedStepApprox n θ (fun s ↦ g₂ (c * s)) 0 := by
      simp only [shiftedStepApprox, ↓reduceIte, mul_zero]
      exact hagree 0 (Finset.mem_insert_self _ _)
    have hIoc : ∀ s ∈ Set.Ioc (-(L : ℝ)) (L : ℝ),
        shiftedStepApprox n θ (fun u ↦ g₁ (c * u)) s =
          shiftedStepApprox n θ (fun u ↦ g₂ (c * u)) s := by
      intro s hs
      dsimp [shiftedStepApprox]
      split_ifs with hs0
      · simpa [shiftedStepApprox] using h0
      · obtain ⟨k, hk_eq⟩ : ∃ k : ℤ,
            shiftedDyadicPoint n θ s =
              θ * (1 / 2 : ℝ) ^ n + (k : ℝ) * (1 / 2 : ℝ) ^ n := by
          refine ⟨⌊s * (2 : ℝ) ^ n - θ⌋, ?_⟩
          simp only [shiftedDyadicPoint_def, one_div, inv_pow]; ring
        have hk_mem : k ∈ K_fin := by
          have hmem_Ioc := shiftedDyadicPoint_mem_Ioc n θ s
          rw [hk_eq] at hmem_Ioc
          have h2n_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
          have hinv : ((1 / 2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n := by
            rw [one_div, inv_pow, inv_inv]
          have hlow : -(L : ℝ) - 1 ≤ (θ + (k : ℝ)) * (1 / 2 : ℝ) ^ n := by
            have h1 : s - (1 / 2 : ℝ) ^ n < (θ + (k : ℝ)) * (1 / 2 : ℝ) ^ n := by
              linarith [hmem_Ioc.1]
            have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith [hs.1]
          have hhigh : (θ + (k : ℝ)) * (1 / 2 : ℝ) ^ n ≤ (L : ℝ) := by
            linarith [hmem_Ioc.2, hs.2]
          have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have hk_low : (-K_bound : ℝ) ≤ (k : ℝ) := by
            have hmul : (-(L : ℝ) - 1) * (2 : ℝ) ^ n ≤ θ + (k : ℝ) := by
              calc (-(L : ℝ) - 1) * (2 : ℝ) ^ n
                  = (-(L : ℝ) - 1) * ((1 / 2 : ℝ) ^ n)⁻¹ := by rw [hinv]
                _ ≤ ((θ + (k : ℝ)) * (1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n)⁻¹ := by gcongr
                _ = θ + (k : ℝ) := mul_inv_cancel_right₀ h2n_pos.ne' _
            dsimp [K_bound]; push_cast; nlinarith
          have hk_high : (k : ℝ) ≤ (K_bound : ℝ) := by
            have hmul : θ + (k : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ n := by
              calc θ + (k : ℝ)
                  = ((θ + (k : ℝ)) * (1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n)⁻¹ :=
                    (mul_inv_cancel_right₀ h2n_pos.ne' _).symm
                _ ≤ (L : ℝ) * ((1 / 2 : ℝ) ^ n)⁻¹ := by gcongr
                _ = (L : ℝ) * (2 : ℝ) ^ n := by rw [hinv]
            dsimp [K_bound]; push_cast; nlinarith
          exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hk_low, by exact_mod_cast hk_high⟩
        rw [hk_eq]
        exact hagree _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩))
    have hd_zero : ∀ ξ_raw : Measure ((ℝ × ℝ) × ℝ≥0),
        (thinProfile M (shiftedStepApprox n θ (fun u ↦ g₁ (c * u))) ξ_raw).restrict
          (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) =
        (thinProfile M (shiftedStepApprox n θ (fun u ↦ g₂ (c * u))) ξ_raw).restrict
          (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) := by
      intro ξ_raw
      rw [thinProfile_def, thinProfile_def]
      ext E hE
      have hEL : MeasurableSet (E ∩ Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ) :=
        hE.inter (measurableSet_Ioc.prod MeasurableSet.univ)
      rw [Measure.restrict_apply hE, Measure.map_apply measurable_fst hEL,
        Measure.restrict_apply (measurable_fst hEL), Measure.restrict_apply hE,
        Measure.map_apply measurable_fst hEL, Measure.restrict_apply (measurable_fst hEL)]
      congr 1
      ext ⟨⟨s, b⟩, u⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨hsE, hsL⟩, hu⟩ ↦ ⟨⟨hsE, hsL⟩, ?_⟩,
        fun ⟨⟨hsE, hsL⟩, hu⟩ ↦ ⟨⟨hsE, hsL⟩, ?_⟩⟩
      · rwa [← hIoc s hsL]
      · rwa [hIoc s hsL]
    dsimp only [I_L]
    refine integral_congr_ae (Eventually.of_forall fun ξ_raw ↦ ?_)
    dsimp only
    rw [h0]
    congr 3
    exact hd_zero ξ_raw
  let G_fin (q : (S_grid → ℝ) × ℝ) : ℝ :=
    min M (shiftedStepApprox n θ (fun u ↦ if h : c * u ∈ S_grid then q.1 ⟨c * u, h⟩ else 0) q.2)
  have hG_fin_meas : Measurable G_fin := by
    have hraw_m : Measurable (fun q : (S_grid → ℝ) × ℝ ↦
        if h : c * q.2 ∈ S_grid then q.1 ⟨c * q.2, h⟩ else 0) := by
      have heq : (fun q : (S_grid → ℝ) × ℝ ↦
          if h : c * q.2 ∈ S_grid then q.1 ⟨c * q.2, h⟩ else 0) =
          fun q ↦ ∑ x ∈ S_grid.attach, if c * q.2 = x.1 then q.1 x else 0 := by
        ext ⟨v, s⟩
        by_cases hcs : c * s ∈ S_grid
        · simp only [hcs, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨c * s, hcs⟩]
          · simp
          · intro x _ hx
            have hne : c * s ≠ x.1 := fun he ↦ hx (Subtype.ext he.symm)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_attach _ _))
        · simp only [hcs, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hne : c * s ≠ x.1 := fun he ↦ hcs (he ▸ x.2)
          simp [hne]
      rw [heq]
      refine Finset.measurable_sum _ fun x _ ↦ ?_
      exact Measurable.ite
        (measurableSet_eq_fun (measurable_const.mul measurable_snd) measurable_const)
        ((measurable_pi_apply x).comp measurable_fst) measurable_const
    refine measurable_const.min ?_
    have hswap : (fun q : (S_grid → ℝ) × ℝ ↦ shiftedStepApprox n θ (fun u ↦
        if h : c * u ∈ S_grid then q.1 ⟨c * u, h⟩ else 0) q.2) =
        fun q ↦ if q.2 = 0 then (if h : c * 0 ∈ S_grid then q.1 ⟨c * 0, h⟩ else 0)
          else (if h : c * shiftedDyadicPoint n θ q.2 ∈ S_grid then
            q.1 ⟨c * shiftedDyadicPoint n θ q.2, h⟩ else 0) := rfl
    rw [hswap]
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (hraw_m.comp (measurable_fst.prodMk measurable_const))
      (hraw_m.comp (measurable_fst.prodMk
        ((measurable_shiftedDyadicPoint n).comp (measurable_const.prodMk measurable_snd))))
  let Ψ_fin : (S_grid → ℝ) → ℝ := fun v ↦
    ∫ ξ_raw, ψ (G_fin (v, 0), reichWorkload
      ((thinProfile M (fun s ↦ G_fin (v, s)) ξ_raw).restrict
        (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂P_raw
  have hΨ_fin_meas : Measurable Ψ_fin :=
    measurable_integral_thinProfile_restrict hM hG_fin_meas (fun _ _ ↦ min_le_left _ _) L ψ
  have hΨ_fin_apply {g : ℝ → ℝ} (hg_le : ∀ s, g s ≤ M) :
      I_L (shiftedStepApprox n θ (fun s ↦ g (c * s))) = Ψ_fin (fun x : S_grid ↦ g x.1) := by
    have hg_fin_eq : (fun s ↦ G_fin (fun x : S_grid ↦ g x.1, s)) =
        shiftedStepApprox n θ (fun s ↦ if h : c * s ∈ S_grid then g (c * s) else 0) := by
      ext s
      dsimp [G_fin]
      have hM' :
          shiftedStepApprox n θ (fun u ↦ if h : c * u ∈ S_grid then g (c * u) else 0) s ≤ M := by
        dsimp [shiftedStepApprox]; split_ifs <;> first | exact hg_le _ | exact hM.le
      rw [min_eq_right]
      exact hM'
    rw [hstep_det (fun u ↦ g u)
      (fun u ↦ if h : u ∈ S_grid then g u else 0) (fun u hu ↦ by simp [hu])]
    dsimp [Ψ_fin, I_L]
    simp only [dite_eq_ite] at hg_fin_eq ⊢
    simp_rw [hg_fin_eq]
    rw [← congrFun hg_fin_eq 0]
  have heq_s (s₀ : ℝ) :
      (fun ω₁ : Ω_F ↦ I_L (shiftedStepApprox n θ (fun s ↦ F (c * (s + s₀)) ω₁))) =
        Ψ_fin ∘ (fun ω₁ (x : S_grid) ↦ F (x.1 + c * s₀) ω₁) := by
    ext ω₁
    have h1 : (fun s ↦ F (c * (s + s₀)) ω₁) =
        fun s ↦ (fun u ↦ F (u + c * s₀) ω₁) (c * s) := by
      ext s; ring_nf
    dsimp only [Function.comp_def]
    rw [h1]
    exact hΨ_fin_apply (g := fun u ↦ F (u + c * s₀) ω₁) (fun u ↦ hF_le _ ω₁)
  have heq_s0 :
      (fun ω₁ : Ω_F ↦ I_L (shiftedStepApprox n θ (fun s ↦ F (c * s) ω₁))) =
        Ψ_fin ∘ (fun ω₁ (x : S_grid) ↦ F (x.1 + c * 0) ω₁) := by
    simpa only [add_zero] using heq_s 0
  change (∫ ω₁, I_L (shiftedStepApprox n θ (fun s ↦ F (c * (s + t)) ω₁)) ∂P_F) =
    ∫ ω₁, I_L (shiftedStepApprox n θ (fun s ↦ F (c * s) ω₁)) ∂P_F
  rw [heq_s t, heq_s0]
  have hid_grid : IdentDistrib (fun ω₁ (x : S_grid) ↦ F (x.1 + c * t) ω₁)
      (fun ω₁ (x : S_grid) ↦ F (x.1 + c * 0) ω₁) P_F P_F := by
    have hid_t : IdentDistrib (fun ω₁ (x : S_grid) ↦ F (x.1 + c * t) ω₁)
        (fun ω₁ (x : S_grid) ↦ F x.1 ω₁) P_F P_F :=
      (hF_stat.identDistrib_shift (c * t)).comp
        (Measurable.of_eval fun x : S_grid ↦ measurable_pi_apply x.1)
    simpa only [mul_zero, add_zero] using hid_t
  change ∫ ω₁, Ψ_fin (fun x : S_grid ↦ F (x.1 + c * t) ω₁) ∂P_F =
    ∫ ω₁, Ψ_fin (fun x : S_grid ↦ F (x.1 + c * 0) ω₁) ∂P_F
  rw [← integral_map hid_grid.aemeasurable_fst hΨ_fin_meas.aestronglyMeasurable,
    ← integral_map hid_grid.aemeasurable_snd hΨ_fin_meas.aestronglyMeasurable,
    hid_grid.map_eq]

private lemma cox_stepApprox_avg_tendsto {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c s₀ : ℝ) (ψ : ℝ × ℝ →ᵇ ℝ) (L : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1,
      ∫ ω₁, ∫ ξ_raw, ψ (shiftedStepApprox n θ (fun s ↦ F (c * (s + s₀)) ω₁) 0,
        reichWorkload
          ((thinProfile M (shiftedStepApprox n θ (fun s ↦ F (c * (s + s₀)) ω₁)) ξ_raw).restrict
            (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw ∂P_F) atTop
      (𝓝 (∫ ω₁, ∫ ξ_raw, ψ (F (c * (0 + s₀)) ω₁,
        reichWorkload ((thinProfile M (fun s ↦ F (c * (s + s₀)) ω₁) ξ_raw).restrict
          (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ)))
        ∂(coxRawIntensity ν_B (ε * M)).poissonLaw ∂P_F)) := by
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  let C := ‖ψ‖
  have hψ_bound : ∀ p : ℝ × ℝ, |ψ p| ≤ C := fun p ↦ by
    rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm p
  let I_L (h : ℝ → ℝ) : ℝ :=
    ∫ ξ_raw, ψ (h 0, reichWorkload
      ((thinProfile M h ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂P_raw
  let g (ω₁ : Ω_F) (s : ℝ) : ℝ := F (c * (s + s₀)) ω₁
  have hg_joint : Measurable (Function.uncurry g) :=
    hF_stat.measurable.comp
      ((measurable_const.mul (measurable_snd.add measurable_const)).prodMk measurable_fst)
  have hg_meas (ω₁ : Ω_F) : Measurable (g ω₁) :=
    hg_joint.comp (measurable_const.prodMk measurable_id)
  have hstep_le (n : ℕ) (θ : ℝ) (ω₁ : Ω_F) (s : ℝ) :
      shiftedStepApprox n θ (g ω₁) s ≤ M := by
    dsimp [shiftedStepApprox, g]; split_ifs <;> exact hF_le _ ω₁
  have hstep_joint_meas (n : ℕ) (θ : ℝ) :
      Measurable (fun q : Ω_F × ℝ ↦ shiftedStepApprox n θ (g q.1) q.2) := by
    have hswap : (fun q : Ω_F × ℝ ↦ shiftedStepApprox n θ (g q.1) q.2) =
        fun q ↦ if q.2 = 0 then g q.1 0 else g q.1 (shiftedDyadicPoint n θ q.2) := rfl
    rw [hswap]
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (hg_joint.comp (measurable_fst.prodMk measurable_const))
      (hg_joint.comp (measurable_fst.prodMk
        ((measurable_shiftedDyadicPoint n).comp (measurable_const.prodMk measurable_snd))))
  have hm_step_ω (n : ℕ) (θ : ℝ) :
      Measurable fun ω₁ ↦ I_L (shiftedStepApprox n θ (g ω₁)) :=
    measurable_integral_thinProfile_restrict hM (hstep_joint_meas n θ)
      (fun ω₁ s ↦ hstep_le n θ ω₁ s) L ψ
  have hm_g_ω : Measurable fun ω₁ ↦ I_L (g ω₁) :=
    measurable_integral_thinProfile_restrict hM hg_joint (fun ω₁ s ↦ hF_le _ ω₁) L ψ
  have hI_L_le_C (f_g : ℝ → ℝ) : |I_L f_g| ≤ C := by
    calc |I_L f_g| ≤ ∫ ξ_raw, |ψ _| ∂P_raw := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂P_raw := integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const C)
          (Eventually.of_forall fun _ ↦ hψ_bound _)
      _ = C := by simp
  have hdiff_bound (n : ℕ) (θ : ℝ) (ω₁ : Ω_F) :
      |I_L (shiftedStepApprox n θ (g ω₁)) - I_L (g ω₁)| ≤
        2 * C * ε * ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
          |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)| := by
    have h1 := thinProfile_integral_Ioc_sub_le ν_B hε hM ψ L
      (measurable_shiftedStepApprox n θ (hg_meas ω₁)) (hg_meas ω₁)
      (fun s ↦ by dsimp [shiftedStepApprox, g]; split_ifs <;> exact hF_nonneg _ ω₁)
      (fun s ↦ hstep_le n θ ω₁ s)
      (fun s ↦ hF_nonneg _ ω₁) (fun s ↦ hF_le _ ω₁)
      (by simp [shiftedStepApprox])
    have hae_s : (fun s ↦ |shiftedStepApprox n θ (g ω₁) s - g ω₁ s|) =ᵐ[
          volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ))]
        fun s ↦ |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)| := by
      have hzero_s : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ))), s ≠ 0 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        have hsub : {a | ¬a ≠ 0} ∩ Set.Ioc (-(L : ℝ)) (L : ℝ) ⊆ ({0} : Set ℝ) := by
          intro x hx
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_ne_iff] at hx
          exact hx.1
        exact measure_mono_null hsub (measure_singleton 0)
      filter_upwards [hzero_s] with s hs_ne
      simp [shiftedStepApprox, hs_ne, abs_sub_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_congr_ae hae_s).le (by positivity))
  have houter_bound (n : ℕ) :
      |(∫ θ in Set.Ioc (0 : ℝ) 1, ∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) -
        ∫ ω₁, I_L (g ω₁) ∂P_F| ≤
      2 * C * ε * ∫ ω₁, (∫ θ in Set.Ioc (0 : ℝ) 1,
        ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
          |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F := by
    have hvol1 : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
      simp [Measure.real, Real.volume_Ioc]
    have hconst_int : (∫ θ in Set.Ioc (0 : ℝ) 1, ∫ ω₁, I_L (g ω₁) ∂P_F) =
        ∫ ω₁, I_L (g ω₁) ∂P_F := by
      rw [setIntegral_const, smul_eq_mul, hvol1, one_mul]
    rw [← hconst_int]
    have hm_theta_step : Measurable (fun θ : ℝ ↦
        ∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) := by
      have hstep_all : Measurable (fun q : (ℝ × Ω_F) × ℝ ↦
          shiftedStepApprox n q.1.1 (g q.1.2) q.2) := by
        have hswap : (fun q : (ℝ × Ω_F) × ℝ ↦ shiftedStepApprox n q.1.1 (g q.1.2) q.2) =
            fun q ↦ if q.2 = 0 then g q.1.2 0
              else g q.1.2 (shiftedDyadicPoint n q.1.1 q.2) := rfl
        rw [hswap]
        exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
          (hg_joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const))
          (hg_joint.comp ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_shiftedDyadicPoint n).comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      have hpair_m := measurable_integral_thinProfile_restrict (ν_B := ν_B) (ε := ε) hM hstep_all
        (fun p s ↦ hstep_le n p.1 p.2 s) L ψ
      exact hpair_m.stronglyMeasurable.integral_prod_right'.measurable
    have hint_theta_step : IntegrableOn
        (fun θ : ℝ ↦ ∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) (Set.Ioc 0 1) := by
      refine Integrable.of_bound hm_theta_step.aestronglyMeasurable C
        (Eventually.of_forall fun θ ↦ ?_)
      calc |∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F|
          ≤ ∫ ω₁, |I_L (shiftedStepApprox n θ (g ω₁))| ∂P_F := abs_integral_le_integral_abs
        _ ≤ ∫ _, C ∂P_F := integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const C)
            (Eventually.of_forall fun ω₁ ↦ hI_L_le_C _)
        _ = C := by simp
    have hfin_Ioc01 : volume (Set.Ioc (0 : ℝ) 1) ≠ ∞ := by simp [Real.volume_Ioc]
    have hconst_intOn : IntegrableOn (fun _ : ℝ ↦ ∫ ω₁, I_L (g ω₁) ∂P_F) (Set.Ioc 0 1) volume :=
      integrableOn_const (hs := hfin_Ioc01)
    rw [← integral_sub (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun θ : ℝ ↦ ∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F)
      (g := fun _ : ℝ ↦ ∫ ω₁, I_L (g ω₁) ∂P_F) hint_theta_step hconst_intOn]
    have hpt_theta (θ : ℝ) (_ : θ ∈ Set.Ioc (0 : ℝ) 1) :
        |(∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) - ∫ ω₁, I_L (g ω₁) ∂P_F| ≤
          2 * C * ε * ∫ ω₁, (∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
            |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F := by
      have hi1 : Integrable (fun ω₁ ↦ I_L (shiftedStepApprox n θ (g ω₁))) P_F :=
        Integrable.of_bound (hm_step_ω n θ).aestronglyMeasurable C
          (Eventually.of_forall fun ω₁ ↦ hI_L_le_C _)
      have hi2 : Integrable (fun ω₁ ↦ I_L (g ω₁)) P_F :=
        Integrable.of_bound hm_g_ω.aestronglyMeasurable C
          (Eventually.of_forall fun ω₁ ↦ hI_L_le_C _)
      rw [← integral_sub hi1 hi2]
      have hm_inner : Integrable (fun ω₁ ↦
          ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
            |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) P_F := by
        have hm_j : Measurable (fun q : Ω_F × ℝ ↦
            |g q.1 q.2 - g q.1 (shiftedDyadicPoint n θ q.2)|) :=
          continuous_abs.measurable.comp
            ((hg_joint.sub (hg_joint.comp (measurable_fst.prodMk
              ((measurable_shiftedDyadicPoint n).comp
                (measurable_const.prodMk measurable_snd))))))
        refine Integrable.of_bound
          hm_j.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          ((2 * M) * (2 * (L : ℝ))) (Eventually.of_forall fun ω₁ ↦ ?_)
        have hb_s : ∀ s, |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)| ≤ 2 * M := fun s ↦ by
          rw [abs_le]; constructor <;> linarith [hF_nonneg (c * (s + s₀)) ω₁,
            hF_le (c * (s + s₀)) ω₁, hF_nonneg (c * (shiftedDyadicPoint n θ s + s₀)) ω₁,
            hF_le (c * (shiftedDyadicPoint n θ s + s₀)) ω₁]
        calc |(∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
                |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|)|
            = ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
                |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)| :=
              abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
          _ ≤ ∫ _ in Set.Ioc (-(L : ℝ)) (L : ℝ), (2 * M) := by
              refine setIntegral_mono_on
                (Integrable.of_bound
                  (hm_j.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                  (2 * M) (Eventually.of_forall fun s ↦ by
                    rw [Real.norm_eq_abs, abs_abs]; exact hb_s s))
                (integrableOn_const (hs := by simp [Real.volume_Ioc]))
                measurableSet_Ioc fun s _ ↦ hb_s s
          _ = (2 * M) * (2 * (L : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
              have hnonneg_L : (0 : ℝ) ≤ (L : ℝ) - -(L : ℝ) := by
                have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
              rw [ENNReal.toReal_ofReal hnonneg_L]; ring
      calc |∫ ω₁, (I_L (shiftedStepApprox n θ (g ω₁)) - I_L (g ω₁)) ∂P_F|
          ≤ ∫ ω₁, |I_L (shiftedStepApprox n θ (g ω₁)) - I_L (g ω₁)| ∂P_F :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω₁, (2 * C * ε * ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hm_inner.const_mul _) (Eventually.of_forall fun ω₁ ↦ hdiff_bound n θ ω₁)
        _ = 2 * C * ε * ∫ ω₁, (∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F :=
            integral_const_mul _ _
    have hm_triple : Integrable (fun q : (Ω_F × ℝ) × ℝ ↦
        |g q.1.1 q.2 - g q.1.1 (shiftedDyadicPoint n q.1.2 q.2)|)
        ((P_F.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
          (volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ)))) := by
      have hm_q : Measurable (fun q : (Ω_F × ℝ) × ℝ ↦
          |g q.1.1 q.2 - g q.1.1 (shiftedDyadicPoint n q.1.2 q.2)|) :=
        continuous_abs.measurable.comp
          ((hg_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            (hg_joint.comp ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_shiftedDyadicPoint n).comp
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
      have : IsFiniteMeasure ((P_F.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
          (volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ)))) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ))) :=
          ⟨by simp [Real.volume_Ioc]⟩
        infer_instance
      refine Integrable.of_bound hm_q.aestronglyMeasurable (2 * M)
        (Eventually.of_forall fun ⟨⟨ω₁, θ⟩, s⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [hF_nonneg (c * (s + s₀)) ω₁, hF_le (c * (s + s₀)) ω₁,
        hF_nonneg (c * (shiftedDyadicPoint n θ s + s₀)) ω₁,
        hF_le (c * (shiftedDyadicPoint n θ s + s₀)) ω₁]
    have hm_int_θ : IntegrableOn (fun θ : ℝ ↦ ∫ ω₁ : Ω_F,
        (∫ s : ℝ in Set.Ioc (-(L : ℝ)) (L : ℝ),
          |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F) (Set.Ioc 0 1) :=
      hm_triple.integral_prod_left.integral_prod_right
    calc |∫ θ in Set.Ioc (0 : ℝ) 1,
            ((∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) - ∫ ω₁, I_L (g ω₁) ∂P_F)|
        ≤ ∫ θ in Set.Ioc (0 : ℝ) 1,
            |(∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) - ∫ ω₁, I_L (g ω₁) ∂P_F| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ in Set.Ioc (0 : ℝ) 1,
            (2 * C * ε * ∫ ω₁, (∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F) :=
          setIntegral_mono_on (hint_theta_step.sub (integrableOn_const (hs := hfin_Ioc01))).abs
            (hm_int_θ.const_mul _) measurableSet_Ioc hpt_theta
      _ = 2 * C * ε * ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ ω₁,
            (∫ s : ℝ in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F :=
          integral_const_mul _ _
      _ = 2 * C * ε * ∫ ω₁, (∫ θ in Set.Ioc (0 : ℝ) 1,
            ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F := by
          congr 1
          exact (integral_integral_swap
            (f := fun ω₁ θ ↦ ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|)
            hm_triple.integral_prod_left).symm
  have htends_zero : Tendsto (fun n : ℕ ↦ ∫ ω₁, (∫ θ in Set.Ioc (0 : ℝ) 1,
      ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
        |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) ∂P_F) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∫ _ : Ω_F, (0 : ℝ) ∂P_F := by simp
    conv_rhs => rw [h0_eq]
    have hmeas_n (n : ℕ) : AEStronglyMeasurable (fun ω₁ : Ω_F ↦ ∫ θ in Set.Ioc (0 : ℝ) 1,
        ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
          |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) P_F := by
      have hm_q : Measurable (fun q : (Ω_F × ℝ) × ℝ ↦
          |g q.1.1 q.2 - g q.1.1 (shiftedDyadicPoint n q.1.2 q.2)|) :=
        continuous_abs.measurable.comp
          ((hg_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            (hg_joint.comp ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_shiftedDyadicPoint n).comp
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
      exact hm_q.stronglyMeasurable.integral_prod_right'.integral_prod_right'.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (2 * M) * (2 * (L : ℝ))) hmeas_n (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω₁ ↦ ?_)
      (Eventually.of_forall fun ω₁ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun θ _ ↦
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ abs_nonneg _)]
      have hb_s (θ s : ℝ) : |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)| ≤ 2 * M := by
        rw [abs_le]; constructor <;> linarith [hF_nonneg (c * (s + s₀)) ω₁,
          hF_le (c * (s + s₀)) ω₁, hF_nonneg (c * (shiftedDyadicPoint n θ s + s₀)) ω₁,
          hF_le (c * (shiftedDyadicPoint n θ s + s₀)) ω₁]
      have hvol1 : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by simp [Measure.real, Real.volume_Ioc]
      calc ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|
          ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, ((2 * M) * (2 * (L : ℝ))) := by
            refine setIntegral_mono_on ?_
              (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
              fun θ _ ↦ ?_
            · have hm_ts : Measurable (fun q : ℝ × ℝ ↦
                  |g ω₁ q.2 - g ω₁ (shiftedDyadicPoint n q.1 q.2)|) :=
                continuous_abs.measurable.comp
                  (((hg_meas ω₁).comp measurable_snd).sub
                    ((hg_meas ω₁).comp (measurable_shiftedDyadicPoint n)))
              have : IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
                  (volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ)))) := by
                have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
                  ⟨by simp [Real.volume_Ioc]⟩
                have : IsFiniteMeasure (volume.restrict (Set.Ioc (-(L : ℝ)) (L : ℝ))) :=
                  ⟨by simp [Real.volume_Ioc]⟩
                infer_instance
              exact (Integrable.of_bound hm_ts.aestronglyMeasurable (2 * M)
                (Eventually.of_forall fun ⟨θ, s⟩ ↦ by
                  rw [Real.norm_eq_abs, abs_abs]; exact hb_s θ s)).integral_prod_left
            · calc ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
                      |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|
                  ≤ ∫ _ in Set.Ioc (-(L : ℝ)) (L : ℝ), (2 * M) := by
                    refine setIntegral_mono_on
                      (Integrable.of_bound
                        (continuous_abs.measurable.comp ((hg_meas ω₁).sub ((hg_meas ω₁).comp
                          ((measurable_shiftedDyadicPoint n).comp
                            (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
                        (2 * M) (Eventually.of_forall fun s ↦ by
                          rw [Real.norm_eq_abs, abs_abs]; exact hb_s θ s))
                      (integrableOn_const (hs := by simp [Real.volume_Ioc]))
                      measurableSet_Ioc fun s _ ↦ hb_s θ s
                _ = (2 * M) * (2 * (L : ℝ)) := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
                    have hnn : (0 : ℝ) ≤ (L : ℝ) - -(L : ℝ) := by
                      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
                    rw [ENNReal.toReal_ofReal hnn]; ring
        _ = (2 * M) * (2 * (L : ℝ)) := by rw [setIntegral_const, smul_eq_mul, hvol1, one_mul]
    · have hab : -(L : ℝ) ≤ (L : ℝ) := by
        have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
      have heq_int : (fun n : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1,
            ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ s - g ω₁ (shiftedDyadicPoint n θ s)|) =
          fun n : ℕ ↦ ∫ θ in (0 : ℝ)..1,
            ∫ s in Set.Ioc (-(L : ℝ)) (L : ℝ),
              |g ω₁ (shiftedDyadicPoint n θ s) - g ω₁ s| := by
        ext n
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        exact abs_sub_comm _ _
      rw [heq_int]
      exact integral_Ioc_abs_shiftedDyadic_tendsto_zero (hg_meas ω₁)
        (fun s ↦ hF_nonneg _ ω₁) (fun s ↦ hF_le _ ω₁) hab
  change Tendsto (fun n : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1,
      ∫ ω₁, I_L (shiftedStepApprox n θ (g ω₁)) ∂P_F) atTop (𝓝 (∫ ω₁, I_L (g ω₁) ∂P_F))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using houter_bound n) ?_
  simpa using htends_zero.const_mul (2 * C * ε)

/-- Joint time-shift invariance in distribution of `(F (c * t) ω.1, retainedWorkload F M c t ω)`
under `coxMeasure P_F ν_B (ε * M)`. -/
theorem retainedWorkload_pair_identDistrib {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c t : ℝ) :
    IdentDistrib (fun ω ↦ (F (c * t) ω.1, retainedWorkload F M c t ω))
      (fun ω ↦ (F 0 ω.1, retainedWorkload F M c 0 ω))
      (coxMeasure P_F ν_B (ε * M)) (coxMeasure P_F ν_B (ε * M)) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  have hm_pair (s : ℝ) :
      AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
        (F (c * s) ω.1, retainedWorkload F M c s ω)) P := by
    refine ((hF_stat.measurable_eval (c * s)).comp measurable_fst).aemeasurable.prodMk ?_
    have heq : (retainedWorkload F M c s : CoxSampleSpace Ω_F → ℝ) =
        (fun A ↦ reichWorkloadAt A s) ∘ retainedMarkedConfig F M c := rfl
    rw [heq]
    exact (measurable_reichWorkloadAt s).comp_aemeasurable
      (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c)
  have hm_pair0 :
      AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
        (F 0 ω.1, retainedWorkload F M c 0 ω)) P := by
    simpa only [mul_zero] using hm_pair 0
  have hmap_eq : P.map (fun ω ↦ (F (c * t) ω.1, retainedWorkload F M c t ω)) =
      P.map (fun ω ↦ (F 0 ω.1, retainedWorkload F M c 0 ω)) := by
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
    have hfub0 := cox_pair_integral_eq_fubini (ε := ε) P_F ν_B hM hF_stat hF_le c 0 ψ
    simp only [mul_zero] at hfub0
    rw [integral_map (hm_pair t) ψ.continuous.aestronglyMeasurable,
      integral_map hm_pair0 ψ.continuous.aestronglyMeasurable,
      cox_pair_integral_eq_fubini P_F ν_B hM hF_stat hF_le c t ψ, hfub0]
    let I (g : ℝ → ℝ) : ℝ :=
      ∫ ξ_raw, ψ (g 0, reichWorkload (thinProfile M g ξ_raw)) ∂P_raw
    let I_L (L : ℕ) (g : ℝ → ℝ) : ℝ :=
      ∫ ξ_raw, ψ (g 0, reichWorkload
        ((thinProfile M g ξ_raw).restrict (Set.Ioc (-(L : ℝ)) (L : ℝ) ×ˢ Set.univ))) ∂P_raw
    have heq_L (L : ℕ) :
        (∫ ω₁, I_L L (fun s ↦ F (c * (s + t)) ω₁) ∂P_F) =
          ∫ ω₁, I_L L (fun s ↦ F (c * s) ω₁) ∂P_F := by
      have ht1 := cox_stepApprox_avg_tendsto P_F ν_B hε hM hF_stat hF_nonneg hF_le c t ψ L
      have ht0 : Tendsto (fun n : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1,
          ∫ ω₁, I_L L (shiftedStepApprox n θ (fun s ↦ F (c * s) ω₁)) ∂P_F) atTop
          (𝓝 (∫ ω₁, I_L L (fun s ↦ F (c * s) ω₁) ∂P_F)) := by
        have h := cox_stepApprox_avg_tendsto P_F ν_B hε hM hF_stat hF_nonneg hF_le c 0 ψ L
        simp only [add_zero] at h
        dsimp only [I_L]
        exact h
      have ht1' : Tendsto (fun n : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1,
          ∫ ω₁, I_L L (shiftedStepApprox n θ (fun s ↦ F (c * (s + t)) ω₁)) ∂P_F) atTop
          (𝓝 (∫ ω₁, I_L L (fun s ↦ F (c * (s + t)) ω₁) ∂P_F)) := ht1
      have heq_step_avg (n : ℕ) :
          (∫ θ in Set.Ioc (0 : ℝ) 1,
            ∫ ω₁, I_L L (shiftedStepApprox n θ (fun s ↦ F (c * (s + t)) ω₁)) ∂P_F) =
          ∫ θ in Set.Ioc (0 : ℝ) 1,
            ∫ ω₁, I_L L (shiftedStepApprox n θ (fun s ↦ F (c * s) ω₁)) ∂P_F :=
        setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦
          cox_stepApprox_integral_eq P_F ν_B hM hF_stat hF_le c t ψ L n hθ.1 hθ.2
      simp_rw [heq_step_avg] at ht1'
      exact tendsto_nhds_unique ht1' ht0
    have htends_outer (s₀ : ℝ) :
        Tendsto (fun L : ℕ ↦ ∫ ω₁, I_L L (fun s ↦ F (c * (s + s₀)) ω₁) ∂P_F) atTop
          (𝓝 (∫ ω₁, I (fun s ↦ F (c * (s + s₀)) ω₁) ∂P_F)) := by
      have hg_joint : Measurable (fun q : Ω_F × ℝ ↦ F (c * (q.2 + s₀)) q.1) :=
        hF_stat.measurable.comp
          ((measurable_const.mul (measurable_snd.add measurable_const)).prodMk measurable_fst)
      have hm_L (L : ℕ) : AEStronglyMeasurable
          (fun ω₁ ↦ I_L L (fun s ↦ F (c * (s + s₀)) ω₁)) P_F :=
        (measurable_integral_thinProfile_restrict hM hg_joint
          (fun ω₁ s ↦ hF_le _ ω₁) L ψ).aestronglyMeasurable
      have hle_C (L : ℕ) (ω₁ : Ω_F) :
          ‖I_L L (fun s ↦ F (c * (s + s₀)) ω₁)‖ ≤ ‖ψ‖ := by
        rw [Real.norm_eq_abs]
        calc |I_L L (fun s ↦ F (c * (s + s₀)) ω₁)| ≤ ∫ ξ_raw, |ψ _| ∂P_raw :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _, ‖ψ‖ ∂P_raw := integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
              (Eventually.of_forall fun _ ↦ by
                dsimp only; rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _)
          _ = ‖ψ‖ := by simp
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ψ‖) hm_L (integrable_const _)
        (fun L ↦ Eventually.of_forall (hle_C L)) (Eventually.of_forall fun ω₁ ↦ ?_)
      exact thinProfile_integral_tendsto_Ioc ν_B hB_pos hB_supp hε hM hstab ψ
        (hg_joint.comp (measurable_const.prodMk measurable_id)) (fun s ↦ hF_le _ ω₁)
    have hlim_t := htends_outer t
    have hlim_0 : Tendsto (fun L : ℕ ↦ ∫ ω₁, I_L L (fun s ↦ F (c * s) ω₁) ∂P_F) atTop
        (𝓝 (∫ ω₁, I (fun s ↦ F (c * s) ω₁) ∂P_F)) := by
      have h := htends_outer 0
      simp only [add_zero] at h
      exact h
    simp_rw [heq_L] at hlim_t
    have hlim_eq := tendsto_nhds_unique hlim_t hlim_0
    dsimp only [I] at hlim_eq
    simp only [zero_add, add_zero, mul_zero] at hlim_eq ⊢
    exact hlim_eq
  exact ⟨(hm_pair t), hm_pair0, hmap_eq⟩

/-- Marginal time-shift invariance in distribution of the Cox-arrival workload
`t ↦ retainedWorkload F M c t ω`. -/
theorem retainedWorkload_identDistrib_shift {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c t : ℝ) :
    IdentDistrib (retainedWorkload F M c t) (retainedWorkload F M c 0)
      (coxMeasure P_F ν_B (ε * M)) (coxMeasure P_F ν_B (ε * M)) :=
  (retainedWorkload_pair_identDistrib P_F ν_B hB_pos hB_supp hε hM hstab
    hF_stat hF_nonneg hF_le c t).comp measurable_snd

end Stationarity

end Papers.arxiv_2609_25084
