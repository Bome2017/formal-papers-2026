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

public import Papers.arxiv_2609_25084.WorkloadStationarity
public import Papers.arxiv_2609_25084.WorkloadExcess

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# Stationary Workload Balance and Homogeneous Queue Benchmarks

This module derives the stationary workload balance identity (`\eqref{eq:balance}`) for the
Cox-modulated single-server queue via pathwise workload balance (`pathwise_workload_balance_finset`)
and Slivnyak–Mecke marked compensation (`IsPoissonRandomMeasure.lintegral_mecke`), and evaluates the
Pollaczek–Khinchine mean workload (`\eqref{eq:pk}`), the parallel shot-noise mean
(`\eqref{eq:shotmean}`), and the mean excess workload (`\eqref{eq:meanD}`) for the dominating
homogeneous queue.

## Main declarations

- `stationary_workload_balance`: stationary workload balance equation `\eqref{eq:balance}`,
  `𝔼[V(0)] = ε a b₂ / 2 + b₁ 𝔼[ε F(0) V(0)]`.
- `integral_fullWorkload_eq_pk`: Pollaczek–Khinchine mean `\eqref{eq:pk}`,
  `𝔼[V̂] = ρ b₂ / (2 (1 - ρ b₁))`.
- `integral_fullParallelWorkload_eq`: shot-noise parallel-service mean `\eqref{eq:shotmean}`,
  `𝔼[Ŝ] = ρ b₂ / 2`.
- `integral_fullWorkloadExcess_eq`: excess workload mean `\eqref{eq:meanD}`,
  `𝔼[D(Â)] = ρ² b₁ b₂ / (2 (1 - ρ b₁))`.

## Source correspondence

- `main.tex`, Section 2.3 (`\label{sec:expansion}`,
  `\eqref{eq:balance}`, `\eqref{eq:pk}`, `\eqref{eq:shotmean}`, `\eqref{eq:meanD}`):
  `stationary_workload_balance`, `integral_fullWorkload_eq_pk`,
  `integral_fullParallelWorkload_eq`, `integral_fullWorkloadExcess_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

section Balance

/-- Jointly measurable rational-box approximation to `preArrivalWorkloadENN A t` on `t ≤ 1`. -/
def preArrivalWorkloadTrunc (q : ℝ × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ (r : {r : NNRat // 0 < r}) (k : ℕ),
    ({p : ℝ × Measure (ℝ × ℝ) | p.2 (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞}.indicator
      (fun p ↦ ∫⁻ x in Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ,
        if p.1 ≤ 1 then
          (Set.Ioo (p.1 - (r : ℝ)) p.1 ×ˢ Set.univ).indicator
            (fun y : ℝ × ℝ ↦ ENNReal.ofReal y.2) x
        else 0 ∂p.2) q - ENNReal.ofReal (r : ℝ))

lemma measurable_preArrivalWorkloadTrunc : Measurable preArrivalWorkloadTrunc := by
  unfold preArrivalWorkloadTrunc
  have : Countable {r : NNRat // 0 < r} :=
    Function.Injective.countable (f := fun r : {r : NNRat // 0 < r} ↦ (r.1 : ℚ))
      fun a b h ↦ Subtype.ext (NNRat.coe_injective h)
  refine Measurable.iSup fun r ↦ Measurable.iSup fun k ↦ Measurable.sub ?_ measurable_const
  let B_k : Set (ℝ × ℝ) := Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ
  have hBk : MeasurableSet B_k := measurableSet_Ioc.prod MeasurableSet.univ
  let g_k : ℝ × (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun z ↦
    if z.1 ≤ 1 then
      (Set.Ioo (z.1 - (r : ℝ)) z.1 ×ˢ Set.univ).indicator (fun y : ℝ × ℝ ↦ ENNReal.ofReal y.2) z.2.1
    else 0
  have hgk : Measurable g_k := by
    dsimp [g_k]
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
    let S_r : Set (ℝ × (ℝ × ℝ) × Measure (ℝ × ℝ)) :=
      {z | z.2.1.1 ∈ Set.Ioo (z.1 - (r : ℝ)) z.1}
    have hSr : MeasurableSet S_r :=
      (measurableSet_lt (measurable_fst.sub measurable_const)
        (measurable_fst.comp (measurable_fst.comp measurable_snd))).inter
        (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_snd)) measurable_fst)
    have heq : (fun z : ℝ × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
          (Set.Ioo (z.1 - (r : ℝ)) z.1 ×ˢ Set.univ).indicator
            (fun y : ℝ × ℝ ↦ ENNReal.ofReal y.2) z.2.1) =
        S_r.indicator fun z ↦ ENNReal.ofReal z.2.1.2 := by
      ext z
      rw [Set.indicator_apply, Set.indicator_apply]
      simp only [S_r, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))).indicator hSr
  exact Measure.measurable_indicator_lt_top_setLIntegral_param hBk hgk

lemma preArrivalWorkloadTrunc_eq_of_forall_lt_top {t : ℝ} (ht1 : t ≤ 1)
    {A : Measure (ℝ × ℝ)} (hfin : ∀ k : ℕ, A (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞) :
    preArrivalWorkloadTrunc (t, A) = preArrivalWorkloadENN A t := by
  unfold preArrivalWorkloadTrunc
  rw [preArrivalWorkloadENN_eq_iSup_nnrat]
  refine iSup_congr fun r ↦ ?_
  rw [ennrealWorkIoo_apply]
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (|t - (r : ℝ)| + 1)
  have hsub_k (k : ℕ) (hk : k₀ ≤ k) :
      Set.Ioo (t - (r : ℝ)) t ×ˢ (Set.univ : Set ℝ) ⊆
        Set.Ioc (-(k : ℝ)) 1 ×ˢ (Set.univ : Set ℝ) := by
    refine Set.prod_mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ?_ ht1))
      Set.Subset.rfl
    have hk' : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith [neg_abs_le (t - (r : ℝ))]
  refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ ?_)
  · refine tsub_le_tsub_right ?_ _
    simp only [mem_ofPred_eq, hfin k, indicator_of_mem, ht1, ↓reduceIte]
    rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine lintegral_mono fun y ↦ ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hy : y ∈ Set.Ioo (t - (r : ℝ)) t ×ˢ Set.univ
    · by_cases hyk : y ∈ Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ <;> simp [hy, hyk]
    · simp [hy]
  · refine tsub_le_tsub_right ?_ _
    simp only [mem_ofPred_eq, hfin k₀, indicator_of_mem, ht1, ↓reduceIte]
    rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine lintegral_mono fun y ↦ ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hy : y ∈ Set.Ioo (t - (r : ℝ)) t ×ˢ Set.univ
    · simp [hy, hsub_k k₀ le_rfl hy]
    · simp [hy]

private lemma preArrivalWorkloadENN_add_dirac_self (A : Measure (ℝ × ℝ)) (t b : ℝ) :
    preArrivalWorkloadENN (A + Measure.dirac (t, b)) t = preArrivalWorkloadENN A t := by
  rw [preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio,
    preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio]
  congr 2
  rw [Measure.restrict_add]
  have hzero : (Measure.dirac (t, b)).restrict (Set.Iio t ×ˢ Set.univ) = 0 := by
    rw [Measure.restrict_eq_zero,
      Measure.dirac_apply' _ (measurableSet_Iio.prod MeasurableSet.univ),
      Set.indicator_of_notMem]
    rintro ⟨hlt, _⟩
    exact lt_irrefl t hlt
  rw [hzero, add_zero]

private lemma exists_finset_eq_sum_dirac_of_simple_Ioc {A : Measure (ℝ × ℝ)}
    (hInt : A.IsIntegerValued) (hfin : A (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) < ∞)
    (hsimple : ∀ t ∈ Set.Ioc (0 : ℝ) 1, A ({t} ×ˢ Set.univ) ≤ 1)
    {B_max : ℝ} (hmarks : ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    ∃ s : Finset (ℝ × ℝ),
      (∀ p ∈ s, p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ B_max) ∧
      Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) ∧
      A.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) = ∑ p ∈ s, Measure.dirac p := by
  classical
  let W : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ
  let μ := A.restrict W
  have hμ_fin : μ Set.univ < ∞ := by rwa [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hμ_int : μ.IsIntegerValued := hInt.restrict (A := W)
  let ι := Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : ℝ × ℝ)}).toNNReal⌋₊
  have hsum_dirac : μ = Measure.sum fun i : ι ↦ Measure.dirac (i.1 : ℝ × ℝ) := hμ_int.eq_sum_dirac
  have huniv : μ Set.univ = ∑' _ : ι, (1 : ℝ≥0∞) := by
    have h := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν Set.univ) hsum_dirac
    simpa [Measure.sum_apply _ MeasurableSet.univ] using h
  have hfin_set : ({i : ι | (1 : ℝ≥0∞) ≤ 1}).Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (huniv ▸ hμ_fin.ne) one_ne_zero
  have hfin_ι : Finite ι := Set.finite_univ_iff.mp (by simpa using hfin_set)
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let l : List (ℝ × ℝ) := (List.finRange (Nat.card ι)).map fun j ↦ (e j).1
  have hμ_list : μ = (l.map Measure.dirac).sum := by
    have hμ_fin_sum : μ = ∑ j : Fin (Nat.card ι), Measure.dirac ((e j).1 : ℝ × ℝ) := by
      ext E hE
      have h1 : μ E = ∑' i : ι, Measure.dirac (i.1 : ℝ × ℝ) E := by
        have h := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν E) hsum_dirac
        simpa [Measure.sum_apply _ hE] using h
      rw [h1, FunLike.coe_sum, Finset.sum_apply,
        ← e.tsum_eq (fun i : ι ↦ Measure.dirac (i.1 : ℝ × ℝ) E), tsum_fintype]
    rw [hμ_fin_sum]; dsimp [l]; rw [List.map_map, ← Fin.sum_univ_def]; rfl
  have hl_pos : ∀ p ∈ l, 1 ≤ μ {p} := by
    intro p hp; simp only [l, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    exact hμ_int.one_le_apply
      ((Measure.mem_positiveSingletons_iff μ ((e j).1 : ℝ × ℝ)).mp (e j).1.2)
  have hl_memW : ∀ p ∈ l, p ∈ W := by
    intro p hp
    by_contra hpW
    have h0 : μ {p} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton p)]
      exact measure_mono_null (fun q hq ↦ by
        rw [mem_inter_iff, mem_singleton_iff] at hq
        exact False.elim (hpW (hq.1 ▸ hq.2))) measure_empty
    exact one_ne_zero (le_zero_iff.mp (h0 ▸ hl_pos p hp))
  have hl_nodup : l.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ l
    · have hpt : p.1 ∈ Set.Ioc (0 : ℝ) 1 := (hl_memW p hp).1
      have hle_cnt : (l.count p : ℝ≥0∞) ≤ μ ({p.1} ×ˢ Set.univ) := by
        have h1 : (l.count p : ℝ≥0∞) ≤ (l.map Measure.dirac).sum ({p.1} ×ˢ Set.univ) := by
          clear hμ_list hl_pos hl_memW hsimple
          induction l with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons, add_apply]
            by_cases hqp : q = p
            · subst hqp
              rw [List.count_cons_self, Nat.cast_add, Nat.cast_one, add_comm]
              have hdir1 : Measure.dirac q ({q.1} ×ˢ Set.univ) = 1 := by
                rw [Measure.dirac_apply' _ ((measurableSet_singleton q.1).prod MeasurableSet.univ),
                  Set.indicator_of_mem (Set.mk_mem_prod rfl (mem_univ _))]
                simp
              rw [hdir1]
              exact add_le_add_right ih 1
            · rw [List.count_cons_of_ne hqp]
              exact ih.trans le_add_self
        rw [← hμ_list] at h1
        exact h1
      have hμ_le1 : μ ({p.1} ×ˢ Set.univ) ≤ 1 :=
        (Measure.restrict_le_self _).trans (hsimple p.1 hpt)
      exact_mod_cast hle_cnt.trans hμ_le1
    · rw [List.count_eq_zero_of_not_mem hp]; simp
  have hμ_finset : μ = ∑ x ∈ l.toFinset, Measure.dirac x := by
    rw [hμ_list]
    ext E _
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hsum_eq : ∀ (xs : List (ℝ × ℝ)), xs.Nodup →
        (∑ x ∈ xs.toFinset, Measure.dirac x E) = (xs.map Measure.dirac).sum E := by
      intro xs hnd
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1),
          List.map_cons, List.sum_cons, add_apply, ih hnd.2]
    exact (hsum_eq l hl_nodup).symm
  refine ⟨l.toFinset, ?_, ?_, hμ_finset⟩
  · intro p hp
    rw [List.mem_toFinset] at hp
    have hmemW := hl_memW p hp
    have hA_ge1 : 1 ≤ A {p} := (hl_pos p hp).trans (Measure.restrict_le_self _)
    have hne0 : A {p} ≠ 0 := fun h0 ↦ one_ne_zero (le_zero_iff.mp (h0 ▸ hA_ge1))
    have hmb : 0 ≤ p.2 ∧ p.2 ≤ B_max := by
      by_contra hneg
      exact hne0
        (measure_mono_null (fun q hq ↦ (mem_singleton_iff.mp hq) ▸ hneg) (ae_iff.mp hmarks))
    exact ⟨hmemW.1, hmb⟩
  · intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    by_contra hne
    have hpt : p.1 ∈ Set.Ioc (0 : ℝ) 1 := (hl_memW p (List.mem_toFinset.mp hp)).1
    have hsub_pq : ({p, q} : Finset (ℝ × ℝ)) ⊆ l.toFinset :=
      Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
    have hsum_pq : (∑ x ∈ ({p, q} : Finset (ℝ × ℝ)), Measure.dirac x ({p.1} ×ˢ Set.univ)) =
        Measure.dirac p ({p.1} ×ˢ Set.univ) + Measure.dirac q ({p.1} ×ˢ Set.univ) :=
      Finset.sum_pair hne
    have hdir_p : Measure.dirac p ({p.1} ×ˢ Set.univ) = 1 := by
      rw [Measure.dirac_apply' _ ((measurableSet_singleton p.1).prod MeasurableSet.univ),
        Set.indicator_of_mem (Set.mk_mem_prod rfl (mem_univ _))]
      simp
    have hdir_q : Measure.dirac q ({p.1} ×ˢ Set.univ) = 1 := by
      rw [Measure.dirac_apply' _ ((measurableSet_singleton p.1).prod MeasurableSet.univ),
        Set.indicator_of_mem (Set.mk_mem_prod hpq.symm (mem_univ _))]
      simp
    have htwo : (2 : ℝ≥0∞) ≤ μ ({p.1} ×ˢ Set.univ) := by
      rw [hμ_finset, FunLike.coe_sum, Finset.sum_apply]
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ = Measure.dirac p ({p.1} ×ˢ Set.univ) + Measure.dirac q ({p.1} ×ˢ Set.univ) := by
            rw [hdir_p, hdir_q]
        _ = ∑ x ∈ ({p, q} : Finset (ℝ × ℝ)), Measure.dirac x ({p.1} ×ˢ Set.univ) := hsum_pq.symm
        _ ≤ ∑ x ∈ l.toFinset, Measure.dirac x ({p.1} ×ˢ Set.univ) :=
            Finset.sum_le_sum_of_subset hsub_pq
    have hle1 : μ ({p.1} ×ˢ Set.univ) ≤ 1 :=
      (Measure.restrict_le_self _).trans (hsimple p.1 hpt)
    exact absurd (htwo.trans hle1) (by norm_num)

private lemma aemeasurable_retainedWorkload_prod {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {F : ℝ → Ω_F → ℝ} (hF : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 < M) (hF_le : ∀ t ω, F t ω ≤ M) (ε c : ℝ) :
    AEStronglyMeasurable
      (Function.uncurry fun (ω : CoxSampleSpace Ω_F) (s : ℝ) ↦ retainedWorkload F M c s ω)
      ((coxMeasure P_F ν_B (ε * M)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let μ_s := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hae_A := aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF hM hF_le c
  let A_mk := hae_A.mk (retainedMarkedConfig F M c)
  have hA_mk_meas : Measurable A_mk := hae_A.measurable_mk
  let F_cov : ℕ → Set ℝ := fun n ↦ Set.Ioc (-(n : ℝ)) (n : ℝ)
  have hF_meas : ∀ n, MeasurableSet (F_cov n) := fun _ ↦ measurableSet_Ioc
  have hF_cover : ⋃ n, F_cov n = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, F_cov, Set.mem_Ioc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (|t| + 1)
    exact ⟨n, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  let S : Set (ℝ × Measure (ℝ × ℝ)) := {q | ∀ n, q.2 (F_cov n ×ˢ Set.univ) < ∞}
  let Φ : ℝ × Measure (ℝ × ℝ) → ℝ := S.indicator fun q ↦ reichWorkloadAt q.2 q.1
  have hΦ : Measurable Φ := measurable_indicator_forall_lt_top_reichWorkloadAt hF_meas hF_cover
  have h_meas_prod : Measurable fun p : CoxSampleSpace Ω_F × ℝ ↦ Φ (p.2, A_mk p.1) :=
    hΦ.comp (measurable_snd.prodMk (hA_mk_meas.comp measurable_fst))
  refine h_meas_prod.aestronglyMeasurable.congr ?_
  have hae_ω : ∀ᵐ ω ∂P, retainedMarkedConfig F M c ω = A_mk ω ∧
      ∀ n : ℕ, fullMarkedConfig ω (F_cov n ×ˢ Set.univ) < ∞ := by
    filter_upwards [hae_A.ae_eq_mk, ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)] with
      ω h1 h2
    exact ⟨h1, fun n ↦ h2.2 _ _⟩
  have hμs_fin : IsFiniteMeasure μ_s := ⟨by
    dsimp [μ_s]; rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hae_prod := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ_s)).ae hae_ω
  filter_upwards [hae_prod] with ⟨ω, s⟩ ⟨h1, h2⟩
  have hmemS : (s, A_mk ω) ∈ S := fun n ↦ by
    rw [← h1]
    exact lt_of_le_of_lt (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω _) (h2 n)
  dsimp [Φ, Function.uncurry]
  rw [indicator_of_mem hmemS, ← h1]
  rfl

private lemma integrable_and_integral_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    Integrable f (∑ p ∈ s, Measure.dirac p) ∧
      ∫ x, f x ∂(∑ p ∈ s, Measure.dirac p) = ∑ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp]
    refine ⟨integrable_add_measure.mpr ⟨integrable_dirac eNorm_lt_top, ih.1⟩, ?_⟩
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) ih.1, integral_dirac, ih.2]

private lemma lintegral_sum_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ p ∈ s, Measure.dirac p) = ∑ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, lintegral_add_measure, lintegral_dirac, ih]

private def jumpWindowSet : Set (ℝ × ℝ) :=
  Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ

private lemma measurableSet_jumpWindowSet : MeasurableSet jumpWindowSet :=
  measurableSet_Ioc.prod MeasurableSet.univ

private def jumpDensityENN (q : (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  jumpWindowSet.indicator
    (fun p ↦ ENNReal.ofReal (2 * p.2) * preArrivalWorkloadTrunc (p.1, q.2) +
      ENNReal.ofReal (p.2 ^ 2))
    q.1

private lemma measurable_jumpDensityENN : Measurable jumpDensityENN := by
  have hm_val : Measurable fun q : (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      ENNReal.ofReal (2 * q.1.2) * preArrivalWorkloadTrunc (q.1.1, q.2) +
        ENNReal.ofReal (q.1.2 ^ 2) :=
    ((ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.comp measurable_fst))).mul
      (measurable_preArrivalWorkloadTrunc.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).add
      (ENNReal.measurable_ofReal.comp ((measurable_snd.comp measurable_fst).pow_const 2))
  have heq : jumpDensityENN = ({q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.1 ∈ jumpWindowSet}).indicator
      (fun q ↦ ENNReal.ofReal (2 * q.1.2) * preArrivalWorkloadTrunc (q.1.1, q.2) +
        ENNReal.ofReal (q.1.2 ^ 2)) := by
    ext q
    dsimp [jumpDensityENN]
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hq : q.1 ∈ jumpWindowSet <;> simp [hq]
  rw [heq]
  exact hm_val.indicator (measurableSet_jumpWindowSet.preimage measurable_fst)

private lemma mecke_cond_jumps {Ω_F : Type*} [MeasurableSpace Ω_F]
    {P_F : Measure Ω_F}
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) (ω₁ : Ω_F) :
    (∫⁻ ξ_raw, ∫⁻ p, jumpDensityENN (p, retainedMarkedConfig F M c (ω₁, ξ_raw))
      ∂(retainedMarkedConfig F M c (ω₁, ξ_raw))
      ∂((coxRawIntensity ν_B (ε * M)).poissonLaw)) =
    ENNReal.ofReal (2 * ∫ b, b ∂ν_B) *
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (ε * F (c * t) ω₁) *
          ∫⁻ ξ_raw, preArrivalWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) t
            ∂((coxRawIntensity ν_B (ε * M)).poissonLaw)) +
    ENNReal.ofReal ((∫ b, b ^ 2 ∂ν_B) * ∫ t in Set.Ioc (0 : ℝ) 1, ε * F (c * t) ω₁) := by
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  have hb₁_nn : 0 ≤ b₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hB_supp] with b hb; exact hb.1
  have hb₂_nn : 0 ≤ b₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (B_max ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B_max ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  let N_cond : Measure ((ℝ × ℝ) × ℝ≥0) → Measure (ℝ × ℝ) :=
    fun ξ_raw ↦ retainedMarkedConfig F M c (ω₁, ξ_raw)
  let Λ_cond : Measure (ℝ × ℝ) :=
    (volume.withDensity fun t ↦ ENNReal.ofReal (ε * F (c * t) ω₁)).prod ν_B
  have hN_pois : TauCeti.Probability.IsPoissonRandomMeasure P_raw N_cond Λ_cond :=
    isPoissonRandomMeasure_retainedMarkedConfig_cond hF_stat.measurable hM hε ν_B ω₁
  have hΛ_sf : SigmaFinite Λ_cond := by
    refine ⟨⟨{
      set := fun n : ℕ ↦ Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        dsimp [Λ_cond]
        rw [Measure.prod_apply (measurableSet_Ioc.prod MeasurableSet.univ)]
        have hsec : (fun t : ℝ ↦ ν_B (Prod.mk t ⁻¹' (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ))) =
            (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun _ ↦ 1) := by
          ext t; by_cases ht : t ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
          · have : Prod.mk t ⁻¹'
                (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ (Set.univ : Set ℝ)) = Set.univ := by
              ext b; simp [ht]
            rw [Set.indicator_of_mem ht, this, measure_univ]
          · have : Prod.mk t ⁻¹'
                (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ (Set.univ : Set ℝ)) = ∅ := by
              ext b; simp [ht]
            rw [Set.indicator_of_notMem ht, this, measure_empty]
        rw [hsec, lintegral_indicator_const measurableSet_Ioc 1, one_mul,
          withDensity_apply _ measurableSet_Ioc]
        refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t _ ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hF_le _ _) hε)) ?_
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      spanning := by
        ext ⟨t, b⟩
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge (|t| + 1)
        exact ⟨n, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    }⟩⟩
  rw [hN_pois.lintegral_mecke measurable_jumpDensityENN]
  have hae_raw_loc : ∀ᵐ ξ_raw ∂P_raw,
      ∀ k : ℕ, (N_cond ξ_raw) (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞ := by
    refine ae_all_iff.mpr fun k : ℕ ↦ ?_
    refine hN_pois.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    dsimp [Λ_cond]
    rw [Measure.prod_apply (measurableSet_Ioc.prod MeasurableSet.univ)]
    have hsec : (fun t : ℝ ↦ ν_B (Prod.mk t ⁻¹' (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ))) =
        (Set.Ioc (-(k : ℝ)) 1).indicator (fun _ ↦ 1) := by
      ext t; by_cases ht : t ∈ Set.Ioc (-(k : ℝ)) 1
      · have : Prod.mk t ⁻¹' (Set.Ioc (-(k : ℝ)) 1 ×ˢ (Set.univ : Set ℝ)) = Set.univ := by
          ext b; simp [ht]
        rw [Set.indicator_of_mem ht, this, measure_univ]
      · have : Prod.mk t ⁻¹' (Set.Ioc (-(k : ℝ)) 1 ×ˢ (Set.univ : Set ℝ)) = ∅ := by
          ext b; simp [ht]
        rw [Set.indicator_of_notMem ht, this, measure_empty]
    rw [hsec, lintegral_indicator_const measurableSet_Ioc 1, one_mul,
      withDensity_apply _ measurableSet_Ioc]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t _ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hF_le _ _) hε)) ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hinner_pt (p : ℝ × ℝ) (hp : p ∈ jumpWindowSet) :
      (∫⁻ ξ_raw, jumpDensityENN (p, N_cond ξ_raw + Measure.dirac p) ∂P_raw) =
        ENNReal.ofReal (2 * p.2) *
          (∫⁻ ξ_raw, preArrivalWorkloadENN (N_cond ξ_raw) p.1 ∂P_raw) +
        ENNReal.ofReal (p.2 ^ 2) := by
    have hp1 : p.1 ≤ 1 := hp.1.2
    have hae_eq : (fun ξ_raw ↦ jumpDensityENN (p, N_cond ξ_raw + Measure.dirac p)) =ᵐ[P_raw]
        fun ξ_raw ↦ ENNReal.ofReal (2 * p.2) * preArrivalWorkloadENN (N_cond ξ_raw) p.1 +
          ENNReal.ofReal (p.2 ^ 2) := by
      filter_upwards [hae_raw_loc] with ξ_raw hloc
      dsimp [jumpDensityENN]
      rw [Set.indicator_of_mem hp]
      congr 1
      congr 1
      have hloc' : ∀ k : ℕ, (N_cond ξ_raw + Measure.dirac p)
          (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞ := fun k ↦ by
        rw [add_apply]
        have hdir : Measure.dirac p (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) ≤ 1 := by
          rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
          exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) p
        exact ENNReal.add_lt_top.mpr ⟨hloc k, lt_of_le_of_lt hdir ENNReal.one_lt_top⟩
      rw [preArrivalWorkloadTrunc_eq_of_forall_lt_top hp1 hloc',
        preArrivalWorkloadENN_add_dirac_self]
    rw [lintegral_congr_ae hae_eq, lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
  have houter_eq :
      (∫⁻ p, ∫⁻ ξ_raw, jumpDensityENN (p, N_cond ξ_raw + Measure.dirac p) ∂P_raw ∂Λ_cond) =
      ∫⁻ p, jumpWindowSet.indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (2 * p.2) *
          (∫⁻ ξ_raw, preArrivalWorkloadENN (N_cond ξ_raw) p.1 ∂P_raw) +
        ENNReal.ofReal (p.2 ^ 2)) p ∂Λ_cond := by
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ jumpWindowSet
    · rw [Set.indicator_of_mem hp, hinner_pt p hp]
    · rw [Set.indicator_of_notMem hp]
      have hg0 : ∀ ξ_raw, jumpDensityENN (p, N_cond ξ_raw + Measure.dirac p) = 0 := fun ξ_raw ↦ by
        dsimp [jumpDensityENN]; rw [Set.indicator_of_notMem hp]
      simp_rw [hg0, lintegral_zero]
  rw [houter_eq]
  let Ψ_t (t : ℝ) : ℝ≥0∞ :=
    ∫⁻ ξ_raw, (if t ≤ 1 then preArrivalWorkloadTrunc (t, N_cond ξ_raw) else 0) ∂P_raw
  have hΨ_t_meas : Measurable Ψ_t := by
    have hm_in : Measurable fun q : ℝ × Measure ((ℝ × ℝ) × ℝ≥0) ↦
        if q.1 ≤ 1 then preArrivalWorkloadTrunc (q.1, N_cond q.2) else 0 :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const)
        (measurable_preArrivalWorkloadTrunc.comp
          (measurable_fst.prodMk
            ((measurable_retainedMarkedConfig_snd hF_stat.measurable M c ω₁).comp
              measurable_snd)))
        measurable_const
    exact Measurable.lintegral_prod_right' hm_in
  have hΨ_t_eq (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      Ψ_t t = ∫⁻ ξ_raw, preArrivalWorkloadENN (N_cond ξ_raw) t ∂P_raw := by
    dsimp [Ψ_t]
    simp only [ht.2, ↓reduceIte]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_raw_loc] with ξ_raw hloc
    exact preArrivalWorkloadTrunc_eq_of_forall_lt_top ht.2 hloc
  let I_t : Set ℝ := Set.Ioc (0 : ℝ) 1
  let g_outer : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    I_t.indicator (fun t ↦ ENNReal.ofReal (2 * p.2) * Ψ_t t + ENNReal.ofReal (p.2 ^ 2)) p.1
  have hg_outer : Measurable g_outer := by
    have hm_b : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (2 * p.2) * Ψ_t p.1 + ENNReal.ofReal (p.2 ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).mul
        (hΨ_t_meas.comp measurable_fst)).add
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2))
    have heq : g_outer = ({p : ℝ × ℝ | p.1 ∈ I_t}).indicator
        (fun p ↦ ENNReal.ofReal (2 * p.2) * Ψ_t p.1 + ENNReal.ofReal (p.2 ^ 2)) := by
      ext p; dsimp [g_outer]; rw [Set.indicator_apply, Set.indicator_apply]
      by_cases hp : p.1 ∈ I_t <;> simp [hp]
    rw [heq]
    exact hm_b.indicator (measurableSet_Ioc.preimage measurable_fst)
  have hW_eq_g : (∫⁻ p, jumpWindowSet.indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (2 * p.2) *
          (∫⁻ ξ_raw, preArrivalWorkloadENN (N_cond ξ_raw) p.1 ∂P_raw) +
        ENNReal.ofReal (p.2 ^ 2)) p ∂Λ_cond) =
      ∫⁻ p, g_outer p ∂Λ_cond := by
    refine lintegral_congr fun p ↦ ?_
    dsimp [g_outer]
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hp1 : p.1 ∈ I_t
    · have hpW : p ∈ jumpWindowSet := ⟨hp1, Set.mem_univ _⟩
      simp [hp1, hpW, hΨ_t_eq p.1 hp1]
    · have hpW : p ∉ jumpWindowSet := fun h ↦ hp1 h.1
      simp [hp1, hpW]
  rw [hW_eq_g]
  dsimp [Λ_cond]
  rw [lintegral_prod _ hg_outer.aemeasurable]
  have hinner_b (t : ℝ) :
      (∫⁻ b, g_outer (t, b) ∂ν_B) =
        I_t.indicator (fun t ↦ ENNReal.ofReal (2 * b₁) * Ψ_t t + ENNReal.ofReal b₂) t := by
    dsimp [g_outer]
    simp only [Set.indicator_apply]
    by_cases ht : t ∈ I_t
    · simp only [ht, ↓reduceIte]
      rw [lintegral_add_right _ (by measurability),
        lintegral_mul_const _ (by measurability)]
      have hb1_l : (∫⁻ b, ENNReal.ofReal (2 * b) ∂ν_B) = ENNReal.ofReal (2 * b₁) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hb₁_int.const_mul 2)
          (hB_supp.mono fun b hb ↦ mul_nonneg (by norm_num) hb.1),
          integral_const_mul]
      have hb2_l : (∫⁻ b, ENNReal.ofReal (b ^ 2) ∂ν_B) = ENNReal.ofReal b₂ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hb₂_int
          (ae_of_all _ fun b ↦ sq_nonneg b)]
      rw [hb1_l, hb2_l]
    · simp [ht]
  simp_rw [hinner_b]
  let μ_F := volume.withDensity fun t ↦ ENNReal.ofReal (ε * F (c * t) ω₁)
  have hμF_I : μ_F I_t = ENNReal.ofReal (∫ t in I_t, ε * F (c * t) ω₁) := by
    dsimp [μ_F]
    rw [withDensity_apply _ measurableSet_Ioc]
    have hint_F_I : Integrable (fun t ↦ ε * F (c * t) ω₁) (volume.restrict I_t) := by
      refine Integrable.of_bound
        ((measurable_const.mul ((hF_stat.measurable.comp
          ((measurable_const.mul measurable_id).prodMk measurable_const)))).aestronglyMeasurable)
        (ε * M) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε (hF_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (hF_le _ _) hε
    rw [ofReal_integral_eq_lintegral_ofReal hint_F_I
      (ae_of_all _ fun t ↦ mul_nonneg hε (hF_nonneg _ _))]
  rw [lintegral_indicator measurableSet_Ioc,
    lintegral_add_right _ measurable_const,
    lintegral_const_mul _ hΨ_t_meas]
  have hterm2 : (∫⁻ _ in I_t, ENNReal.ofReal b₂ ∂μ_F) =
      ENNReal.ofReal (b₂ * ∫ t in I_t, ε * F (c * t) ω₁) := by
    rw [setLIntegral_const, hμF_I, ← ENNReal.ofReal_mul hb₂_nn]
  have hterm1 : (∫⁻ t in I_t, Ψ_t t ∂μ_F) =
      ∫⁻ t in I_t, ENNReal.ofReal (ε * F (c * t) ω₁) * Ψ_t t ∂volume := by
    dsimp [μ_F]
    have hf_den : Measurable fun t : ℝ ↦ ENNReal.ofReal (ε * F (c * t) ω₁) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (hF_stat.measurable.comp ((measurable_const.mul measurable_id).prodMk measurable_const)))
    rw [restrict_withDensity measurableSet_Ioc,
      lintegral_withDensity_eq_lintegral_mul _ hf_den hΨ_t_meas]
    rfl
  rw [hterm1, hterm2]
  congr 2
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [hΨ_t_eq t ht]

private lemma integral_f_jumps_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ)
    (hjumps_int : Integrable (fun ω : CoxSampleSpace Ω_F ↦
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ,
        (2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2)
          ∂(retainedMarkedConfig F M c ω)) (coxMeasure P_F ν_B (ε * M)))
    (hjumps_nonneg : ∀ᵐ ω ∂(coxMeasure P_F ν_B (ε * M)), 0 ≤
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ,
        (2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2)
          ∂(retainedMarkedConfig F M c ω)) :
    (∫ ω, ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ,
        (2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2)
          ∂(retainedMarkedConfig F M c ω) ∂(coxMeasure P_F ν_B (ε * M))) =
      2 * (∫ b, b ∂ν_B) *
        (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂(coxMeasure P_F ν_B (ε * M))) +
      (∫ b, b ^ 2 ∂ν_B) * ε * (∫ ω₁, F 0 ω₁ ∂P_F) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  let f_jumps (ω : CoxSampleSpace Ω_F) : ℝ :=
    ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ,
      (2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2)
        ∂(retainedMarkedConfig F M c ω)
  have hb₁_nn : 0 ≤ b₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hB_supp] with b hb; exact hb.1
  have hb₂_nn : 0 ≤ b₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have ha_nn : 0 ≤ a := integral_nonneg fun ω₁ ↦ hF_nonneg 0 ω₁
  have hV_int (s : ℝ) : Integrable (retainedWorkload F M c s) P := by
    simpa only [pow_one] using integrable_retainedWorkload_pow
      P_F ν_B hB_pos hB_supp hε hM hstab hF_stat.measurable hF_le c s 1
  have hFV_int (s : ℝ) : Integrable (fun ω ↦ ε * F (c * s) ω.1 * retainedWorkload F M c s ω) P := by
    refine ((hV_int s).const_mul (ε * M)).mono'
      (((measurable_const.mul ((hF_stat.measurable_eval (c * s)).comp
        measurable_fst)).aemeasurable.mul (hV_int s).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε,
      abs_of_nonneg (hF_nonneg (c * s) ω.1),
      abs_of_nonneg (retainedWorkload_nonneg F M c s ω)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF_le (c * s) ω.1) hε)
      (retainedWorkload_nonneg F M c s ω)
  have hae_intVal := ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)
  have hae_ret_intVal : ∀ᵐ ω ∂P, (retainedMarkedConfig F M c ω).IsIntegerValued := by
    have hraw0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      (coxRawIntensity ν_B (ε * M))
    have hsf_raw : SigmaFinite (coxRawIntensity ν_B (ε * M)) := by
      refine ⟨⟨{
        set := fun n : ℕ ↦ (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ) ×ˢ Set.Iic (n : ℝ≥0)
        set_mem := fun _ ↦ Set.mem_univ _
        finite := fun n ↦ by
          rw [coxRawIntensity_def, Measure.prod_prod, smul_apply, smul_eq_mul, Measure.prod_prod,
            measure_univ, mul_one, Real.volume_Ioc, TauCeti.nnvolume_Iic]
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            ENNReal.coe_lt_top
        spanning := by
          ext ⟨⟨t, b⟩, u⟩
          simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, Set.mem_Iic,
            and_true, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_ge (max (|t| + 1) (u : ℝ))
          refine ⟨n, ⟨?_, ?_⟩, ?_⟩
          · have := (le_max_left (|t| + 1) (u : ℝ)).trans hn; linarith [neg_abs_le t]
          · have := (le_max_left (|t| + 1) (u : ℝ)).trans hn; linarith [le_abs_self t]
          · exact_mod_cast (le_max_right (|t| + 1) (u : ℝ)).trans hn
      }⟩⟩
    have hraw_int : ∀ᵐ ξ_raw ∂P_raw, ξ_raw.IsIntegerValued :=
      @TauCeti.Probability.IsPoissonRandomMeasure.ae_isIntegerValued
        _ _ _ _ _ _ _ hraw0 inferInstance hsf_raw
    have hae_snd := (Measure.quasiMeasurePreserving_snd (μ := P_F) (ν := P_raw)).ae hraw_int
    filter_upwards [hae_snd] with ω hξ
    rw [retainedMarkedConfig_def]
    exact hξ.restrict.map
  have hae_simple := ae_fullMarkedConfig_simple_Ioc P_F ν_B (mul_nonneg hε hM.le)
  have hae_marks := ae_fullMarkedConfig_marks_mem P_F ν_B (ε * M) B_max hB_supp
  have hae_fin0 := ae_reichWorkloadENN_fullMarkedConfig_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab
  have hae_A := aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c
  let A_mk := hae_A.mk (retainedMarkedConfig F M c)
  have hA_mk_meas : Measurable A_mk := hae_A.measurable_mk
  have hlhs_fub : ENNReal.ofReal (∫ ω, f_jumps ω ∂P) =
      ∫⁻ ω₁, ∫⁻ ξ_raw, ∫⁻ p, jumpDensityENN (p, retainedMarkedConfig F M c (ω₁, ξ_raw))
        ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw ∂P_F := by
    rw [ofReal_integral_eq_lintegral_ofReal hjumps_int hjumps_nonneg]
    let κ_k (k : ℕ) : ProbabilityTheory.Kernel (CoxSampleSpace Ω_F) (ℝ × ℝ) :=
      ⟨fun ω ↦ if A_mk ω jumpWindowSet ≤ (k : ℝ≥0∞) then (A_mk ω).restrict jumpWindowSet else 0, by
        have hSk : MeasurableSet {μ : Measure (ℝ × ℝ) | μ jumpWindowSet ≤ (k : ℝ≥0∞)} :=
          measurableSet_le (Measure.measurable_coe measurableSet_jumpWindowSet) measurable_const
        refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
        have h1 : (fun ω : CoxSampleSpace Ω_F ↦
              (if A_mk ω jumpWindowSet ≤ (k : ℝ≥0∞) then
                (A_mk ω).restrict jumpWindowSet else 0) E) =
            (A_mk ⁻¹' {μ : Measure (ℝ × ℝ) | μ jumpWindowSet ≤ (k : ℝ≥0∞)}).indicator
              fun ω ↦ A_mk ω (E ∩ jumpWindowSet) := by
          ext ω
          by_cases hω : A_mk ω jumpWindowSet ≤ (k : ℝ≥0∞) <;>
            simp [hω, Measure.restrict_apply hE]
        rw [h1]
        exact ((Measure.measurable_coe (hE.inter measurableSet_jumpWindowSet)).comp
          hA_mk_meas).indicator (hA_mk_meas hSk)⟩
    have hfin_κ (k : ℕ) : ProbabilityTheory.IsFiniteKernel (κ_k k) :=
      ⟨⟨k, ENNReal.natCast_lt_top k, fun ω ↦ by
        dsimp [κ_k]
        split_ifs with hω
        · rwa [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        · simp⟩⟩
    let Φ_J : CoxSampleSpace Ω_F → ℝ≥0∞ :=
      fun ω ↦ ⨆ k : ℕ, ∫⁻ p, jumpDensityENN (p, A_mk ω) ∂(κ_k k ω)
    have hΦ_J : Measurable Φ_J := by
      refine Measurable.iSup fun k ↦ ?_
      have : ProbabilityTheory.IsFiniteKernel (κ_k k) := hfin_κ k
      exact Measurable.lintegral_kernel_prod_right' (κ := κ_k k)
        (measurable_jumpDensityENN.comp (measurable_snd.prodMk (hA_mk_meas.comp measurable_fst)))
    have hae_J : (fun ω ↦ ENNReal.ofReal (f_jumps ω)) =ᵐ[P] Φ_J := by
      filter_upwards [hae_intVal, hae_ret_intVal, hae_simple, hae_marks, hae_fin0,
        hae_A.ae_eq_mk] with ω ⟨_, hlocV⟩ hintA hsimpV hmarksV hfin0 hAmk
      have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
      have hfin_W : retainedMarkedConfig F M c ω jumpWindowSet < ∞ :=
        (hle _).trans_lt (hlocV 0 1)
      have hsimp_A : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          retainedMarkedConfig F M c ω ({t} ×ˢ Set.univ) ≤ 1 := fun t ht ↦
        (hle _).trans (hsimpV t ht)
      obtain ⟨s_fin, hs_mem, hs_inj, hs_eq⟩ := exists_finset_eq_sum_dirac_of_simple_Ioc
        hintA hfin_W hsimp_A (ae_mono hle hmarksV)
      have hloc_k : ∀ k : ℕ, retainedMarkedConfig F M c ω
          (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞ := fun k ↦ (hle _).trans_lt (hlocV _ _)
      have hint_on : IntegrableOn
          (fun p : ℝ × ℝ ↦
            2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2)
          jumpWindowSet (retainedMarkedConfig F M c ω) := by
        dsimp [jumpWindowSet]
        rw [IntegrableOn, hs_eq]
        exact (integrable_and_integral_sum_dirac _ _).1
      have hnn_on : ∀ᵐ p ∂((retainedMarkedConfig F M c ω).restrict jumpWindowSet),
          0 ≤ 2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2 := by
        have hmA : ∀ᵐ p ∂(retainedMarkedConfig F M c ω), 0 ≤ p.2 :=
          (ae_iff.mpr (ae_mono hle hmarksV)).mono fun _ hp ↦ hp.1
        filter_upwards [ae_restrict_of_ae hmA] with p hp
        have hpre_nn : 0 ≤ preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 :=
          preArrivalWorkload_nonneg _ _
        positivity
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge (retainedMarkedConfig F M c ω jumpWindowSet).toReal
      have hW_le_k₀ : retainedMarkedConfig F M c ω jumpWindowSet ≤ (k₀ : ℝ≥0∞) := by
        calc retainedMarkedConfig F M c ω jumpWindowSet
            = ENNReal.ofReal (retainedMarkedConfig F M c ω jumpWindowSet).toReal :=
              (ENNReal.ofReal_toReal hfin_W.ne).symm
          _ ≤ ENNReal.ofReal (k₀ : ℝ) := ENNReal.ofReal_le_ofReal hk₀
          _ = (k₀ : ℝ≥0∞) := ENNReal.ofReal_natCast k₀
      have hΦ_eq : Φ_J ω = ∫⁻ p in jumpWindowSet, jumpDensityENN (p, retainedMarkedConfig F M c ω)
          ∂(retainedMarkedConfig F M c ω) := by
        dsimp [Φ_J]
        refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ ?_)
        · dsimp [κ_k, A_mk]
          simp only [← hAmk]
          split_ifs with hω
          · rfl
          · simp
        · dsimp [κ_k, A_mk]
          simp only [← hAmk, hW_le_k₀, ↓reduceIte, le_rfl]
      dsimp [A_mk, f_jumps] at hΦ_eq ⊢
      rw [hΦ_eq, ← show jumpWindowSet = Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ from rfl,
        ofReal_integral_eq_lintegral_ofReal hint_on hnn_on]
      have h_rhs_w :
          (∫⁻ p in jumpWindowSet, jumpDensityENN (p, retainedMarkedConfig F M c ω)
            ∂(retainedMarkedConfig F M c ω)) =
          ∫⁻ p in jumpWindowSet,
            (ENNReal.ofReal (2 * p.2) *
              preArrivalWorkloadTrunc (p.1, retainedMarkedConfig F M c ω) +
              ENNReal.ofReal (p.2 ^ 2)) ∂(retainedMarkedConfig F M c ω) := by
        refine setLIntegral_congr_fun measurableSet_jumpWindowSet fun p hp ↦ ?_
        dsimp [jumpDensityENN]
        rw [Set.indicator_of_mem hp]
      rw [h_rhs_w]
      dsimp [jumpWindowSet]
      rw [hs_eq, lintegral_sum_dirac, lintegral_sum_dirac]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_mem := hs_mem p hp
      have hp1 : p.1 ≤ 1 := hp_mem.1.2
      have hb_nn : 0 ≤ p.2 := hp_mem.2.1
      have hfin_ioc : ennrealWorkIoc (retainedMarkedConfig F M c ω) 0 p.1 < ⊤ :=
        ennrealWorkIoc_lt_top_of_isIntegerValued hintA 0 p.1
          ((measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hp1) Set.Subset.rfl)).trans_lt
            hfin_W)
      have hpre_fin : preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1 < ⊤ :=
        (preArrivalWorkloadENN_le_add_ennrealWorkIoo
          (retainedMarkedConfig F M c ω) hp_mem.1.1).trans_lt
          (ENNReal.add_lt_top.mpr
            ⟨lt_of_le_of_lt (reichWorkloadENN_mono
              (by simpa only [Measure.markedShift_zero] using hle)) hfin0,
            (ennrealWorkIoo_le_ennrealWorkIoc _ _ _).trans_lt hfin_ioc⟩)
      rw [preArrivalWorkloadTrunc_eq_of_forall_lt_top hp1 hloc_k,
        preArrivalWorkload_apply,
        ENNReal.ofReal_add (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hb_nn)
          (sq_nonneg p.2),
        ENNReal.ofReal_mul (mul_nonneg zero_le_two ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_toReal hpre_fin.ne, ENNReal.ofReal_mul zero_le_two]
      ring
    rw [lintegral_congr_ae hae_J]
    dsimp only [P]
    rw [coxMeasure_def, lintegral_prod _ hΦ_J.aemeasurable]
    refine lintegral_congr_ae ?_
    have hae_pair := Measure.ae_ae_of_ae_prod hae_A.ae_eq_mk
    filter_upwards [hae_pair, Measure.ae_ae_of_ae_prod hae_intVal] with ω₁ hω₁_raw hω₁_int
    refine lintegral_congr_ae ?_
    filter_upwards [hω₁_raw, hω₁_int] with ξ_raw hAmk ⟨_, hlocV⟩
    have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le (ω₁, ξ_raw)
    have hfin_W : retainedMarkedConfig F M c (ω₁, ξ_raw) jumpWindowSet < ∞ :=
      (hle _).trans_lt (hlocV 0 1)
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (retainedMarkedConfig F M c (ω₁, ξ_raw) jumpWindowSet).toReal
    have hW_le_k₀ : retainedMarkedConfig F M c (ω₁, ξ_raw) jumpWindowSet ≤ (k₀ : ℝ≥0∞) := by
      calc retainedMarkedConfig F M c (ω₁, ξ_raw) jumpWindowSet
          = ENNReal.ofReal (retainedMarkedConfig F M c (ω₁, ξ_raw) jumpWindowSet).toReal :=
            (ENNReal.ofReal_toReal hfin_W.ne).symm
        _ ≤ ENNReal.ofReal (k₀ : ℝ) := ENNReal.ofReal_le_ofReal hk₀
        _ = (k₀ : ℝ≥0∞) := ENNReal.ofReal_natCast k₀
    have hΦ_eq : Φ_J (ω₁, ξ_raw) =
        ∫⁻ p in jumpWindowSet, jumpDensityENN (p, retainedMarkedConfig F M c (ω₁, ξ_raw))
          ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) := by
      dsimp [Φ_J]
      refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ ?_)
      · dsimp [κ_k, A_mk]
        simp only [← hAmk]
        split_ifs with hω
        · rfl
        · simp
      · dsimp [κ_k, A_mk]
        simp only [← hAmk, hW_le_k₀, ↓reduceIte, le_rfl]
    rw [hΦ_eq, ← lintegral_indicator measurableSet_jumpWindowSet]
    classical
    refine lintegral_congr fun p ↦ ?_
    rw [Set.indicator_apply]
    by_cases hp : p ∈ jumpWindowSet
    · simp [hp]
    · dsimp [jumpDensityENN]
      simp [hp]
  let Ψ_pair : (Ω_F × ℝ) × Measure ((ℝ × ℝ) × ℝ≥0) → ℝ≥0∞ := fun z ↦
    if z.1.2 ≤ 1 then preArrivalWorkloadTrunc (z.1.2, A_mk (z.1.1, z.2)) else 0
  have hΨ_pair : Measurable Ψ_pair :=
    Measurable.ite (measurableSet_le (measurable_snd.comp measurable_fst) measurable_const)
      (measurable_preArrivalWorkloadTrunc.comp
        ((measurable_snd.comp measurable_fst).prodMk
          (hA_mk_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      measurable_const
  let Φ_pair : Ω_F × ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ ξ_raw, Ψ_pair (p, ξ_raw) ∂P_raw
  have hΦ_pair : Measurable Φ_pair := Measurable.lintegral_prod_right' hΨ_pair
  have hm_prod_F : Measurable fun p : Ω_F × ℝ ↦
      ENNReal.ofReal (ε * F (c * p.2) p.1) * Φ_pair p :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hF_stat.measurable.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)))).mul
      hΦ_pair
  have hae_raw_box : ∀ᵐ ξ_raw ∂P_raw, ∀ k : ℕ,
      (Measure.map Prod.fst (ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}))
        (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞ := by
    refine ae_all_iff.mpr fun k : ℕ ↦ ?_
    have hraw0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      (coxRawIntensity ν_B (ε * M))
    have hacc := hraw0.acceptance_le (f := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) measurable_const
    have hden1 : (ENNReal.ofReal (ε * M) • (volume.prod ν_B)).withDensity
        (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) = ENNReal.ofReal (ε * M) • (volume.prod ν_B) := by
      ext E _; simp
    rw [hden1] at hacc
    refine hacc.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let T1 : ℝ≥0∞ := ∫⁻ ω₁, (∫⁻ (t : ℝ) in Set.Ioc (0 : ℝ) 1,
    ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t)) ∂P_F
  let T2 : ℝ≥0∞ := ∫⁻ ω₁, ENNReal.ofReal (b₂ * ∫ t in Set.Ioc (0 : ℝ) 1, ε * F (c * t) ω₁) ∂P_F
  have hrhs_fub : ENNReal.ofReal (∫ ω, f_jumps ω ∂P) = ENNReal.ofReal (2 * b₁) * T1 + T2 := by
    rw [hlhs_fub]
    have hinner_mecke : (∫⁻ ω₁, ∫⁻ ξ_raw, ∫⁻ p,
          jumpDensityENN (p, retainedMarkedConfig F M c (ω₁, ξ_raw))
            ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw ∂P_F) =
        ∫⁻ ω₁, (ENNReal.ofReal (2 * b₁) *
          (∫⁻ t in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (ε * F (c * t) ω₁) *
              ∫⁻ ξ_raw, preArrivalWorkloadENN
                (retainedMarkedConfig F M c (ω₁, ξ_raw)) t ∂P_raw) +
          ENNReal.ofReal (b₂ * ∫ t in Set.Ioc (0 : ℝ) 1, ε * F (c * t) ω₁)) ∂P_F :=
      lintegral_congr fun ω₁ ↦ mecke_cond_jumps ν_B hB_supp hε hM hF_stat hF_nonneg hF_le c ω₁
    rw [hinner_mecke]
    have hm_T1 : Measurable fun ω₁ : Ω_F ↦
        ENNReal.ofReal (2 * b₁) * ∫⁻ (t : ℝ) in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) :=
      (Measurable.lintegral_prod_right' hm_prod_F).const_mul _
    have hae_T1 : (fun ω₁ : Ω_F ↦
          ENNReal.ofReal (2 * b₁) * ∫⁻ (t : ℝ) in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (ε * F (c * t) ω₁) *
              ∫⁻ ξ_raw, preArrivalWorkloadENN
                (retainedMarkedConfig F M c (ω₁, ξ_raw)) t ∂P_raw) =ᵐ[P_F]
        fun ω₁ : Ω_F ↦ ENNReal.ofReal (2 * b₁) * ∫⁻ (t : ℝ) in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) := by
      have hae_pair := Measure.ae_ae_of_ae_prod hae_A.ae_eq_mk
      filter_upwards [hae_pair] with ω₁ hω₁_raw
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      congr 1
      dsimp [Φ_pair, Ψ_pair]
      simp only [ht.2, ↓reduceIte]
      refine lintegral_congr_ae ?_
      filter_upwards [hω₁_raw, hae_raw_box] with ξ_raw hAmk hbox
      dsimp [A_mk]
      rw [← hAmk]
      have hloc_k : ∀ k : ℕ, retainedMarkedConfig F M c (ω₁, ξ_raw)
          (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞ := fun k ↦
        (retainedMarkedConfig_le_fullMarkedConfig hM hF_le (ω₁, ξ_raw) _).trans_lt (hbox k)
      exact (preArrivalWorkloadTrunc_eq_of_forall_lt_top ht.2 hloc_k).symm
    have hae_sum : (fun ω₁ : Ω_F ↦
          (ENNReal.ofReal (2 * b₁) * ∫⁻ (t : ℝ) in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (ε * F (c * t) ω₁) *
              ∫⁻ ξ_raw, preArrivalWorkloadENN
                (retainedMarkedConfig F M c (ω₁, ξ_raw)) t ∂P_raw) +
          ENNReal.ofReal (b₂ * ∫ t in Set.Ioc (0 : ℝ) 1, ε * F (c * t) ω₁)) =ᵐ[P_F]
        fun ω₁ : Ω_F ↦
          (ENNReal.ofReal (2 * b₁) * ∫⁻ (t : ℝ) in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t)) +
          ENNReal.ofReal (b₂ * ∫ t in Set.Ioc (0 : ℝ) 1, ε * F (c * t) ω₁) :=
      hae_T1.mono fun _ h ↦ congrArg (· + _) h
    rw [lintegral_congr_ae hae_sum, lintegral_add_left' hm_T1.aemeasurable,
      lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_prod_F)]
  have hT1_eq : T1 = ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) := by
    dsimp [T1]
    rw [← lintegral_prod _ hm_prod_F.aemeasurable, lintegral_prod_symm _ hm_prod_F.aemeasurable]
    have hinner_t (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
        (∫⁻ ω₁, ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) ∂P_F) =
          ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) := by
      have hm_ω : Measurable fun ω : CoxSampleSpace Ω_F ↦
          ENNReal.ofReal (ε * F (c * t) ω.1) * Ψ_pair ((ω.1, t), ω.2) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((hF_stat.measurable_eval (c * t)).comp measurable_fst))).mul
          (hΨ_pair.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
      have hprod_t : (∫⁻ ω₁, ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) ∂P_F) =
          ∫⁻ ω, ENNReal.ofReal (ε * F (c * t) ω.1) * Ψ_pair ((ω.1, t), ω.2) ∂P := by
        dsimp only [P, Φ_pair]
        rw [coxMeasure_def, lintegral_prod _ hm_ω.aemeasurable]
        refine lintegral_congr fun ω₁ ↦ ?_
        dsimp only
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hprod_t]
      have hae_no_atom : ∀ᵐ ω ∂P, fullMarkedConfig ω ({t} ×ˢ Set.univ) = 0 := by
        have hP_full := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B (ε * M)
        have hmeas_c : Measurable fun ω : CoxSampleSpace Ω_F ↦
            fullMarkedConfig ω ({t} ×ˢ Set.univ) :=
          (Measure.measurable_coe ((measurableSet_singleton t).prod MeasurableSet.univ)).comp
            measurable_fullMarkedConfig
        have h0 : ∫⁻ ω, fullMarkedConfig ω ({t} ×ˢ Set.univ) ∂P = 0 := by
          have heq_l : (∫⁻ ω, fullMarkedConfig ω ({t} ×ˢ Set.univ) ∂P) =
              ∫⁻ ω, ∫⁻ p, ({t} ×ˢ (Set.univ : Set ℝ)).indicator 1 p
                ∂(fullMarkedConfig ω) ∂P :=
            lintegral_congr fun ω ↦
              (lintegral_indicator_one ((measurableSet_singleton t).prod MeasurableSet.univ)).symm
          rw [heq_l, hP_full.lintegral_lintegral_eq
            (measurable_one.indicator ((measurableSet_singleton t).prod MeasurableSet.univ)),
            lintegral_smul_measure, smul_eq_mul,
            lintegral_indicator_one ((measurableSet_singleton t).prod MeasurableSet.univ),
            Measure.prod_prod, Real.volume_singleton, zero_mul, mul_zero]
        exact lintegral_eq_zero_iff hmeas_c |>.mp h0
      have hae_fin_t : ∀ᵐ ω ∂P,
          reichWorkloadENN ((fullMarkedConfig ω).markedShift t) < ⊤ :=
        ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top
          P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab t
      have hae_eq_t : (fun ω : CoxSampleSpace Ω_F ↦
            ENNReal.ofReal (ε * F (c * t) ω.1) * Ψ_pair ((ω.1, t), ω.2)) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (ε * F (c * t) ω.1 * retainedWorkload F M c t ω) := by
        filter_upwards [hae_A.ae_eq_mk, hae_intVal, hae_no_atom, hae_fin_t] with
          ω hAmk ⟨_, hlocV⟩ hno hfin_t
        have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
        have hloc_k : ∀ k : ℕ, retainedMarkedConfig F M c ω
            (Set.Ioc (-(k : ℝ)) 1 ×ˢ Set.univ) < ∞ := fun k ↦ (hle _).trans_lt (hlocV _ _)
        dsimp [Ψ_pair]
        simp only [ht.2, ↓reduceIte]
        dsimp [A_mk]
        rw [← hAmk,
          preArrivalWorkloadTrunc_eq_of_forall_lt_top ht.2 hloc_k,
          preArrivalWorkloadENN_eq_reichWorkloadENN_of_apply_singleton_eq_zero
            (le_zero_iff.mp ((hle _).trans (le_of_eq hno)))]
        have hshift_le : (retainedMarkedConfig F M c ω).markedShift t ≤
            (fullMarkedConfig ω).markedShift t := by
          rw [Measure.markedShift_def, Measure.markedShift_def]
          exact Measure.map_mono hle
            (((measurable_sub_const' t).comp measurable_fst).prodMk measurable_snd)
        have hret_fin : reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift t) < ⊤ :=
          (reichWorkloadENN_mono hshift_le).trans_lt hfin_t
        rw [retainedWorkload_def, reichWorkloadAt_apply, reichWorkload_apply,
          ENNReal.ofReal_mul (mul_nonneg hε (hF_nonneg _ _)),
          ENNReal.ofReal_toReal hret_fin.ne]
      rw [lintegral_congr_ae hae_eq_t,
        ← ofReal_integral_eq_lintegral_ofReal (hFV_int t)
          (ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
            (retainedWorkload_nonneg F M c t ω))]
      congr 1
      have hpair := retainedWorkload_pair_identDistrib P_F ν_B hB_pos hB_supp hε hM hstab
        hF_stat hF_nonneg hF_le c t
      have hm_fn : Measurable fun p : ℝ × ℝ ↦ ε * p.1 * p.2 :=
        (measurable_const.mul measurable_fst).mul measurable_snd
      exact (hpair.comp hm_fn).integral_eq
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner_t, setLIntegral_const,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  let μ_s : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hT2_eq : T2 = ENNReal.ofReal (b₂ * ε * a) := by
    dsimp [T2]
    have hm_F_prod : Measurable fun p : Ω_F × ℝ ↦ b₂ * (ε * F (c * p.2) p.1) :=
      measurable_const.mul (measurable_const.mul
        (hF_stat.measurable.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)))
    have hint_F_prod : Integrable (fun p : Ω_F × ℝ ↦ b₂ * (ε * F (c * p.2) p.1))
        (P_F.prod μ_s) := by
      refine Integrable.of_bound hm_F_prod.aestronglyMeasurable (b₂ * (ε * M)) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb₂_nn (mul_nonneg hε (hF_nonneg _ _)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF_le _ _) hε) hb₂_nn
    have hinner_int (ω₁ : Ω_F) :
        (b₂ * ∫ t in Set.Ioc (0 : ℝ) 1, ε * F (c * t) ω₁) =
          ∫ t in Set.Ioc (0 : ℝ) 1, b₂ * (ε * F (c * t) ω₁) :=
      (integral_const_mul b₂ _).symm
    simp_rw [hinner_int]
    have hnn_outer : ∀ ω₁ : Ω_F, 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, b₂ * (ε * F (c * t) ω₁) := fun ω₁ ↦
      setIntegral_nonneg measurableSet_Ioc fun t _ ↦
        mul_nonneg hb₂_nn (mul_nonneg hε (hF_nonneg _ _))
    have hint_outer : Integrable (fun ω₁ : Ω_F ↦ ∫ t in Set.Ioc (0 : ℝ) 1, b₂ * (ε * F (c * t) ω₁))
        P_F :=
      hint_F_prod.integral_prod_left
    rw [← ofReal_integral_eq_lintegral_ofReal hint_outer (ae_of_all _ hnn_outer)]
    congr 1
    rw [integral_integral_swap hint_F_prod]
    have hinner_t (t : ℝ) :
        (∫ ω₁ : Ω_F, b₂ * (ε * F (c * t) ω₁) ∂P_F) = b₂ * ε * a := by
      rw [integral_const_mul, integral_const_mul,
        (hF_stat.identDistrib_apply (c * t) 0).integral_eq]
      dsimp [a]; ring
    simp_rw [hinner_t, integral_const]
    have hvol : μ_s.real Set.univ = 1 := by
      dsimp [μ_s, Measure.real]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
      simp
    rw [hvol, smul_eq_mul, one_mul]
  have h_enn : ENNReal.ofReal (∫ ω, f_jumps ω ∂P) =
      ENNReal.ofReal
        (2 * b₁ * (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) + b₂ * ε * a) := by
    rw [hrhs_fub, hT1_eq, hT2_eq,
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hb₁_nn),
      ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg zero_le_two hb₁_nn)
          (integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
            (retainedWorkload_nonneg F M c 0 ω)))
        (mul_nonneg (mul_nonneg hb₂_nn hε) ha_nn)]
  have h_lhs_nn : 0 ≤ ∫ ω, f_jumps ω ∂P := integral_nonneg_of_ae hjumps_nonneg
  have h_rhs_nn : 0 ≤ 2 * b₁ * (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) + b₂ * ε * a :=
    add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hb₁_nn)
        (integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
          (retainedWorkload_nonneg F M c 0 ω)))
      (mul_nonneg (mul_nonneg hb₂_nn hε) ha_nn)
  exact (ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn).mp h_enn

/-- Stationary workload balance (`\eqref{eq:balance}`): for any bounded stationary environment
`0 ≤ F ≤ M` with mean `a = 𝔼[F(0)]` and bounded nonnegative service marks `B` with `ε M b₁ < 1`,
`𝔼[V(0)] = ε a b₂ / 2 + b₁ 𝔼[ε F(0) V(0)]`. -/
theorem stationary_workload_balance {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) :
    ∫ ω, retainedWorkload F M c 0 ω ∂(coxMeasure P_F ν_B (ε * M)) =
      (ε * (∫ ω₁, F 0 ω₁ ∂P_F) * (∫ b, b ^ 2 ∂ν_B)) / 2 +
        (∫ b, b ∂ν_B) *
          ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂(coxMeasure P_F ν_B (ε * M)) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have hProb_raw : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  have hb₁_nn : 0 ≤ b₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hB_supp] with b hb; exact hb.1
  have hb₂_nn : 0 ≤ b₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (B_max ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B_max ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  have ha_nn : 0 ≤ a := integral_nonneg fun ω₁ ↦ hF_nonneg 0 ω₁
  have hF_int (s : ℝ) : Integrable (F s) P_F :=
    Integrable.of_bound (hF_stat.measurable_eval s).aestronglyMeasurable M
      (Eventually.of_forall fun ω₁ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg s ω₁)]; exact hF_le s ω₁)
  have hV_int (s : ℝ) : Integrable (retainedWorkload F M c s) P := by
    simpa only [pow_one] using integrable_retainedWorkload_pow
      P_F ν_B hB_pos hB_supp hε hM hstab hF_stat.measurable hF_le c s 1
  have hV2_int (s : ℝ) : Integrable (fun ω ↦ (retainedWorkload F M c s ω) ^ 2) P :=
    integrable_retainedWorkload_pow
      P_F ν_B hB_pos hB_supp hε hM hstab hF_stat.measurable hF_le c s 2
  have hFV_int (s : ℝ) : Integrable (fun ω ↦ ε * F (c * s) ω.1 * retainedWorkload F M c s ω) P := by
    refine ((hV_int s).const_mul (ε * M)).mono'
      (((measurable_const.mul ((hF_stat.measurable_eval (c * s)).comp
        measurable_fst)).aemeasurable.mul (hV_int s).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε,
      abs_of_nonneg (hF_nonneg (c * s) ω.1),
      abs_of_nonneg (retainedWorkload_nonneg F M c s ω)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF_le (c * s) ω.1) hε)
      (retainedWorkload_nonneg F M c s ω)
  -- Step 1: Pathwise workload balance on `(0, 1]` almost surely under `P`.
  have hae_intVal := ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)
  have hae_ret_intVal : ∀ᵐ ω ∂P, (retainedMarkedConfig F M c ω).IsIntegerValued := by
    have hraw0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      (coxRawIntensity ν_B (ε * M))
    have hsf_raw : SigmaFinite (coxRawIntensity ν_B (ε * M)) := by
      refine ⟨⟨{
        set := fun n : ℕ ↦ (Set.Ioc (-(n : ℝ)) (n : ℝ) ×ˢ Set.univ) ×ˢ Set.Iic (n : ℝ≥0)
        set_mem := fun _ ↦ Set.mem_univ _
        finite := fun n ↦ by
          rw [coxRawIntensity_def, Measure.prod_prod, smul_apply, smul_eq_mul, Measure.prod_prod,
            measure_univ, mul_one, Real.volume_Ioc, TauCeti.nnvolume_Iic]
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            ENNReal.coe_lt_top
        spanning := by
          ext ⟨⟨t, b⟩, u⟩
          simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, Set.mem_Iic,
            and_true, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_ge (max (|t| + 1) (u : ℝ))
          refine ⟨n, ⟨?_, ?_⟩, ?_⟩
          · have := (le_max_left (|t| + 1) (u : ℝ)).trans hn; linarith [neg_abs_le t]
          · have := (le_max_left (|t| + 1) (u : ℝ)).trans hn; linarith [le_abs_self t]
          · exact_mod_cast (le_max_right (|t| + 1) (u : ℝ)).trans hn
      }⟩⟩
    have hraw_int : ∀ᵐ ξ_raw ∂P_raw, ξ_raw.IsIntegerValued :=
      @TauCeti.Probability.IsPoissonRandomMeasure.ae_isIntegerValued
        _ _ _ _ _ _ _ hraw0 inferInstance hsf_raw
    have hae_snd := (Measure.quasiMeasurePreserving_snd (μ := P_F) (ν := P_raw)).ae hraw_int
    filter_upwards [hae_snd] with ω hξ
    rw [retainedMarkedConfig_def]
    exact hξ.restrict.map
  have hae_simple := ae_fullMarkedConfig_simple_Ioc P_F ν_B (mul_nonneg hε hM.le)
  have hae_marks := ae_fullMarkedConfig_marks_mem P_F ν_B (ε * M) B_max hB_supp
  have hae_fin0 := ae_reichWorkloadENN_fullMarkedConfig_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab
  have hae_fin1 := ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab 1
  let f_drift (ω : CoxSampleSpace Ω_F) : ℝ :=
    -2 * ∫ s in (0 : ℝ)..1, retainedWorkload F M c s ω
  let f_jumps (ω : CoxSampleSpace Ω_F) : ℝ :=
    ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ,
      (2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2)
        ∂(retainedMarkedConfig F M c ω)
  have hae_path : ∀ᵐ ω ∂P,
      (retainedWorkload F M c 1 ω) ^ 2 - (retainedWorkload F M c 0 ω) ^ 2 =
        f_drift ω + f_jumps ω := by
    filter_upwards [hae_intVal, hae_ret_intVal, hae_simple, hae_marks, hae_fin0, hae_fin1] with
      ω ⟨_, hlocV⟩ hintA hsimpV hmarksV hfin0 hfin1
    have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
    have hfinA0 : reichWorkloadENN (retainedMarkedConfig F M c ω) < ⊤ :=
      lt_of_le_of_lt (reichWorkloadENN_mono hle) hfin0
    have hfin_W : retainedMarkedConfig F M c ω (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) < ∞ :=
      (hle _).trans_lt (hlocV 0 1)
    have hsimp_A : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        retainedMarkedConfig F M c ω ({t} ×ˢ Set.univ) ≤ 1 := fun t ht ↦
      (hle _).trans (hsimpV t ht)
    obtain ⟨s_fin, hs_mem, hs_inj, hs_eq⟩ := exists_finset_eq_sum_dirac_of_simple_Ioc
      hintA hfin_W hsimp_A (ae_mono hle hmarksV)
    have hbal := pathwise_workload_balance_finset (hT := zero_le_one) s_fin
      (fun p hp ↦ ⟨(hs_mem p hp).1, (hs_mem p hp).2.1⟩) hs_inj hfinA0 hs_eq
    have hjumps_eq : f_jumps ω =
        ∑ p ∈ s_fin,
          (2 * preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 * p.2 + p.2 ^ 2) := by
      dsimp [f_jumps]
      rw [hs_eq]
      exact (integrable_and_integral_sum_dirac _ _).2
    rw [hjumps_eq]
    exact hbal.2.2
  -- Step 2: Integrate the LHS (`= 0` by stationarity) and drift term (`= -2 𝔼[V(0)]` by Fubini).
  have hshift_V := retainedWorkload_identDistrib_shift P_F ν_B hB_pos hB_supp hε hM hstab
    hF_stat hF_nonneg hF_le c
  have hLHS_zero : ∫ ω, ((retainedWorkload F M c 1 ω) ^ 2 - (retainedWorkload F M c 0 ω) ^ 2) ∂P =
      0 := by
    rw [integral_sub (hV2_int 1) (hV2_int 0)]
    have hid1 : IdentDistrib (fun ω ↦ (retainedWorkload F M c 1 ω) ^ 2)
        (fun ω ↦ (retainedWorkload F M c 0 ω) ^ 2) P P :=
      (hshift_V 1).comp (measurable_id.pow_const 2)
    rw [hid1.integral_eq, sub_self]
  let μ_s : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hV_prod_meas : AEStronglyMeasurable
      (Function.uncurry fun (s : ℝ) (ω : CoxSampleSpace Ω_F) ↦ retainedWorkload F M c s ω)
      (μ_s.prod P) :=
    (aemeasurable_retainedWorkload_prod P_F ν_B hF_stat.measurable hM hF_le ε c
      ).comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := μ_s) (ν := P)).quasiMeasurePreserving
  have hV_prod_int : Integrable
      (Function.uncurry fun (s : ℝ) (ω : CoxSampleSpace Ω_F) ↦ retainedWorkload F M c s ω)
      (μ_s.prod P) := by
    rw [integrable_prod_iff hV_prod_meas]
    refine ⟨ae_of_all _ fun s ↦ hV_int s, ?_⟩
    have hconst : (fun s : ℝ ↦ ∫ ω, ‖retainedWorkload F M c s ω‖ ∂P) =
        fun _ ↦ ∫ ω, retainedWorkload F M c 0 ω ∂P := by
      ext s
      have habs : (fun ω ↦ ‖retainedWorkload F M c s ω‖) = retainedWorkload F M c s := by
        ext ω
        rw [Real.norm_eq_abs, abs_of_nonneg (retainedWorkload_nonneg F M c s ω)]
      rw [habs]
      exact (hshift_V s).integral_eq
    dsimp only [Function.uncurry]
    rw [hconst]
    exact integrable_const _
  have hdrift_int : Integrable f_drift P := by
    have h1 := (hV_prod_int.integral_prod_right).const_mul (-2)
    dsimp only [Function.uncurry] at h1
    simpa only [f_drift, intervalIntegral.integral_of_le zero_le_one] using h1
  have hdrift_eq : ∫ ω, f_drift ω ∂P = -2 * ∫ ω, retainedWorkload F M c 0 ω ∂P := by
    dsimp [f_drift]
    rw [integral_const_mul]
    congr 1
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap hV_prod_int]
    have hinner (s : ℝ) : ∫ ω, retainedWorkload F M c s ω ∂P = ∫ ω, retainedWorkload F M c 0 ω ∂P :=
      (hshift_V s).integral_eq
    simp_rw [hinner, integral_const]
    have hvol : μ_s.real Set.univ = 1 := by
      dsimp [μ_s, Measure.real]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
      simp
    rw [hvol, smul_eq_mul, one_mul]
  -- Step 3: Evaluate `∫ ω, f_jumps ω ∂P` via `lintegral_mecke` conditional on `ω₁ : Ω_F`.
  have hjumps_int : Integrable f_jumps P := by
    refine ((hV2_int 1).sub (hV2_int 0) |>.sub hdrift_int).congr ?_
    filter_upwards [hae_path] with ω hω
    dsimp only [Pi.sub_apply]
    linarith
  have hjumps_nonneg : ∀ᵐ ω ∂P, 0 ≤ f_jumps ω := by
    filter_upwards [hae_marks] with ω hmarksV
    have hmarksA : ∀ᵐ p ∂(retainedMarkedConfig F M c ω), 0 ≤ p.2 :=
      (ae_iff.mpr (ae_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω) hmarksV)).mono
        fun _ hp ↦ hp.1
    refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [hmarksA] with p hp
    have hpre_nn : 0 ≤ preArrivalWorkload (retainedMarkedConfig F M c ω) p.1 :=
      preArrivalWorkload_nonneg _ _
    positivity
  have hjumps_eq : ∫ ω, f_jumps ω ∂P =
      2 * b₁ * (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) + b₂ * ε * a :=
    integral_f_jumps_eq P_F ν_B hB_pos hB_supp hε hM hstab hF_stat hF_nonneg hF_le c
      hjumps_int hjumps_nonneg
  -- Step 4: Combine LHS, drift, and jumps to obtain `\eqref{eq:balance}`.
  have htotal : (0 : ℝ) = -2 * ∫ ω, retainedWorkload F M c 0 ω ∂P +
      (2 * b₁ * (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) + b₂ * ε * a) := by
    have h0 := hLHS_zero.symm
    rw [integral_congr_ae hae_path, integral_add hdrift_int hjumps_int, hdrift_eq, hjumps_eq] at h0
    exact h0
  have hbal_goal : (∫ ω, retainedWorkload F M c 0 ω ∂P) =
      (ε * a * b₂) / 2 + b₁ * ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P := by
    linarith
  exact hbal_goal

end Balance

end Papers.arxiv_2609_25084
