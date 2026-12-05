module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Papers.arxiv_2603_06019.BallVariational

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weak* Equivalence and `L^p → L^1` Continuity of Optimal Eigenvalue Sums

Formalization of the weak* density approximation of Radon signed measures by `L^1` step
functions, the `p → 1+` limit `lim_{p → 1+} \check{\mathbf{M}}_p(r) = \check{\mathbf{M}}(r)`
(`Lemma inner`), and lower boundedness of `λ₁ + λ₂` on `S_p[r]`
from `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.maxEigSumL1_eq_maxEigSumMeasureSphere`
* `Papers.arxiv_2603_06019.maxEigSumLp_le_maxEigSumL1`
* `Papers.arxiv_2603_06019.tendsto_maxEigSumLp_nhdsGT_one`
* `Papers.arxiv_2603_06019.tendsto_maxEigSumLp_ofReal_nhdsGT_one`
* `Papers.arxiv_2603_06019.bddBelow_potEigSum_lpSphere`
* `Papers.arxiv_2603_06019.ballVariational_unit_radius_witness`

## Source correspondence

* Equations `\label{Mr11}` (lines 325–327) and `\label{limit1}` (line 465).
* `Lemma inner` (`\label{inner}`, lines 463–467).

## Formalization Notes

None.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private def partSet (N k : ℕ) : Set ℝ :=
  if k = 0 then Icc 0 (1 / (N : ℝ)) else Ioc ((k : ℝ) / N) (((k : ℝ) + 1) / N)

private lemma measurableSet_partSet (N k : ℕ) : MeasurableSet (partSet N k) := by
  unfold partSet; split_ifs <;> measurability

private lemma partSet_subset_Icc {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    partSet N k ⊆ Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
  unfold partSet
  split_ifs with h0
  · exact Icc_subset_Icc_right ((div_le_one hNpos).mpr (by exact_mod_cast hN))
  · refine Ioc_subset_Icc_self.trans (Icc_subset_Icc ?_ ?_)
    · positivity
    · exact (div_le_one hNpos).mpr hk1

private lemma partSet_subset_Icc_bin {N k : ℕ} (hN : 0 < N) :
    partSet N k ⊆ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold partSet
  split_ifs with h0
  · subst h0; simp
  · exact Ioc_subset_Icc_self

private lemma right_endpoint_mem_partSet {N k : ℕ} (hN : 0 < N) :
    (((k : ℝ) + 1) / N) ∈ partSet N k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold partSet
  split_ifs with h0
  · subst h0; simp
  · refine ⟨div_lt_div_of_pos_right (by linarith) hNpos, le_rfl⟩

private lemma volume_real_partSet {N k : ℕ} (hN : 0 < N) :
    volume.real (partSet N k) = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold partSet
  split_ifs with h0
  · rw [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  · have hle : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    rw [measureReal_def, Real.volume_Ioc,
      show ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / (N : ℝ) by ring,
      ENNReal.toReal_ofReal (by positivity)]

private lemma pairwise_disjoint_partSet (N : ℕ) :
    Pairwise fun i j : Fin N ↦ Disjoint (partSet N i.1) (partSet N j.1) := by
  intro i j hij
  wlog hlt : i.1 < j.1
  · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    exact (this N hij.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro t hti htj
  have hj0 : j.1 ≠ 0 := by omega
  unfold partSet at hti htj
  rw [ite_eq_right hj0] at htj
  have h1 : t ≤ ((i.1 : ℝ) + 1) / N := by
    split_ifs at hti with hi0
    · rw [hi0, Nat.cast_zero, zero_add]
      exact hti.2
    · exact hti.2
  have h2 : ((i.1 : ℝ) + 1) / N ≤ (j.1 : ℝ) / N := by
    by_cases hN0 : N = 0
    · subst hN0; exact absurd i.2 (Nat.not_lt_zero _)
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hij_le : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast hlt
      exact div_le_div_of_nonneg_right hij_le hNpos.le
  linarith [htj.1]

private lemma iUnion_partSet_eq_Icc {N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin N, partSet N k.1) = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun k ↦ partSet_subset_Icc hN k.2) ?_
  intro t ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases ht1 : t ≤ 1 / (N : ℝ)
  · refine mem_iUnion.mpr ⟨⟨0, hN⟩, ?_⟩
    simp only [partSet, ↓reduceIte]; exact ⟨ht.1, ht1⟩
  · push Not at ht1
    have htN_gt : (1 : ℝ) < t * (N : ℝ) := (div_lt_iff₀ hNpos).mp ht1
    have htN_le : t * (N : ℝ) ≤ (N : ℝ) := by nlinarith [ht.2]
    let m : ℕ := ⌈t * (N : ℝ)⌉₊
    have hm_gt : 1 < m := Nat.lt_ceil.mpr (by exact_mod_cast htN_gt)
    have hm_le : m ≤ N := Nat.ceil_le.mpr htN_le
    let k : ℕ := m - 1
    have hk_ne : k ≠ 0 := by omega
    have hk_lt : k < N := by omega
    have hk_cast : (k : ℝ) = (m : ℝ) - 1 := by
      have h1m : 1 ≤ m := by omega
      exact (Nat.cast_sub h1m).trans (by norm_num)
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    unfold partSet; rw [ite_eq_right hk_ne]; constructor
    · rw [div_lt_iff₀ hNpos, hk_cast]
      have hceil_lt : (m : ℝ) < t * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    · dsimp only
      rw [le_div_iff₀ hNpos, hk_cast, sub_add_cancel]
      exact Nat.le_ceil (t * (N : ℝ))

private def approxDensity (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (partSet N k).indicator (fun _ ↦ (N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k}) t

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_biUnion_finset_aux {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {B : ι → Set α} (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hdisj : (s : Set ι).PairwiseDisjoint B) {f : α → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn f (B i) ν) :
    ∫ x in ⋃ i ∈ s, B i, f x ∂ν = ∑ i ∈ s, ∫ x in B i, f x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haB : MeasurableSet (B a) := hB a (Finset.mem_insert_self a s)
    have hsB : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
    have haf : IntegrableOn f (B a) ν := hf a (Finset.mem_insert_self a s)
    have hsf : ∀ i ∈ s, IntegrableOn f (B i) ν := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hunion_eq : (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i := by ext x; simp
    have hdisj_union : Disjoint (B a) (⋃ i ∈ s, B i) := by
      rw [Set.disjoint_iUnion_right]; intro i
      rw [Set.disjoint_iUnion_right]; intro hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (by rintro rfl; exact ha hi)
    have hmeas_union : MeasurableSet (⋃ i ∈ s, B i) := Finset.measurableSet_biUnion s hsB
    have hint_union : IntegrableOn f (⋃ i ∈ s, B i) ν := by
      have aux : ∀ (t : Finset ι), (∀ i ∈ t, IntegrableOn f (B i) ν) →
          IntegrableOn f (⋃ i ∈ t, B i) ν := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert b t' _ ih' =>
          intro ht
          rw [show (⋃ i ∈ insert b t', B i) = B b ∪ ⋃ i ∈ t', B i by ext x; simp]
          exact (ht b (Finset.mem_insert_self b t')).union
            (ih' fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      exact aux s hsf
    rw [hunion_eq, Finset.sum_insert ha,
      setIntegral_union hdisj_union hmeas_union haf hint_union,
      ih hsB (fun i hi j hj hij ↦
        hdisj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij) hsf]

private lemma approxDensity_integrableOn (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) (N : ℕ) :
    IntegrableOn (approxDensity μ N) (Icc (0 : ℝ) 1) volume := by
  unfold approxDensity IntegrableOn
  refine integrable_finset_sum_aux _ fun k _ ↦ ?_
  exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).indicator
    (measurableSet_partSet N k)

private def approxLp (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) (N : ℕ) :
    Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_one_iff_integrable.mpr (approxDensity_integrableOn μ N)).toLp (approxDensity μ N)

private lemma approxDensity_eq_on_partSet (μ : RadonSignedMeasure (Icc (0 : ℝ) 1))
    {N k : ℕ} (hk : k < N) {t : ℝ} (ht : t ∈ partSet N k) :
    approxDensity μ N t = (N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k} := by
  unfold approxDensity
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem ht _
  · intro j hj hjk
    refine Set.indicator_of_notMem (fun htj ↦ ?_) _
    have hdisj := pairwise_disjoint_partSet N (i := ⟨k, hk⟩) (j := ⟨j, Finset.mem_range.mp hj⟩)
      (by intro h; exact hjk (congrArg Fin.val h).symm)
    exact Set.disjoint_left.mp hdisj ht htj
  · intro hk_not
    exact absurd (Finset.mem_range.mpr hk) hk_not

private lemma abs_apply_le_abs_measure {α : Type*} [MeasurableSpace α]
    (μ : RadonSignedMeasure α) {s : Set α} (hs : MeasurableSet s) :
    |μ s| ≤ |μ| s := by
  rw [abs_le]
  refine ⟨?_, (RadonSignedMeasure.le_iff.mp (le_abs_self μ)) s hs⟩
  have hneg := (RadonSignedMeasure.le_iff.mp (neg_le_abs μ)) s hs
  rw [RadonSignedMeasure.neg_apply] at hneg
  linarith

private lemma pairwise_disjoint_partSet_Icc (N : ℕ) :
    Pairwise fun i j : Fin N ↦
      Disjoint {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N i.1}
        {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N j.1} := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact Set.disjoint_left.mp (pairwise_disjoint_partSet N hij) hxi hxj

private lemma norm_approxLp_le (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) {N : ℕ} (hN : 0 < N) :
    ‖approxLp μ N‖ ≤ ‖μ‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp [approxLp]
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm (approxDensity_integrableOn μ N).aestronglyMeasurable]
  simp only [Real.norm_eq_abs]
  have hunion_fin : Icc (0 : ℝ) 1 = ⋃ k ∈ (Finset.univ : Finset (Fin N)), partSet N k.1 := by
    rw [← iUnion_partSet_eq_Icc hN]; simp
  conv_lhs => rw [hunion_fin]
  simp_rw [← Real.norm_eq_abs]
  rw [setIntegral_biUnion_finset_aux Finset.univ (fun k _ ↦ measurableSet_partSet N k.1)
      (fun i _ j _ hij ↦ pairwise_disjoint_partSet N hij)
      (fun k _ ↦ ((approxDensity_integrableOn μ N).mono_set (partSet_subset_Icc hN k.2)).norm)]
  have hterm (k : Fin N) :
      ∫ t in partSet N k.1, |approxDensity μ N t| ≤
        |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by
    have hcongr : EqOn (fun t ↦ |approxDensity μ N t|)
        (fun _ ↦ (N : ℝ) * |μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}|) (partSet N k.1) := by
      intro t ht
      dsimp only
      rw [approxDensity_eq_on_partSet μ k.2 ht, abs_mul, abs_of_pos hNpos]
    rw [setIntegral_congr_fun (measurableSet_partSet N k.1) hcongr, setIntegral_const,
      volume_real_partSet hN, smul_eq_mul, one_div, inv_mul_cancel_left₀ hNpos.ne']
    exact abs_apply_le_abs_measure μ (measurable_subtype_coe (measurableSet_partSet N k.1))
  calc ∑ k : Fin N, ∫ t in partSet N k.1, |approxDensity μ N t|
      ≤ ∑ k : Fin N, |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ ≤ |μ| univ := by
        have hunion : (⋃ k : Fin N, {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) = univ := by
          ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
          have hx : x.1 ∈ ⋃ k : Fin N, partSet N k.1 := (iUnion_partSet_eq_Icc hN).symm ▸ x.2
          exact mem_iUnion.mp hx
        rw [RadonSignedMeasure.abs_eq_totalVariation, ← hunion,
          RadonSignedMeasure.ofMeasure_apply,
          measureReal_iUnion_fintype (pairwise_disjoint_partSet_Icc N)
            (fun k ↦ measurable_subtype_coe (measurableSet_partSet N k.1))
            (fun _ ↦ measure_ne_top _ _)]
        · refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [RadonSignedMeasure.ofMeasure_apply]
          exact measurable_subtype_coe (measurableSet_partSet N k.1)
        · exact MeasurableSet.iUnion fun k ↦
            measurable_subtype_coe (measurableSet_partSet N k.1)
    _ = ‖μ‖ := by
        rw [RadonSignedMeasure.abs_eq_totalVariation,
          RadonSignedMeasure.ofMeasure_apply,
          RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def]
        exact MeasurableSet.univ

private lemma mdeIntegral_iUnion_partSet (μ : RadonSignedMeasure (Icc (0 : ℝ) 1))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {N : ℕ} (hN : 0 < N) :
    ODE.mdeIntegral μ f (Icc (0 : ℝ) 1) =
      ∑ k : Fin N, ODE.mdeIntegral μ f (partSet N k.1) := by
  have hfc : Continuous (fun x : Icc (0 : ℝ) 1 ↦ f x.1) :=
    hf.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hmeas (k : Fin N) : MeasurableSet {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} :=
    measurable_subtype_coe (measurableSet_partSet N k.1)
  have hunion : {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (0 : ℝ) 1} =
      ⋃ k ∈ (Finset.univ : Finset (Fin N)), {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun hx ↦ mem_iUnion.mp ((iUnion_partSet_eq_Icc hN).symm ▸ hx),
      fun ⟨k, hk⟩ ↦ partSet_subset_Icc hN k.2 hk⟩
  rw [ODE.mdeIntegral_def, hunion,
    setIntegral_biUnion_finset_aux Finset.univ (fun k _ ↦ hmeas k)
      (fun i _ j _ hij ↦ pairwise_disjoint_partSet_Icc N hij)
      (fun _ _ ↦ (Continuous.integrable_of_hasCompactSupport hfc
        (HasCompactSupport.of_compactSpace _)).integrableOn),
    setIntegral_biUnion_finset_aux Finset.univ (fun k _ ↦ hmeas k)
      (fun i _ j _ hij ↦ pairwise_disjoint_partSet_Icc N hij)
      (fun _ _ ↦ (Continuous.integrable_of_hasCompactSupport hfc
        (HasCompactSupport.of_compactSpace _)).integrableOn),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ODE.mdeIntegral_def]

private lemma tendsto_toWeakDualIcc_approxLp (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ODE.toWeakDualIcc (radonMeasureOfLp (approxLp μ (n + 1))))
      atTop (𝓝 (ODE.toWeakDualIcc μ)) := by
  rw [ODE.tendsto_toWeakDualIcc_iff]
  intro g
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (‖μ‖ + 1))
  have hη : 0 < η := div_pos hε (by linarith [norm_nonneg μ])
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / δ))] with n hn
  let N : ℕ := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_inv : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := by
      have hceil_lt : (Nat.ceil (1 / δ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      have : (Nat.ceil (1 / δ) : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      exact (Nat.le_ceil (1 / δ)).trans_lt this
    rw [div_lt_iff₀ hNpos, mul_comm, ← div_lt_iff₀ hδ]; exact h1
  let qLp : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := approxLp μ N
  have hg_cont : Continuous (fun t : ℝ ↦ g (Set.projIcc 0 1 zero_le_one t)) :=
    g.continuous.comp continuous_projIcc
  have hq_pair : MeasureTheory.signedRieszMarkovEquiv.symm (radonMeasureOfLp qLp) g =
      ∑ k : Fin N, ((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
        ∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t) := by
    rw [← ODE.toWeakDualIcc_apply, toWeakDualIcc_radonMeasureOfLp_apply]
    have hae : (fun t ↦ (qLp : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t)) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)]
        (fun t ↦ approxDensity μ N t * g (Set.projIcc 0 1 zero_le_one t)) := by
      filter_upwards [(memLp_one_iff_integrable.mpr (approxDensity_integrableOn μ N)).coeFn_toLp]
        with t ht
      change (MemLp.toLp (approxDensity μ N) _) t * _ = _
      rw [ht]
    rw [integral_congr_ae hae]
    have hunion_part : ∫ t in Icc (0 : ℝ) 1,
        approxDensity μ N t * g (Set.projIcc 0 1 zero_le_one t) =
        ∑ k : Fin N, ∫ t in partSet N k.1,
          approxDensity μ N t * g (Set.projIcc 0 1 zero_le_one t) := by
      have hunion_fin : Icc (0 : ℝ) 1 = ⋃ k ∈ (Finset.univ : Finset (Fin N)), partSet N k.1 := by
        rw [← iUnion_partSet_eq_Icc hN]; simp
      have hset_congr : (∫ t in Icc (0 : ℝ) 1,
          approxDensity μ N t * g (Set.projIcc 0 1 zero_le_one t)) =
          ∫ t in ⋃ k ∈ (Finset.univ : Finset (Fin N)), partSet N k.1,
          approxDensity μ N t * g (Set.projIcc 0 1 zero_le_one t) := by
        congr 1; exact congrArg (fun s ↦ volume.restrict s) hunion_fin
      rw [hset_congr]
      exact setIntegral_biUnion_finset_aux Finset.univ (fun k _ ↦ measurableSet_partSet N k.1)
        (fun i _ j _ hij ↦ pairwise_disjoint_partSet N hij)
        (fun k _ ↦ ((approxDensity_integrableOn μ N).mul_continuousOn hg_cont.continuousOn
          isCompact_Icc).mono_set (partSet_subset_Icc hN k.2))
    rw [hunion_part]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : EqOn (fun t ↦ approxDensity μ N t * g (Set.projIcc 0 1 zero_le_one t))
        (fun t ↦ ((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
          g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1) := by
      intro t ht; dsimp only; rw [approxDensity_eq_on_partSet μ k.2 ht]
    rw [setIntegral_congr_fun (measurableSet_partSet N k.1) hcongr, integral_const_mul]
  have hμ_pair : MeasureTheory.signedRieszMarkovEquiv.symm μ g =
      ∑ k : Fin N, ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t))
        (partSet N k.1) := by
    rw [MeasureTheory.signedRieszMarkovEquiv_symm_apply,
      ← ODE.mdeIntegral_toContinuousMapDual μ g (f := fun t ↦ g (Set.projIcc 0 1 zero_le_one t))
        (fun x ↦ congrArg g (Set.projIcc_of_mem zero_le_one x.2)),
      mdeIntegral_iUnion_partSet μ hg_cont.continuousOn hN]
  have hterm_bd (k : Fin N) :
      |((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
          (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
        ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1)| ≤
      2 * η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by
    let xk : Icc (0 : ℝ) 1 := ⟨((k.1 : ℝ) + 1) / N,
      partSet_subset_Icc hN k.2 (right_endpoint_mem_partSet hN)⟩
    have hclose : ∀ t ∈ partSet N k.1, |g (Set.projIcc 0 1 zero_le_one t) - g xk| ≤ η := by
      intro t ht
      have htIcc := partSet_subset_Icc hN k.2 ht
      have htbin := partSet_subset_Icc_bin hN ht
      have hdist : dist (Set.projIcc 0 1 zero_le_one t) xk < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, Set.projIcc_of_mem zero_le_one htIcc]
        have h1 : (k.1 : ℝ) / N ≤ t := htbin.1
        have h2 : t ≤ ((k.1 : ℝ) + 1) / N := htbin.2
        have hlen : ((k.1 : ℝ) + 1) / N - (k.1 : ℝ) / N = 1 / (N : ℝ) := by ring
        rw [abs_lt]
        constructor <;> linarith
      exact (hδ_uc hdist).le
    have hmeas_Ek : MeasurableSet {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} :=
      measurable_subtype_coe (measurableSet_partSet N k.1)
    have hfin_pk : volume (partSet N k.1) ≠ ⊤ :=
      ((measure_mono (partSet_subset_Icc hN k.2)).trans_lt isCompact_Icc.measure_lt_top).ne
    have h1 : |((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
          (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
        g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| ≤
        η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by
      have hid : ((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
            (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
          g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} =
          ((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
            (∫ t in partSet N k.1, (g (Set.projIcc 0 1 zero_le_one t) - g xk)) := by
        rw [integral_sub (hg_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
            (partSet_subset_Icc hN k.2))
          (integrableOn_const (hs := hfin_pk)),
          setIntegral_const, volume_real_partSet hN, smul_eq_mul]
        field_simp [hNpos.ne']
      rw [hid, abs_mul, abs_mul, abs_of_pos hNpos]
      have hint_bd : |∫ t in partSet N k.1, (g (Set.projIcc 0 1 zero_le_one t) - g xk)| ≤
          η * (1 / (N : ℝ)) := by
        calc |∫ t in partSet N k.1, (g (Set.projIcc 0 1 zero_le_one t) - g xk)|
            ≤ ∫ t in partSet N k.1, |g (Set.projIcc 0 1 zero_le_one t) - g xk| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in partSet N k.1, η := by
              refine setIntegral_mono_on
                ((hg_cont.continuousOn.sub continuousOn_const).integrableOn_compact
                  isCompact_Icc |>.mono_set (partSet_subset_Icc hN k.2)).norm
                (integrableOn_const (hs := hfin_pk))
                (measurableSet_partSet N k.1) hclose
          _ = η * (1 / (N : ℝ)) := by
              rw [setIntegral_const, volume_real_partSet hN, smul_eq_mul, mul_comm]
      calc (N : ℝ) * |μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| *
            |∫ t in partSet N k.1, (g (Set.projIcc 0 1 zero_le_one t) - g xk)|
          ≤ (N : ℝ) * |μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| * (η * (1 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = η * |μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| := by
            field_simp [hNpos.ne']
        _ ≤ η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} :=
            mul_le_mul_of_nonneg_left (abs_apply_le_abs_measure μ hmeas_Ek) hη.le
    have h2 : |ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1) -
        g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| ≤
        η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by
      have hid : ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1) -
          g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} =
          ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t) - g xk) (partSet N k.1) := by
        have hfun_eq : (fun t ↦ g (Set.projIcc 0 1 zero_le_one t) - g xk) =
            (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) - (fun _ ↦ g xk) := rfl
        rw [hfun_eq, ODE.mdeIntegral_sub_fun μ hg_cont.continuousOn continuousOn_const,
          sub_right_inj]
        rw [ODE.mdeIntegral_def, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
          ← sub_mul, ← RadonSignedMeasure.coe_toSignedMeasure]
        have hsub_meas : μ.toSignedMeasure {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} =
            μ.toSignedMeasure.toJordanDecomposition.posPart.real
              {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} -
            μ.toSignedMeasure.toJordanDecomposition.negPart.real
              {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by
          conv_lhs => rw [← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
          simp [MeasureTheory.JordanDecomposition.toSignedMeasure, hmeas_Ek]
        rw [hsub_meas, mul_comm]
      rw [hid]
      have htv := ODE.abs_mdeIntegral_le_totalVariation μ (measurableSet_partSet N k.1)
        (C := η) (fun t ht ↦ hclose t ht.2)
      rwa [RadonSignedMeasure.abs_eq_totalVariation, RadonSignedMeasure.ofMeasure_apply hmeas_Ek]
    calc |((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
            (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
          ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1)|
        ≤ |((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
            (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
          g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| +
          |ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1) -
          g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}| := by
          simpa [abs_sub_comm] using abs_sub_le
            (((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
              (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)))
            (g xk * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1})
            (ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1))
      _ ≤ η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} +
          η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := add_le_add h1 h2
      _ = 2 * η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} := by ring
  rw [Real.dist_eq, hq_pair, hμ_pair, ← Finset.sum_sub_distrib]
  have hsum_abs : ∑ k : Fin N, |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} = ‖μ‖ := by
    have hunion : (⋃ k : Fin N, {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) = univ := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact mem_iUnion.mp ((iUnion_partSet_eq_Icc hN).symm ▸ x.2)
    rw [RadonSignedMeasure.abs_eq_totalVariation]
    have hsum_meas : ∑ k : Fin N, (RadonSignedMeasure.ofMeasure μ.toSignedMeasure.totalVariation)
        {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} =
        ∑ k : Fin N, μ.toSignedMeasure.totalVariation.real
          {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} :=
      Finset.sum_congr rfl fun k _ ↦
        RadonSignedMeasure.ofMeasure_apply (measurable_subtype_coe (measurableSet_partSet N k.1))
    rw [hsum_meas, ← measureReal_iUnion_fintype (pairwise_disjoint_partSet_Icc N)
        (fun k ↦ measurable_subtype_coe (measurableSet_partSet N k.1))
        (fun _ ↦ measure_ne_top _ _), hunion,
      RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def]
  calc |∑ k : Fin N, (((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
          (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
        ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1))|
      ≤ ∑ k : Fin N, |((N : ℝ) * μ {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1}) *
          (∫ t in partSet N k.1, g (Set.projIcc 0 1 zero_le_one t)) -
        ODE.mdeIntegral μ (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (partSet N k.1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, 2 * η * |μ| {x : Icc (0 : ℝ) 1 | x.1 ∈ partSet N k.1} :=
        Finset.sum_le_sum fun k _ ↦ hterm_bd k
    _ = 2 * η * ‖μ‖ := by rw [← Finset.mul_sum, hsum_abs]
    _ < ε := by
        dsimp [η]
        have hpos : 0 < ‖μ‖ + 1 := by linarith [norm_nonneg μ]
        rw [show 2 * (ε / (2 * (‖μ‖ + 1))) * ‖μ‖ = ε * (‖μ‖ / (‖μ‖ + 1)) by field_simp]
        exact mul_lt_of_lt_one_right hε ((div_lt_one hpos).mpr (by linarith))

/-- Equivalence of the `L^1` sphere supremum `\check{\mathbf{M}}(r)` and the measure sphere
supremum `sup_{‖μ‖ = r} (λ₁(μ) + λ₂(μ))` for `r > 0`. -/
theorem maxEigSumL1_eq_maxEigSumMeasureSphere {r : ℝ} (hr : 0 < r) :
    maxEigSumL1 r = maxEigSumMeasureSphere r := by
  obtain ⟨q₀, hq₀_sph, _⟩ := exists_neg_const_mem_lpSphere 1 hr
  have hne_L1 : (potEigSum '' lpSphere 1 r).Nonempty := ⟨potEigSum q₀, q₀, hq₀_sph, rfl⟩
  have hne_meas : (mdeEigSum '' measureSphere r).Nonempty :=
    ⟨mdeEigSum (radonMeasureOfLp q₀), radonMeasureOfLp q₀,
      by rw [mem_measureSphere_iff, norm_radonMeasureOfLp_one, ← mem_lpSphere_iff]; exact hq₀_sph,
      rfl⟩
  refine le_antisymm ?_ ?_
  · rw [maxEigSumL1_def, maxEigSumMeasureSphere_def]
    refine csSup_le hne_L1 ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [potEigSum_of_one_le]
    exact le_csSup (bddAbove_mdeEigSum_measureSphere r)
      ⟨radonMeasureOfLp q,
        by rw [mem_measureSphere_iff, norm_radonMeasureOfLp_one, ← mem_lpSphere_iff]; exact hq, rfl⟩
  · rw [← maxEigSumBallL1_eq_maxEigSumL1 hr, maxEigSumMeasureSphere_def, maxEigSumBallL1_def]
    refine csSup_le hne_meas ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rw [mem_measureSphere_iff] at hμ
    let qSeq : ℕ → Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := fun n ↦ approxLp μ (n + 1)
    have hq_mem : ∀ n, qSeq n ∈ lpBall 1 r := fun n ↦ by
      rw [mem_lpBall_iff, ← hμ]
      exact norm_approxLp_le μ (Nat.succ_pos n)
    have hweak := tendsto_toWeakDualIcc_approxLp μ
    have h0 := ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hweak 0
    have h1 := ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hweak 1
    have hlim : Tendsto (fun n ↦ potEigSum (qSeq n)) atTop (𝓝 (mdeEigSum μ)) := by
      simpa only [Function.comp_def, potEigSum_of_one_le, mdeEigSum_def,
        ODE.mdeEigenvalue_def] using h0.add h1
    exact le_of_tendsto' hlim fun n ↦
      le_csSup (bddAbove_potEigSum_lpBall (p := 1) r) ⟨qSeq n, hq_mem n, rfl⟩

/-! ### `L^p → L^1` Continuity of `\check{\mathbf{M}}_p(r)` (`Lemma inner`) -/

/-- Upper bound `\check{\mathbf{M}}_p(r) ≤ \check{\mathbf{M}}(r)` for `1 ≤ p ≤ ∞` and `r > 0`. -/
theorem maxEigSumLp_le_maxEigSumL1 (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r) :
    maxEigSumLp p r ≤ maxEigSumL1 r := by
  obtain ⟨q₀, hq₀_sph, _⟩ := exists_neg_const_mem_lpSphere p hr
  have hne : (potEigSum '' lpSphere p r).Nonempty := ⟨potEigSum q₀, q₀, hq₀_sph, rfl⟩
  rw [mem_lpSphere_iff] at hq₀_sph
  rw [← maxEigSumBallL1_eq_maxEigSumL1 hr, maxEigSumLp_def, maxEigSumBallL1_def]
  refine csSup_le hne ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_lpSphere_iff] at hq
  let q₁ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((Lp.memLp q).mono_exponent Fact.out).toLp (q : ℝ → ℝ)
  have hq₁_eq : radonMeasureOfLp q₁ = radonMeasureOfLp q := by
    ext s hs
    change (radonMeasureOfLp q₁) s = (radonMeasureOfLp q) s
    rw [radonMeasureOfLp_apply q₁ hs, radonMeasureOfLp_apply q hs]
    refine setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs) ?_
    exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (Subtype.coe_image_subset (Icc (0 : ℝ) 1) s)
      (((Lp.memLp q).mono_exponent (Fact.out : 1 ≤ p)).coeFn_toLp))
  have hq₁_ball : q₁ ∈ lpBall 1 r := by
    rw [mem_lpBall_iff, ← norm_radonMeasureOfLp_one, hq₁_eq, ← hq]
    exact norm_radonMeasureOfLp_le q
  have hpot_eq : potEigSum q = potEigSum q₁ := by
    rw [potEigSum_of_one_le, potEigSum_of_one_le, hq₁_eq]
  rw [hpot_eq]
  exact le_csSup (bddAbove_potEigSum_lpBall (p := 1) r) ⟨q₁, hq₁_ball, rfl⟩

private def bcfLpNorm (g : BoundedContinuousFunction ℝ ℝ) (p : ℝ≥0∞) : ℝ :=
  if hp : 1 ≤ p then
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    ‖BoundedContinuousFunction.toLp p (volume.restrict (Icc (0 : ℝ) 1)) ℝ g‖
  else 0

private lemma bcfLpNorm_of_one_le (g : BoundedContinuousFunction ℝ ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    bcfLpNorm g p = ‖BoundedContinuousFunction.toLp p (volume.restrict (Icc (0 : ℝ) 1)) ℝ g‖ := by
  dsimp [bcfLpNorm]; rw [dite_eq_left (Fact.out : 1 ≤ p)]

private lemma tendsto_norm_bcf_toLp_nhdsGT_one (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (bcfLpNorm g) (𝓝[>] 1)
      (𝓝 ‖BoundedContinuousFunction.toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ g‖) := by
  have htoReal : Tendsto ENNReal.toReal (𝓝[>] (1 : ℝ≥0∞)) (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((ENNReal.tendsto_toReal ENNReal.one_ne_top).mono_left nhdsWithin_le_nhds) ?_
    have hlt2 : ∀ᶠ p in 𝓝[>] (1 : ℝ≥0∞), p < ⊤ :=
      nhdsWithin_le_nhds (eventually_lt_nhds ENNReal.one_lt_top)
    filter_upwards [self_mem_nhdsWithin, hlt2] with p hp1 hpTop
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop.ne).mpr hp1
  have hint_tendsto : Tendsto (fun s : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, |g t| ^ s)
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Icc (0 : ℝ) 1, |g t| ^ (1 : ℝ))) := by
    have hIoo : Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT one_lt_two
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 1 (‖g‖ ^ 2))
      (Filter.Eventually.of_forall fun s ↦
        (g.continuous.abs.measurable.pow_const s).aestronglyMeasurable)
      ?_ (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) ?_
    · filter_upwards [hIoo] with s hs
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hgt1 : 1 ≤ |g t|
      · calc |g t| ^ s ≤ |g t| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hgt1 hs.2.le
          _ ≤ ‖g‖ ^ (2 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) (g.norm_coe_le_norm t) zero_le_two
          _ = ‖g‖ ^ 2 := Real.rpow_two ‖g‖
          _ ≤ max 1 (‖g‖ ^ 2) := le_max_right _ _
      · push Not at hgt1
        calc |g t| ^ s ≤ (1 : ℝ) ^ s :=
            Real.rpow_le_rpow (abs_nonneg _) hgt1.le (by linarith [hs.1])
          _ = 1 := Real.one_rpow s
          _ ≤ max 1 (‖g‖ ^ 2) := le_max_left _ _
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      by_cases hgt0 : |g t| = 0
      · rw [hgt0, Real.rpow_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [Real.zero_rpow (zero_lt_one.trans hs).ne']
      · exact ((Real.continuousAt_const_rpow hgt0).tendsto).mono_left nhdsWithin_le_nhds
  have hnorm_tendsto : Tendsto (fun s : ℝ ↦ (∫ t in Icc (0 : ℝ) 1, |g t| ^ s) ^ (1 / s))
      (𝓝[>] (1 : ℝ)) (𝓝 ((∫ t in Icc (0 : ℝ) 1, |g t| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)))) :=
    hint_tendsto.rpow
      ((tendsto_const_nhds.div tendsto_id one_ne_zero).mono_left nhdsWithin_le_nhds)
      (Or.inr (by norm_num))
  have hcomp := hnorm_tendsto.comp htoReal
  have h1_eq : (∫ t in Icc (0 : ℝ) 1, |g t| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) =
      ‖BoundedContinuousFunction.toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ g‖ := by
    simp only [Real.rpow_one, div_one]
    rw [Lp.norm_def,
      eLpNorm_congr_ae
        (BoundedContinuousFunction.coeFn_toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ g),
      toReal_eLpNorm, lpNorm_one_eq_integral_norm g.continuous.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rw [h1_eq] at hcomp
  refine hcomp.congr' ?_
  have hlt2 : ∀ᶠ p in 𝓝[>] (1 : ℝ≥0∞), p < ⊤ :=
    nhdsWithin_le_nhds (eventually_lt_nhds ENNReal.one_lt_top)
  filter_upwards [self_mem_nhdsWithin, hlt2] with p hp1 hpTop
  have : Fact (1 ≤ p) := ⟨le_of_lt hp1⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  dsimp only [Function.comp_def]
  rw [bcfLpNorm_of_one_le, Lp.norm_def,
    eLpNorm_congr_ae
      (BoundedContinuousFunction.coeFn_toLp p (volume.restrict (Icc (0 : ℝ) 1)) ℝ g),
    toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hpTop.ne g.continuous.aestronglyMeasurable,
    inv_eq_one_div]
  simp [Real.norm_eq_abs]

/-- **`Lemma inner`** (`\label{inner}`, lines 463–467): for every `r > 0`,
`lim_{p → 1+} \check{\mathbf{M}}_p(r) = \check{\mathbf{M}}(r)`. -/
theorem tendsto_maxEigSumLp_nhdsGT_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℝ≥0∞ ↦ maxEigSumLp p r) (𝓝[>] 1) (𝓝 (maxEigSumL1 r)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · set ε : ℝ := maxEigSumL1 r - a
    have hε : 0 < ε := sub_pos.mpr ha
    obtain ⟨q₀, hq₀_sph, _⟩ := exists_neg_const_mem_lpSphere 1 hr
    have hne : (potEigSum '' lpSphere 1 r).Nonempty := ⟨potEigSum q₀, q₀, hq₀_sph, rfl⟩
    have hlt : maxEigSumL1 r - ε / 2 < sSup (potEigSum '' lpSphere 1 r) := by
      rw [← maxEigSumL1_def]; linarith
    obtain ⟨_, ⟨q₁, hq₁_sph, rfl⟩, hq₁_gt⟩ := exists_lt_of_lt_csSup hne hlt
    rw [mem_lpSphere_iff] at hq₁_sph
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.tendsto_nhds_nhds.mp
      (tendsto_potEigSum_L1 (q₀ := q₁) tendsto_id) (ε / 2) (half_pos hε)
    set η : ℝ := min (δ / 2) (r / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos hr)
    obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
      (BoundedContinuousFunction.toLp_denseRange ℝ
        (μ := volume.restrict (Icc (0 : ℝ) 1)) (E := ℝ) ENNReal.one_ne_top) q₁ η hη
    let g₁ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
      BoundedContinuousFunction.toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ g
    have hg₁_dist : ‖g₁ - q₁‖ < η := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hg
    have hg₁_norm_pos : 0 < ‖g₁‖ := by
      have hdiff : |‖g₁‖ - r| ≤ ‖g₁ - q₁‖ := by
        simpa [hq₁_sph] using abs_norm_sub_norm_le g₁ q₁
      linarith [abs_sub_le_iff.mp hdiff, min_le_right (δ / 2) (r / 2)]
    let g₀ : BoundedContinuousFunction ℝ ℝ := (r / ‖g₁‖) • g
    let g₀₁ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
      BoundedContinuousFunction.toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ g₀
    have hg₀₁_eq : g₀₁ = (r / ‖g₁‖) • g₁ :=
      map_smul (BoundedContinuousFunction.toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ) (r / ‖g₁‖) g
    have hg₀₁_norm : ‖g₀₁‖ = r := by
      rw [hg₀₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hg₁_norm_pos)]
      exact div_mul_cancel₀ r hg₁_norm_pos.ne'
    have hg₀₁_dist : ‖g₀₁ - q₁‖ < δ := by
      have h1 : ‖g₀₁ - g₁‖ = |r - ‖g₁‖| := by
        have hsub_smul : (r / ‖g₁‖) • g₁ - g₁ = (r / ‖g₁‖ - 1) • g₁ := by rw [sub_smul, one_smul]
        rw [hg₀₁_eq, hsub_smul, norm_smul, Real.norm_eq_abs,
          show r / ‖g₁‖ - 1 = (r - ‖g₁‖) / ‖g₁‖ by field_simp [hg₁_norm_pos.ne'],
          abs_div, abs_of_pos hg₁_norm_pos]
        exact div_mul_cancel₀ _ hg₁_norm_pos.ne'
      have h2 : |r - ‖g₁‖| ≤ ‖g₁ - q₁‖ := by
        simpa [hq₁_sph, abs_sub_comm] using abs_norm_sub_norm_le g₁ q₁
      calc ‖g₀₁ - q₁‖ ≤ ‖g₀₁ - g₁‖ + ‖g₁ - q₁‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le (g₀₁ - g₁) (g₁ - q₁)
        _ ≤ 2 * ‖g₁ - q₁‖ := by linarith
        _ < 2 * η := by linarith
        _ ≤ δ := by linarith [min_le_left (δ / 2) (r / 2)]
    have ha_lt_g₀₁ : a < potEigSum g₀₁ := by
      have hclose := hδ_cont (show dist g₀₁ q₁ < δ by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hclose
      dsimp [ε] at hε hq₁_gt hclose
      linarith
    have hnorm_lim := tendsto_norm_bcf_toLp_nhdsGT_one g₀
    rw [hg₀₁_norm] at hnorm_lim
    have hnorm_pos_ev : ∀ᶠ p in 𝓝[>] (1 : ℝ≥0∞), 0 < bcfLpNorm g₀ p :=
      hnorm_lim.eventually (eventually_gt_nhds hr)
    let qFam : ℝ≥0∞ → Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := fun p ↦
      (r / bcfLpNorm g₀ p) • g₀₁
    have hqFam_lim : Tendsto qFam (𝓝[>] 1) (𝓝 g₀₁) := by
      have hratio : Tendsto (fun p : ℝ≥0∞ ↦ r / bcfLpNorm g₀ p) (𝓝[>] 1) (𝓝 (r / r)) :=
        tendsto_const_nhds.div hnorm_lim hr.ne'
      rw [div_self hr.ne'] at hratio
      simpa [qFam] using hratio.smul_const g₀₁
    have hpot_lim : Tendsto (fun p : ℝ≥0∞ ↦ potEigSum (qFam p)) (𝓝[>] 1) (𝓝 (potEigSum g₀₁)) :=
      tendsto_potEigSum_L1 hqFam_lim
    filter_upwards [self_mem_nhdsWithin, hnorm_pos_ev,
      hpot_lim.eventually (eventually_gt_nhds ha_lt_g₀₁)] with p hp1 hp_norm hpot_gt
    have : Fact (1 ≤ p) := ⟨le_of_lt hp1⟩
    let gp : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) :=
      BoundedContinuousFunction.toLp p (volume.restrict (Icc (0 : ℝ) 1)) ℝ g₀
    let qp : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) := (r / ‖gp‖) • gp
    have hgp_norm : bcfLpNorm g₀ p = ‖gp‖ := bcfLpNorm_of_one_le g₀ p
    have hp_norm' : 0 < ‖gp‖ := hgp_norm ▸ hp_norm
    have hqp_sph : qp ∈ lpSphere p r := by
      rw [mem_lpSphere_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hp_norm')]
      exact div_mul_cancel₀ r hp_norm'.ne'
    have hmeas_eq : radonMeasureOfLp qp = radonMeasureOfLp (qFam p) := by
      ext s hs
      change (radonMeasureOfLp qp) s = (radonMeasureOfLp (qFam p)) s
      rw [radonMeasureOfLp_apply qp hs, radonMeasureOfLp_apply (qFam p) hs]
      refine setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs) ?_
      have h1 : (qp : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun t ↦ (r / ‖gp‖) * g₀ t := by
        filter_upwards [Lp.coeFn_smul (r / ‖gp‖) gp,
          BoundedContinuousFunction.coeFn_toLp p (volume.restrict (Icc (0 : ℝ) 1)) ℝ g₀]
          with t ht1 ht2
        rw [ht1, Pi.smul_apply, ht2, smul_eq_mul]
      have h2 : (qFam p : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun t ↦ (r / ‖gp‖) * g₀ t := by
        filter_upwards [Lp.coeFn_smul (r / bcfLpNorm g₀ p) g₀₁,
          BoundedContinuousFunction.coeFn_toLp 1 (volume.restrict (Icc (0 : ℝ) 1)) ℝ g₀]
          with t ht1 ht2
        rw [ht1, Pi.smul_apply, ht2, smul_eq_mul, hgp_norm]
      exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
        (Subtype.coe_image_subset (Icc (0 : ℝ) 1) s) (h1.trans h2.symm))
    have hpot_eq : potEigSum qp = potEigSum (qFam p) := by
      rw [potEigSum_of_one_le, potEigSum_of_one_le, hmeas_eq]
    calc a < potEigSum (qFam p) := hpot_gt
      _ = potEigSum qp := hpot_eq.symm
      _ ≤ maxEigSumLp p r := by
          rw [maxEigSumLp_def]
          exact le_csSup (bddAbove_potEigSum_lpSphere (p := p) r) ⟨qp, hqp_sph, rfl⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp1
    have : Fact (1 ≤ p) := ⟨le_of_lt hp1⟩
    exact (maxEigSumLp_le_maxEigSumL1 p hr).trans_lt ha

/-- Real-exponent version of `Lemma inner`: for `r > 0`,
`lim_{p → 1+} \check{\mathbf{M}}_p(r) = \check{\mathbf{M}}(r)`. -/
theorem tendsto_maxEigSumLp_ofReal_nhdsGT_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℝ ↦ maxEigSumLp (ENNReal.ofReal p) r) (𝓝[>] 1) (𝓝 (maxEigSumL1 r)) := by
  have hmap : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝[>] (1 : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_one]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  exact (tendsto_maxEigSumLp_nhdsGT_one hr).comp hmap

/-! ### Lower Boundedness on `L^p` Spheres & Non-Vacuity Witness -/

/-- For every `1 ≤ p` and `r > 0`, `{ λ₁(q) + λ₂(q) : q ∈ S_p[r] }` is bounded below
(by Agmon's inequality on `H_0^1(0, 1)`). -/
theorem bddBelow_potEigSum_lpSphere (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (_hr : 0 < r) :
    BddBelow (potEigSum '' lpSphere p r) := by
  refine ⟨-(r ^ 2 / 2), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_lpSphere_iff] at hq
  rw [potEigSum_of_one_le, mdeEigSum_def]
  set μ := radonMeasureOfLp q
  have hμ_norm : ‖μ‖ ≤ r := hq ▸ norm_radonMeasureOfLp_le q
  obtain ⟨basis, eigvec, hval, heig, hmono, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ
  have hnorm0 : ‖TauCeti.W1p0.valueL (eigvec 0)‖ = 1 := by
    rw [hval 0]; exact basis.orthonormal.1 0
  have hform0 : ODE.sturmForm zero_lt_one μ (eigvec 0) (eigvec 0) =
      ODE.mdeEigenvalue zero_lt_one μ 0 := by
    rw [heig 0 (eigvec 0), real_inner_self_eq_norm_sq, hnorm0, one_pow, mul_one]
  let f₀ : ℝ → ℝ := fun t ↦
    (ODE.h10RepL zero_lt_one (eigvec 0) (Set.projIcc 0 1 zero_le_one t)) ^ 2
  have hf₀_cont : Continuous f₀ :=
    ((ODE.h10RepL zero_lt_one (eigvec 0)).continuous.comp continuous_projIcc).pow 2
  have hagmon := ODE.agmon_h10RepL_sq_le zero_lt_one (eigvec 0)
  have hval_eq :
      ‖TauCeti.W1p.value (eigvec 0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ = 1 := by
    rwa [TauCeti.W1p0.valueL_apply] at hnorm0
  rw [hval_eq, one_mul] at hagmon
  have hpot_bd : |ODE.mdeIntegral μ f₀ (Icc (0 : ℝ) 1)| ≤
      r * ‖TauCeti.W1p.gradient (eigvec 0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ := by
    have htv := ODE.abs_mdeIntegral_le_totalVariation μ (f := f₀) measurableSet_Icc
      (C := ‖ODE.h10RepL zero_lt_one (eigvec 0)‖ ^ 2) fun t ht ↦ by
        dsimp [f₀]
        rw [Set.projIcc_of_mem zero_le_one ht.2]
        have hle := (ODE.h10RepL zero_lt_one (eigvec 0)).norm_coe_le_norm ⟨t, ht.2⟩
        rw [Real.norm_eq_abs] at hle
        rw [abs_sq]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg (ODE.h10RepL zero_lt_one (eigvec 0)))]; exact hle)
    have hsub_univ : {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (0 : ℝ) 1} = univ := by
      ext x; exact iff_of_true x.2 trivial
    rw [hsub_univ, ← SignedMeasure.radonNorm_def, ← RadonSignedMeasure.norm_def] at htv
    calc |ODE.mdeIntegral μ f₀ (Icc (0 : ℝ) 1)|
        ≤ ‖ODE.h10RepL zero_lt_one (eigvec 0)‖ ^ 2 * ‖μ‖ := htv
      _ ≤ ‖TauCeti.W1p.gradient
            (eigvec 0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ * r :=
          mul_le_mul hagmon hμ_norm (norm_nonneg μ) (norm_nonneg _)
      _ = r * ‖TauCeti.W1p.gradient
            (eigvec 0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ :=
          mul_comm _ _
  have hlam0_ge : -(r ^ 2 / 4) ≤ ODE.mdeEigenvalue zero_lt_one μ 0 := by
    rw [← hform0, ODE.sturmForm_def, real_inner_self_eq_norm_sq]
    have habs_le := abs_le.mp hpot_bd
    have hsq : 0 ≤ (‖TauCeti.W1p.gradient
        (eigvec 0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ - r / 2) ^ 2 :=
      sq_nonneg _
    dsimp [f₀] at habs_le
    simp only [sq] at habs_le ⊢
    nlinarith
  have hlam1_ge : -(r ^ 2 / 4) ≤ ODE.mdeEigenvalue zero_lt_one μ 1 :=
    hlam0_ge.trans (hmono zero_le_one)
  linarith

/-! ### Non-Vacuity Witness (`r = 1`) -/

/-- Non-vacuity witness at `r = 1` verifying ball-sphere equality, `L^1`-measure sphere
equivalence, `p → 1+` continuity (`Lemma inner`), and lower boundedness on `S_1[1]`. -/
theorem ballVariational_unit_radius_witness :
    maxEigSumBallL1 1 = maxEigSumL1 1 ∧
    maxEigSumL1 1 = maxEigSumMeasureSphere 1 ∧
    Tendsto (fun p : ℝ ↦ maxEigSumLp (ENNReal.ofReal p) 1) (𝓝[>] 1) (𝓝 (maxEigSumL1 1)) ∧
    BddBelow (potEigSum '' lpSphere 1 1) :=
  ⟨maxEigSumBallL1_eq_maxEigSumL1 zero_lt_one,
   maxEigSumL1_eq_maxEigSumMeasureSphere zero_lt_one,
   tendsto_maxEigSumLp_ofReal_nhdsGT_one zero_lt_one,
   bddBelow_potEigSum_lpSphere 1 zero_lt_one⟩

end

end

end Papers.arxiv_2603_06019
