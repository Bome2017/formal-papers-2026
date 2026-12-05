module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John H. J. Einmahl, Yi He, "Tighter
   confidence intervals for quantiles of heterogeneous data", arXiv:2601.17302,
   https://arxiv.org/abs/2601.17302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17302.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Joint Intended-Domain Non-Vacuity Witness for Heterogeneous Quantile Inference

Constructs a concrete triangular array of independent, genuinely heterogeneous continuous
observations satisfying all standing assumptions of Einmahl and He (`arXiv:2601.17302v1`) jointly
and exhibiting strict variance reduction $V_n(1/2) < 1/4$ for all $n \ge 4$.

## Main declarations

- `Papers.arxiv_2601_17302.exists_heterogeneous_twoGroup_quantile_inference_witness`:
  joint non-vacuity witness with two uniform groups $\mathrm{Unif}(0, 2]$ and $\mathrm{Unif}(1, 3]$
  satisfying mutual independence, continuity of $\bar{F}_n$, Assumption 1 (paired group partition),
  Assumption 2 (Lindeberg variance divergence $n V_n(1/2) \to \infty$), genuine marginal
  heterogeneity, and strict variance reduction $V_n(1/2) < (1/2)(1 - 1/2)$.

The proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_17302

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Uniform Distributions on $(a, a + 2]$ -/

private def unifIoc (a : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioc a (a + 2))

private theorem isProbabilityMeasure_unifIoc (a : ℝ) :
    IsProbabilityMeasure (unifIoc a) := by
  refine ⟨?_⟩
  rw [unifIoc]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
  have hsub : a + 2 - a = (2 : ℝ) := by ring
  rw [hsub, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

private theorem cdf_unifIoc (a x : ℝ) :
    cdf (unifIoc a) x = max 0 (min 1 ((x - a) / 2)) := by
  have : IsProbabilityMeasure (unifIoc a) := isProbabilityMeasure_unifIoc a
  rw [cdf_eq_real, Measure.real, unifIoc]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic x ∩ Set.Ioc a (a + 2) = Set.Ioc a (min x (a + 2)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    tauto
  rw [hinter, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal']
  simp only [max_def, min_def]
  split_ifs <;> linarith

private theorem continuous_cdf_unifIoc (a : ℝ) :
    Continuous (cdf (unifIoc a)) := by
  have hfun : (cdf (unifIoc a) : ℝ → ℝ) = fun x ↦ max 0 (min 1 ((x - a) / 2)) :=
    funext (cdf_unifIoc a)
  rw [hfun]
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const 2))

private theorem cdf_unifIoc_lt_of_lt {a x y : ℝ} (hxy : x < y) (hy0 : a < y) (hy2 : y ≤ a + 2) :
    cdf (unifIoc a) x < cdf (unifIoc a) y := by
  rw [cdf_unifIoc, cdf_unifIoc]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-! ### 2. Two-Group Product Space and Partition Construction -/

private def witnessMarg (n : ℕ) (i : Fin n) : Measure ℝ :=
  if n < 4 then unifIoc 0 else if i.1 < n / 2 then unifIoc 0 else unifIoc 1

private theorem isProbabilityMeasure_witnessMarg (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (witnessMarg n i) := by
  unfold witnessMarg
  split_ifs <;> exact isProbabilityMeasure_unifIoc _

private def witnessMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (witnessMarg n)

private theorem isProbabilityMeasure_witnessMeasure (n : ℕ) :
    IsProbabilityMeasure (witnessMeasure n) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (witnessMarg n i) :=
    isProbabilityMeasure_witnessMarg n
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (witnessMarg n)))

private def witnessObs (n : ℕ) (i : Fin n) (ω : Fin n → ℝ) : ℝ :=
  ω i

private theorem measurable_witnessObs (n : ℕ) (i : Fin n) :
    Measurable (witnessObs n i) :=
  measurable_pi_apply i

private theorem iIndepFun_witnessObs (n : ℕ) :
    iIndepFun (witnessObs n) (witnessMeasure n) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (witnessMarg n i) :=
    isProbabilityMeasure_witnessMarg n
  exact ProbabilityTheory.iIndepFun_pi (μ := witnessMarg n) (X := fun _ ↦ (id : ℝ → ℝ))
    (fun _ ↦ measurable_id.aemeasurable)

private theorem marginalLaw_witness (n : ℕ) (i : Fin n) :
    (witnessMeasure n).map (witnessObs n i) = witnessMarg n i := by
  have : ∀ j : Fin n, IsProbabilityMeasure (witnessMarg n j) :=
    isProbabilityMeasure_witnessMarg n
  exact (MeasureTheory.measurePreserving_eval (witnessMarg n) i).map_eq

private theorem marginalCdf_witness (n : ℕ) (i : Fin n) (x : ℝ) :
    marginalCdf (witnessMeasure n) (witnessObs n) i x = cdf (witnessMarg n i) x := by
  rw [marginalCdf_def, marginalLaw_witness]

private theorem continuous_marginalCdf_witness (n : ℕ) (i : Fin n) :
    Continuous (marginalCdf (witnessMeasure n) (witnessObs n) i) := by
  have hfun : marginalCdf (witnessMeasure n) (witnessObs n) i = cdf (witnessMarg n i) :=
    funext (marginalCdf_witness n i)
  rw [hfun]
  unfold witnessMarg
  split_ifs <;> exact continuous_cdf_unifIoc _

private theorem continuous_averageCdf_witness (n : ℕ) :
    Continuous (averageCdf (witnessMeasure n) (witnessObs n)) := by
  rw [averageCdf_def]
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun x ↦ ∑ i ∈ s, marginalCdf (witnessMeasure n) (witnessObs n) i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_marginalCdf_witness n a).add ih
  exact continuous_const.mul (hsum Finset.univ)

private def partA (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2

private def partB (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n / 2 ≤ i.1

private theorem disjoint_partA_partB (n : ℕ) : Disjoint (partA n) (partB n) := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  simp only [partA, partB, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
  omega

private theorem union_partA_partB (n : ℕ) : partA n ∪ partB n = Finset.univ := by
  ext i
  simp only [partA, partB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact lt_or_ge i.1 (n / 2)

private theorem card_partA (n : ℕ) : (partA n).card = n / 2 := by
  have himg : partA n = (Finset.univ : Finset (Fin (n / 2))).image
      (Fin.castLE (Nat.div_le_self n 2)) := by
    ext i
    simp only [partA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_univ, Fintype.card_fin]

private theorem card_partB (n : ℕ) : (partB n).card = n - n / 2 := by
  have hsum : (partA n).card + (partB n).card = n := by
    rw [← Finset.card_union_of_disjoint (disjoint_partA_partB n), union_partA_partB,
      Finset.card_univ, Fintype.card_fin]
  rw [card_partA] at hsum
  omega

private def twoGroupPartition (n : ℕ) (hn : 4 ≤ n) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := {partA n, partB n}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hst rfl).elim
    · exact disjoint_partA_partB n
    · exact (disjoint_partA_partB n).symm
    · exact (hst rfl).elim
  sup_parts := by
    simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
    exact union_partA_partB n
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have hc := congr_arg Finset.card h
      rw [card_partA, Finset.card_empty] at hc
      omega
    · intro h
      have hc := congr_arg Finset.card h
      rw [card_partB, Finset.card_empty] at hc
      omega

private def witnessPartition (n : ℕ) : Finpartition (Finset.univ : Finset (Fin n)) :=
  if h4 : 4 ≤ n then
    twoGroupPartition n h4
  else if h0 : 0 < n then
    Finpartition.indiscrete
      (Finset.nonempty_iff_ne_empty.mp (Finset.univ_nonempty_iff.mpr ⟨⟨0, h0⟩⟩))
  else
    { parts := ∅
      supIndep := by simp
      sup_parts := by
        have hzero : n = 0 := by omega
        subst hzero
        rfl
      bot_notMem := by simp }

private theorem isPairedHeterogeneousPartition_witness (n : ℕ) (hn : 2 ≤ n) :
    IsPairedHeterogeneousPartition (witnessMeasure n) (witnessObs n) (witnessPartition n) := by
  unfold witnessPartition
  split_ifs with h4 h0
  · refine ⟨fun I hI ↦ ?_, fun I hI i hi i' hi' ↦ ?_⟩
    · simp only [twoGroupPartition, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl
      · rw [card_partA]; omega
      · rw [card_partB]; omega
    · simp only [twoGroupPartition, Finset.mem_insert, Finset.mem_singleton] at hI
      ext x
      rw [marginalCdf_witness, marginalCdf_witness]
      have hn4 : ¬ n < 4 := by omega
      rcases hI with rfl | rfl
      · simp only [partA, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
        simp [witnessMarg, hn4, hi, hi']
      · simp only [partB, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
        have hni : ¬ i.1 < n / 2 := by omega
        have hni' : ¬ i'.1 < n / 2 := by omega
        simp [witnessMarg, hn4, hni, hni']
  · refine isPairedHeterogeneousPartition_indiscrete (witnessMeasure n) (witnessObs n) hn ?_
    intro i j
    ext x
    rw [marginalCdf_witness, marginalCdf_witness]
    have hn4 : n < 4 := by omega
    simp [witnessMarg, hn4]
  · omega

/-! ### 3. Exact Target Median and Variance Bounds for $n \ge 4$ -/

private theorem averageCdf_witness_eq (n : ℕ) (hn : 4 ≤ n) (x : ℝ) :
    averageCdf (witnessMeasure n) (witnessObs n) x =
      (n : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) * cdf (unifIoc 0) x +
        ((n - n / 2 : ℕ) : ℝ) * cdf (unifIoc 1) x) := by
  have hn4 : ¬ n < 4 := by omega
  rw [averageCdf_apply, ← union_partA_partB n, Finset.sum_union (disjoint_partA_partB n)]
  congr 1
  have hA : ∑ i ∈ partA n, marginalCdf (witnessMeasure n) (witnessObs n) i x =
      ((n / 2 : ℕ) : ℝ) * cdf (unifIoc 0) x := by
    have hterm : ∀ i ∈ partA n,
        marginalCdf (witnessMeasure n) (witnessObs n) i x = cdf (unifIoc 0) x := by
      intro i hi
      simp only [partA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [marginalCdf_witness]
      simp [witnessMarg, hn4, hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_partA, nsmul_eq_mul]
  have hB : ∑ i ∈ partB n, marginalCdf (witnessMeasure n) (witnessObs n) i x =
      ((n - n / 2 : ℕ) : ℝ) * cdf (unifIoc 1) x := by
    have hterm : ∀ i ∈ partB n,
        marginalCdf (witnessMeasure n) (witnessObs n) i x = cdf (unifIoc 1) x := by
      intro i hi
      simp only [partB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hni : ¬ i.1 < n / 2 := by omega
      rw [marginalCdf_witness]
      simp [witnessMarg, hn4, hni]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_partB, nsmul_eq_mul]
  rw [hA, hB]

private theorem averageQuantile_witness_half (n : ℕ) (hn : 4 ≤ n) :
    averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2) =
      1 + ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure (witnessMeasure n) := isProbabilityMeasure_witnessMeasure n
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have ha_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n / 2 by omega)
  have hb_lo : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  have hb_hi : 5 * ((n - n / 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 5 * (n - n / 2) ≤ 3 * n by omega)
  have hab : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show n / 2 + (n - n / 2) = n by omega)
  set q : ℝ := 1 + ((n - n / 2 : ℕ) : ℝ) / (n : ℝ)
  have hq_lo : (3 / 2 : ℝ) ≤ q := by
    dsimp [q]
    have : (1 / 2 : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hnR]; linarith
    linarith
  have hq_hi : q ≤ (8 / 5 : ℝ) := by
    dsimp [q]
    have : ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) ≤ (3 / 5 : ℝ) := by
      rw [div_le_div_iff₀ hnR (by norm_num)]; linarith
    linarith
  have hcdf0_q : cdf (unifIoc 0) q = q / 2 := by
    rw [cdf_unifIoc]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hcdf1_q : cdf (unifIoc 1) q = (q - 1) / 2 := by
    rw [cdf_unifIoc]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have havg_q : averageCdf (witnessMeasure n) (witnessObs n) q = 1 / 2 := by
    rw [averageCdf_witness_eq n hn q, hcdf0_q, hcdf1_q]
    have hq_sub : q - 1 = ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) := by dsimp [q]; ring
    have hnum : ((n / 2 : ℕ) : ℝ) * (q / 2) + ((n - n / 2 : ℕ) : ℝ) * ((q - 1) / 2) =
        (n : ℝ) / 2 := by
      have hmul : (n : ℝ) * (q - 1) = ((n - n / 2 : ℕ) : ℝ) := by
        rw [hq_sub, mul_div_cancel₀ _ hnR.ne']
      nlinarith [hab, hmul]
    rw [hnum]
    field_simp [hnR.ne']
  have hXae : ∀ i : Fin n, AEMeasurable (witnessObs n i) (witnessMeasure n) :=
    fun i ↦ (measurable_witnessObs n i).aemeasurable
  apply le_antisymm
  · rw [averageQuantile_le_iff (witnessMeasure n) (witnessObs n) hn_pos hXae
      (by norm_num) (by norm_num), havg_q]
  · by_contra hlt
    push Not at hlt
    have h0lt : cdf (unifIoc 0) (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) <
        cdf (unifIoc 0) q :=
      cdf_unifIoc_lt_of_lt hlt (by linarith) (by linarith)
    have h1le : cdf (unifIoc 1) (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) ≤
        cdf (unifIoc 1) q :=
      monotone_cdf (unifIoc 1) hlt.le
    have havg_lt : averageCdf (witnessMeasure n) (witnessObs n)
        (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) <
        averageCdf (witnessMeasure n) (witnessObs n) q := by
      rw [averageCdf_witness_eq n hn, averageCdf_witness_eq n hn]
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hnR)
      have hb_nn : (0 : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_lt_mul_of_pos_left h0lt ha_pos, mul_le_mul_of_nonneg_left h1le hb_nn]
    have havg_eq := averageCdf_averageQuantile (witnessMeasure n) (witnessObs n) hn_pos hXae
      (continuous_averageCdf_witness n) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    linarith

private theorem heterogeneousQuantileVar_witness_bounds (n : ℕ) (hn : 4 ≤ n) :
    (4 / 25 : ℝ) ≤ heterogeneousQuantileVar (witnessMeasure n) (witnessObs n) (1 / 2) ∧
    heterogeneousQuantileVar (witnessMeasure n) (witnessObs n) (1 / 2) ≤ (21 / 100 : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn4 : ¬ n < 4 := by omega
  set r : ℝ := ((n - n / 2 : ℕ) : ℝ) / (2 * (n : ℝ))
  have hb_lo : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  have hb_hi : 5 * ((n - n / 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 5 * (n - n / 2) ≤ 3 * n by omega)
  have hr_lo : (1 / 4 : ℝ) ≤ r := by
    dsimp [r]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hr_hi : r ≤ (3 / 10 : ℝ) := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hterm : ∀ i : Fin n,
      (4 / 25 : ℝ) ≤
        marginalCdf (witnessMeasure n) (witnessObs n) i
          (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) *
          (1 - marginalCdf (witnessMeasure n) (witnessObs n) i
            (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2))) ∧
      marginalCdf (witnessMeasure n) (witnessObs n) i
          (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) *
          (1 - marginalCdf (witnessMeasure n) (witnessObs n) i
            (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2))) ≤ (21 / 100 : ℝ) := by
    intro i
    rw [averageQuantile_witness_half n hn, marginalCdf_witness]
    have hq_eq : (1 + ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) - 0) / 2 = 1 / 2 + r := by
      dsimp [r]; field_simp [hnR.ne']; ring
    have hq_eq1 : (1 + ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) - 1) / 2 = r := by
      dsimp [r]; field_simp [hnR.ne']; ring
    simp only [witnessMarg, hn4, ↓reduceIte]
    split_ifs with hi
    · rw [cdf_unifIoc, hq_eq]
      have hval : max (0 : ℝ) (min 1 (1 / 2 + r)) = 1 / 2 + r := by
        simp only [max_def, min_def]; split_ifs <;> linarith
      rw [hval]
      constructor <;> nlinarith
    · rw [cdf_unifIoc, hq_eq1]
      have hval : max (0 : ℝ) (min 1 r) = r := by
        simp only [max_def, min_def]; split_ifs <;> linarith
      rw [hval]
      constructor <;> nlinarith
  rw [heterogeneousQuantileVar_def]
  constructor
  · have hsum : (n : ℝ) * (4 / 25 : ℝ) ≤ ∑ i : Fin n,
        marginalCdf (witnessMeasure n) (witnessObs n) i
          (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) *
          (1 - marginalCdf (witnessMeasure n) (witnessObs n) i
            (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2))) := by
      calc
        (n : ℝ) * (4 / 25 : ℝ) = ∑ _i : Fin n, (4 / 25 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hterm i).1
    rw [← inv_mul_cancel_left₀ hnR.ne' (4 / 25 : ℝ)]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnR.le)
  · have hsum : ∑ i : Fin n,
        marginalCdf (witnessMeasure n) (witnessObs n) i
          (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2)) *
          (1 - marginalCdf (witnessMeasure n) (witnessObs n) i
            (averageQuantile (witnessMeasure n) (witnessObs n) (1 / 2))) ≤
        (n : ℝ) * (21 / 100 : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin n, (21 / 100 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hterm i).2
        _ = (n : ℝ) * (21 / 100 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← inv_mul_cancel_left₀ hnR.ne' (21 / 100 : ℝ)]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnR.le)

/-! ### 4. Joint Non-Vacuity Theorem -/

/-- Joint intended-domain non-vacuity witness for the heterogeneous quantile inference framework:
there exists a triangular array of mutually independent real-valued observations with continuous
average distribution functions, paired within-group partition structure, diverging scaled variance
at $\tau = 1/2$, genuine marginal heterogeneity for all $n \ge 4$, and strict variance reduction
$V_n(1/2) < (1/2)(1 - 1/2)$ for all $n \ge 4$. -/
theorem exists_heterogeneous_twoGroup_quantile_inference_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (X : ∀ n, Fin n → Ω n → ℝ)
      (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))),
      (∀ n i, Measurable (X n i)) ∧
      (∀ n, iIndepFun (X n) (P n)) ∧
      (∀ n, 0 < n → Continuous (averageCdf (P n) (X n))) ∧
      (∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n)) ∧
      SatisfiesLindebergVarianceDivergence P X (1 / 2) ∧
      (∀ n, 4 ≤ n → ∃ i j : Fin n, marginalCdf (P n) (X n) i ≠ marginalCdf (P n) (X n) j) ∧
      (∀ n, 4 ≤ n →
        heterogeneousQuantileVar (P n) (X n) (1 / 2) < (1 / 2 : ℝ) * (1 - 1 / 2)) := by
  refine ⟨fun n ↦ Fin n → ℝ, fun _ ↦ inferInstance, witnessMeasure,
    isProbabilityMeasure_witnessMeasure, witnessObs, witnessPartition,
    measurable_witnessObs, iIndepFun_witnessObs,
    fun n _ ↦ continuous_averageCdf_witness n,
    isPairedHeterogeneousPartition_witness, ?_, ?_, ?_⟩
  · refine satisfiesLindebergVarianceDivergence_of_eventually_ge witnessMeasure witnessObs
      (c := 4 / 25) (by norm_num) ?_
    exact Filter.eventually_atTop.mpr ⟨4, fun n hn ↦
      (heterogeneousQuantileVar_witness_bounds n hn).1⟩
  · intro n hn
    have hn4 : ¬ n < 4 := by omega
    refine ⟨⟨0, by omega⟩, ⟨n / 2, by omega⟩, fun heq ↦ ?_⟩
    have h1 := congr_fun heq 1
    rw [marginalCdf_witness, marginalCdf_witness] at h1
    have h0lt : (0 : ℕ) < n / 2 := by omega
    have hself : ¬ n / 2 < n / 2 := lt_irrefl _
    simp only [witnessMarg, hn4, h0lt, hself, ↓reduceIte, cdf_unifIoc] at h1
    norm_num at h1
  · intro n hn
    linarith [(heterogeneousQuantileVar_witness_bounds n hn).2]

end Papers.arxiv_2601_17302
