module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_07370.CodeDefs
public import Papers.arxiv_2610_07370.RandomMatrixAnalytic
public import Papers.arxiv_2610_07370.SubsetCoverage

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coverage Depth of Uniformly Random Linear Codes

Formalizes Section 7 (`section:Random Codes`) of the paper:

* `randomCodeCoverageDepth`: expected coverage depth over the uniform ensemble of full-rank
  $k \times n$ matrices $\mathcal{M}_{k,n}(q)$ over a finite field $F$;
* `randomCodeCoverageDepth_eq_sum_distinct`, `randomCodeCoverageDepth_eq_exact`, and
  `randomCodeCoverageDepth_eq_product`: the distinct-count law-of-total-expectation bridge and
  both exact closed-form formulas (`lem:random-exact`);
* `randomGap` and `randomGap_le_bound`: the additive gap $\Delta_{n,k,q}$ from the MDS
  benchmark and its non-asymptotic upper bound in terms of $S_{n-k}(q)$ (`lem:random-gap-bound`);
* `random_constantRate_gap_bound`, `random_constantRate_depth_bound`,
  `random_constantRate_log_bound`, `random_constantRedundancy_bound`, and
  `random_constantRedundancy_isBigO`: constant-rate and constant-redundancy asymptotic bounds
  (`thm:random-constant-rate` and `thm:random-constant-redundancy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal
open Filter Finset MeasureTheory ProbabilityTheory

section RandomCodeEnsemble

/-- Expected coverage depth over the uniform ensemble of full-rank $k \times n$ matrices over a
finite field $F$ (returning `0` when $n = 0$). -/
def randomCodeCoverageDepth (F : Type*) [Field F] [Fintype F] (k n : ℕ) : ℝ :=
  if hn : 0 < n then
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
      ∑ A : fullRankMatrices F k n, matrixCoverageDepth A.1
  else 0

/-- Definitional unfolding of `randomCodeCoverageDepth`. -/
theorem randomCodeCoverageDepth_def (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    randomCodeCoverageDepth F k n =
      if hn : 0 < n then
        let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
          ∑ A : fullRankMatrices F k n, matrixCoverageDepth A.1
      else 0 := by
  unfold randomCodeCoverageDepth; rfl

/-- At blocklength $n = 0$, `randomCodeCoverageDepth` is `0`. -/
@[simp]
theorem randomCodeCoverageDepth_zero (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    randomCodeCoverageDepth F k 0 = 0 := by
  rw [randomCodeCoverageDepth_def, dite_eq_right_iff]; exact fun h ↦ absurd h (lt_irrefl 0)

/-- Unfolding `randomCodeCoverageDepth` for positive blocklength $n$. -/
theorem randomCodeCoverageDepth_of_pos (F : Type*) [Field F] [Fintype F] (k : ℕ) {n : ℕ}
    (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    randomCodeCoverageDepth F k n =
      (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
        ∑ A : fullRankMatrices F k n, matrixCoverageDepth A.1 := by
  rw [randomCodeCoverageDepth_def]; split_ifs; rfl

/-- `randomCodeCoverageDepth` is always nonnegative. -/
theorem randomCodeCoverageDepth_nonneg (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    0 ≤ randomCodeCoverageDepth F k n := by
  by_cases hn : 0 < n
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [randomCodeCoverageDepth_of_pos F k hn]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun A _ ↦ ?_)
    rw [matrixCoverageDepth_def, coverageDepth_def]; exact ENNReal.toReal_nonneg
  · rw [Nat.eq_zero_of_not_pos hn, randomCodeCoverageDepth_zero]

/-- For $0 < n$ and $k \le n$, `randomCodeCoverageDepth F k n` is at least `1`. -/
theorem one_le_randomCodeCoverageDepth (F : Type*) [Field F] [Fintype F] {k n : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) :
    1 ≤ randomCodeCoverageDepth F k n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [randomCodeCoverageDepth_of_pos F k hn]
  have hpos : (0 : ℝ) < Nat.card (fullRankMatrices F k n) :=
    Nat.cast_pos.mpr (natCard_fullRankMatrices_pos k n hkn)
  have hsum : (Nat.card (fullRankMatrices F k n) : ℝ) ≤
      ∑ A : fullRankMatrices F k n, matrixCoverageDepth A.1 := by
    calc (Nat.card (fullRankMatrices F k n) : ℝ)
      _ = ∑ _A : fullRankMatrices F k n, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
      _ ≤ ∑ A : fullRankMatrices F k n, matrixCoverageDepth A.1 :=
          Finset.sum_le_sum fun A _ ↦ one_le_matrixCoverageDepth (by simpa using A.2)
  rw [← mul_inv_cancel₀ hpos.ne', mul_comm]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

end RandomCodeEnsemble

section ExactFormula

private lemma colProbDist_eq_uniform_map' {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) :
    colProbDist G = (PMF.uniformFintype ι).map G.col := by
  rw [colProbDist_def]; congr 1

private lemma matrixCoverageDepth_eq_subsetExpectedTime' {F ρ ι : Type*} [Field F] [Fintype ι]
    [Nonempty ι] [Nontrivial (ρ → F)] (G : Matrix ρ ι F) :
    matrixCoverageDepth G =
      subsetExpectedTime
        (fun S : Finset ι ↦ Submodule.span F (G.col '' (S : Set ι)) = ⊤) ∅ := by
  rw [matrixCoverageDepth_def, colProbDist_eq_uniform_map',
    coverageDepth_map_col_eq_subsetExpectedTime]

private lemma harmonic_sub_eq_sum_range {d n : ℕ} (hd : d ≤ n) :
    (harmonic n : ℝ) - (harmonic (n - d) : ℝ) =
      ∑ t ∈ Finset.range d, 1 / ((n - t : ℕ) : ℝ) := by
  have hsplit : harmonic (n - d) + ∑ i ∈ Finset.Ico (n - d) n, ((i + 1 : ℕ) : ℚ)⁻¹ =
      harmonic n := by
    simp only [harmonic]
    exact Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ ((i + 1 : ℕ) : ℚ)⁻¹) (Nat.sub_le n d)
  have hsubQ : harmonic n - harmonic (n - d) =
      ∑ i ∈ Finset.Ico (n - d) n, ((i + 1 : ℕ) : ℚ)⁻¹ := (eq_sub_of_add_eq' hsplit).symm
  have hsubR : (harmonic n : ℝ) - (harmonic (n - d) : ℝ) =
      ∑ i ∈ Finset.Ico (n - d) n, 1 / ((i : ℝ) + 1) := by
    rw [← Rat.cast_sub, hsubQ, Rat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [one_div]
  rw [hsubR]
  refine Finset.sum_bij (fun i _ ↦ n - 1 - i)
    (fun i hi ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
    (fun t ht ↦ have := Finset.mem_range.mp ht
      ⟨n - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi; congr 1
      exact_mod_cast (by omega : i + 1 = n - (n - 1 - i)))

private lemma span_col_univ_eq_top {F : Type*} [Field F] {k n : ℕ}
    (A : fullRankMatrices F k n) :
    Submodule.span F (A.1.col '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) = ⊤ := by
  rw [Finset.coe_univ, Set.image_univ]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← A.1.rank_eq_finrank_span_cols, A.2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma not_span_eq_top_of_card_lt {F : Type*} [Field F] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) F) {T : Finset (Fin n)} (hT : T.card < k) :
    Submodule.span F (A.col '' (T : Set (Fin n))) ≠ ⊤ := by
  classical
  intro htop
  have hsp : Submodule.span F ((T.image A.col : Finset (Fin k → F)) : Set (Fin k → F)) = ⊤ := by
    rwa [Finset.coe_image]
  have hfin := finrank_span_le_card (R := F)
    ((T.image A.col : Finset (Fin k → F)) : Set (Fin k → F))
  rw [hsp, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
  have hto : ((T.image A.col : Finset (Fin k → F)) : Set (Fin k → F)).toFinset.card ≤ T.card := by
    simpa using (Finset.card_image_le (f := A.col) (s := T))
  omega

private lemma lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma matrixCoverageDepth_eq_sum_distinct {F : Type*} [Field F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (A : fullRankMatrices F k n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
    let _ : MeasurableSpace (Fin n) := ⊤
    matrixCoverageDepth A.1 =
      ∑ d ∈ Finset.range (n + 1),
        ((Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin n)).toMeasure)
          {J : ℕ → Fin n | stoppingDistinctCount (fun S : Finset (Fin n) ↦
            Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤) ∅ J = d}).toReal *
          ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - d) : ℝ))) := by
  dsimp only
  let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : MeasurableSpace (Fin n) := ⊤
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin n)).toMeasure
  let P : Finset (Fin n) → Prop := fun S ↦ Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤
  have huniv : P Finset.univ := span_col_univ_eq_top A
  let E (d : ℕ) : Set (ℕ → Fin n) := {J | stoppingDistinctCount P ∅ J = d}
  have hEm (d : ℕ) : MeasurableSet (E d) := measurableSet_stoppingDistinctCount_eq P ∅ d
  have hsplit : ∫⁻ J, (subsetStoppingTime P ∅ J).toENNReal ∂μ =
      ∑ d ∈ Finset.range (n + 1),
        ∫⁻ J in E d, (subsetStoppingTime P ∅ J).toENNReal ∂μ := by
    have hsum_int : (∑ d ∈ Finset.range (n + 1),
        ∫⁻ J in E d, (subsetStoppingTime P ∅ J).toENNReal ∂μ) =
        ∫⁻ J, ∑ d ∈ Finset.range (n + 1),
          (E d).indicator (fun x ↦ (subsetStoppingTime P ∅ x).toENNReal) J ∂μ := by
      simp_rw [← lintegral_indicator (hEm _)]
      exact (lintegral_finset_sum_meas μ (Finset.range (n + 1))
        (fun d x ↦ (E d).indicator (fun y ↦ (subsetStoppingTime P ∅ y).toENNReal) x)
        fun d _ ↦ (measurable_toENNReal_subsetStoppingTime P ∅).indicator (hEm d)).symm
    rw [hsum_int]
    refine lintegral_congr fun J ↦ ?_
    let d₀ := stoppingDistinctCount P ∅ J
    have hd₀ : d₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using stoppingDistinctCount_le_card P ∅ J))
    rw [Finset.sum_eq_single d₀]
    · simp [E, d₀]
    · intro d _ hne; simp [E, d₀, hne.symm]
    · intro hnot; exact absurd hd₀ hnot
  have hne_top (d : ℕ) : ∫⁻ J in E d, (subsetStoppingTime P ∅ J).toENNReal ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_subsetStoppingTime_ne_top huniv ∅)
      (setLIntegral_le_lintegral _ _)
  rw [matrixCoverageDepth_eq_subsetExpectedTime' A.1, subsetExpectedTime_def]
  dsimp only
  rw [hsplit, ENNReal.toReal_sum fun d _ ↦ hne_top d]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simpa [E, Fintype.card_fin] using
    lintegral_cond_stoppingDistinctCount huniv ∅ (Nat.zero_le d) hdn

/-- Distinct-count law-of-total-expectation bridge for `randomCodeCoverageDepth`
(`lem:random-exact`). -/
theorem randomCodeCoverageDepth_eq_sum_distinct (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
    let _ : MeasurableSpace (Fin n) := ⊤
    randomCodeCoverageDepth F k n =
      ∑ d ∈ Finset.range (n + 1),
        ((Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
          ∑ A : fullRankMatrices F k n,
            ((Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin n)).toMeasure)
              {J : ℕ → Fin n | stoppingDistinctCount (fun S : Finset (Fin n) ↦
                Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤) ∅ J = d}).toReal) *
          ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - d) : ℝ))) := by
  dsimp only
  let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
  let _ : MeasurableSpace (Fin n) := ⊤
  rw [randomCodeCoverageDepth_of_pos F k (lt_of_lt_of_le hk hkn)]
  simp_rw [matrixCoverageDepth_eq_sum_distinct hk hkn]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [← Finset.sum_mul, mul_assoc]

/-- Tail-probability expansion of `randomCodeCoverageDepth` (`eq:random-tail`). -/
theorem randomCodeCoverageDepth_eq_tail (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
    let _ : MeasurableSpace (Fin n) := ⊤
    randomCodeCoverageDepth F k n =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) +
        (n : ℝ) * ∑ t ∈ Finset.Ico k n,
          (1 / ((n - t : ℕ) : ℝ)) *
            ((Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
              ∑ A : fullRankMatrices F k n,
                ((Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin n)).toMeasure)
                  {J : ℕ → Fin n | t < stoppingDistinctCount (fun S : Finset (Fin n) ↦
                    Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤) ∅ J}).toReal) := by
  classical
  dsimp only
  let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
  let _ : MeasurableSpace (Fin n) := ⊤
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin n)).toMeasure
  let P (A : fullRankMatrices F k n) (S : Finset (Fin n)) : Prop :=
    Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤
  let p (A : fullRankMatrices F k n) (d : ℕ) : ℝ :=
    (μ {J : ℕ → Fin n | stoppingDistinctCount (P A) ∅ J = d}).toReal
  let q (A : fullRankMatrices F k n) (t : ℕ) : ℝ :=
    (μ {J : ℕ → Fin n | t < stoppingDistinctCount (P A) ∅ J}).toReal
  have hP_univ (A : fullRankMatrices F k n) : P A Finset.univ := span_col_univ_eq_top A
  have hP_mono (A : fullRankMatrices F k n) :
      ∀ ⦃S₁ S₂ : Finset (Fin n)⦄, S₁ ⊆ S₂ → P A S₁ → P A S₂ :=
    fun _ _ hsub hS₁ ↦ top_unique (hS₁ ▸ Submodule.span_mono (Set.image_mono hsub))
  have hprob_gt (A : fullRankMatrices F k n) (t : ℕ) :
      q A t = ∑ d ∈ (Finset.range (n + 1)).filter (t < ·), p A d := by
    let s := (Finset.range (n + 1)).filter (t < ·)
    have hdisj : (s : Set ℕ).PairwiseDisjoint
        (fun d ↦ {J : ℕ → Fin n | stoppingDistinctCount (P A) ∅ J = d}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hset : {J : ℕ → Fin n | t < stoppingDistinctCount (P A) ∅ J} =
        ⋃ d ∈ s, {J : ℕ → Fin n | stoppingDistinctCount (P A) ∅ J = d} := by
      ext J
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, s, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro ht
        have hle : stoppingDistinctCount (P A) ∅ J ≤ n := by
          simpa [Fintype.card_fin] using stoppingDistinctCount_le_card (P A) ∅ J
        exact ⟨_, ⟨Nat.lt_succ_of_le hle, ht⟩, rfl⟩
      · rintro ⟨d, ⟨_, hd⟩, hJ⟩; exact hJ ▸ hd
    dsimp only [q, p]
    rw [hset, measure_biUnion_finset hdisj fun d _ ↦ measurableSet_stoppingDistinctCount_eq _ _ _,
      ENNReal.toReal_sum fun d _ ↦ measure_ne_top μ _]
  have hterm_lt (A : fullRankMatrices F k n) {t : ℕ} (htk : t < k) : q A t = 1 := by
    have htn : t ≤ n := (lt_of_lt_of_le htk hkn).le
    dsimp only [q]
    rw [prob_stoppingDistinctCount_gt (hP_univ A) (hP_mono A) (S := ∅) (Nat.zero_le t)
      (by simpa [Fintype.card_fin] using htn)]
    simp only [Finset.empty_subset, true_and, Finset.card_empty, tsub_zero]
    have hfilt : Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t ∧ ¬ P A T) =
        Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun hTc ↦ not_span_eq_top_of_card_lt A.1 (hTc ▸ htk)
    have hcard : (Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t)).card =
        (Fintype.card (Fin n)).choose t := by rw [← Fintype.card_subtype, Fintype.card_finset_len]
    rw [hfilt, hcard, div_self]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by simpa [Fintype.card_fin] using htn)).ne'
  rw [randomCodeCoverageDepth_eq_sum_distinct F hk hkn]
  have h1 : (∑ d ∈ Finset.range (n + 1),
      ((Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ * ∑ A : fullRankMatrices F k n, p A d) *
        ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - d) : ℝ)))) =
      (n : ℝ) * ∑ t ∈ Finset.range n, (1 / ((n - t : ℕ) : ℝ)) *
        ((Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ * ∑ A : fullRankMatrices F k n, q A t) := by
    have hswap1 : (∑ d ∈ Finset.range (n + 1),
        ((Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ * ∑ A : fullRankMatrices F k n, p A d) *
          ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - d) : ℝ)))) =
        (n : ℝ) * (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ * ∑ A : fullRankMatrices F k n,
          ∑ d ∈ Finset.range (n + 1), p A d * ∑ t ∈ Finset.range d, 1 / ((n - t : ℕ) : ℝ) := by
      calc _ = ∑ d ∈ Finset.range (n + 1), ∑ A : fullRankMatrices F k n,
            ((n : ℝ) * (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹) *
              (p A d * ∑ t ∈ Finset.range d, 1 / ((n - t : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            rw [harmonic_sub_eq_sum_range (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)),
              Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun A _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun A _ ↦ by rw [← Finset.mul_sum]
    have hinner (A : fullRankMatrices F k n) :
        (∑ d ∈ Finset.range (n + 1), p A d * ∑ t ∈ Finset.range d, 1 / ((n - t : ℕ) : ℝ)) =
          ∑ t ∈ Finset.range n, (1 / ((n - t : ℕ) : ℝ)) * q A t := by
      simp_rw [Finset.mul_sum]
      have hreidx : (∑ d ∈ Finset.range (n + 1), ∑ t ∈ Finset.range d,
          p A d * (1 / ((n - t : ℕ) : ℝ))) =
          ∑ t ∈ Finset.range n, ∑ d ∈ (Finset.range (n + 1)).filter (t < ·),
            p A d * (1 / ((n - t : ℕ) : ℝ)) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [← Finset.sum_filter]; congr 1; ext t
        simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hreidx]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_mul, ← hprob_gt A t, mul_comm]
    rw [hswap1]; simp_rw [hinner]
    rw [Finset.sum_comm, mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum]; ring
  change (∑ d ∈ Finset.range (n + 1),
      ((Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ * ∑ A : fullRankMatrices F k n, p A d) *
        ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - d) : ℝ)))) = _
  rw [h1, ← Finset.sum_range_add_sum_Ico _ hkn, mul_add]
  congr 1
  have hpos : (Nat.card (fullRankMatrices F k n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_fullRankMatrices_pos k n hkn).ne'
  rw [harmonic_sub_eq_sum_range hkn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have havg : (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
      ∑ A : fullRankMatrices F k n, q A t = 1 := by
    simp_rw [hterm_lt _ (Finset.mem_range.mp ht), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hpos]
  rw [havg, mul_one]

/-- For any fixed `t`-subset `S : Finset (Fin n)` with `t ≤ n`, the number of full-rank
$k \times n$ matrices whose columns indexed by `S` span $F^k$ equals the number of full-rank
$k \times n$ matrices whose first `t` columns have rank $k$ (by column permutation invariance). -/
theorem natCard_fullRankMatrices_span_eq_top (F : Type*) [Field F]
    {k t n : ℕ} (ht : t ≤ n) {S : Finset (Fin n)} (hS : S.card = t) :
    Nat.card {A : fullRankMatrices F k n //
        Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤} =
      Nat.card {A : fullRankMatrices F k n // (prefixCols ht A.1).rank = k} := by
  classical
  let It : Finset (Fin n) := Finset.univ.image (Fin.castLE ht)
  have hIt_card : It.card = t := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective ht), Finset.card_univ,
      Fintype.card_fin]
  have he1_card : Fintype.card {x : Fin n // x ∈ It} = Fintype.card {x : Fin n // x ∈ S} := by
    simp [hIt_card, hS]
  have he2_card : Fintype.card {x : Fin n // x ∉ It} = Fintype.card {x : Fin n // x ∉ S} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin]
    rw [show Fintype.card {x : Fin n // x ∈ It} = t by simp [hIt_card],
      show Fintype.card {x : Fin n // x ∈ S} = t by simp [hS]]
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ It)).symm.trans
      ((Equiv.sumCongr (Fintype.equivOfCardEq he1_card)
        (Fintype.equivOfCardEq he2_card)).trans (Equiv.sumCompl (· ∈ S)))
  have hσ_mem (x : Fin n) : σ x ∈ S ↔ x ∈ It := by
    dsimp [σ]
    rcases hy : (Equiv.sumCompl (· ∈ It)).symm x with z | z
    · have hx : z.1 = x := by simpa using congrArg (Equiv.sumCompl (· ∈ It)) hy.symm
      have hzS : ((Fintype.equivOfCardEq he1_card) z).1 ∈ S :=
        ((Fintype.equivOfCardEq he1_card) z).2
      rw [← hx]; simp [hzS, z.2]
    · have hx : z.1 = x := by simpa using congrArg (Equiv.sumCompl (· ∈ It)) hy.symm
      have hzS : ((Fintype.equivOfCardEq he2_card) z).1 ∉ S :=
        ((Fintype.equivOfCardEq he2_card) z).2
      rw [← hx]; simp [hzS, z.2]
  have hspan_iff (A : Matrix (Fin k) (Fin n) F) :
      Submodule.span F (A.col '' (S : Set (Fin n))) = ⊤ ↔
        (prefixCols ht (A.submatrix id σ)).rank = k := by
    have himg : Set.range (prefixCols ht (A.submatrix id σ)).col =
        A.col '' (S : Set (Fin n)) := by
      ext y; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨σ (Fin.castLE ht j), (hσ_mem (Fin.castLE ht j)).mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)), by ext i; simp [Matrix.col_apply]⟩
      · rintro ⟨x, hxS, rfl⟩
        have hxIt : σ.symm x ∈ It := by rw [← hσ_mem, σ.apply_symm_apply]; exact hxS
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxIt
        exact ⟨j, by ext i; simp [Matrix.col_apply, hj]⟩
    have hrank_iff : (prefixCols ht (A.submatrix id σ)).rank = k ↔
        Submodule.span F (Set.range (prefixCols ht (A.submatrix id σ)).col) = ⊤ := by
      rw [Matrix.rank_eq_finrank_span_cols]
      refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq
        (by simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h), fun h ↦ ?_⟩
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hrank_iff, himg]
  have hrank_sub (A : Matrix (Fin k) (Fin n) F) (e : Equiv.Perm (Fin n)) :
      (A.submatrix id e).rank = A.rank := by
    rw [show (id : Fin k → Fin k) = ⇑(Equiv.refl (Fin k)) from rfl]
    exact Matrix.rank_submatrix A (Equiv.refl (Fin k)) e
  refine Nat.card_congr
    { toFun := fun A ↦ ⟨⟨A.1.1.submatrix id σ, (hrank_sub A.1.1 σ).trans A.1.2⟩,
        (hspan_iff A.1.1).mp A.2⟩
      invFun := fun B ↦
        have hB : B.1.1 = (B.1.1.submatrix id σ.symm).submatrix id σ := by ext i j; simp
        ⟨⟨B.1.1.submatrix id σ.symm, (hrank_sub B.1.1 σ.symm).trans B.1.2⟩,
          (hspan_iff (B.1.1.submatrix id σ.symm)).mpr (hB ▸ B.2)⟩
      left_inv := fun A ↦ Subtype.ext (Subtype.ext (by ext i j; simp))
      right_inv := fun B ↦ Subtype.ext (Subtype.ext (by ext i j; simp)) }

/-- Exact formula for `randomCodeCoverageDepth` (`lem:random-exact`, `eq:random-exact`). -/
theorem randomCodeCoverageDepth_eq_exact (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    randomCodeCoverageDepth F k n =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) +
        (n : ℝ) * ∑ t ∈ Finset.Ico k n,
          (1 / ((n - t : ℕ) : ℝ)) *
            (1 - (Fintype.card F : ℝ) ^ (k * (n - t)) *
              ∏ i ∈ Finset.range k,
                ((Fintype.card F : ℝ) ^ t - (Fintype.card F : ℝ) ^ i) /
                  ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i)) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk hkn⟩⟩
  let _ : MeasurableSpace (Fin n) := ⊤
  set μ := Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin n)).toMeasure
  let P (A : fullRankMatrices F k n) (S : Finset (Fin n)) : Prop :=
    Submodule.span F (A.1.col '' (S : Set (Fin n))) = ⊤
  rw [randomCodeCoverageDepth_eq_tail F hk hkn]
  congr 2; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases Finset.mem_Ico.mp ht with ⟨hkt, htn_lt⟩
  have htn : t ≤ n := htn_lt.le
  congr 1
  have hMpos : (Nat.card (fullRankMatrices F k n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_fullRankMatrices_pos k n hkn).ne'
  have hP_univ (A : fullRankMatrices F k n) : P A Finset.univ := span_col_univ_eq_top A
  have hP_mono (A : fullRankMatrices F k n) :
      ∀ ⦃S₁ S₂ : Finset (Fin n)⦄, S₁ ⊆ S₂ → P A S₁ → P A S₂ :=
    fun _ _ hsub hS₁ ↦ top_unique (hS₁ ▸ Submodule.span_mono (Set.image_mono hsub))
  have hprob (A : fullRankMatrices F k n) :
      (μ {J : ℕ → Fin n | t < stoppingDistinctCount (P A) ∅ J}).toReal =
        ((Finset.univ.filter fun T : Finset (Fin n) ↦ T.card = t ∧ ¬ P A T).card : ℝ) /
          ((n.choose t : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using
      prob_stoppingDistinctCount_gt (hP_univ A) (hP_mono A) (S := ∅) (Nat.zero_le t)
        (by simpa [Fintype.card_fin] using htn)
  have hswap :
      (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
          ∑ A : fullRankMatrices F k n,
            (μ {J : ℕ → Fin n | t < stoppingDistinctCount (P A) ∅ J}).toReal =
        ((n.choose t : ℕ) : ℝ)⁻¹ *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t),
            (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
              (Nat.card {A : fullRankMatrices F k n // ¬ P A T} : ℝ) := by
    have hnat_swap :
        ∑ A : fullRankMatrices F k n,
            (Finset.univ.filter fun T : Finset (Fin n) ↦ T.card = t ∧ ¬ P A T).card =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t),
            Nat.card {A : fullRankMatrices F k n // ¬ P A T} := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hTc : T.card = t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTc h, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Finset.card_filter]
        exact Finset.sum_congr rfl fun A _ ↦ by simp [hTc]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTc]
        exact Finset.sum_eq_zero fun A _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hTc
    have hreal_swap :
        ∑ A : fullRankMatrices F k n,
            ((Finset.univ.filter fun T : Finset (Fin n) ↦ T.card = t ∧ ¬ P A T).card : ℝ) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t),
            (Nat.card {A : fullRankMatrices F k n // ¬ P A T} : ℝ) := by exact_mod_cast hnat_swap
    simp_rw [hprob, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← Finset.mul_sum, hreal_swap]; ring
  rw [hswap]
  have hcomp (T : Finset (Fin n)) (hT : T.card = t) :
      (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
          (Nat.card {A : fullRankMatrices F k n // ¬ P A T} : ℝ) =
        1 - (Nat.card {A : fullRankMatrices F k n // (prefixCols htn A.1).rank = k} : ℝ) /
          (Nat.card (fullRankMatrices F k n) : ℝ) := by
    have hsplit_nat : Nat.card {A : fullRankMatrices F k n // P A T} +
        Nat.card {A : fullRankMatrices F k n // ¬ P A T} = Nat.card (fullRankMatrices F k n) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl fun A : fullRankMatrices F k n ↦ P A T)
    have hsplitR : (Nat.card {A : fullRankMatrices F k n // P A T} : ℝ) +
        (Nat.card {A : fullRankMatrices F k n // ¬ P A T} : ℝ) =
        (Nat.card (fullRankMatrices F k n) : ℝ) := by exact_mod_cast hsplit_nat
    rw [← natCard_fullRankMatrices_span_eq_top F htn hT]; field_simp [hMpos]; linarith
  have hsum_T :
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t),
          (Nat.card (fullRankMatrices F k n) : ℝ)⁻¹ *
            (Nat.card {A : fullRankMatrices F k n // ¬ P A T} : ℝ) =
        ((n.choose t : ℕ) : ℝ) *
          (1 - (Nat.card {A : fullRankMatrices F k n // (prefixCols htn A.1).rank = k} : ℝ) /
            (Nat.card (fullRankMatrices F k n) : ℝ)) := by
    rw [Finset.sum_congr rfl fun T hT ↦ hcomp T (Finset.mem_filter.mp hT).2,
      Finset.sum_const, nsmul_eq_mul]
    congr 1; exact_mod_cast show (Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = t)).card =
      n.choose t by rw [← Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]
  have hch_ne : ((n.choose t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htn).ne'
  rw [hsum_T, ← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul, fullRankPrefix_prob_eq k t n hkt htn]

/-- Product-form exact formula for `randomCodeCoverageDepth` (`lem:random-exact`,
`eq:random-exact-product`). -/
theorem randomCodeCoverageDepth_eq_product (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    randomCodeCoverageDepth F k n =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) +
        (n : ℝ) * ∑ t ∈ Finset.Ico k n,
          (1 / ((n - t : ℕ) : ℝ)) *
            (1 - ∏ i ∈ Finset.range k,
              (1 - ((Fintype.card F : ℝ) ^ ((i : ℤ) - t) -
                (Fintype.card F : ℝ) ^ ((i : ℤ) - n)) /
                (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - n)))) := by
  rw [randomCodeCoverageDepth_eq_exact F hk hkn]
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases Finset.mem_Ico.mp ht with ⟨hkt, htn_lt⟩
  rw [randomExact_product_rewrite hq hkt htn_lt.le]

end ExactFormula

section RandomGapAndBound

/-- Additive gap $\Delta_{n,k,q} = \mathbb{E}[T] - n (H_n - H_{n-k})$ between the uniform random
full-rank code ensemble and the MDS benchmark. -/
def randomGap (F : Type*) [Field F] [Fintype F] (k n : ℕ) : ℝ :=
  randomCodeCoverageDepth F k n - (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ))

/-- Definitional unfolding of `randomGap`. -/
theorem randomGap_def (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    randomGap F k n =
      randomCodeCoverageDepth F k n - (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  unfold randomGap; rfl

/-- Exact-ratio sum expression for `randomGap` when $1 \le k \le n$. -/
theorem randomGap_eq_exact_sum (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    randomGap F k n =
      (n : ℝ) * ∑ t ∈ Finset.Ico k n,
        (1 / ((n - t : ℕ) : ℝ)) *
          (1 - (Fintype.card F : ℝ) ^ (k * (n - t)) *
            ∏ i ∈ Finset.range k,
              ((Fintype.card F : ℝ) ^ t - (Fintype.card F : ℝ) ^ i) /
                ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i)) := by
  rw [randomGap_def, randomCodeCoverageDepth_eq_exact F hk hkn]; ring

/-- Product-form sum expression for `randomGap` when $1 \le k \le n$. -/
theorem randomGap_eq_product_sum (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    randomGap F k n =
      (n : ℝ) * ∑ t ∈ Finset.Ico k n,
        (1 / ((n - t : ℕ) : ℝ)) *
          (1 - ∏ i ∈ Finset.range k,
            (1 - ((Fintype.card F : ℝ) ^ ((i : ℤ) - t) -
              (Fintype.card F : ℝ) ^ ((i : ℤ) - n)) /
              (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - n)))) := by
  rw [randomGap_def, randomCodeCoverageDepth_eq_product F hk hkn]; ring

/-- For $1 \le k \le n$, `randomGap F k n` is nonnegative. -/
theorem randomGap_nonneg (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ randomGap F k n := by
  rw [randomGap_eq_product_sum F hk hkn]
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  refine mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun t ht ↦ ?_)
  rcases Finset.mem_Ico.mp ht with ⟨hkt, htn_lt⟩
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (Finset.prod_le_one₀ ?_ ?_))
  · intro i hi
    have := randomExact_factor_mem_Icc hq (Finset.mem_range.mp hi) hkt htn_lt.le; linarith
  · intro i hi
    have := randomExact_factor_mem_Icc hq (Finset.mem_range.mp hi) hkt htn_lt.le; linarith

/-- Non-asymptotic upper bound on `randomGap` in terms of `auxSm` (`lem:random-gap-bound`). -/
theorem randomGap_le_bound (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    randomGap F k n ≤
      (1 / (1 - (Fintype.card F : ℝ) ^ (-((n - k : ℕ) : ℤ)))) *
        (auxSm (Fintype.card F : ℝ) (n - k) / ((Fintype.card F : ℝ) - 1)) *
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set m : ℕ := n - k
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hm_pos : 1 ≤ m := Nat.sub_pos_of_lt hkn
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hden_m : 0 < 1 - q ^ (-(m : ℤ)) := sub_pos.mpr (zpow_lt_one_of_neg₀ hq (by omega))
  have hterm (t : ℕ) (ht : t ∈ Finset.Ico k n) :
      1 - ∏ i ∈ Finset.range k,
        (1 - (q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n)) / (1 - q ^ ((i : ℤ) - n))) ≤
        (1 / (1 - q ^ (-(m : ℤ)))) * (q ^ ((k : ℤ) - t) / (q - 1)) := by
    rcases Finset.mem_Ico.mp ht with ⟨hkt, htn_lt⟩
    let a : ℕ → ℝ := fun i ↦ (q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n)) / (1 - q ^ ((i : ℤ) - n))
    have ha0 : ∀ i ∈ Finset.range k, 0 ≤ a i := fun i hi ↦
      (randomExact_factor_mem_Icc hq (Finset.mem_range.mp hi) hkt htn_lt.le).1
    have ha1 : ∀ i ∈ Finset.range k, a i ≤ 1 := fun i hi ↦
      (randomExact_factor_mem_Icc hq (Finset.mem_range.mp hi) hkt htn_lt.le).2
    have hdrop (i : ℕ) (hi : i ∈ Finset.range k) :
        a i ≤ (1 / (1 - q ^ (-(m : ℤ)))) * q ^ ((i : ℤ) - t) := by
      have hik : i < k := Finset.mem_range.mp hi
      have hden_i : 0 < 1 - q ^ ((i : ℤ) - n) := sub_pos.mpr (zpow_lt_one_of_neg₀ hq (by omega))
      have hm_cast : (m : ℤ) = (n : ℤ) - k := by dsimp [m]; exact_mod_cast Nat.cast_sub hkn.le
      have hpow_le : q ^ ((i : ℤ) - n) ≤ q ^ (-(m : ℤ)) := zpow_le_zpow_right₀ hq.le (by omega)
      have hnum : q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n) ≤ q ^ ((i : ℤ) - t) := by
        have := zpow_nonneg (zero_lt_one.trans hq).le ((i : ℤ) - n); linarith
      calc a i
        _ ≤ q ^ ((i : ℤ) - t) / (1 - q ^ ((i : ℤ) - n)) :=
            div_le_div_of_nonneg_right hnum hden_i.le
        _ ≤ q ^ ((i : ℤ) - t) / (1 - q ^ (-(m : ℤ))) :=
            div_le_div_of_nonneg_left (zpow_nonneg (zero_lt_one.trans hq).le _)
              hden_m (by linarith)
        _ = (1 / (1 - q ^ (-(m : ℤ)))) * q ^ ((i : ℤ) - t) := by ring
    have hgeom : ∑ i ∈ Finset.range k, q ^ ((i : ℤ) - t) ≤ q ^ ((k : ℤ) - t) / (q - 1) := by
      have hpow_eq : ∑ i ∈ Finset.range k, q ^ ((i : ℤ) - t) =
          q ^ (-(t : ℤ)) * ∑ i ∈ Finset.range k, q ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← zpow_natCast q i, ← zpow_add₀ hq0]; congr 1; ring
      rw [hpow_eq, geom_sum_eq hq.ne' k]
      have hle1 : (q ^ k - 1) / (q - 1) ≤ q ^ k / (q - 1) :=
        div_le_div_of_nonneg_right (by linarith) hq1.le
      calc q ^ (-(t : ℤ)) * ((q ^ k - 1) / (q - 1))
        _ ≤ q ^ (-(t : ℤ)) * (q ^ k / (q - 1)) :=
            mul_le_mul_of_nonneg_left hle1 (zpow_nonneg (zero_lt_one.trans hq).le _)
        _ = q ^ ((k : ℤ) - t) / (q - 1) := by
            rw [← zpow_natCast q k, mul_div_assoc', ← zpow_add₀ hq0]; congr 2; ring
    calc 1 - ∏ i ∈ Finset.range k, (1 - a i)
      _ ≤ ∑ i ∈ Finset.range k, a i := one_sub_prod_one_sub_le_sum ha0 ha1
      _ ≤ ∑ i ∈ Finset.range k, (1 / (1 - q ^ (-(m : ℤ)))) * q ^ ((i : ℤ) - t) :=
          Finset.sum_le_sum hdrop
      _ = (1 / (1 - q ^ (-(m : ℤ)))) * ∑ i ∈ Finset.range k, q ^ ((i : ℤ) - t) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (1 - q ^ (-(m : ℤ)))) * (q ^ ((k : ℤ) - t) / (q - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hsum_reidx :
      ∑ t ∈ Finset.Ico k n, (1 / ((n - t : ℕ) : ℝ)) * q ^ ((k : ℤ) - t) =
        auxSm q m / (m : ℝ) := by
    have hbij :
        ∑ t ∈ Finset.Ico k n, (1 / ((n - t : ℕ) : ℝ)) * q ^ ((k : ℤ) - t) =
          ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * q ^ ((j : ℤ) - (m : ℤ)) := by
      refine Finset.sum_bij (fun t _ ↦ n - t)
        (fun t ht ↦ by rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
                       exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [m]; omega⟩)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          rcases Finset.mem_Ico.mp ht₁ with ⟨_, h1⟩
          rcases Finset.mem_Ico.mp ht₂ with ⟨_, h2⟩; omega)
        (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
          exact ⟨n - j, Finset.mem_Ico.mpr ⟨by dsimp [m] at h2; omega, by omega⟩, by omega⟩)
        (fun t ht ↦ by
          rcases Finset.mem_Ico.mp ht with ⟨hkt, htn⟩
          congr 2
          have hm_cast : (m : ℤ) = (n : ℤ) - k := by dsimp [m]; exact_mod_cast Nat.cast_sub hkn.le
          have hnt_cast : ((n - t : ℕ) : ℤ) = (n : ℤ) - t := by exact_mod_cast Nat.cast_sub htn.le
          omega)
    rw [hbij, auxSm_def]
    have hsm : ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) / (j : ℝ)) * q ^ ((j : ℤ) - (m : ℤ)) =
        (m : ℝ) * ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * q ^ ((j : ℤ) - (m : ℤ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsm]; field_simp [hm_real.ne']
  rw [randomGap_eq_product_sum F hk hkn.le]
  calc (n : ℝ) * ∑ t ∈ Finset.Ico k n, (1 / ((n - t : ℕ) : ℝ)) *
        (1 - ∏ i ∈ Finset.range k,
          (1 - (q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n)) / (1 - q ^ ((i : ℤ) - n))))
    _ ≤ (n : ℝ) * ∑ t ∈ Finset.Ico k n, (1 / ((n - t : ℕ) : ℝ)) *
          ((1 / (1 - q ^ (-(m : ℤ)))) * (q ^ ((k : ℤ) - t) / (q - 1))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
          mul_le_mul_of_nonneg_left (hterm t ht) (by positivity)) (Nat.cast_nonneg n)
    _ = (n : ℝ) * ((1 / (1 - q ^ (-(m : ℤ)))) * (1 / (q - 1)) *
          ∑ t ∈ Finset.Ico k n, (1 / ((n - t : ℕ) : ℝ)) * q ^ ((k : ℤ) - t)) := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (1 / (1 - q ^ (-(m : ℤ)))) * (auxSm q m / (q - 1)) * ((n : ℝ) / (m : ℝ)) := by
        rw [hsum_reidx]; ring

end RandomGapAndBound

section AsymptoticRegimes

/-- Convergence of the non-asymptotic gap upper bound in the constant-rate regime
(`thm:random-constant-rate`). -/
theorem tendsto_randomGap_bound_constRate (F : Type*) [Field F] [Fintype F]
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) {k n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : ∀ᶠ i in Filter.atTop, (k i : ℝ) / (n i : ℝ) = R) :
    Filter.Tendsto
      (fun i ↦
        (1 / (1 - (Fintype.card F : ℝ) ^ (-((n i - k i : ℕ) : ℤ)))) *
          (auxSm (Fintype.card F : ℝ) (n i - k i) / ((Fintype.card F : ℝ) - 1)) *
          (1 / (1 - R)))
      Filter.atTop
      (nhds ((Fintype.card F : ℝ) / (((Fintype.card F : ℝ) - 1) ^ 2 * (1 - R)))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR.2
  let m : ℕ → ℕ := fun i ↦ n i - k i
  have hn_pos : ∀ᶠ i in Filter.atTop, 1 ≤ n i :=
    (Filter.tendsto_atTop.mp hn 1).mono fun _ h ↦ h
  have hm_tendsto : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hnb : ∀ᶠ i in Filter.atTop, (b : ℝ) / (1 - R) ≤ (n i : ℝ) :=
      Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hn) ((b : ℝ) / (1 - R))
    filter_upwards [hn_pos, hk, hnb] with i hni hki hnbi
    have hni_pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hni
    have hkr : (k i : ℝ) = R * (n i : ℝ) := (div_eq_iff hni_pos.ne').mp hki
    have hki_lt : k i < n i := by exact_mod_cast (by nlinarith [hR.2, hni_pos] : (k i : ℝ) < n i)
    have hmul : (b : ℝ) ≤ (1 - R) * (n i : ℝ) := by
      calc (b : ℝ) = (1 - R) * ((b : ℝ) / (1 - R)) := by field_simp [h1R_pos.ne']
        _ ≤ (1 - R) * (n i : ℝ) := mul_le_mul_of_nonneg_left hnbi h1R_pos.le
    exact_mod_cast (show (b : ℝ) ≤ (m i : ℝ) by
      dsimp [m]; rw [Nat.cast_sub hki_lt.le, hkr]; linarith)
  have hpow_zero : Filter.Tendsto (fun i ↦ q ^ (-(m i : ℤ))) Filter.atTop (nhds 0) := by
    have hqinv : Filter.Tendsto (fun d : ℕ ↦ q⁻¹ ^ d) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)
    exact (hqinv.comp hm_tendsto).congr fun i ↦ by simp [zpow_neg, zpow_natCast, inv_pow]
  have hfac1 : Filter.Tendsto (fun i ↦ (1 : ℝ) / (1 - q ^ (-(m i : ℤ))))
      Filter.atTop (nhds 1) := by
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero).inv₀ (by norm_num)
  have hfac2 : Filter.Tendsto (fun i ↦ auxSm q (m i) / (q - 1))
      Filter.atTop (nhds (q / (q - 1) ^ 2)) := by
    have hlim := ((tendsto_auxSm hq).comp hm_tendsto).div_const (q - 1)
    rwa [div_div, ← sq] at hlim
  convert ((hfac1.mul hfac2).mul_const (1 / (1 - R))) using 2
  field_simp [hqsub, h1R_pos.ne']

/-- Constant-rate regime: asymptotic additive-gap upper bound (`thm:random-constant-rate`). -/
theorem random_constantRate_gap_bound (F : Type*) [Field F] [Fintype F]
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) {k n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : ∀ᶠ i in Filter.atTop, (k i : ℝ) / (n i : ℝ) = R) :
    ∀ ε > 0, ∀ᶠ i in Filter.atTop,
      randomGap F (k i) (n i) ≤
        (Fintype.card F : ℝ) / (((Fintype.card F : ℝ) - 1) ^ 2 * (1 - R)) + ε := by
  intro ε hε
  set q : ℝ := (Fintype.card F : ℝ)
  set L : ℝ := q / ((q - 1) ^ 2 * (1 - R))
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR.2
  have hn_pos : ∀ᶠ i in Filter.atTop, 1 ≤ n i :=
    (Filter.tendsto_atTop.mp hn 1).mono fun _ h ↦ h
  have hn_large : ∀ᶠ i in Filter.atTop, (1 / R : ℝ) ≤ (n i : ℝ) :=
    Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hn) (1 / R)
  have hbound_ev : ∀ᶠ i in Filter.atTop,
      (1 / (1 - q ^ (-((n i - k i : ℕ) : ℤ)))) *
        (auxSm q (n i - k i) / (q - 1)) * (1 / (1 - R)) ≤ L + ε := by
    have hlt := Filter.eventually_atTop.mpr
      ((Metric.tendsto_atTop.mp (tendsto_randomGap_bound_constRate F hR hn hk)) ε hε)
    filter_upwards [hlt] with i hi
    rw [Real.dist_eq, abs_lt] at hi; linarith
  filter_upwards [hn_pos, hn_large, hk, hbound_ev] with i hni hnilarge hki hbi
  have hni_pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hni
  have hkr : (k i : ℝ) = R * (n i : ℝ) := (div_eq_iff hni_pos.ne').mp hki
  have hk1 : 1 ≤ k i := by
    have h1 : (1 : ℝ) ≤ R * (n i : ℝ) := by
      calc (1 : ℝ) = R * (1 / R) := by field_simp [hR.1.ne']
        _ ≤ R * (n i : ℝ) := mul_le_mul_of_nonneg_left hnilarge hR.1.le
    exact_mod_cast (hkr.symm ▸ h1)
  have hki_lt : k i < n i := by exact_mod_cast (by nlinarith [hR.2, hni_pos] : (k i : ℝ) < n i)
  have hratio : (n i : ℝ) / ((n i - k i : ℕ) : ℝ) = 1 / (1 - R) := by
    rw [Nat.cast_sub hki_lt.le, hkr, show (n i : ℝ) - R * (n i : ℝ) = (1 - R) * (n i : ℝ) by ring]
    field_simp [hni_pos.ne', h1R_pos.ne']
  have hgap := randomGap_le_bound F hk1 hki_lt
  rw [hratio] at hgap
  exact hgap.trans hbi

/-- Constant-rate regime: harmonic benchmark form of the expected coverage depth bound
(`thm:random-constant-rate`). -/
theorem random_constantRate_depth_bound (F : Type*) [Field F] [Fintype F]
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) {k n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : ∀ᶠ i in Filter.atTop, (k i : ℝ) / (n i : ℝ) = R) :
    ∀ ε > 0, ∀ᶠ i in Filter.atTop,
      randomCodeCoverageDepth F (k i) (n i) ≤
        (n i : ℝ) * ((harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ)) +
          (Fintype.card F : ℝ) / (((Fintype.card F : ℝ) - 1) ^ 2 * (1 - R)) + ε := by
  intro ε hε
  filter_upwards [random_constantRate_gap_bound F hR hn hk ε hε] with i hi
  rw [randomGap_def] at hi; linarith

/-- Constant-rate regime: logarithmic expansion upper bound (`thm:random-constant-rate`). -/
theorem random_constantRate_log_bound (F : Type*) [Field F] [Fintype F]
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) {k n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : ∀ᶠ i in Filter.atTop, (k i : ℝ) / (n i : ℝ) = R) :
    ∀ ε > 0, ∀ᶠ i in Filter.atTop,
      randomCodeCoverageDepth F (k i) (n i) ≤
        (n i : ℝ) * Real.log (1 / (1 - R)) +
          (1 / (1 - R)) * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) ^ 2 - R / 2) +
            ε := by
  intro ε hε
  have h1R_ne : 1 - R ≠ 0 := (sub_pos.mpr hR.2).ne'
  have hharm_ev : ∀ᶠ i in Filter.atTop,
      (n i : ℝ) * ((harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ)) -
        (n i : ℝ) * Real.log (1 / (1 - R)) ≤ -R / (2 * (1 - R)) + ε / 2 := by
    have hlim := Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (tendsto_constRate_harmonic_sub_log hR hn hk)
        (ε / 2) (half_pos hε))
    filter_upwards [hlim] with i hi
    rw [Real.dist_eq, abs_lt] at hi; linarith
  filter_upwards [hharm_ev, random_constantRate_gap_bound F hR hn hk (ε / 2) (half_pos hε)] with
    i hhi hgi
  rw [randomGap_def] at hgi
  have hconst : (Fintype.card F : ℝ) / (((Fintype.card F : ℝ) - 1) ^ 2 * (1 - R)) +
      (-R / (2 * (1 - R))) =
      (1 / (1 - R)) * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) ^ 2 - R / 2) := by
    field_simp [h1R_ne]; ring
  linarith

/-- Constant-redundancy regime: explicit upper bound for fixed redundancy $c = n - k \ge 1$
(`thm:random-constant-redundancy`). -/
theorem random_constantRedundancy_bound (F : Type*) [Field F] [Fintype F]
    {c n : ℕ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) :
    randomCodeCoverageDepth F (n - c) n ≤
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic c : ℝ)) +
        (1 / (1 - (Fintype.card F : ℝ) ^ (-(c : ℤ)))) *
          (auxSm (Fintype.card F : ℝ) c / ((Fintype.card F : ℝ) - 1)) *
          ((n : ℝ) / (c : ℝ)) := by
  have hgap := randomGap_le_bound F (show 1 ≤ n - c by omega) (show n - c < n by omega)
  rw [randomGap_def, show n - (n - c) = c by omega] at hgap
  linarith

/-- Constant-redundancy regime: the additive gap satisfies $\Delta_{n, n-c, q} = O_{q,c}(n)$
(`thm:random-constant-redundancy`). -/
theorem random_constantRedundancy_isBigO (F : Type*) [Field F] [Fintype F]
    {c : ℕ} (hc : 1 ≤ c) :
    (fun n : ℕ ↦ randomGap F (n - c) n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  set q : ℝ := (Fintype.card F : ℝ)
  set C : ℝ := (1 / (1 - q ^ (-(c : ℤ)))) * (auxSm q c / (q - 1)) / (c : ℝ)
  refine ⟨C, Filter.eventually_atTop.mpr ⟨c + 1, fun n hn ↦ ?_⟩⟩
  have hk1 : 1 ≤ n - c := by omega
  have hkn : n - c < n := by omega
  have hsub : n - (n - c) = c := by omega
  have hgap := randomGap_le_bound F hk1 hkn
  rw [hsub] at hgap
  rw [Real.norm_of_nonneg (randomGap_nonneg F hk1 hkn.le),
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  calc randomGap F (n - c) n
    _ ≤ (1 / (1 - q ^ (-(c : ℤ)))) * (auxSm q c / (q - 1)) * ((n : ℝ) / (c : ℝ)) := hgap
    _ = C * (n : ℝ) := by dsimp [C]; ring

end AsymptoticRegimes

end Papers.arxiv_2610_07370
