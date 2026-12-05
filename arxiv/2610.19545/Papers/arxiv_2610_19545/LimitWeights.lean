module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum, II", arXiv:2610.19545, https://arxiv.org/abs/2610.19545. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19545.FiniteScaling
public import Mathlib.Topology.MetricSpace.Sequences

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Subsequence Limit Passage for Coordinate Weights (`arXiv:2610.19545v1`, Section 3)

Formalization of the finite-to-infinite coordinate weight limit passage from James Tian,
*Normalized Orbit Frames and Essential Spectrum, II* (`arXiv:2610.19545v1`):

1. Subsequence convergence bridge (`exists_limitWeights_of_subseq`): along any strictly increasing
   subsequence `φ : ℕ → ℕ` for which the zero-extended finite scaling weights converge
   coordinatewise to `g : ℕ → ℝ`, dominated convergence via nondecreasing radii and the divergence
   hypothesis `∑_{j ≥ 0} (1 - r_j²) = ∞` force zero mass defect `1 - ∑' j, g j ^ 2 = 0`, strict
   positivity `0 < g j`, moment convergence and positivity, column summability, and exact
   column-sum equality `∑' n, g j ^ 2 * r j ^ (2n) / m n = Q`.
2. Sequential compactness in `[0, 1]^ℕ` yielding the infinite weight sequence (`prop_3_1`).

## Main declarations

* `Papers.arxiv_2610_19545.exists_limitWeights_of_subseq`.
* `Papers.arxiv_2610_19545.prop_3_1`.

## Source correspondence

From `orbit2.tex`, Section 3:

* `\label{eq:3-1a}`,
  and `\label{eq:3-7}`: `exists_limitWeights_of_subseq`.
* `\label{prop:3-1}` and `\label{eq:3-1}`: `prop_3_1`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2610_19545

section LimitWeights

private lemma finiteScaling_moment_pos {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k n : ℕ) :
    0 < ∑ i : Fin (k + 1),
      finiteScalingWeights hQ hr_pos hr_mono k i ^ 2 * r i.1 ^ (2 * n) :=
  Finset.sum_pos
    (fun i _ ↦ mul_pos (sq_pos_of_pos (finiteScalingWeights_pos hQ hr_pos hr_mono k i))
      (pow_pos (hr_pos i.1) _))
    ⟨0, Finset.mem_univ 0⟩

private lemma finite_moment_sum_range_eq {r : ℕ → ℝ} {gFin : ∀ k : ℕ, Fin (k + 1) → ℝ}
    (k n : ℕ) :
    ∑ i : Fin (k + 1), gFin k i ^ 2 * r i.1 ^ (2 * n) =
      ∑ j ∈ Finset.range (k + 1), extendFiniteWeights gFin k j ^ 2 * r j ^ (2 * n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ extendFiniteWeights gFin k j ^ 2 * r j ^ (2 * n))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendFiniteWeights_of_lt i.2]

private lemma extendFiniteWeights_sum_sq_eq_one {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      extendFiniteWeights (finiteScalingWeights hQ hr_pos hr_mono) k j ^ 2 = 1 := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun j ↦ extendFiniteWeights (finiteScalingWeights hQ hr_pos hr_mono) k j ^ 2)]
  calc ∑ i : Fin (k + 1),
        extendFiniteWeights (finiteScalingWeights hQ hr_pos hr_mono) k i.1 ^ 2
      = ∑ i : Fin (k + 1), finiteScalingWeights hQ hr_pos hr_mono k i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [extendFiniteWeights_of_lt i.2]
    _ = 1 := finiteScalingWeights_sum_sq hQ hr_pos hr_mono k

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hhead : Tendsto (f i) atTop (𝓝 (L i)) := hf i (Finset.mem_insert_self i s)
    have htail : Tendsto (fun m ↦ ∑ j ∈ s, f j m) atTop (𝓝 (∑ j ∈ s, L j)) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using hhead.add htail

private lemma tsum_le_of_sum_range_le_atTop {f : ℕ → ℝ} (hf : Summable f) {B : ℝ}
    (hB : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ B) : ∑' n : ℕ, f n ≤ B :=
  le_of_tendsto hf.hasSum.tendsto_sum_nat (Eventually.of_forall hB)

/-- Along any strictly increasing subsequence `φ : ℕ → ℕ` for which the zero-extended finite
scaling weights converge coordinatewise to `g : ℕ → ℝ`, divergence of `∑ (1 - r_j²)` forces
unit `ℓ²` norm `∑' j, g j ^ 2 = 1`, strict coordinate positivity `0 < g j`, moment summability,
positivity, and subsequence convergence, and exact column-sum equality
`∑' n, g j ^ 2 * r j ^ (2 * n) / m_n = Q`. -/
theorem exists_limitWeights_of_subseq {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_lt : ∀ j, r j < 1) (hr_mono : Monotone r)
    (hr_lim : Tendsto r atTop (𝓝 1)) (hr_div : ¬ Summable (fun j ↦ 1 - r j ^ 2))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ℕ → ℝ}
    (hg_lim : ∀ j, Tendsto
      (fun m ↦ extendFiniteWeights (finiteScalingWeights hQ hr_pos hr_mono) (φ m) j)
      atTop (𝓝 (g j))) :
    (∀ j, 0 < g j) ∧
      Summable (fun j ↦ g j ^ 2) ∧ (∑' j, g j ^ 2 = 1) ∧
      (∀ n, Summable (fun j ↦ g j ^ 2 * r j ^ (2 * n))) ∧
      (∀ n, 0 < ∑' j, g j ^ 2 * r j ^ (2 * n)) ∧
      (∀ n, Tendsto
        (fun m ↦ ∑ i : Fin (φ m + 1),
          finiteScalingWeights hQ hr_pos hr_mono (φ m) i ^ 2 * r i.1 ^ (2 * n))
        atTop (𝓝 (∑' j, g j ^ 2 * r j ^ (2 * n)))) ∧
      (∀ j, Summable (fun n ↦ (g j ^ 2 * r j ^ (2 * n)) /
        (∑' i, g i ^ 2 * r i ^ (2 * n)))) ∧
      (∀ j, ∑' n, (g j ^ 2 * r j ^ (2 * n)) / (∑' i, g i ^ 2 * r i ^ (2 * n)) = (Q : ℝ)) := by
  set gFin := finiteScalingWeights hQ hr_pos hr_mono
  have hgFin_pos : ∀ k (j : Fin (k + 1)), 0 < gFin k j :=
    finiteScalingWeights_pos hQ hr_pos hr_mono
  have hgFin_sum : ∀ k, ∑ j : Fin (k + 1), gFin k j ^ 2 = 1 :=
    finiteScalingWeights_sum_sq hQ hr_pos hr_mono
  have hgFin_col : ∀ k (j : Fin (k + 1)), ∑ n ∈ Finset.range (Q * (k + 1)),
      (gFin k j ^ 2 * r j.1 ^ (2 * n)) /
        (∑ i : Fin (k + 1), gFin k i ^ 2 * r i.1 ^ (2 * n)) = (Q : ℝ) :=
    finiteScalingWeights_col_sum hQ hr_pos hr_mono
  have hg_mem : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    isClosed_Icc.mem_of_tendsto (hg_lim j)
      (Eventually.of_forall fun m ↦ extendFiniteWeights_mem_Icc hgFin_pos hgFin_sum (φ m) j)
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ (hg_mem j).1
  have hsum_range_le : ∀ J : ℕ, ∑ j ∈ Finset.range J, g j ^ 2 ≤ 1 := by
    intro J
    have hlim_sum :
        Tendsto (fun m ↦ ∑ j ∈ Finset.range J, extendFiniteWeights gFin (φ m) j ^ 2) atTop
          (𝓝 (∑ j ∈ Finset.range J, g j ^ 2)) :=
      tendsto_finset_sum_atTop _ _ _ fun j _ ↦ (hg_lim j).pow 2
    refine le_of_tendsto hlim_sum (Eventually.of_forall fun m ↦ ?_)
    have h1 : ∑ j ∈ Finset.range J, extendFiniteWeights gFin (φ m) j ^ 2 ≤
        ∑ j ∈ Finset.range (φ m + 1), extendFiniteWeights gFin (φ m) j ^ 2 := by
      by_cases hJ : J ≤ φ m + 1
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ)
          fun _ _ _ ↦ sq_nonneg _
      · have hsplit : Finset.range J =
            Finset.range (φ m + 1) ∪ (Finset.range J \ Finset.range (φ m + 1)) :=
          (Finset.union_sdiff_of_subset (Finset.range_mono (by omega))).symm
        have hzero : ∑ j ∈ Finset.range J \ Finset.range (φ m + 1),
            extendFiniteWeights gFin (φ m) j ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_not : j ∉ Finset.range (φ m + 1) := (Finset.mem_sdiff.mp hj).2
          rw [Finset.mem_range, not_lt] at hj_not
          simp [extendFiniteWeights_of_le hj_not]
        rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, hzero, add_zero]
    exact h1.trans_eq (extendFiniteWeights_sum_sq_eq_one hQ hr_pos hr_mono (φ m))
  have hg_summable : Summable (fun j ↦ g j ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_range_le
  have hg_tsum_le : ∑' j, g j ^ 2 ≤ 1 := tsum_le_of_sum_range_le_atTop hg_summable hsum_range_le
  let a : ℝ := 1 - ∑' j, g j ^ 2
  have ha_nonneg : 0 ≤ a := sub_nonneg.mpr hg_tsum_le
  let m : ℕ → ℝ := fun n ↦ ∑' j, g j ^ 2 * r j ^ (2 * n)
  have hm_summable : ∀ n : ℕ, Summable (fun j ↦ g j ^ 2 * r j ^ (2 * n)) := fun n ↦
    hg_summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _))
      fun j ↦ mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (hr_pos j).le (hr_lt j).le)
  let mExt : ℕ → ℕ → ℝ := fun k n ↦ ∑ i : Fin (k + 1), gFin k i ^ 2 * r i.1 ^ (2 * n)
  have hmExt_lim : ∀ n : ℕ, Tendsto (fun m_idx ↦ mExt (φ m_idx) n) atTop (𝓝 (a + m n)) := by
    intro n
    have hcomp_summable : Summable (fun j ↦ g j ^ 2 * (1 - r j ^ (2 * n))) :=
      hg_summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (pow_le_one₀ (hr_pos j).le (hr_lt j).le)))
        fun j ↦ mul_le_of_le_one_right (sq_nonneg _) (by
          have h0 : 0 ≤ r j ^ (2 * n) := pow_nonneg (hr_pos j).le _
          linarith)
    have hcomp_sum : 1 - (a + m n) = ∑' j, g j ^ 2 * (1 - r j ^ (2 * n)) := by
      have heq : (fun j ↦ g j ^ 2 * (1 - r j ^ (2 * n))) =
          fun j ↦ g j ^ 2 - g j ^ 2 * r j ^ (2 * n) := by
        ext j; ring
      rw [heq, hg_summable.tsum_sub (hm_summable n)]
      change 1 - (1 - ∑' j, g j ^ 2 + ∑' j, g j ^ 2 * r j ^ (2 * n)) = _
      ring
    have hone_sub : ∀ k : ℕ,
        1 - mExt k n = ∑ j ∈ Finset.range (k + 1),
          extendFiniteWeights gFin k j ^ 2 * (1 - r j ^ (2 * n)) := by
      intro k
      calc 1 - mExt k n
          = (∑ j ∈ Finset.range (k + 1), extendFiniteWeights gFin k j ^ 2) -
              ∑ j ∈ Finset.range (k + 1), extendFiniteWeights gFin k j ^ 2 * r j ^ (2 * n) := by
            rw [extendFiniteWeights_sum_sq_eq_one hQ hr_pos hr_mono k]
            dsimp [mExt]
            rw [finite_moment_sum_range_eq]
        _ = ∑ j ∈ Finset.range (k + 1),
              extendFiniteWeights gFin k j ^ 2 * (1 - r j ^ (2 * n)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlim_one_sub : Tendsto (fun m_idx ↦ 1 - mExt (φ m_idx) n) atTop (𝓝 (1 - (a + m n))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htail1 : Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ (2 * n)))
          atTop (𝓝 (1 - (a + m n))) := by
        rw [hcomp_sum]
        exact hcomp_summable.hasSum.tendsto_sum_nat
      have hr_pow : Tendsto (fun J : ℕ ↦ 1 - r J ^ (2 * n)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun J : ℕ ↦ (1 : ℝ) - r J ^ (2 * n)) atTop (𝓝 (1 - 1 ^ (2 * n))) :=
          tendsto_const_nhds.sub (hr_lim.pow (2 * n))
        simpa using hsub
      obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp htail1 (ε / 3) (by positivity)
      obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hr_pow (ε / 3) (by positivity)
      let J := max J₁ J₂
      have hJ_tail : |∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ (2 * n)) - (1 - (a + m n))| <
          ε / 3 := by
        have hdist := hJ₁ J (le_max_left _ _)
        rw [Real.dist_eq] at hdist
        exact hdist
      have hJ_r : 1 - r J ^ (2 * n) < ε / 3 := by
        have hdist := hJ₂ J (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (sub_nonneg.mpr (pow_le_one₀ (hr_pos J).le (hr_lt J).le))] at hdist
        exact hdist
      have hfin_lim :
          Tendsto (fun m_idx ↦ ∑ j ∈ Finset.range J,
              extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n)))
            atTop (𝓝 (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ (2 * n)))) :=
        tendsto_finset_sum_atTop _ _ _ fun j _ ↦ ((hg_lim j).pow 2).mul_const _
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by positivity)
      obtain ⟨M₂, hM₂⟩ :=
        (hφ.tendsto_atTop.eventually (eventually_ge_atTop J)).exists_forall_of_atTop
      refine ⟨max M₁ M₂, fun m_idx hm_idx ↦ ?_⟩
      have hφ_ge : J ≤ φ m_idx + 1 := by
        have := hM₂ m_idx (le_trans (le_max_right _ _) hm_idx)
        omega
      have hsplit : 1 - mExt (φ m_idx) n =
          (∑ j ∈ Finset.range J,
            extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n))) +
          ∑ j ∈ Finset.Ico J (φ m_idx + 1),
            extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n)) := by
        rw [hone_sub (φ m_idx), ← Finset.sum_range_add_sum_Ico _ hφ_ge]
      have hIco_sub : Finset.Ico J (φ m_idx + 1) ⊆ Finset.range (φ m_idx + 1) :=
        fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      have htail_bound :
          ∑ j ∈ Finset.Ico J (φ m_idx + 1),
            extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n)) ≤
          1 - r J ^ (2 * n) := by
        calc ∑ j ∈ Finset.Ico J (φ m_idx + 1),
              extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n))
            ≤ ∑ j ∈ Finset.Ico J (φ m_idx + 1),
                extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r J ^ (2 * n)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_ge : J ≤ j := (Finset.mem_Ico.mp hj).1
              have hr_pow_mono : r J ^ (2 * n) ≤ r j ^ (2 * n) :=
                pow_le_pow_left₀ (hr_pos J).le (hr_mono hj_ge) _
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ = (∑ j ∈ Finset.Ico J (φ m_idx + 1),
                extendFiniteWeights gFin (φ m_idx) j ^ 2) * (1 - r J ^ (2 * n)) := by
              rw [← Finset.sum_mul]
          _ ≤ 1 * (1 - r J ^ (2 * n)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (sub_nonneg.mpr (pow_le_one₀ (hr_pos J).le (hr_lt J).le))
              have hsub : ∑ j ∈ Finset.Ico J (φ m_idx + 1),
                  extendFiniteWeights gFin (φ m_idx) j ^ 2 ≤
                  ∑ j ∈ Finset.range (φ m_idx + 1), extendFiniteWeights gFin (φ m_idx) j ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ sq_nonneg _
              exact hsub.trans_eq (extendFiniteWeights_sum_sq_eq_one hQ hr_pos hr_mono (φ m_idx))
          _ = 1 - r J ^ (2 * n) := one_mul _
      have htail_nn : 0 ≤ ∑ j ∈ Finset.Ico J (φ m_idx + 1),
          extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n)) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (pow_le_one₀ (hr_pos j).le (hr_lt j).le))
      have h1 : |∑ j ∈ Finset.range J,
            extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n)) -
            ∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ (2 * n))| < ε / 3 := by
        have hdist := hM₁ m_idx (le_trans (le_max_left _ _) hm_idx)
        rw [Real.dist_eq] at hdist
        exact hdist
      rw [Real.dist_eq, hsplit]
      set sK :=
        ∑ j ∈ Finset.range J, extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n))
      set sG := ∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ (2 * n))
      set sTail := ∑ j ∈ Finset.Ico J (φ m_idx + 1),
        extendFiniteWeights gFin (φ m_idx) j ^ 2 * (1 - r j ^ (2 * n))
      have htri1 := abs_add_le (sK - sG) (sG - (1 - (a + m n)) + sTail)
      have htri2 := abs_add_le (sG - (1 - (a + m n))) sTail
      have hid :
          sK + sTail - (1 - (a + m n)) = (sK - sG) + ((sG - (1 - (a + m n))) + sTail) := by
        ring
      rw [hid]
      rw [abs_of_nonneg htail_nn] at htri2
      linarith
    have hsub_lim : Tendsto (fun m_idx ↦ (1 : ℝ) - (1 - mExt (φ m_idx) n)) atTop
        (𝓝 (1 - (1 - (a + m n)))) := tendsto_const_nhds.sub hlim_one_sub
    simpa using hsub_lim
  have ham_pos : ∀ n : ℕ, 0 < a + m n := by
    intro n
    by_cases ha : 0 < a
    · exact add_pos_of_pos_of_nonneg ha
        (tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _))
    · have ha0 : a = 0 := le_antisymm (not_lt.mp ha) ha_nonneg
      have hsum1 : ∑' j, g j ^ 2 = 1 := by linarith
      have hex : ∃ j₀ : ℕ, g j₀ ^ 2 ≠ 0 := by
        by_contra h0
        push Not at h0
        simp [h0] at hsum1
      obtain ⟨j₀, hj₀⟩ := hex
      have hterm_pos : 0 < g j₀ ^ 2 * r j₀ ^ (2 * n) :=
        mul_pos (lt_of_le_of_ne (sq_nonneg _) hj₀.symm) (pow_pos (hr_pos j₀) _)
      have hm_pos : 0 < m n :=
        lt_of_lt_of_le hterm_pos ((hm_summable n).le_tsum j₀ fun j _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _))
      linarith
  have hcol_le : ∀ j : ℕ,
      Summable (fun n ↦ (g j ^ 2 * r j ^ (2 * n)) / (a + m n)) ∧
      (∑' n, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) ≤ (Q : ℝ)) := by
    intro j
    have hrange_le : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) ≤ (Q : ℝ) := by
      intro M
      have hlim_M :
          Tendsto (fun m_idx ↦ ∑ n ∈ Finset.range M,
              (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n)
            atTop (𝓝 (∑ n ∈ Finset.range M, (g j ^ 2 * r j ^ (2 * n)) / (a + m n))) :=
        tendsto_finset_sum_atTop _ _ _ fun n _ ↦
          (((hg_lim j).pow 2).mul_const _).div (hmExt_lim n) (ham_pos n).ne'
      refine le_of_tendsto hlim_M ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (max j M))]
        with m_idx hm_idx
      have hj_lt : j < φ m_idx + 1 := by
        have := le_trans (le_max_left j M) hm_idx; omega
      have hM_le : M ≤ Q * (φ m_idx + 1) := by
        have h1 : M ≤ φ m_idx + 1 := by
          have := le_trans (le_max_right j M) hm_idx; omega
        exact h1.trans (Nat.le_mul_of_pos_left _ hQ)
      have hsub_le : ∑ n ∈ Finset.range M,
            (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n ≤
          ∑ n ∈ Finset.range (Q * (φ m_idx + 1)),
            (gFin (φ m_idx) ⟨j, hj_lt⟩ ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n := by
        calc ∑ n ∈ Finset.range M,
              (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n
            = ∑ n ∈ Finset.range M,
                (gFin (φ m_idx) ⟨j, hj_lt⟩ ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n :=
              Finset.sum_congr rfl fun n _ ↦ by rw [extendFiniteWeights_of_lt hj_lt]
          _ ≤ ∑ n ∈ Finset.range (Q * (φ m_idx + 1)),
                (gFin (φ m_idx) ⟨j, hj_lt⟩ ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le)
                fun n _ _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _))
                  (finiteScaling_moment_pos hQ hr_pos hr_mono (φ m_idx) n).le
      exact hsub_le.trans_eq (hgFin_col (φ m_idx) ⟨j, hj_lt⟩)
    have hsum_col := summable_of_sum_range_le
      (fun n ↦ div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _)) (ham_pos n).le)
      hrange_le
    exact ⟨hsum_col, tsum_le_of_sum_range_le_atTop hsum_col hrange_le⟩
  have hprefix_lt : ∀ J : ℕ, ∑ j ∈ Finset.range J, g j ^ 2 < 1 := by
    intro J
    refine lt_of_le_of_ne (hsum_range_le J) fun hJ_eq ↦ ?_
    have htsum_ge : ∑ j ∈ Finset.range J, g j ^ 2 ≤ ∑' j, g j ^ 2 :=
      hg_summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have htsum_eq1 : ∑' j, g j ^ 2 = 1 := le_antisymm hg_tsum_le (hJ_eq ▸ htsum_ge)
    have ha0 : a = 0 := by dsimp [a]; linarith
    have hrest_zero : ∀ j, J ≤ j → g j = 0 := by
      intro j hj
      have hsingle_le : ∑ k ∈ Finset.range J ∪ {j}, g k ^ 2 ≤ 1 := by
        have h1 : ∑ k ∈ Finset.range J ∪ {j}, g k ^ 2 ≤ ∑' k, g k ^ 2 :=
          hg_summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
        linarith
      have hj_not : j ∉ Finset.range J := by simp [hj]
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hj_not), Finset.sum_singleton,
        hJ_eq] at hsingle_le
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hm_fin : ∀ n : ℕ, m n = ∑ j ∈ Finset.range J, g j ^ 2 * r j ^ (2 * n) := fun n ↦
      tsum_eq_sum fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        simp [hrest_zero j hj]
    let N : ℕ := J * Q + 1
    have hdouble : (N : ℝ) ≤ (J : ℝ) * (Q : ℝ) := by
      calc (N : ℝ) = ∑ n ∈ Finset.range N, (1 : ℝ) := by simp
        _ = ∑ n ∈ Finset.range N,
              (∑ j ∈ Finset.range J, g j ^ 2 * r j ^ (2 * n)) / (a + m n) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hne : a + m n ≠ 0 := (ham_pos n).ne'
            have heq : ∑ j ∈ Finset.range J, g j ^ 2 * r j ^ (2 * n) = a + m n := by
              rw [ha0, zero_add, hm_fin n]
            rw [heq, div_self hne]
        _ = ∑ j ∈ Finset.range J,
              ∑ n ∈ Finset.range N, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) := by
            simp_rw [Finset.sum_div]
            exact Finset.sum_comm
        _ ≤ ∑ j ∈ Finset.range J, ∑' n, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) :=
            Finset.sum_le_sum fun j _ ↦ (hcol_le j).1.sum_le_tsum _ fun _ _ ↦
              div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _)) (ham_pos _).le
        _ ≤ ∑ _j ∈ Finset.range J, (Q : ℝ) := Finset.sum_le_sum fun j _ ↦ (hcol_le j).2
        _ = (J : ℝ) * (Q : ℝ) := by simp
    have : (J * Q + 1 : ℝ) ≤ (J * Q : ℝ) := by
      push_cast [N] at hdouble
      exact hdouble
    linarith
  have hcol_eq : ∀ j : ℕ, ∑' n, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) = (Q : ℝ) := by
    intro j
    obtain ⟨i₀, hi₀_gt⟩ := (hr_lim.eventually (Ioi_mem_nhds (hr_lt j))).exists_forall_of_atTop
    let J := max j i₀
    have hJ_r : r j < r (J + 1) := hi₀_gt (J + 1) (le_trans (le_max_right j i₀) (Nat.le_succ _))
    let b : ℝ := 1 - ∑ i ∈ Finset.range (J + 1), g i ^ 2
    have hb_pos : 0 < b := sub_pos.mpr (hprefix_lt (J + 1))
    have htail_lim :
        Tendsto (fun m_idx ↦ ∑ i ∈ Finset.Ico (J + 1) (φ m_idx + 1),
            extendFiniteWeights gFin (φ m_idx) i ^ 2) atTop (𝓝 b) := by
      have hev : ∀ᶠ m_idx in atTop,
          ∑ i ∈ Finset.Ico (J + 1) (φ m_idx + 1), extendFiniteWeights gFin (φ m_idx) i ^ 2 =
            1 - ∑ i ∈ Finset.range (J + 1), extendFiniteWeights gFin (φ m_idx) i ^ 2 := by
        filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop J)] with m_idx hm_idx
        have htot := extendFiniteWeights_sum_sq_eq_one hQ hr_pos hr_mono (φ m_idx)
        rw [← Finset.sum_range_add_sum_Ico (fun i ↦ extendFiniteWeights gFin (φ m_idx) i ^ 2)
          (by omega : J + 1 ≤ φ m_idx + 1)] at htot
        linarith
      have hlim_sub : Tendsto (fun m_idx ↦
          1 - ∑ i ∈ Finset.range (J + 1), extendFiniteWeights gFin (φ m_idx) i ^ 2) atTop
            (𝓝 b) :=
        tendsto_const_nhds.sub (tendsto_finset_sum_atTop _ _ _ fun i _ ↦ (hg_lim i).pow 2)
      exact hlim_sub.congr' (hev.mono fun _ h ↦ h.symm)
    let term : ℕ → ℕ → ℝ := fun m_idx n ↦
      if n < Q * (φ m_idx + 1) then
        (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n
      else 0
    have hterm_lim : ∀ n : ℕ,
        Tendsto (fun m_idx ↦ term m_idx n) atTop
          (𝓝 ((g j ^ 2 * r j ^ (2 * n)) / (a + m n))) := by
      intro n
      have hev : ∀ᶠ m_idx in atTop,
          term m_idx n =
            (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n := by
        filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with m_idx hm_idx
        have hn_lt : n < Q * (φ m_idx + 1) :=
          lt_of_le_of_lt hm_idx
            (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hQ))
        simp [term, hn_lt]
      have hlim_ratio : Tendsto (fun m_idx ↦
          (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n)
          atTop (𝓝 ((g j ^ 2 * r j ^ (2 * n)) / (a + m n))) :=
        (((hg_lim j).pow 2).mul_const _).div (hmExt_lim n) (ham_pos n).ne'
      exact hlim_ratio.congr' (hev.mono fun _ h ↦ h.symm)
    obtain ⟨M₀, hM₀⟩ :=
      (htail_lim.eventually (Ioi_mem_nhds (half_lt_self hb_pos))).exists_forall_of_atTop
    obtain ⟨M₁, hM₁⟩ :=
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop (max J 1))).exists_forall_of_atTop
    let M := max M₀ M₁
    let bound : ℕ → ℝ := fun n ↦ (2 / b) * ((r j / r (J + 1)) ^ 2) ^ n
    have hbound_summable : Summable bound := by
      have hq_nn : 0 ≤ (r j / r (J + 1)) ^ 2 := sq_nonneg _
      have hq_lt1 : (r j / r (J + 1)) ^ 2 < 1 := by
        have hr_div_lt : r j / r (J + 1) < 1 := (div_lt_one (hr_pos (J + 1))).mpr hJ_r
        have hr_div_nn : 0 ≤ r j / r (J + 1) := div_nonneg (hr_pos j).le (hr_pos (J + 1)).le
        nlinarith
      exact (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (2 / b)
    have hdom : ∀ m_idx : ℕ, M ≤ m_idx → ∀ n : ℕ, ‖term m_idx n‖ ≤ bound n := by
      intro m_idx hm_idx n
      have hφ_ge_J : J ≤ φ m_idx :=
        le_trans (le_max_left J 1) (hM₁ m_idx (le_trans (le_max_right _ _) hm_idx))
      have hb_gt : b / 2 < ∑ i ∈ Finset.Ico (J + 1) (φ m_idx + 1),
          extendFiniteWeights gFin (φ m_idx) i ^ 2 := hM₀ m_idx (le_trans (le_max_left _ _) hm_idx)
      have hIco_sub : Finset.Ico (J + 1) (φ m_idx + 1) ⊆ Finset.range (φ m_idx + 1) :=
        fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      have hmExt_ge : (b / 2) * r (J + 1) ^ (2 * n) ≤ mExt (φ m_idx) n := by
        calc (b / 2) * r (J + 1) ^ (2 * n)
            ≤ (∑ i ∈ Finset.Ico (J + 1) (φ m_idx + 1),
                extendFiniteWeights gFin (φ m_idx) i ^ 2) * r (J + 1) ^ (2 * n) :=
              mul_le_mul_of_nonneg_right hb_gt.le (pow_nonneg (hr_pos (J + 1)).le _)
          _ = ∑ i ∈ Finset.Ico (J + 1) (φ m_idx + 1),
                extendFiniteWeights gFin (φ m_idx) i ^ 2 * r (J + 1) ^ (2 * n) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ i ∈ Finset.Ico (J + 1) (φ m_idx + 1),
                extendFiniteWeights gFin (φ m_idx) i ^ 2 * r i ^ (2 * n) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hr_pos (J + 1)).le (hr_mono (Finset.mem_Ico.mp hi).1) _)
                (sq_nonneg _)
          _ ≤ ∑ i ∈ Finset.range (φ m_idx + 1),
                extendFiniteWeights gFin (φ m_idx) i ^ 2 * r i ^ (2 * n) :=
              Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
                fun i _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos i).le _)
          _ = mExt (φ m_idx) n := (finite_moment_sum_range_eq (gFin := gFin) (φ m_idx) n).symm
      have hg_le1 : extendFiniteWeights gFin (φ m_idx) j ^ 2 ≤ 1 := by
        have hm := extendFiniteWeights_mem_Icc hgFin_pos hgFin_sum (φ m_idx) j
        nlinarith [hm.1, hm.2]
      by_cases hn : n < Q * (φ m_idx + 1)
      · have hnn : 0 ≤ term m_idx n := by
          simp only [term, hn, ↓reduceIte]
          exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _))
            (finiteScaling_moment_pos hQ hr_pos hr_mono (φ m_idx) n).le
        rw [Real.norm_of_nonneg hnn]
        simp only [term, hn, ↓reduceIte]
        have hmExt_pos : 0 < (b / 2) * r (J + 1) ^ (2 * n) :=
          mul_pos (half_pos hb_pos) (pow_pos (hr_pos (J + 1)) _)
        calc (extendFiniteWeights gFin (φ m_idx) j ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n
            ≤ (1 * r j ^ (2 * n)) / ((b / 2) * r (J + 1) ^ (2 * n)) :=
              div_le_div₀ (mul_nonneg zero_le_one (pow_nonneg (hr_pos j).le _))
                (mul_le_mul_of_nonneg_right hg_le1 (pow_nonneg (hr_pos j).le _))
                hmExt_pos hmExt_ge
          _ = bound n := by
              dsimp [bound]
              rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
              field_simp
      · simp only [term, hn, ↓reduceIte, norm_zero]
        exact mul_nonneg (div_nonneg (by norm_num) hb_pos.le) (pow_nonneg (sq_nonneg _) _)
    have htsum_tendsto :
        Tendsto (fun m_idx ↦ ∑' n : ℕ, term m_idx n) atTop
          (𝓝 (∑' n : ℕ, (g j ^ 2 * r j ^ (2 * n)) / (a + m n))) := by
      have hdom_ev : ∀ᶠ m_idx in atTop, ∀ n : ℕ, ‖term m_idx n‖ ≤ bound n :=
        eventually_atTop.mpr ⟨M, hdom⟩
      exact tendsto_tsum_of_dominated_convergence hbound_summable hterm_lim hdom_ev
    have htsum_eq_Q : ∀ᶠ m_idx in atTop, (∑' n : ℕ, term m_idx n) = (Q : ℝ) := by
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop j)] with m_idx hm_idx
      have hj_lt : j < φ m_idx + 1 := by omega
      have hfin : ∑' n : ℕ, term m_idx n =
          ∑ n ∈ Finset.range (Q * (φ m_idx + 1)), term m_idx n :=
        tsum_eq_sum fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          simp [term, Nat.not_lt.mpr hn]
      rw [hfin]
      have heq_sum : ∑ n ∈ Finset.range (Q * (φ m_idx + 1)), term m_idx n =
          ∑ n ∈ Finset.range (Q * (φ m_idx + 1)),
            (gFin (φ m_idx) ⟨j, hj_lt⟩ ^ 2 * r j ^ (2 * n)) / mExt (φ m_idx) n :=
        Finset.sum_congr rfl fun n hn ↦ by
          simp [term, Finset.mem_range.mp hn, extendFiniteWeights_of_lt hj_lt]
      exact heq_sum.trans (hgFin_col (φ m_idx) ⟨j, hj_lt⟩)
    exact tendsto_nhds_unique htsum_tendsto
      (tendsto_const_nhds.congr' (htsum_eq_Q.mono fun _ h ↦ h.symm))
  have hg_pos : ∀ j : ℕ, 0 < g j := by
    intro j
    by_contra hle
    have hg0 : g j = 0 := le_antisymm (not_lt.mp hle) (hg_nonneg j)
    have hQ0 : ∑' n, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) = 0 := by simp [hg0]
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    linarith [hcol_eq j]
  have ha0 : a = 0 := by
    by_contra hne
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm hne)
    have hbound_J : ∀ J : ℕ, (Q : ℝ) * ∑ j ∈ Finset.range J, (1 - r j ^ 2) ≤ 1 / a := by
      intro J
      have hsum_eq : (Q : ℝ) * ∑ j ∈ Finset.range J, (1 - r j ^ 2) =
          ∑' n : ℕ,
            (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n) := by
        calc (Q : ℝ) * ∑ j ∈ Finset.range J, (1 - r j ^ 2)
            = ∑ j ∈ Finset.range J,
                (1 - r j ^ 2) * ∑' n, (g j ^ 2 * r j ^ (2 * n)) / (a + m n) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcol_eq j, mul_comm]
          _ = ∑ j ∈ Finset.range J,
                ∑' n, (1 - r j ^ 2) * ((g j ^ 2 * r j ^ (2 * n)) / (a + m n)) := by
              refine Finset.sum_congr rfl fun j _ ↦ (tsum_mul_left).symm
          _ = ∑' n, ∑ j ∈ Finset.range J,
                (1 - r j ^ 2) * ((g j ^ 2 * r j ^ (2 * n)) / (a + m n)) :=
              (Summable.tsum_finsetSum fun j _ ↦ (hcol_le j).1.mul_left (1 - r j ^ 2)).symm
          _ = ∑' n : ℕ, (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) /
                (a + m n) := by
              refine tsum_congr fun n ↦ ?_
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsumm_lhs : Summable (fun n : ℕ ↦
          (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n)) := by
        have heq_fn : (fun n : ℕ ↦
            (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n)) =
            fun n : ℕ ↦ ∑ j ∈ Finset.range J,
              (1 - r j ^ 2) * ((g j ^ 2 * r j ^ (2 * n)) / (a + m n)) := by
          ext n
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq_fn]
        exact summable_sum fun j _ ↦ (hcol_le j).1.mul_left _
      have hterm_le : ∀ n : ℕ,
          (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n) ≤
            (m n - m (n + 1)) / a := by
        intro n
        have hnum_le : ∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n) ≤
            m n - m (n + 1) := by
          have hdiff_eq : ∀ j : ℕ,
              g j ^ 2 * r j ^ (2 * n) - g j ^ 2 * r j ^ (2 * (n + 1)) =
                g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n) := fun j ↦ by
            rw [show r j ^ (2 * (n + 1)) = r j ^ 2 * r j ^ (2 * n) by
              rw [mul_add, mul_one, pow_add, mul_comm (r j ^ (2 * n))]]
            ring
          have htsum_diff :
              m n - m (n + 1) = ∑' j, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n) := by
            dsimp [m]
            rw [← (hm_summable n).tsum_sub (hm_summable (n + 1))]
            exact tsum_congr hdiff_eq
          rw [htsum_diff]
          refine Summable.sum_le_tsum _ (fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
            (sub_nonneg.mpr (by nlinarith [hr_pos j, hr_lt j]))) (pow_nonneg (hr_pos j).le _)) ?_
          exact ((hm_summable n).sub (hm_summable (n + 1))).congr hdiff_eq
        have h1 :
            (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n) ≤
              (m n - m (n + 1)) / (a + m n) :=
          div_le_div_of_nonneg_right hnum_le (ham_pos n).le
        have h2 : (m n - m (n + 1)) / (a + m n) ≤ (m n - m (n + 1)) / a := by
          refine div_le_div_of_nonneg_left ?_ ha_pos (by
            have hm_nn : 0 ≤ m n :=
              tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _)
            linarith)
          have hnn_diff : ∀ j : ℕ,
              g j ^ 2 * r j ^ (2 * (n + 1)) ≤ g j ^ 2 * r j ^ (2 * n) := fun j ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (hr_pos j).le (hr_lt j).le (by omega)) (sq_nonneg _)
          have hle := (hm_summable (n + 1)).tsum_le_tsum hnn_diff (hm_summable n)
          linarith
        exact h1.trans h2
      have hN_le : ∀ N : ℕ,
          ∑ n ∈ Finset.range N,
            (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n) ≤
              1 / a := by
        intro N
        calc ∑ n ∈ Finset.range N,
              (∑ j ∈ Finset.range J, g j ^ 2 * (1 - r j ^ 2) * r j ^ (2 * n)) / (a + m n)
            ≤ ∑ n ∈ Finset.range N, (m n - m (n + 1)) / a :=
              Finset.sum_le_sum fun n _ ↦ hterm_le n
          _ = (∑ n ∈ Finset.range N, (m n - m (n + 1))) / a := (Finset.sum_div _ _ _).symm
          _ = (m 0 - m N) / a := by rw [Finset.sum_range_sub' m N]
          _ ≤ 1 / a := by
              refine div_le_div_of_nonneg_right ?_ ha_pos.le
              have hm0_le : m 0 ≤ 1 := by simpa [m, pow_zero, mul_one] using hg_tsum_le
              have hmN_nn : 0 ≤ m N :=
                tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos j).le _)
              linarith
      rw [hsum_eq]
      exact tsum_le_of_sum_range_le_atTop hsumm_lhs hN_le
    apply hr_div
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    refine summable_of_sum_range_le (c := (1 / a) / (Q : ℝ))
      (fun j ↦ sub_nonneg.mpr (by nlinarith [hr_pos j, hr_lt j]))
      fun J ↦ (le_div_iff₀' hQ_pos).mpr (hbound_J J)
  have hg_sum1 : ∑' j, g j ^ 2 = 1 := by linarith
  have hmExt_lim' : ∀ n : ℕ, Tendsto (fun m_idx ↦ mExt (φ m_idx) n) atTop (𝓝 (m n)) :=
    fun n ↦ by simpa [ha0, zero_add] using hmExt_lim n
  have hcol_eq' : ∀ j : ℕ, ∑' n, (g j ^ 2 * r j ^ (2 * n)) / m n = (Q : ℝ) :=
    fun j ↦ by simpa [ha0, zero_add] using hcol_eq j
  have hcol_sum' : ∀ j : ℕ, Summable (fun n ↦ (g j ^ 2 * r j ^ (2 * n)) / m n) :=
    fun j ↦ by simpa [ha0, zero_add] using (hcol_le j).1
  have hm_pos' : ∀ n : ℕ, 0 < m n := fun n ↦ by simpa [ha0, zero_add] using ham_pos n
  exact ⟨hg_pos, hg_summable, hg_sum1, hm_summable, hm_pos', hmExt_lim', hcol_sum', hcol_eq'⟩

/-- Given a nondecreasing sequence `r : ℕ → ℝ` in `(0, 1)` converging to `1` with divergent
sum `∑_{j ≥ 0} (1 - r_j²) = ∞`, for every positive integer `Q > 0` there exist positive weights
`g : ℕ → ℝ` with unit `ℓ²` norm `∑' j, g j ^ 2 = 1`, summable and strictly positive moments
`m_n = ∑' i, g i ^ 2 * r i ^ (2 * n)`, and summable normalized moment columns satisfying
`∑' n, g j ^ 2 * r j ^ (2 * n) / m_n = Q` for every `j`. -/
theorem prop_3_1 {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_lt : ∀ j, r j < 1) (hr_mono : Monotone r)
    (hr_lim : Tendsto r atTop (𝓝 1)) (hr_div : ¬ Summable (fun j ↦ 1 - r j ^ 2)) :
    ∃ g : ℕ → ℝ, (∀ j, 0 < g j) ∧ Summable (fun j ↦ g j ^ 2) ∧ (∑' j, g j ^ 2 = 1) ∧
      (∀ n, Summable (fun j ↦ g j ^ 2 * r j ^ (2 * n))) ∧
      (∀ n, 0 < ∑' j, g j ^ 2 * r j ^ (2 * n)) ∧
      (∀ j, Summable (fun n ↦ (g j ^ 2 * r j ^ (2 * n)) /
        (∑' i, g i ^ 2 * r i ^ (2 * n)))) ∧
      (∀ j, ∑' n, (g j ^ 2 * r j ^ (2 * n)) / (∑' i, g i ^ 2 * r i ^ (2 * n)) = (Q : ℝ)) := by
  let gFin := finiteScalingWeights hQ hr_pos hr_mono
  let x : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) := fun k j ↦
    ⟨extendFiniteWeights gFin k j,
      extendFiniteWeights_mem_Icc (finiteScalingWeights_pos hQ hr_pos hr_mono)
        (finiteScalingWeights_sum_sq hQ hr_pos hr_mono) k j⟩
  obtain ⟨gBox, φ, hφ, hx_lim⟩ := CompactSpace.tendsto_subseq x
  have hg_lim : ∀ j, Tendsto (fun m ↦ extendFiniteWeights gFin (φ m) j) atTop (𝓝 (gBox j : ℝ)) :=
    fun j ↦ continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hx_lim)
  obtain ⟨hg_pos, hg_summ, hg_sum1, hm_summ, hm_pos, _, hcol_summ, hcol⟩ :=
    exists_limitWeights_of_subseq hQ hr_pos hr_lt hr_mono hr_lim hr_div hφ hg_lim
  exact ⟨fun j ↦ (gBox j : ℝ), hg_pos, hg_summ, hg_sum1, hm_summ, hm_pos, hcol_summ, hcol⟩

end LimitWeights

end Papers.arxiv_2610_19545
