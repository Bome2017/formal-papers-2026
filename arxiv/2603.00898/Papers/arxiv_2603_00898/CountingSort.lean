module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00898.Semisort
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# High-Probability Work-Efficient Unstable Counting Sort (Corollary 3.1)

This module formalizes Corollary 3.1 (`cor:counting-sort`, `main.tex:825-839`) of Hutton and
Melrod, *High Probability Work Efficient Parallel Algorithms* (`arXiv:2603.00898`): reducing
unstable parallel integer sorting for keys in `Fin n` to `parallelSemisortAlg` (`c_tab = 1`)
followed by deterministic contiguous group-boundary scan, prefix sum, and scatter in `O(n)` work
and `O(log n)` depth.

## Main definitions

* `Papers.arxiv_2603_00898.countingSortFromSemisort`: deterministic `O(n)`-work, `O(log n)`-depth
  reduction from a semisorted array with keys in `Fin n` to a sorted array.
* `Papers.arxiv_2603_00898.parallelCountingSortAlg`: full randomized parallel integer counting
  sort composing `parallelSemisortAlg` with `countingSortFromSemisort`.

## Main results

* `Papers.arxiv_2603_00898.semisorted_group_contiguous`: equal keys in a semisorted array form a
  single contiguous interval.
* `Papers.arxiv_2603_00898.countingSortFromSemisort_correct`: correctness of the deterministic
  reduction.
* `Papers.arxiv_2603_00898.parallel_counting_sort_whp` (`cor:counting-sort`, `main.tex:825-839`):
  `O(n)` work and `O((log n)^5)` depth with probability at least `1 - n^(-γ)`.
-/

public section

universe u

namespace Papers.arxiv_2603_00898

open scoped ENNReal

/-- Contiguous-group property of a semisorted array (`main.tex:832-835`):
for any key `k` occurring in a semisorted list `A'`, all occurrences of `k` form a single
contiguous interval `[i₀, j₀]` (so a linear-time boundary scan identifies each key's interval
and length in `O(n)` work and `O(log n)` depth). -/
theorem semisorted_group_contiguous {Record U : Type*} (key : Record → U)
    {A' : List Record} (hss : IsSemisorted key A') (k : U) :
    ∀ {i j l : ℕ} (hi : i < A'.length) (hj : j < A'.length) (hl : l < A'.length),
      i ≤ j → j ≤ l → key (A'[i]'hi) = k → key (A'[l]'hl) = k → key (A'[j]'hj) = k := by
  intro i j l hi hj hl hij hjl hik hlk
  have := hss hi hj hl hij hjl (hik.trans hlk.symm)
  exact this.trans hik

/-- Deterministic `O(n)`-work, `O(log n)`-depth reduction from a semisorted array `A'` with keys
in `Fin n` to a sorted array via boundary scan, counts array `C[0 : n-1]`, prefix sum, and
group copy (`main.tex:831-839`). -/
def countingSortFromSemisort {Record : Type*} {n : ℕ} (key : Record → Fin n)
    (A' : List Record) : ParResult (List Record) :=
  let out := ((List.finRange n).map fun k => A'.filter (fun r => key r == k)).flatten
  ⟨out, ⟨8 * (A'.length + n) + 1, 8 * logDepth (A'.length + n)⟩⟩

/-- `countingSortFromSemisort` produces a sorted permutation of `A'`. -/
theorem countingSortFromSemisort_correct {Record : Type*} {n : ℕ} (key : Record → Fin n)
    (A' : List Record) :
    (countingSortFromSemisort key A').val.Perm A' ∧
    (countingSortFromSemisort key A').val.Pairwise (fun x y => key x ≤ key y) := by
  have hval : (countingSortFromSemisort key A').val = (parCountingSort key A').val := by
    rw [parCountingSort_val]; rfl
  rw [hval]
  exact ⟨parCountingSort_perm key A', parCountingSort_sorted key A'⟩

/-- Full randomized parallel integer counting sort (`cor:counting-sort`, `main.tex:825-839`):
runs `parallelSemisortAlg` (`c_tab = 1`) on `A`, then applies `countingSortFromSemisort`. -/
noncomputable def parallelCountingSortAlg {Record : Type*} {n : ℕ}
    (key : Record → Fin n) (A : List Record) (K : ℕ) (hK : 3 ≤ K)
    (α_slack c_under τ : ℝ) (hα : 2 ≤ α_slack) (d T_rounds : ℕ) : RandParAlg (List Record) :=
  (parallelSemisortAlg (c_tab := 1) (fun r _ => key r) A K hK α_slack c_under τ hα d
      T_rounds).bind fun r₁ =>
    let r₂ := countingSortFromSemisort key r₁.val
    PMF.pure ⟨r₂.val, WorkDepth.seq r₁.cost r₂.cost⟩

/-- **Corollary 3.1 (`cor:counting-sort`, `main.tex:825-839`)**:
Given an array `A` of `n` records with keys in `Fin n`, `parallelCountingSortAlg` always outputs
a sorted permutation of `A` and runs in `O(n)` work and `O((log n)^5)` depth with probability
at least `1 - n^(-γ)`. -/
theorem parallel_counting_sort_whp {K : ℕ} (hK : 3 ≤ K) {α_slack γ : ℝ}
    (hα : 2 ≤ α_slack) (hγ : 0 < γ) :
    ∃ (C_W C_D : ℝ) (N₀ : ℕ), 0 < C_W ∧ 0 < C_D ∧ 8 ≤ N₀ ∧
      ∀ {Record : Type u} (A : List Record) (key : Record → Fin A.length),
        N₀ ≤ A.length →
        let n := A.length
        let c_under : ℝ := γ + 3
        let τ : ℝ := 4 * (γ + 4) * Real.log (n : ℝ)
        let d : ℕ := max 1 (Nat.ceil ((γ + 3) * Real.log (n : ℝ)))
        let T_rounds : ℕ := 16 * d
        let alg := parallelCountingSortAlg key A K hK α_slack c_under τ hα d T_rounds
        (∀ r ∈ alg.support, r.val.Perm A ∧ r.val.Pairwise (fun x y => key x ≤ key y)) ∧
        (alg.toOuterMeasure
          {r | ¬((r.cost.work : ℝ) ≤ C_W * (n : ℝ) ∧
                 (r.cost.depth : ℝ) ≤ C_D * (Real.log (n : ℝ)) ^ 5)}).toReal ≤
          (n : ℝ) ^ (-γ) := by
  obtain ⟨C_W0, C_D0, N₀, hCW0, hCD0, hN0, hSemi⟩ :=
    parallel_semisort_whp.{u, 0} (c_tab := 1) le_rfl hK hα hγ
  refine ⟨C_W0 + 17, C_D0 + 40, N₀, by linarith, by linarith, hN0, ?_⟩
  intro Record A key hA_len n c_under τ d T_rounds alg
  have hS := hSemi (α := Fin n) (fun r _ => key r) A hA_len
  set alg0 := parallelSemisortAlg (c_tab := 1) (fun r _ => key r) A K hK α_slack c_under τ hα
    d T_rounds
  have hn8 : 8 ≤ n := le_trans hN0 hA_len
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1)
          (le_trans Real.exp_one_lt_d9.le (by linarith))
  constructor
  · intro r hr
    simp only [alg, parallelCountingSortAlg, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hr
    rcases hr with ⟨r₁, hr₁, rfl⟩
    have hc1 := hS.1 r₁ hr₁
    have hc2 := countingSortFromSemisort_correct key r₁.val
    exact ⟨hc2.1.trans hc1.1, hc2.2⟩
  · let Bad0 : Set (ParResult (List Record)) :=
      {r₁ | ¬((r₁.cost.work : ℝ) ≤ C_W0 * (n : ℝ) ∧
              (r₁.cost.depth : ℝ) ≤ C_D0 * (Real.log (n : ℝ)) ^ 5)} ∪ alg0.supportᶜ
    let Bad1 : Set (ParResult (List Record)) :=
      {r | ¬((r.cost.work : ℝ) ≤ (C_W0 + 17) * (n : ℝ) ∧
             (r.cost.depth : ℝ) ≤ (C_D0 + 40) * (Real.log (n : ℝ)) ^ 5)}
    have hbind := pmf_toReal_bind_le_of_bad alg0
      (fun r₁ =>
        let r₂ := countingSortFromSemisort key r₁.val
        PMF.pure ⟨r₂.val, WorkDepth.seq r₁.cost r₂.cost⟩)
      Bad1 Bad0 le_rfl fun r₁ hr₁ => by
        simp only [Bad0, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or,
          not_not] at hr₁
        rcases hr₁ with ⟨⟨hW1, hD1⟩, hsup1⟩
        have hlen1 : r₁.val.length = n := (hS.1 r₁ hsup1).1.length_eq
        simp only [PMF.toOuterMeasure_pure_apply]
        have hnot_bad :
            (⟨(countingSortFromSemisort key r₁.val).val,
              WorkDepth.seq r₁.cost (countingSortFromSemisort key r₁.val).cost⟩ :
              ParResult (List Record)) ∉ Bad1 := by
          simp only [Bad1, Set.mem_ofPred_eq, not_not, WorkDepth.seq_work, WorkDepth.seq_depth,
            countingSortFromSemisort, hlen1]
          constructor
          · have hlen_r : (A.length : ℝ) = (n : ℝ) := rfl
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            push_cast
            rw [hlen_r]
            linarith
          · have hld2 : logDepth (n + n) ≤ logDepth n + Nat.clog 2 2 :=
              logDepth_mul_le (by norm_num : 1 ≤ 2) (by omega)
            have hclog2 : Nat.clog 2 2 = 1 := by decide
            rw [hclog2] at hld2
            have hld_r : (logDepth (n + n) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 := by
              have h1 : (logDepth (n + n) : ℝ) ≤ (logDepth n : ℝ) + 1 := by exact_mod_cast hld2
              linarith [logDepth_le_real (by omega : 3 ≤ n)]
            have hlog_p5 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 ∧
                (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := by
              have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_ge1]
              have h4 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by nlinarith only [h2]
              exact ⟨by nlinarith only [hlog_ge1, h4], by nlinarith only [hlog_ge1, h4]⟩
            push_cast
            nlinarith only [hD1, hld_r, hlog_p5.1, hlog_p5.2]
        rw [ite_eq_right hnot_bad, ENNReal.toReal_zero]
    have hcomp_zero : (alg0.toOuterMeasure alg0.supportᶜ).toReal = 0 := by
      have h0 : alg0.toOuterMeasure alg0.supportᶜ = 0 := by
        rw [PMF.toOuterMeasure_apply]
        trans (∑' _ : ParResult (List Record), (0 : ℝ≥0∞))
        · refine tsum_congr fun r => ?_
          by_cases hr : r ∈ alg0.support
          · simp [hr]
          · rw [PMF.mem_support_iff, not_not] at hr
            simp [hr]
        · exact tsum_zero
      rw [h0, ENNReal.toReal_zero]
    have hBad0_le : (alg0.toOuterMeasure Bad0).toReal ≤ (n : ℝ) ^ (-γ) :=
      (pmf_toReal_union_le alg0 _ _).trans (by linarith [hS.2, hcomp_zero])
    exact hbind.trans (by linarith)

end Papers.arxiv_2603_00898
