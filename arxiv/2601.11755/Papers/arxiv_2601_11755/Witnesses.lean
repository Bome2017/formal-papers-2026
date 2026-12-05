module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11755.BlockGreedySMP
public import Papers.arxiv_2601_11755.FairCover
public import Papers.arxiv_2601_11755.GreedyHardness
public import Papers.arxiv_2601_11755.NonMonoSCP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module proves unconditional, non-degenerate intended-domain joint-hypothesis witnesses for
the main theorems of `Papers.arxiv_2601_11755`:

1. Strictly non-monotone graph-cut objective (`graphCutObj` on `C₄`) with two non-singleton
   partitions (`{0, 1}` and `{2, 3}`), jointly witnessing `nonmono_bi_guarantee`
   (**Theorem `thm:nonmonobi`**) and `nonmono_scp_combined_guarantee` / `convert_rand_guarantee`
   (**Theorem `thm:convert`**).
2. Monotone set-cover objective (`setCoverObj`) on two non-singleton partitions with non-uniform
   knapsack costs, jointly witnessing `greedy_knapsack_bi_guarantee`
   (**Theorem `thm:SM_knapsack`**), `sckp_block_greedy_corollary` (**Theorem `thm:convk`**), and
   `block_fair_bi_guarantee` (**Theorem `thm:fair_greedy`**).
3. Non-trivial `k_min = 4` partition matroid (`N = 2`, 10 elements, capacities `k = (4, 6)` and
   `k = (4, 4)`), jointly witnessing `block_greedy_nonmono_guarantee`
   (**Theorem `thm:chunkgreedynonmono`**), `block_greedy_mono_guarantee`
   (**Theorem `thm:chunkgreedy`**), `block_greedy_mono_finset_gcd`
   (**Theorem `thm:greedy-gcd`**), `block_greedy_mono_uniform` (**Corollary `coro:mono`**), and
   `block_greedy_then_standard_greedy_guarantee` (**Theorem `thm:standard_greedy`**).
4. Concrete `N = 2`, `k = (2, 3)`, `ε = 1 / 4` witness for `standard_greedy_partition_hardness`
   (**Theorem `thm:hardness`**).
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular

/-! ## Shared Concrete Instances (Private Helpers) -/

section ConcreteInstances

/-- Two non-singleton partitions on `Fin 4`: `U_0 = {0, 1}`, `U_1 = {2, 3}`. -/
private def part2x2 : DisjointPartition (Fin 4) (Fin 2) where
  ground := Finset.univ
  part
    | 0 => {0, 1}
    | 1 => {2, 3}
  biUnion_part := by
    ext x
    fin_cases x <;> simp
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Symmetric unweighted 4-cycle `0 - 1 - 2 - 3 - 0` adjacency weights. -/
private def cycle4Weight (x y : Fin 4) : ℝ :=
  if (x.val + 1) % 4 = y.val ∨ (y.val + 1) % 4 = x.val then 1 else 0

private def cycle4Cut : Finset (Fin 4) → ℝ :=
  graphCutObj Finset.univ cycle4Weight

private theorem cycle4Weight_nonneg (x y : Fin 4) : 0 ≤ cycle4Weight x y := by
  dsimp only [cycle4Weight]
  split_ifs <;> norm_num

private theorem cycle4Cut_val_02 : cycle4Cut {0, 2} = 4 := by
  dsimp only [cycle4Cut]
  rw [graphCutObj_eq_of_subset (Finset.subset_univ _)]
  have hsdiff : (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} := by decide
  rw [hsdiff, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
  norm_num [cycle4Weight]

private theorem cycle4Cut_val_univ : cycle4Cut Finset.univ = 0 := by
  dsimp only [cycle4Cut]
  rw [graphCutObj_eq_of_subset (Finset.subset_univ _)]
  simp

/-- Monotone set-cover assignment on `Fin 4` covering a 4-element universe `Fin 4`. -/
private def cover4 : Fin 4 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {0, 3}

private def cost4 : Fin 4 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 3

/-- Two partitions of size 5 on `Fin 10`: `U_0 = {0..4}`, `U_1 = {5..9}`. -/
private def part2x5 : DisjointPartition (Fin 10) (Fin 2) where
  ground := Finset.univ
  part
    | 0 => Finset.univ.filter fun x : Fin 10 => x.val < 5
    | 1 => Finset.univ.filter fun x : Fin 10 => 5 ≤ x.val
  biUnion_part := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_filter, iff_true]
    omega
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    · exact absurd rfl hij

/-- Complete bipartite graph cut weights between `U_0` and `U_1` on `Fin 10` (strictly
non-monotone: `f(U_0) = 25 > 0 = f(U_0 ∪ U_1)`). -/
private def bip10Weight (x y : Fin 10) : ℝ :=
  if (x.val < 5 ∧ 5 ≤ y.val) ∨ (5 ≤ x.val ∧ y.val < 5) then 1 else 0

private def bip10Cut : Finset (Fin 10) → ℝ :=
  graphCutObj Finset.univ bip10Weight

private theorem bip10Weight_nonneg (x y : Fin 10) : 0 ≤ bip10Weight x y := by
  dsimp only [bip10Weight]
  split_ifs <;> norm_num

end ConcreteInstances

/-! ## Non-Vacuity Witnesses for All Main Theorems -/

/-- Unconditional witness that `graphCutObj` on `C₄` is nonnegative, submodular, and strictly
non-monotone (`f({0, 2}) = 4 > 0 = f(U)`), jointly satisfying all hypotheses of
`nonmono_bi_guarantee` (**Theorem `thm:nonmonobi`**) and `nonmono_scp_combined_guarantee`
(**Theorem `thm:convert`** + `nonmonoBi`). -/
theorem witness_nonmono_smp_and_scp :
    ∃ (P : DisjointPartition (Fin 4) (Fin 2)) (f : Finset (Fin 4) → ℝ) (p : Fin 2 → ℝ)
      (OPT : Finset (Fin 4)),
      IsSubmodular f ∧
      (∀ S ⊆ P.ground, 0 ≤ f S) ∧
      ¬ Monotone f ∧
      (∀ j : Fin 2, 0 ≤ p j) ∧
      (∑ j : Fin 2, p j = 1) ∧
      IsSCPFeasible P f p 3 2 OPT ∧
      0 < f OPT ∧
      (1 / Real.exp 1 - 1 / 4) * f OPT ≤ pmfExpect P (nonmonoBi P f p 2 (1 / 4)) f ∧
      1 - 1 / 4 ≤
        ((convertRand (fun v => nonmonoBi P f p v (1 / 10)) f (1 / 2)
          (1 / Real.exp 1 - 1 / 10) (1 / 10) (1 / 4) 3 (nonmonoBiRounds (1 / 10)) 4).toOuterMeasure
          {res |
            IsSCPBicriteriaApprox P f p 3 2 ((1 + 1 / 2) * (nonmonoBiRounds (1 / 10) : ℝ))
              (1 / Real.exp 1 - 2 * (1 / 10)) res.1 res.2.1 ∧
            1 ≤ res.2.2 ∧ (1 + 1 / 2 : ℝ) ^ (res.2.2 - 1) ≤ 2}).toReal := by
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  have hf_sub : IsSubmodular cycle4Cut := isSubmodular_graphCutObj Finset.univ cycle4Weight_nonneg
  have hf_nn : ∀ S ⊆ part2x2.ground, 0 ≤ cycle4Cut S := fun S _ =>
    graphCutObj_nonneg Finset.univ cycle4Weight_nonneg S
  have hnot_mono : ¬ Monotone cycle4Cut := by
    intro hm
    have hle := hm (Finset.subset_univ ({0, 2} : Finset (Fin 4)))
    rw [cycle4Cut_val_02, cycle4Cut_val_univ] at hle
    norm_num at hle
  have hp : ∀ j : Fin 2, 0 ≤ p j := fun _ => by norm_num [p]
  have hsum : ∑ j : Fin 2, p j = 1 := by simp [p]
  have hOPT_smp : IsSMPFeasible part2x2 p 2 {0, 2} := by
    refine ⟨Finset.subset_univ _, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have h : ({0, 2} : Finset (Fin 4)) ∩ part2x2.part 0 = {0} := by decide
      rw [h]; norm_num [p]
    · have h : ({0, 2} : Finset (Fin 4)) ∩ part2x2.part 1 = {2} := by decide
      rw [h]; norm_num [p]
  have hOPT_scp : IsSCPFeasible part2x2 cycle4Cut p 3 2 {0, 2} :=
    ⟨hOPT_smp, by rw [cycle4Cut_val_02]; norm_num⟩
  have hbi := nonmono_bi_guarantee hf_sub hf_nn hp hsum (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hOPT_smp
  have h2ε : 2 * (1 / 10 : ℝ) ≤ 1 / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    have hhalf : Real.exp (1 / 2) ≤ 2 := by
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp_le : Real.exp 1 ≤ 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hscp := nonmono_scp_combined_guarantee hf_sub hf_nn hp hsum
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 10) h2ε
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) ≤ 2) hOPT_scp
    (maxSteps := 4) (by norm_num)
  exact ⟨part2x2, cycle4Cut, p, {0, 2}, hf_sub, hf_nn, hnot_mono, hp, hsum, hOPT_scp,
    by rw [cycle4Cut_val_02]; norm_num, hbi.2.1, hscp⟩

/-- Unconditional non-degenerate witness for **Theorem `thm:SM_knapsack`**,
**Theorem `thm:convk`**, `sckp_block_greedy_corollary`, and **Theorem `thm:fair_greedy`**
on the monotone set-cover objective `setCoverObj cover4` over two non-singleton partitions. -/
theorem witness_knapsack_and_fair_cover :
    ∃ (P : DisjointPartition (Fin 4) (Fin 2)) (f : Finset (Fin 4) → ℝ)
      (c : Fin 4 → ℝ) (p : Fin 2 → ℝ) (OPT_k OPT_f : Finset (Fin 4)),
      IsSubmodular f ∧
      Monotone f ∧
      0 ≤ f ∅ ∧
      (∀ x ∈ P.ground, 0 < c x) ∧
      IsSCKPFeasible P f c p 4 2 OPT_k ∧
      IsFairMatroidIndep P (fun _ => 1) (fun _ => 2) 3 OPT_f ∧
      (1 - 1 / 4) * f OPT_k ≤ f (greedyKnapsackBi P f c p 2 (1 / 4)) ∧
      (let res := convertKnapsack (fun v => greedyKnapsackBi P f c p v (1 / 4)) f 1 (1 / 2)
          (1 - 1 / 4) (2 * (knapsackBiRounds (1 / 4) : ℝ)) 4 4
        ; IsSCKPBicriteriaApprox P f c p 4 2
          (2 * (1 + 1 / 2) * (knapsackBiRounds (1 / 4) : ℝ)) (1 - 1 / 4) res.1 res.2.1) ∧
      (1 - 1 / 4) * f OPT_f ≤ f (blockFairBi P f (fun _ => 1) (fun _ => 2) 3 (1 / 4)) := by
  let f := setCoverObj cover4
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  have hf_sub : IsSubmodular f := isSubmodular_setCoverObj cover4
  have hf_mono : Monotone f := monotone_setCoverObj cover4
  have hf0 : 0 ≤ f ∅ := by simp [f, setCoverObj_eq_card_biUnion]
  have hc_pos : ∀ x ∈ part2x2.ground, 0 < cost4 x := fun x _ => by
    fin_cases x <;> norm_num [cost4]
  have hp : ∀ j : Fin 2, 0 ≤ p j := fun _ => by norm_num [p]
  have hOPT_smkp : IsSMKPFeasible part2x2 cost4 p 2 {0, 2} := by
    refine ⟨Finset.subset_univ _, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have h : ({0, 2} : Finset (Fin 4)) ∩ part2x2.part 0 = {0} := by decide
      rw [h]; simp [modularSum, cost4, p]
    · have h : ({0, 2} : Finset (Fin 4)) ∩ part2x2.part 1 = {2} := by decide
      rw [h]; simp [modularSum, cost4, p]
  have hcov_02 : f {0, 2} = 4 := by
    dsimp only [f]
    rw [setCoverObj_eq_card_biUnion]
    have hu : ({0, 2} : Finset (Fin 4)).biUnion cover4 = Finset.univ := by decide
    rw [hu]; simp
  have hOPT_sckp : IsSCKPFeasible part2x2 f cost4 p 4 2 {0, 2} := ⟨hOPT_smkp, by rw [hcov_02]⟩
  have hOPT_fair : IsFairMatroidIndep part2x2 (fun _ => 1) (fun _ => 2) 3 {0, 2, 3} := by
    refine ⟨Finset.subset_univ _, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · have h : ({0, 2, 3} : Finset (Fin 4)) ∩ part2x2.part 0 = {0} := by decide
      rw [h]; norm_num
    · have h : ({0, 2, 3} : Finset (Fin 4)) ∩ part2x2.part 1 = {2, 3} := by decide
      rw [h]; norm_num
    · have h0 : ({0, 2, 3} : Finset (Fin 4)) ∩ part2x2.part 0 = {0} := by decide
      have h1 : ({0, 2, 3} : Finset (Fin 4)) ∩ part2x2.part 1 = {2, 3} := by decide
      simp [Fin.sum_univ_two, h0, h1]
  have hk_bi := greedy_knapsack_bi_guarantee hf_sub hf_mono hf0 hc_pos hp
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4) hOPT_smkp
  have hk_sc := sckp_block_greedy_corollary hf_sub hf_mono hf0 hc_pos hp
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 2) hOPT_sckp (maxSteps := 4) (by norm_num)
  have hfair := block_fair_bi_guarantee hf_sub hf_mono hf0
    (by simp : ∑ _j : Fin 2, (1 : ℕ) ≤ 3) (by norm_num : (0 : ℝ) < 1 / 4) hOPT_fair
  exact ⟨part2x2, f, cost4, p, {0, 2}, {0, 2, 3}, hf_sub, hf_mono, hf0, hc_pos, hOPT_sckp,
    hOPT_fair, hk_bi.value, hk_sc.1, hfair.1⟩

/-- Unconditional non-degenerate witness (`N = 2`, 10 elements, `k_min = 4`) for
**Theorem `thm:chunkgreedynonmono`**, **Theorem `thm:chunkgreedy`**,
**Theorem `thm:greedy-gcd`**, **Corollary `coro:mono`**, **Theorem `thm:standard_greedy`**, and
**Theorem `thm:hardness`** (`N = 2`, `k = (2, 3)`, `ε = 1 / 4`). -/
theorem witness_block_greedy_smp_and_hardness :
    ∃ (P : DisjointPartition (Fin 10) (Fin 2)) (f_nm f_m : Finset (Fin 10) → ℝ)
      (k : Fin 2 → ℕ) (OPT : Finset (Fin 10)),
      IsSubmodular f_nm ∧
      (∀ S ⊆ P.ground, 0 ≤ f_nm S) ∧
      IsSubmodular f_m ∧
      Monotone f_m ∧
      0 ≤ f_m ∅ ∧
      IsPartitionCapFeasible P k OPT ∧
      IsPartitionCapFeasible P (fun _ => 4) OPT ∧
      (1 / Real.exp 1 - 3 / (Real.exp 1 * ((blockPhi 4 : ℝ) + 1))) * f_nm OPT ≤
        pmfExpect P (blockGreedyNonmono P f_nm k 4 le_rfl) f_nm ∧
      (1 - 1 / Real.exp 1 - 1 / ((blockPhi 4 : ℝ) + 1)) * f_m OPT ≤
        f_m (blockGreedyMono P f_m (fun j => k j / blockPhi 4) (blockPhi 4)) ∧
      (let c := Finset.univ.gcd k;
        (1 - 1 / Real.exp 1 - 1 / (c : ℝ)) * f_m OPT ≤
          f_m (blockGreedyMono P f_m (fun j => k j / c) c)) ∧
      (1 - 1 / Real.exp 1 - 1 / (4 : ℝ)) * f_m OPT ≤
        f_m (blockGreedyMono P f_m (fun _ => 1) 4) ∧
      max (1 / 2 : ℝ) (1 - 1 / Real.exp 1 - 1 / ((blockPhi 4 : ℝ) + 1)) * f_m OPT ≤
        f_m (postGreedy P f_m k (blockGreedyMono P f_m (fun j => k j / blockPhi 4) (blockPhi 4))) ∧
      (let kh : Fin 2 → ℕ := fun i => if i = 0 then 2 else 3;
        ∃ OPT_h : Finset (HardElem kh),
          IsPartitionCapFeasible (hardPartition kh) kh OPT_h ∧
          hardObj (by norm_num : 2 ≤ 2) kh (by simp [kh]) (1 / 4) OPT_h = 2) := by
  let k : Fin 2 → ℕ := fun i => if i = 0 then 4 else 6
  let f_m : Finset (Fin 10) → ℝ := setCoverObj fun x : Fin 10 => {x}
  let OPT : Finset (Fin 10) := Finset.univ.filter fun x : Fin 10 => x.val < 4
  have hnm_sub : IsSubmodular bip10Cut := isSubmodular_graphCutObj Finset.univ bip10Weight_nonneg
  have hnm_nn : ∀ S ⊆ part2x5.ground, 0 ≤ bip10Cut S := fun S _ =>
    graphCutObj_nonneg Finset.univ bip10Weight_nonneg S
  have hm_sub : IsSubmodular f_m := isSubmodular_setCoverObj _
  have hm_mono : Monotone f_m := monotone_setCoverObj _
  have hm0 : 0 ≤ f_m ∅ := by simp [f_m, setCoverObj_eq_card_biUnion]
  have hk_min : ∀ j : Fin 2, 4 ≤ k j := fun j => by fin_cases j <;> simp [k]
  have hOPT_4 : IsPartitionCapFeasible part2x5 (fun _ => 4) OPT := by
    refine ⟨Finset.subset_univ _, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have h : OPT ∩ part2x5.part 0 = OPT := by
        ext x; simp only [OPT, part2x5, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and]; omega
      rw [h]
      have hcard : OPT.card = 4 := by decide
      omega
    · have h : OPT ∩ part2x5.part 1 = ∅ := by
        ext x; simp only [OPT, part2x5, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false]; omega
      rw [h]; simp
  have hOPT_k : IsPartitionCapFeasible part2x5 k OPT :=
    ⟨hOPT_4.subset, fun j => (hOPT_4.cap j).trans (hk_min j)⟩
  have hgcd1 : 1 ≤ Finset.univ.gcd k := by
    have hval : Finset.univ.gcd k = 2 := by decide
    omega
  have h1 := block_greedy_nonmono_guarantee hnm_sub hnm_nn (le_rfl : 4 ≤ 4) hk_min hOPT_k
  have h2 := block_greedy_mono_guarantee hm_sub hm_mono hm0 (le_rfl : 4 ≤ 4) hk_min hOPT_k
  have h3 := block_greedy_mono_finset_gcd hm_sub hm_mono hm0 hgcd1 hOPT_k
  have h4 := block_greedy_mono_uniform hm_sub hm_mono hm0 (by omega : 1 ≤ 4) hOPT_4
  have h5 := block_greedy_then_standard_greedy_guarantee hm_sub hm_mono hm0
    (le_rfl : 4 ≤ 4) hk_min hOPT_k
  let kh : Fin 2 → ℕ := fun i => if i = 0 then 2 else 3
  have hhard := standard_greedy_partition_hardness (N := 2) (by norm_num) (k := kh)
    (by simp [kh]) (fun i => by fin_cases i <;> simp [kh])
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨OPT_h, hOPT_h_feas, hOPT_h_val⟩ := hhard.2.2.2.2.1
  exact ⟨part2x5, bip10Cut, f_m, k, OPT, hnm_sub, hnm_nn, hm_sub, hm_mono, hm0, hOPT_k, hOPT_4,
    h1.2, h2.2, h3.2, h4.2, h5.2, OPT_h, hOPT_h_feas, by simpa [kh] using hOPT_h_val⟩

end Papers.arxiv_2601_11755
