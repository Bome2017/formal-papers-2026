module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2601_23249.BranchingGadget

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Block LP Values and Strong Branching Tree Size on Packing Instances

This module formalizes the exact single-block LP relaxation values and optimizer sets under
variable fixings, reachable-node $p_i$-integrality and universal child LP feasibility on
$\widetilde I_n(\alpha)$, the mixed-integer optimal value and linear strong branching tree size
$|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_n)| = 2n + 1$, and reusable prefix-node infrastructure for
$y_{1,1}, \dots, y_{d,1}$ branchings from Section 5.2 of Hongyu Cheng and Amitabh Basu,
*Theoretical Challenges in Learning for Branch-and-Cut* (`arXiv:2601.23249v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2601_23249.blockOptSet_of_isFreeBlock`, `blockLPVal_of_isFreeBlock`,
  `blockLPVal_le_packingParam_add_twenty_seven`, `block_values`: exact single-block LP values and
  optimizers on free blocks and under $b_i, y_{i,1}, y_{i,2}, y_{i,3} \in \{0, 1\}$ fixings,
  together with candidate sets, child LP improvements, and strong branching scores on free blocks.
- `Papers.arxiv_2601_23249.varP_notMem_candidateVars_of_no_varP_step`,
  `explored_scaledPackingInstance_children_nonempty`: integrality of $p_i$ at every B&B node not
  branching on $p_i$, and universal left/right child LP feasibility across all explored B&B nodes
  under any branching policy on `scaledPackingInstance n α`.
- `Papers.arxiv_2601_23249.mipOptVal_scaledPackingInstance`, `mipOptVal_packingInstance`,
  `sbSpineNode`, `bbTreeNodes_policySB_scaledPackingInstance`, `sb_tree_size_InK`: mixed-integer
  optimum $\mathrm{OPT}(I_n) = n(M + 20)$ and exact best-bound strong branching tree size $2n + 1$.
- `Papers.arxiv_2601_23249.y1PrefixNode`, `y1PrefixNode_snoc`, `y1PrefixNode_injective`,
  `lpVal_y1PrefixNode`, `not_hasIntegralLPOpt_y1PrefixNode`,
  `varY1_mem_candidateVars_y1PrefixNode`, `varB_mem_candidateVars_y1PrefixNode`: reusable depth-$d$
  $y_{i,1}$-fixing node family $N_\sigma$ ($\sigma \in \{0, 1\}^d$).

## Source correspondence

- : `blockOptSet_of_isFreeBlock`, `blockLPVal_of_isFreeBlock`,
  `blockOptSet_and_blockLPVal_of_b_zero`, `blockOptSet_and_blockLPVal_of_b_one`,
  `blockOptSet_and_blockLPVal_of_y1_zero`, `blockOptSet_and_blockLPVal_of_y1_one`,
  `blockOptSet_and_blockLPVal_of_y2_zero`, `blockOptSet_and_blockLPVal_of_y2_one`,
  `blockOptSet_and_blockLPVal_of_y3_zero`, `blockOptSet_and_blockLPVal_of_y3_one`, `block_values`.
- : `mipOptVal_scaledPackingInstance`, `mipOptVal_packingInstance`,
  `sbSpineNode`, `bbTreeNodes_policySB_scaledPackingInstance`, `sb_tree_size_InK`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2601_23249

/-! ### 1. Single-Block LP Values, Optimizers, and Free-Block Scores -/

private lemma fifteen_le_packingParam_of_fin {n : ℕ} (i : Fin n) : 15 ≤ packingParam n :=
  fifteen_le_packingParam (by have := i.isLt; omega)

private lemma eq_vec5 {u : Fin 5 → ℝ} {a b c d e : ℝ} (h0 : u 0 = a) (h1 : u 1 = b)
    (h2 : u 2 = c) (h3 : u 3 = d) (h4 : u 4 = e) : u = ![a, b, c, d, e] := by
  ext r; fin_cases r <;> simp [h0, h1, h2, h3, h4]

private lemma fin5_cases (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> simp

private lemma ereal_coe_max (x y : ℝ) : max (x : EReal) (y : EReal) = ((max x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), max_eq_right h]
  · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), max_eq_left h]

/-- One-dimensional piecewise-linear profile lemma on $(b, p)$ with $p \le 1$ and $2b + p \le 2$:
whenever $0 < s < 2M$, $s b + M p \le s / 2 + M$, with equality iff $b = 1 / 2$ and $p = 1$. -/
private lemma profile_max_at_half {M s b p : ℝ} (hs0 : 0 < s) (hsM : s < 2 * M)
    (hp1 : p ≤ 1) (hbp : 2 * b + p ≤ 2) :
    s * b + M * p ≤ s / 2 + M ∧ (s * b + M * p = s / 2 + M ↔ b = 1 / 2 ∧ p = 1) := by
  have hMpos : 0 < M := by linarith
  have hle : s * b + M * p ≤ s / 2 + M := by
    rcases le_or_gt b (1 / 2) with hb | hb
    · nlinarith
    · have hMp : M * p ≤ M * (2 - 2 * b) := mul_le_mul_of_nonneg_left (by linarith) hMpos.le
      nlinarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨hb, hp⟩ ↦ by rw [hb, hp]; ring⟩⟩
  rcases lt_trichotomy b (1 / 2) with hblt | rfl | hbgt
  · nlinarith
  · exact ⟨rfl, by nlinarith⟩
  · have hMp : M * p ≤ M * (2 - 2 * b) := mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    have hdiff : 0 < (2 * M - s) * (b - 1 / 2) := mul_pos (by linarith) (by linarith)
    nlinarith

private lemma blockOptSet_eq_singleton_and_blockLPVal_eq {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    {S : Set (Fin 5 → ℝ)} (hReg : blockNodeRegion n N i = S) {uStar : Fin 5 → ℝ} {v : ℝ}
    (huStar : uStar ∈ S) (hv : packingBlockObj (packingParam n) ⬝ᵥ uStar = v)
    (hUpp : ∀ u ∈ S, packingBlockObj (packingParam n) ⬝ᵥ u ≤ v ∧
      (packingBlockObj (packingParam n) ⬝ᵥ u = v → u = uStar)) :
    blockOptSet n N i = {uStar} ∧ blockLPVal n N i = v := by
  have huOpt : uStar ∈ blockOptSet n N i := by
    rw [mem_blockOptSet_iff, hReg]
    exact ⟨huStar, fun w hw ↦ (hUpp w hw).1.trans hv.symm.le⟩
  have hVal : blockLPVal n N i = v := (blockLPVal_eq_of_mem_blockOptSet huOpt).trans hv
  refine ⟨?_, hVal⟩
  ext u; rw [mem_blockOptSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hu ↦ (hUpp u (hReg ▸ hu.1)).2
    ((blockLPVal_eq_of_mem_blockOptSet (mem_blockOptSet_iff.mpr hu)).symm.trans hVal),
    fun hEq ↦ hEq ▸ mem_blockOptSet_iff.mp huOpt⟩

private lemma vec5_mem_packingBlockSet {a b c d e : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (h1 : 2 * a + b ≤ 2) (h2 : a + c + d ≤ 2) (h3 : a + c + e ≤ 2) (h4 : a + d + e ≤ 2) :
    (![a, b, c, d, e] : Fin 5 → ℝ) ∈ packingBlockSet := by
  rw [mem_packingBlockSet_iff]
  refine ⟨fun r ↦ ?_, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
  fin_cases r <;> simpa

private lemma freeVec_mem_packingBlockSet :
    (![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4] : Fin 5 → ℝ) ∈ packingBlockSet := by
  refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
private lemma bZeroVec_mem :
    (![0, 1, 1, 1, 1] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | u 0 ≤ 0} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma bOneVec_mem :
    (![1, 0, 1 / 2, 1 / 2, 1 / 2] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | 1 ≤ u 0} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma y1ZeroVec_mem :
    (![1 / 2, 1, 0, 3 / 4, 3 / 4] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | u 2 ≤ 0} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma y1OneVec_mem :
    (![1 / 2, 1, 1, 1 / 2, 1 / 2] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | 1 ≤ u 2} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma y2ZeroVec_mem :
    (![1 / 2, 1, 1 / 2, 0, 1] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | u 3 ≤ 0} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma y2OneVec_mem :
    (![1 / 2, 1, 1 / 2, 1, 1 / 2] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | 1 ≤ u 3} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma y3ZeroVec_mem :
    (![1 / 2, 1, 1 / 2, 1, 0] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | u 4 ≤ 0} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩
private lemma y3OneVec_mem :
    (![1 / 2, 1, 1 / 2, 1 / 2, 1] : Fin 5 → ℝ) ∈ {u ∈ packingBlockSet | 1 ≤ u 4} :=
  ⟨by refine vec5_mem_packingBlockSet ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num, by norm_num⟩

private lemma freeBlock_bound {M : ℝ} (hM : 15 ≤ M) {u : Fin 5 → ℝ} (hu : u ∈ packingBlockSet) :
    packingBlockObj M ⬝ᵥ u ≤ M + 27 ∧
      (packingBlockObj M ⬝ᵥ u = M + 27 ↔ u = ![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4]) := by
  obtain ⟨hunit, hc1, hc2, hc3, hc4⟩ := mem_packingBlockSet_iff.mp hu
  have u0 := hunit 0; have u1 := hunit 1
  have u2 := hunit 2; have u3 := hunit 3; have u4 := hunit 4
  have ht : 2 - u 0 ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hy : (![u 2, u 3, u 4] : Fin 3 → ℝ) ∈ trianglePackSet (2 - u 0) := by
    rw [mem_trianglePackSet_iff]
    refine ⟨fun r ↦ ?_, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    fin_cases r <;> dsimp <;> assumption
  obtain ⟨_, hyLe, hyEq, _⟩ := triangle_pack ht
  have hy_ub : 4 * u 2 + 8 * u 3 + 8 * u 4 ≤ 10 * (2 - u 0) := by simpa using hyLe _ hy
  obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := M) (s := 14) (b := u 0) (p := u 1)
    (by norm_num) (by linarith) u1.2 hc1
  rw [packingBlockObj_dotProduct]
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]; norm_num; ring⟩⟩
  obtain ⟨hb, hp⟩ := hpEq.mp (by linarith)
  have hyVec := (hyEq _ hy).mp (by dsimp; linarith)
  have h2 : u 2 = 3 / 4 := by have := congr_fun hyVec 0; dsimp at this; linarith
  have h3 : u 3 = 3 / 4 := by have := congr_fun hyVec 1; dsimp at this; linarith
  have h4 : u 4 = 3 / 4 := by have := congr_fun hyVec 2; dsimp at this; linarith
  exact eq_vec5 hb hp h2 h3 h4

/-- In a single block of `I_n` whose `blockNodeRegion` equals `packingBlockSet`, the unique LP
optimizer is `(1/2, 1, 3/4, 3/4, 3/4)` and the block LP value is `packingParam n + 27`. -/
theorem blockOptSet_and_blockLPVal_of_eq_packingBlockSet {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = packingBlockSet) :
    blockOptSet n N i = {![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4]} ∧
      blockLPVal n N i = packingParam n + 27 := by
  have hM := fifteen_le_packingParam_of_fin i
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg freeVec_mem_packingBlockSet
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u hu ↦ ?_
  exact ⟨(freeBlock_bound hM hu).1, (freeBlock_bound hM hu).2.mp⟩

/-- On a free block `i` at node `N`, the unique block LP optimizer is `(1/2, 1, 3/4, 3/4, 3/4)`. -/
theorem blockOptSet_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) :
    blockOptSet n N i = {![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4]} :=
  (blockOptSet_and_blockLPVal_of_eq_packingBlockSet
    (blockNodeRegion_eq_packingBlockSet_of_isFreeBlock hfree)).1

/-- On a free block `i` at node `N`, the unscaled block LP value equals `packingParam n + 27`. -/
theorem blockLPVal_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) :
    blockLPVal n N i = packingParam n + 27 :=
  (blockOptSet_and_blockLPVal_of_eq_packingBlockSet
    (blockNodeRegion_eq_packingBlockSet_of_isFreeBlock hfree)).2

/-- Every feasible block at any B&B node has unscaled block LP value at most
`packingParam n + 27`. -/
theorem blockLPVal_le_packingParam_add_twenty_seven {n : ℕ} (N : BBNode (5 * n)) (i : Fin n)
    (hne : (blockNodeRegion n N i).Nonempty) :
    blockLPVal n N i ≤ packingParam n + 27 := by
  have hRootFree : IsFreeBlock (BBNode.root : BBNode (5 * n)) i := by
    rw [isFreeBlock_iff, BBNode.root_history]; simp
  exact (blockLPVal_mono_of_isPrefix (by rw [BBNode.root_history]; exact List.nil_prefix) i
    hne).trans (blockLPVal_of_isFreeBlock hRootFree).le

/-- When `b_i` is fixed to `0` (`u 0 ≤ 0`) with all other variables in block `i` free, the unique
block LP optimizer is `(0, 1, 1, 1, 1)` and the block LP value equals `packingParam n + 20`. -/
theorem blockOptSet_and_blockLPVal_of_b_zero {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | u 0 ≤ 0}) :
    blockOptSet n N i = {![0, 1, 1, 1, 1]} ∧ blockLPVal n N i = packingParam n + 20 := by
  have hMpos : 0 < packingParam n := packingParam_pos n
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg bZeroVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u ⟨huPack, hu0le⟩ ↦ ?_
  obtain ⟨hunit, _, _, _, _⟩ := mem_packingBlockSet_iff.mp huPack
  have u0 := hunit 0; have u1 := hunit 1
  have u2 := hunit 2; have u3 := hunit 3; have u4 := hunit 4
  have hb0 : u 0 = 0 := le_antisymm hu0le u0.1
  have hMp : packingParam n * u 1 ≤ packingParam n := by nlinarith
  rw [packingBlockObj_dotProduct]
  exact ⟨by linarith, fun heq ↦ eq_vec5 hb0 (by nlinarith) (by linarith) (by linarith)
    (by linarith)⟩

/-- When `b_i` is fixed to `1` (`1 ≤ u 0`) with all other variables in block `i` free, the unique
block LP optimizer is `(1, 0, 1/2, 1/2, 1/2)` and the block LP value equals `34`. -/
theorem blockOptSet_and_blockLPVal_of_b_one {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | 1 ≤ u 0}) :
    blockOptSet n N i = {![1, 0, 1 / 2, 1 / 2, 1 / 2]} ∧ blockLPVal n N i = 34 := by
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg bOneVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num) fun u ⟨huPack, hu0ge⟩ ↦ ?_
  obtain ⟨hunit, hc1, hc2, hc3, hc4⟩ := mem_packingBlockSet_iff.mp huPack
  have u0 := hunit 0; have u1 := hunit 1
  have u2 := hunit 2; have u3 := hunit 3; have u4 := hunit 4
  have hb1 : u 0 = 1 := le_antisymm u0.2 hu0ge
  have hp0 : u 1 = 0 := by linarith
  have hy : (![u 2, u 3, u 4] : Fin 3 → ℝ) ∈ trianglePackSet 1 := by
    rw [mem_trianglePackSet_iff]
    refine ⟨fun r ↦ ?_, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    fin_cases r <;> dsimp <;> assumption
  obtain ⟨_, hyLe, hyEq, _⟩ := triangle_pack (show (1 : ℝ) ∈ Set.Icc 0 2 by norm_num)
  have hy_ub : 4 * u 2 + 8 * u 3 + 8 * u 4 ≤ 10 := by simpa using hyLe _ hy
  rw [packingBlockObj_dotProduct, hb1, hp0]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hyVec := (hyEq _ hy).mp (by dsimp; linarith)
  have h2 : u 2 = 1 / 2 := by have := congr_fun hyVec 0; dsimp at this; linarith
  have h3 : u 3 = 1 / 2 := by have := congr_fun hyVec 1; dsimp at this; linarith
  have h4 : u 4 = 1 / 2 := by have := congr_fun hyVec 2; dsimp at this; linarith
  exact eq_vec5 hb1 hp0 h2 h3 h4

/-- When `y_{i,1}` is fixed to `0` (`u 2 ≤ 0`) with all other variables in block `i` free, the
block LP value equals `packingParam n + 24`, `(1/2, 1, 0, 3/4, 3/4)` is optimal, and every block LP
optimizer satisfies `u 0 = 1/2` and `u 1 = 1`. -/
theorem blockOptSet_and_blockLPVal_of_y1_zero {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | u 2 ≤ 0}) :
    blockLPVal n N i = packingParam n + 24 ∧
      (![1 / 2, 1, 0, 3 / 4, 3 / 4] : Fin 5 → ℝ) ∈ blockOptSet n N i ∧
      ∀ u ∈ blockOptSet n N i, u 0 = 1 / 2 ∧ u 1 = 1 := by
  have hM := fifteen_le_packingParam_of_fin i
  have hBound : ∀ u ∈ {u ∈ packingBlockSet | u 2 ≤ 0},
      packingBlockObj (packingParam n) ⬝ᵥ u ≤ packingParam n + 24 ∧
        (packingBlockObj (packingParam n) ⬝ᵥ u = packingParam n + 24 → u 0 = 1 / 2 ∧ u 1 = 1) := by
    rintro u ⟨huPack, hu2le⟩
    obtain ⟨hunit, hc1, _, _, hc4⟩ := mem_packingBlockSet_iff.mp huPack
    have hy20 : u 2 = 0 := le_antisymm hu2le (hunit 2).1
    obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := packingParam n) (s := 16) (b := u 0)
      (p := u 1) (by norm_num) (by linarith) (hunit 1).2 hc1
    rw [packingBlockObj_dotProduct, hy20]
    exact ⟨by linarith, fun heq ↦ hpEq.mp (by linarith)⟩
  have hStarVal : packingBlockObj (packingParam n) ⬝ᵥ (![1 / 2, 1, 0, 3 / 4, 3 / 4] : Fin 5 → ℝ) =
      packingParam n + 24 := by rw [packingBlockObj_dotProduct]; norm_num; ring
  have hStarOpt : (![1 / 2, 1, 0, 3 / 4, 3 / 4] : Fin 5 → ℝ) ∈ blockOptSet n N i := by
    rw [mem_blockOptSet_iff, hReg]
    exact ⟨y1ZeroVec_mem, fun w hw ↦ (hBound w hw).1.trans hStarVal.symm.le⟩
  have hVal : blockLPVal n N i = packingParam n + 24 :=
    (blockLPVal_eq_of_mem_blockOptSet hStarOpt).trans hStarVal
  refine ⟨hVal, hStarOpt, fun u hu ↦ (hBound u (hReg ▸ (mem_blockOptSet_iff.mp hu).1)).2 ?_⟩
  exact (blockLPVal_eq_of_mem_blockOptSet hu).symm.trans hVal

/-- When `y_{i,1}` is fixed to `1` (`1 ≤ u 2`) with all other variables in block `i` free, the
unique block LP optimizer is `(1/2, 1, 1, 1/2, 1/2)` and the block LP value equals
`packingParam n + 24`. -/
theorem blockOptSet_and_blockLPVal_of_y1_one {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | 1 ≤ u 2}) :
    blockOptSet n N i = {![1 / 2, 1, 1, 1 / 2, 1 / 2]} ∧
      blockLPVal n N i = packingParam n + 24 := by
  have hM := fifteen_le_packingParam_of_fin i
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg y1OneVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u ⟨huPack, hu2ge⟩ ↦ ?_
  obtain ⟨hunit, hc1, hc2, hc3, _⟩ := mem_packingBlockSet_iff.mp huPack
  have hy21 : u 2 = 1 := le_antisymm (hunit 2).2 hu2ge
  obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := packingParam n) (s := 8) (b := u 0)
    (p := u 1) (by norm_num) (by linarith) (hunit 1).2 hc1
  rw [packingBlockObj_dotProduct, hy21]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  obtain ⟨hb, hp⟩ := hpEq.mp (by linarith)
  exact eq_vec5 hb hp hy21 (by linarith) (by linarith)

/-- When `y_{i,2}` is fixed to `0` (`u 3 ≤ 0`) with all other variables in block `i` free, the
unique block LP optimizer is `(1/2, 1, 1/2, 0, 1)` and the block LP value equals
`packingParam n + 22`. -/
theorem blockOptSet_and_blockLPVal_of_y2_zero {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | u 3 ≤ 0}) :
    blockOptSet n N i = {![1 / 2, 1, 1 / 2, 0, 1]} ∧
      blockLPVal n N i = packingParam n + 22 := by
  have hM := fifteen_le_packingParam_of_fin i
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg y2ZeroVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u ⟨huPack, hu3le⟩ ↦ ?_
  obtain ⟨hunit, hc1, _, hc3, _⟩ := mem_packingBlockSet_iff.mp huPack
  have u4 := hunit 4
  have hy30 : u 3 = 0 := le_antisymm hu3le (hunit 3).1
  obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := packingParam n) (s := 20) (b := u 0)
    (p := u 1) (by norm_num) (by linarith) (hunit 1).2 hc1
  rw [packingBlockObj_dotProduct, hy30]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  obtain ⟨hb, hp⟩ := hpEq.mp (by linarith)
  exact eq_vec5 hb hp (by linarith) hy30 (by linarith)

/-- When `y_{i,2}` is fixed to `1` (`1 ≤ u 3`) with all other variables in block `i` free, the
unique block LP optimizer is `(1/2, 1, 1/2, 1, 1/2)` and the block LP value equals
`packingParam n + 26`. -/
theorem blockOptSet_and_blockLPVal_of_y2_one {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | 1 ≤ u 3}) :
    blockOptSet n N i = {![1 / 2, 1, 1 / 2, 1, 1 / 2]} ∧
      blockLPVal n N i = packingParam n + 26 := by
  have hM := fifteen_le_packingParam_of_fin i
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg y2OneVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u ⟨huPack, hu3ge⟩ ↦ ?_
  obtain ⟨hunit, hc1, hc2, _, hc4⟩ := mem_packingBlockSet_iff.mp huPack
  have hy31 : u 3 = 1 := le_antisymm (hunit 3).2 hu3ge
  obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := packingParam n) (s := 12) (b := u 0)
    (p := u 1) (by norm_num) (by linarith) (hunit 1).2 hc1
  rw [packingBlockObj_dotProduct, hy31]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  obtain ⟨hb, hp⟩ := hpEq.mp (by linarith)
  exact eq_vec5 hb hp (by linarith) hy31 (by linarith)

/-- When `y_{i,3}` is fixed to `0` (`u 4 ≤ 0`) with all other variables in block `i` free, the
unique block LP optimizer is `(1/2, 1, 1/2, 1, 0)` and the block LP value equals
`packingParam n + 22`. -/
theorem blockOptSet_and_blockLPVal_of_y3_zero {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | u 4 ≤ 0}) :
    blockOptSet n N i = {![1 / 2, 1, 1 / 2, 1, 0]} ∧
      blockLPVal n N i = packingParam n + 22 := by
  have hM := fifteen_le_packingParam_of_fin i
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg y3ZeroVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u ⟨huPack, hu4le⟩ ↦ ?_
  obtain ⟨hunit, hc1, hc2, _, _⟩ := mem_packingBlockSet_iff.mp huPack
  have u3 := hunit 3
  have hy40 : u 4 = 0 := le_antisymm hu4le (hunit 4).1
  obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := packingParam n) (s := 20) (b := u 0)
    (p := u 1) (by norm_num) (by linarith) (hunit 1).2 hc1
  rw [packingBlockObj_dotProduct, hy40]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  obtain ⟨hb, hp⟩ := hpEq.mp (by linarith)
  exact eq_vec5 hb hp (by linarith) (by linarith) hy40

/-- When `y_{i,3}` is fixed to `1` (`1 ≤ u 4`) with all other variables in block `i` free, the
unique block LP optimizer is `(1/2, 1, 1/2, 1/2, 1)` and the block LP value equals
`packingParam n + 26`. -/
theorem blockOptSet_and_blockLPVal_of_y3_one {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hReg : blockNodeRegion n N i = {u ∈ packingBlockSet | 1 ≤ u 4}) :
    blockOptSet n N i = {![1 / 2, 1, 1 / 2, 1 / 2, 1]} ∧
      blockLPVal n N i = packingParam n + 26 := by
  have hM := fifteen_le_packingParam_of_fin i
  refine blockOptSet_eq_singleton_and_blockLPVal_eq hReg y3OneVec_mem
    (by rw [packingBlockObj_dotProduct]; norm_num; ring) fun u ⟨huPack, hu4ge⟩ ↦ ?_
  obtain ⟨hunit, hc1, _, hc3, hc4⟩ := mem_packingBlockSet_iff.mp huPack
  have hy41 : u 4 = 1 := le_antisymm (hunit 4).2 hu4ge
  obtain ⟨hpLe, hpEq⟩ := profile_max_at_half (M := packingParam n) (s := 12) (b := u 0)
    (p := u 1) (by norm_num) (by linarith) (hunit 1).2 hc1
  rw [packingBlockObj_dotProduct, hy41]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  obtain ⟨hb, hp⟩ := hpEq.mp (by linarith)
  exact eq_vec5 hb hp (by linarith) (by linarith) hy41

private lemma blockNodeRegion_child0_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) (r : Fin 5) :
    blockNodeRegion n (N.child0 (blockVar i r) 0) i = {u ∈ packingBlockSet | u r ≤ 0} := by
  rw [blockNodeRegion_child0_same, blockNodeRegion_eq_packingBlockSet_of_isFreeBlock hfree]; simp

private lemma blockNodeRegion_child1_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) (r : Fin 5) :
    blockNodeRegion n (N.child1 (blockVar i r) 0) i = {u ∈ packingBlockSet | 1 ≤ u r} := by
  rw [blockNodeRegion_child1_same, blockNodeRegion_eq_packingBlockSet_of_isFreeBlock hfree]; simp

theorem blockOptSet_child0_varB_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockOptSet n (N.child0 (varB i) 0) i = {![0, 1, 1, 1, 1]} := by
  rw [← blockVar_zero]
  exact (blockOptSet_and_blockLPVal_of_b_zero (blockNodeRegion_child0_of_isFreeBlock hfree 0)).1

theorem blockLPVal_child0_varB_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child0 (varB i) 0) i = packingParam n + 20 := by
  rw [← blockVar_zero]
  exact (blockOptSet_and_blockLPVal_of_b_zero (blockNodeRegion_child0_of_isFreeBlock hfree 0)).2

theorem blockOptSet_child1_varB_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) :
    blockOptSet n (N.child1 (varB i) 0) i = {![1, 0, 1 / 2, 1 / 2, 1 / 2]} := by
  rw [← blockVar_zero]
  exact (blockOptSet_and_blockLPVal_of_b_one (blockNodeRegion_child1_of_isFreeBlock hfree 0)).1

theorem blockLPVal_child1_varB_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child1 (varB i) 0) i = 34 := by
  rw [← blockVar_zero]
  exact (blockOptSet_and_blockLPVal_of_b_one (blockNodeRegion_child1_of_isFreeBlock hfree 0)).2

theorem blockLPVal_child0_varY1_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child0 (varY1 i) 0) i = packingParam n + 24 := by
  rw [← blockVar_two]
  exact (blockOptSet_and_blockLPVal_of_y1_zero (blockNodeRegion_child0_of_isFreeBlock hfree 2)).1

theorem mem_blockOptSet_child0_varY1_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) :
    (![1 / 2, 1, 0, 3 / 4, 3 / 4] : Fin 5 → ℝ) ∈ blockOptSet n (N.child0 (varY1 i) 0) i := by
  rw [← blockVar_two]
  exact (blockOptSet_and_blockLPVal_of_y1_zero (blockNodeRegion_child0_of_isFreeBlock hfree 2)).2.1

theorem blockOptSet_child0_varY1_zero_one_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) {u : Fin 5 → ℝ}
    (hu : u ∈ blockOptSet n (N.child0 (varY1 i) 0) i) : u 0 = 1 / 2 ∧ u 1 = 1 := by
  rw [← blockVar_two] at hu
  exact (blockOptSet_and_blockLPVal_of_y1_zero
    (blockNodeRegion_child0_of_isFreeBlock hfree 2)).2.2 u hu

theorem blockOptSet_child1_varY1_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) :
    blockOptSet n (N.child1 (varY1 i) 0) i = {![1 / 2, 1, 1, 1 / 2, 1 / 2]} := by
  rw [← blockVar_two]
  exact (blockOptSet_and_blockLPVal_of_y1_one (blockNodeRegion_child1_of_isFreeBlock hfree 2)).1

theorem blockLPVal_child1_varY1_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child1 (varY1 i) 0) i = packingParam n + 24 := by
  rw [← blockVar_two]
  exact (blockOptSet_and_blockLPVal_of_y1_one (blockNodeRegion_child1_of_isFreeBlock hfree 2)).2

theorem blockOptSet_child1_varY1_zero_one_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) {u : Fin 5 → ℝ}
    (hu : u ∈ blockOptSet n (N.child1 (varY1 i) 0) i) : u 0 = 1 / 2 ∧ u 1 = 1 := by
  rw [blockOptSet_child1_varY1_of_isFreeBlock hfree, Set.mem_singleton_iff] at hu; rw [hu]; simp

theorem blockLPVal_child0_varY2_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child0 (varY2 i) 0) i = packingParam n + 22 := by
  rw [← blockVar_three]
  exact (blockOptSet_and_blockLPVal_of_y2_zero (blockNodeRegion_child0_of_isFreeBlock hfree 3)).2

theorem blockLPVal_child1_varY2_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child1 (varY2 i) 0) i = packingParam n + 26 := by
  rw [← blockVar_three]
  exact (blockOptSet_and_blockLPVal_of_y2_one (blockNodeRegion_child1_of_isFreeBlock hfree 3)).2

theorem blockLPVal_child0_varY3_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child0 (varY3 i) 0) i = packingParam n + 22 := by
  rw [← blockVar_four]
  exact (blockOptSet_and_blockLPVal_of_y3_zero (blockNodeRegion_child0_of_isFreeBlock hfree 4)).2

theorem blockLPVal_child1_varY3_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) : blockLPVal n (N.child1 (varY3 i) 0) i = packingParam n + 26 := by
  rw [← blockVar_four]
  exact (blockOptSet_and_blockLPVal_of_y3_one (blockNodeRegion_child1_of_isFreeBlock hfree 4)).2

/-- Complete single-block LP calculation for block `i : Fin n` of $I_n$ ($M = 7n + 8$):
1. When no variables in block `i` are fixed, the unique LP optimum is
   $(1/2, 1, 3/4, 3/4, 3/4)$ with LP value $M + 27$.
2. Fixing $b_i = 0$ yields LP value $M + 20$; fixing $b_i = 1$ yields LP value $34$.
3. Fixing $y_{i,1} = 0$ or $y_{i,1} = 1$ yields LP value $M + 24$ in both cases.
4. Fixing $y_{i,2} = 0$ (or $y_{i,3} = 0$) yields LP value $M + 22$, and fixing $y_{i,2} = 1$ (or
   $y_{i,3} = 1$) yields LP value $M + 26$. -/
theorem block_values {n : ℕ} (i : Fin n) :
    let root : BBNode (5 * n) := BBNode.root
    (blockOptSet n root i = {![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4]} ∧
      blockLPVal n root i = packingParam n + 27) ∧
    (blockLPVal n (root.child0 (varB i) 0) i = packingParam n + 20 ∧
      blockLPVal n (root.child1 (varB i) 0) i = 34) ∧
    (blockLPVal n (root.child0 (varY1 i) 0) i = packingParam n + 24 ∧
      blockLPVal n (root.child1 (varY1 i) 0) i = packingParam n + 24) ∧
    (blockLPVal n (root.child0 (varY2 i) 0) i = packingParam n + 22 ∧
      blockLPVal n (root.child1 (varY2 i) 0) i = packingParam n + 26 ∧
      blockLPVal n (root.child0 (varY3 i) 0) i = packingParam n + 22 ∧
      blockLPVal n (root.child1 (varY3 i) 0) i = packingParam n + 26) := by
  have hfree : IsFreeBlock (BBNode.root : BBNode (5 * n)) i := by
    rw [isFreeBlock_iff, BBNode.root_history]; simp
  exact ⟨⟨blockOptSet_of_isFreeBlock hfree, blockLPVal_of_isFreeBlock hfree⟩,
    ⟨blockLPVal_child0_varB_of_isFreeBlock hfree, blockLPVal_child1_varB_of_isFreeBlock hfree⟩,
    ⟨blockLPVal_child0_varY1_of_isFreeBlock hfree, blockLPVal_child1_varY1_of_isFreeBlock hfree⟩,
    ⟨blockLPVal_child0_varY2_of_isFreeBlock hfree, blockLPVal_child1_varY2_of_isFreeBlock hfree,
      blockLPVal_child0_varY3_of_isFreeBlock hfree, blockLPVal_child1_varY3_of_isFreeBlock hfree⟩⟩

/-- Whenever every LP optimizer of block `i` at a feasible node `N` has `u 0 = 1/2`, `varB i` is a
candidate branching variable and `N` has no integral LP optimum. -/
theorem varB_mem_candidateVars_and_not_hasIntegralLPOpt_of_forall_zero_eq_half {n : ℕ} {α : ℝ}
    (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hHalf : ∀ u ∈ blockOptSet n N i, u 0 = 1 / 2) :
    varB i ∈ N.candidateVars (scaledPackingInstance n α) ∅ ∧
      ¬ N.hasIntegralLPOpt (scaledPackingInstance n α) ∅ := by
  obtain ⟨uOpt, huOpt⟩ :=
    nonempty_blockOptSet ((nonempty_region_scaledPackingInstance_iff.mp hne) i)
  have hnotIntHalf : ¬ IsIntVal (1 / 2 : ℝ) :=
    not_isIntVal_of_mem_Ioo_zero_one ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varB, roleOfVar_varB]
    exact ⟨uOpt, huOpt, by rw [hHalf uOpt huOpt]; exact hnotIntHalf⟩
  · rw [BBNode.hasIntegralLPOpt_def, intVarSet_scaledPackingInstance]
    rintro ⟨x, hxOpt, hxInt⟩
    have hxB : x (varB i) = 1 / 2 := by
      simpa [← blockVar_zero] using
        hHalf _ ((mem_lpOptSet_scaledPackingInstance_iff hα).mp hxOpt i)
    exact hnotIntHalf (hxB ▸ (mem_mixedIntPoints_iff_forall_isIntVal.mp hxInt) (varB i)
      (Set.mem_univ _))

/-- Candidate branching variable membership for the five variables of a free block `i` at a
feasible node `N` on `scaledPackingInstance n α` (`0 < α`). -/
theorem candidateVars_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) :
    varB i ∈ N.candidateVars (scaledPackingInstance n α) ∅ ∧
      varP i ∉ N.candidateVars (scaledPackingInstance n α) ∅ ∧
      varY1 i ∈ N.candidateVars (scaledPackingInstance n α) ∅ ∧
      varY2 i ∈ N.candidateVars (scaledPackingInstance n α) ∅ ∧
      varY3 i ∈ N.candidateVars (scaledPackingInstance n α) ∅ := by
  have hOpt := blockOptSet_of_isFreeBlock hfree
  have hHalf : ¬ IsIntVal (1 / 2 : ℝ) :=
    not_isIntVal_of_mem_Ioo_zero_one ⟨by norm_num, by norm_num⟩
  have h34 : ¬ IsIntVal (3 / 4 : ℝ) :=
    not_isIntVal_of_mem_Ioo_zero_one ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varB, roleOfVar_varB, hOpt]
    exact ⟨_, Set.mem_singleton _, by simpa using hHalf⟩
  · rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varP, roleOfVar_varP, hOpt]
    rintro ⟨u, hu, hni⟩; rw [Set.mem_singleton_iff] at hu; subst hu; exact hni (by simp)
  · rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varY1, roleOfVar_varY1, hOpt]
    exact ⟨_, Set.mem_singleton _, by simpa using h34⟩
  · rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varY2, roleOfVar_varY2, hOpt]
    exact ⟨_, Set.mem_singleton _, by simpa using h34⟩
  · rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varY3, roleOfVar_varY3, hOpt]
    exact ⟨_, Set.mem_singleton _, by simpa using h34⟩

theorem varB_mem_candidateVars_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) : varB i ∈ N.candidateVars (scaledPackingInstance n α) ∅ :=
  (candidateVars_of_isFreeBlock hα hne hfree).1

theorem varP_notMem_candidateVars_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) : varP i ∉ N.candidateVars (scaledPackingInstance n α) ∅ :=
  (candidateVars_of_isFreeBlock hα hne hfree).2.1

theorem varY1_mem_candidateVars_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) : varY1 i ∈ N.candidateVars (scaledPackingInstance n α) ∅ :=
  (candidateVars_of_isFreeBlock hα hne hfree).2.2.1

theorem varY2_mem_candidateVars_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) : varY2 i ∈ N.candidateVars (scaledPackingInstance n α) ∅ :=
  (candidateVars_of_isFreeBlock hα hne hfree).2.2.2.1

theorem varY3_mem_candidateVars_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) : varY3 i ∈ N.candidateVars (scaledPackingInstance n α) ∅ :=
  (candidateVars_of_isFreeBlock hα hne hfree).2.2.2.2

theorem not_hasIntegralLPOpt_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) : ¬ N.hasIntegralLPOpt (scaledPackingInstance n α) ∅ := by
  refine (varB_mem_candidateVars_and_not_hasIntegralLPOpt_of_forall_zero_eq_half hα hne (i := i)
    fun u hu ↦ ?_).2
  rw [blockOptSet_of_isFreeBlock hfree, Set.mem_singleton_iff] at hu; rw [hu]; simp

/-- Exact left and right LP bound improvements on `varB i`, `varY1 i`, `varY2 i`, `varY3 i` for a
free block `i` at a feasible node `N` on `scaledPackingInstance n α` (`0 < α`). -/
theorem lpImprovements_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) :
    (N.lpImprovement0 (scaledPackingInstance n α) ∅ (varB i) = ((α * 7 : ℝ) : EReal) ∧
      N.lpImprovement1 (scaledPackingInstance n α) ∅ (varB i) =
        ((α * (packingParam n - 7) : ℝ) : EReal)) ∧
    (N.lpImprovement0 (scaledPackingInstance n α) ∅ (varY1 i) = ((α * 3 : ℝ) : EReal) ∧
      N.lpImprovement1 (scaledPackingInstance n α) ∅ (varY1 i) = ((α * 3 : ℝ) : EReal)) ∧
    (N.lpImprovement0 (scaledPackingInstance n α) ∅ (varY2 i) = ((α * 5 : ℝ) : EReal) ∧
      N.lpImprovement1 (scaledPackingInstance n α) ∅ (varY2 i) = ((α * 1 : ℝ) : EReal)) ∧
    (N.lpImprovement0 (scaledPackingInstance n α) ∅ (varY3 i) = ((α * 5 : ℝ) : EReal) ∧
      N.lpImprovement1 (scaledPackingInstance n α) ∅ (varY3 i) = ((α * 1 : ℝ) : EReal)) := by
  obtain ⟨hB, _, hY1, hY2, hY3⟩ := candidateVars_of_isFreeBlock hα hne hfree
  obtain ⟨hcB0, hcB1⟩ := both_children_nonempty_of_isFreeBlock hα hne hB
    (by simpa [blockOfVar_varB] using hfree)
  obtain ⟨hcY10, hcY11⟩ := both_children_nonempty_of_isFreeBlock hα hne hY1
    (by simpa [blockOfVar_varY1] using hfree)
  obtain ⟨hcY20, hcY21⟩ := both_children_nonempty_of_isFreeBlock hα hne hY2
    (by simpa [blockOfVar_varY2] using hfree)
  obtain ⟨hcY30, hcY31⟩ := both_children_nonempty_of_isFreeBlock hα hne hY3
    (by simpa [blockOfVar_varY3] using hfree)
  have hv := blockLPVal_of_isFreeBlock hfree
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lpImprovement0_scaledPackingInstance_eq hα.le hne hcB0, blockOfVar_varB, hv,
      blockLPVal_child0_varB_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement1_scaledPackingInstance_eq hα.le hne hcB1, blockOfVar_varB, hv,
      blockLPVal_child1_varB_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement0_scaledPackingInstance_eq hα.le hne hcY10, blockOfVar_varY1, hv,
      blockLPVal_child0_varY1_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement1_scaledPackingInstance_eq hα.le hne hcY11, blockOfVar_varY1, hv,
      blockLPVal_child1_varY1_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement0_scaledPackingInstance_eq hα.le hne hcY20, blockOfVar_varY2, hv,
      blockLPVal_child0_varY2_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement1_scaledPackingInstance_eq hα.le hne hcY21, blockOfVar_varY2, hv,
      blockLPVal_child1_varY2_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement0_scaledPackingInstance_eq hα.le hne hcY30, blockOfVar_varY3, hv,
      blockLPVal_child0_varY3_of_isFreeBlock hfree]; congr 1; ring
  · rw [lpImprovement1_scaledPackingInstance_eq hα.le hne hcY31, blockOfVar_varY3, hv,
      blockLPVal_child1_varY3_of_isFreeBlock hfree]; congr 1; ring

/-- Exact strong branching scores on `scaledPackingInstance n α` (`0 < α`) for the four fractional
variables of a free block `i` at a feasible node `N`. -/
theorem scoreSB_scaledPackingInstance_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α) (ηSB : ℝ)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) :
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varB i) =
      ((max (α * 7) ηSB * max (α * (packingParam n - 7)) ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varY1 i) =
      ((max (α * 3) ηSB * max (α * 3) ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varY2 i) =
      ((max (α * 5) ηSB * max (α * 1) ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varY3 i) =
      ((max (α * 5) ηSB * max (α * 1) ηSB : ℝ) : EReal) := by
  obtain ⟨⟨hB0, hB1⟩, ⟨hY10, hY11⟩, ⟨hY20, hY21⟩, ⟨hY30, hY31⟩⟩ :=
    lpImprovements_of_isFreeBlock hα hne hfree
  exact ⟨by rw [scoreSB_def, hB0, hB1, ereal_coe_max, ereal_coe_max, ← EReal.coe_mul],
    by rw [scoreSB_def, hY10, hY11, ereal_coe_max, ← EReal.coe_mul],
    by rw [scoreSB_def, hY20, hY21, ereal_coe_max, ereal_coe_max, ← EReal.coe_mul],
    by rw [scoreSB_def, hY30, hY31, ereal_coe_max, ereal_coe_max, ← EReal.coe_mul]⟩

/-- On `scaledPackingInstance n α` (`0 < α`, `0 < ηSB`), `varB i` achieves at least as high a
strong branching score as `varY1 i`, `varY2 i`, and `varY3 i` in any free block `i`. -/
theorem scoreSB_scaledPackingInstance_le_varB_of_isFreeBlock {n : ℕ} {α ηSB : ℝ} (hα : 0 < α)
    (hη : 0 < ηSB) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) :
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varY1 i) ≤
      scoreSB ηSB (scaledPackingInstance n α) ∅ N (varB i) ∧
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varY2 i) ≤
      scoreSB ηSB (scaledPackingInstance n α) ∅ N (varB i) ∧
    scoreSB ηSB (scaledPackingInstance n α) ∅ N (varY3 i) ≤
      scoreSB ηSB (scaledPackingInstance n α) ∅ N (varB i) := by
  have hM := fifteen_le_packingParam_of_fin i
  obtain ⟨hB, hY1, hY2, hY3⟩ := scoreSB_scaledPackingInstance_of_isFreeBlock hα ηSB hne hfree
  rw [hB, hY1, hY2, hY3]
  have hpos3 : 0 ≤ max (α * 3) ηSB := hη.le.trans (le_max_right _ _)
  have hpos1 : 0 ≤ max (α * 1) ηSB := hη.le.trans (le_max_right _ _)
  have hpos7 : 0 ≤ max (α * 7) ηSB := hη.le.trans (le_max_right _ _)
  have h37 : max (α * 3) ηSB ≤ max (α * 7) ηSB := max_le_max_right ηSB (by nlinarith)
  have h3M : max (α * 3) ηSB ≤ max (α * (packingParam n - 7)) ηSB :=
    max_le_max_right ηSB (by nlinarith)
  have h57 : max (α * 5) ηSB ≤ max (α * 7) ηSB := max_le_max_right ηSB (by nlinarith)
  have h1M : max (α * 1) ηSB ≤ max (α * (packingParam n - 7)) ηSB :=
    max_le_max_right ηSB (by nlinarith)
  exact ⟨EReal.coe_le_coe_iff.mpr (mul_le_mul h37 h3M hpos3 hpos7),
    EReal.coe_le_coe_iff.mpr (mul_le_mul h57 h1M hpos1 hpos7),
    EReal.coe_le_coe_iff.mpr (mul_le_mul h57 h1M hpos1 hpos7)⟩

/-- Exact strong branching scores and dominance of `varB i` on `packingInstance n` (`α = 1`) for a
free block `i` at a feasible node `N`. -/
theorem scoreSB_packingInstance_of_isFreeBlock {n : ℕ} {ηSB : ℝ} (hη : 0 < ηSB)
    {N : BBNode (5 * n)} (hne : (N.region (packingInstance n) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) :
    scoreSB ηSB (packingInstance n) ∅ N (varB i) =
      ((max 7 ηSB * max (packingParam n - 7) ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (packingInstance n) ∅ N (varY1 i) =
      ((max 3 ηSB * max 3 ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (packingInstance n) ∅ N (varY2 i) =
      ((max 5 ηSB * max 1 ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (packingInstance n) ∅ N (varY3 i) =
      ((max 5 ηSB * max 1 ηSB : ℝ) : EReal) ∧
    scoreSB ηSB (packingInstance n) ∅ N (varY1 i) ≤
      scoreSB ηSB (packingInstance n) ∅ N (varB i) ∧
    scoreSB ηSB (packingInstance n) ∅ N (varY2 i) ≤
      scoreSB ηSB (packingInstance n) ∅ N (varB i) ∧
    scoreSB ηSB (packingInstance n) ∅ N (varY3 i) ≤
      scoreSB ηSB (packingInstance n) ∅ N (varB i) := by
  rw [packingInstance_def] at hne ⊢
  obtain ⟨hB, hY1, hY2, hY3⟩ :=
    scoreSB_scaledPackingInstance_of_isFreeBlock zero_lt_one ηSB hne hfree
  obtain ⟨hle1, hle2, hle3⟩ :=
    scoreSB_scaledPackingInstance_le_varB_of_isFreeBlock zero_lt_one hη hne hfree
  simp only [one_mul] at hB hY1 hY2 hY3
  exact ⟨hB, hY1, hY2, hY3, hle1, hle2, hle3⟩

/-! ### 2. Reachable-Node $p_i$-Integrality and Universal Child Feasibility -/

private lemma mem_blockStepConstraint_eq_of_var_ne {n : ℕ} {i : Fin n}
    {step : Fin (5 * n) × Bool × ℤ} {u v : Fin 5 → ℝ} (hu : u ∈ blockStepConstraint i step)
    (hEqRole : blockOfVar step.1 = i → v (roleOfVar step.1) = u (roleOfVar step.1)) :
    v ∈ blockStepConstraint i step := by
  rcases step with ⟨j, _ | _, k⟩
  · by_cases hji : blockOfVar j = i
    · change u ∈ (if blockOfVar j = i then _ else Set.univ) at hu; rw [ite_eq_left hji] at hu
      change v ∈ (if blockOfVar j = i then _ else Set.univ)
      rw [ite_eq_left hji, Set.mem_ofPred_eq, hEqRole hji]; exact hu
    · change v ∈ (if blockOfVar j = i then _ else Set.univ); rw [ite_eq_right hji]; trivial
  · by_cases hji : blockOfVar j = i
    · change u ∈ (if blockOfVar j = i then _ else Set.univ) at hu; rw [ite_eq_left hji] at hu
      change v ∈ (if blockOfVar j = i then _ else Set.univ)
      rw [ite_eq_left hji, Set.mem_ofPred_eq, hEqRole hji]; exact hu
    · change v ∈ (if blockOfVar j = i then _ else Set.univ); rw [ite_eq_right hji]; trivial

/-- At any B&B node `N` whose branching thresholds are `0` and whose history never branches on
`varP i`, every block LP optimizer `u ∈ blockOptSet n N i` assigns an integer value (`0` or `1`)
to `p_i = u 1`. -/
theorem isIntVal_blockOptSet_one_of_no_varP_step {n : ℕ} {N : BBNode (5 * n)}
    (hZero : ∀ step ∈ N.history, step.2.2 = 0) {i : Fin n}
    (hNoP : ∀ step ∈ N.history, step.1 ≠ varP i) {u : Fin 5 → ℝ}
    (hu : u ∈ blockOptSet n N i) :
    IsIntVal (u 1) := by
  obtain ⟨huReg, huMax⟩ := mem_blockOptSet_iff.mp hu
  obtain ⟨huPack, huHist⟩ := mem_blockNodeRegion_iff.mp huReg
  obtain ⟨hunit, hc1, hc2, hc3, hc4⟩ := mem_packingBlockSet_iff.mp huPack
  have u0 := hunit 0; have u1 := hunit 1
  have u2 := hunit 2; have u3 := hunit 3; have u4 := hunit 4
  have hM := fifteen_le_packingParam_of_fin i
  have hMpos : 0 < packingParam n := packingParam_pos n
  let pStar : ℝ := min 1 (2 - 2 * u 0)
  let u₁ : Fin 5 → ℝ := ![u 0, pStar, u 2, u 3, u 4]
  have hpStar0 : 0 ≤ pStar := le_min (by norm_num) (by linarith)
  have hpStar1 : pStar ≤ 1 := min_le_left _ _
  have hpStar2 : pStar ≤ 2 - 2 * u 0 := min_le_right _ _
  have hu₁Reg : u₁ ∈ blockNodeRegion n N i := by
    rw [mem_blockNodeRegion_iff]
    refine ⟨vec5_mem_packingBlockSet u0 ⟨hpStar0, hpStar1⟩ u2 u3 u4 (by linarith) hc2 hc3 hc4,
      fun step hstep ↦ mem_blockStepConstraint_eq_of_var_ne (huHist step hstep) fun hji ↦ ?_⟩
    rcases fin5_cases (roleOfVar step.1) with hr | hr | hr | hr | hr
    · rw [hr]; rfl
    · exfalso
      have hEqP : step.1 = varP i := by
        rw [← blockVar_blockOfVar_roleOfVar step.1, hji, hr, blockVar_one]
      exact hNoP step hstep hEqP
    · rw [hr]; rfl
    · rw [hr]; rfl
    · rw [hr]; rfl
  have hu₁Le := huMax u₁ hu₁Reg
  rw [packingBlockObj_dotProduct, packingBlockObj_dotProduct] at hu₁Le
  dsimp [u₁] at hu₁Le
  have hpEq : u 1 = min 1 (2 - 2 * u 0) :=
    le_antisymm (le_min u1.2 (by linarith)) (by nlinarith)
  by_contra hNotInt
  have hu1_pos : 0 < u 1 := lt_of_le_of_ne u1.1 fun h0 ↦ hNotInt (h0.symm ▸ isIntVal_zero)
  have hu1_lt1 : u 1 < 1 := lt_of_le_of_ne u1.2 fun h1 ↦ hNotInt (h1 ▸ isIntVal_one)
  have h2b_lt1 : 2 - 2 * u 0 < 1 := by
    by_contra hge; push Not at hge
    have : u 1 = 1 := hpEq.trans (min_eq_left hge); linarith
  have hu0_gt_half : 1 / 2 < u 0 := by linarith
  have hu1_eq : u 1 = 2 - 2 * u 0 := hpEq.trans (min_eq_right h2b_lt1.le)
  have hu0_lt1 : u 0 < 1 := by linarith
  have hNoB : ∀ step ∈ N.history, step.1 ≠ varB i := by
    intro step hstep hEqB
    have hk0 : step.2.2 = 0 := hZero step hstep
    have hs := huHist step hstep
    rcases step with ⟨j, _ | _, k⟩
    · dsimp only at hEqB hk0; subst hEqB hk0
      change u ∈ (if blockOfVar (varB i) = i then _ else Set.univ) at hs
      rw [ite_eq_left (blockOfVar_varB i), Set.mem_ofPred_eq, roleOfVar_varB, Int.cast_zero] at hs
      linarith
    · dsimp only at hEqB hk0; subst hEqB hk0
      change u ∈ (if blockOfVar (varB i) = i then _ else Set.univ) at hs
      rw [ite_eq_left (blockOfVar_varB i), Set.mem_ofPred_eq, roleOfVar_varB, Int.cast_zero,
        zero_add] at hs
      linarith
  let u' : Fin 5 → ℝ := ![1 / 2, 1, u 2, u 3, u 4]
  have hu'Reg : u' ∈ blockNodeRegion n N i := by
    rw [mem_blockNodeRegion_iff]
    refine ⟨vec5_mem_packingBlockSet ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      u2 u3 u4 (by norm_num) (by linarith) (by linarith) (by linarith),
      fun step hstep ↦ mem_blockStepConstraint_eq_of_var_ne (huHist step hstep) fun hji ↦ ?_⟩
    rcases fin5_cases (roleOfVar step.1) with hr | hr | hr | hr | hr
    · exfalso
      have hEqB : step.1 = varB i := by
        rw [← blockVar_blockOfVar_roleOfVar step.1, hji, hr, blockVar_zero]
      exact hNoB step hstep hEqB
    · exfalso
      have hEqP : step.1 = varP i := by
        rw [← blockVar_blockOfVar_roleOfVar step.1, hji, hr, blockVar_one]
      exact hNoP step hstep hEqP
    · rw [hr]; rfl
    · rw [hr]; rfl
    · rw [hr]; rfl
  have hu'Le := huMax u' hu'Reg
  rw [packingBlockObj_dotProduct, packingBlockObj_dotProduct] at hu'Le
  dsimp [u'] at hu'Le
  nlinarith

/-- Whenever `0 < α`, `N` is LP-feasible on `scaledPackingInstance n α`, all split thresholds in
`N.history` equal `0`, and `varP i` never appears in `N.history`, `varP i` is not a candidate
branching variable at `N`. -/
theorem varP_notMem_candidateVars_of_no_varP_step {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    (hZero : ∀ step ∈ N.history, step.2.2 = 0) {i : Fin n}
    (hNoP : ∀ step ∈ N.history, step.1 ≠ varP i) :
    varP i ∉ N.candidateVars (scaledPackingInstance n α) ∅ := by
  rw [mem_candidateVars_scaledPackingInstance_iff hα hne, blockOfVar_varP, roleOfVar_varP]
  rintro ⟨u, hu, hni⟩
  exact hni (isIntVal_blockOptSet_one_of_no_varP_step hZero hNoP hu)

/-- **Universal Reachable-Node Feasibility & Child Feasibility on $\widetilde I_n(\alpha)$.**
Under *any* branching policy `π`, every explored node
`M ∈ bbTreeNodes π (scaledPackingInstance n α) ∅` (`0 < α`) is LP-feasible, splits exclusively at
`0`, never branches on any `varP i`, and has both children `M.child0 j 0` and `M.child1 j 0`
LP-feasible for every `j ∈ M.candidateVars`. -/
theorem explored_scaledPackingInstance_children_nonempty {n : ℕ} {π : BranchingPolicy (5 * n)}
    {α : ℝ} (hα : 0 < α) {M : BBNode (5 * n)}
    (hM : M ∈ bbTreeNodes π (scaledPackingInstance n α) ∅) :
    (M.region (scaledPackingInstance n α) ∅).Nonempty ∧
      (∀ step ∈ M.history, step.2.2 = 0 ∧ ∀ i : Fin n, step.1 ≠ varP i) ∧
      ∀ j ∈ M.candidateVars (scaledPackingInstance n α) ∅,
        ((M.child0 j 0).region (scaledPackingInstance n α) ∅).Nonempty ∧
          ((M.child1 j 0).region (scaledPackingInstance n α) ∅).Nonempty := by
  have hBdd : Bornology.IsBounded ((scaledPackingInstance n α).cutRegion ∅) :=
    (isBinaryMILP_scaledPackingInstance n α).isBounded_cutRegion ∅
  have hValid : ∀ cut ∈ (∅ : Finset (LinearCut (5 * n))),
      cut.IsValidFor (scaledPackingInstance n α) := by simp
  have hChOf : ∀ N : BBNode (5 * n),
      (N.region (scaledPackingInstance n α) ∅).Nonempty →
      (∀ step ∈ N.history, step.2.2 = 0 ∧ ∀ i : Fin n, step.1 ≠ varP i) →
      ∀ j ∈ N.candidateVars (scaledPackingInstance n α) ∅,
        ((N.child0 j 0).region (scaledPackingInstance n α) ∅).Nonempty ∧
          ((N.child1 j 0).region (scaledPackingInstance n α) ∅).Nonempty :=
    fun N hneN hHistN j hj ↦ both_children_nonempty_scaledPackingInstance hα hneN hj
      fun _ _ _ hmem ↦ (hHistN _ hmem).2 (blockOfVar j) rfl
  let Motive : BBNode (5 * n) → Prop := fun N ↦
    (N.region (scaledPackingInstance n α) ∅).Nonempty ∧
      ∀ step ∈ N.history, step.2.2 = 0 ∧ ∀ i : Fin n, step.1 ≠ varP i
  have hBase : Motive M := by
    refine bbTreeNodes_induct (Motive := Motive) hBdd hValid ?_ ?_ hM
    · refine ⟨?_, by simp [BBNode.root_history]⟩
      rw [BBNode.region_root, MILPInstance.cutRegion_empty]
      exact ⟨0, (isBinaryPackingInstance_scaledPackingInstance n hα.le).zero_mem_lpRegion⟩
    · intro P _ hMP hneP hNotIntP
      let hCand := P.nonempty_candidateVars hBdd hneP hNotIntP
      let j := selectBranchVar π (scaledPackingInstance n α) ∅ P hCand
      have hj := selectBranchVar_mem_candidateVars π (scaledPackingInstance n α) ∅ P hCand
      have hk := splitBound_scaledPackingInstance α P j
      have hjNeP : ∀ i : Fin n, j ≠ varP i := fun i hEq ↦
        varP_notMem_candidateVars_of_no_varP_step hα hMP.1 (fun s hs ↦ (hMP.2 s hs).1)
          (fun s hs ↦ (hMP.2 s hs).2 i) (hEq ▸ hj)
      obtain ⟨hc0, hc1⟩ := hChOf P hMP.1 hMP.2 j hj
      refine ⟨fun _ ↦ ⟨hk ▸ hc0, fun step hstep ↦ ?_⟩, fun _ ↦ ⟨hk ▸ hc1, fun step hstep ↦ ?_⟩⟩
      · rw [hk, BBNode.child0_history, List.mem_append, List.mem_singleton] at hstep
        exact hstep.elim (hMP.2 step) fun hEq ↦ hEq ▸ ⟨rfl, hjNeP⟩
      · rw [hk, BBNode.child1_history, List.mem_append, List.mem_singleton] at hstep
        exact hstep.elim (hMP.2 step) fun hEq ↦ hEq ▸ ⟨rfl, hjNeP⟩
  exact ⟨hBase.1, hBase.2, hChOf M hBase.1 hBase.2⟩

/-- Whenever `α * (packingParam n + 27) ≤ ηSB` and `0 < α`, `scoreSB` equals `ηSB ^ 2` for every
explored node `M ∈ bbTreeNodes π (scaledPackingInstance n α) ∅` and candidate `j`. -/
theorem scoreSB_eq_sq_of_mem_bbTreeNodes {n : ℕ} {π : BranchingPolicy (5 * n)} {α ηSB : ℝ}
    (hα : 0 < α) {M : BBNode (5 * n)} (hM : M ∈ bbTreeNodes π (scaledPackingInstance n α) ∅)
    {j : Fin (5 * n)} (hj : j ∈ M.candidateVars (scaledPackingInstance n α) ∅)
    (hScale : α * (packingParam n + 27) ≤ ηSB) :
    scoreSB ηSB (scaledPackingInstance n α) ∅ M j = ((ηSB ^ 2 : ℝ) : EReal) := by
  obtain ⟨hneM, _, hCh⟩ := explored_scaledPackingInstance_children_nonempty hα hM
  obtain ⟨hc0, hc1⟩ := hCh j hj
  have hvUpp := blockLPVal_le_packingParam_add_twenty_seven M (blockOfVar j)
    ((nonempty_region_scaledPackingInstance_iff.mp hneM) (blockOfVar j))
  have hv0 := blockLPVal_nonneg ((nonempty_region_scaledPackingInstance_iff.mp hc0) (blockOfVar j))
  have hv1 := blockLPVal_nonneg ((nonempty_region_scaledPackingInstance_iff.mp hc1) (blockOfVar j))
  have hle0 : α * (blockLPVal n M (blockOfVar j) -
      blockLPVal n (M.child0 j 0) (blockOfVar j)) ≤ ηSB :=
    (mul_le_mul_of_nonneg_left (by linarith) hα.le).trans hScale
  have hle1 : α * (blockLPVal n M (blockOfVar j) -
      blockLPVal n (M.child1 j 0) (blockOfVar j)) ≤ ηSB :=
    (mul_le_mul_of_nonneg_left (by linarith) hα.le).trans hScale
  rw [scoreSB_def, lpImprovement0_scaledPackingInstance_eq hα.le hneM hc0,
    lpImprovement1_scaledPackingInstance_eq hα.le hneM hc1, ereal_coe_max, ereal_coe_max,
    ← EReal.coe_mul, max_eq_right hle0, max_eq_right hle1, sq]

/-! ### 3. Mixed-Integer Optimum and Strong Branching Tree Size on $I_n$ -/

private def optMIPVec (n : ℕ) : Fin (5 * n) → ℝ :=
  assembleBlocks fun _ ↦ ![0, 1, 1, 1, 1]

private lemma optMIPVec_mem_mipRegion (n : ℕ) (α : ℝ) :
    optMIPVec n ∈ (scaledPackingInstance n α).mipRegion := by
  rw [(isBinaryMILP_scaledPackingInstance n α).mem_mipRegion_iff_isBinaryVec,
    mem_lpRegion_scaledPackingInstance_iff, Optimization.isBinaryVec_iff]
  refine ⟨fun _ ↦ by simpa [optMIPVec] using bZeroVec_mem.1, fun j ↦ ?_⟩
  change (![0, 1, 1, 1, 1] : Fin 5 → ℝ) (roleOfVar j) = 0 ∨
    (![0, 1, 1, 1, 1] : Fin 5 → ℝ) (roleOfVar j) = 1
  rcases fin5_cases (roleOfVar j) with h | h | h | h | h <;> simp [h]

/-- For every `n : ℕ` and `0 ≤ α`, the mixed-integer optimal value of `scaledPackingInstance n α`
equals `α * (n * (packingParam n + 20))`. -/
theorem mipOptVal_scaledPackingInstance (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (scaledPackingInstance n α).mipOptVal = α * ((n : ℝ) * (packingParam n + 20)) := by
  refine MILPInstance.mipOptVal_eq_of_mem_of_forall_le (optMIPVec_mem_mipRegion n α)
    (fun x hx ↦ ?_) ?_
  · obtain ⟨hxLP, hxBin⟩ :=
      (isBinaryMILP_scaledPackingInstance n α).mem_mipRegion_iff_isBinaryVec.mp hx
    rw [scaledPackingInstance_obj_eq]
    refine mul_le_mul_of_nonneg_left ?_ hα
    have hblkLe : ∀ i : Fin n,
        packingBlockObj (packingParam n) ⬝ᵥ blockSlice x i ≤ packingParam n + 20 := by
      intro i
      have hM := fifteen_le_packingParam_of_fin i
      obtain ⟨hunit, hc1, hc2, hc3, hc4⟩ :=
        mem_packingBlockSet_iff.mp ((mem_lpRegion_scaledPackingInstance_iff.mp hxLP) i)
      have u1 := hunit 1; have u2 := hunit 2; have u3 := hunit 3; have u4 := hunit 4
      have hBinSlice : ∀ r : Fin 5, blockSlice x i r = 0 ∨ blockSlice x i r = 1 :=
        fun r ↦ hxBin (blockVar i r)
      rw [packingBlockObj_dotProduct]
      rcases hBinSlice 0 with hb0 | hb1
      · have hMp : packingParam n * blockSlice x i 1 ≤ packingParam n := by nlinarith
        linarith
      · have hp0 : blockSlice x i 1 = 0 := by linarith
        have hMp0 : packingParam n * blockSlice x i 1 = 0 := by rw [hp0, mul_zero]
        rcases hBinSlice 2 with h2 | h2 <;> rcases hBinSlice 3 with h3 | h3 <;>
          rcases hBinSlice 4 with h4 | h4 <;> linarith
    calc
      ∑ i : Fin n, packingBlockObj (packingParam n) ⬝ᵥ blockSlice x i ≤
          ∑ _i : Fin n, (packingParam n + 20) := Finset.sum_le_sum fun i _ ↦ hblkLe i
      _ = (n : ℝ) * (packingParam n + 20) := by simp; ring
  · rw [scaledPackingInstance_obj_eq]
    congr 1
    have hEach : ∀ i : Fin n,
        packingBlockObj (packingParam n) ⬝ᵥ blockSlice (optMIPVec n) i = packingParam n + 20 := by
      intro i; simp only [optMIPVec, blockSlice_assembleBlocks, packingBlockObj_dotProduct]
      norm_num; ring
    simp [hEach]; ring

/-- For every `n : ℕ`, the mixed-integer optimal value of `packingInstance n` equals
`n * (packingParam n + 20)`. -/
theorem mipOptVal_packingInstance (n : ℕ) :
    (packingInstance n).mipOptVal = (n : ℝ) * (packingParam n + 20) := by
  rw [packingInstance_def, mipOptVal_scaledPackingInstance n zero_le_one, one_mul]

private lemma sum_fin_ite_lt {n d : ℕ} (hd : d ≤ n) (A B : ℝ) :
    (∑ i : Fin n, if i.val < d then A else B) = (d : ℝ) * A + ((n : ℝ) - (d : ℝ)) * B := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : d < n := Nat.lt_of_succ_le hd
    let dFin : Fin n := ⟨d, hlt⟩
    have hPoint : ∀ i : Fin n, (if i.val < d + 1 then A else B) =
        (if i.val < d then A else B) + if i = dFin then A - B else 0 := by
      intro i
      by_cases h1 : i.val < d
      · have hne : i ≠ dFin := fun hEq ↦ by rw [hEq] at h1; exact lt_irrefl d h1
        simp [h1, Nat.lt_succ_of_lt h1, hne]
      · by_cases hEq : i = dFin
        · subst hEq; simp [dFin]
        · have hneVal : i.val ≠ d := fun hv ↦ hEq (Fin.ext hv)
          have hnot2 : ¬ i.val < d + 1 := by omega
          simp [h1, hnot2, hEq]
    simp_rw [hPoint]
    rw [Finset.sum_add_distrib, ih hlt.le, Finset.sum_ite_eq' Finset.univ dFin]
    simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring

/-- Spine node sequence $N_t$ ($b_1 = \dots = b_t = 0$, all other variables unfixed) traversed by
best-bound strong branching on $I_n$ and $\widetilde I_n(\alpha)$. -/
def sbSpineNode (n : ℕ) : ℕ → BBNode (5 * n) :=
  diveSpine (fun t : Fin n ↦ varB t) (fun _ ↦ false)

lemma sbSpineNode_def (n : ℕ) :
    sbSpineNode n = diveSpine (fun t : Fin n ↦ varB t) (fun _ ↦ false) := rfl

@[simp]
lemma sbSpineNode_zero (n : ℕ) : sbSpineNode n 0 = BBNode.root := rfl

lemma sbSpineNode_succ_of_lt {n t : ℕ} (ht : t < n) :
    sbSpineNode n (t + 1) = (sbSpineNode n t).child0 (varB ⟨t, ht⟩) 0 := by
  rw [sbSpineNode_def, diveSpine_succ_of_lt _ _ ht, ← BBNode.child0_def]

@[simp]
lemma depth_sbSpineNode {n t : ℕ} (ht : t ≤ n) :
    (sbSpineNode n t).depth = t :=
  depth_diveSpine (fun s : Fin n ↦ varB s) (fun _ ↦ false) ht

theorem sbSpineNode_injective (n : ℕ) :
    Function.Injective (fun t : Fin n ↦ sbSpineNode n t.val) := by
  intro t₁ t₂ hEq; ext
  have hd := congr_arg BBNode.depth hEq; dsimp only at hd
  rwa [depth_sbSpineNode t₁.isLt.le, depth_sbSpineNode t₂.isLt.le] at hd

private lemma blockState_sbSpineNode {n t : ℕ} (ht : t ≤ n) (i : Fin n) :
    if i.val < t then blockNodeRegion n (sbSpineNode n t) i = {u ∈ packingBlockSet | u 0 ≤ 0}
    else IsFreeBlock (sbSpineNode n t) i := by
  induction t with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, sbSpineNode_zero, isFreeBlock_iff,
      BBNode.root_history]; simp
  | succ t ih =>
    have hlt : t < n := Nat.lt_of_succ_le ht
    have iht := ih hlt.le
    rw [sbSpineNode_succ_of_lt hlt]
    by_cases hi1 : i.val < t
    · rw [ite_eq_left hi1] at iht
      rw [ite_eq_left (Nat.lt_succ_of_lt hi1), BBNode.child0_def,
        blockNodeRegion_child_eq_of_ne _ false 0 (by
          rw [blockOfVar_varB]; intro hEq; rw [← hEq] at hi1; exact lt_irrefl t hi1)]
      exact iht
    · rw [ite_eq_right hi1] at iht
      by_cases hEq : i.val = t
      · have hi2 : i.val < t + 1 := by omega
        have hFinEq : (⟨t, hlt⟩ : Fin n) = i := Fin.ext hEq.symm
        rw [ite_eq_left hi2, hFinEq, ← blockVar_zero]
        exact blockNodeRegion_child0_of_isFreeBlock iht 0
      · have hi2 : ¬ i.val < t + 1 := by omega
        rw [ite_eq_right hi2, isFreeBlock_iff]
        intro step hstep
        rw [BBNode.child0_history, List.mem_append, List.mem_singleton] at hstep
        rcases hstep with hsOld | rfl
        · exact isFreeBlock_iff.mp iht step hsOld
        · rw [blockOfVar_varB]; exact fun hF ↦ hEq (congr_arg Fin.val hF).symm

theorem blockNodeRegion_sbSpineNode_of_lt {n t : ℕ} (ht : t ≤ n) {i : Fin n} (hi : i.val < t) :
    blockNodeRegion n (sbSpineNode n t) i = {u ∈ packingBlockSet | u 0 ≤ 0} := by
  have h := blockState_sbSpineNode ht i; rwa [ite_eq_left hi] at h

theorem isFreeBlock_sbSpineNode_of_not_lt {n t : ℕ} (ht : t ≤ n) {i : Fin n} (hi : ¬ i.val < t) :
    IsFreeBlock (sbSpineNode n t) i := by
  have h := blockState_sbSpineNode ht i; rwa [ite_eq_right hi] at h

@[simp]
theorem card_fixedVars_sbSpineNode {n t : ℕ} (ht : t ≤ n) :
    (sbSpineNode n t).fixedVars.card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t < n := Nat.lt_of_succ_le ht
    have hfree := isFreeBlock_sbSpineNode_of_not_lt hlt.le (i := ⟨t, hlt⟩) (lt_irrefl t)
    have hnotMem : varB ⟨t, hlt⟩ ∉ (sbSpineNode n t).fixedVars := by
      rw [BBNode.mem_fixedVars_iff]
      rintro ⟨_, _, hmem⟩; exact isFreeBlock_iff.mp hfree _ hmem (blockOfVar_varB _)
    rw [sbSpineNode_succ_of_lt hlt, BBNode.fixedVars_child0, Finset.card_insert_of_notMem hnotMem,
      ih hlt.le]

theorem nonempty_region_sbSpineNode {n t : ℕ} (ht : t ≤ n) (α : ℝ) :
    ((sbSpineNode n t).region (scaledPackingInstance n α) ∅).Nonempty := by
  rw [nonempty_region_scaledPackingInstance_iff]; intro i
  by_cases hi : i.val < t
  · rw [blockNodeRegion_sbSpineNode_of_lt ht hi]; exact ⟨![0, 1, 1, 1, 1], bZeroVec_mem⟩
  · rw [blockNodeRegion_eq_packingBlockSet_of_isFreeBlock (isFreeBlock_sbSpineNode_of_not_lt ht hi)]
    exact ⟨![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4], freeVec_mem_packingBlockSet⟩

theorem lpVal_sbSpineNode {n t : ℕ} (ht : t ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    (sbSpineNode n t).lpVal (scaledPackingInstance n α) ∅ =
      ((α * ((n : ℝ) * (packingParam n + 27) - 7 * (t : ℝ)) : ℝ) : EReal) := by
  rw [lpVal_scaledPackingInstance_eq hα (nonempty_region_sbSpineNode ht α)]; congr 1
  have hEach : ∀ i : Fin n, blockLPVal n (sbSpineNode n t) i =
      if i.val < t then packingParam n + 20 else packingParam n + 27 := fun i ↦ by
    by_cases hi : i.val < t
    · rw [ite_eq_left hi]
      exact (blockOptSet_and_blockLPVal_of_b_zero (blockNodeRegion_sbSpineNode_of_lt ht hi)).2
    · rw [ite_eq_right hi]
      exact blockLPVal_of_isFreeBlock (isFreeBlock_sbSpineNode_of_not_lt ht hi)
  simp_rw [hEach]; rw [sum_fin_ite_lt ht]; ring

theorem not_hasIntegralLPOpt_sbSpineNode {n t : ℕ} (hlt : t < n) {α : ℝ} (hα : 0 < α) :
    ¬ (sbSpineNode n t).hasIntegralLPOpt (scaledPackingInstance n α) ∅ :=
  not_hasIntegralLPOpt_of_isFreeBlock hα (nonempty_region_sbSpineNode hlt.le α)
    (isFreeBlock_sbSpineNode_of_not_lt hlt.le (i := ⟨t, hlt⟩) (lt_irrefl t))

theorem varB_mem_candidateVars_sbSpineNode {n t : ℕ} (hlt : t < n) {α : ℝ} (hα : 0 < α) :
    varB ⟨t, hlt⟩ ∈ (sbSpineNode n t).candidateVars (scaledPackingInstance n α) ∅ :=
  varB_mem_candidateVars_of_isFreeBlock hα (nonempty_region_sbSpineNode hlt.le α)
    (isFreeBlock_sbSpineNode_of_not_lt hlt.le (lt_irrefl t))

private lemma not_blockOfVar_lt_of_mem_candidateVars_sbSpineNode {n t : ℕ} (hlt : t < n) {α : ℝ}
    (hα : 0 < α) {j : Fin (5 * n)}
    (hj : j ∈ (sbSpineNode n t).candidateVars (scaledPackingInstance n α) ∅) :
    ¬ (blockOfVar j).val < t := by
  intro hiLt
  obtain ⟨u, hu, hni⟩ :=
    (mem_candidateVars_scaledPackingInstance_iff hα (nonempty_region_sbSpineNode hlt.le α)).mp hj
  rw [(blockOptSet_and_blockLPVal_of_b_zero (blockNodeRegion_sbSpineNode_of_lt hlt.le hiLt)).1,
    Set.mem_singleton_iff] at hu
  subst hu
  rcases fin5_cases (roleOfVar j) with h | h | h | h | h <;> simp [h] at hni

theorem varB_le_of_mem_candidateVars_sbSpineNode {n t : ℕ} (hlt : t < n) {α : ℝ} (hα : 0 < α)
    {j : Fin (5 * n)} (hj : j ∈ (sbSpineNode n t).candidateVars (scaledPackingInstance n α) ∅) :
    varB ⟨t, hlt⟩ ≤ j := by
  have hnotLt := not_blockOfVar_lt_of_mem_candidateVars_sbSpineNode hlt hα hj
  rw [← blockVar_blockOfVar_roleOfVar j]
  by_cases hr0 : roleOfVar j = 0
  · rw [hr0, blockVar_zero]; change t ≤ (blockOfVar j).val; omega
  · have hrPos : (0 : Fin 5) < roleOfVar j := Nat.pos_of_ne_zero fun hv ↦ hr0 (Fin.ext hv)
    rw [← blockVar_zero]
    exact (blockVar_lt_blockVar_of_role_lt ⟨t, hlt⟩ (blockOfVar j) hrPos).le

/-- Any score-based policy with smallest-index tie-breaking whose `argmaxFinset` at
`sbSpineNode n t` (`t < n`) contains `varB ⟨t, hlt⟩` selects `varB ⟨t, hlt⟩`. -/
theorem scoreBasedPolicy_minIndex_sbSpineNode {n t : ℕ} {β : Type*} [LinearOrder β]
    (score : BBNode (5 * n) → Fin (5 * n) → β) (hlt : t < n) {α : ℝ} (hα : 0 < α)
    (hArg : varB ⟨t, hlt⟩ ∈
      argmaxFinset ((sbSpineNode n t).candidateVars (scaledPackingInstance n α) ∅)
        (score (sbSpineNode n t))) :
    scoreBasedPolicy score minIndexTieBreaker (scaledPackingInstance n α) ∅ (sbSpineNode n t) =
      some (varB ⟨t, hlt⟩) := by
  have hCand : ((sbSpineNode n t).candidateVars (scaledPackingInstance n α) ∅).Nonempty :=
    ⟨varB ⟨t, hlt⟩, varB_mem_candidateVars_sbSpineNode hlt hα⟩
  rw [scoreBasedPolicy_eq_some_of_nonempty _ _ _ _ hCand]; congr 1
  change (argmaxFinset ((sbSpineNode n t).candidateVars (scaledPackingInstance n α) ∅)
    (score (sbSpineNode n t))).min' _ = varB ⟨t, hlt⟩
  exact le_antisymm (Finset.min'_le _ _ hArg)
    (varB_le_of_mem_candidateVars_sbSpineNode hlt hα
      (argmaxFinset_subset _ _ (Finset.min'_mem _ _)))

/-- Along `sbSpineNode n t` (`t < n`), strong branching `policySB` always selects `varB ⟨t, hlt⟩`
for every `0 < α` and `0 < ηSB`. -/
theorem policySB_scaledPackingInstance_sbSpineNode {n t : ℕ} (hlt : t < n) {α ηSB : ℝ}
    (hα : 0 < α) (hη : 0 < ηSB) :
    policySB ηSB (scaledPackingInstance n α) ∅ (sbSpineNode n t) = some (varB ⟨t, hlt⟩) := by
  change scoreBasedPolicy (scoreSB ηSB (scaledPackingInstance n α) ∅) minIndexTieBreaker
    (scaledPackingInstance n α) ∅ (sbSpineNode n t) = some (varB ⟨t, hlt⟩)
  refine scoreBasedPolicy_minIndex_sbSpineNode _ hlt hα ?_
  rw [mem_argmaxFinset_iff]
  have hne := nonempty_region_sbSpineNode hlt.le α
  have hfreeT := isFreeBlock_sbSpineNode_of_not_lt hlt.le (i := ⟨t, hlt⟩) (lt_irrefl t)
  have hBT := (scoreSB_scaledPackingInstance_of_isFreeBlock hα ηSB hne hfreeT).1
  refine ⟨varB_mem_candidateVars_sbSpineNode hlt hα, fun j hj ↦ ?_⟩
  have hfreeJ := isFreeBlock_sbSpineNode_of_not_lt hlt.le
    (not_blockOfVar_lt_of_mem_candidateVars_sbSpineNode hlt hα hj)
  have hBJ := (scoreSB_scaledPackingInstance_of_isFreeBlock hα ηSB hne hfreeJ).1
  obtain ⟨hle1, hle2, hle3⟩ :=
    scoreSB_scaledPackingInstance_le_varB_of_isFreeBlock hα hη hne hfreeJ
  rw [hBT, ← hBJ]
  have hjEq := (blockVar_blockOfVar_roleOfVar j).symm
  rcases fin5_cases (roleOfVar j) with hr | hr | hr | hr | hr
  · rw [hr, blockVar_zero] at hjEq; conv_lhs => rw [hjEq]
  · exfalso; rw [hr, blockVar_one] at hjEq
    exact varP_notMem_candidateVars_of_isFreeBlock hα hne hfreeJ (hjEq ▸ hj)
  · rw [hr, blockVar_two] at hjEq; (conv_lhs => rw [hjEq]); exact hle1
  · rw [hr, blockVar_three] at hjEq; (conv_lhs => rw [hjEq]); exact hle2
  · rw [hr, blockVar_four] at hjEq; (conv_lhs => rw [hjEq]); exact hle3

private lemma hasIntegralLPOpt_sbSpineNode_last (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (sbSpineNode n n).hasIntegralLPOpt (scaledPackingInstance n α) ∅ := by
  rw [BBNode.hasIntegralLPOpt_def]
  refine ⟨optMIPVec n, (mem_lpOptSet_scaledPackingInstance_iff hα).mpr fun i ↦ ?_,
    (optMIPVec_mem_mipRegion n α).2⟩
  rw [(blockOptSet_and_blockLPVal_of_b_zero (blockNodeRegion_sbSpineNode_of_lt le_rfl i.isLt)).1]
  simp [optMIPVec]

private lemma sib_lpVal_lt_mipOptVal_sbSpineNode {n : ℕ} {α : ℝ} (hα : 0 < α) (s : Fin n) :
    (diveSibling (fun t : Fin n ↦ varB t) (fun _ ↦ false) s).lpVal
        (scaledPackingInstance n α) ∅ <
      (((scaledPackingInstance n α).mipOptVal : ℝ) : EReal) := by
  let sib : BBNode (5 * n) := (sbSpineNode n s.val).child1 (varB s) 0
  have hsibEq : diveSibling (fun t : Fin n ↦ varB t) (fun _ ↦ false) s = sib := rfl
  rw [hsibEq, mipOptVal_scaledPackingInstance n hα.le]
  have hfreeS := isFreeBlock_sbSpineNode_of_not_lt s.isLt.le (i := s) (lt_irrefl s.val)
  have hneSib : (sib.region (scaledPackingInstance n α) ∅).Nonempty :=
    (both_children_nonempty_of_isFreeBlock hα (nonempty_region_sbSpineNode s.isLt.le α)
      (varB_mem_candidateVars_sbSpineNode s.isLt hα) (by simpa [blockOfVar_varB] using hfreeS)).2
  rw [lpVal_scaledPackingInstance_eq hα.le hneSib, EReal.coe_lt_coe_iff]
  refine mul_lt_mul_of_pos_left ?_ hα
  have hvS : blockLPVal n sib s = 34 := blockLPVal_child1_varB_of_isFreeBlock hfreeS
  have hSplit : ∑ i : Fin n, blockLPVal n sib i ≤ 34 + ((n : ℝ) - 1) * (packingParam n + 27) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ blockLPVal n sib i) (Finset.mem_univ s), hvS]
    have hCard : (Finset.univ.erase s).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    have hSumLe : ∑ i ∈ Finset.univ.erase s, blockLPVal n sib i ≤
        ∑ _i ∈ Finset.univ.erase s, (packingParam n + 27) :=
      Finset.sum_le_sum fun i _ ↦ blockLPVal_le_packingParam_add_twenty_seven sib i
        ((nonempty_region_scaledPackingInstance_iff.mp hneSib) i)
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := s.isLt; omega), Nat.cast_one]
    have hSumR : (∑ _i ∈ Finset.univ.erase s, (packingParam n + 27)) =
        ((n : ℝ) - 1) * (packingParam n + 27) := by
      simp [hCard, hn1]; ring
    linarith
  rw [packingParam_def] at hSplit ⊢; linarith

/-- Any branching policy `π` that selects `varB t` at `sbSpineNode n t.val` for every `t : Fin n`
generates internal nodes `{sbSpineNode n 0, ..., sbSpineNode n (n - 1)}` of cardinality `n` and
total best-bound B&B tree size `2 * n + 1` on `scaledPackingInstance n α` (`0 < α`). -/
theorem bbTreeNodes_eq_of_selects_varB_on_sbSpine (n : ℕ) {π : BranchingPolicy (5 * n)} {α : ℝ}
    (hα : 0 < α) (hPol : ∀ t : Fin n, π (sbSpineNode n t.val) = some (varB t)) :
    bbInternalNodes π (scaledPackingInstance n α) ∅ =
        Finset.univ.image (fun t : Fin n ↦ sbSpineNode n t.val) ∧
      (bbInternalNodes π (scaledPackingInstance n α) ∅).card = n ∧
      bbTreeSize π (scaledPackingInstance n α) ∅ = 2 * n + 1 := by
  have hBdd : Bornology.IsBounded ((scaledPackingInstance n α).cutRegion ∅) :=
    (isBinaryMILP_scaledPackingInstance n α).isBounded_cutRegion ∅
  have hValid : ∀ cut ∈ (∅ : Finset (LinearCut (5 * n))),
      cut.IsValidFor (scaledPackingInstance n α) := by simp
  have hEndVal : (sbSpineNode n n).lpVal (scaledPackingInstance n α) ∅ =
      (((scaledPackingInstance n α).mipOptVal : ℝ) : EReal) := by
    rw [lpVal_sbSpineNode le_rfl hα.le, mipOptVal_scaledPackingInstance n hα.le]; congr 1; ring
  exact bbTreeNodes_eq_chain_of_best_bound_dive hBdd hValid
    (isZeroOneMILP_scaledPackingInstance n α) (fun t : Fin n ↦ varB t) (fun _ ↦ false)
    (fun t ↦ nonempty_region_sbSpineNode t.isLt.le α)
    (fun t ↦ not_hasIntegralLPOpt_sbSpineNode t.isLt hα)
    (fun t ↦ varB_mem_candidateVars_sbSpineNode t.isLt hα)
    hPol (hasIntegralLPOpt_sbSpineNode_last n hα) hEndVal
    (sib_lpVal_lt_mipOptVal_sbSpineNode hα)

/-- **Strong Branching Tree Size on $\widetilde I_n(\alpha)$.** For every `n : ℕ`, `0 < α`, and
`0 < ηSB`, best-bound strong branching `policySB` explores internal nodes
`{sbSpineNode n 0, ..., sbSpineNode n (n - 1)}` and produces a B&B tree of size `2 * n + 1`. -/
theorem bbTreeNodes_policySB_scaledPackingInstance (n : ℕ) {α ηSB : ℝ} (hα : 0 < α)
    (hη : 0 < ηSB) :
    bbInternalNodes (policySB ηSB (scaledPackingInstance n α) ∅) (scaledPackingInstance n α) ∅ =
        Finset.univ.image (fun t : Fin n ↦ sbSpineNode n t.val) ∧
      bbTreeSize (policySB ηSB (scaledPackingInstance n α) ∅) (scaledPackingInstance n α) ∅ =
        2 * n + 1 := by
  obtain ⟨hInt, _, hSz⟩ := bbTreeNodes_eq_of_selects_varB_on_sbSpine n hα
    fun t ↦ policySB_scaledPackingInstance_sbSpineNode t.isLt hα hη
  exact ⟨hInt, hSz⟩

/-- **Strong Branching Tree Size on $I_n$.** For every `n : ℕ` and `0 < ηSB`, the mixed-integer
optimum of $I_n$ satisfies $\mathrm{OPT}(I_n) = n(M + 20)$ and the strong branching policy
$\pi_{\mathrm{SB}}$ satisfies $|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_n)| = 2n + 1$. -/
theorem sb_tree_size_InK (n : ℕ) {ηSB : ℝ} (hη : 0 < ηSB) :
    (packingInstance n).mipOptVal = (n : ℝ) * (packingParam n + 20) ∧
      bbTreeSize (policySB ηSB (packingInstance n) ∅) (packingInstance n) ∅ = 2 * n + 1 :=
  ⟨mipOptVal_packingInstance n,
    by rw [packingInstance_def]
       exact (bbTreeNodes_policySB_scaledPackingInstance n zero_lt_one hη).2⟩

/-! ### 4. Reusable `y1PrefixNode` Infrastructure -/

/-- Node $N_\sigma$ at depth $d \le n$ obtained by fixing $y_{1,1}, \dots, y_{d,1}$ along
directions $\sigma \in \{0, 1\}^d$ with `0` split threshold and leaving all other variables
unfixed. -/
def y1PrefixNode {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) : BBNode (5 * n) :=
  diveSpine (fun s : Fin d ↦ varY1 ⟨s.val, lt_of_lt_of_le s.isLt hd⟩) σ d

lemma y1PrefixNode_def {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) :
    y1PrefixNode hd σ =
      diveSpine (fun s : Fin d ↦ varY1 ⟨s.val, lt_of_lt_of_le s.isLt hd⟩) σ d := rfl

@[simp]
theorem y1PrefixNode_zero {n : ℕ} (h0 : 0 ≤ n) (σ : Fin 0 → Bool) :
    y1PrefixNode h0 σ = BBNode.root := rfl

@[simp]
theorem depth_y1PrefixNode {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) :
    (y1PrefixNode hd σ).depth = d :=
  depth_diveSpine _ σ le_rfl

private lemma diveSpine_y1_snoc_prefix {n d : ℕ} (hd : d ≤ n) (hd' : d + 1 ≤ n)
    (σ : Fin d → Bool) (dir : Bool) {t : ℕ} (ht : t ≤ d) :
    diveSpine (fun s : Fin (d + 1) ↦ varY1 ⟨s.val, lt_of_lt_of_le s.isLt hd'⟩)
        (Fin.snoc σ dir) t =
      diveSpine (fun s : Fin d ↦ varY1 ⟨s.val, lt_of_lt_of_le s.isLt hd⟩) σ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hltD : t < d := Nat.lt_of_succ_le ht
    have hltS : t < d + 1 := Nat.lt_succ_of_lt hltD
    rw [diveSpine_succ_of_lt _ _ hltS, diveSpine_succ_of_lt _ _ hltD, ih hltD.le]
    have hcast : (⟨t, hltS⟩ : Fin (d + 1)) = Fin.castSucc ⟨t, hltD⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]; rfl

/-- Extending $\sigma \in \{0, 1\}^d$ by `dir : Bool` appends the child step on `varY1 ⟨d, hlt⟩`. -/
theorem y1PrefixNode_snoc {n d : ℕ} {hd : d ≤ n} {hlt : d < n} (hd' : d + 1 ≤ n)
    (σ : Fin d → Bool) (dir : Bool) :
    y1PrefixNode hd' (Fin.snoc σ dir) = (y1PrefixNode hd σ).child (varY1 ⟨d, hlt⟩) dir 0 := by
  rw [y1PrefixNode_def, diveSpine_succ_of_lt _ _ (Nat.lt_succ_self d),
    diveSpine_y1_snoc_prefix hd hd' σ dir le_rfl, ← y1PrefixNode_def hd σ]
  have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [hlast, Fin.snoc_last]; rfl

theorem y1PrefixNode_child0_eq {n d : ℕ} {hd : d ≤ n} (hlt : d < n) (σ : Fin d → Bool) :
    (y1PrefixNode hd σ).child0 (varY1 ⟨d, hlt⟩) 0 =
      y1PrefixNode (Nat.succ_le_of_lt hlt) (Fin.snoc σ false) :=
  (y1PrefixNode_snoc (Nat.succ_le_of_lt hlt) σ false).symm

theorem y1PrefixNode_child1_eq {n d : ℕ} {hd : d ≤ n} (hlt : d < n) (σ : Fin d → Bool) :
    (y1PrefixNode hd σ).child1 (varY1 ⟨d, hlt⟩) 0 =
      y1PrefixNode (Nat.succ_le_of_lt hlt) (Fin.snoc σ true) :=
  (y1PrefixNode_snoc (Nat.succ_le_of_lt hlt) σ true).symm

/-- For fixed `d ≤ n`, `σ ↦ y1PrefixNode hd σ` is injective on `Fin d → Bool`. -/
theorem y1PrefixNode_injective {n d : ℕ} (hd : d ≤ n) :
    Function.Injective (y1PrefixNode hd) := by
  induction d with
  | zero => intro σ₁ σ₂ _; ext s; exact Fin.elim0 s
  | succ d ih =>
    intro σ₁ σ₂ hEq
    have hlt : d < n := Nat.lt_of_succ_le hd
    rw [← Fin.snoc_init_self σ₁, ← Fin.snoc_init_self σ₂,
      y1PrefixNode_snoc (hd := hlt.le) (hlt := hlt) hd,
      y1PrefixNode_snoc (hd := hlt.le) (hlt := hlt) hd, BBNode.child_inj] at hEq
    obtain ⟨hInitNode, _, hLast, _⟩ := hEq
    rw [← Fin.snoc_init_self σ₁, ← Fin.snoc_init_self σ₂, ih hlt.le hInitNode, hLast]

private lemma blockState_y1PrefixNode {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) (i : Fin n) :
    if hi : i.val < d then
      blockNodeRegion n (y1PrefixNode hd σ) i =
        {u ∈ packingBlockSet | if σ ⟨i.val, hi⟩ then 1 ≤ u 2 else u 2 ≤ 0}
    else
      IsFreeBlock (y1PrefixNode hd σ) i := by
  induction d with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceDIte, y1PrefixNode_zero, isFreeBlock_iff,
      BBNode.root_history]; simp
  | succ d ih =>
    have hlt : d < n := Nat.lt_of_succ_le hd
    have hσ := Fin.snoc_init_self σ
    have hNode : y1PrefixNode hd σ =
        (y1PrefixNode hlt.le (Fin.init σ)).child (varY1 ⟨d, hlt⟩) (σ (Fin.last d)) 0 := by
      conv_lhs => rw [← hσ]
      exact y1PrefixNode_snoc (hd := hlt.le) (hlt := hlt) hd (Fin.init σ) (σ (Fin.last d))
    rw [hNode]
    have ihInit := ih hlt.le (Fin.init σ)
    by_cases hi1 : i.val < d
    · rw [dite_eq_left hi1] at ihInit
      have hi2 : i.val < d + 1 := Nat.lt_succ_of_lt hi1
      rw [dite_eq_left hi2, blockNodeRegion_child_eq_of_ne _ _ 0 (by
          rw [blockOfVar_varY1]; intro hEq; rw [← hEq] at hi1; exact lt_irrefl d hi1), ihInit]
      rfl
    · rw [dite_eq_right hi1] at ihInit
      by_cases hEq : i.val = d
      · have hi2 : i.val < d + 1 := by omega
        have hFinEq : (⟨d, hlt⟩ : Fin n) = i := Fin.ext hEq.symm
        have hlast : (⟨i.val, hi2⟩ : Fin (d + 1)) = Fin.last d := Fin.ext hEq
        rw [dite_eq_left hi2, hFinEq, hlast]
        cases hdir : σ (Fin.last d)
        · rw [← BBNode.child0_def, ← blockVar_two]
          simpa using blockNodeRegion_child0_of_isFreeBlock ihInit 2
        · rw [← BBNode.child1_def, ← blockVar_two]
          simpa using blockNodeRegion_child1_of_isFreeBlock ihInit 2
      · have hi2 : ¬ i.val < d + 1 := by omega
        rw [dite_eq_right hi2, isFreeBlock_iff]
        intro step hstep
        rw [BBNode.child_history, List.mem_append, List.mem_singleton] at hstep
        rcases hstep with hsOld | rfl
        · exact isFreeBlock_iff.mp ihInit step hsOld
        · rw [blockOfVar_varY1]; exact fun hF ↦ hEq (congr_arg Fin.val hF).symm

theorem blockNodeRegion_y1PrefixNode_of_lt {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) {i : Fin n}
    (hi : i.val < d) :
    blockNodeRegion n (y1PrefixNode hd σ) i =
      {u ∈ packingBlockSet | if σ ⟨i.val, hi⟩ then 1 ≤ u 2 else u 2 ≤ 0} := by
  have h := blockState_y1PrefixNode hd σ i; rwa [dite_eq_left hi] at h

theorem isFreeBlock_y1PrefixNode_of_not_lt {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) {i : Fin n}
    (hi : ¬ i.val < d) :
    IsFreeBlock (y1PrefixNode hd σ) i := by
  have h := blockState_y1PrefixNode hd σ i; rwa [dite_eq_right hi] at h

@[simp]
theorem card_fixedVars_y1PrefixNode {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) :
    (y1PrefixNode hd σ).fixedVars.card = d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : d < n := Nat.lt_of_succ_le hd
    rw [← Fin.snoc_init_self σ, y1PrefixNode_snoc (hd := hlt.le) (hlt := hlt) hd]
    have hfree := isFreeBlock_y1PrefixNode_of_not_lt hlt.le (Fin.init σ) (i := ⟨d, hlt⟩)
      (lt_irrefl d)
    have hnotMem : varY1 ⟨d, hlt⟩ ∉ (y1PrefixNode hlt.le (Fin.init σ)).fixedVars := by
      rw [BBNode.mem_fixedVars_iff]
      rintro ⟨_, _, hmem⟩; exact isFreeBlock_iff.mp hfree _ hmem (blockOfVar_varY1 _)
    rw [BBNode.fixedVars_child, Finset.card_insert_of_notMem hnotMem, ih hlt.le]

theorem blockLPVal_y1PrefixNode_of_lt {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) {i : Fin n}
    (hi : i.val < d) :
    blockLPVal n (y1PrefixNode hd σ) i = packingParam n + 24 := by
  have hReg := blockNodeRegion_y1PrefixNode_of_lt hd σ hi
  cases hdir : σ ⟨i.val, hi⟩ <;> rw [hdir] at hReg
  · exact (blockOptSet_and_blockLPVal_of_y1_zero (by simpa using hReg)).1
  · exact (blockOptSet_and_blockLPVal_of_y1_one (by simpa using hReg)).2

theorem blockLPVal_y1PrefixNode_of_not_lt {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) {i : Fin n}
    (hi : ¬ i.val < d) :
    blockLPVal n (y1PrefixNode hd σ) i = packingParam n + 27 :=
  blockLPVal_of_isFreeBlock (isFreeBlock_y1PrefixNode_of_not_lt hd σ hi)

/-- In *every* block `i : Fin n` at `y1PrefixNode hd σ` (both fixed $y_{i,1}$ blocks `i < d` and
free blocks `i ≥ d`), every block LP optimizer satisfies `u 0 = 1/2` and `u 1 = 1`. -/
theorem blockOptSet_y1PrefixNode_zero_one {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) (i : Fin n)
    {u : Fin 5 → ℝ} (hu : u ∈ blockOptSet n (y1PrefixNode hd σ) i) :
    u 0 = 1 / 2 ∧ u 1 = 1 := by
  by_cases hi : i.val < d
  · have hReg := blockNodeRegion_y1PrefixNode_of_lt hd σ hi
    cases hdir : σ ⟨i.val, hi⟩ <;> rw [hdir] at hReg
    · exact (blockOptSet_and_blockLPVal_of_y1_zero (by simpa using hReg)).2.2 u hu
    · rw [(blockOptSet_and_blockLPVal_of_y1_one (by simpa using hReg)).1,
        Set.mem_singleton_iff] at hu
      rw [hu]; simp
  · rw [blockOptSet_of_isFreeBlock (isFreeBlock_y1PrefixNode_of_not_lt hd σ hi),
      Set.mem_singleton_iff] at hu
    rw [hu]; simp

theorem nonempty_region_y1PrefixNode {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) (α : ℝ) :
    ((y1PrefixNode hd σ).region (scaledPackingInstance n α) ∅).Nonempty := by
  rw [nonempty_region_scaledPackingInstance_iff]; intro i
  by_cases hi : i.val < d
  · rw [blockNodeRegion_y1PrefixNode_of_lt hd σ hi]
    cases σ ⟨i.val, hi⟩
    · exact ⟨![1 / 2, 1, 0, 3 / 4, 3 / 4], by simpa using y1ZeroVec_mem⟩
    · exact ⟨![1 / 2, 1, 1, 1 / 2, 1 / 2], by simpa using y1OneVec_mem⟩
  · rw [blockNodeRegion_eq_packingBlockSet_of_isFreeBlock
      (isFreeBlock_y1PrefixNode_of_not_lt hd σ hi)]
    exact ⟨![1 / 2, 1, 3 / 4, 3 / 4, 3 / 4], freeVec_mem_packingBlockSet⟩

/-- Closed-form node LP value of `y1PrefixNode hd σ` on `scaledPackingInstance n α` (`0 ≤ α`). -/
theorem lpVal_y1PrefixNode {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) {α : ℝ} (hα : 0 ≤ α) :
    (y1PrefixNode hd σ).lpVal (scaledPackingInstance n α) ∅ =
      ((α * ((n : ℝ) * (packingParam n + 27) - 3 * (d : ℝ)) : ℝ) : EReal) := by
  rw [lpVal_scaledPackingInstance_eq hα (nonempty_region_y1PrefixNode hd σ α)]; congr 1
  have hEach : ∀ i : Fin n, blockLPVal n (y1PrefixNode hd σ) i =
      if i.val < d then packingParam n + 24 else packingParam n + 27 := fun i ↦ by
    by_cases hi : i.val < d
    · rw [ite_eq_left hi]; exact blockLPVal_y1PrefixNode_of_lt hd σ hi
    · rw [ite_eq_right hi]; exact blockLPVal_y1PrefixNode_of_not_lt hd σ hi
  simp_rw [hEach]; rw [sum_fin_ite_lt hd]; ring

theorem mipOptVal_lt_lpVal_y1PrefixNode {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (σ : Fin d → Bool)
    {α : ℝ} (hα : 0 < α) :
    (((scaledPackingInstance n α).mipOptVal : ℝ) : EReal) <
      (y1PrefixNode hd σ).lpVal (scaledPackingInstance n α) ∅ := by
  rw [mipOptVal_scaledPackingInstance n hα.le, lpVal_y1PrefixNode hd σ hα.le, EReal.coe_lt_coe_iff]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd' : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
  exact mul_lt_mul_of_pos_left (by linarith) hα

/-- For `d < n` and `0 < α`, `y1PrefixNode hd σ` has no integral LP optimum. -/
theorem not_hasIntegralLPOpt_y1PrefixNode {n d : ℕ} {hd : d ≤ n} (hlt : d < n)
    (σ : Fin d → Bool) {α : ℝ} (hα : 0 < α) :
    ¬ (y1PrefixNode hd σ).hasIntegralLPOpt (scaledPackingInstance n α) ∅ :=
  not_hasIntegralLPOpt_of_isFreeBlock hα (nonempty_region_y1PrefixNode hd σ α)
    (isFreeBlock_y1PrefixNode_of_not_lt hd σ (i := ⟨d, hlt⟩) (lt_irrefl d))

/-- For `d < n` and `0 < α`, `varY1 ⟨d, hlt⟩` is a fractional candidate at `y1PrefixNode hd σ`. -/
theorem varY1_mem_candidateVars_y1PrefixNode {n d : ℕ} {hd : d ≤ n} (hlt : d < n)
    (σ : Fin d → Bool) {α : ℝ} (hα : 0 < α) :
    varY1 ⟨d, hlt⟩ ∈ (y1PrefixNode hd σ).candidateVars (scaledPackingInstance n α) ∅ :=
  varY1_mem_candidateVars_of_isFreeBlock hα (nonempty_region_y1PrefixNode hd σ α)
    (isFreeBlock_y1PrefixNode_of_not_lt hd σ (lt_irrefl d))

/-- For `d < n` and `0 < α`, `varB ⟨d, hlt⟩` is a fractional candidate at `y1PrefixNode hd σ`. -/
theorem varB_mem_candidateVars_y1PrefixNode {n d : ℕ} {hd : d ≤ n} (hlt : d < n)
    (σ : Fin d → Bool) {α : ℝ} (hα : 0 < α) :
    varB ⟨d, hlt⟩ ∈ (y1PrefixNode hd σ).candidateVars (scaledPackingInstance n α) ∅ :=
  varB_mem_candidateVars_of_isFreeBlock hα (nonempty_region_y1PrefixNode hd σ α)
    (isFreeBlock_y1PrefixNode_of_not_lt hd σ (lt_irrefl d))

theorem varY1_notMem_candidateVars_y1PrefixNode_of_lt {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool)
    {α : ℝ} (hα : 0 < α) {s : Fin n} (hs : s.val < d) :
    varY1 s ∉ (y1PrefixNode hd σ).candidateVars (scaledPackingInstance n α) ∅ := by
  rw [mem_candidateVars_scaledPackingInstance_iff hα (nonempty_region_y1PrefixNode hd σ α),
    blockOfVar_varY1, roleOfVar_varY1]
  rintro ⟨u, hu, hni⟩
  have huReg := (mem_blockOptSet_iff.mp hu).1
  rw [blockNodeRegion_y1PrefixNode_of_lt hd σ hs] at huReg
  obtain ⟨huPack, hFix⟩ := huReg
  have u2 := (mem_packingBlockSet_iff.mp huPack).1 2
  cases hdir : σ ⟨s.val, hs⟩ <;> rw [hdir] at hFix
  · exact hni ((le_antisymm (by simpa using hFix) u2.1) ▸ isIntVal_zero)
  · exact hni ((le_antisymm u2.2 (by simpa using hFix)) ▸ isIntVal_one)

theorem varY1_mem_candidateVars_y1PrefixNode_iff {n d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool)
    {α : ℝ} (hα : 0 < α) {s : Fin n} :
    varY1 s ∈ (y1PrefixNode hd σ).candidateVars (scaledPackingInstance n α) ∅ ↔ d ≤ s.val := by
  by_cases hs : s.val < d
  · exact ⟨fun hmem ↦ False.elim
      (varY1_notMem_candidateVars_y1PrefixNode_of_lt hd σ hα hs hmem), fun _ ↦ by omega⟩
  · exact ⟨fun _ ↦ Nat.le_of_not_lt hs, fun _ ↦
      varY1_mem_candidateVars_of_isFreeBlock hα (nonempty_region_y1PrefixNode hd σ α)
        (isFreeBlock_y1PrefixNode_of_not_lt hd σ hs)⟩

end Papers.arxiv_2601_23249
