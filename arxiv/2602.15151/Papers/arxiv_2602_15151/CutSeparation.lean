module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.BendersFormulations
public import Papers.arxiv_2602_15151.BenchmarkWeights

import Mathlib.Tactic.FinCases

/-!
# Benders Cut Separation and Model-Independent Initialization Bound

This module formalizes the Benders cut-separation procedure (`\label{cut_separation_algo}`,
Algorithm 4), the closed-form prefix-sum index formulas `(i)-(ii)` for `h_l` and `l_h`, and the
model-independent initialization lower bound for both formulations `(mDOMP_{sB1})` and
`(mDOMP_{sB2})` from Section 3.2 of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto
Torrejon, *Revisiting transportation problems under Monge costs with applications to the Discrete
Ordered Median Problem* (`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.sepRowStart`, `Papers.arxiv_2602_15151.sepRowStart_zero`,
  `Papers.arxiv_2602_15151.isLeast_sepRowStart`,
  `Papers.arxiv_2602_15151.sepRowStart_eq_nwRowStart`,
  `Papers.arxiv_2602_15151.sepRowStart_monotone`: closed-form row-start separation index `h_l`
  from `(i)` and its identification with `nwRowStart`.
- `Papers.arxiv_2602_15151.sepColEnd`, `Papers.arxiv_2602_15151.isGreatest_sepColEnd`,
  `Papers.arxiv_2602_15151.sepColEnd_eq_nwColEnd`,
  `Papers.arxiv_2602_15151.sepColEnd_monotone`,
  `Papers.arxiv_2602_15151.sepColEnd_val_add_one_eq_min`,
  `Papers.arxiv_2602_15151.pointedZeroFinEquiv_sepRowStart_eq`: closed-form column-end
  separation index `l_h` from `(ii)`, its `min {1 + ∑_{k=0}^h \bar{x}_k, n}` formula, and
  duality under `OrderHom.pointedZeroFinEquiv`.
- `Papers.arxiv_2602_15151.sepRhsB1`, `Papers.arxiv_2602_15151.sepRhsB2`,
  `Papers.arxiv_2602_15151.sepShouldAddCut`,
  `Papers.arxiv_2602_15151.sepRhsB1_eq_dompCombObj`,
  `Papers.arxiv_2602_15151.sepRhsB2_eq_dompCombObj`,
  `Papers.arxiv_2602_15151.sepRhsB1_eq_sepRhsB2`,
  `Papers.arxiv_2602_15151.uB1_sepRowStart_eq_uB2_sepColEnd`,
  `Papers.arxiv_2602_15151.vB1_sepRowStart_eq_vB2_sepColEnd`: Algorithm 4 right-hand sides,
  potential equality, and exactness against `dompCombObj`.
- `Papers.arxiv_2602_15151.isBendersCut_sepB1`, `Papers.arxiv_2602_15151.isBendersCut_sepB2`,
  `Papers.arxiv_2602_15151.cutSeparation_violated_B1`,
  `Papers.arxiv_2602_15151.cutSeparation_violated_B2`,
  `Papers.arxiv_2602_15151.cutSeparation_exact_iff_B1`,
  `Papers.arxiv_2602_15151.cutSeparation_exact_iff_B2`: cut validity, violated-cut
  certification, and exact `ε = 0` separation characterizations for `(mDOMP_{sB1})` and
  `(mDOMP_{sB2})`.
- `Papers.arxiv_2602_15151.initLowerBound_le_of_mDompSB1Feasible`,
  `Papers.arxiv_2602_15151.initLowerBound_le_of_mDompSB2Feasible`: model-independent
  initialization lower bound for both exponential Benders models.
- `Papers.arxiv_2602_15151.exists_obnox_cutSeparation_witness`: non-degenerate `n = 5`, `p = 2`
  obnoxious separation witness with `lamObnoxKRange 5 2` and `ε = 1 / 100`.

## Source correspondence

Corresponds to `main.tex`, Section 3.2 (`lines 596–627`):
Algorithm 4 (`\label{cut_separation_algo}`, `lines 599–609`), index computation formulas
`(i)-(ii)` (`lines 611–616`), and the model-independent initialization bound (`lines 622–627`).
All proofs rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15151

open scoped Finset

/-! ### 1. Closed-form separation index computation `(i)-(ii)` -/

private lemma prefixSum_ones_eq {n : ℕ} (l : Fin n) :
    TauCeti.prefixSum l.val (fun _ : Fin n ↦ (1 : ℝ)) = (l.val : ℝ) := by
  have h := TauCeti.prefixSum_eq_sum_range (n := n) l.val (fun _ : ℕ ↦ (1 : ℝ))
  rw [min_eq_left l.isLt.le] at h
  simpa using h

private lemma prefixSum_succ_eq_sum_Iic {m : ℕ} (d : Fin m → ℝ) (h : Fin m) :
    TauCeti.prefixSum (h.val + 1) d = ∑ k ∈ Finset.Iic h, d k := by
  rw [TauCeti.prefixSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
  omega

/-- Closed-form row-start separation index `h_l = min {h ∈ [g]_0 | l ≤ ∑_{k=0}^h d_k}` in
zero-based indexing (`l : Fin n`) from `(i)`. -/
noncomputable def sepRowStart {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) : Fin (numPosCosts c + 1) :=
  let S := @Finset.filter (Fin (numPosCosts c + 1))
    (fun h ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k)
    (Classical.decPred _) Finset.univ
  if hne : S.Nonempty then S.min' hne else 0

/-- Unapplied definitional equation for `sepRowStart`. -/
lemma sepRowStart_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    sepRowStart c x = fun l ↦
      let S := @Finset.filter (Fin (numPosCosts c + 1))
        (fun h ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k)
        (Classical.decPred _) Finset.univ
      if hne : S.Nonempty then S.min' hne else 0 := by rfl

/-- Pointwise evaluation of `sepRowStart`. -/
@[simp, grind =]
lemma sepRowStart_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin n) :
    sepRowStart c x l =
      let S := @Finset.filter (Fin (numPosCosts c + 1))
        (fun h ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k)
        (Classical.decPred _) Finset.univ
      if hne : S.Nonempty then S.min' hne else 0 := by rfl

/-- Whenever `0 ≤ x i j` and `0 < n`, the row-start separation index at row `0` is `0`. -/
theorem sepRowStart_zero_of_nonneg {n : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (hn : 0 < n) : sepRowStart c x ⟨0, hn⟩ = 0 := by
  classical
  set S := @Finset.filter (Fin (numPosCosts c + 1))
    (fun h ↦ ((⟨0, hn⟩ : Fin n).val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k)
    (Classical.decPred _) Finset.univ
  have h0mem : (0 : Fin (numPosCosts c + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero]
    exact Finset.sum_nonneg fun k _ ↦ costLevelDemand_nonneg_of_nonneg c hx k
  have hne : S.Nonempty := ⟨0, h0mem⟩
  have heq : sepRowStart c x ⟨0, hn⟩ = S.min' hne := by
    rw [sepRowStart_apply]
    dsimp only
    split_ifs with hne'
    · exact congrArg S.min' (Subsingleton.elim hne' hne)
    · exact absurd hne hne'
  rw [heq]
  exact le_antisymm (Finset.min'_le S 0 h0mem) (Fin.zero_le _)

/-- For `(x, y) ∈ pMedianIntSet p c` and `0 < n`, `sepRowStart c x ⟨0, hn⟩ = 0`. -/
theorem sepRowStart_zero {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) : sepRowStart c x ⟨0, hn⟩ = 0 :=
  sepRowStart_zero_of_nonneg
    (fun i j ↦ ((mem_pMedianPolytope_iff.mp (mem_pMedianIntSet_iff.mp hxy).1).1 i j).1) hn

/-- Extremal characterization of `sepRowStart`: `sepRowStart c x l` is the least cost-level index
`h` whose cumulative demand reaches `l.val`. -/
theorem isLeast_sepRowStart {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (l : Fin n) :
    IsLeast {h : Fin (numPosCosts c + 1) |
      (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k} (sepRowStart c x l) := by
  classical
  set S := @Finset.filter (Fin (numPosCosts c + 1))
    (fun h ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k)
    (Classical.decPred _) Finset.univ
  have hlast_mem : Fin.last (numPosCosts c) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hIic : Finset.Iic (Fin.last (numPosCosts c)) = Finset.univ := by
      ext k; simp [Fin.le_last]
    rw [hIic, sum_costLevelDemand_eq hc hxy]
    exact_mod_cast l.isLt.le
  have hne : S.Nonempty := ⟨Fin.last (numPosCosts c), hlast_mem⟩
  have heq : sepRowStart c x l = S.min' hne := by
    rw [sepRowStart_apply]
    dsimp only
    split_ifs with hne'
    · exact congrArg S.min' (Subsingleton.elim hne' hne)
    · exact absurd hne hne'
  rw [heq]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun h hh ↦ ?_⟩
  exact Finset.min'_le S h (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩)

/-- Upper-bound characterization for `sepRowStart`: `sepRowStart c x l ≤ h` iff
`(l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k`. -/
theorem sepRowStart_le_iff {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (l : Fin n)
    (h : Fin (numPosCosts c + 1)) :
    sepRowStart c x l ≤ h ↔ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k := by
  have hleast := isLeast_sepRowStart hxy hc l
  refine ⟨fun hle ↦ hleast.1.trans ?_, fun hh ↦ hleast.2 hh⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hle)
    fun k _ _ ↦ costLevelDemand_nonneg hxy k

/-- Identification of the closed-form separation index `(i)` with the northwest-corner row-start
index `nwRowStart (fun _ ↦ 1) (costLevelDemand c x)`. -/
theorem sepRowStart_eq_nwRowStart {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (l : Fin n) :
    sepRowStart c x l =
      nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (Nat.succ_pos (numPosCosts c)) l := by
  have h1 := isLeast_sepRowStart hxy hc l
  have h2 := nwRowStart_eq_min_prefixSum (Nat.succ_pos (numPosCosts c))
    (fun _ : Fin n ↦ zero_le_one) (costLevelDemand_nonneg hxy)
    (sum_ones_eq_sum_costLevelDemand hc hxy) l
  have hset :
      {h : Fin (numPosCosts c + 1) |
        (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h, costLevelDemand c x k} =
      {h : Fin (numPosCosts c + 1) |
        TauCeti.prefixSum l.val (fun _ : Fin n ↦ (1 : ℝ)) ≤
          TauCeti.prefixSum (h.val + 1) (costLevelDemand c x)} := by
    ext h
    simp only [Set.mem_ofPred_eq, prefixSum_ones_eq, prefixSum_succ_eq_sum_Iic]
  rw [← hset] at h2
  exact h1.unique h2

/-- `sepRowStart c x` is monotone in the row index `l`. -/
theorem sepRowStart_monotone {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) :
    Monotone (sepRowStart c x) := by
  intro l₁ l₂ hl
  rw [sepRowStart_le_iff hxy hc]
  have hle : (l₁.val : ℝ) ≤ (l₂.val : ℝ) := Nat.cast_le.mpr hl
  exact hle.trans (isLeast_sepRowStart hxy hc l₂).1

/-- Closed-form column-end separation index `l_h = max {l ∈ [n] | l ≤ ∑_{k=0}^h d_k}` in
zero-based indexing (`h : Fin (numPosCosts c)`) from `(ii)`. -/
noncomputable def sepColEnd {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) (h : Fin (numPosCosts c)) : Fin n :=
  let S := @Finset.filter (Fin n)
    (fun l ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k)
    (Classical.decPred _) Finset.univ
  if hne : S.Nonempty then S.max' hne else ⟨0, hn⟩

/-- Unapplied definitional equation for `sepColEnd`. -/
lemma sepColEnd_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ)
    (hn : 0 < n) :
    sepColEnd c x hn = fun h ↦
      let S := @Finset.filter (Fin n)
        (fun l ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k)
        (Classical.decPred _) Finset.univ
      if hne : S.Nonempty then S.max' hne else ⟨0, hn⟩ := by rfl

/-- Pointwise evaluation of `sepColEnd`. -/
@[simp, grind =]
lemma sepColEnd_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ)
    (hn : 0 < n) (h : Fin (numPosCosts c)) :
    sepColEnd c x hn h =
      let S := @Finset.filter (Fin n)
        (fun l ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k)
        (Classical.decPred _) Finset.univ
      if hne : S.Nonempty then S.max' hne else ⟨0, hn⟩ := by rfl

/-- Extremal characterization of `sepColEnd` for any entrywise nonnegative `x`. -/
theorem isGreatest_sepColEnd_of_nonneg {n : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (hn : 0 < n) (h : Fin (numPosCosts c)) :
    IsGreatest {l : Fin n |
      (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k}
      (sepColEnd c x hn h) := by
  classical
  set S := @Finset.filter (Fin n)
    (fun l ↦ (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k)
    (Classical.decPred _) Finset.univ
  have h0mem : (⟨0, hn⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero]
    exact Finset.sum_nonneg fun k _ ↦ costLevelDemand_nonneg_of_nonneg c hx k
  have hne : S.Nonempty := ⟨⟨0, hn⟩, h0mem⟩
  have heq : sepColEnd c x hn h = S.max' hne := by
    rw [sepColEnd_apply]
    dsimp only
    split_ifs with hne'
    · exact congrArg S.max' (Subsingleton.elim hne' hne)
    · exact absurd hne hne'
  rw [heq]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hne)).2, fun l hl ↦ ?_⟩
  exact Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

/-- Extremal characterization of `sepColEnd` for `(x, y) ∈ pMedianIntSet p c`. -/
theorem isGreatest_sepColEnd {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) (h : Fin (numPosCosts c)) :
    IsGreatest {l : Fin n |
      (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k}
      (sepColEnd c x hn h) :=
  isGreatest_sepColEnd_of_nonneg
    (fun i j ↦ ((mem_pMedianPolytope_iff.mp (mem_pMedianIntSet_iff.mp hxy).1).1 i j).1) hn h

/-- Lower-bound characterization for `sepColEnd`: `l ≤ sepColEnd c x hn h` iff
`(l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k`. -/
theorem le_sepColEnd_iff {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) (l : Fin n) (h : Fin (numPosCosts c)) :
    l ≤ sepColEnd c x hn h ↔
      (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k := by
  have hgreat := isGreatest_sepColEnd hxy hn h
  refine ⟨fun hle ↦ ?_, fun hl ↦ hgreat.2 hl⟩
  exact le_trans (Nat.cast_le.mpr hle) hgreat.1

/-- Identification of the closed-form separation index `(ii)` with the northwest-corner
column-end index `nwColEnd (fun _ ↦ 1) (costLevelDemand c x)`. -/
theorem sepColEnd_eq_nwColEnd {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (h : Fin (numPosCosts c)) :
    sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp) h =
      nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) h.castSucc := by
  have hn := pos_of_mem_pMedianIntSet hxy hp
  have h1 := isGreatest_sepColEnd hxy hn h
  have h2 := nwColEnd_eq_max_prefixSum hn (fun _ : Fin n ↦ zero_le_one)
    (costLevelDemand_nonneg hxy) (sum_ones_eq_sum_costLevelDemand hc hxy) h.castSucc
  have hset :
      {l : Fin n | (l.val : ℝ) ≤ ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k} =
      {l : Fin n |
        TauCeti.prefixSum l.val (fun _ : Fin n ↦ (1 : ℝ)) ≤
          TauCeti.prefixSum (h.castSucc.val + 1) (costLevelDemand c x)} := by
    ext l
    simp only [Set.mem_ofPred_eq, prefixSum_ones_eq, prefixSum_succ_eq_sum_Iic]
  rw [← hset] at h2
  exact h1.unique h2

/-- `sepColEnd c x hn` is monotone in the cost-level index `h`. -/
theorem sepColEnd_monotone {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) :
    Monotone (sepColEnd c x hn) := by
  intro h₁ h₂ hh
  rw [le_sepColEnd_iff hxy hn]
  refine (isGreatest_sepColEnd hxy hn h₁).1.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr hh))
    fun k _ _ ↦ costLevelDemand_nonneg hxy k

/-- Natural-number closed form of `(ii)`: `l_h + 1 = min {1 + ∑_{k=0}^h \bar{x}_k, n}` in
one-based client counting via `costLevelDemand_eq_card_assigned`. -/
theorem sepColEnd_val_add_one_eq_min_nat {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) (h : Fin (numPosCosts c)) :
    (sepColEnd c x hn h).val + 1 =
      min (1 + ∑ k ∈ Finset.Iic h.castSucc,
        #{i : Fin n | c i (assignedFacility hxy i) = costLevel c k}) n := by
  let M : ℕ :=
    ∑ k ∈ Finset.Iic h.castSucc, #{i : Fin n | c i (assignedFacility hxy i) = costLevel c k}
  have hsum : ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k = (M : ℝ) := by
    simp only [M, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ costLevelDemand_eq_card_assigned hxy k
  have hgreat := isGreatest_sepColEnd hxy hn h
  have hmem : (sepColEnd c x hn h).val ≤ M := by
    have h1 : ((sepColEnd c x hn h).val : ℝ) ≤
        ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k := hgreat.1
    rw [hsum] at h1
    exact Nat.cast_le.mp h1
  refine le_antisymm (le_min (by omega) (sepColEnd c x hn h).isLt) ?_
  let k : ℕ := min (1 + M) n - 1
  have hk_lt : k < n := by omega
  have hle_M : ((⟨k, hk_lt⟩ : Fin n).val : ℝ) ≤
      ∑ j ∈ Finset.Iic h.castSucc, costLevelDemand c x j := by
    rw [hsum]
    exact_mod_cast (show k ≤ M by omega)
  have hle_sep : k ≤ (sepColEnd c x hn h).val := hgreat.2 hle_M
  omega

/-- Real-valued closed form of `(ii)`:
`((sepColEnd c x hn h).val + 1 : ℝ) = min (1 + ∑ k ≤ h, costLevelDemand c x k) n`. -/
theorem sepColEnd_val_add_one_eq_min {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) (h : Fin (numPosCosts c)) :
    ((sepColEnd c x hn h).val + 1 : ℝ) =
      min (1 + ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k) (n : ℝ) := by
  have hsum : ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x k =
      ((∑ k ∈ Finset.Iic h.castSucc,
        #{i : Fin n | c i (assignedFacility hxy i) = costLevel c k} : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ costLevelDemand_eq_card_assigned hxy k
  have hnat := sepColEnd_val_add_one_eq_min_nat hxy hn h
  rw [hsum]
  exact_mod_cast hnat

/-- Direct Galois connection `sepRowStart c x l ≤ h.castSucc ↔ l ≤ sepColEnd c x hn h` between
the row-start and column-end separation indices. -/
theorem sepRowStart_le_iff_le_sepColEnd {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (hn : 0 < n)
    (l : Fin n) (h : Fin (numPosCosts c)) :
    sepRowStart c x l ≤ h.castSucc ↔ l ≤ sepColEnd c x hn h :=
  (sepRowStart_le_iff hxy hc l h.castSucc).trans (le_sepColEnd_iff hxy hn l h).symm

/-- Bundled basepoint-zero monotone map `Fin n →o Fin (numPosCosts c + 1)` given by
`sepRowStart c x`. -/
noncomputable def sepRowStartOrderHom {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (hn : 0 < n) :
    {f : Fin n →o Fin (numPosCosts c + 1) // f ⟨0, hn⟩ = 0} :=
  ⟨{ toFun := sepRowStart c x, monotone' := sepRowStart_monotone hxy hc },
    sepRowStart_zero hxy hn⟩

/-- Definitional equation for `sepRowStartOrderHom`. -/
lemma sepRowStartOrderHom_def {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (hn : 0 < n) :
    sepRowStartOrderHom hxy hc hn =
      ⟨{ toFun := sepRowStart c x, monotone' := sepRowStart_monotone hxy hc },
        sepRowStart_zero hxy hn⟩ := by rfl

/-- Coordinate evaluation of `sepRowStartOrderHom`. -/
@[simp, grind =]
lemma coe_sepRowStartOrderHom_apply {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (hn : 0 < n) (l : Fin n) :
    (sepRowStartOrderHom hxy hc hn).1 l = sepRowStart c x l := by rfl

/-- Bundled monotone map `Fin (numPosCosts c) →o Fin n` given by `sepColEnd c x hn`. -/
noncomputable def sepColEndOrderHom {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) : Fin (numPosCosts c) →o Fin n where
  toFun := sepColEnd c x hn
  monotone' := sepColEnd_monotone hxy hn

/-- Definitional equation for `sepColEndOrderHom`. -/
lemma sepColEndOrderHom_def {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) :
    sepColEndOrderHom hxy hn =
      { toFun := sepColEnd c x hn, monotone' := sepColEnd_monotone hxy hn } := by rfl

/-- Coordinate evaluation of `sepColEndOrderHom`. -/
@[simp, grind =]
lemma coe_sepColEndOrderHom_apply {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hn : 0 < n) (h : Fin (numPosCosts c)) :
    sepColEndOrderHom hxy hn h = sepColEnd c x hn h := by rfl

/-- Under `OrderHom.pointedZeroFinEquiv`, bundled `sepRowStart` maps directly to bundled
`sepColEnd`. -/
theorem pointedZeroFinEquiv_sepRowStart_eq {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j)
    (hn : 0 < n) :
    OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn (sepRowStartOrderHom hxy hc hn) =
      sepColEndOrderHom hxy hn := by
  refine DFunLike.ext _ _ fun h ↦ le_antisymm ?_ ?_
  · exact (sepRowStart_le_iff_le_sepColEnd hxy hc hn _ h).mp
      ((OrderHom.pointedZeroFinEquiv_le_iff hn (sepRowStartOrderHom hxy hc hn) _ h).mpr le_rfl)
  · exact (OrderHom.pointedZeroFinEquiv_le_iff hn (sepRowStartOrderHom hxy hc hn) _ h).mp
      ((sepRowStart_le_iff_le_sepColEnd hxy hc hn _ h).mpr le_rfl)

/-! ### 2. Algorithm 4 separation RHS, dual equality, and cut soundness -/

/-- Right-hand side `RHS` computed by Algorithm 4 for `(mDOMP_{sB1})` at integer vector `x`. -/
noncomputable def sepRhsB1 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  staircaseBendersCut c (uB1 c lam (sepRowStart c x)) (vB1 c lam (sepRowStart c x))
    (x, fun _ ↦ 0)

/-- Unapplied definitional equation for `sepRhsB1`. -/
lemma sepRhsB1_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    sepRhsB1 c lam = fun x ↦ staircaseBendersCut c (uB1 c lam (sepRowStart c x))
      (vB1 c lam (sepRowStart c x)) (x, fun _ ↦ 0) := by rfl

/-- Pointwise evaluation of `sepRhsB1`. -/
@[simp, grind =]
lemma sepRhsB1_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    sepRhsB1 c lam x = staircaseBendersCut c (uB1 c lam (sepRowStart c x))
      (vB1 c lam (sepRowStart c x)) (x, fun _ ↦ 0) := by rfl

/-- `sepRhsB1 c lam x` agrees with `staircaseBendersCut` at `(x, y)` for any `y : Fin n → ℝ`. -/
theorem sepRhsB1_eq_staircaseBendersCut {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    sepRhsB1 c lam x =
      staircaseBendersCut c (uB1 c lam (sepRowStart c x)) (vB1 c lam (sepRowStart c x))
        (x, y) := by
  simp [sepRhsB1_apply, staircaseBendersCut_apply]

/-- Right-hand side `RHS` computed by Algorithm 4 for `(mDOMP_{sB2})` at integer vector `x`. -/
noncomputable def sepRhsB2 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) : ℝ :=
  staircaseBendersCut c (uB2 c lam (sepColEnd c x hn)) (vB2 c lam (sepColEnd c x hn))
    (x, fun _ ↦ 0)

/-- Unapplied definitional equation for `sepRhsB2`. -/
lemma sepRhsB2_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    sepRhsB2 c lam x = fun hn ↦ staircaseBendersCut c (uB2 c lam (sepColEnd c x hn))
      (vB2 c lam (sepColEnd c x hn)) (x, fun _ ↦ 0) := by rfl

/-- Pointwise evaluation of `sepRhsB2`. -/
@[simp, grind =]
lemma sepRhsB2_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    sepRhsB2 c lam x hn = staircaseBendersCut c (uB2 c lam (sepColEnd c x hn))
      (vB2 c lam (sepColEnd c x hn)) (x, fun _ ↦ 0) := by rfl

/-- `sepRhsB2 c lam x hn` agrees with `staircaseBendersCut` at `(x, y)` for any
`y : Fin n → ℝ`. -/
theorem sepRhsB2_eq_staircaseBendersCut {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) (y : Fin n → ℝ) :
    sepRhsB2 c lam x hn =
      staircaseBendersCut c (uB2 c lam (sepColEnd c x hn)) (vB2 c lam (sepColEnd c x hn))
        (x, y) := by
  simp [sepRhsB2_apply, staircaseBendersCut_apply]

/-- Cut-violation test `θ < RHS - ε` of Algorithm 4 (`cut_separation_algo`). -/
def sepShouldAddCut (theta rhs eps : ℝ) : Prop := theta < rhs - eps

/-- Definitional equation for `sepShouldAddCut`. -/
lemma sepShouldAddCut_def (theta rhs eps : ℝ) :
    sepShouldAddCut theta rhs eps = (theta < rhs - eps) := by rfl

/-- Logical characterization of `sepShouldAddCut`. -/
@[simp, grind =]
lemma sepShouldAddCut_iff {theta rhs eps : ℝ} :
    sepShouldAddCut theta rhs eps ↔ theta < rhs - eps := by rfl

/-- Whenever `c ≥ 0` and `x ≥ 0`, `sepRhsB1 c lam x` equals
`bendersCutB1 c lam (sepRowStart c x) x`. -/
theorem sepRhsB1_eq_bendersCutB1_of_nonneg {n : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hx : ∀ i j, 0 ≤ x i j) (lam : Fin n → ℝ) :
    sepRhsB1 c lam x = bendersCutB1 c lam (sepRowStart c x) x := by
  rw [sepRhsB1_apply]
  exact staircaseBendersCut_uB1_vB1 hc lam (fun hn ↦ sepRowStart_zero_of_nonneg hx hn) x _

/-- For `(x, y) ∈ pMedianIntSet p c` and `c ≥ 0`, `sepRhsB1 c lam x` equals
`bendersCutB1 c lam (sepRowStart c x) x`. -/
theorem sepRhsB1_eq_bendersCutB1 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) :
    sepRhsB1 c lam x = bendersCutB1 c lam (sepRowStart c x) x :=
  sepRhsB1_eq_bendersCutB1_of_nonneg hc
    (fun i j ↦ ((mem_pMedianPolytope_iff.mp (mem_pMedianIntSet_iff.mp hxy).1).1 i j).1) lam

/-- For `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`, `Antitone lam`), `sepRhsB1 c lam x`
attains the exact DOMP objective `dompCombObj c lam (openedFacilities y)`. -/
theorem sepRhsB1_eq_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {lam y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    sepRhsB1 c lam x =
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  rw [sepRhsB1_eq_bendersCutB1 hxy hc lam]
  have hfun : sepRowStart c x =
      nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (Nat.succ_pos (numPosCosts c)) := funext (sepRowStart_eq_nwRowStart hxy hc)
  rw [hfun]
  exact bendersCutB1_nwRowStart_eq_dompCombObj hxy hp hc hlam

/-- For `c ≥ 0` and `0 < n`, `sepRhsB2 c lam x hn` equals
`bendersCutB2 c lam (sepColEnd c x hn) x`. -/
theorem sepRhsB2_eq_bendersCutB2 {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    sepRhsB2 c lam x hn = bendersCutB2 c lam (sepColEnd c x hn) x := by
  rw [sepRhsB2_apply]
  exact staircaseBendersCut_uB2_vB2 hc lam (sepColEnd c x hn) x _

/-- For `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`, `Antitone lam`), `sepRhsB2` attains the
exact DOMP objective `dompCombObj c lam (openedFacilities y)`. -/
theorem sepRhsB2_eq_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {lam y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    sepRhsB2 c lam x (pos_of_mem_pMedianIntSet hxy hp) =
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  rw [sepRhsB2_eq_bendersCutB2 hc lam x (pos_of_mem_pMedianIntSet hxy hp)]
  have hfun : sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp) =
      fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) ⟨k.val, by omega⟩ :=
    funext fun k ↦ sepColEnd_eq_nwColEnd hxy hp hc k
  rw [hfun]
  exact bendersCutB2_nwColEnd_eq_dompCombObj hxy hp hc hlam

private lemma uB1_vB1_sepRowStart_eq_dualForward {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (lam : Fin n → ℝ) :
    uB1 c lam (sepRowStart c x) =
      (dualForward (staircaseCostMatrix c lam) (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) (Nat.succ_pos (numPosCosts c))).1 ∧
    vB1 c lam (sepRowStart c x) =
      (dualForward (staircaseCostMatrix c lam) (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) (Nat.succ_pos (numPosCosts c))).2 := by
  have hn := pos_of_mem_pMedianIntSet hxy hp
  have hq := Nat.succ_pos (numPosCosts c)
  have hs : ∀ _ : Fin n, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hd := costLevelDemand_nonneg hxy
  have hmass := sum_ones_eq_sum_costLevelDemand hc hxy
  have hfun : sepRowStart c x =
      nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hq :=
    funext (sepRowStart_eq_nwRowStart hxy hc)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · ext l
    rw [uB1_eq_uFormula, ← dualForward_fst_eq (staircaseCostMatrix c lam) hn hq hs hd hmass l]
  · ext h
    rw [vB1_eq_vFormula c lam (nwRowStart_zero _ _ hn hq) h,
      ← dualForward_snd_eq (staircaseCostMatrix c lam) hn hq hs hd hmass h]

private lemma uB2_vB2_sepColEnd_eq_dualForwardInitV {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (lam : Fin n → ℝ) :
    uB2 c lam (sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp)) =
      (dualForwardWithInitV (staircaseCostMatrix c lam) (fun _ : Fin n ↦ (1 : ℝ))
        (costLevelDemand c x) (pos_of_mem_pMedianIntSet hxy hp)
        (Nat.succ_pos (numPosCosts c)) 0).1 ∧
    vB2 c lam (sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp)) =
      (dualForwardWithInitV (staircaseCostMatrix c lam) (fun _ : Fin n ↦ (1 : ℝ))
        (costLevelDemand c x) (pos_of_mem_pMedianIntSet hxy hp)
        (Nat.succ_pos (numPosCosts c)) 0).2 := by
  have hn := pos_of_mem_pMedianIntSet hxy hp
  have hq := Nat.succ_pos (numPosCosts c)
  have hs : ∀ _ : Fin n, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hd := costLevelDemand_nonneg hxy
  have hmass := sum_ones_eq_sum_costLevelDemand hc hxy
  have hfun : sepColEnd c x hn =
      fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hn ⟨k.val, by omega⟩ :=
    funext fun k ↦ sepColEnd_eq_nwColEnd hxy hp hc k
  rw [hfun]
  refine ⟨?_, ?_⟩
  · ext l
    rw [uB2_eq_uAltFormula]
    exact (dualForwardInitV_fst_eq (staircaseCostMatrix c lam) hn hq hs hd hmass l).symm
  · ext h
    rw [vB2_eq_vAltFormula]
    exact (dualForwardInitV_snd_eq (staircaseCostMatrix c lam) hn hq hs hd hmass h).symm

/-- Row dual potentials coincide on Algorithm 4 separation indices:
`uB1 c lam (sepRowStart c x) = uB2 c lam (sepColEnd c x hn)`. -/
theorem uB1_sepRowStart_eq_uB2_sepColEnd {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (lam : Fin n → ℝ) :
    uB1 c lam (sepRowStart c x) =
      uB2 c lam (sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp)) := by
  have hn := pos_of_mem_pMedianIntSet hxy hp
  have hq := Nat.succ_pos (numPosCosts c)
  have hshift := (dualForwardInitV_zero_eq_dualForward_shift (staircaseCostMatrix c lam) hn hq
    (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy) (sum_ones_eq_sum_costLevelDemand hc hxy)).1
  have h0 : staircaseCostMatrix c lam ⟨0, hn⟩ ⟨0, hq⟩ = 0 := by
    rw [staircaseCostMatrix_apply]
    change lam ⟨0, hn⟩ * costLevel c 0 = 0
    rw [costLevel_zero, mul_zero]
  rw [(uB1_vB1_sepRowStart_eq_dualForward hxy hp hc lam).1,
    (uB2_vB2_sepColEnd_eq_dualForwardInitV hxy hp hc lam).1]
  ext l
  rw [hshift.1 l, h0, add_zero]

/-- Column dual potentials coincide on Algorithm 4 separation indices:
`vB1 c lam (sepRowStart c x) = vB2 c lam (sepColEnd c x hn)`. -/
theorem vB1_sepRowStart_eq_vB2_sepColEnd {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (lam : Fin n → ℝ) :
    vB1 c lam (sepRowStart c x) =
      vB2 c lam (sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp)) := by
  have hn := pos_of_mem_pMedianIntSet hxy hp
  have hq := Nat.succ_pos (numPosCosts c)
  have hshift := (dualForwardInitV_zero_eq_dualForward_shift (staircaseCostMatrix c lam) hn hq
    (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy) (sum_ones_eq_sum_costLevelDemand hc hxy)).1
  have h0 : staircaseCostMatrix c lam ⟨0, hn⟩ ⟨0, hq⟩ = 0 := by
    rw [staircaseCostMatrix_apply]
    change lam ⟨0, hn⟩ * costLevel c 0 = 0
    rw [costLevel_zero, mul_zero]
  rw [(uB1_vB1_sepRowStart_eq_dualForward hxy hp hc lam).2,
    (uB2_vB2_sepColEnd_eq_dualForwardInitV hxy hp hc lam).2]
  ext h
  rw [hshift.2 h, h0, sub_zero]

/-- Both Algorithm 4 implementations produce the exact same right-hand side `RHS`. -/
theorem sepRhsB1_eq_sepRhsB2 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (lam : Fin n → ℝ) :
    sepRhsB1 c lam x = sepRhsB2 c lam x (pos_of_mem_pMedianIntSet hxy hp) := by
  rw [sepRhsB1_apply, sepRhsB2_apply, uB1_sepRowStart_eq_uB2_sepColEnd hxy hp hc lam,
    vB1_sepRowStart_eq_vB2_sepColEnd hxy hp hc lam]

/-- The separated row-indexed cut `bendersCutB1 c lam (sepRowStart c x)` is a valid
`Optimization.IsBendersCut` on `pMedianIntSet p c`. -/
theorem isBendersCut_sepB1 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) {lam : Fin n → ℝ}
    (hlam : Antitone lam) :
    Optimization.IsBendersCut (pMedianIntSet p c)
      (staircaseSubproblemVal c lam ∘ Prod.fst)
      (fun xy ↦ bendersCutB1 c lam (sepRowStart c x) xy.1) :=
  isBendersCut_bendersCutB1 hc hlam fun hn ↦ sepRowStart_zero hxy hn

/-- The separated column-indexed cut `bendersCutB2 c lam (sepColEnd c x hn)` is a valid
`Optimization.IsBendersCut` on `pMedianIntSet p c`. -/
theorem isBendersCut_sepB2 {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {lam : Fin n → ℝ} (hlam : Antitone lam) (x : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    Optimization.IsBendersCut (pMedianIntSet p c)
      (staircaseSubproblemVal c lam ∘ Prod.fst)
      (fun xy ↦ bendersCutB2 c lam (sepColEnd c x hn) xy.1) :=
  isBendersCut_bendersCutB2 hc hlam (sepColEnd c x hn)

/-- Correctness of Algorithm 4 cut separation for `(mDOMP_{sB1})`: whenever
`sepShouldAddCut theta (sepRhsB1 c lam x) eps` holds (`0 ≤ eps`), the separated inequality
strictly cuts off `(theta, x, y)`, refutes `MDompSB1Feasible`, and remains valid for all
feasible `(theta', x', y')`. -/
theorem cutSeparation_violated_B1 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta eps : ℝ} (hxy : (x, y) ∈ pMedianIntSet p c)
    (hc : ∀ i j, 0 ≤ c i j) (heps : 0 ≤ eps)
    (hviol : sepShouldAddCut theta (sepRhsB1 c lam x) eps) :
    theta < bendersCutB1 c lam (sepRowStart c x) x ∧
      ¬ MDompSB1Feasible p c lam theta x y ∧
      (∀ theta' x' y', MDompSB1Feasible p c lam theta' x' y' →
        bendersCutB1 c lam (sepRowStart c x) x' ≤ theta') := by
  rw [sepShouldAddCut_iff, sepRhsB1_eq_bendersCutB1 hxy hc lam] at hviol
  have hlt : theta < bendersCutB1 c lam (sepRowStart c x) x := by linarith
  let fStar : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn : 0 < n, f ⟨0, hn⟩ = 0} :=
    ⟨sepRowStart c x, sepRowStart_monotone hxy hc, fun hn ↦ sepRowStart_zero hxy hn⟩
  refine ⟨hlt, fun hfeas ↦ ?_, fun theta' x' y' hfeas' ↦ (mDompSB1Feasible_iff.mp hfeas').2 fStar⟩
  have hle := (mDompSB1Feasible_iff.mp hfeas).2 fStar
  dsimp only [fStar] at hle
  linarith

/-- Correctness of Algorithm 4 cut separation for `(mDOMP_{sB2})`: whenever
`sepShouldAddCut theta (sepRhsB2 c lam x hn) eps` holds (`0 ≤ eps`), the separated inequality
strictly cuts off `(theta, x, y)`, refutes `MDompSB2Feasible`, and remains valid for all
feasible `(theta', x', y')`. -/
theorem cutSeparation_violated_B2 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta eps : ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (heps : 0 ≤ eps)
    (hviol : sepShouldAddCut theta (sepRhsB2 c lam x (pos_of_mem_pMedianIntSet hxy hp)) eps) :
    theta < bendersCutB2 c lam (sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp)) x ∧
      ¬ MDompSB2Feasible p c lam theta x y ∧
      (∀ theta' x' y', MDompSB2Feasible p c lam theta' x' y' →
        bendersCutB2 c lam (sepColEnd c x (pos_of_mem_pMedianIntSet hxy hp)) x' ≤ theta') := by
  have hn := pos_of_mem_pMedianIntSet hxy hp
  rw [sepShouldAddCut_iff, sepRhsB2_eq_bendersCutB2 hc lam x hn] at hviol
  have hlt : theta < bendersCutB2 c lam (sepColEnd c x hn) x := by linarith
  let fStar : {f : Fin (numPosCosts c) → Fin n // Monotone f} :=
    ⟨sepColEnd c x hn, sepColEnd_monotone hxy hn⟩
  refine ⟨hlt, fun hfeas ↦ ?_, fun theta' x' y' hfeas' ↦ (mDompSB2Feasible_iff.mp hfeas').2 fStar⟩
  have hle := (mDompSB2Feasible_iff.mp hfeas).2 fStar
  dsimp only [fStar] at hle
  linarith

/-- Exact `ε = 0` separation characterization for `(mDOMP_{sB1})`: `(theta, x, y)` is feasible iff
`(x, y) ∈ pMedianIntSet p c` and Algorithm 4 does not trigger a cut at `ε = 0`. -/
theorem cutSeparation_exact_iff_B1 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta : ℝ} (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    MDompSB1Feasible p c lam theta x y ↔
      (x, y) ∈ pMedianIntSet p c ∧ ¬ sepShouldAddCut theta (sepRhsB1 c lam x) 0 := by
  constructor
  · intro hfeas
    have hxy := hfeas.mem_pMedianIntSet
    refine ⟨hxy, ?_⟩
    rw [sepShouldAddCut_iff, sub_zero, not_lt, sepRhsB1_eq_dompCombObj hxy hp hc hlam]
    exact dompCombObj_le_of_mDompSB1Feasible hfeas hp hc hlam
  · rintro ⟨hxy, hnot⟩
    rw [sepShouldAddCut_iff, sub_zero, not_lt, sepRhsB1_eq_dompCombObj hxy hp hc hlam] at hnot
    exact mDompSB1Feasible_iff.mpr
      ⟨hxy, fun f ↦ (bendersCutB1_le_dompCombObj hxy hp hc hlam f.2.2).trans hnot⟩

/-- Exact `ε = 0` separation characterization for `(mDOMP_{sB2})`: `(theta, x, y)` is feasible iff
`(x, y) ∈ pMedianIntSet p c` and Algorithm 4 does not trigger a cut at `ε = 0`. -/
theorem cutSeparation_exact_iff_B2 {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta : ℝ} (hn : 0 < n) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    MDompSB2Feasible p c lam theta x y ↔
      (x, y) ∈ pMedianIntSet p c ∧ ¬ sepShouldAddCut theta (sepRhsB2 c lam x hn) 0 := by
  constructor
  · intro hfeas
    have hxy := hfeas.mem_pMedianIntSet
    refine ⟨hxy, ?_⟩
    rw [sepShouldAddCut_iff, sub_zero, not_lt, sepRhsB2_eq_dompCombObj hxy hp hc hlam]
    exact dompCombObj_le_of_mDompSB2Feasible hfeas hp hc hlam
  · rintro ⟨hxy, hnot⟩
    rw [sepShouldAddCut_iff, sub_zero, not_lt] at hnot
    have hrhs : sepRhsB2 c lam x hn =
        dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) :=
      sepRhsB2_eq_dompCombObj hxy hp hc hlam
    rw [hrhs] at hnot
    exact mDompSB2Feasible_iff.mpr
      ⟨hxy, fun f ↦ (bendersCutB2_le_dompCombObj hxy hp hc hlam f.1).trans hnot⟩

/-! ### 3. Model-independent initialization bound for `(mDOMP_{sB1})` and `(mDOMP_{sB2})` -/

/-- The model-independent initialization bound `initLowerBound c lam` is valid for every
feasible solution of `(mDOMP_{sB1})`. -/
theorem initLowerBound_le_of_mDompSB1Feasible {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta : ℝ} (hfeas : MDompSB1Feasible p c lam theta x y)
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    initLowerBound c lam ≤ theta :=
  (initLowerBound_le_dompCombObj c lam
    (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp)).trans
    (dompCombObj_le_of_mDompSB1Feasible hfeas hp hc hlam)

/-- The model-independent initialization bound `initLowerBound c lam` is valid for every
feasible solution of `(mDOMP_{sB2})`. -/
theorem initLowerBound_le_of_mDompSB2Feasible {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta : ℝ} (hfeas : MDompSB2Feasible p c lam theta x y)
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    initLowerBound c lam ≤ theta :=
  (initLowerBound_le_dompCombObj c lam
    (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp)).trans
    (dompCombObj_le_of_mDompSB2Feasible hfeas hp hc hlam)

/-! ### 4. Non-degenerate `n = 5, p = 2` obnoxious cut-separation witness -/

/-- Non-degenerate `n = 5, p = 2` obnoxious DOMP separation witness using `lamObnoxKRange 5 2`
(`![1, 1, 0, -1, -1]`) and `ε = 1 / 100`: `theta₀ = initLowerBound c lam = -8` lies strictly
below `dompOptVal c lam 2`, triggers cut separation (`sepShouldAddCut`) for both `(mDOMP_{sB1})`
and `(mDOMP_{sB2})` at `Y₀ = {0, 1}`, renders `(theta₀, x₀, y₀)` infeasible, and becomes
feasible once `theta` is updated to `sepRhsB1 c lam x₀ = sepRhsB2 c lam x₀ _ = -5`. -/
theorem exists_obnox_cutSeparation_witness :
    let c : Matrix (Fin 5) (Fin 5) ℝ :=
      fun a b ↦ ((Int.natAbs ((a.val : ℤ) - b.val) : ℕ) : ℝ)
    let lam : Fin 5 → ℝ := lamObnoxKRange 5 2
    let Y₀ : Finset (Fin 5) := {0, 1}
    have hY₀ : Y₀.Nonempty := ⟨0, by simp [Y₀]⟩
    let x₀ : Matrix (Fin 5) (Fin 5) ℝ := canonicalAssign c Y₀ hY₀
    let y₀ : Fin 5 → ℝ := indicatorVec Y₀
    let theta₀ : ℝ := initLowerBound c lam
    let eps : ℝ := (1 : ℝ) / 100
    (∀ i j, 0 ≤ c i j) ∧ 0 < numPosCosts c ∧ Antitone lam ∧ 0 < lam 0 ∧ lam 4 < 0 ∧
      (x₀, y₀) ∈ pMedianIntSet 2 c ∧
      theta₀ = -8 ∧
      theta₀ < dompOptVal c lam 2 ∧
      sepRhsB1 c lam x₀ = -5 ∧
      sepRhsB2 c lam x₀ (by decide) = -5 ∧
      sepShouldAddCut theta₀ (sepRhsB1 c lam x₀) eps ∧
      sepShouldAddCut theta₀ (sepRhsB2 c lam x₀ (by decide)) eps ∧
      ¬ MDompSB1Feasible 2 c lam theta₀ x₀ y₀ ∧
      ¬ MDompSB2Feasible 2 c lam theta₀ x₀ y₀ ∧
      MDompSB1Feasible 2 c lam (sepRhsB1 c lam x₀) x₀ y₀ ∧
      MDompSB2Feasible 2 c lam (sepRhsB2 c lam x₀ (by decide)) x₀ y₀ ∧
      (∀ h : Fin (numPosCosts c),
        ((sepColEnd c x₀ (by decide) h).val + 1 : ℝ) =
          min (1 + ∑ k ∈ Finset.Iic h.castSucc, costLevelDemand c x₀ k) (5 : ℝ)) := by
  intro c lam Y₀ hY₀ x₀ y₀ theta₀ eps
  obtain ⟨hc, ⟨hinit, hgap, _⟩, _⟩ := initLowerBound_strict_gap_witness
  have hnumPos : 0 < numPosCosts c := by
    rw [numPosCosts_def, Finset.card_pos]
    exact ⟨1, mem_posCostFinset_iff.mpr ⟨⟨0, 1, by simp [c]⟩, zero_lt_one⟩⟩
  have hlam : Antitone lam := antitone_lamObnoxKRange 5 2
  have hlam0 : 0 < lam 0 := by simp [lam]
  have hlam4 : lam 4 < 0 := by simp [lam]
  have hcard₀ : Y₀.card = 2 := by decide
  have hxy₀ : (x₀, y₀) ∈ pMedianIntSet 2 c := canonicalAssign_mem_pMedianIntSet c hY₀ hcard₀
  have ha : allocCost c Y₀ hY₀ = ![0, 0, 1, 2, 3] := by
    ext i
    refine le_antisymm ?_ ?_
    · fin_cases i
      · exact (allocCost_le c hY₀ 0 (j := 0) (by simp [Y₀])).trans_eq (by simp [c])
      · exact (allocCost_le c hY₀ 1 (j := 1) (by simp [Y₀])).trans_eq (by simp [c])
      · exact (allocCost_le c hY₀ 2 (j := 1) (by simp [Y₀])).trans_eq (by simp [c]; norm_num)
      · exact (allocCost_le c hY₀ 3 (j := 1) (by simp [Y₀])).trans_eq (by simp [c]; norm_num)
      · exact (allocCost_le c hY₀ 4 (j := 1) (by simp [Y₀])).trans_eq (by simp [c]; norm_num)
    · rw [le_allocCost_iff]
      intro j hj
      have hj' : j = 0 ∨ j = 1 := by simpa [Y₀] using hj
      fin_cases i <;> rcases hj' with rfl | rfl <;> simp [c] <;> norm_num
  have ha_mono : Monotone (allocCost c Y₀ hY₀) := by
    rw [ha]
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    norm_num
  have hobj₀ : dompCombObj c lam (openedFacilities y₀)
      (openedFacilities_nonempty hxy₀ (by decide)) = -5 := by
    have hop : openedFacilities y₀ = Y₀ := openedFacilities_indicatorVec Y₀
    have hcomb : dompCombObj c lam (openedFacilities y₀)
        (openedFacilities_nonempty hxy₀ (by decide)) = dompCombObj c lam Y₀ hY₀ := by
      simp only [dompCombObj_apply, allocCost_def, hop]
    rw [hcomb, dompCombObj_apply, orderedMedianFun_of_monotone _ ha_mono, ha, Fin.sum_univ_five]
    simp [lam, lamObnoxKRange_apply]
    norm_num
  have hrhs1 : sepRhsB1 c lam x₀ = -5 :=
    (sepRhsB1_eq_dompCombObj hxy₀ (by decide) hc hlam).trans hobj₀
  have hrhs2 : sepRhsB2 c lam x₀ (by decide) = -5 :=
    (sepRhsB2_eq_dompCombObj hxy₀ (by decide) hc hlam).trans hobj₀
  have hviol1 : sepShouldAddCut theta₀ (sepRhsB1 c lam x₀) eps := by
    rw [sepShouldAddCut_iff, hrhs1]
    dsimp [theta₀, eps]
    linarith
  have hviol2 : sepShouldAddCut theta₀ (sepRhsB2 c lam x₀ (by decide)) eps := by
    rw [sepShouldAddCut_iff, hrhs2]
    dsimp [theta₀, eps]
    linarith
  have hcut1 := cutSeparation_violated_B1 hxy₀ hc (by norm_num [eps]) hviol1
  have hcut2 := cutSeparation_violated_B2 hxy₀ (by decide) hc (by norm_num [eps]) hviol2
  have hfeas1 : MDompSB1Feasible 2 c lam (sepRhsB1 c lam x₀) x₀ y₀ :=
    (cutSeparation_exact_iff_B1 (by decide) hc hlam).mpr
      ⟨hxy₀, by rw [sepShouldAddCut_iff, sub_zero]; exact lt_irrefl _⟩
  have hfeas2 : MDompSB2Feasible 2 c lam (sepRhsB2 c lam x₀ (by decide)) x₀ y₀ :=
    (cutSeparation_exact_iff_B2 (by decide) (by decide) hc hlam).mpr
      ⟨hxy₀, by rw [sepShouldAddCut_iff, sub_zero]; exact lt_irrefl _⟩
  exact ⟨hc, hnumPos, hlam, hlam0, hlam4, hxy₀, hinit, hgap, hrhs1, hrhs2, hviol1, hviol2,
    hcut1.2.1, hcut2.2.1, hfeas1, hfeas2, fun h ↦ sepColEnd_val_add_one_eq_min hxy₀ (by decide) h⟩

end Papers.arxiv_2602_15151
