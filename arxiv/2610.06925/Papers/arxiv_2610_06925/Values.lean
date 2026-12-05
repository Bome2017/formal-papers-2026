module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Removing $m$ from $m$-pile
   Divisor Nim", arXiv:2610.06925 (v1), https://arxiv.org/abs/2610.06925. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06925.Basic
public import Mathlib.Data.Nat.Log

/-!
# Bounding Sprague--Grundy Values in $m$-Pile Divisor Nim

This module formalizes Section 2 of the paper, proving the heap-count-independent Sprague--Grundy
upper bound `g(P) ≤ 2 * minHeap P + Nat.log 2 (minHeap P)` and its descendant variant.

## Main declarations

- `Papers.«arxiv-2610.06925».morisawa_outcome_criterion`: Morisawa's P-position characterization
  `grundy P = 0 ↔ Even (minDepthCount P)` for valid boards (`\label{prop:halving,eq:outcome}`),
  and outcome preservation under common halving (`grundy_eq_zero_map_div_two`).
- `Papers.«arxiv-2610.06925».oddHeap_outcome_and_value`: exact outcomes and exact `0`/`1`
  evaluations for boards with odd heaps (`\label{lem:odd}`).
- `Papers.«arxiv-2610.06925».grundy_le_add_one_of_odd_mem_le`: starting bound `g(P) ≤ H + 1` when
  `P` contains an odd heap and a heap `≤ H` (`\label{lem:base}`).
- `Papers.«arxiv-2610.06925».sgDepthBound`: depth-indexed bound `U_k(H)` (`\label{eq:recursion}`,
  `\label{eq:B}`).
- `Papers.«arxiv-2610.06925».grundy_le_sgDepthBound`,
  `Papers.«arxiv-2610.06925».grundy_le_sgDepthBound_refined`: main recursive SG bound and its
  refinement when `minDepthCount P` is odd and at least `3` (`\label{thm:bound,eq:refined}`).
- `Papers.«arxiv-2610.06925».closedBound`, `Papers.«arxiv-2610.06925».sgCeiling`,
  `Papers.«arxiv-2610.06925».grundy_le_closedBound`,
  `Papers.«arxiv-2610.06925».grundy_le_sgCeiling`: closed-form and logarithmic bounds
  `U(h_min, k)` and `C(h_min)` (`\label{cor:closed,eq:closed}`).
- `Papers.«arxiv-2610.06925».grundy_le_sgCeiling_maxHeap_of_reflTransGen`: descendant bound
  `g(R) ≤ C(maxHeap P)` (`\label{prop:descendantbound,eq:descendantbound}`).

## Source correspondence

- `Removing_m_from_m_Pile_Divisor_Nim.tex` (`arXiv:2610.06925v1`):
  - `\label{lem:odd}`, `\label{lem:base}`, `\label{eq:smallremoval}`: `oddHeap_outcome_and_value`,
    `le_of_fixedStep_of_mem_le`, `grundy_le_add_one_of_odd_mem_le`.
  - `\label{prop:halving}`, `\label{eq:outcome}`: `morisawa_outcome_criterion`,
    `grundy_eq_zero_map_div_two`.
  - `\label{eq:recursion}`, `\label{thm:bound}`, `\label{eq:refined}`: `sgDepthBound`,
    `grundy_le_sgDepthBound`, `grundy_le_sgDepthBound_refined`.
  - `\label{eq:B}`, `\label{cor:closed}`, `\label{eq:closed}`, `\label{tab:examplebound}`:
    `sgDepthBound_eq_sum`, `closedBound`, `sgCeiling`, `grundy_le_closedBound`,
    `grundy_le_closedBound_refined`, `grundy_le_sgCeiling`, `example_bound_table_four`.
  - `\label{prop:descendantbound}`, `\label{eq:descendantbound}`:
    `grundy_le_sgCeiling_maxHeap_of_reflTransGen`.
-/

public section

namespace Papers.arxiv_2610_06925

open Finset

private lemma mex_le_card_of_subset_finset {s : Set ℕ} {hs : s.Finite} {F : Finset ℕ}
    (hsub : ∀ n ∈ s, n ∈ F) : Nat.mex s hs ≤ F.card := by
  have hnot : ¬ Finset.range (F.card + 1) ⊆ F := by
    intro hle
    have := Finset.card_le_card hle
    rw [Finset.card_range] at this
    omega
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨x, hxrange, hxF⟩
  have hx_le : x ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hxrange)
  have hxs : x ∉ s := fun hxs ↦ hxF (hsub x hxs)
  exact (Nat.mex_le_of_notMem hxs).trans hx_le

/-! ### 1. Morisawa's outcome criterion via Berge kernels -/

private lemma add_singleton_erase (B : Multiset ℕ) (h : ℕ) : (B + {h}).erase h = B := by
  rw [add_comm]
  exact Multiset.erase_cons_head h B

private lemma filter_heapDepth_singleton_pos {h k : ℕ} (hk : heapDepth h = k) :
    ({h} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = {h} := by
  change Multiset.filter (fun z ↦ heapDepth z = k) (h ::ₘ 0) = h ::ₘ 0
  rw [Multiset.filter_cons_of_pos (p := fun z ↦ heapDepth z = k) 0 hk, Multiset.filter_zero]

private lemma filter_heapDepth_singleton_neg {h k : ℕ} (hk : heapDepth h ≠ k) :
    ({h} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = 0 := by
  change Multiset.filter (fun z ↦ heapDepth z = k) (h ::ₘ 0) = 0
  rw [Multiset.filter_cons_of_neg (p := fun z ↦ heapDepth z = k) 0 hk, Multiset.filter_zero]

private lemma heapDepth_two_pow (k : ℕ) : heapDepth (2 ^ k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', heapDepth_two_mul (by positivity), ih]

private lemma minDepthCount_fixedStep_of_two_le {P Q : Multiset ℕ} {d : ℕ}
    (hP : IsValidBoard P) (h2 : 2 ≤ minDepthCount P)
    (hstep : FixedStep P d Q) (hd_ge : minDepth P ≤ heapDepth d) :
    heapDepth d = minDepth P ∧ minDepth Q = minDepth P ∧
      (minDepthCount Q = minDepthCount P - 1 ∨ minDepthCount Q = minDepthCount P + 1) := by
  rw [fixedStep_iff] at hstep
  rcases hstep with ⟨h, B, rfl, hh, hd1, hdh, hdvd, rfl⟩
  set k := minDepth (B + {h})
  have hk_def : minDepth (B + {h}) = k := rfl
  have hB_ge : ∀ y ∈ B, k ≤ heapDepth y := fun y hy ↦
    minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy))
  have hh_ge : k ≤ heapDepth h :=
    minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h)))
  have hexB : ∃ y₀ ∈ B, heapDepth y₀ = k := by
    by_contra! hno
    have hfilt : B.filter (fun y ↦ heapDepth y = k) = 0 := Multiset.filter_eq_nil.mpr hno
    have hle1 : minDepthCount (B + {h}) ≤ 1 := by
      rw [minDepthCount_def, hk_def, Multiset.filter_add, Multiset.card_add, hfilt,
        Multiset.card_zero, zero_add]
      calc (Multiset.filter (fun y ↦ heapDepth y = k) {h}).card
          ≤ ({h} : Multiset ℕ).card := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = 1 := Multiset.card_singleton h
    omega
  obtain ⟨y₀, hy₀B, hy₀k⟩ := hexB
  have hy₀_pos : 0 < y₀ := (isValidBoard_iff.mp hP) y₀ (Multiset.mem_add.mpr (Or.inl hy₀B))
  have hdk_le : heapDepth d ≤ k := by
    rw [← hy₀k, ← pow_dvd_iff_le_heapDepth hy₀_pos]
    exact (pow_heapDepth_dvd d).trans (hdvd y₀ hy₀B)
  have hdk : heapDepth d = k := le_antisymm hdk_le hd_ge
  have hcount_add :
      minDepthCount (B + {h}) =
        (B.filter (fun y ↦ heapDepth y = k)).card +
          if heapDepth h = k then 1 else 0 := by
    rw [minDepthCount_def, hk_def, Multiset.filter_add, Multiset.card_add]
    congr 1
    by_cases hhk : heapDepth h = k
    · rw [filter_heapDepth_singleton_pos hhk, Multiset.card_singleton]
      simp only [hhk, ↓reduceIte]
    · rw [filter_heapDepth_singleton_neg hhk, Multiset.card_zero]
      simp only [hhk, ↓reduceIte]
  have hB_min : minDepth B = k := by
    refine le_antisymm ((minDepth_le_of_mem hy₀B).trans_eq hy₀k) ((le_minDepth_iff ?_).mpr hB_ge)
    rintro rfl
    exact Multiset.notMem_zero y₀ hy₀B
  refine ⟨hdk, ?_⟩
  by_cases hdh_eq : d = h
  · simp only [hdh_eq, ↓reduceIte]
    have hhk : heapDepth h = k := by rw [← hdh_eq, hdk]
    simp only [hhk, ↓reduceIte] at hcount_add
    refine ⟨hB_min, Or.inl ?_⟩
    rw [minDepthCount_def, hB_min]
    omega
  · simp only [hdh_eq, ↓reduceIte]
    have hdh_lt : d < h := lt_of_le_of_ne hdh hdh_eq
    rcases eq_or_lt_of_le hh_ge with hhk | hhk_gt
    · have hd_eq_h : heapDepth h = heapDepth d := by rw [← hhk, hdk]
      have hsub_gt : k < heapDepth (h - d) := by
        rw [hhk]
        exact heapDepth_lt_sub_of_eq hd1 hdh_lt hd_eq_h
      have hQ_min : minDepth (B + {h - d}) = k := by
        refine le_antisymm ?_ ((le_minDepth_iff (by simp)).mpr fun y hy ↦ ?_)
        · exact (minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy₀B))).trans_eq hy₀k
        · rcases Multiset.mem_add.mp hy with hyB | hy_sub
          · exact hB_ge y hyB
          · rw [Multiset.mem_singleton.mp hy_sub]
            exact hsub_gt.le
      have hsub_ne : heapDepth (h - d) ≠ k := ne_of_gt hsub_gt
      refine ⟨hQ_min, Or.inl ?_⟩
      rw [minDepthCount_def, hQ_min, Multiset.filter_add, Multiset.card_add]
      have hs0 : ({h - d} : Multiset ℕ).filter (fun y ↦ heapDepth y = k) = 0 :=
        filter_heapDepth_singleton_neg hsub_ne
      simp only [hs0, Multiset.card_zero, add_zero]
      simp only [hhk.symm, ↓reduceIte] at hcount_add
      omega
    · have hdh_depth_lt : heapDepth d < heapDepth h := by rw [hdk]; exact hhk_gt
      have hsub_eq : heapDepth (h - d) = k := by
        rw [heapDepth_sub_of_lt hh hd1 hdh hdh_depth_lt, hdk]
      have hQ_min : minDepth (B + {h - d}) = k := by
        refine le_antisymm ?_ ((le_minDepth_iff (by simp)).mpr fun y hy ↦ ?_)
        · exact (minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy₀B))).trans_eq hy₀k
        · rcases Multiset.mem_add.mp hy with hyB | hy_sub
          · exact hB_ge y hyB
          · rw [Multiset.mem_singleton.mp hy_sub, hsub_eq]
      have hhk_ne : heapDepth h ≠ k := ne_of_gt hhk_gt
      refine ⟨hQ_min, Or.inr ?_⟩
      rw [minDepthCount_def, hQ_min, Multiset.filter_add, Multiset.card_add]
      have hs1 : ({h - d} : Multiset ℕ).filter (fun y ↦ heapDepth y = k) = {h - d} :=
        filter_heapDepth_singleton_pos hsub_eq
      rw [hs1, Multiset.card_singleton]
      simp only [hhk_ne, ↓reduceIte, add_zero] at hcount_add
      omega

private lemma morisawa_kernel_stable :
    ∀ ⦃P Q : Multiset ℕ⦄, IsValidBoard P → Even (minDepthCount P) →
      divisorNimDigraph.Adj P Q → ¬ Even (minDepthCount Q) := by
  intro P Q hP heven hadj
  rw [divisorNimDigraph_adj_iff] at hadj
  rcases hadj with ⟨d, hstep⟩
  have hPne : P ≠ 0 := by
    rintro rfl
    exact not_fixedStep_zero d Q hstep
  have h1le : 1 ≤ minDepthCount P := one_le_minDepthCount hPne
  have h2le : 2 ≤ minDepthCount P := by
    obtain ⟨m, hm⟩ := heven
    omega
  rcases lt_or_ge (heapDepth d) (minDepth P) with hlt | hge
  · rw [fixedStep_iff] at hstep
    rcases hstep with ⟨h, B, rfl, hh, hd1, hdh, _, rfl⟩
    have hh_ge : minDepth (B + {h}) ≤ heapDepth h :=
      minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h)))
    have hlt_h : heapDepth d < heapDepth h := lt_of_lt_of_le hlt hh_ge
    have hd_ne_h : d ≠ h := by
      rintro rfl
      exact lt_irrefl _ hlt_h
    simp only [hd_ne_h, ↓reduceIte]
    have hsub_depth : heapDepth (h - d) = heapDepth d :=
      heapDepth_sub_of_lt hh hd1 hdh hlt_h
    have hB_ge : ∀ y ∈ B, minDepth (B + {h}) ≤ heapDepth y := fun y hy ↦
      minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy))
    have hQ_min : minDepth (B + {h - d}) = heapDepth d := by
      refine le_antisymm ?_ ((le_minDepth_iff (by simp)).mpr fun y hy ↦ ?_)
      · exact (minDepth_le_of_mem
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self (h - d))))).trans_eq
          hsub_depth
      · rcases Multiset.mem_add.mp hy with hyB | hy_sub
        · exact hlt.le.trans (hB_ge y hyB)
        · rw [Multiset.mem_singleton.mp hy_sub, hsub_depth]
    have hB_filt0 : B.filter (fun y ↦ heapDepth y = heapDepth d) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro y hy
      have := hB_ge y hy
      omega
    have hQ_cnt : minDepthCount (B + {h - d}) = 1 := by
      rw [minDepthCount_def, hQ_min, Multiset.filter_add, Multiset.card_add, hB_filt0,
        Multiset.card_zero, zero_add, filter_heapDepth_singleton_pos hsub_depth,
        Multiset.card_singleton]
    rw [hQ_cnt]
    decide
  · obtain ⟨_, _, hcnt⟩ := minDepthCount_fixedStep_of_two_le hP h2le hstep hge
    obtain ⟨m, hm⟩ := heven
    intro ⟨n, hn⟩
    omega

private lemma morisawa_kernel_dominating :
    ∀ ⦃P : Multiset ℕ⦄, IsValidBoard P → ¬ Even (minDepthCount P) →
      ∃ Q : Multiset ℕ, divisorNimDigraph.Adj P Q ∧ Even (minDepthCount Q) := by
  intro P hP hnot
  have hPne : P ≠ 0 := by
    rintro rfl
    exact hnot (by simp)
  have hodd : Odd (minDepthCount P) := Nat.not_even_iff_odd.mp hnot
  obtain ⟨h₀, hh₀P, hh₀k⟩ := exists_mem_heapDepth_eq_minDepth hPne
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh₀P
  rw [← Multiset.singleton_add, add_comm] at hP hh₀k hnot hodd ⊢
  set k := minDepth (B + {h₀})
  have hk_def : minDepth (B + {h₀}) = k := rfl
  have hh₀_pos : 0 < h₀ :=
    (isValidBoard_iff.mp hP) h₀ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h₀)))
  have hB_ge : ∀ y ∈ B, k ≤ heapDepth y := fun y hy ↦
    minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy))
  have hd_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hr1 : minDepthCount (B + {h₀}) = 1
  · by_cases hB0 : B = 0
    · subst hB0
      refine ⟨0, (divisorNimDigraph_adj_iff.mpr ⟨h₀, fixedStep_iff.mpr ⟨h₀, 0, ?_, hh₀_pos, hh₀_pos,
        le_rfl, fun _ hy ↦ (Multiset.notMem_zero _ hy).elim, ?_⟩⟩), ?_⟩
      · simp
      · simp
      · simp
    · have hB_gt : ∀ y ∈ B, k < heapDepth y := by
        intro y hy
        by_contra! hle
        have hyk : heapDepth y = k := le_antisymm hle (hB_ge y hy)
        have hy_mem : y ∈ B.filter (fun z ↦ heapDepth z = k) :=
          Multiset.mem_filter.mpr ⟨hy, hyk⟩
        have hB_filt_pos : 0 < (B.filter (fun z ↦ heapDepth z = k)).card := by
          rw [Multiset.card_pos]
          intro hemp
          rw [hemp] at hy_mem
          exact Multiset.notMem_zero y hy_mem
        have hs1 : ({h₀} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = {h₀} :=
          filter_heapDepth_singleton_pos hh₀k
        have hge2 : 2 ≤ minDepthCount (B + {h₀}) := by
          rw [minDepthCount_def, hk_def, Multiset.filter_add, Multiset.card_add, hs1,
            Multiset.card_singleton]
          omega
        omega
      obtain ⟨y₁, hy₁B⟩ := Multiset.exists_mem_of_ne_zero hB0
      have hy₁_pos : 0 < y₁ := (isValidBoard_iff.mp hP) y₁ (Multiset.mem_add.mpr (Or.inl hy₁B))
      have hy₁_gt : k < heapDepth y₁ := hB_gt y₁ hy₁B
      have hpow_dvd_y₁ : 2 ^ (k + 1) ∣ y₁ :=
        (pow_dvd_iff_le_heapDepth hy₁_pos).mpr (Nat.succ_le_of_lt hy₁_gt)
      have hpow_lt_y₁ : 2 ^ k < y₁ := by
        have : 2 ^ k < 2 ^ (k + 1) := by
          rw [pow_succ]
          have := Nat.one_le_pow k 2 (by decide)
          omega
        exact lt_of_lt_of_le this (Nat.le_of_dvd hy₁_pos hpow_dvd_y₁)
      obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hy₁B
      rw [← Multiset.singleton_add] at hP hr1 hB_ge ⊢
      set d := 2 ^ k
      have hd_depth : heapDepth d = k := heapDepth_two_pow k
      have hsub_depth : heapDepth (y₁ - d) = k := by
        have hlt_y₁ : heapDepth d < heapDepth y₁ := by rw [hd_depth]; exact hy₁_gt
        rw [heapDepth_sub_of_lt hy₁_pos hd_pos hpow_lt_y₁.le hlt_y₁, hd_depth]
      have hQ_eq_ne : d ≠ y₁ := hpow_lt_y₁.ne
      refine ⟨C + {h₀} + {y₁ - d},
        divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨y₁, C + {h₀}, ?_, hy₁_pos, hd_pos,
          hpow_lt_y₁.le, fun z hz ↦ ?_, ?_⟩⟩, ?_⟩
      · simp [add_assoc, add_comm, add_left_comm]
      · rcases Multiset.mem_add.mp hz with hzC | hzh₀
        · have hz_mem : z ∈ {y₁} + C := Multiset.mem_add.mpr (Or.inr hzC)
          have hz_pos : 0 < z :=
            (isValidBoard_iff.mp hP) z (Multiset.mem_add.mpr (Or.inl hz_mem))
          exact (pow_dvd_iff_le_heapDepth hz_pos).mpr (hB_ge z hz_mem)
        · rw [Multiset.mem_singleton.mp hzh₀]
          exact (pow_dvd_iff_le_heapDepth hh₀_pos).mpr hh₀k.ge
      · simp [hQ_eq_ne]
      · have hC_gt : ∀ z ∈ C, k < heapDepth z := fun z hz ↦
          hB_gt z (Multiset.mem_cons_of_mem hz)
        have hQ_min : minDepth (C + {h₀} + {y₁ - d}) = k := by
          refine le_antisymm ?_ ((le_minDepth_iff (by simp)).mpr fun z hz ↦ ?_)
          · exact (minDepth_le_of_mem
              (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))).trans_eq hsub_depth
          · rcases Multiset.mem_add.mp hz with hzCh | hzsub
            · rcases Multiset.mem_add.mp hzCh with hzC | hzh₀
              · exact (hC_gt z hzC).le
              · rw [Multiset.mem_singleton.mp hzh₀, hh₀k]
            · rw [Multiset.mem_singleton.mp hzsub, hsub_depth]
        have hC_nil : C.filter (fun z ↦ heapDepth z = k) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro z hz
          exact ne_of_gt (hC_gt z hz)
        have hs_h₀ : ({h₀} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = {h₀} :=
          filter_heapDepth_singleton_pos hh₀k
        have hs_sub : ({y₁ - d} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = {y₁ - d} :=
          filter_heapDepth_singleton_pos hsub_depth
        have hQ_cnt : minDepthCount (C + {h₀} + {y₁ - d}) = 2 := by
          rw [minDepthCount_def, hQ_min, Multiset.filter_add, Multiset.filter_add,
            Multiset.card_add, Multiset.card_add, hC_nil, hs_h₀, hs_sub,
            Multiset.card_zero, Multiset.card_singleton, Multiset.card_singleton]
        rw [hQ_cnt]
        decide
  · have h3le : 3 ≤ minDepthCount (B + {h₀}) := by
      rcases hodd with ⟨m, hm⟩
      omega
    set d := 2 ^ k
    have hd_le_h₀ : d ≤ h₀ :=
      Nat.le_of_dvd hh₀_pos ((pow_dvd_iff_le_heapDepth hh₀_pos).mpr hh₀k.ge)
    have hd_depth : heapDepth d = k := heapDepth_two_pow k
    have hcount_add :
        minDepthCount (B + {h₀}) = (B.filter (fun y ↦ heapDepth y = k)).card + 1 := by
      rw [minDepthCount_def, hk_def, Multiset.filter_add, Multiset.card_add,
        filter_heapDepth_singleton_pos hh₀k, Multiset.card_singleton]
    have hB_cnt_ge2 : 2 ≤ (B.filter (fun y ↦ heapDepth y = k)).card := by omega
    have hB_ne : B ≠ 0 := by
      rintro rfl
      simp at hB_cnt_ge2
    have hexB : ∃ y₀ ∈ B, heapDepth y₀ = k := by
      by_contra! hno
      have : B.filter (fun y ↦ heapDepth y = k) = 0 := Multiset.filter_eq_nil.mpr hno
      rw [this, Multiset.card_zero] at hB_cnt_ge2
      omega
    obtain ⟨y₀, hy₀B, hy₀k⟩ := hexB
    have hB_min : minDepth B = k :=
      le_antisymm ((minDepth_le_of_mem hy₀B).trans_eq hy₀k) ((le_minDepth_iff hB_ne).mpr hB_ge)
    refine ⟨if d = h₀ then B else B + {h₀ - d},
      divisorNimDigraph_adj_iff.mpr ⟨d, fixedStep_iff.mpr ⟨h₀, B, rfl, hh₀_pos, hd_pos,
        hd_le_h₀, fun z hz ↦ ?_, rfl⟩⟩, ?_⟩
    · have hz_pos : 0 < z := (isValidBoard_iff.mp hP) z (Multiset.mem_add.mpr (Or.inl hz))
      exact (pow_dvd_iff_le_heapDepth hz_pos).mpr (hB_ge z hz)
    · by_cases hd_eq : d = h₀
      · simp only [hd_eq, ↓reduceIte]
        have hQ_cnt : minDepthCount B = minDepthCount (B + {h₀}) - 1 := by
          rw [minDepthCount_def, hB_min, hcount_add]
          omega
        rw [hQ_cnt]
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩
      · simp only [hd_eq, ↓reduceIte]
        have hd_lt_h₀ : d < h₀ := lt_of_le_of_ne hd_le_h₀ hd_eq
        have hsub_gt : k < heapDepth (h₀ - d) := by
          have : heapDepth h₀ = heapDepth d := by rw [hh₀k, hd_depth]
          rw [← hh₀k]
          exact heapDepth_lt_sub_of_eq hd_pos hd_lt_h₀ this
        have hQ_min : minDepth (B + {h₀ - d}) = k := by
          refine le_antisymm ?_ ((le_minDepth_iff (by simp)).mpr fun z hz ↦ ?_)
          · exact (minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy₀B))).trans_eq hy₀k
          · rcases Multiset.mem_add.mp hz with hzB | hzsub
            · exact hB_ge z hzB
            · rw [Multiset.mem_singleton.mp hzsub]
              exact hsub_gt.le
        have hs0 : ({h₀ - d} : Multiset ℕ).filter (fun z ↦ heapDepth z = k) = 0 :=
          filter_heapDepth_singleton_neg (ne_of_gt hsub_gt)
        have hQ_cnt : minDepthCount (B + {h₀ - d}) = minDepthCount (B + {h₀}) - 1 := by
          rw [minDepthCount_def, hQ_min, Multiset.filter_add, Multiset.card_add, hs0,
            Multiset.card_zero, add_zero, hcount_add]
          omega
        rw [hQ_cnt]
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩

/-- **Morisawa's outcome criterion** (`\label{prop:halving,eq:outcome}`): a valid position `P` has
SG value `0` (is a P-position) if and only if the number of heaps at minimum 2-adic depth
`minDepthCount P` is even. -/
theorem morisawa_outcome_criterion {P : Multiset ℕ} (hP : IsValidBoard P) :
    grundy P = 0 ↔ Even (minDepthCount P) := by
  rw [grundy_eq_zero_iff_isPPosition]
  exact Digraph.isPPosition_iff_of_invariant divisorNim_wellFounded_flip
    (fun _ _ h hstep ↦ IsValidBoard.of_adj h hstep) morisawa_kernel_stable
    morisawa_kernel_dominating hP

/-- A valid position `P` is winning (`0 < grundy P`) if and only if `minDepthCount P` is odd. -/
theorem grundy_pos_iff_odd_minDepthCount {P : Multiset ℕ} (hP : IsValidBoard P) :
    0 < grundy P ↔ Odd (minDepthCount P) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, morisawa_outcome_criterion hP, Nat.not_even_iff_odd]

/-- **Outcome preservation under common halving** (`\label{prop:halving}`): dividing all heaps
of an all-even valid nonempty board by `2` preserves its winning/losing outcome. -/
theorem grundy_eq_zero_map_div_two {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0)
    (heven : ∀ h ∈ P, Even h) : grundy (P.map (· / 2)) = 0 ↔ grundy P = 0 := by
  have hP2 : IsValidBoard (P.map (· / 2)) := hP.map_div_two heven
  have hk : 1 ≤ minDepth P := (one_le_minDepth_iff hP hne).mpr heven
  rw [morisawa_outcome_criterion hP2, morisawa_outcome_criterion hP,
    minDepthCount_map_div_two hP hne hk]

/-! ### 2. Odd heaps and the starting bound -/

/-- Outcome characterization for boards containing an odd heap (`\label{lem:odd}`). -/
theorem grundy_eq_zero_iff_even_oddHeapCount {P : Multiset ℕ} (hP : IsValidBoard P)
    (hodd : ∃ h ∈ P, Odd h) : grundy P = 0 ↔ Even (oddHeapCount P) := by
  have hne : P ≠ 0 := by
    obtain ⟨h, hh, _⟩ := hodd
    rintro rfl
    exact Multiset.notMem_zero h hh
  have hk0 : minDepth P = 0 := (minDepth_eq_zero_iff hP hne).mpr hodd
  rw [morisawa_outcome_criterion hP, minDepthCount_eq_oddHeapCount_of_minDepth_zero hP hk0]

/-- Winning characterization for boards containing an odd heap (`\label{lem:odd}`). -/
theorem grundy_pos_iff_odd_oddHeapCount {P : Multiset ℕ} (hP : IsValidBoard P)
    (hodd : ∃ h ∈ P, Odd h) : 0 < grundy P ↔ Odd (oddHeapCount P) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, grundy_eq_zero_iff_even_oddHeapCount hP hodd,
    Nat.not_even_iff_odd]

private lemma oddHeapCount_fixedStep_of_two_le {P Q : Multiset ℕ} {d : ℕ}
    (hodd2 : 2 ≤ oddHeapCount P) (hstep : FixedStep P d Q) :
    Odd d ∧
      (oddHeapCount Q = oddHeapCount P - 1 ∨ oddHeapCount Q = oddHeapCount P + 1) := by
  rw [fixedStep_iff] at hstep
  rcases hstep with ⟨h, B, rfl, _, _, hdh, hdvd, rfl⟩
  have hexB : ∃ y₀ ∈ B, Odd y₀ := by
    by_contra! hno
    have hBeven : ∀ y ∈ B, Even y := hno
    have hB0 : oddHeapCount B = 0 := oddHeapCount_eq_zero_iff.mpr hBeven
    have hle1 : oddHeapCount (B + {h}) ≤ 1 := by
      rw [oddHeapCount_add, hB0, zero_add, oddHeapCount_singleton]
      split_ifs <;> omega
    omega
  obtain ⟨y₀, hy₀B, hy₀odd⟩ := hexB
  have hdodd : Odd d := by
    obtain ⟨u, hu⟩ := hdvd y₀ hy₀B
    by_contra hnot
    have hdeven : Even d := Nat.not_odd_iff_even.mp hnot
    have hy₀even : Even y₀ := hu ▸ Even.mul_right hdeven u
    exact (Nat.not_even_iff_odd.mpr hy₀odd) hy₀even
  refine ⟨hdodd, ?_⟩
  rw [oddHeapCount_add, oddHeapCount_singleton] at hodd2
  by_cases hdeq : d = h
  · simp only [hdeq, ↓reduceIte]
    have hhodd : Odd h := hdeq ▸ hdodd
    rw [oddHeapCount_add, oddHeapCount_singleton]
    simp only [hhodd, ↓reduceIte] at hodd2 ⊢
    left; omega
  · simp only [hdeq, ↓reduceIte, oddHeapCount_add, oddHeapCount_singleton]
    by_cases hhodd : Odd h
    · have hsub_even : Even (h - d) := by
        obtain ⟨a, ha⟩ := hhodd
        obtain ⟨b, hb⟩ := hdodd
        exact ⟨a - b, by omega⟩
      have hsub_not : ¬ Odd (h - d) := Nat.not_odd_iff_even.mpr hsub_even
      simp only [eq_true hhodd, eq_false hsub_not, ↓reduceIte] at hodd2 ⊢
      left; omega
    · have hheven : Even h := Nat.not_odd_iff_even.mp hhodd
      have hsub_odd : Odd (h - d) := by
        obtain ⟨a, ha⟩ := hheven
        obtain ⟨b, hb⟩ := hdodd
        have : d < h := lt_of_le_of_ne hdh hdeq
        exact ⟨a - b - 1, by omega⟩
      simp only [eq_false hhodd, eq_true hsub_odd, ↓reduceIte]
      right
      trivial

/-- When `2 ≤ oddHeapCount P` and `oddHeapCount P` is even, `grundy P = 0` (`\label{lem:odd}`). -/
theorem grundy_eq_zero_of_two_le_even_oddHeapCount {P : Multiset ℕ} (hP : IsValidBoard P)
    (hodd2 : 2 ≤ oddHeapCount P) (heven : Even (oddHeapCount P)) : grundy P = 0 := by
  have hex : ∃ h ∈ P, Odd h := oddHeapCount_pos_iff.mp (by omega)
  exact (grundy_eq_zero_iff_even_oddHeapCount hP hex).mpr heven

/-- When `2 ≤ oddHeapCount P` and `oddHeapCount P` is odd, `grundy P = 1` (`\label{lem:odd}`). -/
theorem grundy_eq_one_of_two_le_odd_oddHeapCount {P : Multiset ℕ} (hP : IsValidBoard P)
    (hodd2 : 2 ≤ oddHeapCount P) (hodd : Odd (oddHeapCount P)) : grundy P = 1 := by
  have h3le : 3 ≤ oddHeapCount P := by
    obtain ⟨m, hm⟩ := hodd
    omega
  refine grundy_eq_iff.mpr ⟨fun Q hadj ↦ ?_, fun b hb ↦ ?_⟩
  · rw [divisorNimDigraph_adj_iff] at hadj
    rcases hadj with ⟨d, hstep⟩
    have hQ : IsValidBoard Q := hP.of_fixedStep hstep
    obtain ⟨_, hcnt⟩ := oddHeapCount_fixedStep_of_two_le hodd2 hstep
    have hQ2 : 2 ≤ oddHeapCount Q := by omega
    have hQeven : Even (oddHeapCount Q) := by
      obtain ⟨m, hm⟩ := hodd
      rcases hcnt with h1 | h1 <;> [exact ⟨m, by omega⟩; exact ⟨m + 1, by omega⟩]
    rw [grundy_eq_zero_of_two_le_even_oddHeapCount hQ hQ2 hQeven]
    decide
  · have hb0 : b = 0 := by omega
    subst hb0
    have hex : ∃ h ∈ P, Odd h := oddHeapCount_pos_iff.mp (by omega)
    have hpos : 0 < grundy P := (grundy_pos_iff_odd_oddHeapCount hP hex).mpr hodd
    exact exists_adj_grundy_eq hpos

/-- **Odd heaps lemma** (`\label{lem:odd}`): outcome and exact `0`/`1` evaluation when odd heaps
are present. -/
theorem oddHeap_outcome_and_value {P : Multiset ℕ} (hP : IsValidBoard P)
    (hodd : ∃ h ∈ P, Odd h) :
    (grundy P = 0 ↔ Even (oddHeapCount P)) ∧
      (0 < grundy P ↔ Odd (oddHeapCount P)) ∧
      (2 ≤ oddHeapCount P → Even (oddHeapCount P) → grundy P = 0) ∧
      (2 ≤ oddHeapCount P → Odd (oddHeapCount P) → grundy P = 1) :=
  ⟨grundy_eq_zero_iff_even_oddHeapCount hP hodd,
    grundy_pos_iff_odd_oddHeapCount hP hodd,
    fun h2 hev ↦ grundy_eq_zero_of_two_le_even_oddHeapCount hP h2 hev,
    fun h2 hod ↦ grundy_eq_one_of_two_le_odd_oddHeapCount hP h2 hod⟩

/-- Smallest-heap restriction on removals (`\label{eq:smallremoval}`): if `P` contains a positive
heap of size `≤ H`, every legal removal `d` from `P` satisfies `d ≤ H`. -/
theorem le_of_fixedStep_of_mem_le {P Q : Multiset ℕ} {d H : ℕ}
    (hstep : FixedStep P d Q) (hmem : ∃ a ∈ P, 0 < a ∧ a ≤ H) : d ≤ H := by
  rw [fixedStep_iff] at hstep
  rcases hstep with ⟨h, B, rfl, _, _, hdh, hdvd, _⟩
  rcases hmem with ⟨a, ha, ha_pos, haH⟩
  rcases Multiset.mem_add.mp ha with haB | hah
  · exact le_trans (Nat.le_of_dvd ha_pos (hdvd a haB)) haH
  · rw [Multiset.mem_singleton.mp hah] at haH
    exact le_trans hdh haH

/-- **The starting bound** (`\label{lem:base}`): if a valid position `P` contains an odd heap and
a heap of size at most `H`, then `g(P) ≤ H + 1`. -/
theorem grundy_le_add_one_of_odd_mem_le {P : Multiset ℕ} {H : ℕ} (hP : IsValidBoard P)
    (hodd : ∃ h ∈ P, Odd h) (hmem : ∃ a ∈ P, a ≤ H) : grundy P ≤ H + 1 := by
  have h1le : 1 ≤ oddHeapCount P := oddHeapCount_pos_iff.mpr hodd
  by_cases h2le : 2 ≤ oddHeapCount P
  · rcases Nat.even_or_odd (oddHeapCount P) with hev | hod
    · rw [grundy_eq_zero_of_two_le_even_oddHeapCount hP h2le hev]
      omega
    · rw [grundy_eq_one_of_two_le_odd_oddHeapCount hP h2le hod]
      omega
  · have hcnt1 : oddHeapCount P = 1 := by omega
    obtain ⟨h, hhP, hhodd⟩ := hodd
    obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hhP
    rw [← Multiset.singleton_add, add_comm] at hP hcnt1 hmem ⊢
    by_cases hB0 : B = 0
    · subst hB0
      simp only [zero_add] at hP hmem ⊢
      rcases hmem with ⟨a, ha, haH⟩
      rw [Multiset.mem_singleton.mp ha] at haH
      rw [grundy_singleton ((isValidBoard_iff.mp hP) h (Multiset.mem_singleton_self h))]
      omega
    · have hBeven : ∀ y ∈ B, Even y := by
        have hB0' : oddHeapCount B = 0 := by
          rw [oddHeapCount_add, oddHeapCount_singleton] at hcnt1
          simp only [hhodd, ↓reduceIte] at hcnt1
          omega
        exact oddHeapCount_eq_zero_iff.mp hB0'
      let oddMoves : Finset (Multiset ℕ) :=
        (Finset.Icc 1 H).image fun d ↦ if d = h then B else B + {h - d}
      let S : Finset ℕ := insert 0 (oddMoves.image grundy)
      have hout : ∀ Q : Multiset ℕ, divisorNimDigraph.Adj (B + {h}) Q → grundy Q ∈ S := by
        intro Q hadj
        rw [divisorNimDigraph_adj_iff] at hadj
        rcases hadj with ⟨d, hstep⟩
        have hQ_valid : IsValidBoard Q := hP.of_fixedStep hstep
        have hmem_pos : ∃ a ∈ B + {h}, 0 < a ∧ a ≤ H := by
          rcases hmem with ⟨a, ha, haH⟩
          exact ⟨a, ha, (isValidBoard_iff.mp hP) a ha, haH⟩
        have hd_le_H : d ≤ H := le_of_fixedStep_of_mem_le hstep hmem_pos
        rw [fixedStep_iff] at hstep
        rcases hstep with ⟨h', C, heq, hh', hd1, hdh', hdvd, rfl⟩
        by_cases hh'eq : h' = h
        · subst hh'eq
          have hCB : C = B := by
            have h1 := congrArg (·.erase h') heq
            rw [add_singleton_erase, add_singleton_erase] at h1
            exact h1.symm
          subst hCB
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
          exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd_le_H⟩, rfl⟩
        · have hh'B : h' ∈ B := by
            have : h' ∈ B + {h} :=
              heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h'))
            rcases Multiset.mem_add.mp this with h1 | h1
            · exact h1
            · exact absurd (Multiset.mem_singleton.mp h1) hh'eq
          have hC : C = B.erase h' + {h} := by
            have h1 : (B + {h}).erase h' = (C + {h'}).erase h' := congrArg (·.erase h') heq
            rw [add_singleton_erase] at h1
            rw [← h1, Multiset.erase_add_left_pos _ hh'B]
          have hh'even : Even h' := hBeven h' hh'B
          have hd_dvd_h : d ∣ h :=
            hdvd h (hC ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h)))
          have hdodd : Odd d := by
            obtain ⟨u, hu⟩ := hd_dvd_h
            by_contra hnot
            exact (Nat.not_even_iff_odd.mpr hhodd)
              (hu ▸ Even.mul_right (Nat.not_odd_iff_even.mp hnot) u)
          have hdn : d ≠ h' := by
            rintro rfl
            exact (Nat.not_even_iff_odd.mpr hdodd) hh'even
          have hsub_odd : Odd (h' - d) := by
            obtain ⟨a, ha⟩ := hh'even
            obtain ⟨b, hb⟩ := hdodd
            have : d < h' := lt_of_le_of_ne hdh' hdn
            exact ⟨a - b - 1, by omega⟩
          have hQ_odd_cnt : oddHeapCount (if d = h' then C else C + {h' - d}) = 2 := by
            simp only [hdn, ↓reduceIte, hC]
            have hBeven_erase : ∀ y ∈ B.erase h', Even y :=
              fun y hy ↦ hBeven y (Multiset.mem_of_mem_erase hy)
            have h0 : oddHeapCount (B.erase h') = 0 := oddHeapCount_eq_zero_iff.mpr hBeven_erase
            rw [oddHeapCount_add, oddHeapCount_add, h0, zero_add, oddHeapCount_singleton,
              oddHeapCount_singleton]
            simp only [hhodd, hsub_odd, ↓reduceIte]
          have hQ0 : grundy (if d = h' then C else C + {h' - d}) = 0 :=
            grundy_eq_zero_of_two_le_even_oddHeapCount hQ_valid (by omega)
              (by rw [hQ_odd_cnt]; decide)
          rw [hQ0]
          exact Finset.mem_insert_self 0 _
      rw [grundy_def, Digraph.grundy_def]
      refine (mex_le_card_of_subset_finset (F := S) fun n hn ↦ ?_).trans ?_
      · rcases hn with ⟨Q, hQ, rfl⟩
        simpa only [grundy_def] using hout Q hQ
      · calc S.card
            ≤ (oddMoves.image grundy).card + 1 := Finset.card_insert_le _ _
          _ ≤ oddMoves.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ (Finset.Icc 1 H).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = H + 1 := by rw [Nat.card_Icc]; omega

/-! ### 3. The depth-indexed bound `sgDepthBound` and Theorem `thm:bound` -/

/-- Recursive depth-indexed SG bound `U_k(H)` (`\label{eq:recursion}`):
`U_0(H) = H + 1` and `U_{k+1}(H) = U_k(H) + 1 + H / 2 ^ (k + 1)`. -/
def sgDepthBound (H : ℕ) : ℕ → ℕ
  | 0 => H + 1
  | k + 1 => sgDepthBound H k + 1 + H / 2 ^ (k + 1)

/-- Definitional base equation `sgDepthBound H 0 = H + 1`. -/
@[simp, grind =]
lemma sgDepthBound_zero (H : ℕ) : sgDepthBound H 0 = H + 1 := (rfl)

/-- Definitional step equation `sgDepthBound H (k + 1) = sgDepthBound H k + 1 + H / 2 ^ (k + 1)`. -/
@[simp, grind =]
lemma sgDepthBound_succ (H k : ℕ) :
    sgDepthBound H (k + 1) = sgDepthBound H k + 1 + H / 2 ^ (k + 1) := (rfl)

/-- Expanded sum representation of `sgDepthBound` (`\label{eq:B}`). -/
theorem sgDepthBound_eq_sum (H k : ℕ) :
    sgDepthBound H k = (∑ j ∈ Finset.range (k + 1), H / 2 ^ j) + k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sgDepthBound_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    omega

/-- `H / 2 ^ k ≤ sgDepthBound H k`. -/
theorem div_pow_le_sgDepthBound (H k : ℕ) : H / 2 ^ k ≤ sgDepthBound H k := by
  cases k with
  | zero => simp
  | succ k => rw [sgDepthBound_succ]; exact Nat.le_add_left _ _

/-- `sgDepthBound H k` is nondecreasing in `H`. -/
theorem sgDepthBound_mono_left {H₁ H₂ : ℕ} (hH : H₁ ≤ H₂) (k : ℕ) :
    sgDepthBound H₁ k ≤ sgDepthBound H₂ k := by
  induction k with
  | zero => simp [hH]
  | succ k ih =>
    simp only [sgDepthBound_succ]
    exact Nat.add_le_add (Nat.add_le_add_right ih 1) (Nat.div_le_div_right hH)

/-- `sgDepthBound H k` is strictly increasing in `k`. -/
theorem sgDepthBound_lt_succ (H k : ℕ) : sgDepthBound H k < sgDepthBound H (k + 1) := by
  rw [sgDepthBound_succ, add_assoc]
  exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.succ_pos 0) _)

/-- `sgDepthBound H k` is nondecreasing in `k`. -/
theorem sgDepthBound_mono_right (H : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sgDepthBound H k₁ ≤ sgDepthBound H k₂ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (sgDepthBound_lt_succ H _).le

private lemma grundy_le_sgDepthBound_aux (H : ℕ) :
    ∀ k : ℕ, ∀ P : Multiset ℕ, IsValidBoard P → P ≠ 0 → minDepth P = k →
      (∃ a ∈ P, a ≤ H) →
        grundy P ≤ sgDepthBound H k ∧
          (Odd (minDepthCount P) → 3 ≤ minDepthCount P →
            grundy P ≤ sgDepthBound H k - H / 2 ^ k)
  | 0 => by
    intro P hP hne hk0 hmem
    have hodd : ∃ h ∈ P, Odd h := (minDepth_eq_zero_iff hP hne).mp hk0
    have hbase : grundy P ≤ sgDepthBound H 0 := by
      rw [sgDepthBound_zero]
      exact grundy_le_add_one_of_odd_mem_le hP hodd hmem
    refine ⟨hbase, fun hcnt_odd hcnt3 ↦ ?_⟩
    rw [minDepthCount_eq_oddHeapCount_of_minDepth_zero hP hk0] at hcnt_odd hcnt3
    rw [grundy_eq_one_of_two_le_odd_oddHeapCount hP (by omega) hcnt_odd, sgDepthBound_zero]
    simp
  | k + 1 => by
    intro P hP hne hk hmem
    by_cases heven_cnt : Even (minDepthCount P)
    · have hg0 : grundy P = 0 := (morisawa_outcome_criterion hP).mpr heven_cnt
      refine ⟨hg0 ▸ Nat.zero_le _, fun hodd _ ↦ ?_⟩
      exact absurd heven_cnt (Nat.not_even_iff_odd.mpr hodd)
    · have hodd_cnt : Odd (minDepthCount P) := Nat.not_even_iff_odd.mp heven_cnt
      by_cases hr1 : minDepthCount P = 1
      · obtain ⟨h₀, hh₀P, hh₀k⟩ := exists_mem_heapDepth_eq_minDepth hne
        obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh₀P
        rw [← Multiset.singleton_add, add_comm] at hP hh₀k hk hmem hr1 ⊢
        have hh₀_pos : 0 < h₀ :=
          (isValidBoard_iff.mp hP) h₀
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h₀)))
        have hB_gt : ∀ y ∈ B, k + 1 < heapDepth y := by
          intro y hy
          have hge : k + 1 ≤ heapDepth y := by
            rw [← hk]
            exact minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl hy))
          by_contra! hle
          have hyk : heapDepth y = k + 1 := le_antisymm hle hge
          have hy_mem : y ∈ B.filter (fun z ↦ heapDepth z = k + 1) :=
            Multiset.mem_filter.mpr ⟨hy, hyk⟩
          have hy_pos : 0 < (B.filter (fun z ↦ heapDepth z = k + 1)).card := by
            rw [Multiset.card_pos]
            intro hemp
            rw [hemp] at hy_mem
            exact Multiset.notMem_zero y hy_mem
          have hs1 : ({h₀} : Multiset ℕ).filter (fun z ↦ heapDepth z = k + 1) = {h₀} :=
            filter_heapDepth_singleton_pos (hh₀k.trans hk)
          have hge2 : 2 ≤ minDepthCount (B + {h₀}) := by
            rw [minDepthCount_def, hk, Multiset.filter_add, Multiset.card_add, hs1,
              Multiset.card_singleton]
            omega
          omega
        let excMoves : Finset (Multiset ℕ) :=
          (Finset.Icc 1 (H / 2 ^ (k + 1))).image fun t ↦
            let d := 2 ^ (k + 1) * t
            if d = h₀ then B else B + {h₀ - d}
        let S : Finset ℕ := Finset.range (sgDepthBound H k + 1) ∪ excMoves.image grundy
        have hout : ∀ Q : Multiset ℕ, divisorNimDigraph.Adj (B + {h₀}) Q → grundy Q ∈ S := by
          intro Q hadj
          rw [divisorNimDigraph_adj_iff] at hadj
          rcases hadj with ⟨d, hstep⟩
          have hQ_valid : IsValidBoard Q := hP.of_fixedStep hstep
          have hmem_pos : ∃ a ∈ B + {h₀}, 0 < a ∧ a ≤ H := by
            rcases hmem with ⟨a, ha, haH⟩
            exact ⟨a, ha, (isValidBoard_iff.mp hP) a ha, haH⟩
          have hd_le_H : d ≤ H := le_of_fixedStep_of_mem_le hstep hmem_pos
          rw [fixedStep_iff] at hstep
          rcases hstep with ⟨h', C, heq, hh', hd1, hdh', hdvd, rfl⟩
          have hh'k : k + 1 ≤ heapDepth h' := by
            have hh'P : h' ∈ B + {h₀} :=
              heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h'))
            rw [← hk]
            exact minDepth_le_of_mem hh'P
          rcases lt_or_ge (heapDepth d) (k + 1) with hdk | hdk
          · have hlt_h' : heapDepth d < heapDepth h' := lt_of_lt_of_le hdk hh'k
            have hdn : d ≠ h' := by
              rintro rfl
              exact lt_irrefl _ hlt_h'
            simp only [hdn, ↓reduceIte]
            have hQ_ne : C + {h' - d} ≠ 0 := by simp
            have hC_ge : ∀ z ∈ C, k + 1 ≤ heapDepth z := by
              intro z hz
              have hzP : z ∈ B + {h₀} := heq ▸ Multiset.mem_add.mpr (Or.inl hz)
              rw [← hk]
              exact minDepth_le_of_mem hzP
            have hsub_depth : heapDepth (h' - d) = heapDepth d :=
              heapDepth_sub_of_lt hh' hd1 hdh' hlt_h'
            have hQ_min : minDepth (C + {h' - d}) = heapDepth d := by
              refine le_antisymm ?_ ((le_minDepth_iff hQ_ne).mpr fun z hz ↦ ?_)
              · exact (minDepth_le_of_mem
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))).trans_eq
                  hsub_depth
              · rcases Multiset.mem_add.mp hz with hzC | hzsub
                · exact hdk.le.trans (hC_ge z hzC)
                · rw [Multiset.mem_singleton.mp hzsub, hsub_depth]
            have hQ_mem : ∃ a' ∈ C + {h' - d}, a' ≤ H := by
              rcases hmem with ⟨a, ha, haH⟩
              rw [heq] at ha
              rcases Multiset.mem_add.mp ha with haC | hah'
              · exact ⟨a, Multiset.mem_add.mpr (Or.inl haC), haH⟩
              · rw [Multiset.mem_singleton.mp hah'] at haH
                exact ⟨h' - d, Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)),
                  by omega⟩
            have hih := (grundy_le_sgDepthBound_aux H (heapDepth d) (C + {h' - d})
              (by simpa [hdn] using hQ_valid) hQ_ne hQ_min hQ_mem).1
            have hmono := sgDepthBound_mono_right H (Nat.lt_succ_iff.mp hdk)
            refine Finset.mem_union_left _ (Finset.mem_range.mpr ?_)
            exact Nat.lt_succ_of_le (hih.trans hmono)
          · by_cases hh'h₀ : h' = h₀
            · subst hh'h₀
              have hCB : C = B := by
                have h1 := congrArg (·.erase h') heq
                rw [add_singleton_erase, add_singleton_erase] at h1
                exact h1.symm
              subst hCB
              have hpow_dvd : 2 ^ (k + 1) ∣ d := (pow_dvd_iff_le_heapDepth hd1).mpr hdk
              rcases hpow_dvd with ⟨t, rfl⟩
              have ht1 : 1 ≤ t := by
                rcases Nat.eq_zero_or_pos t with rfl | ht0
                · simp at hd1
                · exact ht0
              have ht_le : t ≤ H / 2 ^ (k + 1) := by
                rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
                exact hd_le_H
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
              exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, rfl⟩
            · have hh'B : h' ∈ B := by
                have : h' ∈ B + {h₀} :=
                  heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h'))
                rcases Multiset.mem_add.mp this with h1 | h1
                · exact h1
                · exact absurd (Multiset.mem_singleton.mp h1) hh'h₀
              have hC : C = B.erase h' + {h₀} := by
                have h1 : (B + {h₀}).erase h' = (C + {h'}).erase h' := congrArg (·.erase h') heq
                rw [add_singleton_erase] at h1
                rw [← h1, Multiset.erase_add_left_pos _ hh'B]
              have hd_dvd_h₀ : d ∣ h₀ :=
                hdvd h₀ (hC ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h₀)))
              have hd_le_depth : heapDepth d ≤ heapDepth h₀ :=
                (pow_dvd_iff_le_heapDepth hh₀_pos).mp ((pow_heapDepth_dvd d).trans hd_dvd_h₀)
              have hd_eq_k : heapDepth d = k + 1 := by
                have := hh₀k.trans hk
                omega
              have hh'gt : k + 1 < heapDepth h' := hB_gt h' hh'B
              have hdn : d ≠ h' := by
                rintro rfl
                omega
              have hsub_depth : heapDepth (h' - d) = k + 1 := by
                have : heapDepth d < heapDepth h' := by rw [hd_eq_k]; exact hh'gt
                rw [heapDepth_sub_of_lt hh' hd1 hdh' this, hd_eq_k]
              have hQ_min : minDepth (if d = h' then C else C + {h' - d}) = k + 1 := by
                simp only [hdn, ↓reduceIte, hC]
                refine le_antisymm ?_ ((le_minDepth_iff (by simp)).mpr fun z hz ↦ ?_)
                · exact (minDepth_le_of_mem
                    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))).trans_eq
                    hsub_depth
                · rcases Multiset.mem_add.mp hz with hzCh | hzsub
                  · rcases Multiset.mem_add.mp hzCh with hzB | hzh₀
                    · exact (hB_gt z (Multiset.mem_of_mem_erase hzB)).le
                    · rw [Multiset.mem_singleton.mp hzh₀, hh₀k, hk]
                  · rw [Multiset.mem_singleton.mp hzsub, hsub_depth]
              have hB_erase_nil :
                  (B.erase h').filter (fun z ↦ heapDepth z = k + 1) = 0 := by
                rw [Multiset.filter_eq_nil]
                intro z hz
                exact ne_of_gt (hB_gt z (Multiset.mem_of_mem_erase hz))
              have hs_h₀ :
                  ({h₀} : Multiset ℕ).filter (fun z ↦ heapDepth z = k + 1) = {h₀} :=
                filter_heapDepth_singleton_pos (hh₀k.trans hk)
              have hs_sub :
                  ({h' - d} : Multiset ℕ).filter (fun z ↦ heapDepth z = k + 1) = {h' - d} :=
                filter_heapDepth_singleton_pos hsub_depth
              have hQ_cnt : minDepthCount (if d = h' then C else C + {h' - d}) = 2 := by
                rw [minDepthCount_def, hQ_min]
                simp only [hdn, ↓reduceIte, hC, Multiset.filter_add, Multiset.card_add,
                  hB_erase_nil, hs_h₀, hs_sub, Multiset.card_zero, Multiset.card_singleton]
              have hQ0 : grundy (if d = h' then C else C + {h' - d}) = 0 :=
                (morisawa_outcome_criterion hQ_valid).mpr (by rw [hQ_cnt]; decide)
              rw [hQ0]
              exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))
        have hbound : grundy (B + {h₀}) ≤ sgDepthBound H (k + 1) := by
          rw [grundy_def, Digraph.grundy_def]
          refine (mex_le_card_of_subset_finset (F := S) fun n hn ↦ ?_).trans ?_
          · rcases hn with ⟨Q, hQ, rfl⟩
            simpa only [grundy_def] using hout Q hQ
          · calc S.card
                ≤ (Finset.range (sgDepthBound H k + 1)).card + (excMoves.image grundy).card :=
                    Finset.card_union_le _ _
              _ ≤ (sgDepthBound H k + 1) + excMoves.card := by
                    rw [Finset.card_range]
                    exact Nat.add_le_add_left Finset.card_image_le _
              _ ≤ (sgDepthBound H k + 1) + (Finset.Icc 1 (H / 2 ^ (k + 1))).card :=
                    Nat.add_le_add_left Finset.card_image_le _
              _ = sgDepthBound H (k + 1) := by
                    rw [sgDepthBound_succ, Nat.card_Icc, Nat.add_sub_cancel]
        exact ⟨hbound, fun _ h3 ↦ by omega⟩
      · have h3le : 3 ≤ minDepthCount P := by
          rcases hodd_cnt with ⟨m, hm⟩
          omega
        let S : Finset ℕ := Finset.range (sgDepthBound H k + 1)
        have hout : ∀ Q : Multiset ℕ, divisorNimDigraph.Adj P Q → grundy Q ∈ S := by
          intro Q hadj
          rw [divisorNimDigraph_adj_iff] at hadj
          rcases hadj with ⟨d, hstep⟩
          have hQ_valid : IsValidBoard Q := hP.of_fixedStep hstep
          have hstep' := hstep
          rw [fixedStep_iff] at hstep'
          rcases hstep' with ⟨h', C, heq, hh', hd1, hdh', hdvd, rfl⟩
          have hh'k : k + 1 ≤ heapDepth h' := by
            have hh'P : h' ∈ P :=
              heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h'))
            rw [← hk]
            exact minDepth_le_of_mem hh'P
          rcases lt_or_ge (heapDepth d) (k + 1) with hdk | hdk
          · have hlt_h' : heapDepth d < heapDepth h' := lt_of_lt_of_le hdk hh'k
            have hdn : d ≠ h' := by
              rintro rfl
              exact lt_irrefl _ hlt_h'
            simp only [hdn, ↓reduceIte]
            have hQ_ne : C + {h' - d} ≠ 0 := by simp
            have hC_ge : ∀ z ∈ C, k + 1 ≤ heapDepth z := by
              intro z hz
              have hzP : z ∈ P := heq ▸ Multiset.mem_add.mpr (Or.inl hz)
              rw [← hk]
              exact minDepth_le_of_mem hzP
            have hsub_depth : heapDepth (h' - d) = heapDepth d :=
              heapDepth_sub_of_lt hh' hd1 hdh' hlt_h'
            have hQ_min : minDepth (C + {h' - d}) = heapDepth d := by
              refine le_antisymm ?_ ((le_minDepth_iff hQ_ne).mpr fun z hz ↦ ?_)
              · exact (minDepth_le_of_mem
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))).trans_eq
                  hsub_depth
              · rcases Multiset.mem_add.mp hz with hzC | hzsub
                · exact hdk.le.trans (hC_ge z hzC)
                · rw [Multiset.mem_singleton.mp hzsub, hsub_depth]
            have hQ_mem : ∃ a' ∈ C + {h' - d}, a' ≤ H := by
              rcases hmem with ⟨a, ha, haH⟩
              rw [heq] at ha
              rcases Multiset.mem_add.mp ha with haC | hah'
              · exact ⟨a, Multiset.mem_add.mpr (Or.inl haC), haH⟩
              · rw [Multiset.mem_singleton.mp hah'] at haH
                exact ⟨h' - d, Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)),
                  by omega⟩
            have hih := (grundy_le_sgDepthBound_aux H (heapDepth d) (C + {h' - d})
              (by simpa [hdn] using hQ_valid) hQ_ne hQ_min hQ_mem).1
            have hmono := sgDepthBound_mono_right H (Nat.lt_succ_iff.mp hdk)
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hih.trans hmono))
          · have hdk' : minDepth P ≤ heapDepth d := hk ▸ hdk
            obtain ⟨_, _, hcnt⟩ :=
              minDepthCount_fixedStep_of_two_le hP (by omega) hstep hdk'
            have hQeven : Even (minDepthCount (if d = h' then C else C + {h' - d})) := by
              obtain ⟨m, hm⟩ := hodd_cnt
              rcases hcnt with hsub | hadd <;> [exact ⟨m, by omega⟩; exact ⟨m + 1, by omega⟩]
            have hQ0 : grundy (if d = h' then C else C + {h' - d}) = 0 :=
              (morisawa_outcome_criterion hQ_valid).mpr hQeven
            rw [hQ0]
            exact Finset.mem_range.mpr (Nat.zero_lt_succ _)
        have href : grundy P ≤ sgDepthBound H (k + 1) - H / 2 ^ (k + 1) := by
          rw [sgDepthBound_succ, Nat.add_sub_cancel]
          rw [grundy_def, Digraph.grundy_def]
          refine (mex_le_card_of_subset_finset (F := S) fun n hn ↦ ?_).trans ?_
          · rcases hn with ⟨Q, hQ, rfl⟩
            simpa only [grundy_def] using hout Q hQ
          · simp [S]
        exact ⟨href.trans (Nat.sub_le _ _), fun _ _ ↦ href⟩

/-- **Main recursive SG bound** (`\label{thm:bound}`): every valid nonempty position `P` containing
a heap `≤ H` satisfies `g(P) ≤ U_{minDepth P}(H)`. -/
theorem grundy_le_sgDepthBound {P : Multiset ℕ} {H : ℕ} (hP : IsValidBoard P) (hne : P ≠ 0)
    (hmem : ∃ a ∈ P, a ≤ H) : grundy P ≤ sgDepthBound H (minDepth P) :=
  (grundy_le_sgDepthBound_aux H (minDepth P) P hP hne rfl hmem).1

/-- **Refined recursive SG bound** (`\label{eq:refined}`): when `minDepthCount P` is odd and at
least `3`, the additional-values allowance `H / 2 ^ minDepth P` is saved. -/
theorem grundy_le_sgDepthBound_refined {P : Multiset ℕ} {H : ℕ} (hP : IsValidBoard P)
    (hne : P ≠ 0) (hmem : ∃ a ∈ P, a ≤ H) (hodd : Odd (minDepthCount P))
    (h3 : 3 ≤ minDepthCount P) :
    grundy P ≤ sgDepthBound H (minDepth P) - H / 2 ^ minDepth P :=
  (grundy_le_sgDepthBound_aux H (minDepth P) P hP hne rfl hmem).2 hodd h3

/-! ### 4. Closed-form bound, logarithmic ceiling, and descendant bound -/

/-- Closed-form SG upper bound `U(h, k) = 2 * h - h / 2 ^ k + k + 1` (`\label{cor:closed}`). -/
def closedBound (h k : ℕ) : ℕ :=
  2 * h - h / 2 ^ k + k + 1

/-- Definitional unfolding of `closedBound`. -/
lemma closedBound_def (h k : ℕ) : closedBound h k = 2 * h - h / 2 ^ k + k + 1 := (rfl)

/-- Logarithmic SG ceiling `C(h) = 2 * h + Nat.log 2 h` (`\label{cor:closed}`). -/
def sgCeiling (h : ℕ) : ℕ :=
  2 * h + Nat.log 2 h

/-- Definitional unfolding of `sgCeiling`. -/
lemma sgCeiling_def (h : ℕ) : sgCeiling h = 2 * h + Nat.log 2 h := (rfl)

/-- For `0 < h` and `k ≤ heapDepth h`, `sgDepthBound h k = closedBound h k`. -/
theorem sgDepthBound_eq_closedBound {h k : ℕ} (hh : 0 < h) (hk : k ≤ heapDepth h) :
    sgDepthBound h k = closedBound h k := by
  rw [closedBound_def]
  induction k with
  | zero =>
    simp only [sgDepthBound_zero, pow_zero, Nat.div_one, add_zero]
    omega
  | succ k ih =>
    have hkd : 2 ^ (k + 1) ∣ h := (pow_dvd_iff_le_heapDepth hh).mpr hk
    rcases hkd with ⟨q, hq⟩
    have hdiv_succ : h / 2 ^ (k + 1) = q := by
      rw [hq, Nat.mul_div_right _ (by positivity)]
    have hdiv_k : h / 2 ^ k = 2 * q := by
      rw [hq, pow_succ, mul_assoc, Nat.mul_div_right _ (by positivity)]
    have h2h : 2 * q ≤ 2 * h := by
      rw [hq]
      have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      nlinarith
    have ih' := ih (Nat.le_of_succ_le hk)
    rw [sgDepthBound_succ, ih', hdiv_k, hdiv_succ]
    omega

private lemma div_sub_div_le_sub (a b d : ℕ) (hd : 0 < d) (hab : a ≤ b) :
    b / d - a / d ≤ b - a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hmul : b < (a / d + (b - a) + 1) * d := by
      have ha_lt : a < d * (a / d + 1) := Nat.lt_mul_div_succ a hd
      calc b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
        _ < d * (a / d + 1) + d * (b - a) := by nlinarith
        _ = (a / d + (b - a) + 1) * d := by ring
    have hlt_div : b / d < a / d + (b - a) + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hmul
    omega

/-- `closedBound h k` is strictly increasing in `h`. -/
theorem closedBound_lt_closedBound_left {h₁ h₂ : ℕ} (hh : h₁ < h₂) (k : ℕ) :
    closedBound h₁ k < closedBound h₂ k := by
  rw [closedBound_def, closedBound_def]
  have hd : 0 < 2 ^ k := by positivity
  have hdiv : h₂ / 2 ^ k - h₁ / 2 ^ k ≤ h₂ - h₁ := div_sub_div_le_sub h₁ h₂ (2 ^ k) hd hh.le
  have h1le : h₁ / 2 ^ k ≤ 2 * h₁ := (Nat.div_le_self h₁ (2 ^ k)).trans (by omega)
  have h2le : h₂ / 2 ^ k ≤ 2 * h₂ := (Nat.div_le_self h₂ (2 ^ k)).trans (by omega)
  have hdiv_mono : h₁ / 2 ^ k ≤ h₂ / 2 ^ k := Nat.div_le_div_right hh.le
  omega

/-- `closedBound h k` is strictly increasing in `k`. -/
theorem closedBound_lt_closedBound_right (h : ℕ) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    closedBound h k₁ < closedBound h k₂ := by
  have hstep : ∀ m : ℕ, closedBound h m < closedBound h (m + 1) := by
    intro m
    rw [closedBound_def, closedBound_def]
    have hpow : 2 ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hdiv : h / 2 ^ (m + 1) ≤ h / 2 ^ m := Nat.div_le_div_left hpow (by positivity)
    have h1 : h / 2 ^ m ≤ 2 * h := (Nat.div_le_self h _).trans (by omega)
    have h2 : h / 2 ^ (m + 1) ≤ 2 * h := (Nat.div_le_self h _).trans (by omega)
    omega
  induction hk with
  | refl => exact hstep k₁
  | step _ ih => exact ih.trans (hstep _)

/-- `closedBound` is monotone in both arguments. -/
theorem closedBound_mono {h₁ h₂ k₁ k₂ : ℕ} (hh : h₁ ≤ h₂) (hk : k₁ ≤ k₂) :
    closedBound h₁ k₁ ≤ closedBound h₂ k₂ := by
  have h1 : closedBound h₁ k₁ ≤ closedBound h₂ k₁ := by
    rcases eq_or_lt_of_le hh with rfl | hlt
    · exact le_rfl
    · exact (closedBound_lt_closedBound_left hlt k₁).le
  have h2 : closedBound h₂ k₁ ≤ closedBound h₂ k₂ := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (closedBound_lt_closedBound_right h₂ hlt).le
  exact h1.trans h2

/-- For `0 < h` and `k ≤ heapDepth h`, `closedBound h k ≤ sgCeiling h`. -/
theorem closedBound_le_sgCeiling {h k : ℕ} (hh : 0 < h) (hk : k ≤ heapDepth h) :
    closedBound h k ≤ sgCeiling h := by
  rw [closedBound_def, sgCeiling_def]
  have hkd : 2 ^ k ∣ h := (pow_dvd_iff_le_heapDepth hh).mpr hk
  have hpow_le : 2 ^ k ≤ h := Nat.le_of_dvd hh hkd
  have hlog : k ≤ Nat.log 2 h := Nat.le_log_of_pow_le (by decide) hpow_le
  have hq : 1 ≤ h / 2 ^ k := Nat.div_pos hpow_le (by positivity)
  have hq_le : h / 2 ^ k ≤ 2 * h := (Nat.div_le_self h _).trans (by omega)
  omega

/-- `sgCeiling` is nondecreasing. -/
theorem sgCeiling_mono {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) : sgCeiling h₁ ≤ sgCeiling h₂ :=
  Nat.add_le_add (Nat.mul_le_mul_left 2 hh) (Nat.log_mono_right hh)

/-- For `1 ≤ h`, `C(h) < 3 * h` (used in Section 3.2 to compare against Morisawa's range). -/
theorem sgCeiling_lt_three_mul {h : ℕ} (hh : 1 ≤ h) : sgCeiling h < 3 * h := by
  rw [sgCeiling_def]
  have hlog : Nat.log 2 h < h :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

/-- **Smallest-heap closed and logarithmic bounds** (`\label{cor:closed,eq:closed}`):
for a valid nonempty board `P`, `g(P) ≤ U(minHeap P, minDepth P) ≤ C(minHeap P)`. -/
theorem grundy_le_closedBound {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) :
    grundy P ≤ closedBound (minHeap P) (minDepth P) := by
  have hm := minHeap_mem hne
  have hm0 := minHeap_pos hP hne
  have hk_le : minDepth P ≤ heapDepth (minHeap P) := minDepth_le_of_mem hm
  rw [← sgDepthBound_eq_closedBound hm0 hk_le]
  exact grundy_le_sgDepthBound hP hne ⟨minHeap P, hm, le_rfl⟩

/-- **Refined smallest-heap closed bound** (`\label{cor:closed}`): when `minDepthCount P` is odd
and at least `3`, `U(minHeap P, minDepth P)` improves by `minHeap P / 2 ^ minDepth P`. -/
theorem grundy_le_closedBound_refined {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0)
    (hodd : Odd (minDepthCount P)) (h3 : 3 ≤ minDepthCount P) :
    grundy P ≤ closedBound (minHeap P) (minDepth P) - minHeap P / 2 ^ minDepth P := by
  have hm := minHeap_mem hne
  have hm0 := minHeap_pos hP hne
  have hk_le : minDepth P ≤ heapDepth (minHeap P) := minDepth_le_of_mem hm
  rw [← sgDepthBound_eq_closedBound hm0 hk_le]
  exact grundy_le_sgDepthBound_refined hP hne ⟨minHeap P, hm, le_rfl⟩ hodd h3

/-- **Smallest-heap logarithmic ceiling** (`\label{cor:closed,eq:closed}`):
for every valid nonempty board `P`, `g(P) ≤ 2 * minHeap P + Nat.log 2 (minHeap P)`. -/
theorem grundy_le_sgCeiling {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) :
    grundy P ≤ sgCeiling (minHeap P) := by
  have hm0 := minHeap_pos hP hne
  have hk_le : minDepth P ≤ heapDepth (minHeap P) := minDepth_le_of_mem (minHeap_mem hne)
  exact (grundy_le_closedBound hP hne).trans (closedBound_le_sgCeiling hm0 hk_le)

/-- Verification of Table `tab:examplebound` for `h_min = 4`: `U_0(4) = 5`, `U_1(4) = 8`,
`U_2(4) = 10`, and the refined bound at depth `2` is `9`. -/
theorem example_bound_table_four :
    sgDepthBound 4 0 = 5 ∧ sgDepthBound 4 1 = 8 ∧ sgDepthBound 4 2 = 10 ∧
      sgDepthBound 4 2 - 4 / 2 ^ 2 = 9 := by
  decide

/-- Legal moves never increase `maxHeap`. -/
theorem maxHeap_le_of_fixedStep {P Q : Multiset ℕ} {d : ℕ} (hstep : FixedStep P d Q) :
    maxHeap Q ≤ maxHeap P := by
  rw [fixedStep_iff] at hstep
  rcases hstep with ⟨h, B, rfl, _, hd1, hdh, _, rfl⟩
  rw [maxHeap_add, maxHeap_singleton]
  split_ifs with hdeq
  · exact le_max_left _ _
  · rw [maxHeap_add, maxHeap_singleton]
    exact max_le (le_max_left _ _) ((Nat.sub_le h d).trans (le_max_right _ _))

/-- Reachable positions never exceed the starting board's `maxHeap`. -/
theorem maxHeap_le_of_reflTransGen {P R : Multiset ℕ}
    (hreach : Relation.ReflTransGen divisorNimDigraph.Adj P R) : maxHeap R ≤ maxHeap P := by
  induction hreach with
  | refl => exact le_rfl
  | tail _ hadj ih =>
    rw [divisorNimDigraph_adj_iff] at hadj
    rcases hadj with ⟨d, hstep⟩
    exact (maxHeap_le_of_fixedStep hstep).trans ih

/-- **Descendant bound** (`\label{prop:descendantbound,eq:descendantbound}`): every nonempty
descendant `R` reachable from a valid board `P` satisfies `g(R) ≤ C(maxHeap P)`. -/
theorem grundy_le_sgCeiling_maxHeap_of_reflTransGen {P R : Multiset ℕ} (hP : IsValidBoard P)
    (hreach : Relation.ReflTransGen divisorNimDigraph.Adj P R) (hRne : R ≠ 0) :
    grundy R ≤ sgCeiling (maxHeap P) := by
  have hR : IsValidBoard R := hP.of_reflTransGen hreach
  have hmin_max : minHeap R ≤ maxHeap P :=
    (minHeap_le_maxHeap R).trans (maxHeap_le_of_reflTransGen hreach)
  exact (grundy_le_sgCeiling hR hRne).trans (sgCeiling_mono hmin_max)

end Papers.arxiv_2610_06925
