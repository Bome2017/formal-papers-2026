module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "Variants of Wythoff's Games with Different Terminal Sets", arXiv:2605.01435 (v1),
   https://arxiv.org/abs/2605.01435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01435.Game
public import Papers.arxiv_2605_01435.Sequences

import Mathlib.Tactic.Linarith

/-!
# P-Position Characterization for Variants of Wythoff's Game with Triangular Terminal Sets

This module formalizes the P-position sets `P_5` and `P_k`, diagonal non-reachability, the
inductive green-strip reachability construction `Q_{n,m}`, and the main P-position and
Sprague–Grundy characterization theorems of Sections 4 and 5 of `arXiv:2605.01435v1` (*Variants of
Wythoff's Games with Different Terminal Sets* by Kahori Komaki, Ryohei Miyadera, and Aoi
Murakami).

## Main declarations

- `Papers.arxiv_2605_01435.wythoffVariantP0`, `wythoffVariantP1`, `wythoffVariantP2`,
  `wythoffVariantP`: the terminal, upper-diagonal, lower-diagonal, and total P-position sets
  `P_{k,0}`, `P_{k,1}`, `P_{k,2}`, and `P_k` (Definitions `\ref{wythoffpp}` and
  `\ref{wythoffppk}`).
- `Papers.arxiv_2605_01435.not_mem_wythoffVariantP_of_mem_wythoffM3_left`,
  `not_mem_wythoffVariantP_of_mem_wythoffM3_right` (and `k = 5` specializations):
  diagonal non-reachability from `(b_n + h, a_n)` and `(a_n, b_n + h)` to `P_k`
  (Lemma `\ref{cannotbym3}`).
- `Papers.arxiv_2605_01435.wythoffQ`, `wythoffQ_five_base_reach_wythoffVariantP`,
  `wythoffQ_step_case1`, `wythoffQ_step_case2`, `wythoffQ_reach_wythoffVariantP`:
  the paper's inductive diagonal-reachability strips `Q_{n,m}` (Figures `\ref{pvqueen0}` and
  `\ref{inductiongraph}`–`\ref{inductionlast2}`).
- `Papers.arxiv_2605_01435.wythoffVariant_isPPosition_iff_mem_wythoffVariantP`,
  `wythoffVariant_grundy_eq_zero_iff_mem_wythoffVariantP`,
  `wythoffVariant_five_isPPosition_iff`: exact P-position and Grundy-zero characterizations of
  `wythoffVariantDigraph k` for every `k ≥ 1` and `k = 5`
  (`variant_of_Wythoff.tex:542-544, 851-853`).

## Source correspondence

- `variant_of_Wythoff.tex` (`arXiv:2605.01435v1`):
  - Definitions `\label{wythoffpp}` (`variant_of_Wythoff.tex:474-489`) and `\label{wythoffppk}`
    (`variant_of_Wythoff.tex:833-848`): `wythoffVariantP0`, `wythoffVariantP1`,
    `wythoffVariantP2`, `wythoffVariantP`.
  - Lemma `\label{cannotbym3}` (`variant_of_Wythoff.tex:521-538`):
    `not_mem_wythoffVariantP_of_mem_wythoffM3_left`,
    `not_mem_wythoffVariantP_of_mem_wythoffM3_right`, and `*_five_*` specializations.
  - Main Theorem for `k = 5` (`variant_of_Wythoff.tex:542-544`) and inductive `Q_{n,m}` strip
    proof (`variant_of_Wythoff.tex:545-789`): `wythoffVariant_five_isPPosition_iff`,
    `wythoffQ`, `wythoffQ_five_base_reach_wythoffVariantP`, `wythoffQ_step_case1`,
    `wythoffQ_step_case2`.
  - Main Theorem for general `k` (`variant_of_Wythoff.tex:851-853`):
    `wythoffVariant_isPPosition_iff_mem_wythoffVariantP`,
    `wythoffVariant_grundy_eq_zero_iff_mem_wythoffVariantP`.
-/

public section

namespace Papers.arxiv_2605_01435

/-! ### 1. The Candidate P-Position Sets `P_{k,0}`, `P_{k,1}`, `P_{k,2}`, and `P_k` -/

/-- Terminal part `P_{k,0} = {(x, y) | x + y ≤ k}` of `P_k`
(Definitions `wythoffpp`, `wythoffppk`). -/
def wythoffVariantP0 (k : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 ≤ k}

/-- Definitional unfolding of `wythoffVariantP0`. -/
lemma wythoffVariantP0_def (k : ℕ) : wythoffVariantP0 k = {p | p.1 + p.2 ≤ k} := by rfl

@[simp, grind =]
theorem mem_wythoffVariantP0_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ wythoffVariantP0 k ↔ p.1 + p.2 ≤ k :=
  Iff.rfl

/-- `P_{k,0}` coincides with the game terminal set `wythoffTerminalSet k`. -/
theorem wythoffVariantP0_eq_wythoffTerminalSet (k : ℕ) :
    wythoffVariantP0 k = wythoffTerminalSet k := by
  ext p
  simp

/-- First non-terminal branch `P_{k,1} = {(b_n^(k), a_n^(k)) | n ≥ 1}` of `P_k`. -/
def wythoffVariantP1 (k : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, 1 ≤ n ∧ p = (seqB k n, seqA k n)}

/-- Definitional unfolding of `wythoffVariantP1`. -/
lemma wythoffVariantP1_def (k : ℕ) :
    wythoffVariantP1 k = {p | ∃ n : ℕ, 1 ≤ n ∧ p = (seqB k n, seqA k n)} := by rfl

@[simp, grind =]
theorem mem_wythoffVariantP1_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ wythoffVariantP1 k ↔ ∃ n : ℕ, 1 ≤ n ∧ p = (seqB k n, seqA k n) :=
  Iff.rfl

/-- Second non-terminal branch `P_{k,2} = {(a_n^(k), b_n^(k)) | n ≥ 1}` of `P_k`. -/
def wythoffVariantP2 (k : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, 1 ≤ n ∧ p = (seqA k n, seqB k n)}

/-- Definitional unfolding of `wythoffVariantP2`. -/
lemma wythoffVariantP2_def (k : ℕ) :
    wythoffVariantP2 k = {p | ∃ n : ℕ, 1 ≤ n ∧ p = (seqA k n, seqB k n)} := by rfl

@[simp, grind =]
theorem mem_wythoffVariantP2_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ wythoffVariantP2 k ↔ ∃ n : ℕ, 1 ≤ n ∧ p = (seqA k n, seqB k n) :=
  Iff.rfl

/-- The full candidate P-position set `P_k = P_{k,0} ∪ P_{k,1} ∪ P_{k,2}`
(Definitions `wythoffpp`, `wythoffppk`). -/
def wythoffVariantP (k : ℕ) : Set (ℕ × ℕ) :=
  wythoffVariantP0 k ∪ wythoffVariantP1 k ∪ wythoffVariantP2 k

/-- Definitional unfolding of `wythoffVariantP`. -/
lemma wythoffVariantP_def (k : ℕ) :
    wythoffVariantP k = wythoffVariantP0 k ∪ wythoffVariantP1 k ∪ wythoffVariantP2 k := by rfl

@[simp, grind =]
theorem mem_wythoffVariantP_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ wythoffVariantP k ↔
      p ∈ wythoffVariantP0 k ∨ p ∈ wythoffVariantP1 k ∨ p ∈ wythoffVariantP2 k := by
  simp only [wythoffVariantP, Set.mem_union, or_assoc]

/-- Coordinate reflection preserves membership in `wythoffVariantP k`. -/
theorem mem_wythoffVariantP_swap_iff {k : ℕ} {p : ℕ × ℕ} :
    (p.2, p.1) ∈ wythoffVariantP k ↔ p ∈ wythoffVariantP k := by
  rcases p with ⟨x, y⟩
  simp only [mem_wythoffVariantP_iff, mem_wythoffVariantP0_iff, mem_wythoffVariantP1_iff,
    mem_wythoffVariantP2_iff, Prod.mk.injEq]
  constructor
  · rintro (h0 | ⟨n, hn, hy, hx⟩ | ⟨n, hn, hy, hx⟩)
    · exact .inl (by omega)
    · exact .inr (.inr ⟨n, hn, hx, hy⟩)
    · exact .inr (.inl ⟨n, hn, hx, hy⟩)
  · rintro (h0 | ⟨n, hn, hx, hy⟩ | ⟨n, hn, hx, hy⟩)
    · exact .inl (by omega)
    · exact .inr (.inr ⟨n, hn, hy, hx⟩)
    · exact .inr (.inl ⟨n, hn, hy, hx⟩)

private lemma wythoffM3_swap_iff {p q : ℕ × ℕ} :
    (q.2, q.1) ∈ wythoffM3 (p.2, p.1) ↔ q ∈ wythoffM3 p := by
  simp only [mem_wythoffM3_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht1, ht2, hq2, hq1⟩
    exact ⟨t, ht1, by omega, by ext <;> dsimp only <;> assumption⟩
  · rintro ⟨t, ht1, ht2, rfl⟩
    exact ⟨t, ht1, by omega, rfl, rfl⟩

/-! ### 2. Diagonal Non-Reachability (Lemma `cannotbym3`) -/

/-- Generalized Lemma `cannotbym3` (i): from `(b_n^(k) + h, a_n^(k))` (`h ≥ 0`), no diagonal move
in `wythoffM3` reaches any position in `wythoffVariantP k`. -/
theorem not_mem_wythoffVariantP_of_mem_wythoffM3_left {k n h : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {q : ℕ × ℕ} (hq : q ∈ wythoffM3 (seqB k n + h, seqA k n)) :
    q ∉ wythoffVariantP k := by
  rw [mem_wythoffM3_iff] at hq
  rcases hq with ⟨t, ht1, ht2, rfl⟩
  dsimp only at ht2
  have hba : seqB k n = seqA k n + n + k := seqB_eq_seqA_add hn
  have hle_a : t ≤ seqA k n := by omega
  intro hP
  rw [mem_wythoffVariantP_iff, mem_wythoffVariantP0_iff, mem_wythoffVariantP1_iff,
    mem_wythoffVariantP2_iff] at hP
  rcases hP with h0 | ⟨i, hi, heq⟩ | ⟨m, hm, heq⟩
  · dsimp only at h0
    omega
  · rw [Prod.mk.injEq] at heq
    rcases heq with ⟨hb_eq, ha_eq⟩
    have hbi : seqB k i = seqA k i + i + k := seqB_eq_seqA_add hi
    have hlt_a : seqA k i < seqA k n := by omega
    have hi_lt : i < n := by
      by_contra hge
      push Not at hge
      have hle_a' : seqA k n ≤ seqA k i :=
        (seqA_strictMonoOn hk).monotoneOn (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr hi) hge
      omega
    omega
  · rw [Prod.mk.injEq] at heq
    rcases heq with ⟨ha_eq, hb_eq⟩
    have hlt_m : seqA k m < seqB k m := seqA_lt_seqB hm
    omega

/-- Generalized Lemma `cannotbym3` (ii): from `(a_n^(k), b_n^(k) + h)` (`h ≥ 0`), no diagonal
move in `wythoffM3` reaches any position in `wythoffVariantP k`. -/
theorem not_mem_wythoffVariantP_of_mem_wythoffM3_right {k n h : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {q : ℕ × ℕ} (hq : q ∈ wythoffM3 (seqA k n, seqB k n + h)) :
    q ∉ wythoffVariantP k := by
  intro hP
  have hq' : (q.2, q.1) ∈ wythoffM3 (seqB k n + h, seqA k n) := wythoffM3_swap_iff.mp hq
  exact not_mem_wythoffVariantP_of_mem_wythoffM3_left hk hn hq'
    (mem_wythoffVariantP_swap_iff.mpr hP)

/-- Lemma `cannotbym3` (i) for `k = 5`: no diagonal move from `(b_n + h, a_n)` lands in `P_5`. -/
theorem not_mem_wythoffVariantP_five_of_mem_wythoffM3_left {n h : ℕ} (hn : 1 ≤ n)
    {q : ℕ × ℕ} (hq : q ∈ wythoffM3 (seqB 5 n + h, seqA 5 n)) :
    q ∉ wythoffVariantP 5 :=
  not_mem_wythoffVariantP_of_mem_wythoffM3_left (by omega) hn hq

/-- Lemma `cannotbym3` (ii) for `k = 5` (repairing source typo `P_{5,12}` to `P_{5,2}`):
no diagonal move from `(a_n, b_n + h)` lands in `P_5`. -/
theorem not_mem_wythoffVariantP_five_of_mem_wythoffM3_right {n h : ℕ} (hn : 1 ≤ n)
    {q : ℕ × ℕ} (hq : q ∈ wythoffM3 (seqA 5 n, seqB 5 n + h)) :
    q ∉ wythoffVariantP 5 :=
  not_mem_wythoffVariantP_of_mem_wythoffM3_right (by omega) hn hq

/-! ### 3. Kernel Proof of the Main Theorems (`P_k` and `P_5`) -/

private theorem wythoffVariantP_indep_left {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {q : ℕ × ℕ}
    (hq : q ∈ wythoffMove (seqB k n, seqA k n)) : q ∉ wythoffVariantP k := by
  have ha_ge : k + 1 ≤ seqA k n := le_seqA k n
  have hb_gt : seqA k n < seqB k n := seqA_lt_seqB hn
  rcases mem_wythoffMove_iff.mp hq with h1 | h2 | h3
  · rw [mem_wythoffM1_iff] at h1
    dsimp only at h1
    intro hP
    rw [mem_wythoffVariantP_iff, mem_wythoffVariantP0_iff, mem_wythoffVariantP1_iff,
      mem_wythoffVariantP2_iff] at hP
    rcases hP with h0 | ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
    · omega
    · rw [Prod.mk.injEq] at heq
      have hm_eq : m = n := by
        have ha_eq : seqA k m = seqA k n := heq.2.symm.trans h1.2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd ha_eq (ne_of_lt (seqA_strictMonoOn hk
            (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hn) hlt))
        · exact absurd ha_eq (ne_of_gt (seqA_strictMonoOn hk
            (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr hm) hgt))
      subst hm_eq
      omega
    · rw [Prod.mk.injEq] at heq
      have hdisj := seqA_disjoint_seqB hk
      rw [Set.disjoint_left] at hdisj
      exact hdisj ⟨n, Set.mem_Ici.mpr hn, rfl⟩ ⟨m, Set.mem_Ici.mpr hm, heq.2.symm.trans h1.2⟩
  · rw [mem_wythoffM2_iff] at h2
    dsimp only at h2
    intro hP
    rw [mem_wythoffVariantP_iff, mem_wythoffVariantP0_iff, mem_wythoffVariantP1_iff,
      mem_wythoffVariantP2_iff] at hP
    rcases hP with h0 | ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
    · omega
    · rw [Prod.mk.injEq] at heq
      have hm_eq : m = n := by
        have hb_eq : seqB k m = seqB k n := heq.1.symm.trans h2.1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hb_eq (ne_of_lt (seqB_strictMonoOn hk
            (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hn) hlt))
        · exact absurd hb_eq (ne_of_gt (seqB_strictMonoOn hk
            (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr hm) hgt))
      subst hm_eq
      omega
    · rw [Prod.mk.injEq] at heq
      have hdisj := seqA_disjoint_seqB hk
      rw [Set.disjoint_left] at hdisj
      exact hdisj ⟨m, Set.mem_Ici.mpr hm, rfl⟩ ⟨n, Set.mem_Ici.mpr hn, h2.1.symm.trans heq.1⟩
  · have h3' : q ∈ wythoffM3 (seqB k n + 0, seqA k n) := by simpa using h3
    exact not_mem_wythoffVariantP_of_mem_wythoffM3_left hk hn h3'

private theorem wythoffVariantP_indep {k : ℕ} (hk : 1 ≤ k) :
    ∀ ⦃p q : ℕ × ℕ⦄, p ∈ wythoffVariantP k → (wythoffVariantDigraph k).Adj p q →
      q ∉ wythoffVariantP k := by
  intro p q hp hadj
  obtain ⟨hnt, hmove⟩ := wythoffVariantDigraph_adj_iff.mp hadj
  rw [mem_wythoffVariantP_iff, mem_wythoffVariantP0_iff, mem_wythoffVariantP1_iff,
    mem_wythoffVariantP2_iff] at hp
  rcases hp with h0 | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · omega
  · exact wythoffVariantP_indep_left hk hn hmove
  · intro hqP
    have hmove' : (q.2, q.1) ∈ wythoffMove (seqB k n, seqA k n) := by
      rcases mem_wythoffMove_iff.mp hmove with h1 | h2 | h3
      · rw [mem_wythoffM1_iff] at h1
        exact mem_wythoffMove_iff.mpr (.inr (.inl (mem_wythoffM2_iff.mpr ⟨h1.2, h1.1⟩)))
      · rw [mem_wythoffM2_iff] at h2
        exact mem_wythoffMove_iff.mpr (.inl (mem_wythoffM1_iff.mpr ⟨h2.2, h2.1⟩))
      · exact mem_wythoffMove_iff.mpr (.inr (.inr (wythoffM3_swap_iff.mp h3)))
    exact wythoffVariantP_indep_left hk hn hmove' (mem_wythoffVariantP_swap_iff.mpr hqP)

private theorem wythoffVariantP_absorb_le {k : ℕ} (hk : 1 ≤ k) {x y : ℕ}
    (hp : (x, y) ∉ wythoffVariantP k) (hxy : y ≤ x) :
    ∃ q : ℕ × ℕ, (wythoffVariantDigraph k).Adj (x, y) q ∧ q ∈ wythoffVariantP k := by
  have hnt : k < x + y := by
    by_contra hle
    exact hp (mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by omega))))
  by_cases hy_small : y ≤ k
  · refine ⟨(0, y), wythoffVariantDigraph_adj_iff.mpr ⟨hnt, mem_wythoffMove_iff.mpr (.inl
      (mem_wythoffM1_iff.mpr ⟨by dsimp only; omega, rfl⟩))⟩,
      mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by dsimp only; omega)))⟩
  · push Not at hy_small
    by_cases hdiff_le : x - y ≤ k
    · refine ⟨(x - y, 0), wythoffVariantDigraph_adj_iff.mpr ⟨hnt,
        mem_wythoffMove_iff.mpr (.inr (.inr (mem_wythoffM3_iff.mpr
          ⟨y, by omega, le_min hxy le_rfl, by simp⟩)))⟩,
        mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by dsimp only; omega)))⟩
    · push Not at hdiff_le
      have hy_mem : y ∈ seqA k '' Set.Ici 1 ∪ seqB k '' Set.Ici 1 := by
        rw [seqA_union_seqB_eq_Ici hk]
        exact Set.mem_Ici.mpr (by omega)
      rcases hy_mem with ⟨n, hn, hyn⟩ | ⟨n, hn, hyn⟩
      · rw [Set.mem_Ici] at hn
        rw [← hyn] at hp hnt hxy hdiff_le ⊢
        rcases lt_trichotomy x (seqB k n) with hlt | rfl | hgt
        · have hba : seqB k n = seqA k n + n + k := seqB_eq_seqA_add hn
          let m := x - seqA k n - k
          have hm1 : 1 ≤ m := by omega
          have hm_lt : m < n := by omega
          have hma : seqA k m < seqA k n :=
            seqA_strictMonoOn hk (Set.mem_Ici.mpr hm1) (Set.mem_Ici.mpr hn) hm_lt
          let t := seqA k n - seqA k m
          have ht1 : 1 ≤ t := by omega
          have ht2 : t ≤ min x (seqA k n) := le_min (by omega) (by omega)
          have hbm : seqB k m = seqA k m + m + k := seqB_eq_seqA_add hm1
          have hq : (x - t, seqA k n - t) = (seqB k m, seqA k m) := by
            ext <;> dsimp only <;> omega
          refine ⟨(seqB k m, seqA k m),
            wythoffVariantDigraph_adj_iff.mpr ⟨hnt, mem_wythoffMove_iff.mpr (.inr (.inr
              (mem_wythoffM3_iff.mpr ⟨t, ht1, ht2, hq.symm⟩)))⟩,
            mem_wythoffVariantP_iff.mpr (.inr (.inl
              (mem_wythoffVariantP1_iff.mpr ⟨m, hm1, rfl⟩)))⟩
        · exact False.elim (hp (mem_wythoffVariantP_iff.mpr (.inr (.inl
            (mem_wythoffVariantP1_iff.mpr ⟨n, hn, rfl⟩)))))
        · refine ⟨(seqB k n, seqA k n), wythoffVariantDigraph_adj_iff.mpr
            ⟨hnt, mem_wythoffMove_iff.mpr (.inl (mem_wythoffM1_iff.mpr ⟨hgt, rfl⟩))⟩,
            mem_wythoffVariantP_iff.mpr (.inr (.inl
              (mem_wythoffVariantP1_iff.mpr ⟨n, hn, rfl⟩)))⟩
      · rw [Set.mem_Ici] at hn
        rw [← hyn] at hnt hxy ⊢
        have hlt_ab : seqA k n < seqB k n := seqA_lt_seqB hn
        refine ⟨(seqA k n, seqB k n), wythoffVariantDigraph_adj_iff.mpr
          ⟨hnt, mem_wythoffMove_iff.mpr (.inl (mem_wythoffM1_iff.mpr ⟨by omega, rfl⟩))⟩,
          mem_wythoffVariantP_iff.mpr (.inr (.inr
            (mem_wythoffVariantP2_iff.mpr ⟨n, hn, rfl⟩)))⟩

private theorem wythoffVariantP_absorb {k : ℕ} (hk : 1 ≤ k) :
    ∀ p : ℕ × ℕ, p ∉ wythoffVariantP k →
      ∃ q : ℕ × ℕ, (wythoffVariantDigraph k).Adj p q ∧ q ∈ wythoffVariantP k := by
  rintro ⟨x, y⟩ hp
  rcases le_total y x with hxy | hyx
  · exact wythoffVariantP_absorb_le hk hp hxy
  · have hp' : (y, x) ∉ wythoffVariantP k :=
      fun h ↦ hp ((mem_wythoffVariantP_swap_iff (p := (x, y))).mp h)
    obtain ⟨⟨u, v⟩, hadj, hq⟩ := wythoffVariantP_absorb_le hk hp' hyx
    have hadj' : (wythoffVariantDigraph k).Adj (x, y) (v, u) := by
      simpa [wythoffVariantSwapIso_apply] using
        ((wythoffVariantSwapIso k).map_rel_iff (a := (y, x)) (b := (u, v))).mpr hadj
    exact ⟨(v, u), hadj', mem_wythoffVariantP_swap_iff.mp hq⟩

/-- Main Theorem for general `k ≥ 1` (`variant_of_Wythoff.tex:851-853`):
a position `p` is a P-position of `wythoffVariantDigraph k` if and only if
`p ∈ wythoffVariantP k`. -/
theorem wythoffVariant_isPPosition_iff_mem_wythoffVariantP {k : ℕ} (hk : 1 ≤ k) (p : ℕ × ℕ) :
    (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) p ↔
      p ∈ wythoffVariantP k :=
  Digraph.isPPosition_iff_of_kernel (wythoffVariantDigraph_wellFounded_flip k)
    (wythoffVariantP_indep hk) (wythoffVariantP_absorb hk) p

/-- Sprague–Grundy form of the Main Theorem for `k ≥ 1`: `G(p) = 0 ↔ p ∈ P_k`. -/
theorem wythoffVariant_grundy_eq_zero_iff_mem_wythoffVariantP {k : ℕ} (hk : 1 ≤ k)
    (p : ℕ × ℕ) :
    (wythoffVariantDigraph k).grundy (wythoffVariantDigraph_wellFounded_flip k)
        (wythoffVariantDigraph_isOutLocallyFinite k) p = 0 ↔
      p ∈ wythoffVariantP k := by
  rw [wythoffVariant_grundy_eq_zero_iff_isPPosition,
    wythoffVariant_isPPosition_iff_mem_wythoffVariantP hk]

/-- Main Theorem for `k = 5` (`variant_of_Wythoff.tex:542-544`):
the set of P-positions of the variant Wythoff game with terminal set `{x + y ≤ 5}` is `P_5`. -/
theorem wythoffVariant_five_isPPosition_iff (p : ℕ × ℕ) :
    (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) p ↔
      p ∈ wythoffVariantP 5 :=
  wythoffVariant_isPPosition_iff_mem_wythoffVariantP (by omega) p

/-! ### 4. Inductive Strips `Q_{n,m}` and Concrete `k = 5` Verification -/

/-- The paper's green inductive strip
`Q_{n,m} = {(x, a_n) | a_m ≤ x ≤ b_n - 1} ∪ {(x, b_m) | a_m + 1 ≤ x ≤ b_n + 1}`
(Figures `pvqueen0`, `inductiongraph`, `inductionlast1`, `inductionlast2`). -/
def wythoffQ (k n m : ℕ) : Set (ℕ × ℕ) :=
  {p | (p.2 = seqA k n ∧ seqA k m ≤ p.1 ∧ p.1 ≤ seqB k n - 1) ∨
    (p.2 = seqB k m ∧ seqA k m + 1 ≤ p.1 ∧ p.1 ≤ seqB k n + 1)}

/-- Definitional unfolding of `wythoffQ`. -/
lemma wythoffQ_def (k n m : ℕ) :
    wythoffQ k n m =
      {p | (p.2 = seqA k n ∧ seqA k m ≤ p.1 ∧ p.1 ≤ seqB k n - 1) ∨
        (p.2 = seqB k m ∧ seqA k m + 1 ≤ p.1 ∧ p.1 ≤ seqB k n + 1)} := by rfl

@[simp, grind =]
theorem mem_wythoffQ_iff {k n m : ℕ} {p : ℕ × ℕ} :
    p ∈ wythoffQ k n m ↔
      (p.2 = seqA k n ∧ seqA k m ≤ p.1 ∧ p.1 ≤ seqB k n - 1) ∨
        (p.2 = seqB k m ∧ seqA k m + 1 ≤ p.1 ∧ p.1 ≤ seqB k n + 1) :=
  Iff.rfl

private lemma seqC_le_eq_one {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    seqC k n = 1 := by
  have hlen : (blockC k 1).length = k := by rw [length_blockC, Nat.fib_one, mul_one]
  have h := seqC_blockC_getElem hk (i := 1) (u := n - 1) (by omega) (by omega)
  rw [show Nat.fib (1 + 1) - 1 = 0 by decide, mul_zero, zero_add,
    show n - 1 + 1 = n by omega] at h
  rw [h]
  have hmem : (blockC k 1)[n - 1]'(by omega) ∈ (List.replicate k (blockOne 1)).flatten := by
    rw [← blockC_def]
    exact List.getElem_mem _
  rw [List.mem_flatten] at hmem
  rcases hmem with ⟨l, hl, hxl⟩
  rw [List.mem_replicate] at hl
  rw [hl.2, blockOne_one, List.mem_singleton] at hxl
  exact hxl

private lemma seqC_five_six : seqC 5 6 = 2 := by
  have h := seqC_blockC_getElem (k := 5) (i := 2) (u := 0) (by omega) (by omega) (by
    rw [length_blockC]; decide)
  have hidx : 5 * (Nat.fib (2 + 1) - 1) + 0 + 1 = 6 := by decide
  rw [hidx] at h
  rw [h]
  have hmem : (blockC 5 2)[0]'(by rw [length_blockC]; decide) ∈
      (List.replicate 5 (blockOne 2)).flatten := by
    rw [← blockC_def]
    exact List.getElem_mem _
  rw [List.mem_flatten] at hmem
  rcases hmem with ⟨l, hl, hxl⟩
  rw [List.mem_replicate] at hl
  rw [hl.2, blockOne_two, List.mem_singleton] at hxl
  exact hxl

/-- Concrete `k = 5` sequence values from Tables `table20n1` and `table20n2`. -/
theorem seqA_seqB_five_small :
    seqA 5 1 = 6 ∧ seqA 5 2 = 7 ∧ seqA 5 3 = 8 ∧ seqA 5 4 = 9 ∧ seqA 5 5 = 10 ∧
      seqA 5 6 = 11 ∧ seqA 5 7 = 13 ∧
      seqB 5 1 = 12 ∧ seqB 5 2 = 14 ∧ seqB 5 3 = 16 ∧ seqB 5 4 = 18 ∧ seqB 5 5 = 20 ∧
      seqB 5 6 = 22 ∧ seqB 5 7 = 25 := by
  have ha1 : seqA 5 1 = 6 := seqA_one 5
  have ha2 : seqA 5 2 = 7 := by
    rw [seqA_succ (by omega), ha1, seqC_le_eq_one (by omega) (by omega) (by omega)]
  have ha3 : seqA 5 3 = 8 := by
    rw [seqA_succ (by omega), ha2, seqC_le_eq_one (by omega) (by omega) (by omega)]
  have ha4 : seqA 5 4 = 9 := by
    rw [seqA_succ (by omega), ha3, seqC_le_eq_one (by omega) (by omega) (by omega)]
  have ha5 : seqA 5 5 = 10 := by
    rw [seqA_succ (by omega), ha4, seqC_le_eq_one (by omega) (by omega) (by omega)]
  have ha6 : seqA 5 6 = 11 := by
    rw [seqA_succ (by omega), ha5, seqC_le_eq_one (by omega) (by omega) (by omega)]
  have ha7 : seqA 5 7 = 13 := by rw [seqA_succ (by omega), ha6, seqC_five_six]
  have hb1 : seqB 5 1 = 12 := by rw [seqB_eq_seqA_add_five (by omega), ha1]
  have hb2 : seqB 5 2 = 14 := by rw [seqB_eq_seqA_add_five (by omega), ha2]
  have hb3 : seqB 5 3 = 16 := by rw [seqB_eq_seqA_add_five (by omega), ha3]
  have hb4 : seqB 5 4 = 18 := by rw [seqB_eq_seqA_add_five (by omega), ha4]
  have hb5 : seqB 5 5 = 20 := by rw [seqB_eq_seqA_add_five (by omega), ha5]
  have hb6 : seqB 5 6 = 22 := by rw [seqB_eq_seqA_add_five (by omega), ha6]
  have hb7 : seqB 5 7 = 25 := by rw [seqB_eq_seqA_add_five (by omega), ha7]
  exact ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩

/-- Concrete P-position and N-position non-vacuity checks for `k = 5` (Figure `nearte1`,
Figure `nearte2`, and Figure `pvqueen0`). -/
theorem wythoffVariant_five_small_witnesses :
    (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (12, 6) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (14, 7) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (16, 8) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (18, 9) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (20, 10) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (22, 11) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (6, 12) ∧
      (wythoffVariantDigraph 5).IsPPosition (wythoffVariantDigraph_wellFounded_flip 5) (7, 14) ∧
      (wythoffVariantDigraph 5).IsNPosition (wythoffVariantDigraph_wellFounded_flip 5) (6, 6) ∧
      (wythoffVariantDigraph 5).IsNPosition (wythoffVariantDigraph_wellFounded_flip 5) (13, 6) := by
  have hseq := seqA_seqB_five_small
  have hp1 : (12, 6) ∈ wythoffVariantP 5 :=
    mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr
      ⟨1, by omega, by rw [hseq.2.2.2.2.2.2.2.1, hseq.1]⟩)))
  have hp2 : (14, 7) ∈ wythoffVariantP 5 :=
    mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr
      ⟨2, by omega, by rw [hseq.2.2.2.2.2.2.2.2.1, hseq.2.1]⟩)))
  have hp3 : (16, 8) ∈ wythoffVariantP 5 :=
    mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr
      ⟨3, by omega, by rw [hseq.2.2.2.2.2.2.2.2.2.1, hseq.2.2.1]⟩)))
  have hp4 : (18, 9) ∈ wythoffVariantP 5 :=
    mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr
      ⟨4, by omega, by rw [hseq.2.2.2.2.2.2.2.2.2.2.1, hseq.2.2.2.1]⟩)))
  have hp5 : (20, 10) ∈ wythoffVariantP 5 :=
    mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr
      ⟨5, by omega, by rw [hseq.2.2.2.2.2.2.2.2.2.2.2.1, hseq.2.2.2.2.1]⟩)))
  have hp6 : (22, 11) ∈ wythoffVariantP 5 :=
    mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr
      ⟨6, by omega, by rw [hseq.2.2.2.2.2.2.2.2.2.2.2.2.1, hseq.2.2.2.2.2.1]⟩)))
  have hp1s : (6, 12) ∈ wythoffVariantP 5 := mem_wythoffVariantP_swap_iff.mpr hp1
  have hp2s : (7, 14) ∈ wythoffVariantP 5 := mem_wythoffVariantP_swap_iff.mpr hp2
  have hn66 : (wythoffVariantDigraph 5).IsNPosition
      (wythoffVariantDigraph_wellFounded_flip 5) (6, 6) := by
    refine Digraph.isNPosition_iff.mpr ⟨(0, 0), wythoffVariantDigraph_adj_iff.mpr ⟨by omega,
      mem_wythoffMove_iff.mpr (.inr (.inr (mem_wythoffM3_iff.mpr
        ⟨6, by omega, by decide, rfl⟩)))⟩,
      wythoffVariant_isPPosition_of_add_le (by dsimp only; omega)⟩
  have hn136 : (wythoffVariantDigraph 5).IsNPosition
      (wythoffVariantDigraph_wellFounded_flip 5) (13, 6) :=
    Digraph.isNPosition_iff.mpr ⟨(12, 6), wythoffVariantDigraph_adj_iff.mpr ⟨by omega,
      mem_wythoffMove_iff.mpr (.inl (mem_wythoffM1_iff.mpr ⟨by omega, rfl⟩))⟩,
      (wythoffVariant_five_isPPosition_iff (12, 6)).mpr hp1⟩
  refine ⟨(wythoffVariant_five_isPPosition_iff _).mpr hp1,
    (wythoffVariant_five_isPPosition_iff _).mpr hp2,
    (wythoffVariant_five_isPPosition_iff _).mpr hp3,
    (wythoffVariant_five_isPPosition_iff _).mpr hp4,
    (wythoffVariant_five_isPPosition_iff _).mpr hp5,
    (wythoffVariant_five_isPPosition_iff _).mpr hp6,
    (wythoffVariant_five_isPPosition_iff _).mpr hp1s,
    (wythoffVariant_five_isPPosition_iff _).mpr hp2s, hn66, hn136⟩

/-- From every position `p ∈ wythoffQ k n m` (`1 ≤ m < n`, `b_m = a_n + 1`), a diagonal move
in `wythoffM3` directly reaches `wythoffVariantP k`. -/
theorem wythoffQ_reach_wythoffVariantP {k n m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hmn : m < n) (heq : seqB k m = seqA k n + 1) :
    ∀ p ∈ wythoffQ k n m, ∃ q ∈ wythoffM3 p, q ∈ wythoffVariantP k := by
  have ha_ge : k + 1 ≤ seqA k m := le_seqA k m
  have hb_m : seqB k m = seqA k m + m + k := seqB_eq_seqA_add hm
  have hb_n : seqB k n = seqA k n + n + k := seqB_eq_seqA_add hn
  have hma_lt : seqA k m < seqA k n :=
    seqA_strictMonoOn hk (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hn) hmn
  rintro ⟨x, y⟩ hp
  rw [mem_wythoffQ_iff] at hp
  rcases hp with ⟨rfl, hx1, hx2⟩ | ⟨rfl, hx1, hx2⟩
  · dsimp only at hx1 hx2
    by_cases hx_lo : x + k < seqA k n
    · let r := seqA k n - x - k
      have hr1 : 1 ≤ r := by omega
      have hr_lt : r < m := by omega
      have hra : seqA k r < seqA k m :=
        seqA_strictMonoOn hk (Set.mem_Ici.mpr hr1) (Set.mem_Ici.mpr hm) hr_lt
      let t := x - seqA k r
      have hbr : seqB k r = seqA k r + r + k := seqB_eq_seqA_add hr1
      refine ⟨(seqA k r, seqB k r), mem_wythoffM3_iff.mpr ⟨t, by omega,
        le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
        mem_wythoffVariantP_iff.mpr (.inr (.inr (mem_wythoffVariantP2_iff.mpr ⟨r, hr1, rfl⟩)))⟩
    · by_cases hx_mid : x ≤ seqA k n + k
      · rcases le_total x (seqA k n) with hle | hge
        · refine ⟨(0, seqA k n - x), mem_wythoffM3_iff.mpr ⟨x, by omega,
            le_min le_rfl hle, by simp⟩,
            mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by
              dsimp only; omega)))⟩
        · refine ⟨(x - seqA k n, 0), mem_wythoffM3_iff.mpr ⟨seqA k n, by omega,
            le_min hge le_rfl, by simp⟩,
            mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by
              dsimp only; omega)))⟩
      · let r := x - seqA k n - k
        have hr1 : 1 ≤ r := by omega
        have hr_lt : r < n := by omega
        have hra : seqA k r < seqA k n :=
          seqA_strictMonoOn hk (Set.mem_Ici.mpr hr1) (Set.mem_Ici.mpr hn) hr_lt
        let t := seqA k n - seqA k r
        have hbr : seqB k r = seqA k r + r + k := seqB_eq_seqA_add hr1
        refine ⟨(seqB k r, seqA k r), mem_wythoffM3_iff.mpr ⟨t, by omega,
          le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
          mem_wythoffVariantP_iff.mpr (.inr (.inl (mem_wythoffVariantP1_iff.mpr ⟨r, hr1, rfl⟩)))⟩
  · dsimp only at hx1 hx2
    by_cases hx_lo : x + k < seqB k m
    · let r := seqB k m - x - k
      have hr1 : 1 ≤ r := by omega
      have hr_lt : r < m := by omega
      have hra : seqA k r < seqA k m :=
        seqA_strictMonoOn hk (Set.mem_Ici.mpr hr1) (Set.mem_Ici.mpr hm) hr_lt
      let t := x - seqA k r
      have hbr : seqB k r = seqA k r + r + k := seqB_eq_seqA_add hr1
      refine ⟨(seqA k r, seqB k r), mem_wythoffM3_iff.mpr ⟨t, by omega,
        le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
        mem_wythoffVariantP_iff.mpr (.inr (.inr (mem_wythoffVariantP2_iff.mpr ⟨r, hr1, rfl⟩)))⟩
    · by_cases hx_mid : x ≤ seqB k m + k
      · rcases le_total x (seqB k m) with hle | hge
        · refine ⟨(0, seqB k m - x), mem_wythoffM3_iff.mpr ⟨x, by omega,
            le_min le_rfl hle, by simp⟩,
            mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by
              dsimp only; omega)))⟩
        · refine ⟨(x - seqB k m, 0), mem_wythoffM3_iff.mpr ⟨seqB k m, by omega,
            le_min hge le_rfl, by simp⟩,
            mem_wythoffVariantP_iff.mpr (.inl (mem_wythoffVariantP0_iff.mpr (by
              dsimp only; omega)))⟩
      · by_cases hx_end : x = seqB k n + 1
        · subst hx_end
          refine ⟨(seqB k n, seqA k n), mem_wythoffM3_iff.mpr ⟨1, le_rfl,
            le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
            mem_wythoffVariantP_iff.mpr (.inr (.inl
              (mem_wythoffVariantP1_iff.mpr ⟨n, hn, rfl⟩)))⟩
        · let r := x - seqB k m - k
          have hr1 : 1 ≤ r := by omega
          have hr_lt : r < n := by omega
          have hra : seqA k r < seqA k n :=
            seqA_strictMonoOn hk (Set.mem_Ici.mpr hr1) (Set.mem_Ici.mpr hn) hr_lt
          let t := seqB k m - seqA k r
          have hbr : seqB k r = seqA k r + r + k := seqB_eq_seqA_add hr1
          refine ⟨(seqB k r, seqA k r), mem_wythoffM3_iff.mpr ⟨t, by omega,
            le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
            mem_wythoffVariantP_iff.mpr (.inr (.inl
              (mem_wythoffVariantP1_iff.mpr ⟨r, hr1, rfl⟩)))⟩

/-- Base strip diagonal reachability for `k = 5` (`Q_{1,1} = wythoffQ 5 6 1` in
Figure `pvqueen0`, `variant_of_Wythoff.tex:587`). -/
theorem wythoffQ_five_base_reach_wythoffVariantP :
    ∀ p ∈ wythoffQ 5 6 1, ∃ q ∈ wythoffM3 p, q ∈ wythoffVariantP 5 := by
  have hseq := seqA_seqB_five_small
  exact wythoffQ_reach_wythoffVariantP (by omega) (by omega) (by omega) (by omega)
    (by rw [hseq.2.2.2.2.2.2.2.1, hseq.2.2.2.2.2.1])

/-- Inductive Case 1 transition (Figure `inductionlast1`, `variant_of_Wythoff.tex:700-705`):
when `b_{m-1} = a_{n-1} + 1` and `b_m = b_{m-1} + 2`, every position in `Q_{n,m}` reaches either
`P_k` or `Q_{n-1,m-1}` in a single diagonal move in `wythoffM3`. -/
theorem wythoffQ_step_case1 {k n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (heq_prev : seqB k (m - 1) = seqA k (n - 1) + 1)
    (hdiffB_m : seqB k m = seqB k (m - 1) + 2)
    (ha_step : seqA k n = seqA k (n - 1) + 2)
    (hb_n_step : seqB k n = seqB k (n - 1) + 3) :
    ∀ p ∈ wythoffQ k n m,
      ∃ q ∈ wythoffM3 p, q ∈ wythoffVariantP k ∨ q ∈ wythoffQ k (n - 1) (m - 1) := by
  have hb_m_eq : seqB k m = seqA k n + 1 := by omega
  have ha_prev_m : seqB k (m - 1) = seqA k (m - 1) + (m - 1) + k := seqB_eq_seqA_add (by omega)
  have hb_m_add : seqB k m = seqA k m + m + k := seqB_eq_seqA_add (by omega)
  have ha_m_step : seqA k m = seqA k (m - 1) + 1 := by omega
  have ha_n_pos : 2 ≤ seqA k n := by
    have := le_seqA k (n - 1)
    omega
  have hb_m_pos : 2 ≤ seqB k m := by omega
  have hb_n_ge : 1 ≤ seqB k (n - 1) := by
    have := le_seqA k (n - 1)
    have := seqA_lt_seqB (k := k) (n := n - 1) (by omega)
    omega
  rintro ⟨x, y⟩ hp
  rw [mem_wythoffQ_iff] at hp
  rcases hp with ⟨rfl, hx1, hx2⟩ | ⟨rfl, hx1, hx2⟩
  · dsimp only at hx1 hx2
    by_cases hx_a : x = seqA k m
    · subst hx_a
      refine ⟨(seqA k (m - 1), seqB k (m - 1)), mem_wythoffM3_iff.mpr ⟨1, le_rfl,
        le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
        .inl (mem_wythoffVariantP_iff.mpr (.inr (.inr
          (mem_wythoffVariantP2_iff.mpr ⟨m - 1, by omega, rfl⟩))))⟩
    · by_cases hx_end : x = seqB k n - 1
      · subst hx_end
        refine ⟨(seqB k (n - 1), seqA k (n - 1)), mem_wythoffM3_iff.mpr ⟨2, by omega,
          le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
          .inl (mem_wythoffVariantP_iff.mpr (.inr (.inl
            (mem_wythoffVariantP1_iff.mpr ⟨n - 1, by omega, rfl⟩))))⟩
      · refine ⟨(x - 2, seqA k (n - 1)), mem_wythoffM3_iff.mpr ⟨2, by omega,
          le_min (by omega) (by omega), Prod.ext rfl (by dsimp only; omega)⟩,
          .inr (mem_wythoffQ_iff.mpr (.inl ⟨rfl, by omega, by omega⟩))⟩
  · dsimp only at hx1 hx2
    by_cases hx_a : x = seqA k m + 1
    · subst hx_a
      refine ⟨(seqA k (m - 1), seqB k (m - 1)), mem_wythoffM3_iff.mpr ⟨2, by omega,
        le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
        .inl (mem_wythoffVariantP_iff.mpr (.inr (.inr
          (mem_wythoffVariantP2_iff.mpr ⟨m - 1, by omega, rfl⟩))))⟩
    · by_cases hx_end : x = seqB k n + 1
      · subst hx_end
        refine ⟨(seqB k n, seqA k n), mem_wythoffM3_iff.mpr ⟨1, le_rfl,
          le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
          .inl (mem_wythoffVariantP_iff.mpr (.inr (.inl
            (mem_wythoffVariantP1_iff.mpr ⟨n, by omega, rfl⟩))))⟩
      · refine ⟨(x - 2, seqB k (m - 1)), mem_wythoffM3_iff.mpr ⟨2, by omega,
          le_min (by omega) (by omega), Prod.ext rfl (by dsimp only; omega)⟩,
          .inr (mem_wythoffQ_iff.mpr (.inr ⟨rfl, by omega, by omega⟩))⟩

/-- Inductive Case 2 transition (Figure `inductionlast2`, `variant_of_Wythoff.tex:776-780`):
when `b_{m-1} = a_{n-1} + 1` and `b_m = b_{m-1} + 3`, every position in `Q_{n+1,m}` reaches
either `P_k` or `Q_{n-1,m-1}` in a single diagonal move in `wythoffM3`. -/
theorem wythoffQ_step_case2 {k n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (heq_prev : seqB k (m - 1) = seqA k (n - 1) + 1)
    (hdiffB_m : seqB k m = seqB k (m - 1) + 3)
    (ha_n_step : seqA k n = seqA k (n - 1) + 2)
    (ha_n1_step : seqA k (n + 1) = seqA k n + 1)
    (hb_n_step : seqB k n = seqB k (n - 1) + 3)
    (hb_n1_step : seqB k (n + 1) = seqB k n + 2) :
    ∀ p ∈ wythoffQ k (n + 1) m,
      ∃ q ∈ wythoffM3 p, q ∈ wythoffVariantP k ∨ q ∈ wythoffQ k (n - 1) (m - 1) := by
  have hb_m_eq : seqB k m = seqA k (n + 1) + 1 := by omega
  have ha_prev_m : seqB k (m - 1) = seqA k (m - 1) + (m - 1) + k := seqB_eq_seqA_add (by omega)
  have hb_m_add : seqB k m = seqA k m + m + k := seqB_eq_seqA_add (by omega)
  have ha_m_step : seqA k m = seqA k (m - 1) + 2 := by omega
  have ha_n1_pos : 3 ≤ seqA k (n + 1) := by
    have := le_seqA k (n - 1)
    omega
  have hb_m_pos : 3 ≤ seqB k m := by omega
  have hb_n_ge : 1 ≤ seqB k (n - 1) := by
    have := le_seqA k (n - 1)
    have := seqA_lt_seqB (k := k) (n := n - 1) (by omega)
    omega
  rintro ⟨x, y⟩ hp
  rw [mem_wythoffQ_iff] at hp
  rcases hp with ⟨rfl, hx1, hx2⟩ | ⟨rfl, hx1, hx2⟩
  · dsimp only at hx1 hx2
    by_cases hx_a : x = seqA k m
    · subst hx_a
      refine ⟨(seqA k (m - 1), seqB k (m - 1)), mem_wythoffM3_iff.mpr ⟨2, by omega,
        le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
        .inl (mem_wythoffVariantP_iff.mpr (.inr (.inr
          (mem_wythoffVariantP2_iff.mpr ⟨m - 1, by omega, rfl⟩))))⟩
    · by_cases hx_b : x = seqB k n
      · subst hx_b
        refine ⟨(seqB k (n - 1), seqA k (n - 1)), mem_wythoffM3_iff.mpr ⟨3, by omega,
          le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
          .inl (mem_wythoffVariantP_iff.mpr (.inr (.inl
            (mem_wythoffVariantP1_iff.mpr ⟨n - 1, by omega, rfl⟩))))⟩
      · by_cases hx_end : x = seqB k (n + 1) - 1
        · subst hx_end
          refine ⟨(seqB k n, seqA k n), mem_wythoffM3_iff.mpr ⟨1, le_rfl,
            le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
            .inl (mem_wythoffVariantP_iff.mpr (.inr (.inl
              (mem_wythoffVariantP1_iff.mpr ⟨n, by omega, rfl⟩))))⟩
        · refine ⟨(x - 3, seqA k (n - 1)), mem_wythoffM3_iff.mpr ⟨3, by omega,
            le_min (by omega) (by omega), Prod.ext rfl (by dsimp only; omega)⟩,
            .inr (mem_wythoffQ_iff.mpr (.inl ⟨rfl, by omega, by omega⟩))⟩
  · dsimp only at hx1 hx2
    by_cases hx_a : x = seqA k m + 1
    · subst hx_a
      refine ⟨(seqA k (m - 1), seqB k (m - 1)), mem_wythoffM3_iff.mpr ⟨3, by omega,
        le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
        .inl (mem_wythoffVariantP_iff.mpr (.inr (.inr
          (mem_wythoffVariantP2_iff.mpr ⟨m - 1, by omega, rfl⟩))))⟩
    · by_cases hx_bn : x = seqB k (n + 1)
      · subst hx_bn
        refine ⟨(seqB k n, seqA k n), mem_wythoffM3_iff.mpr ⟨2, by omega,
          le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
          .inl (mem_wythoffVariantP_iff.mpr (.inr (.inl
            (mem_wythoffVariantP1_iff.mpr ⟨n, by omega, rfl⟩))))⟩
      · by_cases hx_end : x = seqB k (n + 1) + 1
        · subst hx_end
          refine ⟨(seqB k (n + 1), seqA k (n + 1)), mem_wythoffM3_iff.mpr ⟨1, le_rfl,
            le_min (by omega) (by omega), by ext <;> dsimp only <;> omega⟩,
            .inl (mem_wythoffVariantP_iff.mpr (.inr (.inl
              (mem_wythoffVariantP1_iff.mpr ⟨n + 1, by omega, rfl⟩))))⟩
        · refine ⟨(x - 3, seqB k (m - 1)), mem_wythoffM3_iff.mpr ⟨3, by omega,
            le_min (by omega) (by omega), Prod.ext rfl (by dsimp only; omega)⟩,
            .inr (mem_wythoffQ_iff.mpr (.inr ⟨rfl, by omega, by omega⟩))⟩

end Papers.arxiv_2605_01435
