module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02267.Preliminaries

import PaperLib.Combinatorics.SimpleGraph.PathCycleSubgraph
import Mathlib.Data.Nat.Log

/-!
# $S$-Packing Chromatic Number and Criticality of Paths

Formalization under standard Lean axioms of the exact $S$-packing chromatic number formula,
binary-ruler coloring optimality, lower-bound refinements, and criticality characterizations for
paths from Section 3 of *S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`).

## Main declarations

* `thm_path`, `thm_path_of_le`: exact formula
  $\chi_S(P_n) = \min\{k, \lfloor \log_2 n \rfloor + 1\}$ for $S \in \mathcal{S}(k)$ ($k \ge 2$).
* `eq_coloring`: optimality and exact color-count realization of the binary-ruler coloring
  `rulerColor` on `pathGraph n`.
* `cor_path_lower_bound_i`, `cor_path_lower_bound_ii`, `cor_path_lower_bound_iii`,
  `cor_path_lower_bound`: lower bounds and log-band formula beyond
  $\bigcup_{k \ge 2} \mathcal{S}(k)$.
* `thm_critical_path_i`, `thm_critical_path_ii`, `thm_critical_path`: characterization of
  $\chi_S$-critical paths as powers of two.
* `prop_critical_path`: equivalence of $\chi_S$-vertex-criticality and $\chi_S$-criticality for
  paths `pathGraph n` (`1 ≤ n`).
* `cor_vertex_crit_path_i`, `cor_vertex_crit_path_ii`, `cor_vertex_crit_path`: characterization of
  $\chi_S$-vertex-critical paths as powers of two.

## Source correspondence

Corresponds to Section 3 (`\label{sec:paths}`: `\label{thm:path}`, `\label{eq:coloring}`,
`\label{cor:path-lower-bound}`, `\label{thm:critical-path}`, `\label{prop:critical-path}`,
`\label{cor:vertex-crit-path}`) of `S-critical-A.tex`
(`arXiv:2604.02267`, lines 257–365).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Base-2 Logarithm and Path Subgraph Helpers -/

section Helpers

private theorem natLog_two_eq_iff {n m : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n = m ↔ 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) := by
  have h1 : 1 < 2 := by decide
  have hne : n ≠ 0 := by omega
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 hne, Nat.lt_pow_succ_log_self h1 n⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hlt
      have hlt_n := Nat.lt_pow_succ_log_self h1 n
      omega
    · have hpow : 2 ^ (m + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hgt
      have hle_n := Nat.pow_log_le_self 2 hne
      omega

private theorem natLog_two_div_two_add_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
  have hn2 : 1 ≤ n / 2 := by omega
  obtain ⟨hlo, hhi⟩ := (natLog_two_eq_iff hn2).mp rfl
  refine ((natLog_two_eq_iff (by omega : 1 ≤ n)).mpr ⟨?_, ?_⟩).symm
  · rw [pow_succ']
    omega
  · rw [pow_succ'] at hhi
    rw [pow_succ', pow_succ']
    omega

private theorem le_natLog_two_of_pow_le {k n : ℕ} (hkn : 2 ^ k ≤ n) : k ≤ Nat.log 2 n := by
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_contra! hlt_log
  have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt_log
  omega

private theorem natLog_two_pow (j : ℕ) : Nat.log 2 (2 ^ j) = j := by
  refine (natLog_two_eq_iff (Nat.one_le_pow j 2 (by decide))).mpr ⟨le_rfl, ?_⟩
  rw [pow_succ']
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  omega

private theorem natLog_two_lt_of_lt_pow {n j : ℕ} (hn : 1 ≤ n) (hnj : n < 2 ^ j) :
    Nat.log 2 n < j := by
  have hle := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  by_contra! hle_j
  have hpow : 2 ^ j ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hle_j
  omega

private theorem natLog_two_pred_lt_iff {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 (n - 1) < Nat.log 2 n ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j := by
  constructor
  · intro hlt
    have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
    have hpow : 2 ^ (Nat.log 2 (n - 1) + 1) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by decide) hlt
    have hlog_pos : 1 ≤ Nat.log 2 n := le_natLog_two_of_pow_le (k := 1) (by simpa using hn)
    exact ⟨Nat.log 2 n, hlog_pos, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    rw [natLog_two_pow j]
    refine natLog_two_lt_of_lt_pow ?_ ?_
    · have hp : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      omega
    · have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      omega

private theorem isSPackingColorable_two_pathGraph_of_inS2 (n : ℕ) {S : PackingSequence}
    (hS : InS2 1 1 S) : (pathGraph n).IsSPackingColorable S 2 := by
  rw [inS2_iff] at hS
  obtain ⟨h0, h1⟩ := hS
  rw [isSPackingColorable_iff]
  refine ⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [isSPackingColoring_pathGraph_iff]
  intro u v huv heq
  have hval : u.val % 2 = v.val % 2 := Fin.mk.inj heq
  have hlt : u.val < v.val := huv
  have hmod : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
  rcases hmod with hm | hm <;> simp [hm, h0, h1] <;> omega

private theorem spackingChromaticNumber_subgraph_pathGraph_le {n : ℕ} (hn : 1 ≤ n)
    {H : (pathGraph n).Subgraph} (hH : H < ⊤) (S : PackingSequence) :
    H.coe.spackingChromaticNumber S ≤ (pathGraph (n - 1)).spackingChromaticNumber S := by
  obtain ⟨r, q, hr, hq, hcont⟩ := subgraph_pathGraph_isContained_sum hn hH
  calc H.coe.spackingChromaticNumber S
      ≤ (pathGraph r ⊕g pathGraph q).spackingChromaticNumber S :=
        spackingChromaticNumber_mono_of_isContained hcont S
    _ = max ((pathGraph r).spackingChromaticNumber S)
          ((pathGraph q).spackingChromaticNumber S) :=
        spackingChromaticNumber_sum _ _ S
    _ ≤ (pathGraph (n - 1)).spackingChromaticNumber S :=
        max_le (spackingChromaticNumber_pathGraph_le_of_le hr S)
          (spackingChromaticNumber_pathGraph_le_of_le hq S)

private theorem isSPackingCritical_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) (S : PackingSequence) :
    (pathGraph n).IsSPackingCritical S ↔
      (pathGraph (n - 1)).spackingChromaticNumber S <
        (pathGraph n).spackingChromaticNumber S := by
  constructor
  · intro hcrit
    have hvc := (isSPackingVertexCritical_iff.mp hcrit.isSPackingVertexCritical) ⟨0, hn⟩
    obtain ⟨φ⟩ := pathGraph_induce_compl_zero_iso hn
    rwa [spackingChromaticNumber_congr φ S] at hvc
  · intro hlt
    rw [isSPackingCritical_iff]
    intro H hH
    exact lt_of_le_of_lt (spackingChromaticNumber_subgraph_pathGraph_le hn hH S) hlt

end Helpers

/-! ### 2. Exact Formula for `InSClass k` and Binary-Ruler Optimality -/

section ExactFormula

/-- Exact $S$-packing chromatic number formula for paths `pathGraph n` (`1 ≤ n`) and sequences
`S ∈ InSClass k` (`2 ≤ k`):
`(pathGraph n).spackingChromaticNumber S = ((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞)`. -/
theorem thm_path {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {S : PackingSequence}
    (hS : InSClass k S) :
    (pathGraph n).spackingChromaticNumber S = ((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞) := by
  induction k, hk using Nat.le_induction generalizing n S with
  | base =>
    rw [inSClass_two_iff_inS2] at hS
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hle : (pathGraph n).spackingChromaticNumber S ≤ 2 :=
        spackingChromaticNumber_le_of_isSPackingColorable
          (isSPackingColorable_two_pathGraph_of_inS2 n hS)
      have hge : (2 : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S := by
        calc (2 : ℕ∞) = (pathGraph 2).spackingChromaticNumber S :=
              (spackingChromaticNumber_pathGraph_two S).symm
          _ ≤ (pathGraph n).spackingChromaticNumber S :=
              spackingChromaticNumber_pathGraph_le_of_le hn2 S
      have hlog : 1 ≤ Nat.log 2 n := le_natLog_two_of_pow_le (k := 1) (by omega)
      rw [le_antisymm hle hge, min_eq_left (by omega)]
      rfl
  | succ k hk ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hS1 : InS1 S := hS.inS1
      have h2 : 2 ≤ S 1 := two_le_one_of_inSClass_succ hk hS
      have hS' : InSClass k (halveSeq S h2) := halveSeq_inSClass hk hS
      rw [lem_path1_ii_halveSeq hn2 hS1 h2, ih (by omega : 1 ≤ n / 2) hS']
      have hlog := natLog_two_div_two_add_one hn2
      norm_cast
      omega

/-- Saturated regime of the path formula: when `2 ≤ k`, `2 ^ (k - 1) ≤ n`, and `S ∈ InSClass k`,
`(pathGraph n).spackingChromaticNumber S = k`. -/
theorem thm_path_of_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ^ (k - 1) ≤ n) {S : PackingSequence}
    (hS : InSClass k S) :
    (pathGraph n).spackingChromaticNumber S = k := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow (k - 1) 2 (by decide)) hn
  have hlog : k - 1 ≤ Nat.log 2 n := le_natLog_two_of_pow_le hn
  rw [thm_path hk hn1 hS, min_eq_left (by omega)]

/-- Optimality and color-range surjectivity of the binary-ruler coloring `rulerColor` on
`pathGraph n` (`1 ≤ n`) for `S ∈ InSClass k` (`2 ≤ k`). -/
theorem eq_coloring {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {S : PackingSequence}
    (hS : InSClass k S) :
    let c := fun i : Fin n ↦ rulerColor k (by omega) i.val
    (pathGraph n).IsSPackingColoring S c ∧
      (∀ i : Fin n, (c i).val < min k (Nat.log 2 n + 1)) ∧
      (∀ j : ℕ, j < min k (Nat.log 2 n + 1) → ∃ i : Fin n, (c i).val = j) := by
  intro c
  have hS_unpack := (inSClass_iff k S).mp hS
  have hlt : ∀ j : ℕ, j + 1 < k → S j < 2 ^ (j + 1) :=
    fun j hj ↦ (hS_unpack.2.1 j hj).2
  have hlast : S (k - 1) < 2 ^ (k - 1) := hS_unpack.2.2
  refine ⟨isSPackingColoring_rulerColor (by omega) hlt hlast, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · have hi_lt : i.val + 1 < 2 ^ (Nat.log 2 n + 1) := by
      have hi := i.isLt
      have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      omega
    have hval := twoVal_lt_of_lt_two_pow hi_lt
    dsimp only [c]
    rw [rulerColor_val]
    omega
  · have hj_log : j ≤ Nat.log 2 n := by omega
    have hpow_le : 2 ^ j ≤ n := by
      calc 2 ^ j ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hj_log
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    refine ⟨⟨2 ^ j - 1, by omega⟩, ?_⟩
    have hadd : (2 ^ j - 1) + 1 = 2 ^ j := by omega
    have htv : twoVal ((2 ^ j - 1) + 1) = j := by
      rw [twoVal_eq_iff_mod, hadd, Nat.mod_eq_of_lt]
      rw [pow_succ']
      omega
    dsimp only [c]
    rw [rulerColor_val, htv]
    omega

end ExactFormula

/-! ### 3. Lower Bounds and Log-Band Formula Beyond $\bigcup_{k \ge 2} \mathcal{S}(k)$ -/

section LowerBounds

/-- Lower bound for a packing sequence `S ∈ InS1` whose first entry below `2 ^ i` occurs at
`k - 1` (`1 ≤ k`, `S (k - 1) < 2 ^ (k - 1)`, and `2 ^ i ≤ S i` for `i + 1 < k`):
`((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S`. -/
theorem cor_path_lower_bound_i {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {S : PackingSequence}
    (hS1 : InS1 S) (hmin : S (k - 1) < 2 ^ (k - 1))
    (hge : ∀ i : ℕ, i + 1 < k → 2 ^ i ≤ S i) :
    ((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S := by
  have hS0 : S 0 = 1 := (inS1_iff S).mp hS1
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have hk1 : k = 1 := by omega
    rw [hk1, Nat.sub_self, pow_zero, hS0] at hmin
    omega
  let S' : PackingSequence :=
    { seq := fun i ↦ if i + 1 < k then 2 ^ i else S i
      pos := fun i ↦ by
        split_ifs
        · exact Nat.one_le_pow i 2 (by decide)
        · exact S.pos_apply i
      mono := fun a b hab ↦ by
        dsimp only
        split_ifs with ha hb hb
        · exact Nat.pow_le_pow_right (by decide) hab
        · have hk2_lt : k - 2 + 1 < k := by omega
          have hpow : 2 ^ a ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hge_km2 : 2 ^ (k - 2) ≤ S (k - 2) := hge (k - 2) hk2_lt
          have hs_mono : S (k - 2) ≤ S b := S.mono_apply (by omega)
          exact le_trans hpow (le_trans hge_km2 hs_mono)
        · omega
        · exact S.mono_apply hab }
  have hle : ∀ i : ℕ, S' i ≤ S i := by
    intro i
    change (if i + 1 < k then 2 ^ i else S i) ≤ S i
    split_ifs with hi
    · exact hge i hi
    · exact le_rfl
  have hS' : InSClass k S' := by
    rw [inSClass_iff]
    refine ⟨hk2, fun i hi ↦ ?_, ?_⟩
    · change 2 ^ i ≤ (if i + 1 < k then 2 ^ i else S i) ∧
        (if i + 1 < k then 2 ^ i else S i) < 2 ^ (i + 1)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), pow_succ']
      have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      omega
    · change (if (k - 1) + 1 < k then 2 ^ (k - 1) else S (k - 1)) < 2 ^ (k - 1)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact hmin
  calc ((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞)
      = (pathGraph n).spackingChromaticNumber S' := (thm_path hk2 hn hS').symm
    _ ≤ (pathGraph n).spackingChromaticNumber S := obs_basic (pathGraph n) hle

/-- Exact formula `(pathGraph n).spackingChromaticNumber S = ((Nat.log 2 n + 1 : ℕ) : ℕ∞)` when
`S ∈ InS1` satisfies `2 ^ i ≤ S i < 2 ^ (i + 1)` for all `i ≤ Nat.log 2 n`. -/
theorem cor_path_lower_bound_ii {n : ℕ} (hn : 1 ≤ n) {S : PackingSequence} (hS1 : InS1 S)
    (hband : ∀ i : ℕ, i ≤ Nat.log 2 n → 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) :
    (pathGraph n).spackingChromaticNumber S = ((Nat.log 2 n + 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · set k := Nat.log 2 n + 1
    have hlog_pos : 1 ≤ Nat.log 2 n := le_natLog_two_of_pow_le (k := 1) (by omega)
    have hk2 : 2 ≤ k := by omega
    have hS0 : S 0 = 1 := (inS1_iff S).mp hS1
    have hn_lt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hupper : (pathGraph n).spackingChromaticNumber S ≤ (k : ℕ∞) := by
      refine spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ?_)
      refine ⟨fun i : Fin n ↦ rulerColor k (by omega) i.val, ?_⟩
      exact isSPackingColoring_rulerColor_of_lt_pow (by omega) hn_lt fun j hj ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | _
        · rw [hS0]; decide
        · exact (hband j (by omega)).2
    let S'' : PackingSequence :=
      { seq := fun i ↦ if i = k - 1 then S (k - 2) else S i
        pos := fun i ↦ by split_ifs <;> exact S.pos_apply _
        mono := fun a b hab ↦ by
          dsimp only
          split_ifs with ha hb hb
          · exact le_rfl
          · exact S.mono_apply (by omega)
          · exact S.mono_apply (by omega)
          · exact S.mono_apply hab }
    have hle : ∀ i : ℕ, S'' i ≤ S i := by
      intro i
      change (if i = k - 1 then S (k - 2) else S i) ≤ S i
      split_ifs
      · exact S.mono_apply (by omega)
      · exact le_rfl
    have hS'' : InSClass k S'' := by
      rw [inSClass_iff]
      refine ⟨hk2, fun i hi ↦ ?_, ?_⟩
      · change 2 ^ i ≤ (if i = k - 1 then S (k - 2) else S i) ∧
          (if i = k - 1 then S (k - 2) else S i) < 2 ^ (i + 1)
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | _
        · rw [hS0]; decide
        · exact hband i (by omega)
      · change (if k - 1 = k - 1 then S (k - 2) else S (k - 1)) < 2 ^ (k - 1)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hkm2 : k - 2 + 1 = k - 1 := by omega
        rw [← hkm2]
        exact (hband (k - 2) (by omega)).2
    have hlower : (k : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S := by
      calc (k : ℕ∞) = ((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞) := by
            simp only [k, min_self]
        _ = (pathGraph n).spackingChromaticNumber S'' := (thm_path hk2 hn hS'').symm
        _ ≤ (pathGraph n).spackingChromaticNumber S := obs_basic (pathGraph n) hle
    exact le_antisymm hupper hlower

/-- Lower bound `((Nat.log 2 n + 1 : ℕ) : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S` when
`S ∈ InS1` satisfies `2 ^ i ≤ S i` for all `i ≤ Nat.log 2 n`. -/
theorem cor_path_lower_bound_iii {n : ℕ} (hn : 1 ≤ n) {S : PackingSequence} (hS1 : InS1 S)
    (hlow : ∀ i : ℕ, i ≤ Nat.log 2 n → 2 ^ i ≤ S i) :
    ((Nat.log 2 n + 1 : ℕ) : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S := by
  have hS0 : S 0 = 1 := (inS1_iff S).mp hS1
  let S_star : PackingSequence :=
    { seq := fun i ↦ if i = 0 then S 0 else if i ≤ Nat.log 2 n then 2 ^ i else S i
      pos := fun i ↦ by
        split_ifs
        · exact S.pos_apply 0
        · exact Nat.one_le_pow i 2 (by decide)
        · exact S.pos_apply i
      mono := fun a b hab ↦ by
        dsimp only
        split_ifs with ha0 hb0 hblog ha0' hblog' hb0'
        · exact le_rfl
        · rw [hS0]
          exact Nat.one_le_pow b 2 (by decide)
        · rw [hS0]
          exact S.pos_apply b
        · omega
        · exact Nat.pow_le_pow_right (by decide) hab
        · have h1 : 2 ^ a ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) ha0'
          have h2 : 2 ^ Nat.log 2 n ≤ S (Nat.log 2 n) := hlow (Nat.log 2 n) le_rfl
          have h3 : S (Nat.log 2 n) ≤ S b := S.mono_apply (by omega)
          exact le_trans h1 (le_trans h2 h3)
        · omega
        · omega
        · exact S.mono_apply hab }
  have hS_star1 : InS1 S_star := by
    rw [inS1_iff]
    change (if (0 : ℕ) = 0 then S 0 else if 0 ≤ Nat.log 2 n then 2 ^ 0 else S 0) = 1
    simpa using hS0
  have hband : ∀ i : ℕ, i ≤ Nat.log 2 n → 2 ^ i ≤ S_star i ∧ S_star i < 2 ^ (i + 1) := by
    intro i hi
    change 2 ^ i ≤ (if i = 0 then S 0 else if i ≤ Nat.log 2 n then 2 ^ i else S i) ∧
      (if i = 0 then S 0 else if i ≤ Nat.log 2 n then 2 ^ i else S i) < 2 ^ (i + 1)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp [hS0]
    · have hi0 : i ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), pow_succ']
      have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      omega
  have hle : ∀ i : ℕ, S_star i ≤ S i := by
    intro i
    change (if i = 0 then S 0 else if i ≤ Nat.log 2 n then 2 ^ i else S i) ≤ S i
    split_ifs with _ hi
    · exact S.mono_apply (Nat.zero_le i)
    · exact hlow i hi
    · exact le_rfl
  calc ((Nat.log 2 n + 1 : ℕ) : ℕ∞)
      = (pathGraph n).spackingChromaticNumber S_star :=
        (cor_path_lower_bound_ii hn hS_star1 hband).symm
    _ ≤ (pathGraph n).spackingChromaticNumber S := obs_basic (pathGraph n) hle

/-- Bundled path lower bounds and log-band exactness for packing sequences `S ∈ InS1`. -/
theorem cor_path_lower_bound {n : ℕ} (hn : 1 ≤ n) {S : PackingSequence} (hS1 : InS1 S) :
    (∀ {k : ℕ}, 1 ≤ k → S (k - 1) < 2 ^ (k - 1) →
        (∀ i : ℕ, i + 1 < k → 2 ^ i ≤ S i) →
        ((min k (Nat.log 2 n + 1) : ℕ) : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S) ∧
      ((∀ i : ℕ, i ≤ Nat.log 2 n → 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) →
        (pathGraph n).spackingChromaticNumber S = ((Nat.log 2 n + 1 : ℕ) : ℕ∞)) ∧
      ((∀ i : ℕ, i ≤ Nat.log 2 n → 2 ^ i ≤ S i) →
        ((Nat.log 2 n + 1 : ℕ) : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S) :=
  ⟨fun hk hmin hge ↦ cor_path_lower_bound_i hn hk hS1 hmin hge,
   fun hband ↦ cor_path_lower_bound_ii hn hS1 hband,
   fun hlow ↦ cor_path_lower_bound_iii hn hS1 hlow⟩

end LowerBounds

/-! ### 4. $\chi_S$-Critical and $\chi_S$-Vertex-Critical Paths -/

section CriticalPaths

/-- Characterization of $\chi_S$-critical paths `pathGraph n` (`1 ≤ n`) for `S ∈ InSClass k`
(`2 ≤ k`): `pathGraph n` is $\chi_S$-critical iff `n = 2 ^ j` for some `j < k`. -/
theorem thm_critical_path_i {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {S : PackingSequence}
    (hS : InSClass k S) :
    (pathGraph n).IsSPackingCritical S ↔ ∃ j : ℕ, j < k ∧ n = 2 ^ j := by
  rw [isSPackingCritical_pathGraph_iff hn S]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [show (1 : ℕ) - 1 = 0 from rfl, spackingChromaticNumber_pathGraph_zero,
      spackingChromaticNumber_pathGraph_one]
    exact ⟨fun _ ↦ ⟨0, by omega, rfl⟩, fun _ ↦ zero_lt_one⟩
  · have hpred : 1 ≤ n - 1 := by omega
    rw [thm_path hk hpred hS, thm_path hk hn hS, Nat.cast_lt]
    constructor
    · intro hlt
      have hlog_lt : Nat.log 2 (n - 1) < Nat.log 2 n := by omega
      have ha_lt_k : Nat.log 2 (n - 1) + 1 < k := by omega
      obtain ⟨j, hj, rfl⟩ := (natLog_two_pred_lt_iff hn2).mp hlog_lt
      have hp_le : 2 ^ (j - 1) ≤ 2 ^ j - 1 := by
        have hp : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow (j - 1) 2 (by decide)
        have heq : 2 ^ j = 2 * 2 ^ (j - 1) := by
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp [pow_succ']
        omega
      have hjm1_le : j - 1 ≤ Nat.log 2 (2 ^ j - 1) := le_natLog_two_of_pow_le hp_le
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hjk, rfl⟩
      have hj : 1 ≤ j := by
        by_contra! hj0
        have hjz : j = 0 := by omega
        subst hjz
        omega
      have hlog_lt : Nat.log 2 (2 ^ j - 1) < Nat.log 2 (2 ^ j) :=
        (natLog_two_pred_lt_iff hn2).mpr ⟨j, hj, rfl⟩
      rw [natLog_two_pow j] at hlog_lt ⊢
      omega

/-- Characterization of $\chi_S$-critical paths `pathGraph n` (`1 ≤ n`) for sequences `S ∈ InS1`
satisfying `2 ^ i ≤ S i < 2 ^ (i + 1)` for all `i`: `pathGraph n` is $\chi_S$-critical iff
`n = 2 ^ j` for some `j`. -/
theorem thm_critical_path_ii {n : ℕ} (hn : 1 ≤ n) {S : PackingSequence} (hS1 : InS1 S)
    (hband : ∀ i : ℕ, 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) :
    (pathGraph n).IsSPackingCritical S ↔ ∃ j : ℕ, n = 2 ^ j := by
  rw [isSPackingCritical_pathGraph_iff hn S]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [show (1 : ℕ) - 1 = 0 from rfl, spackingChromaticNumber_pathGraph_zero,
      spackingChromaticNumber_pathGraph_one]
    exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ zero_lt_one⟩
  · have hpred : 1 ≤ n - 1 := by omega
    rw [cor_path_lower_bound_ii hpred hS1 (fun i _ ↦ hband i),
      cor_path_lower_bound_ii hn hS1 (fun i _ ↦ hband i), Nat.cast_lt]
    constructor
    · intro hlt
      obtain ⟨j, _, rfl⟩ := (natLog_two_pred_lt_iff hn2).mp (by omega)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      have hj : 1 ≤ j := by
        by_contra! hj0
        have hjz : j = 0 := by omega
        subst hjz
        omega
      have hlog_lt : Nat.log 2 (2 ^ j - 1) < Nat.log 2 (2 ^ j) :=
        (natLog_two_pred_lt_iff hn2).mpr ⟨j, hj, rfl⟩
      omega

/-- Bundled characterization of $\chi_S$-critical paths `pathGraph n` (`1 ≤ n`). -/
theorem thm_critical_path {n : ℕ} (hn : 1 ≤ n) :
    (∀ {k : ℕ}, 2 ≤ k → ∀ {S : PackingSequence}, InSClass k S →
        ((pathGraph n).IsSPackingCritical S ↔ ∃ j : ℕ, j < k ∧ n = 2 ^ j)) ∧
      (∀ {S : PackingSequence}, InS1 S →
        (∀ i : ℕ, 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) →
        ((pathGraph n).IsSPackingCritical S ↔ ∃ j : ℕ, n = 2 ^ j)) :=
  ⟨fun {_} hk {_} hS ↦ thm_critical_path_i hk hn hS,
   fun hS1 hband ↦ thm_critical_path_ii hn hS1 hband⟩

/-- For every packing sequence `S` and `1 ≤ n`, `pathGraph n` is $\chi_S$-vertex-critical if and
only if it is $\chi_S$-critical. -/
theorem prop_critical_path {n : ℕ} (hn : 1 ≤ n) (S : PackingSequence) :
    (pathGraph n).IsSPackingVertexCritical S ↔ (pathGraph n).IsSPackingCritical S := by
  constructor
  · intro hvc
    rw [isSPackingCritical_pathGraph_iff hn S]
    have h0 := (isSPackingVertexCritical_iff.mp hvc) ⟨0, hn⟩
    obtain ⟨φ⟩ := pathGraph_induce_compl_zero_iso hn
    rwa [spackingChromaticNumber_congr φ S] at h0
  · exact IsSPackingCritical.isSPackingVertexCritical

/-- Characterization of $\chi_S$-vertex-critical paths `pathGraph n` (`1 ≤ n`) for
`S ∈ InSClass k` (`2 ≤ k`): `pathGraph n` is $\chi_S$-vertex-critical iff `n = 2 ^ j` for some
`j < k`. -/
theorem cor_vertex_crit_path_i {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {S : PackingSequence}
    (hS : InSClass k S) :
    (pathGraph n).IsSPackingVertexCritical S ↔ ∃ j : ℕ, j < k ∧ n = 2 ^ j :=
  (prop_critical_path hn S).trans (thm_critical_path_i hk hn hS)

/-- Characterization of $\chi_S$-vertex-critical paths `pathGraph n` (`1 ≤ n`) for sequences
`S ∈ InS1` satisfying `2 ^ i ≤ S i < 2 ^ (i + 1)` for all `i`: `pathGraph n` is
$\chi_S$-vertex-critical iff `n = 2 ^ j` for some `j`. -/
theorem cor_vertex_crit_path_ii {n : ℕ} (hn : 1 ≤ n) {S : PackingSequence} (hS1 : InS1 S)
    (hband : ∀ i : ℕ, 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) :
    (pathGraph n).IsSPackingVertexCritical S ↔ ∃ j : ℕ, n = 2 ^ j :=
  (prop_critical_path hn S).trans (thm_critical_path_ii hn hS1 hband)

/-- Bundled characterization of $\chi_S$-vertex-critical paths `pathGraph n` (`1 ≤ n`). -/
theorem cor_vertex_crit_path {n : ℕ} (hn : 1 ≤ n) :
    (∀ {k : ℕ}, 2 ≤ k → ∀ {S : PackingSequence}, InSClass k S →
        ((pathGraph n).IsSPackingVertexCritical S ↔ ∃ j : ℕ, j < k ∧ n = 2 ^ j)) ∧
      (∀ {S : PackingSequence}, InS1 S →
        (∀ i : ℕ, 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) →
        ((pathGraph n).IsSPackingVertexCritical S ↔ ∃ j : ℕ, n = 2 ^ j)) :=
  ⟨fun {_} hk {_} hS ↦ cor_vertex_crit_path_i hk hn hS,
   fun hS1 hband ↦ cor_vertex_crit_path_ii hn hS1 hband⟩

end CriticalPaths

end Papers.arxiv_2604_02267
