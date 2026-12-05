module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_13585.KlrGlobalTree

import all Papers.arxiv_2610_13585.Defs
import TauCeti.Computability.Primrec.List

/-!
# Global Strategy Totality and Main Theorem (`arXiv:2610.13585v1`, Section 4)

Proves totality of the global bet emissions `exists_emit_globalState_A` and
`exists_emit_globalState_B`, extracts the total computable nonmonotonic betting strategies
`strategyA` and `strategyB`, and proves Theorem 4.1 together with its
Kolmogorov–Loveland randomness corollaries under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section TotalityProof

private lemma prefix_or_prefix {α : Type*} {a b w : List α} (ha : a <+: w) (hb : b <+: w) :
    a <+: b ∨ b <+: a := by
  obtain ⟨ta, rfl⟩ := ha
  obtain ⟨tb, htb⟩ := hb
  rcases le_total a.length b.length with h | h
  · left
    have heq : a = b.take a.length := by
      have h1 := congrArg (List.take a.length) htb
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length h] at h1
      exact h1.symm
    rw [heq]
    exact List.take_prefix _ _
  · right
    have heq : b = a.take b.length := by
      have h1 := congrArg (List.take b.length) htb
      rw [List.take_append_of_le_length h, List.take_append_of_le_length le_rfl,
        List.take_length] at h1
      exact h1
    rw [heq]
    exact List.take_prefix _ _

private lemma stage_exists_exit_prefix_F (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (w : List Bool)
    (hno : ∀ n : ℕ, ∀ e ∈ stageEmitsF c capF capR n, e.1 ≠ w) :
    ∃ n : ℕ, ∃ ex ∈ stageExits c capF capR n, ex.1 <+: w := by
  by_contra hnone
  push Not at hnone
  have hnoneF : ∀ n : ℕ, ∀ fCirc ∈ stageFCirc c capF capR n, ¬ fCirc.1 <+: w := by
    intro n fCirc hf hp
    obtain ⟨_, _, c', _, _, _, _, _, _, _, hex⟩ :=
      (lemma_FR_exit_seqs c hF hFR n).2.2.1 fCirc hf
    exact hnone n _ hex hp
  have hex_pref : ∀ n : ℕ, ∃ l ∈ stageFMinus c capF capR n, l.1 <+: w := by
    intro n
    induction n with
    | zero =>
      rw [stageFMinus_zero]
      exact ⟨_, List.mem_singleton_self _, List.nil_prefix⟩
    | succ n ih =>
      obtain ⟨l, hl, hlw⟩ := ih
      have hstep := stageStep_leafExpansion_F c hF hFR n
      rcases (hstep.1 l hl).classify_word hlw with ⟨l', hl', hl'w⟩ | ⟨e, he, rfl⟩
      · have hmem := hstep.2.1.mem_iff.mp (List.mem_flatMap.mpr ⟨l, hl, hl'⟩)
        rcases List.mem_append.mp hmem with hm | hc
        · exact ⟨l', hm, hl'w⟩
        · exact False.elim (hnoneF n l' hc hl'w)
      · have hmemE := hstep.2.2.mem_iff.mp (List.mem_flatMap.mpr ⟨l, hl, he⟩)
        exact False.elim (hno n e hmemE rfl)
  classical
  let lOf : ℕ → StageLeaf := fun n ↦ (hex_pref n).choose
  have hlOf_mem : ∀ n : ℕ, lOf n ∈ stageFMinus c capF capR n := fun n ↦
    (hex_pref n).choose_spec.1
  have hlOf_pref : ∀ n : ℕ, (lOf n).1 <+: w := fun n ↦
    (hex_pref n).choose_spec.2
  have hlOf_step : ∀ n : ℕ, (lOf n).1 <+: (lOf (n + 1)).1 := by
    intro n
    have hstep := stageStep_leafExpansion_F c hF hFR n
    have hpool := (stageFMinus_and_FCirc_poolInv c hF hFR n).1
    rw [leafPoolInv_def] at hpool
    have hmem := hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ (hlOf_mem (n + 1)))
    obtain ⟨m, hm, hml⟩ := List.mem_flatMap.mp hmem
    have hm_pref : m.1 <+: w := ((hstep.1 m hm).mem_leaves_prefix hml).trans (hlOf_pref (n + 1))
    have heq : m = lOf n := by
      rcases prefix_or_prefix hm_pref (hlOf_pref n) with h1 | h2
      · exact hpool.2.1 m hm (lOf n) (hlOf_mem n) h1
      · exact (hpool.2.1 (lOf n) (hlOf_mem n) m hm h2).symm
    subst heq
    exact (hstep.1 _ hm).mem_leaves_prefix hml
  have hlOf_mono : ∀ {m n : ℕ}, m ≤ n → (lOf m).1 <+: (lOf n).1 := fun hmn ↦ by
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step k _ ih => exact ih.trans (hlOf_step k)
  have hex_diff : ∃ k : ℕ, ∃ n : ℕ, w.length - (lOf n).1.length = k :=
    ⟨w.length - (lOf 0).1.length, 0, rfl⟩
  let k₀ := Nat.find hex_diff
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex_diff
  have hlOf_eq_len : ∀ m ≥ n₀, (lOf m).1 = (lOf n₀).1 := fun m hm ↦ by
    have hle1 : (lOf n₀).1.length ≤ (lOf m).1.length := (hlOf_mono hm).length_le
    have hle2 : (lOf m).1.length ≤ w.length := (hlOf_pref m).length_le
    have hnot_lt : ¬ w.length - (lOf m).1.length < k₀ :=
      fun hlt ↦ Nat.find_min hex_diff hlt ⟨m, rfl⟩
    have hlen_eq : (lOf m).1.length = (lOf n₀).1.length := by omega
    exact ((hlOf_mono hm).eq_of_length_le hlen_eq.le).symm
  have hlOf_const : ∀ k : ℕ, lOf (n₀ + k) = lOf n₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep := stageStep_leafExpansion_F c hF hFR (n₀ + k)
      have hpool := (stageFMinus_and_FCirc_poolInv c hF hFR (n₀ + k)).1
      rw [leafPoolInv_def] at hpool
      have hmem := hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ (hlOf_mem (n₀ + k + 1)))
      obtain ⟨m, hm, hml⟩ := List.mem_flatMap.mp hmem
      have hm_pref : m.1 <+: w :=
        ((hstep.1 m hm).mem_leaves_prefix hml).trans (hlOf_pref (n₀ + k + 1))
      have heq : m = lOf (n₀ + k) := by
        rcases prefix_or_prefix hm_pref (hlOf_pref (n₀ + k)) with h1 | h2
        · exact hpool.2.1 m hm (lOf (n₀ + k)) (hlOf_mem (n₀ + k)) h1
        · exact (hpool.2.1 (lOf (n₀ + k)) (hlOf_mem (n₀ + k)) m hm h2).symm
      subst heq
      have hroot := (hstep.1 (lOf (n₀ + k)) hm).root_spec
      rcases hroot with ⟨_, hl_sing⟩ | ⟨e, he, he1, _⟩
      · dsimp only at hl_sing hml
        rw [hl_sing, List.mem_singleton] at hml
        rw [hml, ih]
      · have hnot := (hstep.1 (lOf (n₀ + k)) hm).not_leaf_prefix_emit hml he
        have heq_str : (lOf (n₀ + k + 1)).1 = e.1 :=
          (hlOf_eq_len (n₀ + k + 1) (by omega)).trans
            ((hlOf_eq_len (n₀ + k) (by omega)).symm.trans he1.symm)
        exact False.elim (hnot (heq_str ▸ List.prefix_rfl))
  have hnd : (assignPos (lOf n₀).2.1).Nodup := by
    have hpool := (stageFMinus_and_FCirc_poolInv c hF hFR n₀).1
    rw [leafPoolInv_def] at hpool
    exact (hpool.2.2.1 (lOf n₀) (hlOf_mem n₀)).1
  have hne : (assignCyl (lOf n₀).2.1).Nonempty :=
    nonempty_assignCyl_iff_isSelfConsistent.mpr (isSelfConsistent_of_nodup_assignPos hnd)
  obtain ⟨ρ, σ, hρl, _, hσ_comp, hρσ⟩ := exists_computable_preimage_of_eventually_false hne
  have hσ_nonMLR : ¬ IsMartinLofRandom σ := not_isMartinLofRandom_of_computable hσ_comp
  obtain ⟨_, _, y, _, heq_y, _⟩ := stageFMinus_inv c hF hFR n₀ (lOf n₀) (hlOf_mem n₀)
  have hρc : ρ ∈ assignCyl (stringAssign c) :=
    assignRefines_iff.mpr (fun pb hpb ↦ (assignEquiv_iff.mp heq_y pb).mpr
      (List.mem_append_left _ hpb)) |>.assignCyl_subset hρl
  obtain ⟨n, ex, hex, hρex⟩ := (prop_stage c hF hFR).1 σ hσ_nonMLR ρ ⟨hρc, hρσ⟩
  have hρ_set : ρ ∈ paperEncoding.set (stageWord c capF capR n) := by
    have hcov := (prop_stage c hF hFR).2.2 n
    have hmem : ρ ∈ ⋃ e ∈ stageExits c capF capR n, assignCyl (stringAssign e.2.2.1) :=
      Set.mem_iUnion₂.mpr ⟨ex, hex, hρex⟩
    rw [hcov] at hmem
    exact hmem.2
  let m := max n₀ (n + 1)
  have hl_m : lOf n₀ ∈ stageFMinus c capF capR m := by
    have heq_m : lOf m = lOf n₀ := by
      have : m = n₀ + (m - n₀) := (Nat.add_sub_cancel' (le_max_left n₀ (n + 1))).symm
      rw [this]; exact hlOf_const (m - n₀)
    rw [← heq_m]; exact hlOf_mem m
  have hdisj := disjoint_stageFMinus_stageWord c hF hFR (Nat.lt_of_succ_le (le_max_right n₀ (n +
    1)))
    hl_m
  exact Set.disjoint_left.mp hdisj hρl hρ_set

private lemma stage_exists_exit_prefix_R (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (w : List Bool)
    (hno : ∀ n : ℕ, ∀ e ∈ stageEmitsR c capF capR n, e.1 ≠ w) :
    ∃ n : ℕ, ∃ ex ∈ stageExits c capF capR n, ex.2.1 <+: w := by
  by_contra hnone
  push Not at hnone
  have hnoneR : ∀ n : ℕ, ∀ rCirc ∈ stageRCirc c capF capR n, ¬ rCirc.1 <+: w := by
    intro n rCirc hr hp
    obtain ⟨fCirc, hf, heqv⟩ := (lemma_FR_exit_seqs c hF hFR n).2.2.2.1 rCirc hr
    obtain ⟨r₀, hr₀, c', _, _, heqv_f, heqv_r, _, _, _, hex⟩ :=
      (lemma_FR_exit_seqs c hF hFR n).2.2.1 fCirc hf
    have heqv_rr0 : AssignEquiv rCirc.2.1 r₀.2.1 := (assignEquiv_def _ _).mpr
      ⟨((assignEquiv_def _ _).mp heqv).2.trans
        (((assignEquiv_def _ _).mp heqv_f).1.trans ((assignEquiv_def _ _).mp heqv_r).2),
       ((assignEquiv_def _ _).mp heqv_r).1.trans
        (((assignEquiv_def _ _).mp heqv_f).2.trans ((assignEquiv_def _ _).mp heqv).1)⟩
    have hpool_r := (stageRMinus_and_RCirc_poolInv c hF hFR n).2
    rw [leafPoolInv_def] at hpool_r
    have hr_eq : rCirc = r₀ := by
      by_contra hne
      obtain ⟨α, hα⟩ := nonempty_assignCyl_iff_isSelfConsistent.mpr
        (isSelfConsistent_of_nodup_assignPos (hpool_r.2.2.1 rCirc hr).1)
      have hα₀ : α ∈ assignCyl r₀.2.1 := heqv_rr0.assignCyl_eq ▸ hα
      exact Set.disjoint_left.mp (hpool_r.2.2.2 rCirc hr r₀ hr₀ hne) hα hα₀
    subst hr_eq
    exact hnone n _ hex hp
  have hex_pref : ∀ n : ℕ, ∃ l ∈ stageRMinus c capF capR n, l.1 <+: w := by
    intro n
    induction n with
    | zero =>
      rw [stageRMinus_zero]
      exact ⟨_, List.mem_singleton_self _, List.nil_prefix⟩
    | succ n ih =>
      obtain ⟨l, hl, hlw⟩ := ih
      have hstep := stageStep_leafExpansion_R c hF hFR n
      rcases (hstep.1 l hl).classify_word hlw with ⟨l', hl', hl'w⟩ | ⟨e, he, rfl⟩
      · have hmem := hstep.2.1.mem_iff.mp (List.mem_flatMap.mpr ⟨l, hl, hl'⟩)
        rcases List.mem_append.mp hmem with hm | hc
        · exact ⟨l', hm, hl'w⟩
        · exact False.elim (hnoneR n l' hc hl'w)
      · have hmemE := hstep.2.2.mem_iff.mp (List.mem_flatMap.mpr ⟨l, hl, he⟩)
        exact False.elim (hno n e hmemE rfl)
  classical
  let lOf : ℕ → StageLeaf := fun n ↦ (hex_pref n).choose
  have hlOf_mem : ∀ n : ℕ, lOf n ∈ stageRMinus c capF capR n := fun n ↦
    (hex_pref n).choose_spec.1
  have hlOf_pref : ∀ n : ℕ, (lOf n).1 <+: w := fun n ↦
    (hex_pref n).choose_spec.2
  have hlOf_step : ∀ n : ℕ, (lOf n).1 <+: (lOf (n + 1)).1 := by
    intro n
    have hstep := stageStep_leafExpansion_R c hF hFR n
    have hpool := (stageRMinus_and_RCirc_poolInv c hF hFR n).1
    rw [leafPoolInv_def] at hpool
    have hmem := hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ (hlOf_mem (n + 1)))
    obtain ⟨m, hm, hml⟩ := List.mem_flatMap.mp hmem
    have hm_pref : m.1 <+: w := ((hstep.1 m hm).mem_leaves_prefix hml).trans (hlOf_pref (n + 1))
    have heq : m = lOf n := by
      rcases prefix_or_prefix hm_pref (hlOf_pref n) with h1 | h2
      · exact hpool.2.1 m hm (lOf n) (hlOf_mem n) h1
      · exact (hpool.2.1 (lOf n) (hlOf_mem n) m hm h2).symm
    subst heq
    exact (hstep.1 _ hm).mem_leaves_prefix hml
  have hlOf_mono : ∀ {m n : ℕ}, m ≤ n → (lOf m).1 <+: (lOf n).1 := fun hmn ↦ by
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step k _ ih => exact ih.trans (hlOf_step k)
  have hex_diff : ∃ k : ℕ, ∃ n : ℕ, w.length - (lOf n).1.length = k :=
    ⟨w.length - (lOf 0).1.length, 0, rfl⟩
  let k₀ := Nat.find hex_diff
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex_diff
  have hlOf_eq_len : ∀ m ≥ n₀, (lOf m).1 = (lOf n₀).1 := fun m hm ↦ by
    have hle1 : (lOf n₀).1.length ≤ (lOf m).1.length := (hlOf_mono hm).length_le
    have hle2 : (lOf m).1.length ≤ w.length := (hlOf_pref m).length_le
    have hnot_lt : ¬ w.length - (lOf m).1.length < k₀ :=
      fun hlt ↦ Nat.find_min hex_diff hlt ⟨m, rfl⟩
    have hlen_eq : (lOf m).1.length = (lOf n₀).1.length := by omega
    exact ((hlOf_mono hm).eq_of_length_le hlen_eq.le).symm
  have hlOf_const : ∀ k : ℕ, lOf (n₀ + k) = lOf n₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep := stageStep_leafExpansion_R c hF hFR (n₀ + k)
      have hpool := (stageRMinus_and_RCirc_poolInv c hF hFR (n₀ + k)).1
      rw [leafPoolInv_def] at hpool
      have hmem := hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ (hlOf_mem (n₀ + k + 1)))
      obtain ⟨m, hm, hml⟩ := List.mem_flatMap.mp hmem
      have hm_pref : m.1 <+: w :=
        ((hstep.1 m hm).mem_leaves_prefix hml).trans (hlOf_pref (n₀ + k + 1))
      have heq : m = lOf (n₀ + k) := by
        rcases prefix_or_prefix hm_pref (hlOf_pref (n₀ + k)) with h1 | h2
        · exact hpool.2.1 m hm (lOf (n₀ + k)) (hlOf_mem (n₀ + k)) h1
        · exact (hpool.2.1 (lOf (n₀ + k)) (hlOf_mem (n₀ + k)) m hm h2).symm
      subst heq
      have hroot := (hstep.1 (lOf (n₀ + k)) hm).root_spec
      rcases hroot with ⟨_, hl_sing⟩ | ⟨e, he, he1, _⟩
      · dsimp only at hl_sing hml
        rw [hl_sing, List.mem_singleton] at hml
        rw [hml, ih]
      · have hnot := (hstep.1 (lOf (n₀ + k)) hm).not_leaf_prefix_emit hml he
        have heq_str : (lOf (n₀ + k + 1)).1 = e.1 :=
          (hlOf_eq_len (n₀ + k + 1) (by omega)).trans
            ((hlOf_eq_len (n₀ + k) (by omega)).symm.trans he1.symm)
        exact False.elim (hnot (heq_str ▸ List.prefix_rfl))
  have hnd : (assignPos (lOf n₀).2.1).Nodup := by
    have hpool := (stageRMinus_and_RCirc_poolInv c hF hFR n₀).1
    rw [leafPoolInv_def] at hpool
    exact (hpool.2.2.1 (lOf n₀) (hlOf_mem n₀)).1
  have hne : (assignCyl (lOf n₀).2.1).Nonempty :=
    nonempty_assignCyl_iff_isSelfConsistent.mpr (isSelfConsistent_of_nodup_assignPos hnd)
  obtain ⟨ρ, σ, hρl, _, hσ_comp, hρσ⟩ := exists_computable_preimage_of_eventually_false hne
  have hσ_nonMLR : ¬ IsMartinLofRandom σ := not_isMartinLofRandom_of_computable hσ_comp
  have href := (stageRMinus_inv c hF hFR n₀ (lOf n₀) (hlOf_mem n₀)).2.1
  have hρc : ρ ∈ assignCyl (stringAssign c) := href.assignCyl_subset hρl
  obtain ⟨n, ex, hex, hρex⟩ := (prop_stage c hF hFR).1 σ hσ_nonMLR ρ ⟨hρc, hρσ⟩
  have hρ_set : ρ ∈ paperEncoding.set (stageWord c capF capR n) := by
    have hcov := (prop_stage c hF hFR).2.2 n
    have hmem : ρ ∈ ⋃ e ∈ stageExits c capF capR n, assignCyl (stringAssign e.2.2.1) :=
      Set.mem_iUnion₂.mpr ⟨ex, hex, hρex⟩
    rw [hcov] at hmem
    exact hmem.2
  let m := max n₀ (n + 1)
  have hl_m : lOf n₀ ∈ stageRMinus c capF capR m := by
    have heq_m : lOf m = lOf n₀ := by
      have : m = n₀ + (m - n₀) := (Nat.add_sub_cancel' (le_max_left n₀ (n + 1))).symm
      rw [this]; exact hlOf_const (m - n₀)
    rw [← heq_m]; exact hlOf_mem m
  have hdisj := disjoint_stageRMinus_stageWord c hF hFR (Nat.lt_of_succ_le (le_max_right n₀ (n +
    1)))
    hl_m
  exact Set.disjoint_left.mp hdisj hρl hρ_set

lemma exists_emit_globalState_A (w : List Bool) :
    ∃ t : ℕ, ∃ e ∈ (globalState t).2.1, e.1 = w := by
  by_contra hno
  push Not at hno
  suffices hrec : ∀ k : ℕ, ∀ t₀ id : ℕ, ∀ hid : id < (globalState t₀).1.length,
      let stg := (globalState t₀).1[id]
      stg.1 <+: w → stg.2.2.2.2.2.1 = 0 → w.length - stg.1.length = k → False by
    exact hrec w.length 0 0 (by simp) (by simp [rootStage_def]) (by simp [rootStage_def])
      (by simp [rootStage_def])
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t₀ id hid stg hpref hiter hdiff
    have hinv := ((globalStateInv_def _).mp (globalState_inv t₀)).1 stg (List.getElem_mem hid)
    rw [activeStageInv_def] at hinv
    rcases hinv with ⟨hcapA, hcapB, _⟩
    let a₀ := stg.1
    let c := stg.2.2.1
    let capA := stg.2.2.2.1
    let capB := stg.2.2.2.2.1
    let isAB := decide (capA ≤ capB)
    let capF := if isAB then capA else capB
    let capR := if isAB then capB else capA
    have hF : 0 < capF := by dsimp only [capF, isAB]; split_ifs <;> assumption
    have hFR : capF ≤ capR := by
      dsimp only [capF, capR, isAB]
      simp only [decide_eq_true_eq]
      split_ifs with hle
      · exact hle
      · exact (not_le.mp hle).le
    have hno_step : ∀ n : ℕ,
        (if isAB then ∀ e ∈ stageEmitsF c capF capR n, e.1 ≠ w.drop a₀.length
         else ∀ e ∈ stageEmitsR c capF capR n, e.1 ≠ w.drop a₀.length) := by
      intro n
      obtain ⟨t, ht0, hlen, hit, hunp⟩ := exists_step_of_stage hid n
      have hst_inv := ((globalStateInv_def _).mp (globalState_inv t)).1 _ (List.getElem_mem hlen)
      rw [activeStageInv_def] at hst_inv
      have hpref_t := globalState_stages_prefix_of_lt ht0 hid
      have hit' : (globalState t).1[id].2.2.2.2.2.1 = n := by
        dsimp only [stg] at hiter
        rw [hit, hiter, zero_add]
      have heq_em : (globalState (t + 1)).2.1 =
          (globalState t).2.1 ++ (stepActiveStage (globalState t).1[id]).2.1 := by
        rw [globalState_succ, globalStep_def, hunp, List.getElem?_eq_getElem hlen]
      have hstage_eq : (globalState t).1[id].1 = a₀ ∧
          (globalState t).1[id].2.2.1 = c ∧
          (globalState t).1[id].2.2.2.1 = capA ∧
          (globalState t).1[id].2.2.2.2.1 = capB :=
        ⟨hpref_t.2.1, hpref_t.2.2.2.1, hpref_t.2.2.2.2.1, hpref_t.2.2.2.2.2⟩
      by_cases hAB : capA ≤ capB
      · have hisAB : isAB = true := decide_eq_true hAB
        have hAB_eq : (capA ≤ capB) = True := eq_true hAB
        have hcapF_eq : capF = capA := by dsimp only [capF]; rw [hisAB]; rfl
        have hcapR_eq : capR = capB := by dsimp only [capR]; rw [hisAB]; rfl
        simp only [hisAB, ↓reduceIte]
        intro e he heq
        have he_sh : shiftEmit a₀ (stageEtaF capF) e ∈ (globalState (t + 1)).2.1 := by
          rw [heq_em]
          apply List.mem_append_right
          rw [stepActiveStage_def]
          dsimp only
          rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2, hit']
          have hst_run := hst_inv.2.2
          rw [hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2, hit'] at hst_run
          simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte] at hst_run ⊢
          rw [hcapF_eq]
          apply List.mem_map.mpr
          refine ⟨e, ?_, rfl⟩
          rw [hcapF_eq, hcapR_eq, stageEmitsF_def, ← hst_run] at he
          exact he
        have he_w : (shiftEmit a₀ (stageEtaF capF) e).1 = w := by
          obtain ⟨r, hr⟩ := hpref
          rw [shiftEmit_def, heq]
          change stg.1 ++ (List.drop stg.1.length w) = w
          rw [← hr, List.drop_left' rfl]
        exact hno (t + 1) _ he_sh he_w
      · have hisAB : isAB = false := decide_eq_false hAB
        have hAB_eq : (capA ≤ capB) = False := eq_false hAB
        have hcapF_eq : capF = capB := by dsimp only [capF]; rw [hisAB]; rfl
        have hcapR_eq : capR = capA := by dsimp only [capR]; rw [hisAB]; rfl
        simp only [hisAB, Bool.false_eq_true, ↓reduceIte]
        intro e he heq
        have he_sh : shiftEmit a₀ (stageEtaR capR) e ∈ (globalState (t + 1)).2.1 := by
          rw [heq_em]
          apply List.mem_append_right
          rw [stepActiveStage_def]
          dsimp only
          rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2, hit']
          have hst_run := hst_inv.2.2
          rw [hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2, hit'] at hst_run
          simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte] at hst_run ⊢
          rw [hcapR_eq]
          apply List.mem_map.mpr
          refine ⟨e, ?_, rfl⟩
          rw [hcapF_eq, hcapR_eq, stageEmitsR_def, ← hst_run] at he
          exact he
        have he_w : (shiftEmit a₀ (stageEtaR capR) e).1 = w := by
          obtain ⟨r, hr⟩ := hpref
          rw [shiftEmit_def, heq]
          change stg.1 ++ (List.drop stg.1.length w) = w
          rw [← hr, List.drop_left' rfl]
        exact hno (t + 1) _ he_sh he_w
    have hex_step : ∃ n : ℕ, ∃ ex ∈ stageExits c capF capR n,
        (if isAB then ex.1 else ex.2.1) <+: w.drop a₀.length := by
      by_cases hAB : capA ≤ capB
      · have hisAB : isAB = true := decide_eq_true hAB
        simp only [hisAB, ↓reduceIte] at hno_step ⊢
        exact stage_exists_exit_prefix_F c hF hFR (w.drop a₀.length) hno_step
      · have hisAB : isAB = false := decide_eq_false hAB
        simp only [hisAB, Bool.false_eq_true, ↓reduceIte] at hno_step ⊢
        exact stage_exists_exit_prefix_R c hF hFR (w.drop a₀.length) hno_step
    obtain ⟨n, ex, hex, hex_pref⟩ := hex_step
    obtain ⟨t, ht0, hlen, hit, hunp⟩ := exists_step_of_stage hid n
    have hpref_t := globalState_stages_prefix_of_lt ht0 hid
    have hst_inv := ((globalStateInv_def _).mp (globalState_inv t)).1 _ (List.getElem_mem hlen)
    rw [activeStageInv_def] at hst_inv
    have hit' : (globalState t).1[id].2.2.2.2.2.1 = n := by
      dsimp only [stg] at hiter
      rw [hit, hiter, zero_add]
    have hstage_eq : (globalState t).1[id].1 = a₀ ∧
        (globalState t).1[id].2.1 = stg.2.1 ∧
        (globalState t).1[id].2.2.1 = c ∧
        (globalState t).1[id].2.2.2.1 = capA ∧
        (globalState t).1[id].2.2.2.2.1 = capB :=
      ⟨hpref_t.2.1, hpref_t.2.2.1, hpref_t.2.2.2.1, hpref_t.2.2.2.2.1, hpref_t.2.2.2.2.2⟩
    let ch := spawnStage a₀ stg.2.1 isAB ex
    have hch_mem : ch ∈ (globalState (t + 1)).1 := by
      rw [globalState_succ, globalStep_def, hunp, List.getElem?_eq_getElem hlen]
      apply List.mem_append_right
      rw [stepActiveStage_def]
      dsimp only
      rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit']
      have hst_run := hst_inv.2.2
      rw [hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit'] at hst_run
      have hcapF_def : (if capA ≤ capB then capA else capB) = capF := by
        dsimp only [capF, isAB]; simp only [decide_eq_true_eq]
      have hcapR_def : (if capA ≤ capB then capB else capA) = capR := by
        dsimp only [capR, isAB]; simp only [decide_eq_true_eq]
      rw [hcapF_def, hcapR_def] at hst_run
      simp only [decide_eq_true_eq, hcapF_def, hcapR_def]
      apply List.mem_map.mpr
      refine ⟨ex, ?_, rfl⟩
      rw [stageExits_def, ← hst_run] at hex
      exact hex
    obtain ⟨id', hid', hch_eq⟩ := List.mem_iff_getElem.mp hch_mem
    have hch_pref : ch.1 <+: w := by
      dsimp only [ch]
      rw [spawnStage_def]
      have hw : a₀ ++ w.drop a₀.length = w := by
        obtain ⟨r', hr'⟩ := hpref
        change stg.1 ++ List.drop stg.1.length w = w
        rw [← hr', List.drop_left' rfl]
      cases his : isAB
      · simp only [his, Bool.false_eq_true, ↓reduceIte] at hex_pref ⊢
        obtain ⟨r, hr⟩ := hex_pref
        exact ⟨r, by rw [← hw, ← hr, List.append_assoc]⟩
      · simp only [his, ↓reduceIte] at hex_pref ⊢
        obtain ⟨r, hr⟩ := hex_pref
        exact ⟨r, by rw [← hw, ← hr, List.append_assoc]⟩
    have hlen_strict : stg.1.length < ch.1.length := by
      obtain ⟨hl1, hl2⟩ := stageExit_strict_len c hF hFR n hex
      dsimp only [ch]
      rw [spawnStage_def]
      cases isAB
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append]
        dsimp only [a₀]; omega
      · simp only [↓reduceIte, List.length_append]
        dsimp only [a₀]; omega
    have hch_iter : ch.2.2.2.2.2.1 = 0 := by
      dsimp only [ch]
      rw [spawnStage_def]; cases isAB <;> rfl
    have hk_lt : w.length - ch.1.length < k := by
      have := hch_pref.length_le; omega
    exact ih (w.length - ch.1.length) hk_lt (t + 1) id' hid'
      (hch_eq ▸ hch_pref) (hch_eq ▸ hch_iter) (by rw [hch_eq])

lemma exists_emit_globalState_B (w : List Bool) :
    ∃ t : ℕ, ∃ e ∈ (globalState t).2.2, e.1 = w := by
  by_contra hno
  push Not at hno
  suffices hrec : ∀ k : ℕ, ∀ t₀ id : ℕ, ∀ hid : id < (globalState t₀).1.length,
      let stg := (globalState t₀).1[id]
      stg.2.1 <+: w → stg.2.2.2.2.2.1 = 0 → w.length - stg.2.1.length = k → False by
    exact hrec w.length 0 0 (by simp) (by simp [rootStage_def]) (by simp [rootStage_def])
      (by simp [rootStage_def])
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t₀ id hid stg hpref hiter hdiff
    have hinv := ((globalStateInv_def _).mp (globalState_inv t₀)).1 stg (List.getElem_mem hid)
    rw [activeStageInv_def] at hinv
    rcases hinv with ⟨hcapA, hcapB, _⟩
    let b₀ := stg.2.1
    let c := stg.2.2.1
    let capA := stg.2.2.2.1
    let capB := stg.2.2.2.2.1
    let isAB := decide (capA ≤ capB)
    let capF := if isAB then capA else capB
    let capR := if isAB then capB else capA
    have hF : 0 < capF := by dsimp only [capF, isAB]; split_ifs <;> assumption
    have hFR : capF ≤ capR := by
      dsimp only [capF, capR, isAB]
      simp only [decide_eq_true_eq]
      split_ifs with hle
      · exact hle
      · exact (not_le.mp hle).le
    have hno_step : ∀ n : ℕ,
        (if isAB then ∀ e ∈ stageEmitsR c capF capR n, e.1 ≠ w.drop b₀.length
         else ∀ e ∈ stageEmitsF c capF capR n, e.1 ≠ w.drop b₀.length) := by
      intro n
      obtain ⟨t, ht0, hlen, hit, hunp⟩ := exists_step_of_stage hid n
      have hst_inv := ((globalStateInv_def _).mp (globalState_inv t)).1 _ (List.getElem_mem hlen)
      rw [activeStageInv_def] at hst_inv
      have hpref_t := globalState_stages_prefix_of_lt ht0 hid
      have hit' : (globalState t).1[id].2.2.2.2.2.1 = n := by
        dsimp only [stg] at hiter
        rw [hit, hiter, zero_add]
      have heq_em : (globalState (t + 1)).2.2 =
          (globalState t).2.2 ++ (stepActiveStage (globalState t).1[id]).2.2.1 := by
        rw [globalState_succ, globalStep_def, hunp, List.getElem?_eq_getElem hlen]
      have hstage_eq : (globalState t).1[id].1 = stg.1 ∧
          (globalState t).1[id].2.1 = b₀ ∧
          (globalState t).1[id].2.2.1 = c ∧
          (globalState t).1[id].2.2.2.1 = capA ∧
          (globalState t).1[id].2.2.2.2.1 = capB :=
        ⟨hpref_t.2.1, hpref_t.2.2.1, hpref_t.2.2.2.1, hpref_t.2.2.2.2.1, hpref_t.2.2.2.2.2⟩
      by_cases hAB : capA ≤ capB
      · have hisAB : isAB = true := decide_eq_true hAB
        have hAB_eq : (capA ≤ capB) = True := eq_true hAB
        have hcapF_eq : capF = capA := by dsimp only [capF]; rw [hisAB]; rfl
        have hcapR_eq : capR = capB := by dsimp only [capR]; rw [hisAB]; rfl
        simp only [hisAB, ↓reduceIte]
        intro e he heq
        have he_sh : shiftEmit b₀ (stageEtaR capR) e ∈ (globalState (t + 1)).2.2 := by
          rw [heq_em]
          apply List.mem_append_right
          rw [stepActiveStage_def]; dsimp only
          rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2,
            hit']
          have hst_run := hst_inv.2.2
          rw [hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit'] at hst_run
          simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte] at hst_run ⊢
          rw [hcapR_eq]
          apply List.mem_map.mpr
          refine ⟨e, ?_, rfl⟩
          rw [hcapF_eq, hcapR_eq, stageEmitsR_def, ← hst_run] at he
          exact he
        have he_w : (shiftEmit b₀ (stageEtaR capR) e).1 = w := by
          obtain ⟨r, hr⟩ := hpref
          rw [shiftEmit_def, heq]
          change stg.2.1 ++ List.drop stg.2.1.length w = w
          rw [← hr, List.drop_left' rfl]
        exact hno (t + 1) _ he_sh he_w
      · have hisAB : isAB = false := decide_eq_false hAB
        have hAB_eq : (capA ≤ capB) = False := eq_false hAB
        have hcapF_eq : capF = capB := by dsimp only [capF]; rw [hisAB]; rfl
        have hcapR_eq : capR = capA := by dsimp only [capR]; rw [hisAB]; rfl
        simp only [hisAB, Bool.false_eq_true, ↓reduceIte]
        intro e he heq
        have he_sh : shiftEmit b₀ (stageEtaF capF) e ∈ (globalState (t + 1)).2.2 := by
          rw [heq_em]
          apply List.mem_append_right
          rw [stepActiveStage_def]; dsimp only
          rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2,
            hit']
          have hst_run := hst_inv.2.2
          rw [hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit'] at hst_run
          simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte] at hst_run ⊢
          rw [hcapF_eq]
          apply List.mem_map.mpr
          refine ⟨e, ?_, rfl⟩
          rw [hcapF_eq, hcapR_eq, stageEmitsF_def, ← hst_run] at he
          exact he
        have he_w : (shiftEmit b₀ (stageEtaF capF) e).1 = w := by
          obtain ⟨r, hr⟩ := hpref
          rw [shiftEmit_def, heq]
          change stg.2.1 ++ List.drop stg.2.1.length w = w
          rw [← hr, List.drop_left' rfl]
        exact hno (t + 1) _ he_sh he_w
    have hex_step : ∃ n : ℕ, ∃ ex ∈ stageExits c capF capR n,
        (if isAB then ex.2.1 else ex.1) <+: w.drop b₀.length := by
      by_cases hAB : capA ≤ capB
      · have hisAB : isAB = true := decide_eq_true hAB
        simp only [hisAB, ↓reduceIte] at hno_step ⊢
        exact stage_exists_exit_prefix_R c hF hFR (w.drop b₀.length) hno_step
      · have hisAB : isAB = false := decide_eq_false hAB
        simp only [hisAB, Bool.false_eq_true, ↓reduceIte] at hno_step ⊢
        exact stage_exists_exit_prefix_F c hF hFR (w.drop b₀.length) hno_step
    obtain ⟨n, ex, hex, hex_pref⟩ := hex_step
    obtain ⟨t, ht0, hlen, hit, hunp⟩ := exists_step_of_stage hid n
    have hpref_t := globalState_stages_prefix_of_lt ht0 hid
    have hst_inv := ((globalStateInv_def _).mp (globalState_inv t)).1 _ (List.getElem_mem hlen)
    rw [activeStageInv_def] at hst_inv
    have hit' : (globalState t).1[id].2.2.2.2.2.1 = n := by
      dsimp only [stg] at hiter
      rw [hit, hiter, zero_add]
    have hstage_eq : (globalState t).1[id].1 = stg.1 ∧
        (globalState t).1[id].2.1 = b₀ ∧
        (globalState t).1[id].2.2.1 = c ∧
        (globalState t).1[id].2.2.2.1 = capA ∧
        (globalState t).1[id].2.2.2.2.1 = capB :=
      ⟨hpref_t.2.1, hpref_t.2.2.1, hpref_t.2.2.2.1, hpref_t.2.2.2.2.1, hpref_t.2.2.2.2.2⟩
    let ch := spawnStage stg.1 b₀ isAB ex
    have hch_mem : ch ∈ (globalState (t + 1)).1 := by
      rw [globalState_succ, globalStep_def, hunp, List.getElem?_eq_getElem hlen]
      apply List.mem_append_right
      rw [stepActiveStage_def]; dsimp only
      rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit']
      have hst_run := hst_inv.2.2
      rw [hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit'] at hst_run
      have hcapF_def : (if capA ≤ capB then capA else capB) = capF := by
        dsimp only [capF, isAB]; simp only [decide_eq_true_eq]
      have hcapR_def : (if capA ≤ capB then capB else capA) = capR := by
        dsimp only [capR, isAB]; simp only [decide_eq_true_eq]
      rw [hcapF_def, hcapR_def] at hst_run
      simp only [decide_eq_true_eq, hcapF_def, hcapR_def]
      apply List.mem_map.mpr
      refine ⟨ex, ?_, rfl⟩
      rw [stageExits_def, ← hst_run] at hex
      exact hex
    obtain ⟨id', hid', hch_eq⟩ := List.mem_iff_getElem.mp hch_mem
    have hch_pref : ch.2.1 <+: w := by
      dsimp only [ch]
      rw [spawnStage_def]
      have hw : b₀ ++ w.drop b₀.length = w := by
        obtain ⟨r', hr'⟩ := hpref
        change stg.2.1 ++ List.drop stg.2.1.length w = w
        rw [← hr', List.drop_left' rfl]
      cases his : isAB
      · simp only [his, Bool.false_eq_true, ↓reduceIte] at hex_pref ⊢
        obtain ⟨r, hr⟩ := hex_pref
        exact ⟨r, by rw [← hw, ← hr, List.append_assoc]⟩
      · simp only [his, ↓reduceIte] at hex_pref ⊢
        obtain ⟨r, hr⟩ := hex_pref
        exact ⟨r, by rw [← hw, ← hr, List.append_assoc]⟩
    have hlen_strict : stg.2.1.length < ch.2.1.length := by
      obtain ⟨hl1, hl2⟩ := stageExit_strict_len c hF hFR n hex
      dsimp only [ch]
      rw [spawnStage_def]
      cases isAB
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append]
        dsimp only [b₀]; omega
      · simp only [↓reduceIte, List.length_append]
        dsimp only [b₀]; omega
    have hch_iter : ch.2.2.2.2.2.1 = 0 := by
      dsimp only [ch]
      rw [spawnStage_def]; cases isAB <;> rfl
    have hk_lt : w.length - ch.2.1.length < k := by
      have := hch_pref.length_le; omega
    exact ih (w.length - ch.2.1.length) hk_lt (t + 1) id' hid'
      (hch_eq ▸ hch_pref) (hch_eq ▸ hch_iter) (by rw [hch_eq])

end TotalityProof

section MainStrategiesAndTheorem

private def findEmitAt (emitsOf : ℕ → List BetEmit) (w : List Bool) (t : ℕ) : Option BetEmit :=
  (emitsOf t).find? fun e ↦ decide (e.1 = w)

private lemma exists_findEmitAt_isSome (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) (w : List Bool) :
    ∃ t : ℕ, (findEmitAt emitsOf w t).isSome = true := by
  obtain ⟨t, e, he, hew⟩ := htot w
  exact ⟨t, List.find?_isSome.mpr ⟨e, he, decide_eq_true hew⟩⟩

private def firstEmitTime (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) (w : List Bool) : ℕ :=
  Nat.find (exists_findEmitAt_isSome emitsOf htot w)

private def emitFor (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) (w : List Bool) : BetEmit :=
  (findEmitAt emitsOf w (firstEmitTime emitsOf htot w)).getD ([], 0, 0, 0)

private lemma emitFor_mem (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) (w : List Bool) :
    emitFor emitsOf htot w ∈ emitsOf (firstEmitTime emitsOf htot w) ∧
      (emitFor emitsOf htot w).1 = w := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (Nat.find_spec (exists_findEmitAt_isSome emitsOf htot w))
  have heq : emitFor emitsOf htot w = e := by
    dsimp only [emitFor, firstEmitTime]
    rw [he]
    rfl
  rw [heq]
  exact ⟨List.mem_of_find?_eq_some he,
    decide_eq_true_eq.mp (List.find?_some (p := fun e : BetEmit ↦ decide (e.1 = w)) he)⟩

private lemma emitFor_eq_of_mem {emitsOf : ℕ → List BetEmit}
    (hmono : ∀ {m n : ℕ}, m ≤ n → emitsOf m <+: emitsOf n)
    (htree : ∀ t : ℕ, ∃ leaves : List StageLeaf, LeafExpansion ([], [], 1) leaves (emitsOf t))
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w)
    {t : ℕ} {e : BetEmit} (he : e ∈ emitsOf t) :
    emitFor emitsOf htot e.1 = e := by
  let t' := max t (firstEmitTime emitsOf htot e.1)
  obtain ⟨leaves, hT⟩ := htree t'
  have he1 : emitFor emitsOf htot e.1 ∈ emitsOf t' :=
    (hmono (le_max_right _ _)).subset (emitFor_mem emitsOf htot e.1).1
  have he2 : e ∈ emitsOf t' := (hmono (le_max_left _ _)).subset he
  exact nodup_map_eq_of_mem hT.nodup_fst_emits he1 he2
    (emitFor_mem emitsOf htot e.1).2

private def scanOf (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) (w : List Bool) : ℕ :=
  (emitFor emitsOf htot w).2.1

private def measOf (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) (w : List Bool) : ℚ :=
  if w = [] then 1
  else
    let e := emitFor emitsOf htot (w.take (w.length - 1))
    let b := w.getD (w.length - 1) false
    (if b then e.2.2.2 else e.2.2.1) / (2 : ℚ) ^ w.length

private lemma measOf_append_singleton (emitsOf : ℕ → List BetEmit)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w)
    (u : List Bool) (b : Bool) :
    measOf emitsOf htot (u ++ [b]) =
      (if b then (emitFor emitsOf htot u).2.2.2 else (emitFor emitsOf htot u).2.2.1) /
        (2 : ℚ) ^ (u.length + 1) := by
  have hne : u ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
  have htake : (u ++ [b]).take ((u ++ [b]).length - 1) = u := by
    simp [List.length_append, List.take_left' rfl]
  have hget : (u ++ [b]).getD ((u ++ [b]).length - 1) false = b := by
    simp [List.length_append]
  rw [measOf, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), htake, hget, List.length_append,
    List.length_singleton]

private noncomputable def strategyOf (emitsOf : ℕ → List BetEmit)
    (hmono : ∀ {m n : ℕ}, m ≤ n → emitsOf m <+: emitsOf n)
    (htree : ∀ t : ℕ, ∃ leaves : List StageLeaf, LeafExpansion ([], [], 1) leaves (emitsOf t))
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) : TotalBettingStrategy where
  scan := scanOf emitsOf htot
  meas := measOf emitsOf htot
  isTotalScanRule a b hba hne heq := by
    let t := max (firstEmitTime emitsOf htot a) (firstEmitTime emitsOf htot b)
    obtain ⟨leaves, hT⟩ := htree t
    have ha : emitFor emitsOf htot a ∈ emitsOf t :=
      (hmono (le_max_left _ _)).subset (emitFor_mem emitsOf htot a).1
    have hb : emitFor emitsOf htot b ∈ emitsOf t :=
      (hmono (le_max_right _ _)).subset (emitFor_mem emitsOf htot b).1
    have hsu := hT.scan_unique hb ha
      (by rwa [(emitFor_mem emitsOf htot b).2, (emitFor_mem emitsOf htot a).2])
      (by rwa [(emitFor_mem emitsOf htot b).2, (emitFor_mem emitsOf htot a).2])
    exact hsu heq
  meas_nil := by simp [measOf]
  meas_nonneg s := by
    by_cases hs : s = []
    · simp [measOf, hs]
    · simp only [measOf, hs, ↓reduceIte]
      let u := s.take (s.length - 1)
      obtain ⟨leaves, hT⟩ := htree (firstEmitTime emitsOf htot u)
      have hpr := hT.mem_emits_props (emitFor_mem emitsOf htot u).1
      apply div_nonneg
      · cases s.getD (s.length - 1) false
        · exact hpr.2.1
        · exact hpr.2.2.1
      · positivity
  meas_add a := by
    rw [measOf_append_singleton, measOf_append_singleton]
    by_cases ha : a = []
    · subst ha
      obtain ⟨leaves, hT⟩ := htree (firstEmitTime emitsOf htot [])
      rcases hT.root_spec with ⟨hnil, _⟩ | ⟨e, he, he1, he2⟩
      · have := (emitFor_mem emitsOf htot []).1
        rw [hnil] at this
        simp at this
      · have heq := emitFor_eq_of_mem hmono htree htot he
        rw [he1] at heq
        rw [heq]
        simp only [measOf, ↓reduceIte, Bool.false_eq_true, List.length_nil, zero_add, pow_one]
        linarith
    · have hne_len : 0 < a.length := List.length_pos_iff.mpr ha
      let u := a.take (a.length - 1)
      let b := a.getD (a.length - 1) false
      have ha_eq : a = u ++ [b] := by
        have hget : a[a.length - 1] = b := by
          dsimp only [b]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have ht := List.take_succ_eq_append_getElem (i := a.length - 1) (l := a) (by omega)
        rwa [Nat.sub_add_cancel hne_len, List.take_length, hget] at ht
      let t := max (firstEmitTime emitsOf htot u) (firstEmitTime emitsOf htot a)
      obtain ⟨leaves, hT⟩ := htree t
      have he_u : emitFor emitsOf htot u ∈ emitsOf t :=
        (hmono (le_max_left _ _)).subset (emitFor_mem emitsOf htot u).1
      have he_a : emitFor emitsOf htot a ∈ emitsOf t :=
        (hmono (le_max_right _ _)).subset (emitFor_mem emitsOf htot a).1
      rcases hT.emit_child he_u b with ⟨l, hl, hl1, _⟩ | ⟨e', he', he'1, he'2⟩
      · have hnot := hT.not_leaf_prefix_emit hl he_a
        have hbad : l.1 = (emitFor emitsOf htot a).1 := by
          rw [hl1, (emitFor_mem emitsOf htot u).2, ← ha_eq, (emitFor_mem emitsOf htot a).2]
        exact False.elim (hnot (hbad ▸ List.prefix_rfl))
      · have he'1' : e'.1 = a := by
          rwa [(emitFor_mem emitsOf htot u).2, ← ha_eq] at he'1
        have heq_ea := emitFor_eq_of_mem hmono htree htot he'
        rw [he'1'] at heq_ea
        rw [heq_ea, ha_eq, measOf_append_singleton, List.length_append, List.length_singleton]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← add_div, he'2]
        have hpow : (2 : ℚ) ^ (u.length + 1 + 1) = 2 * (2 : ℚ) ^ (u.length + 1) := by
          rw [pow_succ']
        rw [hpow]
        ring

private lemma computable_emitFor {emitsOf : ℕ → List BetEmit} (hc : Computable emitsOf)
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w) :
    Computable (emitFor emitsOf htot) := by
  have hfind : Primrec (fun q : List BetEmit × List Bool ↦
      q.1.find? (fun e ↦ decide (e.1 = q.2))) :=
    Primrec.list_find? Primrec.fst
      (Primrec₂.mk <| Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst))
  have hfind_c : Computable (fun q : List Bool × ℕ ↦ findEmitAt emitsOf q.1 q.2) :=
    (hfind.to_comp.comp ((hc.comp Computable.snd).pair Computable.fst)).of_eq fun _ ↦ rfl
  have hpred : ComputablePred (fun q : List Bool × ℕ ↦ (findEmitAt emitsOf q.1 q.2).isSome =
    true) :=
    ComputablePred.computable_iff.mpr
      ⟨fun q ↦ (findEmitAt emitsOf q.1 q.2).isSome,
        Primrec.option_isSome.to_comp.comp hfind_c, rfl⟩
  have htime : Computable (firstEmitTime emitsOf htot) :=
    Computable.find hpred (exists_findEmitAt_isSome emitsOf htot)
  exact (Primrec.option_getD.to_comp.comp
    (hfind_c.comp (Computable.id.pair htime)) (Computable.const ([], 0, 0, 0))).of_eq fun _ ↦ rfl

private lemma isTotalComputableStrategy_strategyOf {emitsOf : ℕ → List BetEmit}
    (hmono : ∀ {m n : ℕ}, m ≤ n → emitsOf m <+: emitsOf n)
    (htree : ∀ t : ℕ, ∃ leaves : List StageLeaf, LeafExpansion ([], [], 1) leaves (emitsOf t))
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w)
    (hc : Computable emitsOf) :
    IsTotalComputableStrategy (strategyOf emitsOf hmono htree htot) := by
  rw [isTotalComputableStrategy_def]
  have he := computable_emitFor hc htot
  refine ⟨Computable.fst.comp (Computable.snd.comp he), ?_⟩
  have his_nil : Computable (fun w : List Bool ↦ decide (w = ([] : List Bool))) :=
    Primrec.eq.decide.to_comp.comp Computable.id (Computable.const [])
  have hlen_sub : Computable (fun w : List Bool ↦ w.length - 1) :=
    Primrec.nat_sub.to_comp.comp Primrec.list_length.to_comp (Computable.const 1)
  have hu : Computable (fun w : List Bool ↦ w.take (w.length - 1)) :=
    Primrec.list_take.to_comp.comp hlen_sub Computable.id
  have hb : Computable (fun w : List Bool ↦ w.getD (w.length - 1) false) :=
    (Primrec.list_getD false).to_comp.comp Computable.id hlen_sub
  have heu := he.comp hu
  have hnum := Computable.cond hb
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp heu)))
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp heu)))
  have hden := computable_rat_pow.comp (Computable.const (2 : ℚ))
    (Primrec.list_length (α := Bool)).to_comp
  exact (Computable.cond his_nil (Computable.const (1 : ℚ))
    (computable_rat_div.comp hnum hden)).of_eq fun w ↦ by
    dsimp only [strategyOf, measOf]
    by_cases hw : w = [] <;> simp [hw]

private lemma strategyOf_capital_and_assign {emitsOf : ℕ → List BetEmit}
    (hmono : ∀ {m n : ℕ}, m ≤ n → emitsOf m <+: emitsOf n)
    (htree : ∀ t : ℕ, ∃ leaves : List StageLeaf, LeafExpansion ([], [], 1) leaves (emitsOf t))
    (htot : ∀ w : List Bool, ∃ t : ℕ, ∃ e ∈ emitsOf t, e.1 = w)
    {t : ℕ} {leaves : List StageLeaf} (hT : LeafExpansion ([], [], 1) leaves (emitsOf t))
    {l : StageLeaf} (hl : l ∈ leaves) :
    (strategyOf emitsOf hmono htree htot).capital l.1 = l.2.2 ∧
      AssignEquiv l.2.1 (totalScanAssign (strategyOf emitsOf hmono htree htot).scan l.1) := by
  let S := strategyOf emitsOf hmono htree htot
  refine ⟨?_, ?_⟩
  · rw [TotalBettingStrategy.capital_def]
    by_cases hl1 : l.1 = []
    · rcases hT.root_spec with ⟨_, hsing⟩ | ⟨e, he, he1, _⟩
      · rw [hsing, List.mem_singleton] at hl
        subst hl
        simp [strategyOf, measOf]
      · exact False.elim (hT.not_leaf_prefix_emit hl he (by rw [hl1, he1]))
    · have hne_len : 0 < l.1.length := List.length_pos_iff.mpr hl1
      let u := l.1.take (l.1.length - 1)
      let b := l.1.getD (l.1.length - 1) false
      have hl_eq : l.1 = u ++ [b] := by
        have hget : l.1[l.1.length - 1] = b := by
          dsimp only [b]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have ht := List.take_succ_eq_append_getElem (i := l.1.length - 1) (l := l.1) (by omega)
        rwa [Nat.sub_add_cancel hne_len, List.take_length, hget] at ht
      have hu_pref : ([] : List Bool) <+: u := List.nil_prefix
      rcases hT.classify_word hu_pref with ⟨l', hl', hl'u⟩ | ⟨e, he, heu⟩
      · have hl'l : l'.1 <+: l.1 := hl'u.trans (hl_eq ▸ List.prefix_append u [b])
        have heq_ll' := hT.prefix_leaves_eq.2 l' hl' l hl hl'l
        have hlen := hl'u.length_le
        rw [heq_ll', hl_eq, List.length_append, List.length_singleton] at hlen
        omega
      · rcases hT.emit_child he b with ⟨l', hl', hl'1, hl'2⟩ | ⟨e', he', he'1, _⟩
        · have heq_ll' : l' = l := hT.prefix_leaves_eq.2 l' hl' l hl
            (by rw [hl'1, heu, ← hl_eq])
          subst heq_ll'
          have heq_e := emitFor_eq_of_mem hmono htree htot he
          rw [heu] at heq_e
          rw [hl_eq]
          change (2 : ℚ) ^ (u ++ [b]).length * measOf emitsOf htot (u ++ [b]) = _
          rw [measOf_append_singleton, List.length_append, List.length_singleton, heq_e, hl'2]
          have hpow : (2 : ℚ) ^ (u.length + 1) ≠ 0 := by positivity
          exact mul_div_cancel₀ _ hpow
        · have hnot := hT.not_leaf_prefix_emit hl he'
          have heq_str : l.1 = e'.1 := by rw [hl_eq, he'1, heu]
          exact False.elim (hnot (heq_str ▸ List.prefix_rfl))
  · have hpi : ∀ e ∈ emitsOf t, S.scan e.1 = e.2.1 := fun e he ↦ by
      dsimp only [S, strategyOf, scanOf]
      rw [emitFor_eq_of_mem hmono htree htot he]
    have hp := hT.pathAssign_leaf S.scan hpi hl
    let r₀ : StageLeaf := ([], [], 1)
    have hpath_eq : r₀.2.1 ++ pathAssign S.scan r₀.1 (l.1.drop r₀.1.length) =
        totalScanAssign S.scan l.1 := by
      simpa [r₀, totalScanAssign_nil] using (totalScanAssign_append S.scan [] l.1).symm
    rwa [hpath_eq] at hp

/-- Computable total nonmonotonic betting strategy `A` (`L372`, `L783-808`). -/
noncomputable def strategyA : TotalBettingStrategy :=
  strategyOf (fun t ↦ (globalState t).2.1)
    (fun h ↦ (globalState_emits_prefix_of_le h).1)
    (fun t ↦ let ⟨leavesA, hT, _⟩ := ((globalStateInv_def _).mp (globalState_inv t)).2.1
      ⟨leavesA, hT⟩)
    exists_emit_globalState_A

/-- Computable total nonmonotonic betting strategy `B` (`L372`, `L783-808`). -/
noncomputable def strategyB : TotalBettingStrategy :=
  strategyOf (fun t ↦ (globalState t).2.2)
    (fun h ↦ (globalState_emits_prefix_of_le h).2)
    (fun t ↦ let ⟨leavesB, hT, _⟩ := ((globalStateInv_def _).mp (globalState_inv t)).2.2
      ⟨leavesB, hT⟩)
    exists_emit_globalState_B

/-- `strategyA` is a total computable nonmonotonic betting strategy. -/
theorem isTotalComputableStrategy_strategyA : IsTotalComputableStrategy strategyA :=
  isTotalComputableStrategy_strategyOf
    (fun h ↦ (globalState_emits_prefix_of_le h).1)
    (fun t ↦ let ⟨leavesA, hT, _⟩ := ((globalStateInv_def _).mp (globalState_inv t)).2.1
      ⟨leavesA, hT⟩)
    exists_emit_globalState_A
    (Computable.fst.comp (Computable.snd.comp computable_globalState))

/-- `strategyB` is a total computable nonmonotonic betting strategy. -/
theorem isTotalComputableStrategy_strategyB : IsTotalComputableStrategy strategyB :=
  isTotalComputableStrategy_strategyOf
    (fun h ↦ (globalState_emits_prefix_of_le h).2)
    (fun t ↦ let ⟨leavesB, hT, _⟩ := ((globalStateInv_def _).mp (globalState_inv t)).2.2
      ⟨leavesB, hT⟩)
    exists_emit_globalState_B
    (Computable.snd.comp (Computable.snd.comp computable_globalState))


/-- For every non-Martin-Löf-random `σ` and every `ρ ∈ paperEncoding.seqImage σ`, either
`strategyA` or `strategyB` wins on `ρ`. -/
theorem strategyA_or_strategyB_winsOn_paperEncoding {σ : ℕ → Bool} (hσ : ¬ IsMartinLofRandom σ)
    {ρ : ℕ → Bool} (hρσ : ρ ∈ paperEncoding.seqImage σ) :
    strategyA.WinsOn ρ ∨ strategyB.WinsOn ρ := by
  by_contra hnot
  rw [not_or, TotalBettingStrategy.winsOn_iff_outcomeString,
    TotalBettingStrategy.winsOn_iff_outcomeString] at hnot
  push Not at hnot
  obtain ⟨⟨KA, hKA⟩, ⟨KB, hKB⟩⟩ := hnot
  let K : ℚ := max KA KB
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℚ) < (3 / 2 : ℚ))
  have hchain : ∀ d : ℕ, ∃ t id : ℕ, ∃ _ : id < (globalState t).1.length,
      let stg := (globalState t).1[id]
      stg.2.2.2.2.2.1 = 0 ∧
        (3 / 2 : ℚ) ^ d ≤ max stg.2.2.2.1 stg.2.2.2.2.1 ∧
        ρ ∈ assignCyl (stringAssign stg.2.2.1) ∧
        strategyA.capital stg.1 = stg.2.2.2.1 ∧
        stg.1 = outcomeString strategyA.scan ρ stg.1.length ∧
        strategyB.capital stg.2.1 = stg.2.2.2.2.1 ∧
        stg.2.1 = outcomeString strategyB.scan ρ stg.2.1.length := by
    intro d
    induction d with
    | zero =>
      refine ⟨0, 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [rootStage_def]
      · simp [rootStage_def]
      · simp [rootStage_def]
      · simp [rootStage_def, TotalBettingStrategy.capital_def, strategyA.meas_nil]
      · simp [rootStage_def, outcomeString_zero]
      · simp [rootStage_def, TotalBettingStrategy.capital_def, strategyB.meas_nil]
      · simp [rootStage_def, outcomeString_zero]
    | succ d ih =>
      obtain ⟨t₀, id, hid, hit0, hpow, hρc, _, _, _, _⟩ := ih
      let stg := (globalState t₀).1[id]
      have hinv := ((globalStateInv_def _).mp (globalState_inv t₀)).1 stg (List.getElem_mem hid)
      rw [activeStageInv_def] at hinv
      rcases hinv with ⟨hcapA, hcapB, _⟩
      let capF := if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then stg.2.2.2.1 else stg.2.2.2.2.1
      let capR := if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then stg.2.2.2.2.1 else stg.2.2.2.1
      have hF : 0 < capF := by dsimp only [capF]; split_ifs <;> assumption
      have hFR : capF ≤ capR := by
        dsimp only [capF, capR]; split_ifs with hle
        · exact hle
        · exact (not_le.mp hle).le
      obtain ⟨n, ex, hex, hρex⟩ := (prop_stage stg.2.2.1 hF hFR).1 σ hσ ρ ⟨hρc, hρσ⟩
      obtain ⟨_, _, hmax, _, _⟩ := (prop_stage stg.2.2.1 hF hFR).2.1 n ex hex
      obtain ⟨t, ht0, hlen, hit, hunp⟩ := exists_step_of_stage hid n
      have hpref_t := globalState_stages_prefix_of_lt ht0 hid
      have hst_inv := ((globalStateInv_def _).mp (globalState_inv t)).1 _ (List.getElem_mem hlen)
      rw [activeStageInv_def] at hst_inv
      have hit' : (globalState t).1[id].2.2.2.2.2.1 = n := by simpa [hit0] using hit
      have hstage_eq : (globalState t).1[id].1 = stg.1 ∧
          (globalState t).1[id].2.1 = stg.2.1 ∧
          (globalState t).1[id].2.2.1 = stg.2.2.1 ∧
          (globalState t).1[id].2.2.2.1 = stg.2.2.2.1 ∧
          (globalState t).1[id].2.2.2.2.1 = stg.2.2.2.2.1 :=
        ⟨hpref_t.2.1, hpref_t.2.2.1, hpref_t.2.2.2.1, hpref_t.2.2.2.2.1, hpref_t.2.2.2.2.2⟩
      let isAB := decide (stg.2.2.2.1 ≤ stg.2.2.2.2.1)
      let ch := spawnStage stg.1 stg.2.1 isAB ex
      have hch_mem : ch ∈ (globalState (t + 1)).1 := by
        rw [globalState_succ, globalStep_def, hunp, List.getElem?_eq_getElem hlen]
        apply List.mem_append_right
        rw [stepActiveStage_def]; dsimp only
        rw [hstage_eq.1, hstage_eq.2.1, hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit']
        have hst_run := hst_inv.2.2
        rw [hstage_eq.2.2.1, hstage_eq.2.2.2.1, hstage_eq.2.2.2.2, hit'] at hst_run
        simp only [decide_eq_true_eq]
        apply List.mem_map.mpr
        refine ⟨ex, ?_, rfl⟩
        rw [stageExits_def, ← hst_run] at hex
        exact hex
      obtain ⟨id', hid', hch_eq⟩ := List.mem_iff_getElem.mp hch_mem
      have hch_iter : ch.2.2.2.2.2.1 = 0 := by
        dsimp only [ch]
        rw [spawnStage_def]; cases isAB <;> rfl
      have hch_max : (3 / 2 : ℚ) ^ (d + 1) ≤ max ch.2.2.2.1 ch.2.2.2.2.1 := by
        have hmax_eq : max capF capR = max stg.2.2.2.1 stg.2.2.2.2.1 := by
          dsimp only [capF, capR]; split_ifs with hle
          · rfl
          · exact max_comm _ _
        have hch_max_eq : max ch.2.2.2.1 ch.2.2.2.2.1 = max ex.2.2.2.1 ex.2.2.2.2 := by
          dsimp only [ch]
          rw [spawnStage_def]
          cases isAB
          · exact max_comm _ _
          · rfl
        rw [hch_max_eq, pow_succ']
        calc (3 / 2 : ℚ) * (3 / 2 : ℚ) ^ d
            ≤ (3 / 2 : ℚ) * max stg.2.2.2.1 stg.2.2.2.2.1 :=
              mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ ≤ max ex.2.2.2.1 ex.2.2.2.2 := hmax_eq ▸ hmax
      have hch_c : ch.2.2.1 = ex.2.2.1 := by
        dsimp only [ch]
        rw [spawnStage_def]; cases isAB <;> rfl
      obtain ⟨leavesA, hTA, hfaA⟩ := ((globalStateInv_def _).mp (globalState_inv (t + 1))).2.1
      obtain ⟨leavesB, hTB, hfaB⟩ := ((globalStateInv_def _).mp (globalState_inv (t + 1))).2.2
      have hleafA_mem : (ch.1, stringAssign ch.2.2.1, ch.2.2.2.1) ∈
          (globalState (t + 1)).1.flatMap stageLeavesA := by
        rw [List.mem_flatMap]
        refine ⟨ch, hch_mem, ?_⟩
        dsimp only [ch]
        rw [stageLeavesA_spawnStage, List.mem_singleton, spawnStage_def]
        cases isAB <;> rfl
      have hleafB_mem : (ch.2.1, stringAssign ch.2.2.1, ch.2.2.2.2.1) ∈
          (globalState (t + 1)).1.flatMap stageLeavesB := by
        rw [List.mem_flatMap]
        refine ⟨ch, hch_mem, ?_⟩
        dsimp only [ch]
        rw [stageLeavesB_spawnStage, List.mem_singleton, spawnStage_def]
        cases isAB <;> rfl
      obtain ⟨iA, hiA, hA_eq⟩ := List.mem_iff_getElem.mp hleafA_mem
      have hiA_len : iA < leavesA.length := by have := hfaA.length_eq; omega
      have hmA : LeafMatches ((globalState (t + 1)).1.flatMap stageLeavesA)[iA]
          (leavesA[iA]'hiA_len) := by
        simpa using (List.forall₂_iff_get.mp hfaA).2 iA hiA hiA_len
      rw [hA_eq, leafMatches_def] at hmA
      have hcapA_st := strategyOf_capital_and_assign (fun h ↦ (globalState_emits_prefix_of_le h).1)
        (fun t ↦ let ⟨la, hT, _⟩ := ((globalStateInv_def _).mp (globalState_inv t)).2.1
          ⟨la, hT⟩)
        exists_emit_globalState_A hTA (List.getElem_mem hiA_len)
      rw [hmA.1, hmA.2.1] at hcapA_st
      have hscanA_eq : AssignEquiv (totalScanAssign strategyA.scan ch.1) (stringAssign ch.2.2.1) :=
        (assignEquiv_def _ _).mpr
          ⟨((assignEquiv_def _ _).mp hcapA_st.2).2.trans ((assignEquiv_def _ _).mp hmA.2.2).1,
           ((assignEquiv_def _ _).mp hmA.2.2).2.trans ((assignEquiv_def _ _).mp hcapA_st.2).1⟩
      have hρA : ρ ∈ assignCyl (totalScanAssign strategyA.scan ch.1) :=
        hscanA_eq.assignCyl_eq ▸ (hch_c ▸ hρex)
      obtain ⟨iB, hiB, hB_eq⟩ := List.mem_iff_getElem.mp hleafB_mem
      have hiB_len : iB < leavesB.length := by have := hfaB.length_eq; omega
      have hmB : LeafMatches ((globalState (t + 1)).1.flatMap stageLeavesB)[iB]
          (leavesB[iB]'hiB_len) := by
        simpa using (List.forall₂_iff_get.mp hfaB).2 iB hiB hiB_len
      rw [hB_eq, leafMatches_def] at hmB
      have hcapB_st := strategyOf_capital_and_assign (fun h ↦ (globalState_emits_prefix_of_le h).2)
        (fun t ↦ let ⟨lb, hT, _⟩ := ((globalStateInv_def _).mp (globalState_inv t)).2.2
          ⟨lb, hT⟩)
        exists_emit_globalState_B hTB (List.getElem_mem hiB_len)
      rw [hmB.1, hmB.2.1] at hcapB_st
      have hscanB_eq : AssignEquiv (totalScanAssign strategyB.scan ch.2.1)
          (stringAssign ch.2.2.1) :=
        (assignEquiv_def _ _).mpr
          ⟨((assignEquiv_def _ _).mp hcapB_st.2).2.trans ((assignEquiv_def _ _).mp hmB.2.2).1,
           ((assignEquiv_def _ _).mp hmB.2.2).2.trans ((assignEquiv_def _ _).mp hcapB_st.2).1⟩
      have hρB : ρ ∈ assignCyl (totalScanAssign strategyB.scan ch.2.1) :=
        hscanB_eq.assignCyl_eq ▸ (hch_c ▸ hρex)
      refine ⟨t + 1, id', hid', hch_eq ▸ hch_iter, hch_eq ▸ hch_max, hch_eq ▸ hch_c ▸ hρex,
        hch_eq ▸ hcapA_st.1, hch_eq ▸ eq_outcomeString_of_mem_assignCyl hρA,
        hch_eq ▸ hcapB_st.1, hch_eq ▸ eq_outcomeString_of_mem_assignCyl hρB⟩
  obtain ⟨t, id, hid, _, hpow, _, hcapA, houtA, hcapB, houtB⟩ := hchain N
  have hltA : (globalState t).1[id].2.2.2.1 < K := by
    rw [← hcapA, houtA]
    exact (hKA _).trans_le (le_max_left KA KB)
  have hltB : (globalState t).1[id].2.2.2.2.1 < K := by
    rw [← hcapB, houtB]
    exact (hKB _).trans_le (le_max_right KA KB)
  exact (hN.trans_le hpow).not_ge (max_le hltA.le hltB.le)



/-- **Theorem 4.1**: there exist a computable encoding `E` and two total
computable nonmonotonic betting strategies `A` and `B` such that for every non-Martin-Löf-random
sequence `σ` and every `ρ ∈ E.seqImage σ`, at least one of `A` or `B` wins on `ρ`. -/
theorem thm_KLR_eq_EMLR :
    ∃ (E : Encoding) (A B : TotalBettingStrategy),
      IsComputableEncoding E ∧
      IsTotalComputableStrategy A ∧
      IsTotalComputableStrategy B ∧
      ∀ σ : ℕ → Bool, ¬ IsMartinLofRandom σ →
        ∀ ρ ∈ E.seqImage σ, A.WinsOn ρ ∨ B.WinsOn ρ :=
  ⟨paperEncoding, strategyA, strategyB, isComputableEncoding_paperEncoding,
    isTotalComputableStrategy_strategyA, isTotalComputableStrategy_strategyB,
    fun _ hσ _ hρσ ↦ strategyA_or_strategyB_winsOn_paperEncoding hσ hρσ⟩

/-- `KLBettingStrategy` formulation of Theorem 4.1. -/
theorem thm_KLR_eq_EMLR_KLBettingStrategy :
    ∃ (E : Encoding) (A B : KLBettingStrategy),
      IsComputableEncoding E ∧
      ∀ σ : ℕ → Bool, ¬ IsMartinLofRandom σ →
        ∀ ρ ∈ E.seqImage σ, A.SucceedsOn ρ ∨ B.SucceedsOn ρ := by
  refine ⟨paperEncoding,
    strategyA.toKLBettingStrategy isTotalComputableStrategy_strategyA,
    strategyB.toKLBettingStrategy isTotalComputableStrategy_strategyB,
    isComputableEncoding_paperEncoding, fun σ hσ ρ hρσ ↦ ?_⟩
  rcases strategyA_or_strategyB_winsOn_paperEncoding hσ hρσ with hwA | hwB
  · left
    rw [KLBettingStrategy.succeedsOn_iff]
    intro B
    obtain ⟨n, hn⟩ := TotalBettingStrategy.winsOn_iff_outcomeString.mp hwA B
    exact ⟨n, _, _, strategyA.toKLBettingStrategy_state
      isTotalComputableStrategy_strategyA ρ n, hn⟩
  · right
    rw [KLBettingStrategy.succeedsOn_iff]
    intro B
    obtain ⟨n, hn⟩ := TotalBettingStrategy.winsOn_iff_outcomeString.mp hwB B
    exact ⟨n, _, _, strategyB.toKLBettingStrategy_state
      isTotalComputableStrategy_strategyB ρ n, hn⟩

/-- Corollary: if `σ` is not Martin-Löf random, then every `ρ ∈ paperEncoding.seqImage σ` fails
to be Kolmogorov–Loveland random. -/
theorem cor_nonMLR_imp_nonKLR_in_paperEncoding {σ : ℕ → Bool}
    (hσ : ¬ IsMartinLofRandom σ) :
    ∀ ρ ∈ paperEncoding.seqImage σ, ¬ IsKolmogorovLovelandRandom ρ := by
  intro ρ hρσ
  rcases strategyA_or_strategyB_winsOn_paperEncoding hσ hρσ with hwA | hwB
  · exact hwA.not_isKolmogorovLovelandRandom isTotalComputableStrategy_strategyA
  · exact hwB.not_isKolmogorovLovelandRandom isTotalComputableStrategy_strategyB

end MainStrategiesAndTheorem

end Papers.arxiv_2610_13585
