module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.BackrefPersistentSwap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Disproof of Theorem `thm:REGEX` under Persistent-Memory Backreference Semantics

Building on the delimiter-run invariants (`BackrefPersistentInvariants`) and child-swap
machinery (`BackrefPersistentSwap`), this module proves that under persistent-memory
(Perl/Python/Java-style, `main.tex:871`) backreference semantics, `overlapBackref.langPersist`
is **not** recognizable by any full synchronized regular expression over any label type
`L : Type v`.

Together with `Backreferences.lean` (which proves Theorem `thm:REGEX` under iteration-reset
semantics, `main.tex:880`) and `persistUnrollCounterexample_sep` (which separates the two
semantics), this formally establishes that the iteration-reset assumption (`main.tex:880`) is
essential for Theorem `thm:REGEX`.

## Main results

* `Papers.arxiv_2608_18007.not_isFullSynchronized_overlapBackref`:
  `∀ {L : Type v}, ¬ IsFullSynchronized L overlapBackref.langPersist`.
-/

public section

namespace Papers.arxiv_2608_18007

universe v

private theorem swap_phase_periods (K : ℕ) (pre0 suf0 : List OverlapSym)
    (ws : List (List OverlapSym)) (lo hi : ℕ) (J : List ℕ)
    (hW_split : overlapWord K = pre0 ++ ws.flatten ++ suf0)
    (hhi_lt : hi < ws.length)
    (hJ_len : 10 ≤ J.length)
    (hJ_strict : ∀ i j (hi' : i < J.length) (hj' : j < J.length), i < j → J[i] < J[j])
    (hJ_bounds : ∀ i (hi' : i < J.length), lo ≤ J[i] ∧ J[i] ≤ hi)
    (hJ_pos : ∀ i (hi' : i < J.length),
      0 < overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)))
    (hbetween_zero : ∀ i (hi' : i + 1 < J.length) k (hk : k < ws.length),
      J[i] < k → k < J[i + 1] → overlapDelimCount ws[k] = 0)
    (hswap_valid : ∀ (j₁ j₂ : ℕ) (h1 : lo ≤ j₁ ∧ j₁ ≤ hi) (h2 : lo ≤ j₂ ∧ j₂ ≤ hi),
      ∃ pre' suf' W',
        W' ∈ overlapBackref.langPersist ∧
        W' = pre' ++ (listSwap ws j₁ j₂ (by omega) (by omega)).flatten ++ suf') :
    ∀ i (hi1 : 1 ≤ i) (hi5 : i ≤ 5),
      7 ≤ overlapDelimCount (ws[J[i]'(by omega)]'(by have := (hJ_bounds i (by omega)).2; omega)) ∧
      overlapDelimCount (ws[J[i]'(by omega)]'(by
        have := (hJ_bounds i (by omega)).2; omega)) % 7 = 0 := by
  let pf (i : ℕ) (hi' : i < J.length) : ℕ :=
    overlapSymPhase ((overlapDelimRuns (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)))[0]'(by
      rw [overlapDelimRuns_length]; exact hJ_pos i hi')).1
  let pl (i : ℕ) (hi' : i < J.length) : ℕ :=
    overlapSymPhase ((overlapDelimRuns (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)))[
      overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)) - 1]'(by
      rw [overlapDelimRuns_length]; have := hJ_pos i hi'; omega)).1
  have hJ_phase_of_offset : ∀ i (hi' : i < J.length),
      let off := overlapDelimCount (pre0 ++ (ws.take J[i]).flatten)
      let len := overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega))
      pf i hi' = off % 7 ∧ pl i hi' = (off + (len - 1)) % 7 := by
    intro i hi'
    have hbi := hJ_bounds i hi'
    have hpi := hJ_pos i hi'
    have hW_eq2 : overlapWord K =
        (pre0 ++ (ws.take J[i]).flatten) ++ ws[J[i]]'(by omega) ++
          ((ws.drop (J[i] + 1)).flatten ++ suf0) := by
      rw [hW_split, flatten_split_at ws (idx := J[i]) (by omega)]
      simp [List.append_assoc]
    have hph := (overlap_langPersist_invariants (overlapWord_mem_langPersist K)).1
    have h0 := overlapDelimRuns_fst_subword (pre0 ++ (ws.take J[i]).flatten)
      (ws[J[i]]'(by omega)) ((ws.drop (J[i] + 1)).flatten ++ suf0) (t := 0) hpi
    have hl := overlapDelimRuns_fst_subword (pre0 ++ (ws.take J[i]).flatten)
      (ws[J[i]]'(by omega)) ((ws.drop (J[i] + 1)).flatten ++ suf0)
      (t := overlapDelimCount (ws[J[i]]'(by omega)) - 1) (by omega)
    simp only [← hW_eq2, Nat.add_zero] at h0
    simp only [← hW_eq2] at hl
    constructor
    · dsimp only [pf]; rw [← h0]
      exact hph _ (by rw [hW_eq2]; simp [overlapDelimCount_append]; omega)
    · dsimp only [pl]; rw [← hl]
      exact hph _ (by rw [hW_eq2]; simp [overlapDelimCount_append]; omega)
  have hJ_adj_phase : ∀ i (hi' : i + 1 < J.length),
      pf (i + 1) hi' = (pl i (by omega) + 1) % 7 := by
    intro i hi'
    have hlt := hJ_strict i (i + 1) (by omega) hi' (by omega)
    have hb1 := hJ_bounds i (by omega)
    have hb2 := hJ_bounds (i + 1) hi'
    obtain ⟨pre1, mid1, suf1, hfl, _, hm0⟩ :=
      flatten_adj_split ws J[i] J[i + 1] hlt (by omega) (hbetween_zero i hi')
    exact phase_adj_of_langPersist (overlapWord K) (pre0 ++ pre1) (ws[J[i]]'(by omega)) mid1
      (ws[J[i + 1]]'(by omega)) (suf1 ++ suf0)
      (overlapWord_mem_langPersist K) (by rw [hW_split, hfl]; simp [List.append_assoc])
      (hJ_pos i (by omega)) hm0 (hJ_pos (i + 1) hi')
  have hswap_phase_eq : ∀ (i₁ i₂ : ℕ) (h1 : 1 ≤ i₁) (h12 : i₁ + 2 ≤ i₂) (h2 : i₂ + 1 < J.length),
      pf i₁ (by omega) = pf i₂ (by omega) ∧ pl i₁ (by omega) = pl i₂ (by omega) := by
    intro i₁ i₂ h1 h12 h2
    have hb1 := hJ_bounds i₁ (by omega)
    have hb2 := hJ_bounds i₂ (by omega)
    have hb_prev := hJ_bounds (i₁ - 1) (by omega)
    have hb_next := hJ_bounds (i₁ + 1) (by omega)
    obtain ⟨pre', suf', W', hW'_mem, hW'_eq⟩ := hswap_valid J[i₁] J[i₂] hb1 hb2
    let xs := listSwap ws J[i₁] J[i₂] (by omega) (by omega)
    have hxs_len : xs.length = ws.length := listSwap_length _ _ _ _ _
    have hprev_lt : J[i₁ - 1] < J[i₁] := hJ_strict (i₁ - 1) i₁ (by omega) (by omega) (by omega)
    have hnext_lt : J[i₁] < J[i₁ + 1] := hJ_strict i₁ (i₁ + 1) (by omega) (by omega) (by omega)
    have h2_gt_next : J[i₁ + 1] < J[i₂] := hJ_strict (i₁ + 1) i₂ (by omega) (by omega) (by omega)
    have hxs_prev : xs[J[i₁ - 1]]'(by omega) = ws[J[i₁ - 1]]'(by omega) := by
      have := listSwap_getElem ws J[i₁] J[i₂] (by omega) (by omega) (k := J[i₁ - 1]) (by omega)
      simpa only [xs, show J[i₁ - 1] ≠ J[i₁] by omega, show J[i₁ - 1] ≠ J[i₂] by omega,
        ↓reduceIte] using this
    have hxs_i1 : xs[J[i₁]]'(by omega) = ws[J[i₂]]'(by omega) := by
      have := listSwap_getElem ws J[i₁] J[i₂] (by omega) (by omega) (k := J[i₁]) (by omega)
      simpa only [xs, ↓reduceIte] using this
    have hxs_next : xs[J[i₁ + 1]]'(by omega) = ws[J[i₁ + 1]]'(by omega) := by
      have := listSwap_getElem ws J[i₁] J[i₂] (by omega) (by omega) (k := J[i₁ + 1]) (by omega)
      simpa only [xs, show J[i₁ + 1] ≠ J[i₁] by omega, show J[i₁ + 1] ≠ J[i₂] by omega,
        ↓reduceIte] using this
    obtain ⟨p1, m1, q1, hfl1, _, hm1_0⟩ := flatten_adj_split xs J[i₁ - 1] J[i₁] hprev_lt (by omega)
      fun k hk hk1 hk2 => by
        have hk' : k < ws.length := by omega
        have := listSwap_getElem ws J[i₁] J[i₂] (by omega) (by omega) hk'
        simp only [show k ≠ J[i₁] by omega, show k ≠ J[i₂] by omega, ↓reduceIte] at this
        change overlapDelimCount ((listSwap ws J[i₁] J[i₂] _ _)[k]'hk) = 0
        rw [this]
        have hi_eq : (i₁ - 1) + 1 = i₁ := by omega
        exact hbetween_zero (i₁ - 1) (by omega) k hk' hk1 (by simpa [hi_eq] using hk2)
    have hW'_eq1 : W' = (pre' ++ p1) ++ ws[J[i₁ - 1]]'(by omega) ++ m1 ++
        ws[J[i₂]]'(by omega) ++ (q1 ++ suf') := by
      rw [hW'_eq, show (listSwap ws J[i₁] J[i₂] _ _).flatten = xs.flatten from rfl,
        hfl1, hxs_prev, hxs_i1]
      simp [List.append_assoc]
    have hpf2 := phase_adj_of_langPersist W' (pre' ++ p1) (ws[J[i₁ - 1]]'(by omega)) m1
      (ws[J[i₂]]'(by omega)) (q1 ++ suf') hW'_mem hW'_eq1
      (hJ_pos (i₁ - 1) (by omega)) hm1_0 (hJ_pos i₂ (by omega))
    have hpf1 : pf i₁ (by omega) = (pl (i₁ - 1) (by omega) + 1) % 7 := by
      have := hJ_adj_phase (i₁ - 1) (by omega)
      simpa [show i₁ - 1 + 1 = i₁ by omega] using this
    obtain ⟨p2, m2, q2, hfl2, _, hm2_0⟩ := flatten_adj_split xs J[i₁] J[i₁ + 1] hnext_lt (by omega)
      fun k hk hk1 hk2 => by
        have hk' : k < ws.length := by omega
        have := listSwap_getElem ws J[i₁] J[i₂] (by omega) (by omega) hk'
        simp only [show k ≠ J[i₁] by omega, show k ≠ J[i₂] by omega, ↓reduceIte] at this
        change overlapDelimCount ((listSwap ws J[i₁] J[i₂] _ _)[k]'hk) = 0
        rw [this]
        exact hbetween_zero i₁ (by omega) k hk' hk1 hk2
    have hW'_eq2 : W' = (pre' ++ p2) ++ ws[J[i₂]]'(by omega) ++ m2 ++
        ws[J[i₁ + 1]]'(by omega) ++ (q2 ++ suf') := by
      rw [hW'_eq, show (listSwap ws J[i₁] J[i₂] _ _).flatten = xs.flatten from rfl,
        hfl2, hxs_i1, hxs_next]
      simp [List.append_assoc]
    have hpl2 := phase_adj_of_langPersist W' (pre' ++ p2) (ws[J[i₂]]'(by omega)) m2
      (ws[J[i₁ + 1]]'(by omega)) (q2 ++ suf') hW'_mem hW'_eq2
      (hJ_pos i₂ (by omega)) hm2_0 (hJ_pos (i₁ + 1) (by omega))
    change pf (i₁ + 1) (by omega) = (pl i₂ (by omega) + 1) % 7 at hpl2
    have hpl1 := hJ_adj_phase i₁ (by omega)
    have hlt1 : pl i₁ (by omega) < 7 := by
      rw [(hJ_phase_of_offset i₁ (by omega)).2]; exact Nat.mod_lt _ (by omega)
    have hlt2 : pl i₂ (by omega) < 7 := by
      rw [(hJ_phase_of_offset i₂ (by omega)).2]; exact Nat.mod_lt _ (by omega)
    refine ⟨by rw [hpf1, ← hpf2], by omega⟩
  obtain ⟨hpf13, hpl13⟩ := hswap_phase_eq 1 3 le_rfl (by omega) (by omega)
  obtain ⟨hpf24, hpl24⟩ := hswap_phase_eq 2 4 (by omega) (by omega) (by omega)
  obtain ⟨hpf14, hpl14⟩ := hswap_phase_eq 1 4 le_rfl (by omega) (by omega)
  obtain ⟨hpf25, hpl25⟩ := hswap_phase_eq 2 5 (by omega) (by omega) (by omega)
  have hpf12 : pf 1 (by omega) = pf 2 (by omega) := hpf14.trans hpf24.symm
  have hpl12 : pl 1 (by omega) = pl 2 (by omega) := hpl14.trans hpl24.symm
  have h_mod7 : ∀ i (hi' : i < J.length),
      pf i hi' = (pl i hi' + 1) % 7 →
      7 ≤ overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)) ∧
      overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)) % 7 = 0 := by
    intro i hi' heq
    obtain ⟨hpf_eq, hpl_eq⟩ := hJ_phase_of_offset i hi'
    rw [hpf_eq, hpl_eq] at heq
    have hLpos := hJ_pos i hi'
    exact ⟨by omega, by omega⟩
  have h1_cyc : pf 1 (by omega) = (pl 1 (by omega) + 1) % 7 :=
    hpf12.trans (hJ_adj_phase 1 (by omega))
  intro i hi1 hi5
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact h_mod7 1 (by omega) h1_cyc
  · exact h_mod7 2 (by omega) (by rw [← hpf12, ← hpl12]; exact h1_cyc)
  · exact h_mod7 3 (by omega) (by rw [← hpf13, ← hpl13]; exact h1_cyc)
  · exact h_mod7 4 (by omega) (by rw [← hpf14, ← hpl14]; exact h1_cyc)
  · exact h_mod7 5 (by omega) (by rw [← hpf25, ← hpl25, ← hpf12, ← hpl12]; exact h1_cyc)

private theorem cycle_runs_contradiction (K : ℕ) (W' : List OverlapSym)
    (offA offB offA' L2 L5 : ℕ)
    (hW'_mem : W' ∈ overlapBackref.langPersist)
    (hL2_ge : 7 ≤ L2) (hL2_mod : L2 % 7 = 0)
    (hL5_ge : 7 ≤ L5) (hL5_mod : L5 % 7 = 0)
    (ha_ge : 8 ≤ offA) (hb_ge : offA + L2 + 14 ≤ offB)
    (hlenW_2 : offA + L2 ≤ 7 * (K + 1))
    (hlenW_5 : offB + L5 ≤ 7 * (K + 1))
    (hlenW'_5 : offA' + L2 + L5 ≤ overlapDelimCount W')
    (hrun_W2 : ∀ t (ht : t + 1 < L2),
      (overlapDelimRuns W')[offA' + t]'(by rw [overlapDelimRuns_length]; omega) =
      (overlapDelimRuns (overlapWord K))[offA + t]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega))
    (hrun_W5 : ∀ t (ht : t + 1 < L5),
      (overlapDelimRuns W')[offA' + L2 + t]'(by rw [overlapDelimRuns_length]; omega) =
      (overlapDelimRuns (overlapWord K))[offB + t]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega)) :
    False := by
  have hphK := (overlap_langPersist_invariants (overlapWord_mem_langPersist K)).1
  have hphW' := (overlap_langPersist_invariants hW'_mem).1
  have hinv2 := (overlap_langPersist_invariants hW'_mem).2.1
  have hinv3 := (overlap_langPersist_invariants hW'_mem).2.2
  have hspecK := overlapWord_runs_spec K
  have h0_eq : (overlapDelimRuns W')[offA']'(by rw [overlapDelimRuns_length]; omega) =
      (overlapDelimRuns (overlapWord K))[offA]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega) := by
    simpa using hrun_W2 0 (by omega)
  have ha_a'_mod : offA' % 7 = offA % 7 := by
    have h1 := hphW' offA' (by omega)
    have h2 := hphK offA (by rw [overlapDelimCount_overlapWord]; omega)
    rw [h0_eq] at h1
    omega
  have h0_eq5 : (overlapDelimRuns W')[offA' + L2]'(by rw [overlapDelimRuns_length]; omega) =
      (overlapDelimRuns (overlapWord K))[offB]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega) := by
    simpa using hrun_W5 0 (by omega)
  have hb_a'_mod : offB % 7 = offA' % 7 := by
    have h1 := hphW' (offA' + L2) (by omega)
    have h2 := hphK offB (by rw [overlapDelimCount_overlapWord]; omega)
    rw [h0_eq5] at h1
    omega
  set ϕ := offA % 7
  have hϕ_lt : ϕ < 7 := Nat.mod_lt _ (by omega)
  by_cases hϕ45 : ϕ = 4 ∨ ϕ = 5
  · set tb := L2 + 1 - ϕ
    set te := 5 - ϕ
    have htb_lt : tb + 1 < L2 := by omega
    have hte_lt : te + 1 < L5 := by omega
    set q := (offA' + tb) / 7
    have hQ : offA' + tb = 7 * q + 1 := by omega
    have hQ5 : offA' + L2 + te = 7 * q + 5 := by omega
    have heq_W' := hinv2 q (by omega)
    have heq_l : ((overlapDelimRuns W')[7 * q + 1]'(by
        rw [overlapDelimRuns_length]; omega)).2 =
        ((overlapDelimRuns (overlapWord K))[offA + tb]'(by
          rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega)).2 := by
      have h := congrArg Prod.snd (hrun_W2 tb htb_lt)
      simp only [hQ] at h
      exact h
    have heq_r : ((overlapDelimRuns W')[7 * q + 5]'(by
        rw [overlapDelimRuns_length]; omega)).2 =
        ((overlapDelimRuns (overlapWord K))[offB + te]'(by
          rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega)).2 := by
      have h := congrArg Prod.snd (hrun_W5 te hte_lt)
      simp only [hQ5] at h
      exact h
    rw [heq_l, heq_r] at heq_W'
    set qA := (offA + tb) / 7
    set qB := (offB + te) / 7
    have hatb : offA + tb = 7 * qA + 1 := by omega
    have hbte : offB + te = 7 * qB + 5 := by omega
    have hv1 := hspecK.1 qA (by omega)
    have hv2 := hspecK.2.1 qB (by omega)
    simp only [← hatb] at hv1
    simp only [← hbte] at hv2
    rw [hv1, hv2] at heq_W'
    omega
  · set td := if ϕ ≤ 3 then L2 - 3 - ϕ else L2 - 2
    set ty := if ϕ ≤ 3 then 3 - ϕ else 4
    have htd_lt : td + 1 < L2 := by dsimp only [td]; split_ifs <;> omega
    have hty_lt : ty + 1 < L5 := by dsimp only [ty]; split_ifs <;> omega
    set q := (offA' + td) / 7
    have hQ : offA' + td = 7 * q + 4 := by
      dsimp only [q, td]; split_ifs <;> omega
    have hQ3 : offA' + L2 + ty = 7 * (q + 1) + 3 := by
      dsimp only [q, td, ty]; split_ifs <;> omega
    set qA := (offA + td) / 7
    set qB := (offB + ty) / 7
    have hatd : offA + td = 7 * qA + 4 := by
      dsimp only [qA, td]; split_ifs <;> omega
    have hbty : offB + ty = 7 * qB + 3 := by
      dsimp only [qB, ty]; split_ifs <;> omega
    have hty_spec := hspecK.2.2.2 qB (by omega) (by omega)
    simp only [← hbty] at hty_spec
    have hrun5_ty := hrun_W5 ty hty_lt
    have hW'_y : ((overlapDelimRuns W')[7 * (q + 1) + 3]'(by
        rw [overlapDelimRuns_length]; omega)).1 = .symY := by
      have h1 := congrArg Prod.fst hrun5_ty
      have h2 := congrArg Prod.fst hty_spec
      simp only [hQ3] at h1
      exact h1.trans h2
    have heq_W' := hinv3 q (by omega) hW'_y
    have heq_l : ((overlapDelimRuns W')[7 * q + 4]'(by
        rw [overlapDelimRuns_length]; omega)).2 =
        ((overlapDelimRuns (overlapWord K))[offA + td]'(by
          rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega)).2 := by
      have h := congrArg Prod.snd (hrun_W2 td htd_lt)
      simp only [hQ] at h
      exact h
    have heq_r : ((overlapDelimRuns W')[7 * (q + 1) + 3]'(by
        rw [overlapDelimRuns_length]; omega)).2 =
        ((overlapDelimRuns (overlapWord K))[offB + ty]'(by
          rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega)).2 := by
      have h := congrArg Prod.snd hrun5_ty
      simp only [hQ3] at h
      exact h
    rw [heq_l, heq_r] at heq_W'
    have hv1 := hspecK.2.2.1 qA (by omega)
    simp only [← hatd] at hv1
    have hv2 := congrArg Prod.snd hty_spec
    rw [hv1, hv2] at heq_W'
    dsimp only [td, ty] at hatd hbty
    split_ifs at hatd hbty <;> omega

private theorem runs_eq_of_subword_eq {W1 W2 pre1 mid suf1 pre2 suf2 : List OverlapSym}
    {o1 o2 : ℕ}
    (h1 : W1 = pre1 ++ mid ++ suf1) (h2 : W2 = pre2 ++ mid ++ suf2)
    (ho1 : overlapDelimCount pre1 = o1) (ho2 : overlapDelimCount pre2 = o2)
    {t : ℕ} (ht : t + 1 < overlapDelimCount mid)
    (hb1 : o1 + t < (overlapDelimRuns W1).length)
    (hb2 : o2 + t < (overlapDelimRuns W2).length) :
    (overlapDelimRuns W1)[o1 + t]'hb1 = (overlapDelimRuns W2)[o2 + t]'hb2 := by
  subst h1 h2 ho1 ho2
  exact (overlapDelimRuns_subword pre1 mid suf1 ht).trans
    (overlapDelimRuns_subword pre2 mid suf2 ht).symm

private theorem swap_cycle_contradiction (K : ℕ) (pre0 suf0 : List OverlapSym)
    (ws : List (List OverlapSym)) (lo hi : ℕ) (J : List ℕ)
    (hW_split : overlapWord K = pre0 ++ ws.flatten ++ suf0)
    (hhi_lt : hi < ws.length)
    (hJ_len : 10 ≤ J.length)
    (hJ_strict : ∀ i j (hi' : i < J.length) (hj' : j < J.length), i < j → J[i] < J[j])
    (hJ_bounds : ∀ i (hi' : i < J.length), lo ≤ J[i] ∧ J[i] ≤ hi)
    (hJ_pos : ∀ i (hi' : i < J.length),
      0 < overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)))
    (hbetween_zero : ∀ i (hi' : i + 1 < J.length) k (hk : k < ws.length),
      J[i] < k → k < J[i + 1] → overlapDelimCount ws[k] = 0)
    (hswap_valid : ∀ (j₁ j₂ : ℕ) (h1 : lo ≤ j₁ ∧ j₁ ≤ hi) (h2 : lo ≤ j₂ ∧ j₂ ≤ hi),
      ∃ pre' suf' W',
        W' ∈ overlapBackref.langPersist ∧
        W' = pre' ++ (listSwap ws j₁ j₂ (by omega) (by omega)).flatten ++ suf') :
    False := by
  have hper := swap_phase_periods K pre0 suf0 ws lo hi J hW_split hhi_lt hJ_len hJ_strict
    hJ_bounds hJ_pos hbetween_zero hswap_valid
  obtain ⟨hL1_ge, _⟩ := hper 1 le_rfl (by omega)
  obtain ⟨hL2_ge, hL2_mod⟩ := hper 2 (by omega) (by omega)
  obtain ⟨hL3_ge, _⟩ := hper 3 (by omega) (by omega)
  obtain ⟨hL4_ge, _⟩ := hper 4 (by omega) (by omega)
  obtain ⟨hL5_ge, hL5_mod⟩ := hper 5 (by omega) le_rfl
  have hb0 := hJ_bounds 0 (by omega)
  have hb1 := hJ_bounds 1 (by omega)
  have hb2 := hJ_bounds 2 (by omega)
  have hb3 := hJ_bounds 3 (by omega)
  have hb4 := hJ_bounds 4 (by omega)
  have hb5 := hJ_bounds 5 (by omega)
  obtain ⟨pre', suf', W', hW'_mem, hW'_eq⟩ := hswap_valid J[3] J[5] hb3 hb5
  let xs := listSwap ws J[3] J[5] (by omega) (by omega)
  have hxs_len : xs.length = ws.length := listSwap_length _ _ _ _ _
  have h23 : J[2] < J[3] := hJ_strict 2 3 (by omega) (by omega) (by omega)
  have h34 : J[3] < J[4] := hJ_strict 3 4 (by omega) (by omega) (by omega)
  have h45 : J[4] < J[5] := hJ_strict 4 5 (by omega) (by omega) (by omega)
  have h01 : J[0] < J[1] := hJ_strict 0 1 (by omega) (by omega) (by omega)
  have h12 : J[1] < J[2] := hJ_strict 1 2 (by omega) (by omega) (by omega)
  have hxs_2 : xs[J[2]]'(by omega) = ws[J[2]]'(by omega) := by
    have := listSwap_getElem ws J[3] J[5] (by omega) (by omega) (k := J[2]) (by omega)
    simpa only [xs, show J[2] ≠ J[3] by omega, show J[2] ≠ J[5] by omega, ↓reduceIte] using this
  have hxs_3 : xs[J[3]]'(by omega) = ws[J[5]]'(by omega) := by
    have := listSwap_getElem ws J[3] J[5] (by omega) (by omega) (k := J[3]) (by omega)
    simpa only [xs, ↓reduceIte] using this
  obtain ⟨p', m', q', hfl', _, hm'_0⟩ := flatten_adj_split xs J[2] J[3] h23 (by omega)
    fun k hk hk1 hk2 => by
      have hk' : k < ws.length := by omega
      have := listSwap_getElem ws J[3] J[5] (by omega) (by omega) hk'
      simp only [show k ≠ J[3] by omega, show k ≠ J[5] by omega, ↓reduceIte] at this
      change overlapDelimCount ((listSwap ws J[3] J[5] _ _)[k]'hk) = 0
      rw [this]
      exact hbetween_zero 2 (by omega) k hk' hk1 hk2
  let w2 := ws[J[2]]'(by omega)
  let w5 := ws[J[5]]'(by omega)
  let L2 := overlapDelimCount w2
  let L5 := overlapDelimCount w5
  have hW_2 : overlapWord K =
      (pre0 ++ (ws.take J[2]).flatten) ++ w2 ++ ((ws.drop (J[2] + 1)).flatten ++ suf0) := by
    rw [hW_split, flatten_split_at ws (idx := J[2]) (by omega)]
    simp [List.append_assoc, w2]
  have hW_5 : overlapWord K =
      (pre0 ++ (ws.take J[5]).flatten) ++ w5 ++ ((ws.drop (J[5] + 1)).flatten ++ suf0) := by
    rw [hW_split, flatten_split_at ws (idx := J[5]) (by omega)]
    simp [List.append_assoc, w5]
  let offA := overlapDelimCount (pre0 ++ (ws.take J[2]).flatten)
  let offB := overlapDelimCount (pre0 ++ (ws.take J[5]).flatten)
  let offA' := overlapDelimCount (pre' ++ p')
  have ha_ge : 8 ≤ offA := by
    have h01' := sum_take_delimCount_le ws h01 (by omega)
    have h12' := sum_take_delimCount_le ws h12 (by omega)
    have ha_eq : offA = overlapDelimCount pre0 + ((ws.take J[2]).map overlapDelimCount).sum := by
      simp [offA, overlapDelimCount_append, overlapDelimCount_flatten]
    have h0_pos := hJ_pos 0 (by omega)
    omega
  have hb_ge : offA + L2 + 14 ≤ offB := by
    have h23' := sum_take_delimCount_le ws h23 (by omega)
    have h34' := sum_take_delimCount_le ws h34 (by omega)
    have h45' := sum_take_delimCount_le ws h45 (by omega)
    have ha_eq : offA = overlapDelimCount pre0 + ((ws.take J[2]).map overlapDelimCount).sum := by
      simp [offA, overlapDelimCount_append, overlapDelimCount_flatten]
    have hb_eq : offB = overlapDelimCount pre0 + ((ws.take J[5]).map overlapDelimCount).sum := by
      simp [offB, overlapDelimCount_append, overlapDelimCount_flatten]
    have hL2_eq : L2 = overlapDelimCount (ws[J[2]]'(by omega)) := rfl
    omega
  have hW'_2 : W' = (pre' ++ p') ++ w2 ++ (m' ++ w5 ++ (q' ++ suf')) := by
    rw [hW'_eq, show (listSwap ws J[3] J[5] _ _).flatten = xs.flatten from rfl,
      hfl', hxs_2, hxs_3]
    simp [List.append_assoc, w2, w5]
  have hW'_5 : W' = (pre' ++ p' ++ w2 ++ m') ++ w5 ++ (q' ++ suf') := by
    rw [hW'_2]; simp [List.append_assoc]
  have hlenW_2 : offA + L2 ≤ 7 * (K + 1) := by
    have := congrArg overlapDelimCount hW_2
    rw [overlapDelimCount_overlapWord, overlapDelimCount_append, overlapDelimCount_append] at this
    change 7 * (K + 1) = offA + L2 + _ at this
    omega
  have hlenW_5 : offB + L5 ≤ 7 * (K + 1) := by
    have := congrArg overlapDelimCount hW_5
    rw [overlapDelimCount_overlapWord, overlapDelimCount_append, overlapDelimCount_append] at this
    change 7 * (K + 1) = offB + L5 + _ at this
    omega
  have hlenW'_5 : offA' + L2 + L5 ≤ overlapDelimCount W' := by
    have := congrArg overlapDelimCount hW'_5
    rw [overlapDelimCount_append, overlapDelimCount_append, overlapDelimCount_append,
      overlapDelimCount_append, hm'_0, Nat.add_zero] at this
    change overlapDelimCount W' = offA' + L2 + L5 + _ at this
    omega
  have hrun_W2 : ∀ t (ht : t + 1 < L2),
      (overlapDelimRuns W')[offA' + t]'(by rw [overlapDelimRuns_length]; omega) =
      (overlapDelimRuns (overlapWord K))[offA + t]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega) :=
    fun t ht => runs_eq_of_subword_eq hW'_2 hW_2 rfl rfl ht _ _
  have hrun_W5 : ∀ t (ht : t + 1 < L5),
      (overlapDelimRuns W')[offA' + L2 + t]'(by rw [overlapDelimRuns_length]; omega) =
      (overlapDelimRuns (overlapWord K))[offB + t]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; omega) := by
    intro t ht
    have hoff : overlapDelimCount (pre' ++ p' ++ w2 ++ m') = offA' + L2 := by
      rw [overlapDelimCount_append, overlapDelimCount_append, hm'_0, Nat.add_zero]
    exact runs_eq_of_subword_eq hW'_5 hW_5 hoff rfl ht _ _
  exact cycle_runs_contradiction K W' offA offB offA' L2 L5 hW'_mem hL2_ge hL2_mod hL5_ge hL5_mod
    ha_ge hb_ge hlenW_2 hlenW_5 hlenW'_5 hrun_W2 hrun_W5

/-! ### Main Disproof Theorem -/

/-- **Disproof of Theorem `thm:REGEX` under persistent-memory semantics (`main.tex:871, 876-892`)**:
for any label type `L : Type v`, the persistent-memory language `overlapBackref.langPersist` of
the distinct-group, single-star backreference regex `overlapBackref` is **not** recognizable by
any full synchronized regular expression. -/
theorem not_isFullSynchronized_overlapBackref {L : Type v} :
    ¬ IsFullSynchronized L overlapBackref.langPersist := by
  classical
  rw [isFullSynchronized_iff]
  rintro ⟨s, hs_lang⟩
  have hS : 1 ≤ overlapFullSize s := overlapFullSize_pos s
  let K := delimBound (overlapFullSize s) (overlapFullSize s) + 1
  have hWK_mem : overlapWord K ∈ s.lang := by
    rw [hs_lang]; exact overlapWord_mem_langPersist K
  rw [FullSRegex.mem_lang_iff] at hWK_mem
  rcases hWK_mem with ⟨I, C, hfull, hinj, hW⟩
  let goodSet {l : L} {r : FullSRegex OverlapSym L} {v : I} :
      Finset (Fin (C.star l v).length) :=
    Finset.univ.filter fun k =>
      ∃ w, C.evalFull hfull r (C.star l v)[k.val] = some w ∧ 0 < overlapDelimCount w
  have hex_heavy : ∃ d, ∃ (l : L) (r : FullSRegex OverlapSym L) (v : I),
      overlapFullSize r = d ∧ OverlapEvalAt C hfull s C.init (.star l r) v ∧
      heavyBound (overlapFullSize s) d ≤ (@goodSet l r v).card := by
    obtain ⟨d, l, r, v, hr_sz, hat, S, hScard, hSmem⟩ :=
      exists_heavy_star C hfull s (overlapWord K) hW
        (by rw [overlapDelimCount_overlapWord]; omega)
    refine ⟨d, l, r, v, hr_sz, hat, hScard.trans (Finset.card_le_card fun k hk => ?_)⟩
    simpa [goodSet] using hSmem k hk
  let d₀ := Nat.find hex_heavy
  obtain ⟨l, r, v, hr_sz, hat_star, hheavy⟩ := Nat.find_spec hex_heavy
  change overlapFullSize r = d₀ at hr_sz
  change heavyBound (overlapFullSize s) d₀ ≤ (@goodSet l r v).card at hheavy
  have hmin : ∀ l' r' v', overlapFullSize r' < d₀ →
      OverlapEvalAt C hfull s C.init (.star l' r') v' →
      (@goodSet l' r' v').card < heavyBound (overlapFullSize s) (overlapFullSize r') := by
    intro l' r' v' hlt hat'
    have hnot := Nat.find_min hex_heavy hlt
    by_contra hge
    exact hnot ⟨l', r', v', rfl, hat', by omega⟩
  have hd₀_pos : 1 ≤ d₀ := by rw [← hr_sz]; exact overlapFullSize_pos r
  let smallStars : Finset (FullSRegex OverlapSym L) :=
    (overlapFullSubexprs s).toFinset.filter fun e =>
      ∃ r', e = .star l r' ∧ overlapFullSize r' < d₀ ∧
        OverlapEvalAt C hfull s C.init (.star l r') v
  let badSet : Finset (Fin (C.star l v).length) :=
    Finset.univ.filter fun k =>
      ∃ r', overlapFullSize r' < d₀ ∧ OverlapEvalAt C hfull s C.init (.star l r') v ∧
        k ∈ (@goodSet l r' v)
  have hbad_card : badSet.card ≤ overlapFullSize s * heavyBound (overlapFullSize s) (d₀ - 1) := by
    let starGood (e : FullSRegex OverlapSym L) : Finset (Fin (C.star l v).length) :=
      match e with
      | .star _ r' => @goodSet l r' v
      | _ => ∅
    have hsub : badSet ⊆ smallStars.biUnion starGood := by
      intro k hk
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨r', hlt, hat', hgk⟩
      refine Finset.mem_biUnion.mpr ⟨.star l r', ?_, hgk⟩
      simp only [smallStars, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hat'.mem_fullSubexprs, r', rfl, hlt, hat'⟩
    calc badSet.card
        ≤ (smallStars.biUnion starGood).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ smallStars, (starGood e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ smallStars, heavyBound (overlapFullSize s) (d₀ - 1) := by
          refine Finset.sum_le_sum fun e he => ?_
          simp only [smallStars, Finset.mem_filter] at he
          rcases he.2 with ⟨r', rfl, hlt, hat'⟩
          have h1 := hmin l r' v hlt hat'
          have h2 : heavyBound (overlapFullSize s) (overlapFullSize r') ≤
              heavyBound (overlapFullSize s) (d₀ - 1) := heavyBound_mono hS (by omega)
          dsimp only [starGood]
          omega
      _ = smallStars.card * heavyBound (overlapFullSize s) (d₀ - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ overlapFullSize s * heavyBound (overlapFullSize s) (d₀ - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          calc smallStars.card ≤ (overlapFullSubexprs s).toFinset.card := Finset.card_filter_le _ _
            _ ≤ (overlapFullSubexprs s).length := List.toFinset_card_le _
            _ = overlapFullSize s := overlapFullSubexprs_length s
  have hBd₀ : heavyBound (overlapFullSize s) d₀ =
      (overlapFullSize s * heavyBound (overlapFullSize s) (d₀ - 1) + 1) * 10 := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₀ ≠ 0)
    rw [hd', heavyBound_succ]
    simp
  have hsdiff_gt : 9 * (badSet.card + 1) < ((@goodSet l r v) \ badSet).card := by
    have h1 := Finset.card_sdiff_add_card_inter (@goodSet l r v) badSet
    have h2 : ((@goodSet l r v) ∩ badSet).card ≤ badSet.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨lo, hi, hlo_hi, hhi_lt, hnobad, hgood_card⟩ :=
    exists_bad_free_interval (@goodSet l r v) badSet hsdiff_gt
  obtain ⟨pre0, mid0, suf0, hmid0, hW_split⟩ := overlapEvalAt_subword hat_star hW
  rw [Concretization.evalFull_star_eq_some] at hmid0
  rcases hmid0 with ⟨ws, hmapM, rfl⟩
  rw [Concretization.list_mapM_option_eq_some] at hmapM
  rcases hmapM with ⟨hlen_ws, hget_ws⟩
  let G : Finset (Fin (C.star l v).length) :=
    (@goodSet l r v).filter fun k => lo ≤ k.val ∧ k.val ≤ hi
  change 9 < G.card at hgood_card
  let J : List ℕ := (G.sort (· ≤ ·)).map Fin.val
  have hJ_len : 10 ≤ J.length := by
    simp only [J, List.length_map, Finset.length_sort]; omega
  have hJ_strict : ∀ i j (hi' : i < J.length) (hj' : j < J.length), i < j → J[i] < J[j] := by
    intro i j hi' hj' hij
    have hpw : (G.sort (· ≤ ·)).Pairwise (· < ·) := by
      have hnd := G.sort_nodup (· ≤ ·)
      have hsr := G.pairwise_sort (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsr a b ha hb hab)
          (fun h => List.pairwise_iff_getElem.mp hnd a b ha hb hab h)
    have := List.pairwise_iff_getElem.mp hpw i j
      (by simpa [J] using hi') (by simpa [J] using hj') hij
    simpa [J] using this
  have hJ_bounds : ∀ i (hi' : i < J.length), lo ≤ J[i] ∧ J[i] ≤ hi := by
    intro i hi'
    have hmemG : (G.sort (· ≤ ·))[i]'(by simpa [J] using hi') ∈ G :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    simp only [G, Finset.mem_filter] at hmemG
    have hji : J[i] = ((G.sort (· ≤ ·))[i]'(by simpa [J] using hi')).val := by simp [J]
    rw [hji]
    exact hmemG.2
  have hJ_pos : ∀ i (hi' : i < J.length),
      0 < overlapDelimCount (ws[J[i]]'(by have := (hJ_bounds i hi').2; omega)) := by
    intro i hi'
    have hmemG : (G.sort (· ≤ ·))[i]'(by simpa [J] using hi') ∈ G :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    simp only [G, goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmemG
    rcases hmemG with ⟨⟨w, hw, hpos⟩, _, _⟩
    have hji : J[i] = ((G.sort (· ≤ ·))[i]'(by simpa [J] using hi')).val := by simp [J]
    have hlt_c : J[i] < (C.star l v).length := by have := (hJ_bounds i hi').2; omega
    have hget_i := hget_ws J[i] hlt_c
    have hw' : C.evalFull hfull r ((C.star l v)[(J[i])]'hlt_c) = some w := by
      have hcongr : (C.star l v)[(J[i])]'hlt_c =
          (C.star l v)[((G.sort (· ≤ ·))[i]'(by simpa [J] using hi')).val]'(
            ((G.sort (· ≤ ·))[i]'(by simpa [J] using hi')).isLt) := by
        congr 1
      rw [hcongr]
      exact hw
    rw [hw', Option.some.injEq] at hget_i
    rw [← hget_i]; exact hpos
  have hnotJ_zero : ∀ k (hk : k < ws.length), lo ≤ k → k ≤ hi → k ∉ J →
      overlapDelimCount ws[k] = 0 := by
    intro k hk h1 h2 hk_not
    by_contra hpos
    have hmemG : (⟨k, by omega⟩ : Fin (C.star l v).length) ∈ G := by
      simp only [G, goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨ws[k], hget_ws k (by omega), by omega⟩, h1, h2⟩
    have hmemJ : k ∈ J := by
      simp only [J, List.mem_map]
      exact ⟨⟨k, by omega⟩, (Finset.mem_sort (· ≤ ·)).mpr hmemG, rfl⟩
    exact hk_not hmemJ
  have hbetween_zero : ∀ i (hi' : i + 1 < J.length) k (hk : k < ws.length),
      J[i] < k → k < J[i + 1] → overlapDelimCount ws[k] = 0 := by
    intro i hi' k hk hlt1 hlt2
    have hb1 := hJ_bounds i (by omega)
    have hb2 := hJ_bounds (i + 1) hi'
    refine hnotJ_zero k hk (by omega) (by omega) fun hkJ => ?_
    rw [List.mem_iff_getElem] at hkJ
    rcases hkJ with ⟨t, ht, hkt⟩
    by_cases hti : t ≤ i
    · rcases eq_or_lt_of_le hti with rfl | hlt
      · omega
      · have := hJ_strict t i ht (by omega) hlt; omega
    · have ht1 : i + 1 ≤ t := by omega
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · omega
      · have := hJ_strict (i + 1) t hi' ht hlt; omega
  have hpure_small : ∀ r' : FullSRegex OverlapSym L, overlapFullSize r' < d₀ →
      OverlapEvalAt C hfull s C.init (.star l r') v →
      ∀ k (hk : k < (C.star l v).length), lo ≤ k → k ≤ hi →
        ∀ w, C.evalFull hfull r' (C.star l v)[k] = some w → overlapDelimCount w = 0 := by
    intro r' hlt hat' k hk h1 h2 w hw
    by_contra hpos
    have hbad : (⟨k, hk⟩ : Fin (C.star l v).length) ∈ badSet := by
      simp only [badSet, goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r', hlt, hat', w, hw, by omega⟩
    exact hnobad ⟨k, hk⟩ h1 h2 hbad
  have hswap_valid : ∀ (j₁ j₂ : ℕ) (h1 : lo ≤ j₁ ∧ j₁ ≤ hi) (h2 : lo ≤ j₂ ∧ j₂ ≤ hi),
      ∃ pre' suf' W',
        W' ∈ overlapBackref.langPersist ∧
        W' = pre' ++ (listSwap ws j₁ j₂ (by omega) (by omega)).flatten ++ suf' := by
    intro j₁ j₂ h1 h2
    set C' := overlapSwapStar C l v j₁ j₂ (by omega) (by omega)
    have hfull' := overlapSwapStar_isFull C hfull l v j₁ j₂ (by omega) (by omega)
    have hinj' := overlapSwapStar_isInjective C hinj l v j₁ j₂ (by omega) (by omega)
    obtain ⟨W', hW'⟩ := overlapSwapStar_evalFull_isSome C hfull hinj l v j₁ j₂ (by omega) (by omega)
      s C.init (overlapWord K) hW
    have hW'_mem : W' ∈ overlapBackref.langPersist := by
      rw [← hs_lang, FullSRegex.mem_lang_iff]
      refine ⟨I, C', hfull', hinj', ?_⟩
      rwa [overlapSwapStar_init]
    have hat' := overlapSwapStar_evalAt C hfull hinj l v j₁ j₂ (by omega) (by omega) hat_star
    obtain ⟨pre', mid', suf', hmid', hW'_split⟩ := overlapEvalAt_subword hat' hW'
    have hmid'_eq : mid' = (listSwap ws j₁ j₂ (by omega) (by omega)).flatten := by
      have heval_star : C'.evalFull hfull' (.star l r) v =
          some (listSwap ws j₁ j₂ (by omega) (by omega)).flatten := by
        rw [Concretization.evalFull_star_eq_some]
        refine ⟨listSwap ws j₁ j₂ (by omega) (by omega), ?_, rfl⟩
        rw [Concretization.list_mapM_option_eq_some]
        have hst : C'.star l v = listSwap (C.star l v) j₁ j₂ (by omega) (by omega) :=
          overlapSwapStar_star_self C l v j₁ j₂ (by omega) (by omega)
        refine ⟨by rw [hst, listSwap_length, listSwap_length, hlen_ws], fun k hk => ?_⟩
        have hk' : k < (C.star l v).length := by rw [hst, listSwap_length] at hk; exact hk
        have hget_c : (C'.star l v)[k]'hk =
            (listSwap (C.star l v) j₁ j₂ (by omega) (by omega))[k]'(by
              rw [listSwap_length]; exact hk') := by simp [hst]
        rw [hget_c, listSwap_getElem _ _ _ _ _ hk',
          listSwap_getElem ws j₁ j₂ (by omega) (by omega) (by omega)]
        have heq_r : ∀ idx (hidx : idx < (C.star l v).length),
            C'.evalFull hfull' r (C.star l v)[idx] = some (ws[idx]'(by omega)) := fun idx hidx =>
          (overlapSwapStar_evalFull_eq_small C hfull hinj s (overlapWord K) hW l v d₀ lo hi j₁ j₂
            h1.1 h1.2 h2.1 h2.2 hhi_lt hpure_small r (le_of_eq hr_sz) _
            (hat_star.trans (.star_child (List.getElem_mem hidx) (.self _ _)))).trans
            (hget_ws idx hidx)
        split_ifs
        · exact heq_r j₂ (by omega)
        · exact heq_r j₁ (by omega)
        · exact heq_r k hk'
      rw [heval_star, Option.some.injEq] at hmid'
      exact hmid'.symm
    exact ⟨pre', suf', W', hW'_mem, by rwa [← hmid'_eq]⟩
  exact swap_cycle_contradiction K pre0 suf0 ws lo hi J hW_split (by omega) hJ_len hJ_strict
    hJ_bounds hJ_pos hbetween_zero hswap_valid

end Papers.arxiv_2608_18007

end
