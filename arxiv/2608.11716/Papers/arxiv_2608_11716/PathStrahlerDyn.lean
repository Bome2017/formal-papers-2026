module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11716.TreesAndPaths

import Mathlib.Tactic.Linarith

/-!
# Path Strahler Dynamics (Observation 3)

This module formalizes Observation 3 (`obs:strpathtwoMc`, `main.tex:1184-1188`) from
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`),
establishing the dynamic `(M, c)` recurrence along a Dyck path and proving that its terminal
state equals the Strahler number `st(ψ(w))`.

## Main definitions

* `Papers.arxiv_2608_11716.prevSameHeight`: the rightmost earlier time `t' < t` at which the
  Dyck path attained height `h`.
* `Papers.arxiv_2608_11716.pathStrahlerAt`: the dynamic `(M, c)` trajectory along a Dyck word
  `w` combining Observation 2 (`obs:dynamicstrdfs`) and Observation 3 (`obs:strpathtwoMc`).

## Main results

* `Papers.arxiv_2608_11716.prevSameHeight_spec`: exact rightmost same-height characterization at
  every downward step `w[t] = D`.
* `Papers.arxiv_2608_11716.pathStrahlerAt_final`: at the end of `w`, `M_n = st(ψ(w))`,
  `c_n ≤ 1`, and `M_n + 1[c_n ≥ 2] = st(ψ(w))`.
* `Papers.arxiv_2608_11716.pathStrahlerAt_bounds`: `M_t ≤ |w|` and `c_t ≤ 1` throughout the run.
-/

public section

namespace Papers.arxiv_2608_11716

/-- Prefix non-negativity predicate for a list of Dyck steps. -/
def IsDyckPrefix (L : List DyckStep) : Prop :=
  ∀ k ≤ L.length, (L.take k).count .D ≤ (L.take k).count .U

/-- Ordinate `s_t = count_U(L[0..t)) - count_D(L[0..t))` of a step list `L` at time `t`. -/
def listOrdinate (L : List DyckStep) (t : ℕ) : ℕ :=
  (L.take t).count .U - (L.take t).count .D

theorem listOrdinate_dyck (w : DyckWord) (t : ℕ) :
    listOrdinate w.toList t = dyckOrdinate w t := by
  rw [dyckOrdinate_eq]; rfl

theorem isDyckPrefix_dyck (w : DyckWord) : IsDyckPrefix w.toList :=
  fun k _ ↦ w.count_D_le_count_U k

theorem isDyckPrefix_nil : IsDyckPrefix [] := by
  intro k _
  simp

theorem isDyckPrefix_append_U {L : List DyckStep} (hL : IsDyckPrefix L) :
    IsDyckPrefix (L ++ [.U]) := by
  intro k hk
  by_cases hle : k ≤ L.length
  · rw [List.take_append_of_le_length hle]
    exact hL k hle
  · have hkeq : k = L.length + 1 := by simp at hk; omega
    subst hkeq
    rw [List.take_of_length_le (by simp), List.count_append, List.count_append]
    have h0 := hL L.length le_rfl
    rw [List.take_length] at h0
    simp only [List.count_singleton_self, List.count_singleton, beq_iff_eq, reduceCtorEq,
      ↓reduceIte]
    omega

theorem isDyckPrefix_append_dyck {L : List DyckStep} (hL : IsDyckPrefix L) (w : DyckWord) :
    IsDyckPrefix (L ++ w.toList) := by
  intro k hk
  by_cases hle : k ≤ L.length
  · rw [List.take_append_of_le_length hle]
    exact hL k hle
  · rw [List.take_append, List.take_of_length_le (by omega), List.count_append, List.count_append]
    have h0 := hL L.length le_rfl
    rw [List.take_length] at h0
    have h1 := w.count_D_le_count_U (k - L.length)
    omega

theorem listOrdinate_append_left (L R : List DyckStep) {t : ℕ} (ht : t ≤ L.length) :
    listOrdinate (L ++ R) t = listOrdinate L t := by
  simp [listOrdinate, List.take_append_of_le_length ht]

theorem listOrdinate_append_dyck {L : List DyckStep} (hL : IsDyckPrefix L) (w : DyckWord)
    (j : ℕ) :
    listOrdinate (L ++ w.toList) (L.length + j) = listOrdinate L L.length + dyckOrdinate w j := by
  rw [dyckOrdinate_eq]
  unfold listOrdinate
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.count_append, List.count_append, List.take_length]
  have h0 := hL L.length le_rfl
  rw [List.take_length] at h0
  have h1 := w.count_D_le_count_U j
  omega

/-- Latest index `t' < t` at which `listOrdinate L t' = h` (defaulting to `0` if none exists). -/
def prevSameHeightList (L : List DyckStep) (t h : ℕ) : ℕ :=
  ((List.range t).filter fun k ↦ decide (listOrdinate L k = h)).getLastD 0

/-- Latest index `t' < t` with `dyckOrdinate w t' = h` (Observation 3, `obs:strpathtwoMc`). -/
def prevSameHeight (w : DyckWord) (t h : ℕ) : ℕ :=
  prevSameHeightList w.toList t h

private theorem list_getLastD_eq_getLast {α : Type*} :
    ∀ (xs : List α) (d : α) (hne : xs ≠ []), xs.getLastD d = xs.getLast hne
  | [], _, hne => (hne rfl).elim
  | [a], _, _ => by simp
  | a :: b :: rest, d, _ => by
      simpa [List.getLastD_cons] using list_getLastD_eq_getLast (b :: rest) d (by simp)

theorem prevSameHeightList_lt {L : List DyckStep} {t h : ℕ} (ht : 0 < t) :
    prevSameHeightList L t h < t := by
  unfold prevSameHeightList
  set xs := (List.range t).filter fun k ↦ decide (listOrdinate L k = h)
  by_cases hne : xs = []
  · rw [hne]; simp [ht]
  · rw [list_getLastD_eq_getLast xs 0 hne]
    exact List.mem_range.mp (List.mem_filter.mp (List.getLast_mem hne)).1

theorem prevSameHeightList_le {L : List DyckStep} (t h : ℕ) :
    prevSameHeightList L t h ≤ t := by
  by_cases ht : 0 < t
  · exact Nat.le_of_lt (prevSameHeightList_lt ht)
  · have : t = 0 := by omega
    subst this
    simp [prevSameHeightList]

theorem prevSameHeightList_append_left (L R : List DyckStep) {t : ℕ} (ht : t ≤ L.length)
    (h : ℕ) :
    prevSameHeightList (L ++ R) t h = prevSameHeightList L t h := by
  unfold prevSameHeightList
  congr 1
  apply List.filter_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [listOrdinate_append_left L R (by omega)]

theorem prevSameHeightList_eq_of_spec {L : List DyckStep} {t h t' : ℕ}
    (hlt : t' < t) (heq : listOrdinate L t' = h)
    (hnone : ∀ k, t' < k → k < t → listOrdinate L k ≠ h) :
    prevSameHeightList L t h = t' := by
  unfold prevSameHeightList
  set xs := (List.range t).filter fun k ↦ decide (listOrdinate L k = h)
  have hmem : t' ∈ xs := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hlt, by simp [heq]⟩
  have hne : xs ≠ [] := List.ne_nil_of_mem hmem
  have hlast_mem : xs.getLast hne ∈ xs := List.getLast_mem hne
  have hlast_prop := List.mem_filter.mp hlast_mem
  have hlast_lt : xs.getLast hne < t := List.mem_range.mp hlast_prop.1
  have hlast_ord : listOrdinate L (xs.getLast hne) = h := by
    simpa using hlast_prop.2
  have hsorted : xs.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hle : t' ≤ xs.getLast hne := by
    by_contra hgt
    push Not at hgt
    have hmem_drop : t' ∈ xs.dropLast := by
      have : t' ∈ xs.dropLast ++ [xs.getLast hne] := by
        rw [List.dropLast_append_getLast hne]; exact hmem
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact h
      · omega
    have hpw := List.pairwise_append.mp (by rw [List.dropLast_append_getLast hne]; exact hsorted)
    have := hpw.2.2 t' hmem_drop (xs.getLast hne) (by simp)
    omega
  have hge : xs.getLast hne ≤ t' := by
    by_contra hgt
    push Not at hgt
    exact hnone (xs.getLast hne) hgt hlast_lt hlast_ord
  have heq_last : xs.getLast hne = t' := by omega
  rw [list_getLastD_eq_getLast xs 0 hne, heq_last]

/-- Exact characterization of `prevSameHeight` at a downward step `w[t] = D` (Observation 3,
`obs:strpathtwoMc`, `main.tex:1184-1187`): `t' = prevSameHeight w t (dyckOrdinate w (t + 1))`
satisfies `t' < t`, `s_{t'} = s_{t+1}`, and `s_{t+1} < s_k` for all `t' < k ≤ t` (in particular
`¬ ∃ t'', t' < t'' < t ∧ s_{t''} = s_{t'}`). -/
theorem prevSameHeight_spec (w : DyckWord) {t : ℕ} (ht : t < w.toList.length)
    (hD : w.toList[t] = .D) :
    let t' := prevSameHeight w t (dyckOrdinate w (t + 1))
    t' < t ∧
    dyckOrdinate w t' = dyckOrdinate w (t + 1) ∧
    (∀ k, t' < k → k ≤ t → dyckOrdinate w (t + 1) < dyckOrdinate w k) := by
  set h := dyckOrdinate w (t + 1)
  have hord_t : dyckOrdinate w t = h + 1 := by
    have := dyckOrdinate_succ_D ht hD; omega
  have hex : ∃ k < t, dyckOrdinate w k = h := by
    have hwalk : ∀ j ≤ t, ∃ k ≤ j, dyckOrdinate w k = h ∨ dyckOrdinate w j < h := by
      intro j
      induction j with
      | zero =>
          intro _
          by_cases hh0 : h = 0
          · exact ⟨0, le_rfl, Or.inl (by simp [hh0])⟩
          · exact ⟨0, le_rfl, Or.inr (by simp; omega)⟩
      | succ j ihj =>
          intro hj
          obtain ⟨k, hkj, hcase⟩ := ihj (Nat.le_of_succ_le hj)
          rcases hcase with hkeq | hjlt
          · exact ⟨k, Nat.le_succ_of_le hkj, Or.inl hkeq⟩
          · have hjlen : j < w.toList.length := by omega
            cases hjstep : w.toList[j] with
            | U =>
                have := dyckOrdinate_succ_U hjlen hjstep
                by_cases he : dyckOrdinate w (j + 1) = h
                · exact ⟨j + 1, le_rfl, Or.inl he⟩
                · exact ⟨0, Nat.zero_le _, Or.inr (by omega)⟩
            | D =>
                have := dyckOrdinate_succ_D hjlen hjstep
                exact ⟨0, Nat.zero_le _, Or.inr (by omega)⟩
    obtain ⟨k, hkt, hcase⟩ := hwalk t le_rfl
    rcases hcase with hkeq | htlt
    · refine ⟨k, ?_, hkeq⟩
      by_contra hge
      have hkt_eq : k = t := by omega
      subst hkt_eq
      omega
    · omega
  set xs := (List.range t).filter fun k ↦ decide (dyckOrdinate w k = h)
  have hxs_ne : xs ≠ [] := by
    obtain ⟨k, hkt, hkord⟩ := hex
    apply List.ne_nil_of_mem (a := k)
    rw [List.mem_filter, List.mem_range]
    exact ⟨hkt, by simp [hkord]⟩
  have hxs_eq : ((List.range t).filter fun k ↦ decide (listOrdinate w.toList k = h)) = xs := by
    apply List.filter_congr
    intro k _
    rw [listOrdinate_dyck]
  have hlast_eq : prevSameHeight w t h = xs.getLast hxs_ne := by
    unfold prevSameHeight prevSameHeightList
    rw [hxs_eq, list_getLastD_eq_getLast xs 0 hxs_ne]
  set t' := prevSameHeight w t h
  have ht'_mem : t' ∈ xs := by rw [hlast_eq]; exact List.getLast_mem hxs_ne
  have ht'_lt : t' < t := List.mem_range.mp (List.mem_filter.mp ht'_mem).1
  have ht'_ord : dyckOrdinate w t' = h := by simpa using (List.mem_filter.mp ht'_mem).2
  have hno_eq : ∀ k, t' < k → k < t → dyckOrdinate w k ≠ h := by
    intro k hkt' hkt hordk
    have hk_mem : k ∈ xs := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hkt, by simp [hordk]⟩
    have hsorted : xs.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hk_le : k ≤ xs.getLast hxs_ne := by
      have : k ∈ xs.dropLast ++ [xs.getLast hxs_ne] := by
        rw [List.dropLast_append_getLast hxs_ne]; exact hk_mem
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with hd | rfl
      · have hpw := List.pairwise_append.mp
          (by rw [List.dropLast_append_getLast hxs_ne]; exact hsorted)
        exact le_of_lt (hpw.2.2 k hd (xs.getLast hxs_ne) (by simp))
      · exact le_rfl
    omega
  have hstrict : ∀ k, t' < k → k ≤ t → h < dyckOrdinate w k := by
    intro k hkt' hkt
    by_contra hle
    push Not at hle
    have hlt_k : dyckOrdinate w k < h := by
      have hne : dyckOrdinate w k ≠ h := by
        by_cases hkeq : k = t
        · subst hkeq; omega
        · exact hno_eq k hkt' (by omega)
      omega
    have hreach_h : ∀ j, k ≤ j → j ≤ t → dyckOrdinate w j < h := by
      intro j hkj hjt
      induction j with
      | zero => omega
      | succ j ihj =>
          by_cases hkj' : k ≤ j
          · have hjlt := ihj hkj' (Nat.le_of_succ_le hjt)
            have hjlen : j < w.toList.length := by omega
            cases hjstep : w.toList[j] with
            | U =>
                have := dyckOrdinate_succ_U hjlen hjstep
                have hne : dyckOrdinate w (j + 1) ≠ h := by
                  by_cases he : j + 1 = t
                  · rw [he]; omega
                  · exact hno_eq (j + 1) (by omega) (by omega)
                omega
            | D =>
                have := dyckOrdinate_succ_D hjlen hjstep
                omega
          · have : j + 1 = k := by omega
            rw [this]; exact hlt_k
    have := hreach_h t hkt le_rfl
    omega
  exact ⟨ht'_lt, ht'_ord, hstrict⟩

/-- Dynamic `(M, c)` trajectory along a step list `L` implementing Observation 3
(`obs:strpathtwoMc`) and Observation 2 (`obs:dynamicstrdfs`). -/
def pathStrahlerList (L : List DyckStep) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
      match L[t]? with
      | some .U => (0, 0)
      | some .D =>
          let t' := prevSameHeightList L t (listOrdinate L (t + 1))
          strahlerStep (pathStrahlerList L t') (pathStrahlerList L t).1
      | none => pathStrahlerList L t
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_of_le (prevSameHeightList_le t _)
  · exact Nat.lt_succ_self t
  · exact Nat.lt_succ_self t

theorem pathStrahlerList_zero (L : List DyckStep) : pathStrahlerList L 0 = (0, 0) := by
  rw [pathStrahlerList]

theorem pathStrahlerList_succ (L : List DyckStep) (t : ℕ) :
    pathStrahlerList L (t + 1) =
      match L[t]? with
      | some .U => (0, 0)
      | some .D =>
          let t' := prevSameHeightList L t (listOrdinate L (t + 1))
          strahlerStep (pathStrahlerList L t') (pathStrahlerList L t).1
      | none => pathStrahlerList L t := by
  rw [pathStrahlerList]
  rfl

/-- Dynamic `(M, c)` pair at time `t` on a Dyck word `w` (`obs:strpathtwoMc`). -/
def pathStrahlerAt (w : DyckWord) (t : ℕ) : ℕ × ℕ :=
  pathStrahlerList w.toList t

theorem pathStrahlerAt_zero (w : DyckWord) : pathStrahlerAt w 0 = (0, 0) := by
  rw [pathStrahlerAt, pathStrahlerList_zero]

theorem pathStrahlerAt_succ_U (w : DyckWord) {t : ℕ} (ht : t < w.toList.length)
    (hU : w.toList[t] = .U) :
    pathStrahlerAt w (t + 1) = (0, 0) := by
  rw [pathStrahlerAt, pathStrahlerList_succ, List.getElem?_eq_getElem ht, hU]

theorem pathStrahlerAt_succ_D (w : DyckWord) {t : ℕ} (ht : t < w.toList.length)
    (hD : w.toList[t] = .D) :
    pathStrahlerAt w (t + 1) =
      strahlerStep (pathStrahlerAt w (prevSameHeight w t (dyckOrdinate w (t + 1))))
        (pathStrahlerAt w t).1 := by
  rw [pathStrahlerAt, pathStrahlerList_succ, List.getElem?_eq_getElem ht, hD]
  simp only [pathStrahlerAt, prevSameHeight, listOrdinate_dyck]

theorem pathStrahlerList_append_left (L R : List DyckStep) :
    ∀ {t : ℕ}, t ≤ L.length → pathStrahlerList (L ++ R) t = pathStrahlerList L t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      cases t with
      | zero => rw [pathStrahlerList_zero, pathStrahlerList_zero]
      | succ t =>
          have htlt : t < L.length := Nat.lt_of_succ_le ht
          rw [pathStrahlerList_succ, pathStrahlerList_succ, List.getElem?_append_left htlt]
          cases L[t]? with
          | none => exact ih t (Nat.lt_succ_self t) (Nat.le_of_lt htlt)
          | some s =>
              cases s with
              | U => rfl
              | D =>
                  dsimp only
                  rw [listOrdinate_append_left L R ht,
                    prevSameHeightList_append_left L R (Nat.le_of_lt htlt)]
                  have ht'_le := prevSameHeightList_le (L := L) t (listOrdinate L (t + 1))
                  rw [ih _ (Nat.lt_succ_of_le ht'_le) (le_trans ht'_le (Nat.le_of_lt htlt)),
                    ih t (Nat.lt_succ_self t) (Nat.le_of_lt htlt)]

theorem pathStrahlerList_bounds (L : List DyckStep) :
    ∀ t : ℕ, (pathStrahlerList L t).1 ≤ t ∧ (pathStrahlerList L t).2 ≤ 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      cases t with
      | zero => simp [pathStrahlerList_zero]
      | succ t =>
          rw [pathStrahlerList_succ]
          cases L[t]? with
          | none =>
              have h := ih t (Nat.lt_succ_self t)
              exact ⟨Nat.le_succ_of_le h.1, h.2⟩
          | some s =>
              cases s with
              | U => simp
              | D =>
                  dsimp only
                  set t' := prevSameHeightList L t (listOrdinate L (t + 1))
                  have ht'_le : t' ≤ t := prevSameHeightList_le t _
                  have h1 := ih t' (Nat.lt_succ_of_le ht'_le)
                  have h2 := ih t (Nat.lt_succ_self t)
                  rw [strahlerStep_eq]
                  split_ifs <;> omega

theorem pathStrahlerAt_bounds (w : DyckWord) {t : ℕ} (ht : t ≤ w.toList.length) :
    (pathStrahlerAt w t).1 ≤ w.toList.length ∧ (pathStrahlerAt w t).2 ≤ 1 := by
  have h := pathStrahlerList_bounds w.toList t
  exact ⟨le_trans h.1 ht, h.2⟩

private theorem pathStrahlerList_append_dyck (w : DyckWord) :
    ∀ (L : List DyckStep), IsDyckPrefix L →
      pathStrahlerList (L ++ w.toList) (L.length + w.toList.length) =
        ((dyckToForest w).map OrderedTree.strahler).foldl strahlerStep
          (pathStrahlerList L L.length) := by
  intro L hL
  by_cases hw : w = 0
  · subst hw
    rw [dyck_toList_zero, dyckToForest_zero]
    simp
  · set p := w.insidePart
    set q := w.outsidePart
    have hdecomp : p.nest + q = w := DyckWord.nest_insidePart_add_outsidePart hw
    have hL1_pref : IsDyckPrefix (L ++ [DyckStep.U]) := isDyckPrefix_append_U hL
    have hL3_eq : L ++ [DyckStep.U] ++ p.toList ++ [DyckStep.D] = L ++ p.nest.toList := by
      rw [dyck_toList_nest]; simp [List.append_assoc]
    have hL3_pref : IsDyckPrefix (L ++ p.nest.toList) := isDyckPrefix_append_dyck hL p.nest
    have hstep1 : pathStrahlerList (L ++ [DyckStep.U]) (L.length + 1) = (0, 0) := by
      rw [pathStrahlerList_succ]
      simp
    have hp_ih := pathStrahlerList_append_dyck p (L ++ [DyckStep.U]) hL1_pref
    have hlen1 : (L ++ [DyckStep.U]).length = L.length + 1 := by simp
    rw [hlen1, hstep1] at hp_ih
    have hp_val :
        (pathStrahlerList (L ++ [DyckStep.U] ++ p.toList) (L.length + 1 + p.toList.length)).1 =
          (dyckToTree p).strahler := by
      rw [hp_ih, ← strahlerFold_eq, strahlerFold_fst_eq_listStrahler, dyckToTree_eq,
        OrderedTree.strahler_node]
    set tD := L.length + 1 + p.toList.length
    have hord_D : listOrdinate (L ++ p.nest.toList) (tD + 1) = listOrdinate L L.length := by
      have heq : tD + 1 = L.length + p.nest.toList.length := by
        rw [dyck_toList_nest]; simp [tD]; omega
      rw [heq, listOrdinate_append_dyck hL p.nest, dyckOrdinate_length, add_zero]
    have hprev_D : prevSameHeightList (L ++ p.nest.toList) tD (listOrdinate L L.length) =
        L.length := by
      refine prevSameHeightList_eq_of_spec (by omega) ?_ ?_
      · rw [listOrdinate_append_left L p.nest.toList le_rfl]
      · intro k hk1 hk2
        have hkeq : k = L.length + (k - L.length) := by omega
        rw [hkeq, listOrdinate_append_dyck hL p.nest]
        have hj : k - L.length = (k - L.length - 1) + 1 := by omega
        rw [hj, dyckOrdinate_nest_inner p (by omega)]
        omega
    have hstep_D :
        pathStrahlerList (L ++ p.nest.toList) (L.length + p.nest.toList.length) =
          strahlerStep (pathStrahlerList L L.length) (dyckToTree p).strahler := by
      have heq : L.length + p.nest.toList.length = tD + 1 := by
        rw [dyck_toList_nest]; simp [tD]; omega
      rw [heq, pathStrahlerList_succ]
      have hgetD : (L ++ p.nest.toList)[tD]? = some .D := by
        rw [← hL3_eq]
        have hlen_pre : (L ++ [DyckStep.U] ++ p.toList).length = tD := by simp [tD]; omega
        rw [List.getElem?_append_right (by omega), hlen_pre, Nat.sub_self]
        rfl
      rw [hgetD]
      dsimp only
      rw [hord_D, hprev_D]
      have hleft_L : pathStrahlerList (L ++ p.nest.toList) L.length =
          pathStrahlerList L L.length :=
        pathStrahlerList_append_left L p.nest.toList le_rfl
      have hleft_p : pathStrahlerList (L ++ p.nest.toList) tD =
          pathStrahlerList (L ++ [DyckStep.U] ++ p.toList) tD := by
        rw [← hL3_eq]
        exact pathStrahlerList_append_left (L ++ [DyckStep.U] ++ p.toList) [DyckStep.D]
          (by simp [tD]; omega)
      rw [hleft_L, hleft_p, hp_val]
    have hq_ih := pathStrahlerList_append_dyck q (L ++ p.nest.toList) hL3_pref
    have hconcat : L ++ p.nest.toList ++ q.toList = L ++ w.toList := by
      rw [← hdecomp, dyck_toList_add, List.append_assoc]
    have hlen_tot : (L ++ p.nest.toList).length + q.toList.length = L.length + w.toList.length := by
      rw [← hdecomp, dyck_toList_add]; simp; omega
    rw [hconcat, hlen_tot, List.length_append, hstep_D] at hq_ih
    rw [hq_ih, ← hdecomp, dyckToForest_nest_add, List.map_cons, List.foldl_cons]
termination_by w.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt hw
  · exact DyckWord.semilength_outsidePart_lt hw

/-- Correctness of Observation 3 (`obs:strpathtwoMc`): running the dynamic `(M, c)` recurrence
along `w` produces `(M_n, c_n)` with `M_n = (dyckToTree w).strahler`, `c_n ≤ 1`, and
`M_n + 1[c_n ≥ 2] = (dyckToTree w).strahler`. -/
theorem pathStrahlerAt_final (w : DyckWord) :
    (pathStrahlerAt w w.toList.length).1 = (dyckToTree w).strahler ∧
    (pathStrahlerAt w w.toList.length).2 ≤ 1 ∧
    (pathStrahlerAt w w.toList.length).1 +
      (if 2 ≤ (pathStrahlerAt w w.toList.length).2 then 1 else 0) =
      (dyckToTree w).strahler := by
  have h := pathStrahlerList_append_dyck w [] isDyckPrefix_nil
  simp only [List.nil_append, List.length_nil, zero_add] at h
  have hfold : pathStrahlerAt w w.toList.length =
      strahlerFold ((dyckToForest w).map OrderedTree.strahler) := by
    rw [pathStrahlerAt, h, pathStrahlerList_zero, strahlerFold_eq]
  have hfst : (pathStrahlerAt w w.toList.length).1 = (dyckToTree w).strahler := by
    rw [hfold, strahlerFold_fst_eq_listStrahler, dyckToTree_eq, OrderedTree.strahler_node]
  have hsnd : (pathStrahlerAt w w.toList.length).2 ≤ 1 := by
    rw [hfold]
    exact strahlerFold_snd_le_one _
  refine ⟨hfst, hsnd, ?_⟩
  have hnot : ¬ (2 ≤ (pathStrahlerAt w w.toList.length).2) := by omega
  simp [hnot, hfst]

end Papers.arxiv_2608_11716
