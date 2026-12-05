module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2605_18885.Defs

/-!
# Extremum-Stack Structural Invariants and Canonical Realization

This module proves the structural invariants of Definition 3 and the
canonical sequence realization for the repaired online extremum-stack automaton
`Papers.arxiv_2605_18885.extremumStack`:

- **Wiping-loop invariants**: suffix, length, and order preservation lemmas for `popWhileMax`
  and `popWhileMin`.
- **Online automaton invariant**: `TopStackInv`, tracking the strict extrema ordering, pending
  maximum, and step-count depth invariant across `stackStep` and `runStack`.
- **Definition 3 invariants**: `extremumStack_isValid` (strictly decreasing maxima
  `extremumStack_max_strictAnti`, strictly increasing minima `extremumStack_min_strictMono`, and
  pair ordering `extremumStack_pair_lt`), `IsValidExtremumStack.nodup`, and the depth bound
  $k \le \lfloor n / 2 \rfloor + 1$ (`extremumStack_length_le`, `extremumStackFin_length_le`).
- **Canonical realizing sequence**: `canonPairsList`, `canonGridSeq`, and
  `extremumStack_canonGridSeq`, showing that every valid extremum stack `s` is realized by
  `canonGridSeq L s`.

## Main declarations

- `Papers.arxiv_2605_18885.TopStackInv`, `Papers.arxiv_2605_18885.topStackInv_runStack`.
- `Papers.arxiv_2605_18885.extremumStack_isValid`,
  `Papers.arxiv_2605_18885.extremumStack_max_strictAnti`,
  `Papers.arxiv_2605_18885.extremumStack_min_strictMono`,
  `Papers.arxiv_2605_18885.extremumStack_pair_lt`,
  `Papers.arxiv_2605_18885.IsValidExtremumStack.nodup`,
  `Papers.arxiv_2605_18885.extremumStack_length_le`,
  `Papers.arxiv_2605_18885.extremumStackFin_length_le`.
- `Papers.arxiv_2605_18885.canonPairsList`, `Papers.arxiv_2605_18885.canonGridSeq`,
  `Papers.arxiv_2605_18885.extremumStack_canonGridSeq`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  - `\label{def:stack}`, `\label{rem:alg}`: `extremumStack_isValid`,
    `extremumStack_max_strictAnti`, `extremumStack_min_strictMono`, `extremumStack_pair_lt`,
    `extremumStack_length_le`, `extremumStackFin_length_le`.
  - `\label{prop:suff}` (realizability): `canonGridSeq`, `extremumStack_canonGridSeq`.
-/

public section

namespace Papers.arxiv_2605_18885

/-! ### Wiping-Loop Structural Lemmas -/

section WipingInvariants

/-- `popWhileMax M s` is always a suffix of `s`. -/
lemma popWhileMax_suffix {L : ℕ} (M : GridPoint L) (s : List (GridPoint L × GridPoint L)) :
    popWhileMax M s <:+ s := by
  induction s with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨M', m'⟩
    rw [popWhileMax_cons]
    split_ifs
    · exact ih.trans (List.suffix_cons _ _)
    · exact List.suffix_rfl

/-- `popWhileMax M s` has length at most `s.length`. -/
lemma popWhileMax_length_le {L : ℕ} (M : GridPoint L) (s : List (GridPoint L × GridPoint L)) :
    (popWhileMax M s).length ≤ s.length :=
  (popWhileMax_suffix M s).length_le

/-- Every pair surviving `popWhileMax M s` has first coordinate strictly greater than `M` when the
first coordinates in `s` are strictly increasing (top-to-bottom). -/
lemma popWhileMax_lt_fst {L : ℕ} (M : GridPoint L) {s : List (GridPoint L × GridPoint L)}
    (hmax : List.Pairwise (fun a b ↦ a.1 < b.1) s) :
    ∀ p ∈ popWhileMax M s, M < p.1 := by
  induction s with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨M', m'⟩
    rw [popWhileMax_cons]
    have hmax_rest : List.Pairwise (fun a b ↦ a.1 < b.1) rest := hmax.tail
    split_ifs with hle
    · exact ih hmax_rest
    · have hMlt : M < M' := lt_of_not_ge hle
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact hMlt
      · exact hMlt.trans ((List.pairwise_cons.mp hmax).1 p hp_rest)

/-- When every pair in `acc` has first coordinate strictly above `M`, `popWhileMax M acc = acc`. -/
lemma popWhileMax_eq_self_of_lt {L : ℕ} {M : GridPoint L}
    {acc : List (GridPoint L × GridPoint L)} (h : ∀ q ∈ acc, M < q.1) :
    popWhileMax M acc = acc := by
  cases acc with
  | nil => rfl
  | cons q rest =>
    rcases q with ⟨M', m'⟩
    have hlt : M < M' := h (M', m') (by simp)
    have hnle : ¬ (M' ≤ M) := not_le_of_gt hlt
    rw [popWhileMax_cons]
    simp only [hnle, ↓reduceIte]

/-- Combined specification of `popWhileMin M m s` on a valid top-first stack `s`. -/
lemma popWhileMin_spec {L : ℕ} (M m : GridPoint L)
    (s : List (GridPoint L × GridPoint L))
    (hmax : List.Pairwise (fun a b ↦ a.1 < b.1) s)
    (hmin : List.Pairwise (fun a b ↦ a.2 > b.2) s)
    (hM_lt : ∀ p ∈ s, M < p.1) :
    M ≤ (popWhileMin M m s).1 ∧
      (popWhileMin M m s).2 <:+ s ∧
      (∀ p ∈ (popWhileMin M m s).2, (popWhileMin M m s).1 < p.1) ∧
      (∀ p ∈ (popWhileMin M m s).2, p.2 < m) := by
  induction s generalizing M with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨M', m'⟩
    rw [popWhileMin_cons]
    have hmax_rest : List.Pairwise (fun a b ↦ a.1 < b.1) rest := hmax.tail
    have hmin_rest : List.Pairwise (fun a b ↦ a.2 > b.2) rest := hmin.tail
    have hM_M' : M < M' := hM_lt (M', m') (by simp)
    have hM'_rest : ∀ p ∈ rest, M' < p.1 := (List.pairwise_cons.mp hmax).1
    split_ifs with hle
    · obtain ⟨h1, h2, h3, h4⟩ := ih M' hmax_rest hmin_rest hM'_rest
      exact ⟨hM_M'.le.trans h1, h2.trans (List.suffix_cons _ _), h3, h4⟩
    · have hm'_lt : m' < m := lt_of_not_ge hle
      refine ⟨le_rfl, List.suffix_rfl, hM_lt, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact hm'_lt
      · exact ((List.pairwise_cons.mp hmin).1 p hp_rest).trans hm'_lt

/-- The surviving stack tail returned by `popWhileMin M m s` has length at most `s.length`. -/
lemma popWhileMin_length_le {L : ℕ} (M m : GridPoint L)
    (s : List (GridPoint L × GridPoint L)) : (popWhileMin M m s).2.length ≤ s.length := by
  induction s generalizing M with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨M', m'⟩
    rw [popWhileMin_cons]
    split_ifs
    · exact (ih M').trans (Nat.le_succ _)
    · exact le_rfl

/-- When every pair in `acc` has second coordinate strictly below `m`, `popWhileMin M m acc`
does not pop and returns `(M, acc)`. -/
lemma popWhileMin_eq_self_of_lt {L : ℕ} {M m : GridPoint L}
    {acc : List (GridPoint L × GridPoint L)} (h : ∀ q ∈ acc, q.2 < m) :
    popWhileMin M m acc = (M, acc) := by
  cases acc with
  | nil => rfl
  | cons q rest =>
    rcases q with ⟨M', m'⟩
    have hlt : m' < m := h (M', m') (by simp)
    have hnle : ¬ (m ≤ m') := not_le_of_gt hlt
    rw [popWhileMin_cons]
    simp only [hnle, ↓reduceIte]

end WipingInvariants

/-! ### Online Automaton Invariant and Definition 3 Properties -/

section StackInvariants

/-- Inductive state invariant maintained by `stackStep` after `t` tail steps: strict top-first
ordering of completed pairs, pending-maximum dominance while descending, and the depth bound
`2 * st.topPairs.length (+ 1) ≤ t`. -/
structure TopStackInv {L : ℕ} (t : ℕ) (st : StackState L) : Prop where
  /-- Maxima in `st.topPairs` strictly increase from top to bottom. -/
  max_lt : List.Pairwise (fun a b ↦ a.1 < b.1) st.topPairs
  /-- Minima in `st.topPairs` strictly decrease from top to bottom. -/
  min_gt : List.Pairwise (fun a b ↦ a.2 > b.2) st.topPairs
  /-- Every completed pair satisfies `m < M`. -/
  pair_lt : ∀ p ∈ st.topPairs, p.2 < p.1
  /-- While `st.dir = .flat`, no completed pairs exist yet. -/
  flat_nil : st.dir = .flat → st.topPairs = []
  /-- Direction `.down` holds if and only if a pending local maximum is stored. -/
  dir_down_iff : st.dir = .down ↔ st.pendingMax.isSome = true
  /-- Step-count depth invariant when no maximum is pending. -/
  none_len : st.pendingMax = none → 2 * st.topPairs.length ≤ t
  /-- When not descending, `st.ePrev` lies strictly above all completed minima. -/
  none_min_lt : st.pendingMax = none → ∀ p ∈ st.topPairs, p.2 < st.ePrev
  /-- Step-count depth invariant while a maximum is pending. -/
  some_len : ∀ M, st.pendingMax = some M → 2 * st.topPairs.length + 1 ≤ t
  /-- While descending from pending maximum `M`, `st.ePrev < M`. -/
  some_ePrev_lt : ∀ M, st.pendingMax = some M → st.ePrev < M
  /-- Pending maximum `M` lies strictly below all completed maxima below it. -/
  some_lt_max : ∀ M, st.pendingMax = some M → ∀ p ∈ st.topPairs, M < p.1

private lemma topStackInv_init {L : ℕ} (x : GridPoint L) :
    TopStackInv 0 ⟨[], none, x, .flat⟩ where
  max_lt := List.Pairwise.nil
  min_gt := List.Pairwise.nil
  pair_lt := fun _ h ↦ by simp at h
  flat_nil := fun _ ↦ rfl
  dir_down_iff := by simp
  none_len := fun _ ↦ by simp
  none_min_lt := fun _ _ h ↦ by simp at h
  some_len := fun _ h ↦ by simp at h
  some_ePrev_lt := fun _ h ↦ by simp at h
  some_lt_max := fun _ h ↦ by simp at h

private lemma topStackInv_step {L t : ℕ} {st : StackState L}
    (h : TopStackInv t st) (u : GridPoint L) :
    TopStackInv (t + 1) (stackStep st u) := by
  rw [stackStep_def]
  by_cases heq : u = st.ePrev
  · simp only [heq, ↓reduceIte]
    exact {
      max_lt := h.max_lt
      min_gt := h.min_gt
      pair_lt := h.pair_lt
      flat_nil := h.flat_nil
      dir_down_iff := h.dir_down_iff
      none_len := fun hn ↦ (h.none_len hn).trans (Nat.le_succ t)
      none_min_lt := h.none_min_lt
      some_len := fun M hs ↦ (h.some_len M hs).trans (Nat.le_succ t)
      some_ePrev_lt := h.some_ePrev_lt
      some_lt_max := h.some_lt_max }
  · simp only [heq, ↓reduceIte]
    cases hdir : st.dir with
    | flat =>
      have hnone : st.pendingMax = none := by
        cases hpm : st.pendingMax with
        | none => rfl
        | some M =>
          have hd : st.dir = .down := h.dir_down_iff.mpr (by simp [hpm])
          rw [hdir] at hd; cases hd
      dsimp only
      by_cases hlt : st.ePrev < u
      · simp only [hlt, ↓reduceIte]
        exact {
          max_lt := h.max_lt
          min_gt := h.min_gt
          pair_lt := h.pair_lt
          flat_nil := fun hd ↦ by cases hd
          dir_down_iff := by simp [hnone]
          none_len := fun _ ↦ by dsimp only; exact (h.none_len hnone).trans (Nat.le_succ t)
          none_min_lt := fun _ p hp ↦ (h.none_min_lt hnone p hp).trans hlt
          some_len := fun _ hs ↦ by dsimp only at hs; rw [hnone] at hs; cases hs
          some_ePrev_lt := fun _ hs ↦ by dsimp only at hs; rw [hnone] at hs; cases hs
          some_lt_max := fun _ hs ↦ by dsimp only at hs; rw [hnone] at hs; cases hs }
      · simp only [hlt, ↓reduceIte]
        have hult : u < st.ePrev := lt_of_le_of_ne (le_of_not_gt hlt) heq
        exact {
          max_lt := h.max_lt
          min_gt := h.min_gt
          pair_lt := h.pair_lt
          flat_nil := fun hd ↦ by cases hd
          dir_down_iff := by simp
          none_len := fun hn ↦ by simp at hn
          none_min_lt := fun hn ↦ by simp at hn
          some_len := fun M hs ↦ by
            dsimp only at hs ⊢
            simp only [Option.some.injEq] at hs; subst hs
            have h0 := h.none_len hnone; omega
          some_ePrev_lt := fun M hs ↦ by
            dsimp only at hs ⊢
            simp only [Option.some.injEq] at hs; subst hs; exact hult
          some_lt_max := fun _ _ p hp ↦ by
            dsimp only at hp
            rw [h.flat_nil hdir] at hp
            cases hp }
    | up =>
      have hnone : st.pendingMax = none := by
        cases hpm : st.pendingMax with
        | none => rfl
        | some M =>
          have hd : st.dir = .down := h.dir_down_iff.mpr (by simp [hpm])
          rw [hdir] at hd; cases hd
      dsimp only
      by_cases hlt : st.ePrev < u
      · simp only [hlt, ↓reduceIte]
        exact {
          max_lt := h.max_lt
          min_gt := h.min_gt
          pair_lt := h.pair_lt
          flat_nil := fun hd ↦ by cases hd
          dir_down_iff := by simp [hnone]
          none_len := fun _ ↦ by dsimp only; exact (h.none_len hnone).trans (Nat.le_succ t)
          none_min_lt := fun _ p hp ↦ (h.none_min_lt hnone p hp).trans hlt
          some_len := fun _ hs ↦ by dsimp only at hs; rw [hnone] at hs; cases hs
          some_ePrev_lt := fun _ hs ↦ by dsimp only at hs; rw [hnone] at hs; cases hs
          some_lt_max := fun _ hs ↦ by dsimp only at hs; rw [hnone] at hs; cases hs }
      · simp only [hlt, ↓reduceIte]
        have hult : u < st.ePrev := lt_of_le_of_ne (le_of_not_gt hlt) heq
        have hsuf := popWhileMax_suffix st.ePrev st.topPairs
        exact {
          max_lt := h.max_lt.sublist hsuf.sublist
          min_gt := h.min_gt.sublist hsuf.sublist
          pair_lt := fun p hp ↦ h.pair_lt p (hsuf.subset hp)
          flat_nil := fun hd ↦ by cases hd
          dir_down_iff := by simp
          none_len := fun hn ↦ by simp at hn
          none_min_lt := fun hn ↦ by simp at hn
          some_len := fun M hs ↦ by
            dsimp only at hs ⊢
            simp only [Option.some.injEq] at hs; subst hs
            have h0 := h.none_len hnone
            have h1 := popWhileMax_length_le st.ePrev st.topPairs
            omega
          some_ePrev_lt := fun M hs ↦ by
            dsimp only at hs ⊢
            simp only [Option.some.injEq] at hs; subst hs; exact hult
          some_lt_max := fun M hs p hp ↦ by
            dsimp only at hs hp ⊢
            simp only [Option.some.injEq] at hs; subst hs
            exact popWhileMax_lt_fst st.ePrev h.max_lt p hp }
    | down =>
      have hsome_is : st.pendingMax.isSome = true := h.dir_down_iff.mp hdir
      rcases Option.isSome_iff_exists.mp hsome_is with ⟨M, hpm⟩
      dsimp only
      by_cases hlt : u < st.ePrev
      · simp only [hlt, ↓reduceIte]
        exact {
          max_lt := h.max_lt
          min_gt := h.min_gt
          pair_lt := h.pair_lt
          flat_nil := fun hd ↦ by cases hd
          dir_down_iff := by simp [hpm]
          none_len := fun hn ↦ by dsimp only at hn; rw [hpm] at hn; cases hn
          none_min_lt := fun hn ↦ by dsimp only at hn; rw [hpm] at hn; cases hn
          some_len := fun M' hs ↦ by
            dsimp only at hs ⊢; exact (h.some_len M' hs).trans (Nat.le_succ t)
          some_ePrev_lt := fun M' hs ↦ by
            dsimp only at hs ⊢
            rw [hpm, Option.some.injEq] at hs; subst hs
            exact hlt.trans (h.some_ePrev_lt M hpm)
          some_lt_max := h.some_lt_max }
      · simp only [hlt, ↓reduceIte, hpm]
        have heprev_lt : st.ePrev < u := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        obtain ⟨hMle, hsuf, hmax_tail, hmin_tail⟩ :=
          popWhileMin_spec M st.ePrev st.topPairs h.max_lt h.min_gt (h.some_lt_max M hpm)
        have hpair_new : st.ePrev < (popWhileMin M st.ePrev st.topPairs).1 :=
          (h.some_ePrev_lt M hpm).trans_le hMle
        exact {
          max_lt := List.pairwise_cons.mpr ⟨hmax_tail, h.max_lt.sublist hsuf.sublist⟩
          min_gt := List.pairwise_cons.mpr ⟨hmin_tail, h.min_gt.sublist hsuf.sublist⟩
          pair_lt := fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp_tail
            · exact hpair_new
            · exact h.pair_lt p (hsuf.subset hp_tail)
          flat_nil := fun hd ↦ by cases hd
          dir_down_iff := by simp
          none_len := fun _ ↦ by
            dsimp only
            simp only [List.length_cons]
            have h0 := h.some_len M hpm
            have h1 := popWhileMin_length_le M st.ePrev st.topPairs
            omega
          none_min_lt := fun _ p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp_tail
            · exact heprev_lt
            · exact (hmin_tail p hp_tail).trans heprev_lt
          some_len := fun _ hs ↦ by simp at hs
          some_ePrev_lt := fun _ hs ↦ by simp at hs
          some_lt_max := fun _ hs ↦ by simp at hs }

private lemma topStackInv_foldl {L : ℕ} (xs : List (GridPoint L))
    {t : ℕ} {st : StackState L} (h : TopStackInv t st) :
    TopStackInv (t + xs.length) (xs.foldl stackStep st) := by
  induction xs generalizing t st with
  | nil => simpa using h
  | cons u rest ih =>
    rw [List.foldl_cons, List.length_cons,
      show t + (rest.length + 1) = (t + 1) + rest.length by omega]
    exact ih (topStackInv_step h u)

/-- Every `runStack u` satisfies the inductive state invariant `TopStackInv u.order`. -/
lemma topStackInv_runStack {L : ℕ} (u : GridSeq L) : TopStackInv u.order (runStack u) := by
  rw [runStack_def, ← u.length_tail, ← Nat.zero_add u.tail.length]
  exact topStackInv_foldl u.tail (topStackInv_init u.head)

/-- Every extremum stack produced by `extremumStack` satisfies all ordering and pair invariants of
`\label{def:stack}`: strictly decreasing maxima, strictly increasing minima, and $M_i > m_i$. -/
theorem extremumStack_isValid {L : ℕ} (u : GridSeq L) :
    IsValidExtremumStack (extremumStack u) := by
  have hinv := topStackInv_runStack u
  have htop :
      List.Pairwise (fun a b ↦ a.1 < b.1) (finalizeStack (runStack u)) ∧
      List.Pairwise (fun a b ↦ a.2 > b.2) (finalizeStack (runStack u)) ∧
      ∀ p ∈ finalizeStack (runStack u), p.2 < p.1 := by
    rw [finalizeStack_def]
    cases hpm : (runStack u).pendingMax with
    | none => exact ⟨hinv.max_lt, hinv.min_gt, hinv.pair_lt⟩
    | some M =>
      dsimp only
      obtain ⟨hMle, hsuf, hmax_tail, hmin_tail⟩ :=
        popWhileMin_spec M (runStack u).ePrev (runStack u).topPairs
          hinv.max_lt hinv.min_gt (hinv.some_lt_max M hpm)
      refine ⟨List.pairwise_cons.mpr ⟨hmax_tail, hinv.max_lt.sublist hsuf.sublist⟩,
        List.pairwise_cons.mpr ⟨hmin_tail, hinv.min_gt.sublist hsuf.sublist⟩, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp_tail
      · exact (hinv.some_ePrev_lt M hpm).trans_le hMle
      · exact hinv.pair_lt p (hsuf.subset hp_tail)
  rw [extremumStack_def, isValidExtremumStack_iff, List.pairwise_map, List.pairwise_map,
    List.pairwise_reverse, List.pairwise_reverse]
  refine ⟨htop.1, htop.2.1, fun p hp ↦ htop.2.2 p (List.mem_reverse.mp hp)⟩

/-- The maxima in `extremumStack u` are strictly decreasing from bottom to top:
$M_1 > M_2 > \cdots > M_k$. -/
theorem extremumStack_max_strictAnti {L : ℕ} (u : GridSeq L) :
    List.Pairwise (· > ·) ((extremumStack u).map Prod.fst) :=
  (extremumStack_isValid u).1

/-- The minima in `extremumStack u` are strictly increasing from bottom to top:
$m_1 < m_2 < \cdots < m_k$. -/
theorem extremumStack_min_strictMono {L : ℕ} (u : GridSeq L) :
    List.Pairwise (· < ·) ((extremumStack u).map Prod.snd) :=
  (extremumStack_isValid u).2.1

/-- Every pair `(M_i, m_i)` in `extremumStack u` satisfies `M_i > m_i`. -/
theorem extremumStack_pair_lt {L : ℕ} (u : GridSeq L) :
    ∀ p ∈ extremumStack u, p.2 < p.1 :=
  (extremumStack_isValid u).2.2

/-- Every valid extremum stack has no duplicate pairs. -/
lemma IsValidExtremumStack.nodup {L : ℕ} {s : List (GridPoint L × GridPoint L)}
    (hs : IsValidExtremumStack s) : s.Nodup :=
  List.Nodup.of_map Prod.fst (hs.1.imp ne_of_gt)

/-- Every valid extremum stack has distinct first coordinates. -/
lemma IsValidExtremumStack.nodup_fst {L : ℕ} {s : List (GridPoint L × GridPoint L)}
    (hs : IsValidExtremumStack s) : (s.map Prod.fst).Nodup :=
  hs.1.imp ne_of_gt

/-- Depth bound: for $u_{0:n} \in \mathcal{G}_L^{n+1}$, the stack depth
$k = |\Pi_n|$ satisfies $k \le \lfloor n / 2 \rfloor + 1$. -/
theorem extremumStack_length_le {L : ℕ} (u : GridSeq L) :
    (extremumStack u).length ≤ u.order / 2 + 1 := by
  have hinv := topStackInv_runStack u
  rw [extremumStack_def, List.length_reverse]
  rcases hpm : (runStack u).pendingMax with _ | M
  · have h0 := hinv.none_len hpm
    simp only [finalizeStack_def, hpm]
    omega
  · have h0 := hinv.some_len M hpm
    have h1 := popWhileMin_length_le M (runStack u).ePrev (runStack u).topPairs
    simp only [finalizeStack_def, hpm, List.length_cons]
    omega

/-- Depth bound for indexed sequences `u : Fin (n + 1) → GridPoint L`. -/
theorem extremumStackFin_length_le {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    (extremumStackFin u).length ≤ n / 2 + 1 := by
  rw [extremumStackFin_def]
  simpa using extremumStack_length_le (GridSeq.ofFn u)

end StackInvariants

/-! ### Canonical Sequence Realization -/

section CanonicalRealization

/-- Flattens a list of `(M, m)` pairs into `[M_1, m_1, M_2, m_2, ...]`. -/
@[expose]
def canonPairsList {L : ℕ} : List (GridPoint L × GridPoint L) → List (GridPoint L)
  | [] => []
  | p :: rest => p.1 :: p.2 :: canonPairsList rest

/-- `canonPairsList` on the empty list is `[]`. -/
@[simp, grind =]
lemma canonPairsList_nil {L : ℕ} :
    canonPairsList ([] : List (GridPoint L × GridPoint L)) = [] := rfl

/-- `canonPairsList` on a cons cell. -/
@[simp, grind =]
lemma canonPairsList_cons {L : ℕ} (p : GridPoint L × GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    canonPairsList (p :: rest) = p.1 :: p.2 :: canonPairsList rest := rfl

/-- Canonical nonempty grid sequence realizing any valid extremum stack `s`: returns `[⊥]` on
`[]` and `[M_1, m_1, M_2, m_2, ..., M_k, m_k]` on `[(M_1, m_1), ..., (M_k, m_k)]`. -/
@[expose]
def canonGridSeq (L : ℕ) (s : List (GridPoint L × GridPoint L)) : GridSeq L :=
  match s with
  | [] => ⟨[⊥], List.cons_ne_nil ⊥ []⟩
  | p :: rest => ⟨p.1 :: p.2 :: canonPairsList rest, List.cons_ne_nil p.1 _⟩

/-- Definitional characterization of `canonGridSeq`. -/
lemma canonGridSeq_def (L : ℕ) (s : List (GridPoint L × GridPoint L)) :
    canonGridSeq L s =
      match s with
      | [] => ⟨[⊥], List.cons_ne_nil ⊥ []⟩
      | p :: rest => ⟨p.1 :: p.2 :: canonPairsList rest, List.cons_ne_nil p.1 _⟩ :=
  rfl

private lemma finalizeStack_canonPairsList {L : ℕ} (M m : GridPoint L)
    (rest acc : List (GridPoint L × GridPoint L))
    (hmM : m < M)
    (hmax : ∀ q ∈ acc, M < q.1)
    (hmin : ∀ q ∈ acc, q.2 < m)
    (hvalid : IsValidExtremumStack ((M, m) :: rest)) :
    finalizeStack ((canonPairsList rest).foldl stackStep ⟨acc, some M, m, .down⟩) =
      rest.reverse ++ (M, m) :: acc := by
  induction rest generalizing M m acc with
  | nil =>
    rw [canonPairsList_nil, List.foldl_nil, finalizeStack_def]
    dsimp only
    rw [popWhileMin_eq_self_of_lt hmin]
    simp
  | cons p tail ih =>
    rcases p with ⟨M', m'⟩
    have hM'ltM : M' < M := (List.pairwise_cons.mp hvalid.1).1 M' (by simp)
    have hmltm' : m < m' := (List.pairwise_cons.mp hvalid.2.1).1 m' (by simp)
    have hm'ltM' : m' < M' := hvalid.2.2 (M', m') (by simp)
    have hmM' : m < M' := hm'ltM'.trans' hmltm'
    have hstep1 :
        stackStep ⟨acc, some M, m, .down⟩ M' = ⟨(M, m) :: acc, none, M', .up⟩ := by
      have hne : M' ≠ m := ne_of_gt hmM'
      have hnlt : ¬ (M' < m) := not_lt_of_gt hmM'
      rw [stackStep_def]
      simp only [hne, hnlt, ↓reduceIte, popWhileMin_eq_self_of_lt hmin]
    have hmax_acc' : ∀ q ∈ (M, m) :: acc, M' < q.1 := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_acc
      · exact hM'ltM
      · exact hM'ltM.trans (hmax q hq_acc)
    have hstep2 :
        stackStep ⟨(M, m) :: acc, none, M', .up⟩ m' = ⟨(M, m) :: acc, some M', m', .down⟩ := by
      have hne : m' ≠ M' := ne_of_lt hm'ltM'
      have hnlt : ¬ (M' < m') := not_lt_of_gt hm'ltM'
      rw [stackStep_def]
      simp only [hne, hnlt, ↓reduceIte, popWhileMax_eq_self_of_lt hmax_acc']
    have hvalid_tail : IsValidExtremumStack ((M', m') :: tail) :=
      ⟨hvalid.1.tail, hvalid.2.1.tail, fun q hq ↦ hvalid.2.2 q (List.mem_cons_of_mem _ hq)⟩
    have hmin_acc' : ∀ q ∈ (M, m) :: acc, q.2 < m' := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_acc
      · exact hmltm'
      · exact (hmin q hq_acc).trans hmltm'
    rw [canonPairsList_cons, List.foldl_cons, List.foldl_cons, hstep1, hstep2,
      ih M' m' ((M, m) :: acc) hm'ltM' hmax_acc' hmin_acc' hvalid_tail]
    simp

/-- Every valid extremum stack `s` is realized by `canonGridSeq L s`. -/
theorem extremumStack_canonGridSeq {L : ℕ} {s : List (GridPoint L × GridPoint L)}
    (hs : IsValidExtremumStack s) :
    extremumStack (canonGridSeq L s) = s := by
  cases s with
  | nil =>
    rw [canonGridSeq_def, extremumStack_def, runStack_def, GridSeq.head_def, GridSeq.tail_def]
    simp [finalizeStack_def]
  | cons p rest =>
    rcases p with ⟨M, m⟩
    have hmM : m < M := hs.2.2 (M, m) (by simp)
    have hstep0 : stackStep ⟨[], none, M, .flat⟩ m = ⟨[], some M, m, .down⟩ := by
      have hne : m ≠ M := ne_of_lt hmM
      have hnlt : ¬ (M < m) := not_lt_of_gt hmM
      rw [stackStep_def]
      simp only [hne, hnlt, ↓reduceIte]
    rw [canonGridSeq_def, extremumStack_def, runStack_def, GridSeq.head_def, GridSeq.tail_def]
    dsimp only [List.head_cons, List.tail_cons]
    rw [List.foldl_cons, hstep0,
      finalizeStack_canonPairsList M m rest [] hmM (fun _ h ↦ by simp at h)
        (fun _ h ↦ by simp at h) hs]
    simp

end CanonicalRealization

end Papers.arxiv_2605_18885

end
