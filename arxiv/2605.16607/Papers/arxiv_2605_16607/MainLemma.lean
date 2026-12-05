module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Dobák, Eion Mulrenin, "Recursive
   upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey
   numbers", arXiv:2605.16607, https://arxiv.org/abs/2605.16607. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16607.SubroutineReplay

/-!
# Main Replay Lemma, Endgame Claim, and Injection Claim

Deterministic multi-round replay correspondence for `subroutineStrategy`, together with Lemma 4
(prefix agreement and edge correspondence), Claim 5 (endgame clique lifting and per-round query
length bounds), and Claim 6 (label injectivity and `< m` length bound) from Section 2 of
`arXiv:2605.16607`, verified under standard Lean axioms.

## Main declarations

- `subroutinePlayStep`, `roundPast`, `roundEdges`, `roundState`: deterministic multi-round replay
  state and `Finset.playVertexOnlineGame` correspondence
  (`playVertexOnlineGame_subroutineStrategy_cases`).
- `mainLemma_subPast_active_eq`, `mainLemma_active_eq_filter`, `mainLemma_edge_iff`,
  `mainLemma_edge_roundEdges_iff`: Lemma 4.
- `hasMonoClique_of_subEdges_prefix`, `roundState_cur_length_lt_of_not_won`,
  `roundState_cur_length_le_of_won`, `endgame_of_cur_length_ge`: Claim 5.
- `roundState_cur_colors_injOn`, `vertexLabel_injOn_roundPast`,
  `roundState_cur_length_le_sub_one_of_not_won`, `vertexLabel_roundPast_length_le_sub_one`:
  Claim 6.

## Source correspondence

Corresponds to Lemma 4, Claim 5, and Claim 6 in Section 2 of `paper.tex`
(`arXiv:2605.16607`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16607

/-! ### 1. Deterministic Game Replay State and Game Correspondence -/

/-- Deterministic replay state `(past, edges)` after `j` rounds of `subroutineStrategy k B_sub`
against Painter `P` with target tuple `t`. -/
noncomputable def subroutinePlayStep (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) :
    ℕ → List (List (Finset ℕ × κ)) × List (Finset ℕ × κ)
  | 0 => ([], [])
  | j + 1 =>
    let prev := subroutinePlayStep k t P B_sub j
    let st := subroutineFinalState k t P B_sub prev.1 prev.2
    (prev.1 ++ [st.cur], st.edges)

/-- Definitional unfolding of `subroutinePlayStep`. -/
lemma subroutinePlayStep_def (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    subroutinePlayStep k t P B_sub j =
      match j with
      | 0 => ([], [])
      | j + 1 =>
        let prev := subroutinePlayStep k t P B_sub j
        let st := subroutineFinalState k t P B_sub prev.1 prev.2
        (prev.1 ++ [st.cur], st.edges) := by
  cases j <;> rfl

/-- Initial value of `subroutinePlayStep` at round `0`. -/
@[simp]
theorem subroutinePlayStep_zero (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) :
    subroutinePlayStep k t P B_sub 0 = ([], []) := by rfl

/-- One-step recurrence for `subroutinePlayStep`. -/
theorem subroutinePlayStep_succ (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    subroutinePlayStep k t P B_sub (j + 1) =
      (let prev := subroutinePlayStep k t P B_sub j
      let st := subroutineFinalState k t P B_sub prev.1 prev.2
      (prev.1 ++ [st.cur], st.edges)) := by rfl

/-- Chronological round-history `past` before round `j`. -/
noncomputable def roundPast (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (j : ℕ) : List (List (Finset ℕ × κ)) :=
  (subroutinePlayStep k t P B_sub j).1

/-- Global colored `k`-edge list accumulated before round `j`. -/
noncomputable def roundEdges (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (j : ℕ) : List (Finset ℕ × κ) :=
  (subroutinePlayStep k t P B_sub j).2

/-- Subroutine execution trace for round `j`. -/
noncomputable def roundState (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (j : ℕ) : SubroutineTrace κ :=
  subroutineFinalState k t P B_sub (roundPast k t P B_sub j) (roundEdges k t P B_sub j)

/-- Definitional unfolding of `roundPast`. -/
lemma roundPast_def (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    roundPast k t P B_sub j = (subroutinePlayStep k t P B_sub j).1 := by rfl

/-- Definitional unfolding of `roundEdges`. -/
lemma roundEdges_def (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    roundEdges k t P B_sub j = (subroutinePlayStep k t P B_sub j).2 := by rfl

/-- Definitional unfolding of `roundState`. -/
lemma roundState_def (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    roundState k t P B_sub j =
      subroutineFinalState k t P B_sub (roundPast k t P B_sub j) (roundEdges k t P B_sub j) := by
  rfl

/-- `roundPast` is empty at round `0`. -/
@[simp]
theorem roundPast_zero (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) :
    roundPast k t P B_sub 0 = [] := by rfl

/-- `roundEdges` is empty at round `0`. -/
@[simp]
theorem roundEdges_zero (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) :
    roundEdges k t P B_sub 0 = [] := by rfl

/-- One-step recurrence for `roundPast`. -/
theorem roundPast_succ (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    roundPast k t P B_sub (j + 1) =
      roundPast k t P B_sub j ++ [(roundState k t P B_sub j).cur] := by rfl

/-- One-step recurrence for `roundEdges`. -/
theorem roundEdges_succ (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    roundEdges k t P B_sub (j + 1) = (roundState k t P B_sub j).edges := by rfl

/-- `roundPast` at step `j` has length `j`. -/
@[simp]
theorem roundPast_length (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    (roundPast k t P B_sub j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [roundPast_succ, List.length_append, List.length_singleton, ih]

private lemma playVertexOnlineRound_not_won_not_hasMonoClique (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {seen : Finset (Finset ℕ)}
    (rnd : Finset.VertexOnlineRound r k κ seen) (edges cur : List (Finset ℕ × κ))
    (hinit : ¬ Finset.HasMonoClique k t (r + 1) edges)
    (hnwon : (Finset.playVertexOnlineRound k t P r rnd edges cur).2.2 = false) :
    ¬ Finset.HasMonoClique k t (r + 1)
      (Finset.playVertexOnlineRound k t P r rnd edges cur).1 := by
  induction rnd generalizing edges cur with
  | stop => simpa using hinit
  | ask _ _ _ _ _ ih =>
    rw [Finset.playVertexOnlineRound_ask] at hnwon ⊢; dsimp only at hnwon ⊢
    split_ifs at hnwon ⊢ with hmono
    exact ih _ _ _ hmono hnwon

private lemma playVertexOnlineRound_won_hasMonoClique (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {seen : Finset (Finset ℕ)}
    (rnd : Finset.VertexOnlineRound r k κ seen) (edges cur : List (Finset ℕ × κ))
    (hwon : (Finset.playVertexOnlineRound k t P r rnd edges cur).2.2 = true) :
    Finset.HasMonoClique k t (r + 1)
      (Finset.playVertexOnlineRound k t P r rnd edges cur).1 := by
  induction rnd generalizing edges cur with
  | stop => simp at hwon
  | ask _ _ _ _ _ ih =>
    rw [Finset.playVertexOnlineRound_ask] at hwon ⊢; dsimp only at hwon ⊢
    split_ifs at hwon ⊢ with hmono
    · exact hmono
    · exact ih _ _ _ hwon

private lemma playVertexOnlineRound_length_add (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {seen : Finset (Finset ℕ)}
    (rnd : Finset.VertexOnlineRound r k κ seen) (edges cur : List (Finset ℕ × κ)) :
    (Finset.playVertexOnlineRound k t P r rnd edges cur).1.length + cur.length =
      edges.length + (Finset.playVertexOnlineRound k t P r rnd edges cur).2.1.length := by
  induction rnd generalizing edges cur with
  | stop => simp
  | ask base _ _ _ _ ih =>
    rw [Finset.playVertexOnlineRound_ask]; dsimp only
    split_ifs
    · simp only [List.length_append, List.length_singleton]; omega
    · let c := P edges (insert r base)
      have h_ih := ih c (edges ++ [(insert r base, c)]) (cur ++ [(base, c)])
      dsimp only [c] at h_ih
      simp only [List.length_append, List.length_singleton] at h_ih; omega

/-- Prefix monotonicity of `roundPast` in the round index. -/
theorem roundPast_prefix_of_le (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {i j : ℕ} (hij : i ≤ j) :
    roundPast k t P B_sub i <+: roundPast k t P B_sub j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    exact (ih (Nat.le_add_right i d)).trans
      (by rw [← Nat.add_assoc, roundPast_succ]; exact List.prefix_append _ _)

/-- Prefix monotonicity of `roundEdges` in the round index. -/
theorem roundEdges_prefix_of_le (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {i j : ℕ} (hij : i ≤ j) :
    roundEdges k t P B_sub i <+: roundEdges k t P B_sub j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    refine (ih (Nat.le_add_right i d)).trans ?_
    rw [← Nat.add_assoc, roundEdges_succ, roundState_def]
    have hp := (Finset.playVertexOnlineRound_prefix k (roundPast k t P B_sub (i + d)).length t P
      (subroutineStrategy k B_sub (roundPast k t P B_sub (i + d)))
      (roundEdges k t P B_sub (i + d)) []).1
    rwa [playVertexOnlineRound_subroutineStrategy] at hp

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

/-- Entry `i < j` of `roundPast ... j` is `(roundState ... i).cur`. -/
theorem roundPast_getElem_of_lt (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {i j : ℕ} (hij : i < j) :
    (roundPast k t P B_sub j)[i]'(by simp [hij]) = (roundState k t P B_sub i).cur := by
  have hpfx := roundPast_prefix_of_le k t P B_sub hij
  have h1 : (roundPast k t P B_sub (i + 1))[i]'(by simp) =
      (roundState k t P B_sub i).cur := by
    have hlt : (roundPast k t P B_sub i).length ≤ i := by simp
    have happ := List.getElem_append_right hlt (bs := [(roundState k t P B_sub i).cur])
      (h₂ := by simp)
    simp only [roundPast_length] at happ
    exact (list_getElem_of_eq (roundPast_succ k t P B_sub i) _).trans (by simp [happ])
  exact (List.IsPrefix.getElem hpfx (by simp)).symm.trans h1

/-- `vertexLabel k (roundPast ... j) i` agrees with `(roundState ... i).cur.map Prod.snd` for all
`i < j`. -/
theorem vertexLabel_roundPast_of_lt (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {i j : ℕ} (hij : i < j) :
    vertexLabel k (roundPast k t P B_sub j) i = (roundState k t P B_sub i).cur.map Prod.snd := by
  by_cases hi : i < k - 1
  · have hst : roundState k t P B_sub i =
        { active := [], subPast := [], subEdges := [], cur := [],
          edges := roundEdges k t P B_sub i, won := false } := by
      rw [roundState_def]
      exact subroutineFinalState_of_lt_pred t P B_sub (by simpa using hi) _
    rw [vertexLabel_of_lt _ hi, hst]; simp
  · have hge : k - 1 ≤ i := Nat.le_of_not_lt hi
    rw [vertexLabel_of_ge_of_lt_length _ hge (by simp [hij]),
      roundPast_getElem_of_lt k t P B_sub hij]

/-- Initial vertices `i < k - 1` have empty `vertexLabel` in `roundPast ... j`. -/
theorem vertexLabel_roundPast_of_lt_pred (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {i : ℕ} (hi : i < k - 1) (j : ℕ) :
    vertexLabel k (roundPast k t P B_sub j) i = [] :=
  vertexLabel_of_lt _ hi

/-- Every edge in `roundEdges k t P B_sub j` is a subset of `Finset.range j`. -/
theorem roundEdges_subset_range (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    ∀ p ∈ roundEdges k t P B_sub j, p.1 ⊆ Finset.range j := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro p hp; rw [roundEdges_succ, roundState_def] at hp
    by_cases hk : 2 ≤ k
    · by_cases hj : k - 1 ≤ j
      · have hp' : k - 1 ≤ (roundPast k t P B_sub j).length := by simp [hj]
        have hcorr := subroutineFinalState_edges_correspondence hk t P B_sub hp'
          (roundEdges k t P B_sub j)
        rcases hcorr.2.1 p.1 p.2 hp with hp0 | ⟨e_sub, he_sub, _, heq⟩
        · exact (ih p hp0).trans (Finset.range_mono (Nat.le_succ j))
        · rw [heq, roundPast_length]
          refine Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), ?_⟩
          refine (liftActiveSubset_subset_range fun x hx ↦ ?_).trans
            (Finset.range_mono (Nat.le_succ j))
          have hlt := subroutineFinalState_active_lt k t P B_sub
            (roundPast k t P B_sub j) (roundEdges k t P B_sub j) x hx
          rwa [roundPast_length] at hlt
      · have hj' : (roundPast k t P B_sub j).length < k - 1 := by simp [Nat.lt_of_not_le hj]
        rw [subroutineFinalState_of_lt_pred t P B_sub hj'] at hp
        exact (ih p hp).trans (Finset.range_mono (Nat.le_succ j))
    · rw [subroutineFinalState_of_lt_two t P B_sub (Nat.lt_of_not_le hk)] at hp
      exact (ih p hp).trans (Finset.range_mono (Nat.le_succ j))

/-- For `2 ≤ k`, every edge in `roundEdges k t P B_sub j` has cardinality `k`. -/
theorem roundEdges_card_of_ge {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    ∀ p ∈ roundEdges k t P B_sub j, p.1.card = k := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro p hp; rw [roundEdges_succ, roundState_def] at hp
    by_cases hj : k - 1 ≤ j
    · have hp' : k - 1 ≤ (roundPast k t P B_sub j).length := by simp [hj]
      have hcorr := subroutineFinalState_edges_correspondence hk t P B_sub hp'
        (roundEdges k t P B_sub j)
      rcases hcorr.2.1 p.1 p.2 hp with hp0 | ⟨e_sub, he_sub, hmem, heq⟩
      · exact ih p hp0
      · have hse := (subroutineFinalState_subEdges_props hk t P B_sub hp'
          (roundEdges k t P B_sub j)).2.1 (e_sub, p.2) hmem
        have hj_not : j ∉ liftActiveSubset _
            (subroutineFinalState_active_nodup k t P B_sub
              (roundPast k t P B_sub j) (roundEdges k t P B_sub j)) e_sub he_sub := fun hm ↦ by
          have hlt := subroutineFinalState_active_lt k t P B_sub
            (roundPast k t P B_sub j) (roundEdges k t P B_sub j) j
            (List.mem_toFinset.mp (liftActiveSubset_subset_toFinset _ _ _ _ hm))
          rw [roundPast_length] at hlt; exact Nat.lt_irrefl j hlt
        rw [heq, roundPast_length, Finset.card_insert_of_notMem hj_not, card_liftActiveSubset,
          hse.2]
        omega
    · have hj' : (roundPast k t P B_sub j).length < k - 1 := by simp [Nat.lt_of_not_le hj]
      rw [subroutineFinalState_of_lt_pred t P B_sub hj'] at hp; exact ih p hp

/-- The edge count after round `j` equals the previous edge count plus
`(roundState ... j).cur.length`. -/
theorem roundState_edges_length (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ) :
    (roundState k t P B_sub j).edges.length =
      (roundEdges k t P B_sub j).length + (roundState k t P B_sub j).cur.length := by
  have hplay := playVertexOnlineRound_subroutineStrategy k t P B_sub
    (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
  have hlen := playVertexOnlineRound_length_add k (roundPast k t P B_sub j).length t P
    (subroutineStrategy k B_sub (roundPast k t P B_sub j)) (roundEdges k t P B_sub j) []
  rw [hplay] at hlen; simpa [roundState_def] using hlen

/-- If no prior round `< j` won, then `roundEdges k t P B_sub j` contains no monochromatic
`k`-clique on `Finset.range (j + 1)`. -/
theorem roundEdges_not_hasMonoClique {k : ℕ} (hk : 2 ≤ k) {κ : Type*} {t : κ → ℕ}
    (ht : ∀ c, k ≤ t c) (P : Finset.OnlinePainter κ)
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (j : ℕ)
    (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) :
    ¬ Finset.HasMonoClique k t (j + 1) (roundEdges k t P B_sub j) := by
  induction j with
  | zero =>
    intro hm; obtain ⟨c, S, hSsub, hScard, _⟩ := Finset.hasMonoClique_iff.mp hm
    have hle := (Finset.card_le_card hSsub).trans_eq (Finset.card_range 1)
    have hc := ht c; omega
  | succ j ih =>
    have hno_j : ¬ Finset.HasMonoClique k t ((roundPast k t P B_sub j).length + 1)
        (roundEdges k t P B_sub j) := by
      rw [roundPast_length]
      exact ih fun r hr ↦ hprev r (Nat.lt_succ_of_lt hr)
    have hnwon_j : (roundState k t P B_sub j).won = false := hprev j (Nat.lt_succ_self j)
    have hplay := playVertexOnlineRound_subroutineStrategy k t P B_sub
      (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
    dsimp only at hplay
    have hno_j1 : ¬ Finset.HasMonoClique k t (j + 1) (roundEdges k t P B_sub (j + 1)) := by
      rw [roundEdges_succ, roundState_def]
      have hres := playVertexOnlineRound_not_won_not_hasMonoClique k
        (roundPast k t P B_sub j).length t P
        (subroutineStrategy k B_sub (roundPast k t P B_sub j)) (roundEdges k t P B_sub j) []
        hno_j (by rw [hplay]; rw [roundState_def] at hnwon_j; exact hnwon_j)
      rw [hplay, roundPast_length] at hres
      exact hres
    intro hm
    exact hno_j1 (Finset.hasMonoClique_of_subset_range (by omega) ht
      (roundEdges_subset_range k t P B_sub (j + 1)) hm)

private lemma playVertexOnlineAux_subroutineStrategy_cases {k : ℕ} (hk : 2 ≤ k) {κ : Type*}
    {t : κ → ℕ} (ht : ∀ c, k ≤ t c) (P : Finset.OnlinePainter κ)
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) :
    ∀ (rem j : ℕ), (∀ r < j, (roundState k t P B_sub r).won = false) →
      (Finset.playVertexOnlineAux k t (subroutineStrategy k B_sub) P rem
          (roundPast k t P B_sub j) (roundEdges k t P B_sub j) =
        { verts := j + rem, edges := roundEdges k t P B_sub (j + rem), won := false } ∧
        ∀ r < j + rem, (roundState k t P B_sub r).won = false) ∨
      (∃ n, j ≤ n ∧ n < j + rem ∧ (∀ r < n, (roundState k t P B_sub r).won = false) ∧
        (roundState k t P B_sub n).won = true ∧
        Finset.playVertexOnlineAux k t (subroutineStrategy k B_sub) P rem
            (roundPast k t P B_sub j) (roundEdges k t P B_sub j) =
          { verts := n + 1, edges := (roundState k t P B_sub n).edges, won := true }) := by
  intro rem; induction rem with
  | zero =>
    intro j hprev; left
    rw [Finset.playVertexOnlineAux_zero, roundPast_length]; exact ⟨rfl, hprev⟩
  | succ rem ih =>
    intro j hprev; rw [Finset.playVertexOnlineAux_succ]; dsimp only
    have hno : ¬ Finset.HasMonoClique k t ((roundPast k t P B_sub j).length + 1)
        (roundEdges k t P B_sub j) := by
      rw [roundPast_length]
      exact roundEdges_not_hasMonoClique hk ht P B_sub j hprev
    simp only [hno, ↓reduceIte]
    have hplay := playVertexOnlineRound_subroutineStrategy k t P B_sub
      (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
    dsimp only at hplay; rw [← roundState_def] at hplay; rw [hplay]
    cases hwon : (roundState k t P B_sub j).won
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hprev1 : ∀ r < j + 1, (roundState k t P B_sub r).won = false := fun r hr ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | rfl <;> [exact hprev r h; exact hwon]
      rw [← roundPast_succ, ← roundEdges_succ]
      rcases ih (j + 1) hprev1 with ⟨heq, hall⟩ | ⟨n, hjn, hnlt, hnp, hnw, heq⟩
      · left; rw [show j + (rem + 1) = j + 1 + rem by omega]; exact ⟨heq, hall⟩
      · right; exact ⟨n, by omega, by omega, hnp, hnw, heq⟩
    · simp only [↓reduceIte, roundPast_length]
      right; exact ⟨j, le_rfl, by omega, hprev, hwon, rfl⟩

/-- Exact case dichotomy for `Finset.playVertexOnlineGame` on `subroutineStrategy k B_sub`. -/
theorem playVertexOnlineGame_subroutineStrategy_cases {k : ℕ} (hk : 2 ≤ k) {κ : Type*}
    {t : κ → ℕ} (ht : ∀ c, k ≤ t c) (P : Finset.OnlinePainter κ)
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (V : ℕ) :
    (Finset.playVertexOnlineGame k t (subroutineStrategy k B_sub) P V =
        { verts := V, edges := roundEdges k t P B_sub V, won := false } ∧
        ∀ r < V, (roundState k t P B_sub r).won = false) ∨
      (∃ n < V, (∀ r < n, (roundState k t P B_sub r).won = false) ∧
        (roundState k t P B_sub n).won = true ∧
        Finset.playVertexOnlineGame k t (subroutineStrategy k B_sub) P V =
          { verts := n + 1, edges := (roundState k t P B_sub n).edges, won := true }) := by
  have h0 : ¬ Finset.HasMonoClique k t 0 ([] : List (Finset ℕ × κ)) := fun hm ↦ by
    obtain ⟨c, S, hSsub, hScard, _⟩ := Finset.hasMonoClique_iff.mp hm
    have hle := (Finset.card_le_card hSsub).trans_eq (Finset.card_range 0)
    have hc := ht c; omega
  rw [Finset.playVertexOnlineGame_def]; simp only [h0, ↓reduceIte]
  rcases playVertexOnlineAux_subroutineStrategy_cases hk ht P B_sub V 0 (fun r hr ↦ by omega) with
    ⟨heq, hall⟩ | ⟨n, _, hnlt, hnp, hnw, heq⟩
  · simp only [roundPast_zero, roundEdges_zero, Nat.zero_add] at heq hall
    left; exact ⟨heq, hall⟩
  · simp only [roundPast_zero, roundEdges_zero, Nat.zero_add] at heq hnlt
    right; exact ⟨n, hnlt, hnp, hnw, heq⟩

/-! ### 2. Lemma 4 -/

private lemma flatten_map_snd_append {κ : Type*} (l₁ l₂ : List (List (Finset ℕ × κ))) :
    (l₁ ++ l₂).flatten.map Prod.snd =
      l₁.flatten.map Prod.snd ++ l₂.flatten.map Prod.snd := by
  simp [List.flatten_append, List.map_append]

private lemma flatten_map_snd_cons {κ : Type*} (a : List (Finset ℕ × κ))
    (l : List (List (Finset ℕ × κ))) :
    (a :: l).flatten.map Prod.snd = a.map Prod.snd ++ l.flatten.map Prod.snd := by
  simp [List.flatten_cons, List.map_append]

/-- Prefix correspondence for the subroutine replay: if `k - 1 ≤ i < j` and
`i ∈ (roundState ... j).active`, then for the unique index `f` with
`(roundState ... j).active[f] = i`, both `subPast` and `active` of round `i` coincide with the
`take f` prefixes of round `j`. -/
theorem mainLemma_subPast_active_eq {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {i j : ℕ}
    (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hi_ge : k - 1 ≤ i)
    (hij : i < j) (hi_act : i ∈ (roundState k t P B_sub j).active) :
    ∃ (f : ℕ) (hf : f < (roundState k t P B_sub j).active.length),
      f ≤ (roundState k t P B_sub j).subPast.length ∧ k - 1 ≤ f ∧
        (roundState k t P B_sub j).active[f]'hf = i ∧
        (roundState k t P B_sub i).subPast = (roundState k t P B_sub j).subPast.take f ∧
        (roundState k t P B_sub i).active = (roundState k t P B_sub j).active.take f := by
  set st_j := roundState k t P B_sub j
  set st_i := roundState k t P B_sub i
  have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp; omega
  have hp_i : k - 1 ≤ (roundPast k t P B_sub i).length := by simp [hi_ge]
  obtain ⟨f, hf, hact_f⟩ := List.getElem_of_mem hi_act
  have hf_sp : f ≤ st_j.subPast.length := by
    have hle := (subroutineFinalState_subPast_length_le k t P B_sub
      (roundPast k t P B_sub j) (roundEdges k t P B_sub j)).1
    have hwon_le := (subroutineFinalState_subPast_length_le k t P B_sub
      (roundPast k t P B_sub j) (roundEdges k t P B_sub j)).2
    cases hwon : st_j.won
    · have hn := subroutineFinalState_of_not_won hk t P B_sub hp_j (roundEdges k t P B_sub j) hwon
      change st_j.subPast.length = st_j.active.length ∧ _ at hn
      omega
    · have hw := hwon_le hwon; change st_j.active.length = st_j.subPast.length + 1 at hw; omega
  have hfk1 : k - 1 ≤ f := by
    by_contra hlt; replace hlt := Nat.lt_of_not_le hlt
    have hrng :=
      (subroutineFinalState_range_prefix hk t P B_sub hp_j (roundEdges k t P B_sub j)).1
    have h1 : (List.range (k - 1))[f]'(by simp [hlt]) = st_j.active[f]'hf :=
      List.IsPrefix.getElem hrng (by simp [hlt])
    rw [List.getElem_range, hact_f] at h1; omega
  have hnw_i := subroutineFinalState_of_not_won hk t P B_sub hp_i (roundEdges k t P B_sub i)
    (hprev i hij)
  change st_i.subPast.length = st_i.active.length ∧
    nextActiveVertex? k (roundPast k t P B_sub i) st_i.active (st_i.cur.map Prod.snd) = none ∧
    st_i.cur.map Prod.snd = st_i.subPast.flatten.map Prod.snd ∧ _ at hnw_i
  have hact_j_nodup : st_j.active.Nodup :=
    subroutineFinalState_active_nodup k t P B_sub _ _
  have hnext_f := subroutineFinalState_nextActiveVertex_at hk t P B_sub hp_j
    (roundEdges k t P B_sub j) hf
  change nextActiveVertex? k (roundPast k t P B_sub j) (st_j.active.take f)
    ((st_j.subPast.take f).flatten.map Prod.snd) = some (st_j.active[f]'hf) at hnext_f
  rw [hact_f, nextActiveVertex?_eq_some_iff] at hnext_f
  have hflat : st_i.subPast.flatten.map Prod.snd =
      (st_j.subPast.take f).flatten.map Prod.snd := by
    rw [← hnw_i.2.2.1, ← vertexLabel_roundPast_of_lt k t P B_sub hij]; exact hnext_f.2.2.1
  have hstep : ∀ h ≤ f, h ≤ st_i.subPast.length ∧
      st_i.subPast.take h = st_j.subPast.take h ∧ st_i.active.take h = st_j.active.take h := by
    intro h hh; induction h with
    | zero => simp
    | succ h ih =>
      obtain ⟨hh_sp, hsp_eq, hact_eq⟩ := ih (Nat.le_of_succ_le hh)
      have hhf : h < f := hh
      have hh_act_j : h < st_j.active.length := lt_trans hhf hf
      have hh_sp_j : h < st_j.subPast.length := lt_of_lt_of_le hhf hf_sp
      have hnext_jh := subroutineFinalState_nextActiveVertex_at hk t P B_sub hp_j
        (roundEdges k t P B_sub j) hh_act_j
      change nextActiveVertex? k (roundPast k t P B_sub j) (st_j.active.take h)
        ((st_j.subPast.take h).flatten.map Prod.snd) = some (st_j.active[h]'hh_act_j) at hnext_jh
      rw [nextActiveVertex?_eq_some_iff] at hnext_jh
      have hh_lt_sp_i : h < st_i.subPast.length := by
        by_contra hge
        have hlen_i : st_i.subPast.length = h := by omega
        have hlen_act_i : st_i.active.length = h := by rw [hnw_i.1] at hlen_i; exact hlen_i
        have hact_full : st_i.active = st_j.active.take h := by
          rw [← hact_eq, List.take_of_length_le (le_of_eq hlen_act_i)]
        have hsp_full : st_i.subPast = st_j.subPast.take h := by
          rw [← hsp_eq, List.take_of_length_le (le_of_eq hlen_i)]
        have hi_notin : i ∉ st_j.active.take h := fun hm ↦ by
          obtain ⟨m, hm_len, hm_eq⟩ := List.getElem_of_mem hm
          rw [List.length_take_of_le (Nat.le_of_lt hh_act_j)] at hm_len
          rw [List.getElem_take] at hm_eq
          have hmf : m = f :=
            (List.Nodup.getElem_inj_iff hact_j_nodup).mp (hm_eq.trans hact_f.symm)
          omega
        have hxi_ne : st_j.active[h]'hh_act_j ≠ i := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hact_j_nodup).mp (heq.trans hact_f.symm); omega
        have hxi_le : st_j.active[h]'hh_act_j ≤ i := by
          by_contra hlt_ix; replace hlt_ix := Nat.lt_of_not_le hlt_ix
          rcases hnext_jh.2.2.2 i hlt_ix with hm | hne
          · exact hi_notin hm
          · apply hne
            rw [vertexLabel_roundPast_of_lt k t P B_sub hij, hnw_i.2.2.1, hsp_full]
        have hx_lt_i : st_j.active[h]'hh_act_j < i := lt_of_le_of_ne hxi_le hxi_ne
        have hlbl_x : vertexLabel k (roundPast k t P B_sub i) (st_j.active[h]'hh_act_j) =
            st_i.cur.map Prod.snd := by
          rw [← vertexLabel_prefix k (roundPast_prefix_of_le k t P B_sub (Nat.le_of_lt hij))
              (by simp [hx_lt_i]),
            hnext_jh.2.2.1, ← hsp_full, hnw_i.2.2.1]
        have hnone := (nextActiveVertex?_eq_none_iff.mp hnw_i.2.1)
          (st_j.active[h]'hh_act_j) (by simp [hx_lt_i])
          (fun hm ↦ hnext_jh.2.1 (hact_full ▸ hm))
        exact hnone hlbl_x
      have hh_lt_act_i : h < st_i.active.length := by rw [← hnw_i.1]; exact hh_lt_sp_i
      have hnext_ih := subroutineFinalState_nextActiveVertex_at hk t P B_sub hp_i
        (roundEdges k t P B_sub i) hh_lt_act_i
      change nextActiveVertex? k (roundPast k t P B_sub i) (st_i.active.take h)
        ((st_i.subPast.take h).flatten.map Prod.snd) =
        some (st_i.active[h]'hh_lt_act_i) at hnext_ih
      rw [nextActiveVertex?_eq_some_iff] at hnext_ih
      have hy_lt_i : st_i.active[h]'hh_lt_act_i < i := by
        simpa using hnext_ih.1
      have hact_get_eq : st_i.active[h]'hh_lt_act_i = st_j.active[h]'hh_act_j := by
        have hxy_le : st_j.active[h]'hh_act_j ≤ st_i.active[h]'hh_lt_act_i := by
          by_contra hlt_yx; replace hlt_yx := Nat.lt_of_not_le hlt_yx
          rcases hnext_jh.2.2.2 _ hlt_yx with hm | hne
          · exact hnext_ih.2.1 (hact_eq ▸ hm)
          · apply hne
            rw [vertexLabel_prefix k (roundPast_prefix_of_le k t P B_sub (Nat.le_of_lt hij))
                (by simp [hy_lt_i]),
              hnext_ih.2.2.1, hsp_eq]
        have hx_lt_i : st_j.active[h]'hh_act_j < i := lt_of_le_of_lt hxy_le hy_lt_i
        have hyx_le : st_i.active[h]'hh_lt_act_i ≤ st_j.active[h]'hh_act_j := by
          by_contra hlt_xy; replace hlt_xy := Nat.lt_of_not_le hlt_xy
          rcases hnext_ih.2.2.2 _ hlt_xy with hm | hne
          · exact hnext_jh.2.1 (hact_eq ▸ hm)
          · apply hne
            rw [← vertexLabel_prefix k (roundPast_prefix_of_le k t P B_sub (Nat.le_of_lt hij))
                (by simp [hx_lt_i]),
              hnext_jh.2.2.1, hsp_eq]
        exact le_antisymm hyx_le hxy_le
      have hsp_get_eq : st_i.subPast[h]'hh_lt_sp_i = st_j.subPast[h]'hh_sp_j := by
        have htr_i := subroutineFinalState_subRoundTranscript hk t P B_sub hp_i
          (roundEdges k t P B_sub i) hh_lt_sp_i
        have htr_j := subroutineFinalState_subRoundTranscript hk t P B_sub hp_j
          (roundEdges k t P B_sub j) hh_sp_j
        change IsSubRoundTranscript (B_sub (st_i.subPast.take h))
          (st_i.subPast[h]'hh_lt_sp_i) at htr_i
        change IsSubRoundTranscript (B_sub (st_j.subPast.take h))
          (st_j.subPast[h]'hh_sp_j) at htr_j
        rw [← hsp_eq] at htr_j
        have hdec_i : st_i.subPast = st_i.subPast.take h ++
            (st_i.subPast[h]'hh_lt_sp_i :: st_i.subPast.drop (h + 1)) := by
          rw [List.getElem_cons_drop hh_lt_sp_i, List.take_append_drop]
        have hdec_j : st_j.subPast.take f = st_j.subPast.take h ++
            (st_j.subPast[h]'hh_sp_j :: (st_j.subPast.take f).drop (h + 1)) := by
          have hh_tf : h < (st_j.subPast.take f).length := by
            rw [List.length_take_of_le hf_sp]; exact hhf
          have h1 := List.take_append_drop h (st_j.subPast.take f)
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hhf)] at h1
          have h2 := List.getElem_cons_drop hh_tf
          rw [List.getElem_take] at h2
          rw [← h2] at h1; exact h1.symm
        have hcol_eq := hflat
        conv_lhs at hcol_eq =>
          rw [hdec_i, flatten_map_snd_append, flatten_map_snd_cons]
        conv_rhs at hcol_eq =>
          rw [hdec_j, flatten_map_snd_append, flatten_map_snd_cons, ← hsp_eq]
        exact (htr_i.eq_of_colors_append_eq htr_j (List.append_cancel_left hcol_eq)).1
      refine ⟨hh_lt_sp_i, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hh_lt_sp_i,
          List.take_succ_eq_append_getElem hh_sp_j, hsp_eq, hsp_get_eq]
      · rw [List.take_succ_eq_append_getElem hh_lt_act_i,
          List.take_succ_eq_append_getElem hh_act_j, hact_eq, hact_get_eq]
  obtain ⟨hf_sp_i, hsp_f_eq, hact_f_eq⟩ := hstep f le_rfl
  have hlen_sp_i : st_i.subPast.length = f := by
    by_contra hne
    have hlt_f : f < st_i.subPast.length := lt_of_le_of_ne hf_sp_i (Ne.symm hne)
    have hdec_i : st_i.subPast =
        st_i.subPast.take f ++ (st_i.subPast[f]'hlt_f :: st_i.subPast.drop (f + 1)) := by
      rw [List.getElem_cons_drop hlt_f, List.take_append_drop]
    have hcol_eq := hflat
    conv_lhs at hcol_eq =>
      rw [hdec_i, flatten_map_snd_append, flatten_map_snd_cons, hsp_f_eq]
    conv_rhs at hcol_eq =>
      rw [← List.append_nil ((st_j.subPast.take f).flatten.map Prod.snd)]
    have hnil : (st_i.subPast[f]'hlt_f).map Prod.snd = [] :=
      (List.append_eq_nil_iff.mp (List.append_cancel_left hcol_eq)).1
    have htr := subroutineFinalState_subRoundTranscript hk t P B_sub hp_i
      (roundEdges k t P B_sub i) hlt_f
    have hne_stop : B_sub (st_i.subPast.take f) ≠ .stop :=
      (Finset.isLegalVertexOnlineStrategy_iff.mp hB) _
        (by rw [List.length_take_of_le hf_sp_i]; omega)
    exact (htr.nonempty_of_ne_stop hne_stop) (List.map_eq_nil_iff.mp hnil)
  have hlen_act_i : st_i.active.length = f := by rw [← hnw_i.1, hlen_sp_i]
  refine ⟨f, hf, hf_sp, hfk1, hact_f, ?_, ?_⟩
  · rw [← List.take_of_length_le (le_of_eq hlen_sp_i), hsp_f_eq]
  · rw [← List.take_of_length_le (le_of_eq hlen_act_i), hact_f_eq]

/-- Active-set downward closure: for `k - 1 ≤ i < j` with `i ∈ (roundState ... j).active`,
`(roundState ... i).active.toFinset = (roundState ... j).active.toFinset.filter (· < i)`. -/
theorem mainLemma_active_eq_filter {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {i j : ℕ}
    (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hi_ge : k - 1 ≤ i)
    (hij : i < j) (hi_act : i ∈ (roundState k t P B_sub j).active) :
    (roundState k t P B_sub i).active.toFinset =
      (roundState k t P B_sub j).active.toFinset.filter (· < i) := by
  obtain ⟨f, hf, hf_sp, _, hact_f, _, hact_eq⟩ :=
    mainLemma_subPast_active_eq hk t P hB hprev hi_ge hij hi_act
  set st_j := roundState k t P B_sub j
  set st_i := roundState k t P B_sub i
  have hact_j_nodup : st_j.active.Nodup := subroutineFinalState_active_nodup k t P B_sub _ _
  ext x; simp only [List.mem_toFinset, Finset.mem_filter]
  refine ⟨fun hx ↦ ?_, fun ⟨hx_j, hx_lt⟩ ↦ ?_⟩
  · have hx_take : x ∈ st_j.active.take f := hact_eq ▸ hx
    have hx_lt_i : x < i := by
      have h := subroutineFinalState_active_lt k t P B_sub
        (roundPast k t P B_sub i) (roundEdges k t P B_sub i) x hx
      rwa [roundPast_length] at h
    exact ⟨List.mem_of_mem_take hx_take, hx_lt_i⟩
  · obtain ⟨m, hm, hact_m⟩ := List.getElem_of_mem hx_j
    rcases lt_trichotomy m f with hmf | rfl | hfm
    · rw [hact_eq, ← hact_m, ← List.getElem_take (xs := st_j.active) (j := f) (i := m)
        (h := by rw [List.length_take_of_le (Nat.le_of_lt hf)]; exact hmf)]
      exact List.getElem_mem _
    · rw [hact_f] at hact_m; omega
    · exfalso
      have hm_sp : m ≤ st_j.subPast.length := by
        have hwon_le := (subroutineFinalState_subPast_length_le k t P B_sub
          (roundPast k t P B_sub j) (roundEdges k t P B_sub j)).2
        have hle := (subroutineFinalState_subPast_length_le k t P B_sub
          (roundPast k t P B_sub j) (roundEdges k t P B_sub j)).1
        cases hwon : st_j.won
        · have hn := subroutineFinalState_of_not_won hk t P B_sub (by simp; omega)
            (roundEdges k t P B_sub j) hwon
          change st_j.subPast.length = st_j.active.length ∧ _ at hn; omega
        · have hw := hwon_le hwon
          change st_j.active.length = st_j.subPast.length + 1 at hw; omega
      have hf_lt_sp : f < st_j.subPast.length := lt_of_lt_of_le hfm hm_sp
      have hk_x : k - 1 ≤ x := by
        have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp; omega
        have hnext_m := subroutineFinalState_nextActiveVertex_at hk t P B_sub hp_j
          (roundEdges k t P B_sub j) hm
        change nextActiveVertex? k (roundPast k t P B_sub j) (st_j.active.take m)
          ((st_j.subPast.take m).flatten.map Prod.snd) = some (st_j.active[m]'hm) at hnext_m
        rw [hact_m, nextActiveVertex?_eq_some_iff] at hnext_m
        by_contra hlt_x; replace hlt_x := Nat.lt_of_not_le hlt_x
        have hlbl := hnext_m.2.2.1
        rw [vertexLabel_of_lt _ hlt_x] at hlbl
        have hfk1 : k - 1 ≤ f := by
          have := (mainLemma_subPast_active_eq hk t P hB hprev hi_ge hij hi_act).choose_spec
          by_contra hlt_f; replace hlt_f := Nat.lt_of_not_le hlt_f
          have hrng := (subroutineFinalState_range_prefix hk t P B_sub hp_j
            (roundEdges k t P B_sub j)).1
          have h1 : (List.range (k - 1))[f]'(by simp [hlt_f]) = st_j.active[f]'hf :=
            List.IsPrefix.getElem hrng (by simp [hlt_f])
          rw [List.getElem_range, hact_f] at h1; omega
        have htr_f := subroutineFinalState_subRoundTranscript hk t P B_sub hp_j
          (roundEdges k t P B_sub j) hf_lt_sp
        have hne_stop : B_sub (st_j.subPast.take f) ≠ .stop :=
          (Finset.isLegalVertexOnlineStrategy_iff.mp hB) _
            (by rw [List.length_take_of_le (Nat.le_of_lt hf_lt_sp)]; omega)
        have hne_f := htr_f.nonempty_of_ne_stop hne_stop
        have hmem_f : st_j.subPast[f]'hf_lt_sp ∈ st_j.subPast.take m := by
          rw [← List.getElem_take (xs := st_j.subPast) (j := m) (i := f)
            (h := by rw [List.length_take_of_le hm_sp]; exact hfm)]
          exact List.getElem_mem _
        obtain ⟨a, l', ha⟩ := List.exists_cons_of_ne_nil hne_f
        have hmem_fl : a.2 ∈ (st_j.subPast.take m).flatten.map Prod.snd :=
          List.mem_map.mpr ⟨a, List.mem_flatten.mpr ⟨_, hmem_f, ha ▸ List.mem_cons_self ..⟩, rfl⟩
        rw [← hlbl] at hmem_fl; simp at hmem_fl
      obtain ⟨m', hm', _, _, hact_m', _, hact_eq_x⟩ :=
        mainLemma_subPast_active_eq hk t P hB hprev hk_x (lt_trans hx_lt hij) hx_j
      have hm'_eq : m' = m :=
        (List.Nodup.getElem_inj_iff hact_j_nodup).mp (hact_m'.trans hact_m.symm)
      subst hm'_eq
      have hi_mem_x : i ∈ (roundState k t P B_sub x).active := by
        rw [hact_eq_x, ← hact_f, ← List.getElem_take (xs := st_j.active) (j := m') (i := f)
          (h := by rw [List.length_take_of_le (Nat.le_of_lt hm')]; exact hfm)]
        exact List.getElem_mem _
      have hi_lt_x := subroutineFinalState_active_lt k t P B_sub
        (roundPast k t P B_sub x) (roundEdges k t P B_sub x) i hi_mem_x
      rw [roundPast_length] at hi_lt_x; omega

private lemma exists_liftActiveSubset_of_subset_toFinset (active : List ℕ) (hact : active.Nodup)
    {e : Finset ℕ} (he : e ⊆ active.toFinset) :
    ∃ (e_sub : Finset ℕ) (he_sub : e_sub ⊆ Finset.range active.length),
      e_sub.card = e.card ∧ liftActiveSubset active hact e_sub he_sub = e := by
  have hfull : liftActiveSubset active hact (Finset.range active.length) Finset.Subset.rfl =
      active.toFinset := by
    ext v; simp only [mem_liftActiveSubset, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun ⟨idx, hidx, _, hv⟩ ↦ hv ▸ List.getElem_mem hidx,
      fun hv ↦ let ⟨idx, hidx, hv'⟩ := List.getElem_of_mem hv; ⟨idx, hidx, hidx, hv'⟩⟩
  rw [← hfull] at he
  obtain ⟨e_sub, he_sub, hcard, heq⟩ :=
    exists_liftActiveSubset_eq_of_subset hact Finset.Subset.rfl he
  exact ⟨e_sub, he_sub, hcard, heq⟩

/-- Edge-color transfer between active rounds: for `k - 1 ≤ i < j` with
`i ∈ (roundState ... j).active`, `e ⊆ (roundState ... i).active.toFinset` of cardinality
`k - 1`, and color `c`, `(insert i e, c) ∈ (roundState ... i).edges` if and only if
`(insert j e, c) ∈ (roundState ... j).edges`. -/
theorem mainLemma_edge_iff {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {i j : ℕ}
    (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hi_ge : k - 1 ≤ i)
    (hij : i < j) (hi_act : i ∈ (roundState k t P B_sub j).active)
    {e : Finset ℕ} (he : e ⊆ (roundState k t P B_sub i).active.toFinset)
    (he_card : e.card = k - 1) (c : κ) :
    (insert i e, c) ∈ (roundState k t P B_sub i).edges ↔
      (insert j e, c) ∈ (roundState k t P B_sub j).edges := by
  obtain ⟨f, hf, hf_sp, _, _, hsp_eq, hact_eq⟩ :=
    mainLemma_subPast_active_eq hk t P hB hprev hi_ge hij hi_act
  simp only [roundState_def] at hf hf_sp hsp_eq hact_eq he ⊢
  set st_j := subroutineFinalState k t P B_sub
    (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
  set st_i := subroutineFinalState k t P B_sub
    (roundPast k t P B_sub i) (roundEdges k t P B_sub i)
  have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp; omega
  have hp_i : k - 1 ≤ (roundPast k t P B_sub i).length := by simp [hi_ge]
  have hact_i_nd := subroutineFinalState_active_nodup k t P B_sub
    (roundPast k t P B_sub i) (roundEdges k t P B_sub i)
  have hact_j_nd := subroutineFinalState_active_nodup k t P B_sub
    (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
  obtain ⟨e_sub, he_sub, _, he_lift⟩ :=
    exists_liftActiveSubset_of_subset_toFinset st_i.active hact_i_nd he
  have hlen_act_i : st_i.active.length = f := by
    rw [hact_eq, List.length_take_of_le (Nat.le_of_lt hf)]
  have he_sub_f : e_sub ⊆ Finset.range f := hlen_act_i ▸ he_sub
  have he_sub_j : e_sub ⊆ Finset.range st_j.active.length :=
    he_sub_f.trans (Finset.range_mono (Nat.le_of_lt hf))
  have he_lift_j : liftActiveSubset st_j.active hact_j_nd e_sub he_sub_j = e := by
    rw [← he_lift]; ext v; simp only [mem_liftActiveSubset]
    constructor
    · rintro ⟨idx, _, hidx_e, rfl⟩
      have hidx_f : idx < f := Finset.mem_range.mp (he_sub_f hidx_e)
      have hidx_i : idx < st_i.active.length := hlen_act_i.symm ▸ hidx_f
      refine ⟨idx, hidx_i, hidx_e, ?_⟩
      rw [list_getElem_of_eq hact_eq hidx_i, List.getElem_take]
    · rintro ⟨idx, hidx_i, hidx_e, rfl⟩
      have hidx_f : idx < f := hlen_act_i ▸ hidx_i
      have hidx_j : idx < st_j.active.length := lt_trans hidx_f hf
      refine ⟨idx, hidx_j, hidx_e, ?_⟩
      rw [list_getElem_of_eq hact_eq hidx_i, List.getElem_take]
  have hnwon_i : st_i.won = false := by simpa [roundState_def] using hprev i hij
  have hnw_i := subroutineFinalState_of_not_won hk t P B_sub hp_i (roundEdges k t P B_sub i)
    hnwon_i
  have hse_props_j := subroutineFinalState_subEdges_props hk t P B_sub hp_j
    (roundEdges k t P B_sub j)
  have hse_iff : (e_sub, c) ∈ st_i.subEdges ↔ (e_sub, c) ∈ st_j.subEdges := by
    have h1 : st_i.subEdges = subPastToSubEdges (st_j.subPast.take f) := by
      rw [hnw_i.2.2.2, hsp_eq]
    rw [h1]
    exact (hse_props_j.2.2.1 f hf_sp e_sub he_sub_f c).symm
  have hcorr_i := subroutineFinalState_edges_correspondence hk t P B_sub hp_i
    (roundEdges k t P B_sub i)
  have hcorr_j := subroutineFinalState_edges_correspondence hk t P B_sub hp_j
    (roundEdges k t P B_sub j)
  have hi_not_e : i ∉ e := fun hm ↦ by
    have hlt := subroutineFinalState_active_lt k t P B_sub
      (roundPast k t P B_sub i) (roundEdges k t P B_sub i) i (List.mem_toFinset.mp (he hm))
    rw [roundPast_length] at hlt; exact Nat.lt_irrefl i hlt
  have hj_not_e : j ∉ e := fun hm ↦ by
    have hlt := subroutineFinalState_active_lt k t P B_sub
      (roundPast k t P B_sub i) (roundEdges k t P B_sub i) j (List.mem_toFinset.mp (he hm))
    rw [roundPast_length] at hlt; omega
  constructor
  · intro hm_i
    rcases hcorr_i.2.1 (insert i e) c hm_i with hm0 | ⟨e_sub', he_sub', hm_se', heq⟩
    · exfalso
      have hsub := roundEdges_subset_range k t P B_sub i _ hm0 (Finset.mem_insert_self i e)
      exact Nat.lt_irrefl i (Finset.mem_range.mp hsub)
    · have hi_not_lift : i ∉ liftActiveSubset st_i.active hact_i_nd e_sub' he_sub' := fun hm ↦ by
        have hlt := subroutineFinalState_active_lt k t P B_sub (roundPast k t P B_sub i)
          (roundEdges k t P B_sub i) i
          (List.mem_toFinset.mp (liftActiveSubset_subset_toFinset _ _ _ _ hm))
        rw [roundPast_length] at hlt; exact Nat.lt_irrefl i hlt
      have her := congrArg (fun s ↦ s.erase i) heq
      rw [roundPast_length] at her
      change (insert i e).erase i =
        (insert i (liftActiveSubset st_i.active hact_i_nd e_sub' he_sub')).erase i at her
      rw [Finset.erase_insert hi_not_e, Finset.erase_insert hi_not_lift, ← he_lift] at her
      have he_eq := liftActiveSubset_injective hact_i_nd her
      subst he_eq
      have hm_j := hse_iff.mp hm_se'
      have hed := hcorr_j.1 e_sub he_sub_j c hm_j
      rwa [roundPast_length, he_lift_j] at hed
  · intro hm_j
    rcases hcorr_j.2.1 (insert j e) c hm_j with hm0 | ⟨e_sub', he_sub', hm_se', heq⟩
    · exfalso
      have hsub := roundEdges_subset_range k t P B_sub j _ hm0 (Finset.mem_insert_self j e)
      exact Nat.lt_irrefl j (Finset.mem_range.mp hsub)
    · have hj_not_lift : j ∉ liftActiveSubset st_j.active hact_j_nd e_sub' he_sub' := fun hm ↦ by
        have hlt := subroutineFinalState_active_lt k t P B_sub (roundPast k t P B_sub j)
          (roundEdges k t P B_sub j) j
          (List.mem_toFinset.mp (liftActiveSubset_subset_toFinset _ _ _ _ hm))
        rw [roundPast_length] at hlt; exact Nat.lt_irrefl j hlt
      have her := congrArg (fun s ↦ s.erase j) heq
      rw [roundPast_length] at her
      change (insert j e).erase j =
        (insert j (liftActiveSubset st_j.active hact_j_nd e_sub' he_sub')).erase j at her
      rw [Finset.erase_insert hj_not_e, Finset.erase_insert hj_not_lift, ← he_lift_j] at her
      have he_eq := liftActiveSubset_injective hact_j_nd her
      subst he_eq
      have hm_i := hse_iff.mpr hm_se'
      have hed := hcorr_i.1 e_sub he_sub c hm_i
      rwa [roundPast_length, he_lift] at hed

/-- Edge-color transfer in `roundEdges` form: equivalence of `(insert i e, c)` in
`roundEdges ... (i + 1)` and `(insert j e, c)` in `roundEdges ... (j + 1)`. -/
theorem mainLemma_edge_roundEdges_iff {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {i j : ℕ}
    (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hi_ge : k - 1 ≤ i)
    (hij : i < j) (hi_act : i ∈ (roundState k t P B_sub j).active)
    {e : Finset ℕ} (he : e ⊆ (roundState k t P B_sub i).active.toFinset)
    (he_card : e.card = k - 1) (c : κ) :
    (insert i e, c) ∈ roundEdges k t P B_sub (i + 1) ↔
      (insert j e, c) ∈ roundEdges k t P B_sub (j + 1) := by
  rw [roundEdges_succ, roundEdges_succ]
  exact mainLemma_edge_iff hk t P hB hprev hi_ge hij hi_act he he_card c

/-! ### 3. Claim 5 -/

/-- Prefix clique lifting: no non-winning prefix `pfx` of `(roundState ... j).subEdges` can
contain a monochromatic `(k - 1)`-clique for `fun c ↦ t c - 1` on `active.length` vertices. -/
theorem hasMonoClique_of_subEdges_prefix {k : ℕ} (hk : 2 ≤ k) {κ : Type*} {t : κ → ℕ}
    (ht : ∀ c, k < t c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {j : ℕ}
    (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hj : k - 1 ≤ j)
    {pfx : List (Finset ℕ × κ)} (hpfx : pfx <+: (roundState k t P B_sub j).subEdges)
    (hcond : (roundState k t P B_sub j).won = false ∨ pfx ≠ (roundState k t P B_sub j).subEdges) :
    ¬ Finset.HasMonoClique (k - 1) (fun c ↦ t c - 1)
      (roundState k t P B_sub j).active.length pfx := by
  intro hm
  rw [roundState_def] at hpfx hcond hm
  obtain ⟨c, U_idx, hU_sub, hU_card, hU_edges⟩ := Finset.hasMonoClique_iff.mp hm
  set st_j := subroutineFinalState k t P B_sub
    (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
  have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp [hj]
  have hno_init : ¬ Finset.HasMonoClique k t ((roundPast k t P B_sub j).length + 1)
      (roundEdges k t P B_sub j) := by
    rw [roundPast_length]
    exact roundEdges_not_hasMonoClique hk (fun c' ↦ Nat.le_of_lt (ht c')) P B_sub j hprev
  obtain ⟨edges_q, h_init_q, _, hno_q, hq_mem⟩ :=
    (subroutineFinalState_edges_correspondence hk t P B_sub hp_j
      (roundEdges k t P B_sub j)).2.2 hno_init pfx hpfx hcond
  have hact_j_nd := subroutineFinalState_active_nodup k t P B_sub
    (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
  let U := liftActiveSubset st_j.active hact_j_nd U_idx hU_sub
  have hU_act : U ⊆ st_j.active.toFinset := liftActiveSubset_subset_toFinset _ _ _ _
  have hU_rng : U ⊆ Finset.range j := liftActiveSubset_subset_range fun x hx ↦ by
    have hlt := subroutineFinalState_active_lt k t P B_sub
      (roundPast k t P B_sub j) (roundEdges k t P B_sub j) x hx
    rwa [roundPast_length] at hlt
  have hj_not_U : j ∉ U := fun hm ↦ Nat.lt_irrefl j (Finset.mem_range.mp (hU_rng hm))
  let S := insert j U
  have hS_rng : S ⊆ Finset.range (j + 1) := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), hU_rng.trans (Finset.range_mono (Nat.le_succ j))⟩
  have hS_card : S.card = t c := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hj_not_U]
    dsimp only [U]
    rw [card_liftActiveSubset, hU_card]
    have hc := ht c; omega
  apply hno_q; rw [roundPast_length]
  refine Finset.hasMonoClique_iff.mpr ⟨c, S, hS_rng, hS_card, fun E hE_card hE_sub ↦ ?_⟩
  by_cases hjE : j ∈ E
  · let e := E.erase j
    have he_U : e ⊆ U := fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxj, hxE⟩
      exact (Finset.mem_insert.mp (hE_sub hxE)).resolve_left hxj
    have he_card : e.card = k - 1 := by
      rw [Finset.card_erase_of_mem hjE, hE_card]
    obtain ⟨e_sub, he_sub_U, he_sub_card, he_lift⟩ :=
      exists_liftActiveSubset_eq_of_subset hact_j_nd hU_sub he_U
    have hm_pfx : (e_sub, c) ∈ pfx := hU_edges e_sub (he_sub_card.trans he_card) he_sub_U
    have hm_q := hq_mem e_sub (he_sub_U.trans hU_sub) c hm_pfx
    rw [roundPast_length, he_lift, Finset.insert_erase hjE] at hm_q
    exact hm_q
  · have hE_U : E ⊆ U := fun x hxE ↦
      (Finset.mem_insert.mp (hE_sub hxE)).resolve_left (fun hxj ↦ hjE (hxj ▸ hxE))
    have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
    let i := E.max' hE_ne
    have hi_E : i ∈ E := Finset.max'_mem E hE_ne
    have hi_U : i ∈ U := hE_U hi_E
    have hi_act : i ∈ (roundState k t P B_sub j).active := by
      rw [roundState_def]; exact List.mem_toFinset.mp (hU_act hi_U)
    have hij : i < j := Finset.mem_range.mp (hU_rng hi_U)
    have hE_rng_i : E ⊆ Finset.range (i + 1) := fun x hx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' E x hx))
    have hi_ge : k - 1 ≤ i := by
      have hle := (Finset.card_le_card hE_rng_i).trans_eq (Finset.card_range (i + 1))
      omega
    let e := E.erase i
    have he_card : e.card = k - 1 := by rw [Finset.card_erase_of_mem hi_E, hE_card]
    have he_U : e ⊆ U := (Finset.erase_subset i E).trans hE_U
    have he_act_i : e ⊆ (roundState k t P B_sub i).active.toFinset := by
      rw [mainLemma_active_eq_filter hk t P hB hprev hi_ge hij hi_act]
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxi, hxE⟩
      exact Finset.mem_filter.mpr ⟨hU_act (hE_U hxE),
        lt_of_le_of_ne (Finset.le_max' E x hxE) hxi⟩
    obtain ⟨e_sub, he_sub_U, he_sub_card, he_lift⟩ :=
      exists_liftActiveSubset_eq_of_subset hact_j_nd hU_sub he_U
    have hm_pfx : (e_sub, c) ∈ pfx := hU_edges e_sub (he_sub_card.trans he_card) he_sub_U
    have hm_se : (e_sub, c) ∈ st_j.subEdges := hpfx.subset hm_pfx
    have hm_j : (insert j e, c) ∈ st_j.edges := by
      have h := (subroutineFinalState_edges_correspondence hk t P B_sub hp_j
        (roundEdges k t P B_sub j)).1 e_sub (he_sub_U.trans hU_sub) c hm_se
      rwa [roundPast_length, he_lift] at h
    have hm_i : (E, c) ∈ (roundState k t P B_sub i).edges := by
      rw [← Finset.insert_erase hi_E]
      exact (mainLemma_edge_iff hk t P hB hprev hi_ge hij hi_act he_act_i he_card c).mpr
        (by rw [roundState_def]; exact hm_j)
    rw [← roundEdges_succ] at hm_i
    exact h_init_q.subset ((roundEdges_prefix_of_le k t P B_sub hij).subset hm_i)

/-- Strict `< m` query bound on non-winning rounds: when `B_sub` wins `(k - 1)`-uniform
cliques of size `t c - 1` within `m` edges, any completed non-winning round `j ≥ k - 1` uses
strictly fewer than `m` edges. -/
theorem roundState_cur_length_lt_of_not_won {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*} [Nonempty κ]
    {t : κ → ℕ} (ht : ∀ c, k < t c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m)
    {j : ℕ} (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hj : k - 1 ≤ j)
    (hnwon : (roundState k t P B_sub j).won = false) :
    (roundState k t P B_sub j).cur.length < m := by
  have ht' : ∀ c, k - 1 ≤ t c - 1 := fun c ↦ by have := ht c; omega
  have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp [hj]
  have hno_sub := hasMonoClique_of_subEdges_prefix hk ht P hWin.1 hprev hj List.prefix_rfl
    (Or.inl hnwon)
  exact subroutineFinalState_cur_length_lt_of_not_won hk ht' P hWin hp_j
    (roundEdges k t P B_sub j) hnwon hno_sub

/-- Upper bound `≤ m` on an early-winning round: when `B_sub` wins `(k - 1)`-uniform cliques of
size `t c - 1` within `m` edges, a winning round `j ≥ k - 1` uses at most `m` edges. -/
theorem roundState_cur_length_le_of_won {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*} [Nonempty κ]
    {t : κ → ℕ} (ht : ∀ c, k < t c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m)
    {j : ℕ} (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hj : k - 1 ≤ j)
    (hwon : (roundState k t P B_sub j).won = true) :
    (roundState k t P B_sub j).cur.length ≤ m := by
  have ht' : ∀ c, k - 1 ≤ t c - 1 := fun c ↦ by have := ht c; omega
  have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp [hj]
  have hno_strict : ∀ pfx, pfx <+: (roundState k t P B_sub j).subEdges →
      pfx ≠ (roundState k t P B_sub j).subEdges →
      ¬ Finset.HasMonoClique (k - 1) (fun c ↦ t c - 1)
        (roundState k t P B_sub j).active.length pfx :=
    fun pfx hpfx hne ↦ hasMonoClique_of_subEdges_prefix hk ht P hWin.1 hprev hj hpfx (Or.inr hne)
  exact subroutineFinalState_cur_length_le_of_won hk ht' P hWin hp_j
    (roundEdges k t P B_sub j) hwon hno_strict

/-- Endgame clique-lifting trigger: if round `j ≥ k - 1` reaches at least `m` queries after
non-winning prior rounds, then round `j` wins and produces a monochromatic `k`-clique. -/
theorem endgame_of_cur_length_ge {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*} [Nonempty κ]
    {t : κ → ℕ} (ht : ∀ c, k < t c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m)
    {j : ℕ} (hprev : ∀ r < j, (roundState k t P B_sub r).won = false) (hj : k - 1 ≤ j)
    (hm : m ≤ (roundState k t P B_sub j).cur.length) :
    (roundState k t P B_sub j).won = true ∧
      Finset.HasMonoClique k t (j + 1) (roundState k t P B_sub j).edges := by
  have hwon : (roundState k t P B_sub j).won = true := by
    cases hw : (roundState k t P B_sub j).won
    · exfalso
      have hlt := roundState_cur_length_lt_of_not_won hk ht P hWin hprev hj hw
      omega
    · rfl
  have hplay := playVertexOnlineRound_subroutineStrategy k t P B_sub
    (roundPast k t P B_sub j) (roundEdges k t P B_sub j)
  dsimp only at hplay; rw [← roundState_def] at hplay
  have hmono := playVertexOnlineRound_won_hasMonoClique k (roundPast k t P B_sub j).length t P
    (subroutineStrategy k B_sub (roundPast k t P B_sub j)) (roundEdges k t P B_sub j) []
    (by rw [hplay]; exact hwon)
  rw [hplay, roundPast_length] at hmono
  exact ⟨hwon, hmono⟩

/-! ### 4. Claim 6 -/

private lemma roundState_cur_colors_ne_of_lt {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {i j n : ℕ}
    (hprev : ∀ r < n, (roundState k t P B_sub r).won = false)
    (hi_ge : k - 2 ≤ i) (hij : i < j) (hjn : j < n) :
    (roundState k t P B_sub i).cur.map Prod.snd ≠
      (roundState k t P B_sub j).cur.map Prod.snd := by
  intro heq
  set st_i := roundState k t P B_sub i
  set st_j := roundState k t P B_sub j
  have hj_ge : k - 1 ≤ j := by omega
  have hp_j : k - 1 ≤ (roundPast k t P B_sub j).length := by simp [hj_ge]
  have hnw_j := subroutineFinalState_of_not_won hk t P B_sub hp_j (roundEdges k t P B_sub j)
    (hprev j hjn)
  change st_j.subPast.length = st_j.active.length ∧
    nextActiveVertex? k (roundPast k t P B_sub j) st_j.active (st_j.cur.map Prod.snd) = none ∧
    st_j.cur.map Prod.snd = st_j.subPast.flatten.map Prod.snd ∧ _ at hnw_j
  by_cases hi_lt : i < k - 1
  · have hst_i : roundState k t P B_sub i =
        { active := [], subPast := [], subEdges := [], cur := [],
          edges := roundEdges k t P B_sub i, won := false } := by
      rw [roundState_def]
      exact subroutineFinalState_of_lt_pred t P B_sub (by simpa using hi_lt) _
    have heq_nil : st_j.cur.map Prod.snd = [] := by
      rw [← heq]; change (roundState k t P B_sub i).cur.map Prod.snd = _; rw [hst_i]; simp
    have hsp_len : k - 1 ≤ st_j.subPast.length := by
      have hrng := (subroutineFinalState_range_prefix hk t P B_sub hp_j
        (roundEdges k t P B_sub j)).1.length_le
      rw [List.length_range] at hrng
      change k - 1 ≤ st_j.active.length at hrng
      omega
    have hk2_lt : k - 2 < st_j.subPast.length := by omega
    have htr := subroutineFinalState_subRoundTranscript hk t P B_sub hp_j
      (roundEdges k t P B_sub j) hk2_lt
    have hne_stop : B_sub (st_j.subPast.take (k - 2)) ≠ .stop :=
      (Finset.isLegalVertexOnlineStrategy_iff.mp hB) _
        (by rw [List.length_take_of_le (Nat.le_of_lt hk2_lt)]; omega)
    have hne := htr.nonempty_of_ne_stop hne_stop
    have hmem_sp : st_j.subPast[k - 2]'hk2_lt ∈ st_j.subPast := List.getElem_mem _
    obtain ⟨a, l', ha⟩ := List.exists_cons_of_ne_nil hne
    have ha_fl : a.2 ∈ st_j.cur.map Prod.snd := by
      rw [hnw_j.2.2.1]
      exact List.mem_map.mpr
        ⟨a, List.mem_flatten.mpr ⟨_, hmem_sp, ha ▸ List.mem_cons_self ..⟩, rfl⟩
    rw [heq_nil] at ha_fl; simp at ha_fl
  · have hi_ge1 : k - 1 ≤ i := Nat.le_of_not_lt hi_lt
    have hp_i : k - 1 ≤ (roundPast k t P B_sub i).length := by simp [hi_ge1]
    have hnw_i := subroutineFinalState_of_not_won hk t P B_sub hp_i (roundEdges k t P B_sub i)
      (hprev i (lt_trans hij hjn))
    change st_i.subPast.length = st_i.active.length ∧ _ ∧
      st_i.cur.map Prod.snd = st_i.subPast.flatten.map Prod.snd ∧ _ at hnw_i
    have hi_act : i ∈ st_j.active := by
      by_contra hi_not
      have hnone := (nextActiveVertex?_eq_none_iff.mp hnw_j.2.1) i (by simp [hij]) hi_not
      apply hnone
      rw [vertexLabel_roundPast_of_lt k t P B_sub hij]
      exact heq
    have hprev_j : ∀ r < j, (roundState k t P B_sub r).won = false :=
      fun r hr ↦ hprev r (lt_trans hr hjn)
    obtain ⟨f, hf, hf_sp, hfk1, _, hsp_eq, _⟩ :=
      mainLemma_subPast_active_eq hk t P hB hprev_j hi_ge1 hij hi_act
    change f < st_j.active.length at hf
    change st_i.subPast = st_j.subPast.take f at hsp_eq
    have hf_lt_sp : f < st_j.subPast.length := hnw_j.1 ▸ hf
    have hdec_j : st_j.subPast = st_j.subPast.take f ++
        (st_j.subPast[f]'hf_lt_sp :: st_j.subPast.drop (f + 1)) := by
      rw [List.getElem_cons_drop hf_lt_sp, List.take_append_drop]
    have hlen_eq := congrArg List.length heq
    rw [hnw_i.2.2.1, hnw_j.2.2.1, hsp_eq] at hlen_eq
    conv_rhs at hlen_eq => rw [hdec_j, flatten_map_snd_append, flatten_map_snd_cons]
    simp only [List.length_append, List.length_map] at hlen_eq
    have htr := subroutineFinalState_subRoundTranscript hk t P B_sub hp_j
      (roundEdges k t P B_sub j) hf_lt_sp
    have hne_stop : B_sub (st_j.subPast.take f) ≠ .stop :=
      (Finset.isLegalVertexOnlineStrategy_iff.mp hB) _
        (by rw [List.length_take_of_le (Nat.le_of_lt hf_lt_sp)]; omega)
    have hne := htr.nonempty_of_ne_stop hne_stop
    have hpos : 0 < (st_j.subPast[f]'hf_lt_sp).length := List.length_pos_of_ne_nil hne
    omega

/-- Injectivity on round color words: for `k - 2 ≤ i, j < n` prior to winning, equality of
the round color sequences implies `i = j`. -/
theorem roundState_cur_colors_injOn {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {n : ℕ}
    (hprev : ∀ r < n, (roundState k t P B_sub r).won = false) {i j : ℕ}
    (hi_ge : k - 2 ≤ i) (hj_ge : k - 2 ≤ j) (hin : i < n) (hjn : j < n)
    (heq : (roundState k t P B_sub i).cur.map Prod.snd =
      (roundState k t P B_sub j).cur.map Prod.snd) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (roundState_cur_colors_ne_of_lt hk t P hB hprev hi_ge hij hjn)
  · rfl
  · exact absurd heq.symm (roundState_cur_colors_ne_of_lt hk t P hB hprev hj_ge hji hin)

/-- Vertex-label injectivity: `vertexLabel k (roundPast ... n)` is injective on
`Finset.Ico (k - 2) n` whenever no round `< n` has won. -/
theorem vertexLabel_injOn_roundPast {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) {n : ℕ}
    (hprev : ∀ r < n, (roundState k t P B_sub r).won = false) :
    Set.InjOn (vertexLabel k (roundPast k t P B_sub n)) (Finset.Ico (k - 2) n : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
  rw [vertexLabel_roundPast_of_lt k t P B_sub hi.2,
    vertexLabel_roundPast_of_lt k t P B_sub hj.2] at heq
  exact roundState_cur_colors_injOn hk t P hB hprev hi.1 hj.1 hi.2 hj.2 heq

/-- Codomain length bound on `roundState`: every round `i < n` prior to winning satisfies
`(roundState ... i).cur.length ≤ m - 1`. -/
theorem roundState_cur_length_le_sub_one_of_not_won {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*}
    [Nonempty κ] {t : κ → ℕ} (ht : ∀ c, k < t c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m)
    {n : ℕ} (hprev : ∀ r < n, (roundState k t P B_sub r).won = false) {i : ℕ} (hin : i < n) :
    (roundState k t P B_sub i).cur.length ≤ m - 1 := by
  by_cases hi : i < k - 1
  · have hst : roundState k t P B_sub i =
        { active := [], subPast := [], subEdges := [], cur := [],
          edges := roundEdges k t P B_sub i, won := false } := by
      rw [roundState_def]
      exact subroutineFinalState_of_lt_pred t P B_sub (by simpa using hi) _
    rw [hst]; simp
  · have hge : k - 1 ≤ i := Nat.le_of_not_lt hi
    have hlt := roundState_cur_length_lt_of_not_won hk ht P hWin
      (fun r hr ↦ hprev r (lt_trans hr hin)) hge (hprev i hin)
    omega

/-- Codomain length bound on `vertexLabel`: every vertex `i < n` prior to winning satisfies
`(vertexLabel k (roundPast ... n) i).length ≤ m - 1`. -/
theorem vertexLabel_roundPast_length_le_sub_one {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*}
    [Nonempty κ] {t : κ → ℕ} (ht : ∀ c, k < t c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m)
    {n : ℕ} (hprev : ∀ r < n, (roundState k t P B_sub r).won = false) {i : ℕ} (hin : i < n) :
    (vertexLabel k (roundPast k t P B_sub n) i).length ≤ m - 1 := by
  rw [vertexLabel_roundPast_of_lt k t P B_sub hin, List.length_map]
  exact roundState_cur_length_le_sub_one_of_not_won hk ht P hWin hprev hin

end Papers.arxiv_2605_16607
