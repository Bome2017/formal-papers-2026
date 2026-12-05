module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, "Metric Dimensions of March
   Madness Brackets", arXiv:2602.06950, https://arxiv.org/abs/2602.06950. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06950.ResolvingUpperBounds

/-!
# Tight Resolving Numbers (Lemma 7.1, Theorem 9) and Quarter Bound (Corollary 7.2)

Formalization of the Appendix results from Sam Spiro, *Metric Dimensions of March Madness
Brackets* (`arXiv:2602.06950`): Lemma 7.1, Theorem 9
(`\label{appendix resolving}` sound lower bound, repaired `q_min` upper bound, and tightness),
Corollary 7.2, and the 3-player `N = 4, res = 2` tightness
remark.

## Main declarations

- **Lemma 7.1 & Theorem 9**:
  `resolvingNumber_eq_of_hasDistinctSubsetSums`,
  `resolvingNumber_eq_one_sub_qPair_of_hasDistinctSubsetSums`,
  `exists_scoringSystem_resolvingNumber_eq_one_sub_qPair`,
  `resolvingNumber_bounds_and_tightness`
- **Corollary 7.2 & 3-player tightness (`L927`)**:
  `qPair_le_three_quarters`, `resolvingNumber_gt_one_quarter_mul_card`, `threePlayerTwoMatch`,
  `threePlayerTwoMatch_adj`, `threePlayerTwoMatch_players_eq`,
  `card_players_threePlayerTwoMatch`, `threePlayerTwoMatch_matchVertices_eq`,
  `isSingleEliminationTournament_threePlayerTwoMatch`, `card_bracket_threePlayerTwoMatch`,
  `exists_threePlayer_resolvingNumber_eq_two`, `qMax_threePlayerTwoMatch`,
  `threePlayerTwoMatch_refutes_reversed_bounds`, `not_forall_resolvingNumber_reversed_bounds`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Theorem 9 (`\label{appendix resolving}`,
  `lines 885–893`), Lemma 7.1 (`\label{tight resolving}`, `lines 898–918`), Corollary 7.2
  (`\label{resolving quarter bound}`, `lines 923–939`), and 3-player remark (`line 927`).

## Formalization Notes

- `Brackets.tex:891`: The claimed upper bound `res(S, σ) ≤ (1 - q_max) * N` in Theorem 9 is false
  in general (refuted in `ResolvingCounterexample.lean`). The lower bound, tightness for distinct
  subset sums, and Corollary 7.2 (`res(S, σ) > (1 / 4) * N`) are completely sound.
- `Brackets.tex:921`: The reversed-inequalities remark `(1 - q_max) * N < res(S, σ) ≤
  (1 - 2 * q_max) * N` fails in both directions on `threePlayerTwoMatch` (`q_max = 1 / 2`,
  `N = 4`, `res = 2`; refuted in `not_forall_resolvingNumber_reversed_bounds`).
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Lemma 7.1 & Theorem 9 (`Brackets.tex:885–918`) -/

section TightResolvingNumber
variable {V : Type*} [Fintype V]

private lemma minPairWinCount_le_card_bracket {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card) :
    minPairWinCount hS h2 ≤ Fintype.card (Bracket S) := by
  classical
  obtain ⟨a, ha, b, hb, hab, hmin⟩ := minPairWinCount_spec hS h2
  rw [← hmin, pairWinCount_def]
  exact (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans Finset.card_univ.le

/-- **Lemma 7.1 (`\label{tight resolving}`, `ℕ` form)**: If `σ` has distinct subset sums, then
`res(S, σ) = N - minPairWinCount + 1`. -/
theorem resolvingNumber_eq_of_hasDistinctSubsetSums {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card)
    {σ : ScoringSystem S} (hdist : HasDistinctSubsetSums σ) :
    resolvingNumber S σ = Fintype.card (Bracket S) - minPairWinCount hS h2 + 1 := by
  classical
  have hmin_le := minPairWinCount_le_card_bracket hS h2
  have hNpos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) := Nat.cast_pos.mpr hS.card_bracket_pos
  have hlower : Fintype.card (Bracket S) - minPairWinCount hS h2 + 1 ≤ resolvingNumber S σ := by
    have hgt := resolvingNumber_gt_one_sub_qPair hS h2 σ
    have hq : qPair hS h2 * (Fintype.card (Bracket S) : ℝ) = (minPairWinCount hS h2 : ℝ) := by
      rw [qPair_def]; exact div_mul_cancel₀ _ hNpos.ne'
    have hsub_r : (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) =
        ((Fintype.card (Bracket S) - minPairWinCount hS h2 : ℕ) : ℝ) := by
      rw [sub_mul, one_mul, hq, Nat.cast_sub hmin_le]
    rw [hsub_r] at hgt
    have hlt_nat : Fintype.card (Bracket S) - minPairWinCount hS h2 < resolvingNumber S σ :=
      Nat.cast_lt.mp hgt
    omega
  have hupper : resolvingNumber S σ ≤ Fintype.card (Bracket S) - minPairWinCount hS h2 + 1 := by
    rw [resolvingNumber_le_iff]
    intro ℬ hℬ_card
    have hclaim : ∀ {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b),
        ∃ B₀ ∈ ℬ, B₀ (hS.meetMatch ha hb hab) = a ∨ B₀ (hS.meetMatch ha hb hab) = b := by
      intro a b ha hb hab
      let W : Finset (Bracket S) := @Finset.filter (Bracket S)
        (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
        (Classical.decPred _) Finset.univ
      have hW_card : minPairWinCount hS h2 ≤ W.card := by
        simpa only [W, pairWinCount_def] using minPairWinCount_le hS h2 ha hb hab
      by_contra hnone; push Not at hnone
      have hdisj : Disjoint ℬ W := by
        rw [Finset.disjoint_left]; intro B₀ hB₀ hW
        exact (not_or.mpr (hnone B₀ hB₀))
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hW).2
      have hsum : ℬ.card + W.card ≤ Fintype.card (Bracket S) := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans Finset.card_univ.le
      omega
    rw [isResolvingSet_iff]; intro B B' hne
    by_contra hall_eq
    simp only [distinguishesBrackets_iff, Finset.mem_coe, not_exists, not_and,
      not_ne_iff] at hall_eq
    let diff : Finset V := Finset.univ.filter fun v ↦ B v ≠ B' v
    have hdiff_ne : diff.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne; ext v; by_contra hv
      have hv_mem : v ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hemp] at hv_mem; exact Finset.notMem_empty v hv_mem
    obtain ⟨x, hx_mem, hx_min⟩ :=
      Finset.exists_min_image diff (fun v ↦ (reachingPlayers S v).card) hdiff_ne
    have hBx_ne : B x ≠ B' x := (Finset.mem_filter.mp hx_mem).2
    have hx_ns : ¬ S.IsSource x :=
      fun hs ↦ hBx_ne ((B.map_source hs).trans (B'.map_source hs).symm)
    have hx_m : x ∈ matchVertices S := mem_matchVertices_iff.mpr hx_ns
    let a := B x; let b := B' x
    have ha := B.apply_mem_players x; have hb := B'.apply_mem_players x
    have hbi_a : a ∈ (inNeighbors S x).biUnion (reachingPlayers S) := by
      rw [← reachingPlayers_eq_biUnion_inNeighbors hx_ns]
      exact hS.bracket_apply_mem_reachingPlayers B x
    have hbi_b : b ∈ (inNeighbors S x).biUnion (reachingPlayers S) := by
      rw [← reachingPlayers_eq_biUnion_inNeighbors hx_ns]
      exact hS.bracket_apply_mem_reachingPlayers B' x
    obtain ⟨ua, hua_in, haua⟩ := Finset.mem_biUnion.mp hbi_a
    obtain ⟨ub, hub_in, hbub⟩ := Finset.mem_biUnion.mp hbi_b
    have huab : ua ≠ ub := by
      intro heq; subst heq
      have hsub := reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hua_in)
      have hB_ua := hS.bracket_apply_eq_of_reachingPlayers_subset B haua hsub
      have hB'_ua := hS.bracket_apply_eq_of_reachingPlayers_subset B' hbub hsub
      have hua_diff : ua ∈ diff := Finset.mem_filter.mpr
        ⟨Finset.mem_univ ua, fun h ↦ hBx_ne (hB_ua.symm.trans (h.trans hB'_ua))⟩
      exact Nat.not_lt.mpr (hx_min ua hua_diff)
        (Finset.card_lt_card (hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hua_in)))
    have hx_eq := hS.meetMatch_eq_of_inNeighbors ha hb hBx_ne hua_in hub_in huab haua hbub
    obtain ⟨B₀, hB₀, hwin⟩ := hclaim ha hb hBx_ne
    rw [hx_eq] at hwin
    have hiff := eq_iff_of_score_eq_of_hasDistinctSubsetSums hdist (hall_eq B₀ hB₀) ⟨x, hx_m⟩
    rcases hwin with hB₀a | hB₀b
    · exact hBx_ne (hB₀a.symm.trans (hiff.mp hB₀a))
    · exact hBx_ne ((hiff.mpr hB₀b).symm.trans hB₀b)
  exact le_antisymm hupper hlower

/-- **Lemma 7.1 (`\label{tight resolving}`, `ℝ` form)**: If `σ` has distinct subset sums, then
`res(S, σ) = (1 - q_pair) * N + 1`. -/
theorem resolvingNumber_eq_one_sub_qPair_of_hasDistinctSubsetSums {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card)
    {σ : ScoringSystem S} (hdist : HasDistinctSubsetSums σ) :
    (resolvingNumber S σ : ℝ) = (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) + 1 := by
  have hnat := resolvingNumber_eq_of_hasDistinctSubsetSums hS h2 hdist
  have hmin_le := minPairWinCount_le_card_bracket hS h2
  have hNpos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) := Nat.cast_pos.mpr hS.card_bracket_pos
  have hq : qPair hS h2 * (Fintype.card (Bracket S) : ℝ) = (minPairWinCount hS h2 : ℝ) := by
    rw [qPair_def]; exact div_mul_cancel₀ _ hNpos.ne'
  rw [hnat, Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le]
  linarith

/-- **Theorem 9 (tightness)**: For every single-elimination
tournament `S` with at least `2` players, there exists a scoring system `σ` such that
`res(S, σ) = (1 - q_pair) * N + 1`. -/
theorem exists_scoringSystem_resolvingNumber_eq_one_sub_qPair {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card) :
    ∃ σ : ScoringSystem S,
      (resolvingNumber S σ : ℝ) = (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) + 1 := by
  obtain ⟨σ, hdist⟩ := exists_scoringSystem_hasDistinctSubsetSums S
  exact ⟨σ, resolvingNumber_eq_one_sub_qPair_of_hasDistinctSubsetSums hS h2 hdist⟩

/-- **Theorem 9 (sound bounds + tightness)**: Combining the
sound lower bound (`Proposition 4.4`), the repaired `q_min` upper bound, and tightness of the
lower bound. -/
theorem resolvingNumber_bounds_and_tightness {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card) :
    (∀ σ : ScoringSystem S,
      (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) < (resolvingNumber S σ : ℝ) ∧
      (resolvingNumber S σ : ℝ) ≤ (1 - qMin hS) * (Fintype.card (Bracket S) : ℝ) + 1) ∧
    (∃ σ : ScoringSystem S,
      (resolvingNumber S σ : ℝ) = (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) + 1) :=
  ⟨fun σ ↦ ⟨resolvingNumber_gt_one_sub_qPair hS h2 σ,
    resolvingNumber_le_one_sub_qMin_mul_card_add_one hS σ⟩,
    exists_scoringSystem_resolvingNumber_eq_one_sub_qPair hS h2⟩

end TightResolvingNumber

/-! ## Section 2: Corollary 7.2 & 3-Player Tightness -/

section QuarterBound
variable {V : Type*} [Fintype V]

private lemma two_le_card_of_two_le_card_players {S : Digraph V}
    (h2 : 2 ≤ (players S).card) : 2 ≤ Fintype.card V := by
  have hle : (players S).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  omega

private lemma sink_mem_matchVertices_of_two_le_card_players {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card) :
    hS.sink ∈ matchVertices S := by
  rw [mem_matchVertices_iff]
  intro hs
  have h1 := hS.reachingPlayers_sink
  rw [reachingPlayers_of_isSource hs] at h1; rw [← h1] at h2; simp at h2

private lemma inNeighbors_sink_eq_players_of_matchVertices_eq_singleton {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    (hm_single : matchVertices S = {hS.sink}) : inNeighbors S hS.sink = players S := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hv_ne : v ≠ hS.sink := fun h ↦
      hS.isAcyclic.isLoopless hS.sink (by have := mem_inNeighbors_iff.mp hv; rwa [h] at this)
    by_contra hnp
    rw [not_mem_players_iff_mem_matchVertices, hm_single, Finset.mem_singleton] at hnp
    exact hv_ne hnp
  · have hns := hS.not_isSink_of_mem_players hV hv
    have hadj := hS.adj_outNeighbor hns
    have hm_out : hS.outNeighbor hns ∈ matchVertices S :=
      mem_matchVertices_iff.mpr fun hs ↦ hs v hadj
    rw [hm_single, Finset.mem_singleton] at hm_out
    rw [mem_inNeighbors_iff, ← hm_out]; exact hadj

private lemma card_bracket_eq_two_of_card_players_eq_two {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : (players S).card = 2) :
    Fintype.card (Bracket S) = 2 := by
  have hm_single : matchVertices S = {hS.sink} := by
    have hz := sink_mem_matchVertices_of_two_le_card_players hS (by omega)
    ext x; simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hz⟩
    have hge2 := hS.two_le_card_reachingPlayers_of_mem_matchVertices hx
    have hle2 : (reachingPlayers S x).card ≤ 2 := by
      have := Finset.card_le_card (reachingPlayers_subset_players S x); omega
    have heq_p : reachingPlayers S x = players S :=
      Finset.eq_of_subset_of_card_le (reachingPlayers_subset_players S x) (by omega)
    rw [← hS.reachingPlayers_sink] at heq_p
    exact hS.reachingPlayers_eq_iff.mp heq_p
  have hin_sink := inNeighbors_sink_eq_players_of_matchVertices_eq_singleton hS
    (two_le_card_of_two_le_card_players h2.ge) hm_single
  have hdeg : S.inDegree hS.sink = 2 := by rw [← card_inNeighbors, hin_sink, h2]
  rw [hS.card_bracket_eq_prod_inDegree, hm_single, Finset.prod_singleton, hdeg]

private lemma bracket_apply_eq_player_imp_outNeighbor {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    (B : Bracket S) {p : V} (hp : p ∈ players S) {u : V} (hu_m : u ∈ matchVertices S)
    (hBu : B u = p) : B (hS.outNeighbor (hS.not_isSink_of_mem_players hV hp)) = p := by
  have hpu : p ∈ reachingPlayers S u := hBu ▸ hS.bracket_apply_mem_reachingPlayers B u
  have hrt : ReflTransGen S.Adj p u := (mem_reachingPlayers_iff_reflTransGen.mp hpu).2
  have hne : p ≠ u := fun h ↦ (mem_matchVertices_iff.mp hu_m) (h ▸ mem_players_iff.mp hp)
  have htr : TransGen S.Adj p u :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hne.symm
  obtain ⟨y, hpy, hyu⟩ := TransGen.head'_iff.mp htr
  have hy_eq : y = hS.outNeighbor (hS.not_isSink_of_mem_players hV hp) :=
    hS.eq_outNeighbor_of_adj (hS.not_isSink_of_mem_players hV hp) hpy
  have hsub : reachingPlayers S y ⊆ reachingPlayers S u :=
    reachingPlayers_mono_of_reflTransGen hyu
  have hpy' : p ∈ reachingPlayers S y := by
    refine reachingPlayers_mono_of_adj hpy ?_
    rw [reachingPlayers_of_isSource (mem_players_iff.mp hp)]; exact Finset.mem_singleton_self p
  rw [← hy_eq]
  exact (hS.bracket_apply_eq_of_reachingPlayers_subset B (hBu ▸ hpy') hsub).trans hBu

/-- **Corollary 7.2 (`Brackets.tex:930–939`)**: For every single-elimination tournament `S` with
at least `3` players, `q_pair ≤ 3 / 4`. -/
theorem qPair_le_three_quarters {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) (h3 : 3 ≤ (players S).card) : qPair hS h2 ≤ 3 / 4 := by
  classical
  have hV : 2 ≤ Fintype.card V := two_le_card_of_two_le_card_players h2
  by_cases hm1 : (matchVertices S).card = 1
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hm1
    have hz_m := sink_mem_matchVertices_of_two_le_card_players hS h2
    have hx₀_sink : x₀ = hS.sink := by rw [hx₀, Finset.mem_singleton] at hz_m; exact hz_m.symm
    subst hx₀_sink
    have hm_single : matchVertices S = {hS.sink} := hx₀
    have hin_sink := inNeighbors_sink_eq_players_of_matchVertices_eq_singleton hS hV hm_single
    have hcard_br : Fintype.card (Bracket S) = (players S).card := by
      rw [hS.card_bracket_eq_prod_inDegree, hm_single, Finset.prod_singleton, ← card_inNeighbors,
        hin_sink]
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (players S).card)
    have haa : a ∈ reachingPlayers S a := by
      rw [reachingPlayers_of_isSource (mem_players_iff.mp ha)]; exact Finset.mem_singleton_self a
    have hbb : b ∈ reachingPlayers S b := by
      rw [reachingPlayers_of_isSource (mem_players_iff.mp hb)]; exact Finset.mem_singleton_self b
    have hmeet : hS.meetMatch ha hb hab = hS.sink :=
      hS.meetMatch_eq_of_inNeighbors ha hb hab (hin_sink.symm ▸ ha) (hin_sink.symm ▸ hb)
        hab haa hbb
    have hw_one : ∀ c ∈ players S, winnerCount hS c = 1 := fun c hc ↦ by
      rw [winnerCount_eq_prod hS hc, Finset.prod_coe_sort (matchVertices S)
          (fun x ↦ @ite ℕ (c ∈ reachingPlayers S x) (Classical.propDecidable _) 1 (S.inDegree x)),
        hm_single, Finset.prod_singleton, hS.reachingPlayers_sink]
      simp [hc]
    have hpair_le : pairWinCount hS ha hb hab ≤ 2 := by
      have hsub :
          (@Finset.filter (Bracket S)
            (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
            (Classical.decPred _) Finset.univ) ⊆
          (@Finset.filter (Bracket S) (fun B ↦ B hS.sink = a) (Classical.decPred _) Finset.univ) ∪
          (@Finset.filter (Bracket S) (fun B ↦ B hS.sink = b)
            (Classical.decPred _) Finset.univ) := by
        intro B hB
        have hmem := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hB).2
        rw [hmeet] at hmem; rw [Finset.mem_union]
        rcases hmem with h | h
        · left
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, h⟩
        · right
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, h⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      change pairWinCount hS ha hb hab ≤ winnerCount hS a + winnerCount hS b at hcard
      rw [hw_one a ha, hw_one b hb] at hcard; exact hcard
    have hprob : pairWinProb hS ha hb hab ≤ 3 / 4 := by
      rw [pairWinProb_def, hcard_br]
      have h3r : (3 : ℝ) ≤ ((players S).card : ℝ) := Nat.cast_le.mpr h3
      have h2r : (pairWinCount hS ha hb hab : ℝ) ≤ 2 := Nat.cast_le.mpr hpair_le
      have hn : (0 : ℝ) < ((players S).card : ℝ) := by linarith
      rw [div_le_div_iff₀ hn (by norm_num)]; linarith
    exact (qPair_le_pairWinProb hS h2 ha hb hab).trans hprob
  · have hm_pos : 1 ≤ (matchVertices S).card :=
      Finset.card_pos.mpr (hS.matchVertices_nonempty_iff_two_le_card_players.mpr h2)
    have hex_diff : ∃ (a : V) (ha : a ∈ players S) (b : V) (hb : b ∈ players S),
        a ≠ b ∧
          hS.outNeighbor (hS.not_isSink_of_mem_players hV ha) ≠
          hS.outNeighbor (hS.not_isSink_of_mem_players hV hb) := by
      by_contra hsame; push Not at hsame
      obtain ⟨a₀, ha₀⟩ := hS.players_nonempty
      let x₀ := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha₀)
      have hall_out : ∀ a (ha : a ∈ players S),
          hS.outNeighbor (hS.not_isSink_of_mem_players hV ha) = x₀ := fun a ha ↦ by
        by_cases ha_eq : a = a₀
        · subst ha_eq; rfl
        · exact hsame a ha a₀ ha₀ ha_eq
      have hP_sub : players S ⊆ reachingPlayers S x₀ := fun a ha ↦ by
        have hadj : S.Adj a x₀ := by rw [← hall_out a ha]; exact hS.adj_outNeighbor _
        refine reachingPlayers_mono_of_adj hadj ?_
        rw [reachingPlayers_of_isSource (mem_players_iff.mp ha)]
        exact Finset.mem_singleton_self a
      have hx₀_sink : x₀ = hS.sink := hS.reachingPlayers_eq_iff.mp (Finset.Subset.antisymm
        (hS.reachingPlayers_sink ▸ reachingPlayers_subset_players S x₀)
        (hS.reachingPlayers_sink ▸ hP_sub))
      have hall_m : ∀ y ∈ matchVertices S, y = hS.sink := fun y hy ↦ by
        obtain ⟨a, hay⟩ := hS.reachingPlayers_nonempty y
        have ha : a ∈ players S := reachingPlayers_subset_players S y hay
        have hay_ne : a ≠ y := fun h ↦ (mem_matchVertices_iff.mp hy) (h ▸ mem_players_iff.mp ha)
        obtain ⟨w, haw, hwy⟩ := TransGen.head'_iff.mp
          ((Relation.reflTransGen_iff_eq_or_transGen.mp
            (mem_reachingPlayers_iff_reflTransGen.mp hay).2).resolve_left hay_ne.symm)
        have hw_eq : w = hS.sink :=
          (hS.eq_outNeighbor_of_adj (hS.not_isSink_of_mem_players hV ha) haw).trans
            ((hall_out a ha).trans hx₀_sink)
        rw [hw_eq] at hwy
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwy with rfl | htr
        · rfl
        · obtain ⟨w', hsw', _⟩ := TransGen.head'_iff.mp htr; exact (hS.isSink_sink w' hsw').elim
      have hcard_le1 : (matchVertices S).card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦
        (hall_m y₁ hy₁).trans (hall_m y₂ hy₂).symm
      omega
    obtain ⟨a, ha, b, hb, hab, hxab_ne⟩ := hex_diff
    let xa := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha)
    let xb := hS.outNeighbor (hS.not_isSink_of_mem_players hV hb)
    have haxa : S.Adj a xa := hS.adj_outNeighbor _
    have hbxb : S.Adj b xb := hS.adj_outNeighbor _
    have hxa_m : xa ∈ matchVertices S := mem_matchVertices_iff.mpr fun hs ↦ hs a haxa
    have hxb_m : xb ∈ matchVertices S := mem_matchVertices_iff.mpr fun hs ↦ hs b hbxb
    let xm_a : matchVertices S := ⟨xa, hxa_m⟩
    let xm_b : matchVertices S := ⟨xb, hxb_m⟩
    have hxm_ne : xm_a ≠ xm_b := fun h ↦ hxab_ne (congrArg Subtype.val h)
    let Q : (x : matchVertices S) → { v : V // v ∈ inNeighbors S x.1 } → Prop :=
      fun x v ↦ (x = xm_a → v.1 ≠ a) ∧ (x = xm_b → v.1 ≠ b)
    let ℬgood : Finset (Bracket S) := @Finset.filter (Bracket S)
      (fun B ↦ ∀ x : matchVertices S, Q x (hS.bracketEquivChoice B x))
      (Classical.decPred _) Finset.univ
    have hgood_miss : ∀ B ∈ ℬgood,
        ¬ (B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b) := by
      intro B hB hwin
      have hQ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hB).2
      have hxm := hS.meetMatch_mem_matchVertices ha hb hab
      have hdisj_side : ∀ {c xc : V} (hc : c ∈ players S) (hc_adj : S.Adj c xc)
          (hxc_m : xc ∈ matchVertices S) (hBc : B xc = c)
          (hne : (hS.bracketEquivChoice B ⟨xc, hxc_m⟩).1 ≠ c), False := by
        intro c xc hc hc_adj hxc_m hBc hne
        let vc := hS.bracketEquivChoice B ⟨xc, hxc_m⟩
        have hBvc : B vc.1 = c :=
          (bracket_apply_eq_bracketEquivChoice hS B ⟨xc, hxc_m⟩).symm.trans hBc
        have hcc : c ∈ reachingPlayers S c := by
          rw [reachingPlayers_of_isSource (mem_players_iff.mp hc)]
          exact Finset.mem_singleton_self c
        exact Finset.disjoint_left.mp
          (hS.pairwiseDisjoint_reachingPlayers_inNeighbors xc vc.2
            (mem_inNeighbors_iff.mpr hc_adj) hne)
          (hBvc ▸ hS.bracket_apply_mem_reachingPlayers B vc.1) hcc
      rcases hwin with hBa | hBb
      · exact hdisj_side ha haxa hxa_m
          (bracket_apply_eq_player_imp_outNeighbor hS hV B ha hxm hBa) ((hQ xm_a).1 rfl)
      · exact hdisj_side hb hbxb hxb_m
          (bracket_apply_eq_player_imp_outNeighbor hS hV B hb hxm hBb) ((hQ xm_b).2 rfl)
    have hcard_good_le : ℬgood.card + pairWinCount hS ha hb hab ≤ Fintype.card (Bracket S) := by
      rw [pairWinCount_def]
      let W : Finset (Bracket S) := @Finset.filter (Bracket S)
        (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
        (Classical.decPred _) Finset.univ
      have hdisj : Disjoint ℬgood W := by
        rw [Finset.disjoint_left]; intro B hB hW
        exact hgood_miss B hB ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hW).2
      change ℬgood.card + W.card ≤ Fintype.card (Bracket S)
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans Finset.card_univ.le
    have hgood_eq : ℬgood.card = ∏ x : matchVertices S,
        if x = xm_a then S.inDegree xa - 1
        else if x = xm_b then S.inDegree xb - 1
        else S.inDegree x.1 := by
      dsimp only [ℬgood]
      rw [card_bracket_filter_choice]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hxa_eq : x = xm_a
      · subst hxa_eq; simp only [↓reduceIte]
        have hfilt : (@Finset.filter { w : V // w ∈ inNeighbors S xa }
            (Q xm_a) (Classical.decPred _) Finset.univ) =
            Finset.univ.erase ⟨a, mem_inNeighbors_iff.mpr haxa⟩ := by
          ext w
          simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ,
            true_and, Finset.mem_erase, ne_eq, Subtype.ext_iff, and_true]
          exact ⟨fun hw ↦ hw.1 rfl, fun hwa ↦ ⟨fun _ ↦ hwa, fun h ↦ absurd h hxm_ne⟩⟩
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_coe, card_inNeighbors]
      · simp only [hxa_eq, ↓reduceIte]
        by_cases hxb_eq : x = xm_b
        · subst hxb_eq; simp only [↓reduceIte]
          have hfilt : (@Finset.filter { w : V // w ∈ inNeighbors S xb }
              (Q xm_b) (Classical.decPred _) Finset.univ) =
              Finset.univ.erase ⟨b, mem_inNeighbors_iff.mpr hbxb⟩ := by
            ext w
            simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ,
              true_and, Finset.mem_erase, ne_eq, Subtype.ext_iff, and_true]
            exact ⟨fun hw ↦ hw.2 rfl, fun hwb ↦ ⟨fun h ↦ absurd h hxa_eq, fun _ ↦ hwb⟩⟩
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_coe, card_inNeighbors]
        · simp only [hxb_eq, ↓reduceIte]
          rw [card_filter_univ_eq_card
              (fun _ ↦ ⟨fun h ↦ absurd h hxa_eq, fun h ↦ absurd h hxb_eq⟩),
            Fintype.card_coe, card_inNeighbors]
    let rest : Finset (matchVertices S) :=
      ((Finset.univ : Finset (matchVertices S)).erase xm_a).erase xm_b
    let K : ℕ := ∏ x ∈ rest, S.inDegree x.1
    have hxb_rest : xm_b ∈ (Finset.univ : Finset (matchVertices S)).erase xm_a :=
      Finset.mem_erase.mpr ⟨hxm_ne.symm, Finset.mem_univ _⟩
    have hN_split : Fintype.card (Bracket S) = S.inDegree xa * (S.inDegree xb * K) := by
      rw [hS.card_bracket_eq_prod_inDegree,
        ← Finset.prod_coe_sort (matchVertices S) (fun x ↦ S.inDegree x),
        ← Finset.mul_prod_erase Finset.univ (fun x : matchVertices S ↦ S.inDegree x.1)
          (Finset.mem_univ xm_a),
        ← Finset.mul_prod_erase ((Finset.univ : Finset (matchVertices S)).erase xm_a)
          (fun x : matchVertices S ↦ S.inDegree x.1) hxb_rest]
    have hgood_split : ℬgood.card = (S.inDegree xa - 1) * ((S.inDegree xb - 1) * K) := by
      rw [hgood_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ xm_a)]
      simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase ((Finset.univ : Finset (matchVertices S)).erase xm_a)
        _ hxb_rest]
      simp only [hxm_ne.symm, ↓reduceIte]; congr 2
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx1 : x ≠ xm_b := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ xm_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx2, hx1]
    have hda : 2 ≤ S.inDegree xa := hS.two_le_inDegree_of_mem_matchVertices hxa_m
    have hdb : 2 ≤ S.inDegree xb := hS.two_le_inDegree_of_mem_matchVertices hxb_m
    have h1a : 1 ≤ S.inDegree xa := by omega
    have h1b : 1 ≤ S.inDegree xb := by omega
    have hineq_deg : S.inDegree xa * S.inDegree xb ≤
        4 * ((S.inDegree xa - 1) * (S.inDegree xb - 1)) := by zify [h1a, h1b]; nlinarith
    have hineq_K : Fintype.card (Bracket S) ≤ 4 * ℬgood.card := by
      rw [hN_split, hgood_split]
      calc S.inDegree xa * (S.inDegree xb * K)
          = (S.inDegree xa * S.inDegree xb) * K := by ring
        _ ≤ (4 * ((S.inDegree xa - 1) * (S.inDegree xb - 1))) * K :=
            Nat.mul_le_mul_right K hineq_deg
        _ = 4 * ((S.inDegree xa - 1) * ((S.inDegree xb - 1) * K)) := by ring
    have h4pair : 4 * pairWinCount hS ha hb hab ≤ 3 * Fintype.card (Bracket S) := by omega
    have hprob : pairWinProb hS ha hb hab ≤ 3 / 4 := by
      rw [pairWinProb_def]
      have hNpos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) :=
        Nat.cast_pos.mpr hS.card_bracket_pos
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have h4r : (pairWinCount hS ha hb hab : ℝ) * 4 ≤ 3 * (Fintype.card (Bracket S) : ℝ) := by
        exact_mod_cast
          (by linarith : pairWinCount hS ha hb hab * 4 ≤ 3 * Fintype.card (Bracket S))
      exact h4r
    exact (qPair_le_pairWinProb hS h2 ha hb hab).trans hprob

/-- **Corollary 7.2**: For every single-elimination tournament
`S` with at least `2` players and any scoring system `σ`, `res(S, σ) > (1 / 4) * N`. -/
theorem resolvingNumber_gt_one_quarter_mul_card {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card) (σ : ScoringSystem S) :
    (1 / 4 : ℝ) * (Fintype.card (Bracket S) : ℝ) < (resolvingNumber S σ : ℝ) := by
  by_cases h3 : 3 ≤ (players S).card
  · have hq := qPair_le_three_quarters hS h2 h3
    have hNpos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) := Nat.cast_pos.mpr hS.card_bracket_pos
    have h1 : (1 / 4 : ℝ) * (Fintype.card (Bracket S) : ℝ) ≤
        (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hNpos.le
    exact h1.trans_lt (resolvingNumber_gt_one_sub_qPair hS h2 σ)
  · have heq2 : (players S).card = 2 := by omega
    have hN2 : Fintype.card (Bracket S) = 2 := card_bracket_eq_two_of_card_players_eq_two hS heq2
    have hnot_emp : ¬ IsResolvingSet σ ((∅ : Finset (Bracket S)) : Set (Bracket S)) := by
      intro hemp
      obtain ⟨B, B', hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (Bracket S))
      obtain ⟨B₀, hB₀, _⟩ := hemp B hne.symm
      exact Finset.notMem_empty B₀ (Finset.mem_coe.mp hB₀)
    have hpos : 0 < resolvingNumber S σ := by
      simpa using lt_resolvingNumber_of_not_isResolvingSet hnot_emp
    rw [hN2]
    have hr : (1 : ℝ) ≤ (resolvingNumber S σ : ℝ) := by exact_mod_cast hpos
    linarith

/-- 3-player, 2-match single-elimination tournament (`2 → 1, 3 → 1, 1 → 0, 4 → 0`) witnessing
tightness of Corollary 7.2 (`N = 4` brackets and `res = 2 = (1 / 4) * N + 1`). -/
def threePlayerTwoMatch : Digraph (Fin 5) where
  Adj u v := (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 4 ∧ v = 0)

@[simp] theorem threePlayerTwoMatch_adj (u v : Fin 5) :
    threePlayerTwoMatch.Adj u v ↔
      (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 4 ∧ v = 0) := by
  rw [threePlayerTwoMatch]

private lemma threePlayerTwoMatch_isSource_of_mem {a : Fin 5}
    (ha : a ∈ ({2, 3, 4} : Finset (Fin 5))) : threePlayerTwoMatch.IsSource a := by
  fin_cases a <;> dsimp at ha <;> simp at ha <;> intro w hw <;> fin_cases w <;> simp at hw

private lemma threePlayerTwoMatch_inNeighbors :
    inNeighbors threePlayerTwoMatch 0 = {1, 4} ∧
    inNeighbors threePlayerTwoMatch 1 = {2, 3} := by
  refine ⟨?_, ?_⟩ <;> (ext v; fin_cases v <;> simp [mem_inNeighbors_iff])

theorem threePlayerTwoMatch_players_eq :
    players threePlayerTwoMatch = {2, 3, 4} := by
  ext a; rw [mem_players_iff]
  fin_cases a <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · exact iff_of_false (fun h ↦ h 1 (by simp)) (by decide)
  · exact iff_of_false (fun h ↦ h 2 (by simp)) (by decide)
  all_goals exact iff_of_true (threePlayerTwoMatch_isSource_of_mem (by simp)) (by decide)

theorem card_players_threePlayerTwoMatch :
    (players threePlayerTwoMatch).card = 3 := by
  rw [threePlayerTwoMatch_players_eq]; decide

theorem threePlayerTwoMatch_matchVertices_eq :
    matchVertices threePlayerTwoMatch = {0, 1} := by
  ext x; rw [mem_matchVertices_iff, ← mem_players_iff, threePlayerTwoMatch_players_eq]
  fin_cases x <;> decide

theorem isSingleEliminationTournament_threePlayerTwoMatch :
    IsSingleEliminationTournament threePlayerTwoMatch := by
  obtain ⟨hi0, hi1⟩ := threePlayerTwoMatch_inNeighbors
  refine ⟨⟨0, fun w hw ↦ by fin_cases w <;> simp at hw, fun z hz ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases z
    · rfl
    · exact False.elim (hz 0 (by simp))
    · exact False.elim (hz 1 (by simp))
    · exact False.elim (hz 1 (by simp))
    · exact False.elim (hz 0 (by simp))
  · intro v hv
    have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ fun w hw ↦ by fin_cases w <;> simp at hw)
    have hout : outNeighbors threePlayerTwoMatch v = {if v = 1 ∨ v = 4 then 0 else 1} := by
      ext w; fin_cases v <;> fin_cases w <;> simp at hv0 ⊢
    rw [← card_outNeighbors, hout, Finset.card_singleton]
  · exact isAcyclic_of_adj_lt fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp at hxy ⊢
  · intro v; fin_cases v <;> dsimp
    · rw [← card_inNeighbors, hi0]; decide
    · rw [← card_inNeighbors, hi1]; decide
    all_goals
      rw [isSource_iff_inDegree_eq_zero.mp (threePlayerTwoMatch_isSource_of_mem (by simp))]
      decide

theorem card_bracket_threePlayerTwoMatch :
    Fintype.card (Bracket threePlayerTwoMatch) = 4 := by
  obtain ⟨hi0, hi1⟩ := threePlayerTwoMatch_inNeighbors
  rw [isSingleEliminationTournament_threePlayerTwoMatch.card_bracket_eq_prod_inDegree,
    threePlayerTwoMatch_matchVertices_eq, Finset.prod_insert (by decide), Finset.prod_singleton]
  have hd0 : threePlayerTwoMatch.inDegree 0 = 2 := by rw [← card_inNeighbors, hi0]; decide
  have hd1 : threePlayerTwoMatch.inDegree 1 = 2 := by rw [← card_inNeighbors, hi1]; decide
  rw [hd0, hd1]; norm_num

private def threePlayerBracket (c : Fin 5) (hc : c = 2 ∨ c = 3) :
    Bracket threePlayerTwoMatch where
  toFun v := if v = 0 ∨ v = 1 then c else v
  isSource_apply' v := by
    fin_cases v <;> dsimp
    all_goals exact threePlayerTwoMatch_isSource_of_mem (by rcases hc with rfl | rfl <;> simp)
  map_source' v hv := by
    fin_cases v <;> dsimp at hv ⊢
    · exact absurd (by simp) (hv 1)
    · exact absurd (by simp) (hv 2)
  exists_adj_apply_eq' u hu := by
    fin_cases u <;> dsimp at hu ⊢
    · exact ⟨1, by simp, rfl⟩
    · rcases hc with rfl | rfl
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
    all_goals exact absurd (threePlayerTwoMatch_isSource_of_mem (by simp)) hu

private lemma threePlayerTwoMatch_reachingPlayers :
    reachingPlayers threePlayerTwoMatch 1 = {2, 3} ∧
    reachingPlayers threePlayerTwoMatch 0 = {2, 3, 4} := by
  obtain ⟨hi0, hi1⟩ := threePlayerTwoMatch_inNeighbors
  have hs : ∀ a ∈ ({2, 3, 4} : Finset (Fin 5)),
      reachingPlayers threePlayerTwoMatch a = {a} := fun a ha ↦
    reachingPlayers_of_isSource (threePlayerTwoMatch_isSource_of_mem ha)
  have hm1 : reachingPlayers threePlayerTwoMatch 1 = {2, 3} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 2 (by simp)), hi1,
      Finset.biUnion_insert, Finset.singleton_biUnion, hs 2 (by simp), hs 3 (by simp)]
    ext v; simp
  have hm0 : reachingPlayers threePlayerTwoMatch 0 = {2, 3, 4} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 1 (by simp)), hi0,
      Finset.biUnion_insert, Finset.singleton_biUnion, hm1, hs 4 (by simp)]
    ext v; simp
  exact ⟨hm1, hm0⟩

private lemma threePlayerTwoMatch_eq_bracket_of_zero {B : Bracket threePlayerTwoMatch}
    {c : Fin 5} (hc : c = 2 ∨ c = 3) (hB : B 0 = c) :
    B = threePlayerBracket c hc := by
  have hsub : reachingPlayers threePlayerTwoMatch 1 ⊆ reachingPlayers threePlayerTwoMatch 0 :=
    reachingPlayers_mono_of_adj (by simp)
  have hcm : c ∈ reachingPlayers threePlayerTwoMatch 1 := by
    rw [threePlayerTwoMatch_reachingPlayers.1]; simpa using hc
  have hB1 : B 1 = c :=
    (isSingleEliminationTournament_threePlayerTwoMatch.bracket_apply_eq_of_reachingPlayers_subset
      B (hB ▸ hcm) hsub).trans hB
  ext v; fin_cases v
  · exact congrArg Fin.val hB
  · exact congrArg Fin.val hB1
  all_goals exact congrArg Fin.val (B.map_source (threePlayerTwoMatch_isSource_of_mem (by simp)))

private lemma pairWinCount_comm {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    pairWinCount hS ha hb hab = pairWinCount hS hb ha hab.symm := by
  classical
  simp only [pairWinCount_def, hS.meetMatch_comm ha hb hab]
  congr 1; ext B; simp [or_comm]

private lemma threePlayerTwoMatch_pairWinCount_two_three
    (ha : (2 : Fin 5) ∈ players threePlayerTwoMatch)
    (hb : (3 : Fin 5) ∈ players threePlayerTwoMatch) (hab : (2 : Fin 5) ≠ 3) :
    pairWinCount isSingleEliminationTournament_threePlayerTwoMatch ha hb hab = 4 := by
  classical
  let h3 := isSingleEliminationTournament_threePlayerTwoMatch
  have hm : h3.meetMatch ha hb hab = 1 :=
    h3.meetMatch_eq_of_inNeighbors ha hb hab (u₁ := 2) (u₂ := 3)
      (by rw [threePlayerTwoMatch_inNeighbors.2]; simp)
      (by rw [threePlayerTwoMatch_inNeighbors.2]; simp) (by decide)
      (by rw [reachingPlayers_of_isSource (threePlayerTwoMatch_isSource_of_mem (by simp))]; simp)
      (by rw [reachingPlayers_of_isSource (threePlayerTwoMatch_isSource_of_mem (by simp))]; simp)
  rw [pairWinCount_def, hm]
  have hall : (@Finset.filter (Bracket threePlayerTwoMatch)
      (fun B ↦ B 1 = 2 ∨ B 1 = 3) (Classical.decPred _) Finset.univ) = Finset.univ := by
    ext B
    simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ, true_and,
      iff_true]
    have hr1 := h3.bracket_apply_mem_reachingPlayers B 1
    rw [threePlayerTwoMatch_reachingPlayers.1] at hr1; simpa using hr1
  rw [hall, Finset.card_univ, card_bracket_threePlayerTwoMatch]

private lemma threePlayerTwoMatch_pairWinCount_with_four {a : Fin 5}
    (ha : a ∈ players threePlayerTwoMatch) (ha23 : a = 2 ∨ a = 3)
    (h4 : (4 : Fin 5) ∈ players threePlayerTwoMatch) (ha4 : a ≠ 4) :
    3 ≤ pairWinCount isSingleEliminationTournament_threePlayerTwoMatch ha h4 ha4 := by
  classical
  let h3 := isSingleEliminationTournament_threePlayerTwoMatch
  have hm : h3.meetMatch ha h4 ha4 = 0 :=
    h3.meetMatch_eq_of_inNeighbors ha h4 ha4 (u₁ := 1) (u₂ := 4)
      (by rw [threePlayerTwoMatch_inNeighbors.1]; simp)
      (by rw [threePlayerTwoMatch_inNeighbors.1]; simp) (by decide)
      (by rw [threePlayerTwoMatch_reachingPlayers.1]; simpa using ha23)
      (by rw [reachingPlayers_of_isSource (threePlayerTwoMatch_isSource_of_mem (by simp))]; simp)
  rw [pairWinCount_def, hm]
  let c : Fin 5 := if a = 2 then 3 else 2
  have hc : c = 2 ∨ c = 3 := by rcases ha23 with rfl | rfl <;> simp [c]
  let W := @Finset.filter (Bracket threePlayerTwoMatch)
    (fun B ↦ B 0 = a ∨ B 0 = 4) (Classical.decPred _) Finset.univ
  let Wnot := @Finset.filter (Bracket threePlayerTwoMatch)
    (fun B ↦ ¬ (B 0 = a ∨ B 0 = 4)) (Classical.decPred _) Finset.univ
  have hcomp : W.card + Wnot.card = 4 := by
    have h1 := @Finset.card_filter_add_card_filter_not (Bracket threePlayerTwoMatch)
      Finset.univ (fun B ↦ B 0 = a ∨ B 0 = 4) (Classical.decPred _)
    rw [Finset.card_univ, card_bracket_threePlayerTwoMatch] at h1
    dsimp only [W, Wnot]; convert h1
  have hsub : Wnot ⊆ {threePlayerBracket c hc} := by
    intro B hB
    have hnot := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hB).2
    push Not at hnot
    have hr0 := h3.bracket_apply_mem_reachingPlayers B 0
    rw [threePlayerTwoMatch_reachingPlayers.2] at hr0
    have hBc : B 0 = c := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr0
      rcases ha23 with rfl | rfl <;> rcases hr0 with h | h | h
      · exact absurd h hnot.1
      · exact h
      · exact absurd h hnot.2
      · exact h
      · exact absurd h hnot.1
      · exact absurd h hnot.2
    rw [Finset.mem_singleton]
    exact threePlayerTwoMatch_eq_bracket_of_zero hc hBc
  have hle1 : Wnot.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  change 3 ≤ W.card
  omega

/-- **3-player tightness remark (`Brackets.tex:927`)**: For `threePlayerTwoMatch` (`3` players,
`N = 4` brackets), there exists a scoring system `σ` with `res(S, σ) = 2 = (1 / 4) * N + 1`. -/
theorem exists_threePlayer_resolvingNumber_eq_two :
    ∃ σ : ScoringSystem threePlayerTwoMatch, resolvingNumber threePlayerTwoMatch σ = 2 := by
  classical
  let h3 := isSingleEliminationTournament_threePlayerTwoMatch
  have h2p : 2 ≤ (players threePlayerTwoMatch).card := by
    rw [card_players_threePlayerTwoMatch]; decide
  obtain ⟨σ, hdist⟩ := exists_scoringSystem_hasDistinctSubsetSums threePlayerTwoMatch
  refine ⟨σ, ?_⟩
  rw [resolvingNumber_eq_of_hasDistinctSubsetSums h3 h2p hdist, card_bracket_threePlayerTwoMatch]
  have hp2 : (2 : Fin 5) ∈ players threePlayerTwoMatch := by
    rw [threePlayerTwoMatch_players_eq]; simp
  have hp4 : (4 : Fin 5) ∈ players threePlayerTwoMatch := by
    rw [threePlayerTwoMatch_players_eq]; simp
  have h24 : (2 : Fin 5) ≠ 4 := by decide
  have hm24 : h3.meetMatch hp2 hp4 h24 = 0 :=
    h3.meetMatch_eq_of_inNeighbors hp2 hp4 h24 (u₁ := 1) (u₂ := 4)
      (by rw [threePlayerTwoMatch_inNeighbors.1]; simp)
      (by rw [threePlayerTwoMatch_inNeighbors.1]; simp) (by decide)
      (by rw [threePlayerTwoMatch_reachingPlayers.1]; simp)
      (by rw [reachingPlayers_of_isSource (threePlayerTwoMatch_isSource_of_mem (by simp))]; simp)
  have hmin_le : minPairWinCount h3 h2p ≤ 3 := by
    refine (minPairWinCount_le h3 h2p hp2 hp4 h24).trans ?_
    let W := @Finset.filter (Bracket threePlayerTwoMatch)
      (fun B ↦ B (h3.meetMatch hp2 hp4 h24) = 2 ∨ B (h3.meetMatch hp2 hp4 h24) = 4)
      (Classical.decPred _) Finset.univ
    have hnot : threePlayerBracket 3 (.inr rfl) ∉ W := by
      intro hmem
      have h0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem).2
      rw [hm24] at h0
      rcases h0 with h0 | h0 <;> simp [threePlayerBracket] at h0
    have hle := Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ W, hnot⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_bracket_threePlayerTwoMatch] at hle
    exact hle
  have hmin_ge : 3 ≤ minPairWinCount h3 h2p := by
    obtain ⟨a, ha, b, hb, hab, hmin⟩ := minPairWinCount_spec h3 h2p
    rw [← hmin]
    have ha' := ha; have hb' := hb
    rw [threePlayerTwoMatch_players_eq] at ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact absurd rfl hab
    · rw [threePlayerTwoMatch_pairWinCount_two_three ha hb hab]; decide
    · exact threePlayerTwoMatch_pairWinCount_with_four ha (.inl rfl) hb hab
    · rw [pairWinCount_comm h3 ha hb hab,
        threePlayerTwoMatch_pairWinCount_two_three hb ha hab.symm]
      decide
    · exact absurd rfl hab
    · exact threePlayerTwoMatch_pairWinCount_with_four ha (.inr rfl) hb hab
    · rw [pairWinCount_comm h3 ha hb hab]
      exact threePlayerTwoMatch_pairWinCount_with_four hb (.inl rfl) ha hab.symm
    · rw [pairWinCount_comm h3 ha hb hab]
      exact threePlayerTwoMatch_pairWinCount_with_four hb (.inr rfl) ha hab.symm
    · exact absurd rfl hab
  have hmin_eq : minPairWinCount h3 h2p = 3 := le_antisymm hmin_le hmin_ge
  rw [hmin_eq]

private lemma threePlayerTwoMatch_inDegree_matches :
    threePlayerTwoMatch.inDegree 0 = 2 ∧ threePlayerTwoMatch.inDegree 1 = 2 := by
  obtain ⟨hi0, hi1⟩ := threePlayerTwoMatch_inNeighbors
  refine ⟨?_, ?_⟩ <;> rw [← card_inNeighbors]
  · rw [hi0]; decide
  · rw [hi1]; decide

private lemma threePlayerTwoMatch_winnerCounts :
    winnerCount isSingleEliminationTournament_threePlayerTwoMatch 4 = 2 ∧
    winnerCount isSingleEliminationTournament_threePlayerTwoMatch 2 = 1 ∧
    winnerCount isSingleEliminationTournament_threePlayerTwoMatch 3 = 1 := by
  let h3 := isSingleEliminationTournament_threePlayerTwoMatch
  have hp : ∀ a ∈ players threePlayerTwoMatch,
      winnerCount h3 a =
        ∏ x ∈ matchVertices threePlayerTwoMatch,
          @ite ℕ (a ∈ reachingPlayers threePlayerTwoMatch x)
            (Classical.propDecidable _) 1 (threePlayerTwoMatch.inDegree x) := fun a ha ↦ by
    rw [winnerCount_eq_prod h3 ha,
      Finset.prod_coe_sort (matchVertices threePlayerTwoMatch)
        (fun x ↦ @ite ℕ (a ∈ reachingPlayers threePlayerTwoMatch x)
          (Classical.propDecidable _) 1 (threePlayerTwoMatch.inDegree x))]
  obtain ⟨hr1, hr0⟩ := threePlayerTwoMatch_reachingPlayers
  obtain ⟨hd0, hd1⟩ := threePlayerTwoMatch_inDegree_matches
  have hmem : ∀ a ∈ ({2, 3, 4} : Finset (Fin 5)), a ∈ players threePlayerTwoMatch :=
    fun a ha ↦ by rwa [threePlayerTwoMatch_players_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp 4 (hmem 4 (by simp)), threePlayerTwoMatch_matchVertices_eq,
      Finset.prod_insert (by decide), Finset.prod_singleton, hr0, hr1, hd1]
    simp
  · rw [hp 2 (hmem 2 (by simp)), threePlayerTwoMatch_matchVertices_eq,
      Finset.prod_insert (by decide), Finset.prod_singleton, hr0, hr1]
    simp
  · rw [hp 3 (hmem 3 (by simp)), threePlayerTwoMatch_matchVertices_eq,
      Finset.prod_insert (by decide), Finset.prod_singleton, hr0, hr1]
    simp

/-- On `threePlayerTwoMatch`, `q_max = 1 / 2` (attained by player `4` with `2` of `4`
brackets). -/
theorem qMax_threePlayerTwoMatch :
    qMax isSingleEliminationTournament_threePlayerTwoMatch = 1 / 2 := by
  rw [qMax_def]
  obtain ⟨w4, w2, w3⟩ := threePlayerTwoMatch_winnerCounts
  have hc : (Fintype.card (Bracket threePlayerTwoMatch) : ℝ) = 4 := by
    rw [card_bracket_threePlayerTwoMatch]; norm_num
  have hle : ∀ a ∈ players threePlayerTwoMatch,
      winProb isSingleEliminationTournament_threePlayerTwoMatch a ≤ 1 / 2 := by
    intro a ha
    rw [threePlayerTwoMatch_players_eq] at ha; rw [winProb_def, hc]
    fin_cases a <;> dsimp at ha ⊢ <;> simp at ha
    · rw [w2]; norm_num
    · rw [w3]; norm_num
    · rw [w4]; norm_num
  have h4 : winProb isSingleEliminationTournament_threePlayerTwoMatch 4 = 1 / 2 := by
    rw [winProb_def, w4, hc]; norm_num
  exact le_antisymm (Finset.sup'_le _ _ hle)
    (h4 ▸ Finset.le_sup' (winProb isSingleEliminationTournament_threePlayerTwoMatch)
      (by rw [threePlayerTwoMatch_players_eq]; simp))

/-- **Counterexample to the reversed-inequalities remark (`Brackets.tex:921`)**: On
`threePlayerTwoMatch` (`3` players, `N = 4`, `q_max = 1 / 2`), a distinct-subset-sum scoring
system `σ` gives `res(S, σ) = 2`, simultaneously violating both `(1 - q_max) * N < res(S, σ)` and
`res(S, σ) ≤ (1 - 2 * q_max) * N`. -/
theorem threePlayerTwoMatch_refutes_reversed_bounds :
    ∃ σ : ScoringSystem threePlayerTwoMatch,
      ¬ ((1 - qMax isSingleEliminationTournament_threePlayerTwoMatch) *
          (Fintype.card (Bracket threePlayerTwoMatch) : ℝ) <
            (resolvingNumber threePlayerTwoMatch σ : ℝ)) ∧
      ¬ ((resolvingNumber threePlayerTwoMatch σ : ℝ) ≤
          (1 - 2 * qMax isSingleEliminationTournament_threePlayerTwoMatch) *
            (Fintype.card (Bracket threePlayerTwoMatch) : ℝ)) := by
  obtain ⟨σ, hres⟩ := exists_threePlayer_resolvingNumber_eq_two
  refine ⟨σ, ?_, ?_⟩ <;>
    rw [qMax_threePlayerTwoMatch, card_bracket_threePlayerTwoMatch, hres] <;> norm_num

/-- **Formal disproof of `Brackets.tex:921`**: The universal reversed-inequalities claim
`(1 - q_max) * N < res(S, σ) ≤ (1 - 2 * q_max) * N` is false under standard Lean axioms. -/
theorem not_forall_resolvingNumber_reversed_bounds :
    ¬ (∀ {V : Type} [Fintype V] {S : Digraph V} (hS : IsSingleEliminationTournament S),
      2 ≤ (players S).card → ∀ σ : ScoringSystem S,
        (1 - qMax hS) * (Fintype.card (Bracket S) : ℝ) < (resolvingNumber S σ : ℝ) ∧
        (resolvingNumber S σ : ℝ) ≤
          (1 - 2 * qMax hS) * (Fintype.card (Bracket S) : ℝ)) := by
  intro hforall
  have h2 : 2 ≤ (players threePlayerTwoMatch).card := by
    rw [card_players_threePlayerTwoMatch]; decide
  obtain ⟨σ, hnot₁, _⟩ := threePlayerTwoMatch_refutes_reversed_bounds
  exact hnot₁ (hforall isSingleEliminationTournament_threePlayerTwoMatch h2 σ).1

end QuarterBound
end Papers.arxiv_2602_06950
