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

public import Papers.arxiv_2602_06950.Brackets

/-!
# General Lower Bounds for Metric Dimension and Resolving Number

Formalization of Section 4 of Sam Spiro, *Metric Dimensions of March Madness Brackets*
(`arXiv:2602.06950`), including the unique meeting match `x_{a,b}` for distinct players `a, b`
(Lemmas 4.1–4.2), the necessary condition for resolving sets (Proposition 4.3), the
deterministic metric-dimension lower bound (Proposition 4.6), and the probabilistic resolving-number
lower bounds in terms of `q_pair` and `q_max` (Proposition 4.4 and Corollary 4.5).

## Main declarations

- **Meeting match `x_{a,b}` (Lemmas 4.1 & 4.2)**: `IsMeetMatch`,
  `IsSingleEliminationTournament.exists_directedWalk_of_separating_inNeighbors`,
  `IsSingleEliminationTournament.existsUnique_meetMatch`,
  `IsSingleEliminationTournament.meetMatch`
- **Necessary condition for resolving sets (Proposition 4.3)**:
  `IsSingleEliminationTournament.not_isResolvingSet_of_forall_meetMatch_notMem`
- **Deterministic metric dimension lower bound (Proposition 4.6)**: `vertexPlayerGap`,
  `maxPlayerGap`, `maxPlayerGap_le_metricDim`
- **Probabilistic resolving number lower bounds (Proposition 4.4 & Corollary 4.5)**:
  `winnerCount`, `winProb`, `qMax`, `pairWinCount`, `pairWinProb`, `qPair`,
  `resolvingNumber_gt_one_sub_qPair`, `qPair_le_two_mul_qMax`,
  `resolvingNumber_gt_one_sub_two_mul_qMax`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Lemma 4.1,
  Lemma 4.2, Prop. 4.3,
  Prop. 4.4,
  Cor. 4.5, Prop. 4.6.

## Formalization Notes

None.
-/

@[expose] public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Unique Meeting Matches `x_{a,b}` (Lemmas 4.1 & 4.2) -/

section MeetMatch
variable {V : Type*} [Fintype V]

/-- A vertex `x` separates distinct players `a, b` across its in-neighbors if there exist
in-neighbors `u_a, u_b ∈ N⁻(x)` with `P(u_a) ∩ {a, b} = {a}` and `P(u_b) ∩ {a, b} = {b}`. -/
def IsMeetMatch (S : Digraph V) (a b x : V) : Prop :=
  ∃ u_a ∈ inNeighbors S x, ∃ u_b ∈ inNeighbors S x,
    a ∈ reachingPlayers S u_a ∧ b ∉ reachingPlayers S u_a ∧
    b ∈ reachingPlayers S u_b ∧ a ∉ reachingPlayers S u_b

lemma isMeetMatch_def (S : Digraph V) (a b x : V) :
    IsMeetMatch S a b x =
      (∃ u_a ∈ inNeighbors S x, ∃ u_b ∈ inNeighbors S x,
        a ∈ reachingPlayers S u_a ∧ b ∉ reachingPlayers S u_a ∧
        b ∈ reachingPlayers S u_b ∧ a ∉ reachingPlayers S u_b) := rfl

namespace IsSingleEliminationTournament
variable {S : Digraph V} (hS : IsSingleEliminationTournament S)

include hS in
/-- **Lemma 4.1**: If `a, b` are distinct players in `P(u) ∩ P(x)`
and `x` separates `a` and `b` across two in-neighbors, then there is a directed walk from `x`
to `u`. -/
theorem exists_directedWalk_of_separating_inNeighbors {a b u x : V}
    (_hab : a ≠ b) (hau : a ∈ reachingPlayers S u) (hbu : b ∈ reachingPlayers S u)
    (hax : a ∈ reachingPlayers S x) (hbx : b ∈ reachingPlayers S x)
    (hsep : IsMeetMatch S a b x) : ReflTransGen S.Adj x u := by
  by_cases hux : u = x
  · subst hux; exact .refl
  · have hndisj : ¬ Disjoint (reachingPlayers S u) (reachingPlayers S x) :=
      Finset.not_disjoint_iff.mpr ⟨a, hau, hax⟩
    rcases hS.disjoint_or_ssubset_or_ssubset_of_ne hux with hd | hsub | hsup
    · exact absurd hd hndisj
    · exfalso
      obtain ⟨w, huw, hwx⟩ := TransGen.tail'_iff.mp (hS.reachingPlayers_ssubset_iff.mp hsub)
      have haw : a ∈ reachingPlayers S w := reachingPlayers_mono_of_reflTransGen huw hau
      have hbw : b ∈ reachingPlayers S w := reachingPlayers_mono_of_reflTransGen huw hbu
      obtain ⟨ua, hua_in, ub, hub_in, haua, hbua, hbub, haub⟩ := hsep
      have hw_in : w ∈ inNeighbors S x := mem_inNeighbors_iff.mpr hwx
      by_cases hwua : w = ua
      · subst hwua; exact hbua hbw
      · exact Finset.disjoint_left.mp
          (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hw_in hua_in hwua) haw haua
    · exact (hS.reachingPlayers_ssubset_iff.mp hsup).to_reflTransGen

include hS in
/-- **Lemma 4.2**: For any two distinct players `a, b ∈ P(S)`, there
exists a unique vertex `x_{a,b}` separating `a` and `b` across its in-neighbors. -/
theorem existsUnique_meetMatch {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    ∃! x : V, IsMeetMatch S a b x := by
  classical
  let C : Finset V := Finset.univ.filter fun v ↦ a ∈ reachingPlayers S v ∧ b ∈ reachingPlayers S v
  have hC : C.Nonempty := by
    refine ⟨hS.sink, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [hS.reachingPlayers_sink]; exact ha
    · rw [hS.reachingPlayers_sink]; exact hb
  obtain ⟨x, hxC, hmin⟩ := Finset.exists_min_image C (fun v ↦ (reachingPlayers S v).card) hC
  obtain ⟨_, hax, hbx⟩ := Finset.mem_filter.mp hxC
  have hns : ¬ S.IsSource x := by
    intro hs
    rw [reachingPlayers_of_isSource hs, Finset.mem_singleton] at hax hbx
    exact hab (hax.trans hbx.symm)
  have hbi_a : a ∈ (inNeighbors S x).biUnion (reachingPlayers S) := by
    rw [← reachingPlayers_eq_biUnion_inNeighbors hns]; exact hax
  have hbi_b : b ∈ (inNeighbors S x).biUnion (reachingPlayers S) := by
    rw [← reachingPlayers_eq_biUnion_inNeighbors hns]; exact hbx
  obtain ⟨ua, hua_in, haua⟩ := Finset.mem_biUnion.mp hbi_a
  obtain ⟨ub, hub_in, hbub⟩ := Finset.mem_biUnion.mp hbi_b
  have huab : ua ≠ ub := by
    intro heq; subst heq
    have huaC : ua ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haua, hbub⟩
    have hlt := Finset.card_lt_card
      (hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hua_in))
    exact Nat.not_lt.mpr (hmin ua huaC) hlt
  have hbua : b ∉ reachingPlayers S ua := fun h ↦
    Finset.disjoint_left.mp
      (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hua_in hub_in huab) h hbub
  have haub : a ∉ reachingPlayers S ub := fun h ↦
    Finset.disjoint_left.mp
      (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hua_in hub_in huab) haua h
  refine ⟨x, ⟨ua, hua_in, ub, hub_in, haua, hbua, hbub, haub⟩, fun x' hx' ↦ ?_⟩
  obtain ⟨ua', hua'_in, ub', hub'_in, haua', hbua', hbub', haub'⟩ := hx'
  have hax' : a ∈ reachingPlayers S x' :=
    reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hua'_in) haua'
  have hbx' : b ∈ reachingPlayers S x' :=
    reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hub'_in) hbub'
  have h1 : ReflTransGen S.Adj x' x :=
    hS.exists_directedWalk_of_separating_inNeighbors hab hax hbx hax' hbx'
      ⟨ua', hua'_in, ub', hub'_in, haua', hbua', hbub', haub'⟩
  have h2 : ReflTransGen S.Adj x x' :=
    hS.exists_directedWalk_of_separating_inNeighbors hab hax' hbx' hax hbx
      ⟨ua, hua_in, ub, hub_in, haua, hbua, hbub, haub⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with rfl | htr1
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with rfl | htr2
    · rfl
    · exact absurd (htr1.trans htr2) (hS.isAcyclic x')

/-- **Lemma 4.2**: The unique meeting match `x_{a,b}` where distinct players `a` and `b` can face
each other in `S`. -/
noncomputable def meetMatch {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    V :=
  Classical.choose (hS.existsUnique_meetMatch ha hb hab)

theorem meetMatch_spec {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    IsMeetMatch S a b (hS.meetMatch ha hb hab) :=
  (Classical.choose_spec (hS.existsUnique_meetMatch ha hb hab)).1

theorem meetMatch_eq {a b x : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b)
    (hx : IsMeetMatch S a b x) : hS.meetMatch ha hb hab = x :=
  ((Classical.choose_spec (hS.existsUnique_meetMatch ha hb hab)).2 x hx).symm

include hS in
theorem meetMatch_mem_matchVertices {a b : V} (ha : a ∈ players S) (hb : b ∈ players S)
    (hab : a ≠ b) : hS.meetMatch ha hb hab ∈ matchVertices S := by
  obtain ⟨ua, hua_in, _⟩ := hS.meetMatch_spec ha hb hab
  exact mem_matchVertices_iff_inNeighbors_nonempty.mpr ⟨ua, hua_in⟩

include hS in
theorem left_mem_reachingPlayers_meetMatch {a b : V} (ha : a ∈ players S) (hb : b ∈ players S)
    (hab : a ≠ b) : a ∈ reachingPlayers S (hS.meetMatch ha hb hab) := by
  obtain ⟨ua, hua_in, _, _, haua, _⟩ := hS.meetMatch_spec ha hb hab
  exact reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hua_in) haua

include hS in
theorem right_mem_reachingPlayers_meetMatch {a b : V} (ha : a ∈ players S) (hb : b ∈ players S)
    (hab : a ≠ b) : b ∈ reachingPlayers S (hS.meetMatch ha hb hab) := by
  obtain ⟨_, _, ub, hub_in, _, _, hbub, _⟩ := hS.meetMatch_spec ha hb hab
  exact reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hub_in) hbub

include hS in
theorem meetMatch_eq_of_inNeighbors {a b x u₁ u₂ : V}
    (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b)
    (hu₁ : u₁ ∈ inNeighbors S x) (hu₂ : u₂ ∈ inNeighbors S x) (hu₁₂ : u₁ ≠ u₂)
    (hau₁ : a ∈ reachingPlayers S u₁) (hbu₂ : b ∈ reachingPlayers S u₂) :
    hS.meetMatch ha hb hab = x := by
  refine hS.meetMatch_eq ha hb hab ⟨u₁, hu₁, u₂, hu₂, hau₁, ?_, hbu₂, ?_⟩
  · exact fun h ↦ Finset.disjoint_left.mp
      (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hu₁ hu₂ hu₁₂) h hbu₂
  · exact fun h ↦ Finset.disjoint_left.mp
      (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hu₁ hu₂ hu₁₂) hau₁ h

include hS in
theorem meetMatch_comm {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    hS.meetMatch ha hb hab = hS.meetMatch hb ha hab.symm := by
  obtain ⟨ua, hua, ub, hub, haua, hbua, hbub, haub⟩ := hS.meetMatch_spec ha hb hab
  exact (hS.meetMatch_eq hb ha hab.symm ⟨ub, hub, ua, hua, hbub, haub, haua, hbua⟩).symm

include hS in
/-- The sink `z` of `S` is `x_{a,b}` for any players `a, b` coming from distinct in-neighbors of
`z`. -/
theorem exists_players_meetMatch_eq_sink (h2 : 2 ≤ (players S).card) :
    ∃ (a : V) (ha : a ∈ players S) (b : V) (hb : b ∈ players S) (hab : a ≠ b),
      hS.meetMatch ha hb hab = hS.sink := by
  have hz_mem : hS.sink ∈ matchVertices S := by
    rw [mem_matchVertices_iff]
    intro hs
    have h1 := hS.reachingPlayers_sink
    rw [reachingPlayers_of_isSource hs] at h1
    rw [← h1] at h2
    simp at h2
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two
      (hS.two_le_card_inNeighbors_of_mem_matchVertices hz_mem))
  obtain ⟨a, ha_u₁⟩ := hS.reachingPlayers_nonempty u₁
  obtain ⟨b, hb_u₂⟩ := hS.reachingPlayers_nonempty u₂
  have ha : a ∈ players S := reachingPlayers_subset_players S u₁ ha_u₁
  have hb : b ∈ players S := reachingPlayers_subset_players S u₂ hb_u₂
  have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp
    (hS.pairwiseDisjoint_reachingPlayers_inNeighbors hS.sink hu₁ hu₂ hu₁₂) ha_u₁ (heq ▸ hb_u₂)
  exact ⟨a, ha, b, hb, hab, hS.meetMatch_eq_of_inNeighbors ha hb hab hu₁ hu₂ hu₁₂ ha_u₁ hb_u₂⟩

/-! ## Section 2: Necessary Condition for Resolving Sets (Proposition 4.3) -/

include hS in
/-- **Proposition 4.3**: If there exist distinct players `a, b`
such that no bracket `B₀ ∈ ℬ` has `B₀(x_{a,b}) ∈ {a, b}`, then `ℬ` is not `σ`-resolving for
any scoring system `σ`. -/
theorem not_isResolvingSet_of_forall_meetMatch_notMem {ℬ : Set (Bracket S)}
    {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b)
    (hmiss : ∀ B₀ ∈ ℬ, B₀ (hS.meetMatch ha hb hab) ∉ ({a, b} : Set V))
    (σ : ScoringSystem S) : ¬ IsResolvingSet σ ℬ := by
  classical
  intro hres
  obtain ⟨Bhat⟩ := hS.nonempty_bracket
  let x := hS.meetMatch ha hb hab
  have hax : a ∈ reachingPlayers S x := hS.left_mem_reachingPlayers_meetMatch ha hb hab
  have hbx : b ∈ reachingPlayers S x := hS.right_mem_reachingPlayers_meetMatch ha hb hab
  have hsep : IsMeetMatch S a b x := hS.meetMatch_spec ha hb hab
  have hex : ∃ B B' : Bracket S, B x = a ∧ B' x = b ∧ ∀ u : V, u ≠ x → B u = B' u := by
    by_cases hxs : S.IsSink x
    · refine ⟨modifyBracket S (modifyBracket S Bhat b hb) a ha,
        modifyBracket S (modifyBracket S Bhat a ha) b hb, ?_, ?_, ?_⟩
      · simp [modifyBracket_apply_of_mem ha hax]
      · simp [modifyBracket_apply_of_mem hb hbx]
      · intro u hux
        by_cases hau : a ∈ reachingPlayers S u
        · have hbu : b ∉ reachingPlayers S u := by
            intro hbu
            have hxu : ReflTransGen S.Adj x u :=
              hS.exists_directedWalk_of_separating_inNeighbors hab hau hbu hax hbx hsep
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxu with rfl | htr
            · exact hux rfl
            · obtain ⟨y, hxy, _⟩ := TransGen.head'_iff.mp htr; exact hxs y hxy
          simp [modifyBracket_apply_of_mem ha hau, modifyBracket_apply_of_notMem hb hbu]
        · by_cases hbu : b ∈ reachingPlayers S u
          · simp [modifyBracket_apply_of_notMem ha hau, modifyBracket_apply_of_mem hb hbu]
          · simp [modifyBracket_apply_of_notMem ha hau, modifyBracket_apply_of_notMem hb hbu]
    · let y := hS.outNeighbor hxs
      have hxy : S.Adj x y := hS.adj_outNeighbor hxs
      have hy_m : y ∈ matchVertices S := mem_matchVertices_iff.mpr fun hy ↦ hy x hxy
      obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := Finset.one_lt_card.mp
        (Nat.lt_of_lt_of_le Nat.one_lt_two
          (hS.two_le_card_inNeighbors_of_mem_matchVertices hy_m))
      have ⟨v, hv_in, hvx⟩ : ∃ v ∈ inNeighbors S y, v ≠ x :=
        if h : v₁ = x then ⟨v₂, hv₂, h ▸ hv₁₂.symm⟩ else ⟨v₁, hv₁, h⟩
      obtain ⟨c, hcv⟩ := hS.reachingPlayers_nonempty v
      have hc : c ∈ players S := reachingPlayers_subset_players S v hcv
      have hcx : c ∉ reachingPlayers S x := fun hcx ↦
        Finset.disjoint_left.mp
          (hS.pairwiseDisjoint_reachingPlayers_inNeighbors y hv_in
            (mem_inNeighbors_iff.mpr hxy) hvx)
          hcv hcx
      refine ⟨modifyBracket S (modifyBracket S (modifyBracket S Bhat b hb) a ha) c hc,
        modifyBracket S (modifyBracket S (modifyBracket S Bhat a ha) b hb) c hc, ?_, ?_, ?_⟩
      · simp [modifyBracket_apply_of_notMem hc hcx, modifyBracket_apply_of_mem ha hax]
      · simp [modifyBracket_apply_of_notMem hc hcx, modifyBracket_apply_of_mem hb hbx]
      · intro u hux
        by_cases hcu : c ∈ reachingPlayers S u
        · simp [modifyBracket_apply_of_mem hc hcu]
        · simp only [modifyBracket_apply_of_notMem hc hcu]
          by_cases hau : a ∈ reachingPlayers S u
          · have hbu : b ∉ reachingPlayers S u := by
              intro hbu
              have hxu : ReflTransGen S.Adj x u :=
                hS.exists_directedWalk_of_separating_inNeighbors hab hau hbu hax hbx hsep
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxu with rfl | htr
              · exact hux rfl
              · obtain ⟨w, hxw, hwu⟩ := TransGen.head'_iff.mp htr
                have hwy : w = y := hS.eq_outNeighbor_of_adj hxs hxw
                subst hwy
                have hcy : c ∈ reachingPlayers S y :=
                  reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hv_in) hcv
                exact hcu (reachingPlayers_mono_of_reflTransGen hwu hcy)
            simp [modifyBracket_apply_of_mem ha hau, modifyBracket_apply_of_notMem hb hbu]
          · by_cases hbu : b ∈ reachingPlayers S u
            · simp [modifyBracket_apply_of_notMem ha hau, modifyBracket_apply_of_mem hb hbu]
            · simp [modifyBracket_apply_of_notMem ha hau, modifyBracket_apply_of_notMem hb hbu]
  obtain ⟨B, B', hBx, hB'x, hagree⟩ := hex
  have hBB' : B ≠ B' := fun heq ↦ hab (by rw [← hBx, ← hB'x, heq])
  obtain ⟨B₀, hB₀, hsc⟩ := hres B hBB'.symm
  apply hsc
  simp only [score_def]
  congr 1; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hmx : m.1 = x
  · rw [hmx, hBx, hB'x]
    have hnot := hmiss B₀ hB₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact iff_of_false hnot.1 hnot.2
  · rw [hagree m.1 hmx]

end IsSingleEliminationTournament
end MeetMatch

/-! ## Section 3: Deterministic Metric Dimension Lower Bound (Proposition 4.6) -/

section DeterministicLowerBound
variable {V : Type*} [Fintype V]

/-- For a match vertex `x ∈ M(S)`, `vertexPlayerGap hS x` is
`|P(x)| - max_{u ∈ N⁻(x)} |P(u)|`. -/
noncomputable def vertexPlayerGap {S : Digraph V} (_hS : IsSingleEliminationTournament S)
    (x : matchVertices S) : ℕ :=
  (reachingPlayers S x.1).card -
    Finset.sup' (inNeighbors S x.1) (mem_matchVertices_iff_inNeighbors_nonempty.mp x.2)
      fun u ↦ (reachingPlayers S u).card

lemma vertexPlayerGap_def {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (x : matchVertices S) :
    vertexPlayerGap hS x =
      (reachingPlayers S x.1).card -
        Finset.sup' (inNeighbors S x.1) (mem_matchVertices_iff_inNeighbors_nonempty.mp x.2)
          fun u ↦ (reachingPlayers S u).card := rfl

/-- The general lower bound `max_{x ∈ M(S)} (|P(x)| - max_{u ∈ N⁻(x)} |P(u)|)` from Theorem 3 /
Proposition 4.6 (`0` when `M(S)` is empty). -/
noncomputable def maxPlayerGap {S : Digraph V} (hS : IsSingleEliminationTournament S) : ℕ :=
  Finset.sup (Finset.univ : Finset (matchVertices S)) (vertexPlayerGap hS)

lemma maxPlayerGap_def {S : Digraph V} (hS : IsSingleEliminationTournament S) :
    maxPlayerGap hS =
      Finset.sup (Finset.univ : Finset (matchVertices S)) (vertexPlayerGap hS) := rfl

theorem vertexPlayerGap_le_maxPlayerGap {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (x : matchVertices S) : vertexPlayerGap hS x ≤ maxPlayerGap hS :=
  Finset.le_sup (Finset.mem_univ x)

theorem maxPlayerGap_le_iff {S : Digraph V} (hS : IsSingleEliminationTournament S) (k : ℕ) :
    maxPlayerGap hS ≤ k ↔ ∀ x : matchVertices S, vertexPlayerGap hS x ≤ k :=
  Finset.sup_le_iff.trans ⟨fun h x ↦ h x (Finset.mem_univ x), fun h x _ ↦ h x⟩

/-- **Proposition 4.6**: For every single-elimination
tournament `S` and scoring system `σ`,
`dim(S, σ) ≥ max_{x ∈ M(S)} (|P(x)| - max_{u ∈ N⁻(x)} |P(u)|)`. -/
theorem maxPlayerGap_le_metricDim {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (σ : ScoringSystem S) : maxPlayerGap hS ≤ metricDim S σ := by
  classical
  obtain ⟨ℬ, hcard, hres⟩ := metricDim_spec S σ
  rw [← hcard, maxPlayerGap_le_iff]
  intro x
  by_contra hlt; push Not at hlt
  let ℬu : V → Finset (Bracket S) := fun u ↦ ℬ.filter (fun B ↦ B x.1 = B u)
  have hfiber : ∀ B ∈ ℬ, ∃ u ∈ inNeighbors S x.1, B ∈ ℬu u := by
    intro B hB
    obtain ⟨u, hux, heq⟩ := B.exists_adj_apply_eq (mem_matchVertices_iff.mp x.2)
    exact ⟨u, mem_inNeighbors_iff.mpr hux, Finset.mem_filter.mpr ⟨hB, heq⟩⟩
  have hpart : ∑ u ∈ inNeighbors S x.1, (ℬu u).card = ℬ.card := by
    have hdisj : Set.PairwiseDisjoint (inNeighbors S x.1 : Set V) ℬu := by
      intro u₁ hu₁ u₂ hu₂ hu₁₂
      dsimp only [onFun]
      rw [Finset.disjoint_left]; intro B hB₁ hB₂
      obtain ⟨_, heq₁⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨_, heq₂⟩ := Finset.mem_filter.mp hB₂
      exact hu₁₂ (hS.eq_of_adj_of_bracket_eq B
        (mem_inNeighbors_iff.mp hu₁) (mem_inNeighbors_iff.mp hu₂) (heq₁.symm.trans heq₂))
    have hunion : (inNeighbors S x.1).biUnion ℬu = ℬ := by
      ext B; simp only [Finset.mem_biUnion, ℬu, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hB, _⟩ ↦ hB, fun hB ↦ ?_⟩
      obtain ⟨u, hu, hBu⟩ := hfiber B hB
      exact ⟨u, hu, (Finset.mem_filter.mp hBu).1, (Finset.mem_filter.mp hBu).2⟩
    rw [← hunion, Finset.card_biUnion hdisj]
  let bad : Finset V :=
    (inNeighbors S x.1).filter (fun u ↦ (ℬu u).card < (reachingPlayers S u).card)
  have hbad_two : 2 ≤ bad.card := by
    by_contra hnot2; push Not at hnot2
    by_cases h0 : bad.card = 0
    · have hall : ∀ u ∈ inNeighbors S x.1, (reachingPlayers S u).card ≤ (ℬu u).card := by
        intro u hu; by_contra hlt_u; push Not at hlt_u
        have : u ∈ bad := Finset.mem_filter.mpr ⟨hu, hlt_u⟩
        have := Finset.card_pos.mpr ⟨u, this⟩; omega
      have hsum_le : (reachingPlayers S x.1).card ≤ ℬ.card := by
        rw [← hS.sum_card_reachingPlayers_inNeighbors (mem_matchVertices_iff.mp x.2), ← hpart]
        exact Finset.sum_le_sum hall
      have hgap_le : vertexPlayerGap hS x ≤ (reachingPlayers S x.1).card := Nat.sub_le _ _
      omega
    · have h1' : bad.card = 1 := by omega
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp h1'
      have hu'_mem : u' ∈ inNeighbors S x.1 :=
        (Finset.mem_filter.mp (hu' ▸ Finset.mem_singleton_self u')).1
      have hall : ∀ u ∈ (inNeighbors S x.1).erase u',
          (reachingPlayers S u).card ≤ (ℬu u).card := by
        intro u hu
        obtain ⟨hneq, hu_in⟩ := Finset.mem_erase.mp hu
        by_contra hlt_u; push Not at hlt_u
        have : u ∈ bad := Finset.mem_filter.mpr ⟨hu_in, hlt_u⟩
        rw [hu', Finset.mem_singleton] at this; exact hneq this
      have hsum_erase :
          ∑ u ∈ (inNeighbors S x.1).erase u', (reachingPlayers S u).card ≤ ℬ.card := by
        calc ∑ u ∈ (inNeighbors S x.1).erase u', (reachingPlayers S u).card
            ≤ ∑ u ∈ (inNeighbors S x.1).erase u', (ℬu u).card := Finset.sum_le_sum hall
          _ ≤ ∑ u ∈ inNeighbors S x.1, (ℬu u).card :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          _ = ℬ.card := hpart
      have htot : (reachingPlayers S x.1).card ≤ ℬ.card + (reachingPlayers S u').card := by
        rw [← hS.sum_card_reachingPlayers_inNeighbors (mem_matchVertices_iff.mp x.2),
          ← Finset.add_sum_erase (inNeighbors S x.1) _ hu'_mem]
        omega
      have hsup_le : (reachingPlayers S u').card ≤
          Finset.sup' (inNeighbors S x.1) (mem_matchVertices_iff_inNeighbors_nonempty.mp x.2)
            (fun u ↦ (reachingPlayers S u).card) :=
        Finset.le_sup' (fun u ↦ (reachingPlayers S u).card) hu'_mem
      unfold vertexPlayerGap at hlt; omega
  obtain ⟨u₁, hu₁_bad, u₂, hu₂_bad, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < bad.card)
  obtain ⟨hu₁_in, hlt₁⟩ := Finset.mem_filter.mp hu₁_bad
  obtain ⟨hu₂_in, hlt₂⟩ := Finset.mem_filter.mp hu₂_bad
  have himg₁ : (ℬu u₁).image (fun B ↦ B u₁) ⊆ reachingPlayers S u₁ := by
    intro c hc; obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
    exact hS.bracket_apply_mem_reachingPlayers B u₁
  have himg₂ : (ℬu u₂).image (fun B ↦ B u₂) ⊆ reachingPlayers S u₂ := by
    intro c hc; obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
    exact hS.bracket_apply_mem_reachingPlayers B u₂
  obtain ⟨a₁, ha₁_u₁, ha₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_image_le.trans_lt hlt₁)
  obtain ⟨a₂, ha₂_u₂, ha₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_image_le.trans_lt hlt₂)
  have ha₁ : a₁ ∈ players S := reachingPlayers_subset_players S u₁ ha₁_u₁
  have ha₂ : a₂ ∈ players S := reachingPlayers_subset_players S u₂ ha₂_u₂
  have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ Finset.disjoint_left.mp
    (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x.1 hu₁_in hu₂_in hu₁₂) ha₁_u₁ (heq ▸ ha₂_u₂)
  have hx_eq : hS.meetMatch ha₁ ha₂ ha₁₂ = x.1 :=
    hS.meetMatch_eq_of_inNeighbors ha₁ ha₂ ha₁₂ hu₁_in hu₂_in hu₁₂ ha₁_u₁ ha₂_u₂
  refine hS.not_isResolvingSet_of_forall_meetMatch_notMem ha₁ ha₂ ha₁₂ ?_ σ hres
  intro B hB
  rw [hx_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun hBx₁ ↦ ha₁_not ?_, fun hBx₂ ↦ ha₂_not ?_⟩
  · have hsub : reachingPlayers S u₁ ⊆ reachingPlayers S x.1 :=
      reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hu₁_in)
    have hBu₁ : B u₁ = B x.1 :=
      hS.bracket_apply_eq_of_reachingPlayers_subset B (hBx₁ ▸ ha₁_u₁) hsub
    exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hBu₁.symm⟩, hBu₁.trans hBx₁⟩
  · have hsub : reachingPlayers S u₂ ⊆ reachingPlayers S x.1 :=
      reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hu₂_in)
    have hBu₂ : B u₂ = B x.1 :=
      hS.bracket_apply_eq_of_reachingPlayers_subset B (hBx₂ ▸ ha₂_u₂) hsub
    exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hBu₂.symm⟩, hBu₂.trans hBx₂⟩

end DeterministicLowerBound

/-! ## Section 4: Probabilistic Resolving Number Lower Bounds (Prop. 4.4 & Cor. 4.5) -/

section ProbabilisticLowerBounds
variable {V : Type*} [Fintype V]

/-- Number of brackets `B` of `S` in which player `a` wins the championship match `sink`. -/
noncomputable def winnerCount {S : Digraph V} (hS : IsSingleEliminationTournament S) (a : V) : ℕ :=
  (@Finset.filter (Bracket S) (fun B ↦ B hS.sink = a) (Classical.decPred _) Finset.univ).card

lemma winnerCount_def {S : Digraph V} (hS : IsSingleEliminationTournament S) (a : V) :
    winnerCount hS a =
      (@Finset.filter (Bracket S) (fun B ↦ B hS.sink = a)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Probability `Pr[R(z) = a]` that player `a` wins the finals in a uniformly random bracket `R`.
-/
noncomputable def winProb {S : Digraph V} (hS : IsSingleEliminationTournament S) (a : V) : ℝ :=
  (winnerCount hS a : ℝ) / (Fintype.card (Bracket S) : ℝ)

lemma winProb_def {S : Digraph V} (hS : IsSingleEliminationTournament S) (a : V) :
    winProb hS a = (winnerCount hS a : ℝ) / (Fintype.card (Bracket S) : ℝ) := rfl

/-- `q_max = max_{a ∈ P(S)} Pr[R(z) = a]`. -/
noncomputable def qMax {S : Digraph V} (hS : IsSingleEliminationTournament S) : ℝ :=
  Finset.sup' (players S) hS.players_nonempty (winProb hS)

lemma qMax_def {S : Digraph V} (hS : IsSingleEliminationTournament S) :
    qMax hS = Finset.sup' (players S) hS.players_nonempty (winProb hS) := rfl

/-- Number of brackets `B` of `S` in which `B(x_{a,b}) ∈ {a, b}`. -/
noncomputable def pairWinCount {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) : ℕ :=
  (@Finset.filter (Bracket S)
    (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
    (Classical.decPred _) Finset.univ).card

lemma pairWinCount_def {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    pairWinCount hS ha hb hab =
      (@Finset.filter (Bracket S)
        (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Probability `Pr[R(x_{a,b}) ∈ {a, b}]` for a uniformly random bracket `R`. -/
noncomputable def pairWinProb {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) : ℝ :=
  (pairWinCount hS ha hb hab : ℝ) / (Fintype.card (Bracket S) : ℝ)

lemma pairWinProb_def {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b) :
    pairWinProb hS ha hb hab =
      (pairWinCount hS ha hb hab : ℝ) / (Fintype.card (Bracket S) : ℝ) := rfl

/-- Minimum count `min_{a ≠ b ∈ P(S)} |{B : B(x_{a,b}) ∈ {a, b}}|` over distinct players. -/
noncomputable def minPairWinCount {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) : ℕ :=
  @Nat.find (fun k ↦ ∃ (a : V) (ha : a ∈ players S) (b : V) (hb : b ∈ players S) (hab : a ≠ b),
      pairWinCount hS ha hb hab = k)
    (Classical.decPred _) (by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (players S).card)
      exact ⟨pairWinCount hS ha hb hab, a, ha, b, hb, hab, rfl⟩)

theorem minPairWinCount_spec {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) :
    ∃ (a : V) (ha : a ∈ players S) (b : V) (hb : b ∈ players S) (hab : a ≠ b),
      pairWinCount hS ha hb hab = minPairWinCount hS h2 :=
  @Nat.find_spec (fun k ↦ ∃ (a : V) (ha : a ∈ players S) (b : V) (hb : b ∈ players S) (hab : a ≠ b),
      pairWinCount hS ha hb hab = k)
    (Classical.decPred _) _

theorem minPairWinCount_le {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) {a b : V} (ha : a ∈ players S) (hb : b ∈ players S)
    (hab : a ≠ b) : minPairWinCount hS h2 ≤ pairWinCount hS ha hb hab :=
  @Nat.find_min' (fun k ↦ ∃ (a : V) (ha : a ∈ players S) (b : V) (hb : b ∈ players S) (hab : a ≠ b),
      pairWinCount hS ha hb hab = k)
    (Classical.decPred _) _ _ ⟨a, ha, b, hb, hab, rfl⟩

/-- `q_pair = min_{a ≠ b ∈ P(S)} Pr[R(x_{a,b}) ∈ {a, b}]`. -/
noncomputable def qPair {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) : ℝ :=
  (minPairWinCount hS h2 : ℝ) / (Fintype.card (Bracket S) : ℝ)

lemma qPair_def {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) :
    qPair hS h2 = (minPairWinCount hS h2 : ℝ) / (Fintype.card (Bracket S) : ℝ) := rfl

theorem qPair_le_pairWinProb {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) {a b : V} (ha : a ∈ players S) (hb : b ∈ players S)
    (hab : a ≠ b) : qPair hS h2 ≤ pairWinProb hS ha hb hab := by
  unfold qPair pairWinProb
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (minPairWinCount_le hS h2 ha hb hab))
    (Nat.cast_nonneg _)

/-- **Proposition 4.4**: For any single-elimination
tournament `S` with at least `2` players, `N = Fintype.card (Bracket S)` total brackets, and
any scoring system `σ`, `res(S, σ) > (1 - q_pair) * N`. -/
theorem resolvingNumber_gt_one_sub_qPair {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) (σ : ScoringSystem S) :
    (1 - qPair hS h2) * (Fintype.card (Bracket S) : ℝ) < (resolvingNumber S σ : ℝ) := by
  classical
  obtain ⟨a, ha, b, hb, hab, hmin⟩ := minPairWinCount_spec hS h2
  let ℬab : Finset (Bracket S) := Finset.univ.filter fun B ↦
    ¬ (B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
  have hnot : ¬ IsResolvingSet σ (ℬab : Set (Bracket S)) := by
    refine hS.not_isResolvingSet_of_forall_meetMatch_notMem ha hb hab (fun B₀ hB₀ ↦ ?_) σ
    have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hB₀)).2
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hlt : ℬab.card < resolvingNumber S σ := lt_resolvingNumber_of_not_isResolvingSet hnot
  have hcompl : ℬab.card + pairWinCount hS ha hb hab = Fintype.card (Bracket S) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (p := fun B : Bracket S ↦
        B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
      (s := Finset.univ)
    rw [Finset.card_univ] at h1
    dsimp only [ℬab, pairWinCount]
    rw [add_comm]
    convert h1 using 4
  have hNpos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) := Nat.cast_pos.mpr hS.card_bracket_pos
  have hq : qPair hS h2 * (Fintype.card (Bracket S) : ℝ) = (minPairWinCount hS h2 : ℝ) := by
    unfold qPair; exact div_mul_cancel₀ _ hNpos.ne'
  have hcast : (ℬab.card : ℝ) + (minPairWinCount hS h2 : ℝ) = (Fintype.card (Bracket S) : ℝ) := by
    rw [← hmin]; exact_mod_cast hcompl
  have hlt_real : (ℬab.card : ℝ) < (resolvingNumber S σ : ℝ) := Nat.cast_lt.mpr hlt
  linarith

/-- **Corollary 4.5 (part 1)**: `q_pair ≤ 2 * q_max`. -/
theorem qPair_le_two_mul_qMax {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) : qPair hS h2 ≤ 2 * qMax hS := by
  classical
  obtain ⟨a, ha, b, hb, hab, hxsink⟩ := hS.exists_players_meetMatch_eq_sink h2
  have hcount : pairWinCount hS ha hb hab ≤ winnerCount hS a + winnerCount hS b := by
    have hsub :
        (@Finset.filter (Bracket S)
          (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
          (Classical.decPred _) Finset.univ) ⊆
        (@Finset.filter (Bracket S) (fun B ↦ B hS.sink = a) (Classical.decPred _) Finset.univ) ∪
        (@Finset.filter (Bracket S) (fun B ↦ B hS.sink = b) (Classical.decPred _) Finset.univ) := by
      intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxsink, Finset.mem_union] at hB ⊢
      exact hB
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hNpos : (0 : ℝ) ≤ (Fintype.card (Bracket S) : ℝ) := Nat.cast_nonneg _
  have hprob : pairWinProb hS ha hb hab ≤ winProb hS a + winProb hS b := by
    unfold pairWinProb winProb
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) hNpos
  have ha_le : winProb hS a ≤ qMax hS := Finset.le_sup' (winProb hS) ha
  have hb_le : winProb hS b ≤ qMax hS := Finset.le_sup' (winProb hS) hb
  exact (qPair_le_pairWinProb hS h2 ha hb hab).trans (by linarith)

/-- **Corollary 4.5 (part 2)**: For any single-elimination
tournament `S` with at least `2` players, `N = Fintype.card (Bracket S)` total brackets, and
any scoring system `σ`, `res(S, σ) > (1 - 2 * q_max) * N`. -/
theorem resolvingNumber_gt_one_sub_two_mul_qMax {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card) (σ : ScoringSystem S) :
    (1 - 2 * qMax hS) * (Fintype.card (Bracket S) : ℝ) < (resolvingNumber S σ : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) := Nat.cast_pos.mpr hS.card_bracket_pos
  have hq : 1 - 2 * qMax hS ≤ 1 - qPair hS h2 := by linarith [qPair_le_two_mul_qMax hS h2]
  exact (mul_le_mul_of_nonneg_right hq hNpos.le).trans_lt (resolvingNumber_gt_one_sub_qPair hS h2 σ)

end ProbabilisticLowerBounds
end Papers.arxiv_2602_06950
