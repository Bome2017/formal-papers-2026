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

public import Papers.arxiv_2602_06950.Subtournaments

/-!
# Favorite-Team Lemma and Player-Modification Resolving Sets

Formalization of Lemma 5.7, Lemma 5.8, and
Corollary 5.13 from Sam Spiro, *Metric Dimensions of March
Madness Brackets* (`arXiv:2602.06950`).

## Main declarations

- **Out-neighbor reachability propagation (Lemma 5.7)**:
  `IsSingleEliminationTournament.not_isSink_of_mem_players`,
  `IsSingleEliminationTournament.mem_reachingPlayers_match_of_mem_outNeighbor`
- **Favorite-team lemma (Lemma 5.8)**:
  `IsSingleEliminationTournament.apply_eq_iff_of_score_modifyBracket_eq`
- **All single-player modifications resolve (Corollary 5.13)**:
  `IsSingleEliminationTournament.isResolvingSet_modifyBracket_players`,
  `IsSingleEliminationTournament.isResolvingSet_finset_modifyBracket_players`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Lemma `\label{a implies b}` (`lines 641–646`),
  Lemma `\label{favorite team}` (`lines 650–695`),
  Corollary `\label{favorite player corollary}` (`lines 812–817`).

## Formalization Notes

- `Brackets.tex:667`: Wrong `\ref{Claim A size}` in the proof of Claim 2 of
  `\label{favorite team}`; the mathematical reference is Claim 1 and Proposition 3.3(v).
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

section FavoriteTeam
variable {V : Type*} [Fintype V]

namespace IsSingleEliminationTournament
variable {S : Digraph V} (hS : IsSingleEliminationTournament S)

include hS in
/-- In any single-elimination tournament with at least two vertices, no player is a sink. -/
theorem not_isSink_of_mem_players (hV : 2 ≤ Fintype.card V) {a : V} (ha : a ∈ players S) :
    ¬ S.IsSink a := by
  intro hsa
  have hasink : a = hS.sink := hS.eq_sink_of_isSink hsa
  have hsub : Subsingleton V := ⟨fun u v ↦ by
    have hu := hS.reflTransGen_sink u
    have hv := hS.reflTransGen_sink v
    rw [← hasink] at hu hv
    have ha_src : S.IsSource a := mem_players_iff.mp ha
    have eq_a : ∀ w : V, ReflTransGen S.Adj w a → w = a := fun w hw ↦ by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hw with rfl | htr
      · rfl
      · obtain ⟨y, _, hya⟩ := TransGen.tail'_iff.mp htr; exact (ha_src y hya).elim
    exact (eq_a u hu).trans (eq_a v hv).symm⟩
  have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

include hS in
/-- **Lemma 5.7**: Let `x_a` be the unique out-neighbor of a player `a`.
If `b ∈ P(x_a) \ {a}`, then `b ∈ P(x)` for every match `x` with `a ∈ P(x)`. -/
theorem mem_reachingPlayers_match_of_mem_outNeighbor (hV : 2 ≤ Fintype.card V)
    {a b : V} (ha : a ∈ players S)
    (hb : b ∈ reachingPlayers S (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha)) ∧ b ≠ a)
    {x : V} (hx : x ∈ matchVertices S) (hax : a ∈ reachingPlayers S x) :
    b ∈ reachingPlayers S x := by
  have hrt : ReflTransGen S.Adj a x := (mem_reachingPlayers_iff_reflTransGen.mp hax).2
  have hne : a ≠ x := fun heq ↦
    (mem_matchVertices_iff.mp hx) (heq ▸ mem_players_iff.mp ha)
  have htr : TransGen S.Adj a x :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hne.symm
  obtain ⟨y, hay, hyx⟩ := TransGen.head'_iff.mp htr
  have hy_eq : y = hS.outNeighbor (hS.not_isSink_of_mem_players hV ha) :=
    hS.eq_outNeighbor_of_adj (hS.not_isSink_of_mem_players hV ha) hay
  rw [hy_eq] at hyx
  exact reachingPlayers_mono_of_reflTransGen hyx hb.1

include hS in
private lemma favoriteTeam_diff_side (hV : 2 ≤ Fintype.card V)
    (Bhat : Bracket S) {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b)
    (hb_in : ∃ v ∈ inNeighbors S (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha)),
      Bhat v = b)
    (σ : ScoringSystem S) (B B' : Bracket S)
    (hsa : score σ (modifyBracket S Bhat a ha) B = score σ (modifyBracket S Bhat a ha) B')
    (hsb : score σ (modifyBracket S Bhat b hb) B = score σ (modifyBracket S Bhat b hb) B')
    {y : V} (hy : y ∈ matchVertices S) (hBy : B y = a) (hB'y : B' y ≠ a) : False := by
  classical
  let xa := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha)
  have haxa : S.Adj a xa := hS.adj_outNeighbor (hS.not_isSink_of_mem_players hV ha)
  obtain ⟨v, hv_in, hv_eq⟩ := hb_in
  have hbv : b ∈ reachingPlayers S v := hv_eq ▸ hS.bracket_apply_mem_reachingPlayers Bhat v
  have hva : v ≠ a := fun heq ↦ by
    subst heq
    rw [reachingPlayers_of_isSource (mem_players_iff.mp ha), Finset.mem_singleton] at hbv
    exact hab hbv.symm
  have hav : a ∉ reachingPlayers S v := fun hav' ↦
    Finset.disjoint_left.mp
      (hS.pairwiseDisjoint_reachingPlayers_inNeighbors xa (mem_inNeighbors_iff.mpr haxa) hv_in
        hva.symm)
      (by rw [reachingPlayers_of_isSource (mem_players_iff.mp ha)]
          exact Finset.mem_singleton_self a)
      hav'
  have hb_xa : b ∈ reachingPlayers S xa ∧ b ≠ a :=
    ⟨reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hv_in) hbv, hab.symm⟩
  have ha_imp_b : ∀ x ∈ matchVertices S, a ∈ reachingPlayers S x → b ∈ reachingPlayers S x :=
    fun x hx hax ↦ hS.mem_reachingPlayers_match_of_mem_outNeighbor hV ha hb_xa hx hax
  have hagree_notMem : ∀ x ∈ matchVertices S, a ∉ reachingPlayers S x →
      modifyBracket S Bhat a ha x = modifyBracket S Bhat b hb x := by
    intro x _hxm hax
    by_cases hbx : b ∈ reachingPlayers S x
    · by_cases hxv : x = v
      · subst hxv
        rw [modifyBracket_apply_of_notMem ha hax, modifyBracket_apply_of_mem hb hbx, hv_eq]
      · have hnot_disj : ¬ Disjoint (reachingPlayers S x) (reachingPlayers S v) :=
          Finset.not_disjoint_iff.mpr ⟨b, hbx, hbv⟩
        rcases hS.disjoint_or_ssubset_or_ssubset_of_ne hxv with hd | hsub | hsup
        · exact absurd hd hnot_disj
        · rw [modifyBracket_apply_of_notMem ha hax, modifyBracket_apply_of_mem hb hbx]
          exact (hS.bracket_apply_eq_of_reachingPlayers_subset Bhat (hv_eq ▸ hbx) hsub.1).trans
            hv_eq
        · exfalso
          obtain ⟨w, hvw, hwx⟩ := TransGen.head'_iff.mp (hS.reachingPlayers_ssubset_iff.mp hsup)
          have hvx_a : S.Adj v xa := mem_inNeighbors_iff.mp hv_in
          have hw_eq : w = xa := hS.eq_of_adj_left hvw hvx_a
          rw [hw_eq] at hwx
          have hax' : a ∈ reachingPlayers S x :=
            reachingPlayers_mono_of_reflTransGen hwx
              (reachingPlayers_mono_of_adj haxa
                (by rw [reachingPlayers_of_isSource (mem_players_iff.mp ha)]
                    exact Finset.mem_singleton_self a))
          exact hax hax'
    · rw [modifyBracket_apply_of_notMem ha hax, modifyBracket_apply_of_notMem hb hbx]
  let Ma : Finset (matchVertices S) :=
    Finset.univ.filter fun m ↦ a ∈ reachingPlayers S m.1
  have hscore_diff : ∀ C : Bracket S,
      score σ (modifyBracket S Bhat a ha) C - score σ (modifyBracket S Bhat b hb) C =
        (∑ m ∈ Ma.filter (fun m ↦ C m.1 = a), σ m) -
          (∑ m ∈ Ma.filter (fun m ↦ C m.1 = b), σ m) := by
    intro C
    have hsplit : ∀ B₀ : Bracket S,
        score σ B₀ C =
          (∑ m ∈ Ma, if B₀ m.1 = C m.1 then σ m else 0) +
          (∑ m ∈ Finset.univ.filter (fun m : matchVertices S ↦ a ∉ reachingPlayers S m.1),
            if B₀ m.1 = C m.1 then σ m else 0) := by
      intro B₀
      rw [score_def, Finset.sum_filter]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : matchVertices S ↦ a ∈ reachingPlayers S m.1) _).symm
    rw [hsplit (modifyBracket S Bhat a ha), hsplit (modifyBracket S Bhat b hb)]
    have hout_eq :
        (∑ m ∈ Finset.univ.filter (fun m : matchVertices S ↦ a ∉ reachingPlayers S m.1),
          if modifyBracket S Bhat a ha m.1 = C m.1 then σ m else 0) =
        (∑ m ∈ Finset.univ.filter (fun m : matchVertices S ↦ a ∉ reachingPlayers S m.1),
          if modifyBracket S Bhat b hb m.1 = C m.1 then σ m else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hagree_notMem m.1 m.2 (Finset.mem_filter.mp hm).2]
    rw [hout_eq]
    have ha_sum :
        (∑ m ∈ Ma, if modifyBracket S Bhat a ha m.1 = C m.1 then σ m else 0) =
          ∑ m ∈ Ma.filter (fun m ↦ C m.1 = a), σ m := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [modifyBracket_apply_of_mem ha (Finset.mem_filter.mp hm).2]
      by_cases hC : C m.1 = a <;> simp [hC, Ne.symm]
    have hb_sum :
        (∑ m ∈ Ma, if modifyBracket S Bhat b hb m.1 = C m.1 then σ m else 0) =
          ∑ m ∈ Ma.filter (fun m ↦ C m.1 = b), σ m := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hbm : b ∈ reachingPlayers S m.1 := ha_imp_b m.1 m.2 (Finset.mem_filter.mp hm).2
      rw [modifyBracket_apply_of_mem hb hbm]
      by_cases hC : C m.1 = b <;> simp [hC, Ne.symm]
    rw [ha_sum, hb_sum]
    ring
  have hay : a ∈ reachingPlayers S y := hBy ▸ hS.bracket_apply_mem_reachingPlayers B y
  have hby : b ∈ reachingPlayers S y := ha_imp_b y hy hay
  have hno_b : Ma.filter (fun m : matchVertices S ↦ B m.1 = b) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨hm_Ma, hBm⟩ := Finset.mem_filter.mp hm
    have ham : a ∈ reachingPlayers S m.1 := (Finset.mem_filter.mp hm_Ma).2
    have hbm : b ∈ reachingPlayers S m.1 := hBm ▸ hS.bracket_apply_mem_reachingPlayers B m.1
    by_cases hmy : m.1 = y
    · exact hab (hBy.symm.trans (hmy ▸ hBm))
    · rcases hS.disjoint_or_ssubset_or_ssubset_of_ne hmy with hd | hsub | hsup
      · exact Finset.disjoint_left.mp hd ham hay
      · have h1 := hS.bracket_apply_eq_of_reachingPlayers_subset B (hBy ▸ ham) hsub.1
        exact hab (hBy.symm.trans (h1.symm.trans hBm))
      · have h1 := hS.bracket_apply_eq_of_reachingPlayers_subset B (hBm ▸ hby) hsup.1
        exact hab (hBy.symm.trans (h1.trans hBm))
  have hB_ge :
      ∑ m ∈ Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊆ reachingPlayers S y),
        σ m ≤
      score σ (modifyBracket S Bhat a ha) B - score σ (modifyBracket S Bhat b hb) B := by
    rw [hscore_diff B, hno_b, Finset.sum_empty, sub_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ (σ.pos m).le)
    intro m hm
    obtain ⟨hm_Ma, hsub⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hm_Ma, ?_⟩
    have ham : a ∈ reachingPlayers S m.1 := (Finset.mem_filter.mp hm_Ma).2
    exact (hS.bracket_apply_eq_of_reachingPlayers_subset B (hBy ▸ ham) hsub).trans hBy
  have hB'_sub : Ma.filter (fun m : matchVertices S ↦ B' m.1 = a) ⊆
      Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊂ reachingPlayers S y) := by
    intro m hm
    obtain ⟨hm_Ma, hB'm⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hm_Ma, ?_⟩
    have hmy : m.1 ≠ y := fun heq ↦ hB'y (heq ▸ hB'm)
    have ham : a ∈ reachingPlayers S m.1 := (Finset.mem_filter.mp hm_Ma).2
    rcases hS.disjoint_or_ssubset_or_ssubset_of_ne hmy with hd | hsub | hsup
    · exact absurd (Finset.disjoint_left.mp hd ham hay) False.elim
    · exact hsub
    · exfalso
      have h1 := hS.bracket_apply_eq_of_reachingPlayers_subset B' (hB'm ▸ hay) hsup.1
      exact hB'y (h1.trans hB'm)
  have hB'_le :
      score σ (modifyBracket S Bhat a ha) B' - score σ (modifyBracket S Bhat b hb) B' ≤
      ∑ m ∈ Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊂ reachingPlayers S y),
        σ m := by
    rw [hscore_diff B']
    have h1 :
        (∑ m ∈ Ma.filter (fun m : matchVertices S ↦ B' m.1 = a), σ m) -
          (∑ m ∈ Ma.filter (fun m : matchVertices S ↦ B' m.1 = b), σ m) ≤
        ∑ m ∈ Ma.filter (fun m : matchVertices S ↦ B' m.1 = a), σ m := by
      have hnonneg : 0 ≤ ∑ m ∈ Ma.filter (fun m : matchVertices S ↦ B' m.1 = b), σ m :=
        Finset.sum_nonneg fun m _ ↦ (σ.pos m).le
      linarith
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hB'_sub fun m _ _ ↦ (σ.pos m).le)
  have hy_mem : (⟨y, hy⟩ : matchVertices S) ∈
      Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊆ reachingPlayers S y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩, Finset.Subset.refl _⟩
  have hsub_filt :
      Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊂ reachingPlayers S y) ⊆
      Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊆ reachingPlayers S y) := by
    intro m hm
    obtain ⟨hm_Ma, hsub⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm_Ma, hsub.1⟩
  have hstrict :
      (∑ m ∈ Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊂ reachingPlayers S y),
        σ m) <
      (∑ m ∈ Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊆ reachingPlayers S y),
        σ m) := by
    let Ssup := Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊆ reachingPlayers S y)
    let Ssub := Ma.filter (fun m : matchVertices S ↦ reachingPlayers S m.1 ⊂ reachingPlayers S y)
    have hsdiff := Finset.sum_sdiff hsub_filt (f := fun m ↦ σ m)
    have hy_sdiff : (⟨y, hy⟩ : matchVertices S) ∈ Ssup \ Ssub :=
      Finset.mem_sdiff.mpr ⟨hy_mem, fun hmem ↦ (Finset.mem_filter.mp hmem).2.ne rfl⟩
    have hle_sdiff : σ ⟨y, hy⟩ ≤ ∑ m ∈ Ssup \ Ssub, σ m :=
      Finset.single_le_sum (fun m _ ↦ (σ.pos m).le) hy_sdiff
    have hpos_y : 0 < σ ⟨y, hy⟩ := σ.pos ⟨y, hy⟩
    change ∑ m ∈ Ssub, σ m < ∑ m ∈ Ssup, σ m
    linarith
  linarith [hsa, hsb]

include hS in
/-- **Lemma 5.8**: If `Bhat(v) = b` for some `v ∈ N⁻(x_a)` with `b ≠ a`,
and two brackets `B, B'` have equal `σ`-scores against both `Bhat_a` and `Bhat_b`, then for every
match `x ∈ M(S)`, `B x = a ↔ B' x = a`. -/
theorem apply_eq_iff_of_score_modifyBracket_eq (hV : 2 ≤ Fintype.card V)
    (Bhat : Bracket S) {a b : V} (ha : a ∈ players S) (hb : b ∈ players S) (hab : a ≠ b)
    (hb_in : ∃ v ∈ inNeighbors S (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha)),
      Bhat v = b)
    (σ : ScoringSystem S) (B B' : Bracket S)
    (hsa : score σ (modifyBracket S Bhat a ha) B = score σ (modifyBracket S Bhat a ha) B')
    (hsb : score σ (modifyBracket S Bhat b hb) B = score σ (modifyBracket S Bhat b hb) B') :
    ∀ x ∈ matchVertices S, B x = a ↔ B' x = a := by
  intro x hx
  constructor
  · intro hBx
    by_contra hB'x
    exact hS.favoriteTeam_diff_side hV Bhat ha hb hab hb_in σ B B' hsa hsb hx hBx hB'x
  · intro hB'x
    by_contra hBx
    exact hS.favoriteTeam_diff_side hV Bhat ha hb hab hb_in σ B' B hsa.symm hsb.symm hx hB'x hBx

include hS in
/-- **Corollary 5.13**: For any single-elimination
tournament `S`, scoring system `σ`, and bracket `Bhat`, the set `{Bhat_a | a ∈ P(S)}` is
`σ`-resolving. -/
theorem isResolvingSet_modifyBracket_players (σ : ScoringSystem S) (Bhat : Bracket S) :
    IsResolvingSet σ
      { B : Bracket S | ∃ (a : V) (ha : a ∈ players S), B = modifyBracket S Bhat a ha } := by
  classical
  by_cases hV : 2 ≤ Fintype.card V
  · rw [isResolvingSet_iff]
    intro B B' hne
    by_contra hnot
    simp only [distinguishesBrackets_iff, Set.mem_ofPred_eq, not_exists, not_and,
      not_ne_iff] at hnot
    have hdiff_match : ∃ x ∈ matchVertices S, B x ≠ B' x := by
      by_contra hall
      push Not at hall
      apply hne; ext v
      by_cases hv : S.IsSource v
      · rw [B.map_source hv, B'.map_source hv]
      · exact hall v (mem_matchVertices_iff.mpr hv)
    obtain ⟨x, hx, hBx_ne⟩ := hdiff_match
    let a := B x
    have ha : a ∈ players S := B.apply_mem_players x
    let xa := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha)
    have haxa : S.Adj a xa := hS.adj_outNeighbor (hS.not_isSink_of_mem_players hV ha)
    have hxa_m : xa ∈ matchVertices S := mem_matchVertices_iff.mpr fun hs ↦ hs a haxa
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp
      (Nat.lt_of_lt_of_le Nat.one_lt_two (hS.two_le_card_inNeighbors_of_mem_matchVertices hxa_m))
    have ⟨u, hu_in, hua⟩ : ∃ u ∈ inNeighbors S xa, u ≠ a :=
      if h : u₁ = a then ⟨u₂, hu₂, h ▸ hu₁₂.symm⟩ else ⟨u₁, hu₁, h⟩
    let b := Bhat u
    have hb : b ∈ players S := Bhat.apply_mem_players u
    have hab : a ≠ b := by
      intro heq
      have hau : a ∈ reachingPlayers S u := heq ▸ hS.bracket_apply_mem_reachingPlayers Bhat u
      have haa : a ∈ reachingPlayers S a := by
        rw [reachingPlayers_of_isSource (mem_players_iff.mp ha)]; exact Finset.mem_singleton_self a
      exact Finset.disjoint_left.mp
        (hS.pairwiseDisjoint_reachingPlayers_inNeighbors xa
          (mem_inNeighbors_iff.mpr haxa) hu_in hua.symm)
        haa hau
    have hsa : score σ (modifyBracket S Bhat a ha) B = score σ (modifyBracket S Bhat a ha) B' :=
      hnot (modifyBracket S Bhat a ha) ⟨a, ha, rfl⟩
    have hsb : score σ (modifyBracket S Bhat b hb) B = score σ (modifyBracket S Bhat b hb) B' :=
      hnot (modifyBracket S Bhat b hb) ⟨b, hb, rfl⟩
    have hiff := hS.apply_eq_iff_of_score_modifyBracket_eq hV Bhat ha hb hab ⟨u, hu_in, rfl⟩
      σ B B' hsa hsb x hx
    exact hBx_ne (hiff.mp rfl).symm
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsub_br : Subsingleton (Bracket S) := ⟨fun B B' ↦ by ext v; exact Subsingleton.elim _ _⟩
    rw [isResolvingSet_iff]
    intro B B' hne
    exact absurd (Subsingleton.elim B B') hne

include hS in
/-- Finset form of Corollary 5.13: the image of `players S`
under `a ↦ modifyBracket S Bhat a` is a `σ`-resolving finset. -/
theorem isResolvingSet_finset_modifyBracket_players [DecidableEq (Bracket S)]
    (σ : ScoringSystem S) (Bhat : Bracket S) :
    IsResolvingSet σ
      (((players S).attach.image fun a ↦ modifyBracket S Bhat a.1 a.2 : Finset (Bracket S)) :
        Set (Bracket S)) := by
  refine (hS.isResolvingSet_modifyBracket_players σ Bhat).mono ?_
  rintro B ⟨a, ha, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)

end IsSingleEliminationTournament
end FavoriteTeam
end Papers.arxiv_2602_06950
