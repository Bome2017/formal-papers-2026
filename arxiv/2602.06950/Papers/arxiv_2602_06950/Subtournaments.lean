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

public import Papers.arxiv_2602_06950.LowerBounds

/-!
# Sub-Tournaments `S_u`, Bracket Lifting, and Tightness of Lower Bounds

Formalization of Sections 5.1 and 5.2 of Sam Spiro, *Metric Dimensions of March Madness Brackets*
(`arXiv:2602.06950`), including the induced sub-tournament `S_u` and restricted scoring system
`σ_u` (Definition 6, Lemmas 5.1–5.2), bracket lifting for resolving sets (Proposition 5.3 and
Lemma 5.4), scoring systems with distinct subset sums (Lemma 5.5), and exact tightness of the
general metric-dimension lower bound (Lemma 5.6 and Theorem 3).

## Main declarations

- **Sub-tournaments `S_u` (Definition 6, Lemmas 5.1 & 5.2)**: `SubtournamentVertex`,
  `subtournament`, `subScoringSystem`, `Bracket.restrictSubtournament`,
  `IsSingleEliminationTournament.isSingleEliminationTournament_subtournament`,
  `subtournament_map_inNeighbors`, `subtournament_map_reachingPlayers`,
  `IsSingleEliminationTournament.card_inNeighbors_inter_reachingPlayers_le_one`
- **Bracket lifting (Proposition 5.3 & Lemma 5.4)**:
  `IsSingleEliminationTournament.isResolvingSet_of_subtournament_lifting`,
  `IsSingleEliminationTournament.liftBracket`
- **Distinct subset sums & tightness of Theorem 3 (Lemmas 5.5–5.6 & Theorem 3)**:
  `HasDistinctSubsetSums`, `exists_scoringSystem_hasDistinctSubsetSums`,
  `eq_iff_of_score_eq_of_hasDistinctSubsetSums`,
  `metricDim_eq_maxPlayerGap_of_hasDistinctSubsetSums`, `metricDim_ge_maxPlayerGap`,
  `exists_scoringSystem_metricDim_eq_maxPlayerGap`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Theorem 3,
  Def. 6 (`lines 499–501`), Lemma 5.1,
  Lemma 5.2,
  Prop. 5.3, Lemma 5.4,
  Lemma 5.5, Lemma 5.6.

## Formalization Notes

None.
-/

@[expose] public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Sub-Tournaments `S_u` and Restricted Scoring Systems (Def. 6, Lemmas 5.1–5.2) -/

section Subtournaments
variable {V : Type*} [Fintype V]

/-- **Definition 6**: The vertex subtype `{v : V // P(v) ⊆ P(u)}` of the sub-tournament `S_u`.
-/
noncomputable abbrev SubtournamentVertex (S : Digraph V) (u : V) : Type _ :=
  { v : V // reachingPlayers S v ⊆ reachingPlayers S u }

noncomputable instance SubtournamentVertex.instFintype (S : Digraph V) (u : V) :
    Fintype (SubtournamentVertex S u) := by
  classical
  exact Subtype.fintype _

/-- **Definition 6**: The sub-tournament `S_u` induced on `{v : V | P(v) ⊆ P(u)}`. -/
noncomputable def subtournament (S : Digraph V) (u : V) : Digraph (SubtournamentVertex S u) :=
  S.induce { v : V | reachingPlayers S v ⊆ reachingPlayers S u }

@[simp] theorem subtournament_adj {S : Digraph V} {u : V} (v w : SubtournamentVertex S u) :
    (subtournament S u).Adj v w ↔ S.Adj v.1 w.1 := Digraph.induce_adj

/-- Restrict a bracket `B` of `S` to `S_u` (in a single-elimination tournament `B v.1 ∈ P(u)`). -/
noncomputable def Bracket.restrictSubtournament {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (u : V) (B : Bracket S) :
    Bracket (subtournament S u) where
  toFun v := ⟨B v.1, by
    rw [reachingPlayers_of_isSource (B.isSource_apply v.1), Finset.singleton_subset_iff]
    exact v.2 (hS.bracket_apply_mem_reachingPlayers B v.1)⟩
  isSource_apply' v w hw := B.isSource_apply v.1 w.1 ((subtournament_adj _ _).mp hw)
  map_source' v hv := Subtype.ext (B.map_source fun w hw ↦
    hv ⟨w, (reachingPlayers_mono_of_adj hw).trans v.2⟩ ((subtournament_adj _ _).mpr hw))
  exists_adj_apply_eq' v hv := by
    have hns : ¬ S.IsSource v.1 := fun hs ↦ hv fun w hw ↦ hs w.1 ((subtournament_adj _ _).mp hw)
    obtain ⟨w, hwv, heq⟩ := B.exists_adj_apply_eq hns
    exact ⟨⟨w, (reachingPlayers_mono_of_adj hwv).trans v.2⟩,
      (subtournament_adj _ _).mpr hwv, Subtype.ext heq⟩

@[simp] theorem Bracket.restrictSubtournament_apply {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (u : V) (B : Bracket S)
    (v : SubtournamentVertex S u) :
    (B.restrictSubtournament hS u v).1 = B v.1 := rfl

theorem subtournament_isSource_iff (S : Digraph V) (u : V) (v : SubtournamentVertex S u) :
    (subtournament S u).IsSource v ↔ S.IsSource v.1 := by
  refine ⟨fun hv w hwv ↦ hv ⟨w, (reachingPlayers_mono_of_adj hwv).trans v.2⟩
      ((subtournament_adj _ _).mpr hwv),
    fun hv w hwv ↦ hv w.1 ((subtournament_adj _ _).mp hwv)⟩

theorem subtournament_mem_matchVertices_iff (S : Digraph V) (u : V)
    (v : SubtournamentVertex S u) :
    v ∈ matchVertices (subtournament S u) ↔ v.1 ∈ matchVertices S := by
  simp only [mem_matchVertices_iff, subtournament_isSource_iff S u v]

/-- **Lemma 5.1 (in-neighbors)**: `N⁻_{S_u}(v) = N⁻_S(v)` for
every `v ∈ V(S_u)`. -/
theorem subtournament_map_inNeighbors (S : Digraph V) (u : V) (v : SubtournamentVertex S u) :
    (inNeighbors (subtournament S u) v).map (Function.Embedding.subtype _) = inNeighbors S v.1 := by
  ext w; simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_inNeighbors_iff,
    subtournament_adj]
  refine ⟨fun ⟨v', hv', heq⟩ ↦ heq ▸ hv', fun hwv ↦ ?_⟩
  exact ⟨⟨w, (reachingPlayers_mono_of_adj hwv).trans v.2⟩, hwv, rfl⟩

theorem subtournament_inDegree (S : Digraph V) (u : V) (v : SubtournamentVertex S u) :
    (subtournament S u).inDegree v = S.inDegree v.1 := by
  rw [← card_inNeighbors, ← card_inNeighbors, ← subtournament_map_inNeighbors S u v,
    Finset.card_map]

/-- **Lemma 5.1 (player sets)**: `P_{S_u}(v)` identifies with `P_S(v)` for all `v ∈ V(S_u)`. -/
theorem subtournament_map_reachingPlayers (S : Digraph V) (u : V) (v : SubtournamentVertex S u) :
    (reachingPlayers (subtournament S u) v).map (Function.Embedding.subtype _) =
      reachingPlayers S v.1 := by
  ext a
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_reachingPlayers_iff_reflTransGen,
    subtournament_isSource_iff S u]
  refine ⟨?_, ?_⟩
  · rintro ⟨a', ⟨ha', ha'v⟩, rfl⟩
    refine ⟨ha', ?_⟩
    induction ha'v with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail ((subtournament_adj _ _).mp hxy)
  · rintro ⟨ha, hav⟩
    have ha_sub : reachingPlayers S a ⊆ reachingPlayers S u :=
      (reachingPlayers_mono_of_reflTransGen hav).trans v.2
    refine ⟨⟨a, ha_sub⟩, ⟨ha, ?_⟩, rfl⟩
    have hpath : ∀ {y : V}, ReflTransGen S.Adj a y →
        (hy : reachingPlayers S y ⊆ reachingPlayers S u) →
        ReflTransGen (subtournament S u).Adj ⟨a, ha_sub⟩ ⟨y, hy⟩ := by
      intro y hay
      induction hay with
      | refl => intro _; exact .refl
      | @tail x y _ hxy ih =>
        intro hy
        have hx : reachingPlayers S x ⊆ reachingPlayers S u :=
          (reachingPlayers_mono_of_adj hxy).trans hy
        exact (ih hx).tail ((subtournament_adj ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)
    exact hpath hav v.2

theorem subtournament_card_reachingPlayers (S : Digraph V) (u : V) (v : SubtournamentVertex S u) :
    (reachingPlayers (subtournament S u) v).card = (reachingPlayers S v.1).card := by
  rw [← subtournament_map_reachingPlayers S u v, Finset.card_map]

namespace IsSingleEliminationTournament
variable {S : Digraph V} (hS : IsSingleEliminationTournament S)

include hS in
/-- **Lemma 5.1**: For every `u ∈ V(S)`, `S_u` is a
single-elimination tournament with unique sink `u`. -/
theorem isSingleEliminationTournament_subtournament (u : V) :
    IsSingleEliminationTournament (subtournament S u) where
  existsUnique_sink := by
    let u₀ : SubtournamentVertex S u := ⟨u, Finset.Subset.refl _⟩
    refine ⟨u₀, ?_, fun z hz ↦ ?_⟩
    · intro w hw
      have hsub : reachingPlayers S u ⊂ reachingPlayers S w.1 :=
        hS.reachingPlayers_ssubset_of_adj ((subtournament_adj u₀ w).mp hw)
      exact Finset.ssubset_iff_subset_ne.mp hsub |>.2 (Finset.Subset.antisymm hsub.1 w.2)
    · have hzu : ReflTransGen S.Adj z.1 u := hS.reachingPlayers_subset_iff.mp z.2
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hzu with h_eq | htr
      · exact Subtype.ext h_eq.symm
      · obtain ⟨w, hzw, hwu⟩ := TransGen.head'_iff.mp htr
        have hw_sub : reachingPlayers S w ⊆ reachingPlayers S u :=
          reachingPlayers_mono_of_reflTransGen hwu
        exact absurd ((subtournament_adj z ⟨w, hw_sub⟩).mpr hzw) (hz ⟨w, hw_sub⟩)
  outDegree_eq_one_of_not_isSink v hv := by
    have hv_ne : v.1 ≠ u := by
      intro h_eq
      apply hv; intro w hw
      have hw' : S.Adj v.1 w.1 := (subtournament_adj v w).mp hw
      rw [h_eq] at hw'
      have hsub : reachingPlayers S u ⊂ reachingPlayers S w.1 :=
        hS.reachingPlayers_ssubset_of_adj hw'
      exact Finset.ssubset_iff_subset_ne.mp hsub |>.2 (Finset.Subset.antisymm hsub.1 w.2)
    have hvu : ReflTransGen S.Adj v.1 u := hS.reachingPlayers_subset_iff.mp v.2
    obtain ⟨w, hvw, hwu⟩ := TransGen.head'_iff.mp
      ((Relation.reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left hv_ne.symm)
    have hw_sub : reachingPlayers S w ⊆ reachingPlayers S u :=
      reachingPlayers_mono_of_reflTransGen hwu
    have h1 : (outNeighbors (subtournament S u) v).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨w, hw_sub⟩, ?_⟩
      ext y; simp only [mem_outNeighbors_iff, subtournament_adj, Finset.mem_singleton]
      exact ⟨fun hvy ↦ Subtype.ext (hS.eq_of_adj_left hvy hvw), fun hy ↦ hy ▸ hvw⟩
    rwa [card_outNeighbors] at h1
  isAcyclic v h :=
    hS.isAcyclic v.1 (h.lift Subtype.val fun _ _ hab ↦ (subtournament_adj _ _).mp hab)
  inDegree_ne_one v := by
    rw [subtournament_inDegree S u v]; exact hS.inDegree_ne_one v.1

include hS in
theorem subtournament_sink (u : V) :
    (hS.isSingleEliminationTournament_subtournament u).sink = ⟨u, Finset.Subset.refl _⟩ := by
  symm
  refine (hS.isSingleEliminationTournament_subtournament u).eq_sink_of_isSink
    (z := ⟨u, Finset.Subset.refl _⟩) fun w hw ↦ ?_
  have hsub : reachingPlayers S u ⊂ reachingPlayers S w.1 :=
    hS.reachingPlayers_ssubset_of_adj ((subtournament_adj ⟨u, Finset.Subset.refl _⟩ w).mp hw)
  exact Finset.ssubset_iff_subset_ne.mp hsub |>.2 (Finset.Subset.antisymm hsub.1 w.2)

include hS in
theorem card_subtournamentVertex_lt_of_ne_sink {u : V} (hu : u ≠ hS.sink) :
    Fintype.card (SubtournamentVertex S u) < Fintype.card V := by
  classical
  have hnot : ¬ (reachingPlayers S hS.sink ⊆ reachingPlayers S u) := by
    intro hsub
    have heq : reachingPlayers S hS.sink = reachingPlayers S u := by
      refine Finset.Subset.antisymm hsub ?_
      rw [hS.reachingPlayers_sink]; exact reachingPlayers_subset_players S u
    exact hu (hS.reachingPlayers_eq_iff.mp heq).symm
  exact Fintype.card_subtype_lt hnot

include hS in
/-- **Lemma 5.2**: Every match `x ∉ V(S_u)` has
at most one in-neighbor `v ∈ N⁻(x)` with `P(v) ∩ P(u) ≠ ∅`. -/
theorem card_inNeighbors_inter_reachingPlayers_le_one (u : V) {x : V}
    (_hx : x ∈ matchVertices S) (hx_out : ¬ (reachingPlayers S x ⊆ reachingPlayers S u)) :
    (@Finset.filter V
      (fun v ↦ ¬ Disjoint (reachingPlayers S v) (reachingPlayers S u))
      (Classical.decPred _) (inNeighbors S x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v₁ hv₁ v₂ hv₂
  obtain ⟨hv₁_in, hnd₁⟩ := (@Finset.mem_filter V _ (Classical.decPred _) _ _).mp hv₁
  obtain ⟨hv₂_in, hnd₂⟩ := (@Finset.mem_filter V _ (Classical.decPred _) _ _).mp hv₂
  by_contra hv₁₂
  have hdisj : Disjoint (reachingPlayers S v₁) (reachingPlayers S v₂) :=
    hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hv₁_in hv₂_in hv₁₂
  have hnot_sup : ¬ (reachingPlayers S u ⊆ reachingPlayers S v₁) := by
    intro hsup
    rw [Finset.not_disjoint_iff] at hnd₂
    obtain ⟨a, hav₂, hau⟩ := hnd₂
    exact Finset.disjoint_left.mp hdisj (hsup hau) hav₂
  have hv₁u : v₁ ≠ u := fun h ↦ hnd₂ (h ▸ hdisj.symm)
  rcases hS.disjoint_or_ssubset_or_ssubset_of_ne hv₁u with hd | hsub | hsup
  · exact hnd₁ hd
  · obtain ⟨w, hv₁w, hwu⟩ := TransGen.head'_iff.mp (hS.reachingPlayers_ssubset_iff.mp hsub)
    have hwx : w = x := hS.eq_of_adj_left hv₁w (mem_inNeighbors_iff.mp hv₁_in)
    subst hwx
    exact hx_out (reachingPlayers_mono_of_reflTransGen hwu)
  · exact hnot_sup hsup.1

end IsSingleEliminationTournament

/-- **Definition 6**: The restricted scoring system `σ_u` on `S_u`. -/
noncomputable def subScoringSystem {S : Digraph V} (_hS : IsSingleEliminationTournament S)
    (u : V) (σ : ScoringSystem S) : ScoringSystem (subtournament S u) where
  toFun x := σ ⟨x.1.1, (subtournament_mem_matchVertices_iff S u x.1).mp x.2⟩
  pos' _ := σ.pos _

@[simp] theorem subScoringSystem_apply {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (u : V) (σ : ScoringSystem S) (x : matchVertices (subtournament S u)) :
    subScoringSystem hS u σ x =
      σ ⟨x.1.1, (subtournament_mem_matchVertices_iff S u x.1).mp x.2⟩ := rfl

end Subtournaments

/-! ## Section 2: Bracket Lifting for Resolving Sets (Proposition 5.3 & Lemma 5.4) -/

section BracketLifting
variable {V : Type*} [Fintype V]

namespace IsSingleEliminationTournament
variable {S : Digraph V} (hS : IsSingleEliminationTournament S)

include hS in
/-- **Proposition 5.3**: Lifting a `σ_u`-resolving set from `S_u`
to a `σ`-resolving set of `S`. -/
theorem isResolvingSet_of_subtournament_lifting {u : V} {ℬ : Set (Bracket S)}
    {σ : ScoringSystem S}
    (ha : IsResolvingSet (subScoringSystem hS u σ) (Bracket.restrictSubtournament hS u '' ℬ))
    (hb : ∀ B₀ ∈ ℬ, ∀ x ∈ matchVertices S,
      ¬ (reachingPlayers S x ⊆ reachingPlayers S u) → B₀ x ∉ reachingPlayers S u)
    (hc : ∀ B B' : Bracket S, (∀ B₀ ∈ ℬ, score σ B₀ B = score σ B₀ B') →
      ∀ a ∈ players S, a ∉ reachingPlayers S u → ∀ x ∈ matchVertices S, B x = a ↔ B' x = a) :
    IsResolvingSet σ ℬ := by
  classical
  intro B B' hne
  by_contra hall_eq
  simp only [distinguishesBrackets_iff, not_exists, not_and, not_ne_iff] at hall_eq
  let outsideScore : Bracket S → Bracket S → ℝ := fun B₀ C ↦
    ∑ m ∈ (Finset.univ : Finset (matchVertices S)).filter
      (fun m ↦ ¬ (reachingPlayers S m.1 ⊆ reachingPlayers S u)),
      if B₀ m.1 = C m.1 then σ m else 0
  let eSub : matchVertices (subtournament S u) ≃
      { m : matchVertices S // reachingPlayers S m.1 ⊆ reachingPlayers S u } :=
    { toFun := fun m' ↦
        ⟨⟨m'.1.1, (subtournament_mem_matchVertices_iff S u m'.1).mp m'.2⟩, m'.1.2⟩
      invFun := fun m ↦
        ⟨⟨m.1.1, m.2⟩, (subtournament_mem_matchVertices_iff S u ⟨m.1.1, m.2⟩).mpr m.1.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hscore_split : ∀ B₀ C : Bracket S,
      score σ B₀ C =
        outsideScore B₀ C +
        score (subScoringSystem hS u σ)
          (B₀.restrictSubtournament hS u) (C.restrictSubtournament hS u) := by
    intro B₀ C
    calc score σ B₀ C
        = ∑ m : matchVertices S, if B₀ m.1 = C m.1 then σ m else 0 := by
          rw [score_def, Finset.sum_filter]
      _ = outsideScore B₀ C +
          ∑ m ∈ (Finset.univ : Finset (matchVertices S)).filter
              (fun m ↦ ¬ ¬ (reachingPlayers S m.1 ⊆ reachingPlayers S u)),
            (if B₀ m.1 = C m.1 then σ m else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun m : matchVertices S ↦ ¬ (reachingPlayers S m.1 ⊆ reachingPlayers S u))]
      _ = outsideScore B₀ C +
          score (subScoringSystem hS u σ)
            (B₀.restrictSubtournament hS u) (C.restrictSubtournament hS u) := by
          congr 1
          have h1 :
              ∑ m' : matchVertices (subtournament S u),
                (if (B₀.restrictSubtournament hS u) m'.1 = (C.restrictSubtournament hS u) m'.1
                  then (subScoringSystem hS u σ) m' else 0) =
              ∑ m : { m : matchVertices S // reachingPlayers S m.1 ⊆ reachingPlayers S u },
                (if B₀ m.1.1 = C m.1.1 then σ m.1 else 0) :=
            Fintype.sum_equiv eSub _ _ fun _ ↦ by
              simp [eSub, subScoringSystem, Bracket.restrictSubtournament, Subtype.ext_iff]
          have h2 :
              ∑ m ∈ (Finset.univ : Finset (matchVertices S)).filter
                  (fun m ↦ ¬ ¬ (reachingPlayers S m.1 ⊆ reachingPlayers S u)),
                (if B₀ m.1 = C m.1 then σ m else 0) =
              ∑ m : { m : matchVertices S // reachingPlayers S m.1 ⊆ reachingPlayers S u },
                (if B₀ m.1.1 = C m.1.1 then σ m.1 else 0) :=
            Finset.sum_subtype _ (fun m ↦ by simp)
              (fun m : matchVertices S ↦ if B₀ m.1 = C m.1 then σ m else 0)
          conv_rhs => rw [score_def, Finset.sum_filter]
          rw [h2, ← h1]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          split_ifs <;> simp_all
  have hout_eq : ∀ B₀ ∈ ℬ, outsideScore B₀ B = outsideScore B₀ B' := by
    intro B₀ hB₀
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hnot_sub : ¬ (reachingPlayers S m.1 ⊆ reachingPlayers S u) :=
      (Finset.mem_filter.mp hm).2
    have hB₀_out : B₀ m.1 ∉ reachingPlayers S u := hb B₀ hB₀ m.1 m.2 hnot_sub
    have hiff : B₀ m.1 = B m.1 ↔ B₀ m.1 = B' m.1 := by
      simpa only [eq_comm] using
        hc B B' hall_eq (B₀ m.1) (B₀.apply_mem_players m.1) hB₀_out m.1 m.2
    simp only [hiff]
  have hsub_scores : ∀ B₀ ∈ ℬ,
      score (subScoringSystem hS u σ)
        (B₀.restrictSubtournament hS u) (B.restrictSubtournament hS u) =
      score (subScoringSystem hS u σ)
        (B₀.restrictSubtournament hS u) (B'.restrictSubtournament hS u) := by
    intro B₀ hB₀
    have h1 := hall_eq B₀ hB₀
    rw [hscore_split B₀ B, hscore_split B₀ B', hout_eq B₀ hB₀] at h1
    exact add_left_cancel h1
  have hrest_eq : B.restrictSubtournament hS u = B'.restrictSubtournament hS u := by
    by_contra hne_sub
    obtain ⟨Btilde, ⟨B₀, hB₀, rfl⟩, hsc⟩ := ha (B.restrictSubtournament hS u) (Ne.symm hne_sub)
    exact hsc (hsub_scores B₀ hB₀)
  let diffVerts : Finset V := Finset.univ.filter fun v ↦ B v ≠ B' v
  have hdiff_ne : diffVerts.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext v
    by_contra hv
    have : v ∈ diffVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Ne.symm hv⟩
    rw [hemp] at this; exact Finset.notMem_empty v this
  obtain ⟨x, hx_mem, hx_min⟩ :=
    Finset.exists_min_image diffVerts (fun v ↦ (reachingPlayers S v).card) hdiff_ne
  have hBx_ne : B x ≠ B' x := (Finset.mem_filter.mp hx_mem).2
  have hx_ns : ¬ S.IsSource x := fun hs ↦ hBx_ne ((B.map_source hs).trans (B'.map_source hs).symm)
  have hx_match : x ∈ matchVertices S := mem_matchVertices_iff.mpr hx_ns
  have hx_out : ¬ (reachingPlayers S x ⊆ reachingPlayers S u) := by
    intro hsub
    have := congrArg (fun C : Bracket (subtournament S u) ↦ (C ⟨x, hsub⟩).1) hrest_eq
    exact hBx_ne this
  have hBx_in : B x ∈ reachingPlayers S u := by
    by_contra hnot
    exact hBx_ne ((hc B B' hall_eq (B x) (B.apply_mem_players x) hnot x hx_match).mp rfl).symm
  have hB'x_in : B' x ∈ reachingPlayers S u := by
    by_contra hnot
    exact hBx_ne ((hc B B' hall_eq (B' x) (B'.apply_mem_players x) hnot x hx_match).mpr rfl)
  obtain ⟨v, hvx, hBv⟩ := B.exists_adj_apply_eq hx_ns
  obtain ⟨v', hv'x, hB'v'⟩ := B'.exists_adj_apply_eq hx_ns
  have hv_bad : ¬ Disjoint (reachingPlayers S v) (reachingPlayers S u) :=
    Finset.not_disjoint_iff.mpr
      ⟨B x, hBv ▸ hS.bracket_apply_mem_reachingPlayers B v, hBx_in⟩
  have hv'_bad : ¬ Disjoint (reachingPlayers S v') (reachingPlayers S u) :=
    Finset.not_disjoint_iff.mpr
      ⟨B' x, hB'v' ▸ hS.bracket_apply_mem_reachingPlayers B' v', hB'x_in⟩
  have hvv' : v = v' := by
    have hcard1 := hS.card_inNeighbors_inter_reachingPlayers_le_one u hx_match hx_out
    rw [Finset.card_le_one] at hcard1
    refine hcard1 v ?_ v' ?_
    · exact (@Finset.mem_filter V _ (Classical.decPred _) _ _).mpr
        ⟨mem_inNeighbors_iff.mpr hvx, hv_bad⟩
    · exact (@Finset.mem_filter V _ (Classical.decPred _) _ _).mpr
        ⟨mem_inNeighbors_iff.mpr hv'x, hv'_bad⟩
  subst hvv'
  have hv_diff : v ∈ diffVerts :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun heq ↦ hBx_ne (hBv.trans (heq.trans hB'v'.symm))⟩
  have hlt := Finset.card_lt_card (hS.reachingPlayers_ssubset_of_adj hvx)
  exact Nat.not_lt.mpr (hx_min v hv_diff) hlt

include hS in
theorem exists_disjoint_inNeighbor (u : V) {x : V} (hx : x ∈ matchVertices S)
    (hx_out : ¬ (reachingPlayers S x ⊆ reachingPlayers S u)) :
    ∃ v ∈ inNeighbors S x, Disjoint (reachingPlayers S v) (reachingPlayers S u) := by
  classical
  let bad := (inNeighbors S x).filter
    fun v ↦ ¬ Disjoint (reachingPlayers S v) (reachingPlayers S u)
  have hbad_le : bad.card ≤ 1 := by
    convert hS.card_inNeighbors_inter_reachingPlayers_le_one u hx hx_out
  have hin_ge : 2 ≤ (inNeighbors S x).card := hS.two_le_card_inNeighbors_of_mem_matchVertices hx
  have hdiff_pos : 0 < ((inNeighbors S x) \ bad).card := by
    have hsub : bad ⊆ inNeighbors S x := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff_pos
  obtain ⟨hv_in, hv_not_bad⟩ := Finset.mem_sdiff.mp hv
  refine ⟨v, hv_in, ?_⟩
  by_contra hnd
  exact hv_not_bad (Finset.mem_filter.mpr ⟨hv_in, hnd⟩)

/-- Auxiliary well-founded recursion for `liftBracket`. -/
noncomputable def liftBracketAux (u : V) (Btilde : Bracket (subtournament S u)) : V → V :=
  hS.wf_transGen.fix fun x rec ↦
    @dite _ (reachingPlayers S x ⊆ reachingPlayers S u) (Classical.propDecidable _)
      (fun hsub ↦ (Btilde ⟨x, hsub⟩).1)
      (fun hnot_sub ↦
        @dite _ (S.IsSource x) (Classical.propDecidable _)
          (fun _ ↦ x)
          (fun hns ↦
            have hex := hS.exists_disjoint_inNeighbor u (mem_matchVertices_iff.mpr hns) hnot_sub
            let v := Classical.choose hex
            rec v (.single (mem_inNeighbors_iff.mp (Classical.choose_spec hex).1))))

theorem liftBracketAux_of_subset (u : V) (Btilde : Bracket (subtournament S u)) {x : V}
    (hsub : reachingPlayers S x ⊆ reachingPlayers S u) :
    hS.liftBracketAux u Btilde x = (Btilde ⟨x, hsub⟩).1 := by
  unfold liftBracketAux; rw [hS.wf_transGen.fix_eq]; simp [hsub]

theorem liftBracketAux_of_not_subset_source (u : V) (Btilde : Bracket (subtournament S u))
    {x : V} (hnot : ¬ (reachingPlayers S x ⊆ reachingPlayers S u)) (hs : S.IsSource x) :
    hS.liftBracketAux u Btilde x = x := by
  unfold liftBracketAux; rw [hS.wf_transGen.fix_eq]; simp [hnot, hs]

theorem liftBracketAux_of_not_subset_match (u : V) (Btilde : Bracket (subtournament S u))
    {x : V} (hnot : ¬ (reachingPlayers S x ⊆ reachingPlayers S u)) (hns : ¬ S.IsSource x) :
    ∃ v ∈ inNeighbors S x, Disjoint (reachingPlayers S v) (reachingPlayers S u) ∧
      hS.liftBracketAux u Btilde x = hS.liftBracketAux u Btilde v := by
  have hex := hS.exists_disjoint_inNeighbor u (mem_matchVertices_iff.mpr hns) hnot
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  unfold liftBracketAux; rw [hS.wf_transGen.fix_eq]; simp [hnot, hns]

/-- **Lemma 5.4**: Lift a bracket `Btilde` on `S_u`
to a bracket `Bhat` on `S` agreeing with `Btilde` on `S_u` and avoiding `P(u)` outside `S_u`.
-/
noncomputable def liftBracket (u : V) (Btilde : Bracket (subtournament S u)) : Bracket S where
  toFun := hS.liftBracketAux u Btilde
  isSource_apply' x := by
    induction x using hS.wf_transGen.induction with
    | h x ih =>
      by_cases hsub : reachingPlayers S x ⊆ reachingPlayers S u
      · rw [hS.liftBracketAux_of_subset u Btilde hsub]
        exact (subtournament_isSource_iff S u (Btilde ⟨x, hsub⟩)).mp
          (Btilde.isSource_apply ⟨x, hsub⟩)
      · by_cases hs : S.IsSource x
        · rw [hS.liftBracketAux_of_not_subset_source u Btilde hsub hs]; exact hs
        · obtain ⟨v, hv_in, _, heq⟩ := hS.liftBracketAux_of_not_subset_match u Btilde hsub hs
          rw [heq]; exact ih v (.single (mem_inNeighbors_iff.mp hv_in))
  map_source' x hx := by
    by_cases hsub : reachingPlayers S x ⊆ reachingPlayers S u
    · rw [hS.liftBracketAux_of_subset u Btilde hsub]
      have hsrc_sub : (subtournament S u).IsSource ⟨x, hsub⟩ :=
        (subtournament_isSource_iff S u ⟨x, hsub⟩).mpr hx
      exact congrArg Subtype.val (Btilde.map_source hsrc_sub)
    · exact hS.liftBracketAux_of_not_subset_source u Btilde hsub hx
  exists_adj_apply_eq' x hx := by
    by_cases hsub : reachingPlayers S x ⊆ reachingPlayers S u
    · have hns_sub : ¬ (subtournament S u).IsSource ⟨x, hsub⟩ := by
        rwa [subtournament_isSource_iff S u ⟨x, hsub⟩]
      obtain ⟨w, hwx, heq⟩ := Btilde.exists_adj_apply_eq hns_sub
      refine ⟨w.1, (subtournament_adj _ _).mp hwx, ?_⟩
      rw [hS.liftBracketAux_of_subset u Btilde hsub, hS.liftBracketAux_of_subset u Btilde w.2]
      exact congrArg Subtype.val heq
    · obtain ⟨v, hv_in, _, heq⟩ := hS.liftBracketAux_of_not_subset_match u Btilde hsub hx
      exact ⟨v, mem_inNeighbors_iff.mp hv_in, heq⟩

include hS in
theorem restrictSubtournament_liftBracket (u : V) (Btilde : Bracket (subtournament S u)) :
    (hS.liftBracket u Btilde).restrictSubtournament hS u = Btilde := by
  ext v; exact hS.liftBracketAux_of_subset u Btilde v.2

include hS in
theorem liftBracket_apply_notMem_of_not_subset (u : V) (Btilde : Bracket (subtournament S u))
    {x : V} (hnot : ¬ (reachingPlayers S x ⊆ reachingPlayers S u)) :
    hS.liftBracket u Btilde x ∉ reachingPlayers S u := by
  by_cases hs : S.IsSource x
  · change hS.liftBracketAux u Btilde x ∉ reachingPlayers S u
    rw [hS.liftBracketAux_of_not_subset_source u Btilde hnot hs]
    intro hxu; apply hnot
    rw [reachingPlayers_of_isSource hs, Finset.singleton_subset_iff]; exact hxu
  · obtain ⟨v, _, hdisj, heq⟩ := hS.liftBracketAux_of_not_subset_match u Btilde hnot hs
    change hS.liftBracketAux u Btilde x ∉ reachingPlayers S u
    rw [heq]
    exact Finset.disjoint_left.mp hdisj
      (hS.bracket_apply_mem_reachingPlayers (hS.liftBracket u Btilde) v)

include hS in
/-- **Lemma 5.4 (modification stability)**: Modifying `liftBracket hS u Btilde` by any player
`c ∈ P(S) \ P(u)` preserves both the restriction to `S_u` and the avoidance of `P(u)` outside `S_u`.
-/
theorem restrictSubtournament_modifyBracket_liftBracket (u : V)
    (Btilde : Bracket (subtournament S u)) {c : V} (hc : c ∈ players S)
    (hcu : c ∉ reachingPlayers S u) :
    (modifyBracket S (hS.liftBracket u Btilde) c hc).restrictSubtournament hS u = Btilde := by
  ext v
  simp only [Bracket.restrictSubtournament_apply]
  have hcv : c ∉ reachingPlayers S v.1 := fun h ↦ hcu (v.2 h)
  rw [modifyBracket_apply_of_notMem hc hcv]
  exact hS.liftBracketAux_of_subset u Btilde v.2

include hS in
theorem modifyBracket_liftBracket_apply_notMem_of_not_subset (u : V)
    (Btilde : Bracket (subtournament S u)) {c : V} (hc : c ∈ players S)
    (hcu : c ∉ reachingPlayers S u) {x : V}
    (hnot : ¬ (reachingPlayers S x ⊆ reachingPlayers S u)) :
    modifyBracket S (hS.liftBracket u Btilde) c hc x ∉ reachingPlayers S u := by
  by_cases hcx : c ∈ reachingPlayers S x
  · rwa [modifyBracket_apply_of_mem hc hcx]
  · rw [modifyBracket_apply_of_notMem hc hcx]
    exact hS.liftBracket_apply_notMem_of_not_subset u Btilde hnot

end IsSingleEliminationTournament
end BracketLifting

/-! ## Section 3: Distinct Subset Sums & Tightness of Theorem 3 (Lemmas 5.5–5.6, Theorem 3) -/

section Tightness
variable {V : Type*} [Fintype V]

/-- A scoring system `σ` has *distinct subset sums* if `∑_{x ∈ M} σ(x) = ∑_{x ∈ M'} σ(x)`
implies `M = M'`. -/
def HasDistinctSubsetSums {D : Digraph V} (σ : ScoringSystem D) : Prop :=
  ∀ M M' : Finset (matchVertices D), ∑ x ∈ M, σ x = ∑ x ∈ M', σ x → M = M'

private lemma sum_two_pow_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_two_pow_fin_injective :
    ∀ {n : ℕ} {S T : Finset (Fin n)},
      (∑ i ∈ S, 2 ^ i.1) = (∑ i ∈ T, 2 ^ i.1) → S = T
  | 0, S, T, _ => by
    ext i; exact Fin.elim0 i
  | n + 1, S, T, heq => by
    classical
    let last : Fin (n + 1) := Fin.last n
    have hlt_last : ∀ U : Finset (Fin (n + 1)), last ∉ U → ∑ i ∈ U, 2 ^ i.1 < 2 ^ n := by
      intro U hnot
      have himg : (U.image Fin.val) ⊆ Finset.range n := by
        intro k hk; obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_range]
        have hne : i.1 ≠ n := fun h ↦ hnot (by convert hiU; exact Fin.ext h.symm)
        omega
      calc ∑ i ∈ U, 2 ^ i.1
          = ∑ k ∈ U.image Fin.val, 2 ^ k := by
            rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
        _ ≤ ∑ k ∈ Finset.range n, 2 ^ k := Finset.sum_le_sum_of_subset himg
        _ < 2 ^ n := sum_two_pow_lt n
    by_cases hS : last ∈ S <;> by_cases hT : last ∈ T
    · have hS' := Finset.add_sum_erase S (fun i : Fin (n + 1) ↦ 2 ^ i.1) hS
      have hT' := Finset.add_sum_erase T (fun i : Fin (n + 1) ↦ 2 ^ i.1) hT
      have herase : ∑ i ∈ S.erase last, 2 ^ i.1 = ∑ i ∈ T.erase last, 2 ^ i.1 := by
        change 2 ^ n + ∑ i ∈ S.erase last, 2 ^ i.1 = ∑ x ∈ S, 2 ^ x.1 at hS'
        change 2 ^ n + ∑ i ∈ T.erase last, 2 ^ i.1 = ∑ x ∈ T, 2 ^ x.1 at hT'
        omega
      let S₀ : Finset (Fin n) := (S.erase last).biUnion fun i ↦
        if h : i.1 < n then {⟨i.1, h⟩} else ∅
      let T₀ : Finset (Fin n) := (T.erase last).biUnion fun i ↦
        if h : i.1 < n then {⟨i.1, h⟩} else ∅
      have hmapS : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = S.erase last := by
        ext i
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_erase, S₀]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, ⟨k, ⟨hk_ne, hkS⟩, hk_mem⟩, rfl⟩
          split_ifs at hk_mem with hlt
          · rw [Finset.mem_singleton] at hk_mem; subst hk_mem
            exact ⟨hk_ne, hkS⟩
          · exact False.elim (Finset.notMem_empty j hk_mem)
        · rintro ⟨hi_ne, hiS⟩
          have hlt : i.1 < n := by
            have := i.2; have : i.1 ≠ n := fun h ↦ hi_ne (Fin.ext h); omega
          refine ⟨⟨i.1, hlt⟩, ⟨i, ⟨hi_ne, hiS⟩, ?_⟩, Fin.ext rfl⟩
          simp [hlt]
      have hmapT : T₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = T.erase last := by
        ext i
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_erase, T₀]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, ⟨k, ⟨hk_ne, hkT⟩, hk_mem⟩, rfl⟩
          split_ifs at hk_mem with hlt
          · rw [Finset.mem_singleton] at hk_mem; subst hk_mem
            exact ⟨hk_ne, hkT⟩
          · exact False.elim (Finset.notMem_empty j hk_mem)
        · rintro ⟨hi_ne, hiT⟩
          have hlt : i.1 < n := by
            have := i.2; have : i.1 ≠ n := fun h ↦ hi_ne (Fin.ext h); omega
          refine ⟨⟨i.1, hlt⟩, ⟨i, ⟨hi_ne, hiT⟩, ?_⟩, Fin.ext rfl⟩
          simp [hlt]
      have hsum₀ : ∑ j ∈ S₀, 2 ^ j.1 = ∑ j ∈ T₀, 2 ^ j.1 := by
        have h1 : ∑ j ∈ S₀, 2 ^ j.1 = ∑ i ∈ S.erase last, 2 ^ i.1 := by
          rw [← hmapS, Finset.sum_map]; rfl
        have h2 : ∑ j ∈ T₀, 2 ^ j.1 = ∑ i ∈ T.erase last, 2 ^ i.1 := by
          rw [← hmapT, Finset.sum_map]; rfl
        omega
      have hST₀ : S₀ = T₀ := sum_two_pow_fin_injective hsum₀
      have herase_eq : S.erase last = T.erase last := by rw [← hmapS, ← hmapT, hST₀]
      rw [← Finset.insert_erase hS, ← Finset.insert_erase hT, herase_eq]
    · exfalso
      have hge : 2 ^ n ≤ ∑ i ∈ S, 2 ^ i.1 := by
        have := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ 2 ^ i.1)
          (fun _ _ ↦ Nat.zero_le _) hS
        simpa [last] using this
      have hlt := hlt_last T hT; omega
    · exfalso
      have hge : 2 ^ n ≤ ∑ i ∈ T, 2 ^ i.1 := by
        have := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ 2 ^ i.1)
          (fun _ _ ↦ Nat.zero_le _) hT
        simpa [last] using this
      have hlt := hlt_last S hS; omega
    · let S₀ : Finset (Fin n) := S.biUnion fun i ↦ if h : i.1 < n then {⟨i.1, h⟩} else ∅
      let T₀ : Finset (Fin n) := T.biUnion fun i ↦ if h : i.1 < n then {⟨i.1, h⟩} else ∅
      have hmapS : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = S := by
        ext i; simp only [Finset.mem_map, Finset.mem_biUnion, S₀]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, ⟨k, hkS, hk_mem⟩, rfl⟩
          split_ifs at hk_mem with hlt
          · rw [Finset.mem_singleton] at hk_mem; subst hk_mem; exact hkS
          · exact False.elim (Finset.notMem_empty j hk_mem)
        · intro hiS
          have hlt : i.1 < n := by
            have := i.2; have : i.1 ≠ n := fun h ↦ hS (by convert hiS; exact Fin.ext h.symm); omega
          refine ⟨⟨i.1, hlt⟩, ⟨i, hiS, ?_⟩, Fin.ext rfl⟩; simp [hlt]
      have hmapT : T₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = T := by
        ext i; simp only [Finset.mem_map, Finset.mem_biUnion, T₀]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, ⟨k, hkT, hk_mem⟩, rfl⟩
          split_ifs at hk_mem with hlt
          · rw [Finset.mem_singleton] at hk_mem; subst hk_mem; exact hkT
          · exact False.elim (Finset.notMem_empty j hk_mem)
        · intro hiT
          have hlt : i.1 < n := by
            have := i.2; have : i.1 ≠ n := fun h ↦ hT (by convert hiT; exact Fin.ext h.symm); omega
          refine ⟨⟨i.1, hlt⟩, ⟨i, hiT, ?_⟩, Fin.ext rfl⟩; simp [hlt]
      have hsum₀ : ∑ j ∈ S₀, 2 ^ j.1 = ∑ j ∈ T₀, 2 ^ j.1 := by
        have h1 : ∑ j ∈ S₀, 2 ^ j.1 = ∑ i ∈ S, 2 ^ i.1 := by rw [← hmapS, Finset.sum_map]; rfl
        have h2 : ∑ j ∈ T₀, 2 ^ j.1 = ∑ i ∈ T, 2 ^ i.1 := by rw [← hmapT, Finset.sum_map]; rfl
        omega
      have hST₀ : S₀ = T₀ := sum_two_pow_fin_injective hsum₀
      rw [← hmapS, ← hmapT, hST₀]

/-- Every finite digraph admits a scoring system with distinct subset sums (e.g., powers of `2`).
-/
theorem exists_scoringSystem_hasDistinctSubsetSums (D : Digraph V) :
    ∃ σ : ScoringSystem D, HasDistinctSubsetSums σ := by
  classical
  let e : matchVertices D ≃ Fin (Fintype.card (matchVertices D)) :=
    Fintype.equivFin (matchVertices D)
  refine ⟨⟨fun x ↦ (2 : ℝ) ^ (e x).1, fun x ↦ by positivity⟩, fun M M' heq ↦ ?_⟩
  have hnat : ((∑ x ∈ M, 2 ^ (e x).1 : ℕ) : ℝ) = ((∑ x ∈ M', 2 ^ (e x).1 : ℕ) : ℝ) := by
    push_cast; exact heq
  have hnat' : ∑ x ∈ M, 2 ^ (e x).1 = ∑ x ∈ M', 2 ^ (e x).1 := Nat.cast_injective hnat
  have himg : ∑ i ∈ M.map e.toEmbedding, 2 ^ i.1 = ∑ i ∈ M'.map e.toEmbedding, 2 ^ i.1 := by
    simpa [Finset.sum_map] using hnat'
  have hmap_eq : M.map e.toEmbedding = M'.map e.toEmbedding := sum_two_pow_fin_injective himg
  ext x
  have := Finset.ext_iff.mp hmap_eq (e x)
  simpa using this

/-- **Lemma 5.5**: If `σ` has distinct subset sums and
`score_σ(B₀, B) = score_σ(B₀, B')`, then `B₀(x) = B(x) ↔ B₀(x) = B'(x)` for every match `x`. -/
theorem eq_iff_of_score_eq_of_hasDistinctSubsetSums {D : Digraph V} {σ : ScoringSystem D}
    (hdist : HasDistinctSubsetSums σ) {B₀ B B' : Bracket D}
    (hsc : score σ B₀ B = score σ B₀ B') (x : matchVertices D) :
    B₀ x.1 = B x.1 ↔ B₀ x.1 = B' x.1 := by
  classical
  let M : Finset (matchVertices D) := Finset.univ.filter fun m ↦ B₀ m.1 = B m.1
  let M' : Finset (matchVertices D) := Finset.univ.filter fun m ↦ B₀ m.1 = B' m.1
  have hM : M = M' := hdist M M' (by simpa [score_def, M, M'] using hsc)
  have hx := Finset.ext_iff.mp hM x
  simpa [M, M'] using hx

theorem HasDistinctSubsetSums.subScoringSystem {W : Type*} [Fintype W] {S : Digraph W}
    (hS : IsSingleEliminationTournament S) {σ : ScoringSystem S}
    (hdist : HasDistinctSubsetSums σ) (u : W) :
    HasDistinctSubsetSums (subScoringSystem hS u σ) := by
  intro M M' heq
  let emb : matchVertices (subtournament S u) ↪ matchVertices S :=
    ⟨fun m ↦ ⟨m.1.1, (subtournament_mem_matchVertices_iff S u m.1).mp m.2⟩,
      fun m₁ m₂ h ↦ by ext; exact congrArg (fun x : matchVertices S ↦ x.1) h⟩
  have hmap : ∑ x ∈ M.map emb, σ x = ∑ x ∈ M'.map emb, σ x := by
    simp only [Finset.sum_map]
    convert heq using 2 <;> rfl
  have hmap_eq := hdist (M.map emb) (M'.map emb) hmap
  ext x
  have := Finset.ext_iff.mp hmap_eq (emb x)
  simpa using this

/-- **Lemma 5.6**: If `σ` has distinct subset sums, then
`dim(S, σ) = max_{x ∈ M(S)} (|P(x)| - max_{u ∈ N⁻(x)} |P(u)|)`. -/
theorem metricDim_eq_maxPlayerGap_of_hasDistinctSubsetSums :
    ∀ {n : ℕ} {W : Type*} [Fintype W] {S : Digraph W}
      (hS : IsSingleEliminationTournament S) {σ : ScoringSystem S},
      Fintype.card W = n → HasDistinctSubsetSums σ → metricDim S σ = maxPlayerGap hS := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ S hS σ hcard hdist
    refine le_antisymm ?_ (maxPlayerGap_le_metricDim hS σ)
    by_cases h2 : 2 ≤ (players S).card
    · classical
      have hz_m : hS.sink ∈ matchVertices S := by
        rw [mem_matchVertices_iff]
        intro hs
        have h1 := hS.reachingPlayers_sink
        rw [reachingPlayers_of_isSource hs] at h1
        rw [← h1] at h2
        simp at h2
      obtain ⟨w, hw_in, hw_max⟩ := Finset.exists_max_image (inNeighbors S hS.sink)
        (fun u ↦ (reachingPlayers S u).card)
        (mem_matchVertices_iff_inNeighbors_nonempty.mp hz_m)
      have hw_ne : w ≠ hS.sink := fun h ↦
        hS.isAcyclic.isLoopless hS.sink (by have := mem_inNeighbors_iff.mp hw_in; rwa [h] at this)
      have hcard_w : Fintype.card (SubtournamentVertex S w) < n :=
        hcard ▸ hS.card_subtournamentVertex_lt_of_ne_sink hw_ne
      let hSw := hS.isSingleEliminationTournament_subtournament w
      let σw := subScoringSystem hS w σ
      have hdim_w : metricDim (subtournament S w) σw = maxPlayerGap hSw :=
        ih (Fintype.card (SubtournamentVertex S w)) hcard_w hSw rfl (hdist.subScoringSystem hS w)
      have hgap_w_le : maxPlayerGap hSw ≤ maxPlayerGap hS := by
        rw [maxPlayerGap_le_iff]; intro y
        let yS : matchVertices S := ⟨y.1.1, (subtournament_mem_matchVertices_iff S w y.1).mp y.2⟩
        have hy_gap : vertexPlayerGap hSw y = vertexPlayerGap hS yS := by
          rw [vertexPlayerGap_def, vertexPlayerGap_def,
            subtournament_card_reachingPlayers S w y.1]
          congr 1
          have hmap := subtournament_map_inNeighbors S w y.1
          have hsup :
              Finset.sup' (inNeighbors (subtournament S w) y.1)
                (mem_matchVertices_iff_inNeighbors_nonempty.mp y.2)
                (fun u ↦ (reachingPlayers (subtournament S w) u).card) =
              Finset.sup'
                ((inNeighbors (subtournament S w) y.1).map (Function.Embedding.subtype _))
                (Finset.Nonempty.map (mem_matchVertices_iff_inNeighbors_nonempty.mp y.2))
                (fun u ↦ (reachingPlayers S u).card) := by
            rw [Finset.sup'_map]
            exact Finset.sup'_congr _ rfl fun u _ ↦ subtournament_card_reachingPlayers S w u
          rw [hsup]
          exact Finset.sup'_congr _ hmap fun _ _ ↦ rfl
        rw [hy_gap]; exact vertexPlayerGap_le_maxPlayerGap hS yS
      have hcompl_le : ((players S) \ reachingPlayers S w).card ≤ maxPlayerGap hS := by
        have hsub_w : reachingPlayers S w ⊆ players S := reachingPlayers_subset_players S w
        have hcard_diff :
            ((players S) \ reachingPlayers S w).card =
              (reachingPlayers S hS.sink).card - (reachingPlayers S w).card := by
          rw [hS.reachingPlayers_sink, Finset.card_sdiff_of_subset hsub_w]
        have hsup_eq :
            Finset.sup' (inNeighbors S hS.sink)
              (mem_matchVertices_iff_inNeighbors_nonempty.mp hz_m)
              (fun u ↦ (reachingPlayers S u).card) = (reachingPlayers S w).card :=
          le_antisymm (Finset.sup'_le _ _ fun u hu ↦ hw_max u hu)
            (Finset.le_sup' (fun u ↦ (reachingPlayers S u).card) hw_in)
        have hle_gap :
            (reachingPlayers S hS.sink).card - (reachingPlayers S w).card =
              vertexPlayerGap hS ⟨hS.sink, hz_m⟩ := by
          rw [vertexPlayerGap_def]
          change (reachingPlayers S hS.sink).card - (reachingPlayers S w).card =
            (reachingPlayers S hS.sink).card -
              Finset.sup' (inNeighbors S hS.sink) _ (fun u ↦ (reachingPlayers S u).card)
          rw [hsup_eq]
        exact hcard_diff ▸ hle_gap ▸ vertexPlayerGap_le_maxPlayerGap hS ⟨hS.sink, hz_m⟩
      have hr_pos : 1 ≤ maxPlayerGap hS := by
        have hsub_w : reachingPlayers S w ⊂ reachingPlayers S hS.sink :=
          hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hw_in)
        have hlt_w := Finset.card_lt_card hsub_w
        have hsub_w' : reachingPlayers S w ⊆ players S := reachingPlayers_subset_players S w
        have hdiff_pos : 1 ≤ ((players S) \ reachingPlayers S w).card := by
          rw [Finset.card_sdiff_of_subset hsub_w', ← hS.reachingPlayers_sink]; omega
        exact hdiff_pos.trans hcompl_le
      let r := maxPlayerGap hS
      obtain ⟨ℬw₀, hℬw₀_card, hℬw₀_res⟩ := metricDim_spec (subtournament S w) σw
      let ℬw : Finset (Bracket (subtournament S w)) :=
        if ℬw₀.Nonempty then ℬw₀ else {Classical.choice hSw.nonempty_bracket}
      have hℬw_pos : 1 ≤ ℬw.card := by
        dsimp [ℬw]; split_ifs with hne
        · exact Finset.card_pos.mpr hne
        · simp
      have hℬw_le : ℬw.card ≤ r := by
        dsimp [ℬw]; split_ifs with hne
        · rw [hℬw₀_card, hdim_w]; exact hgap_w_le
        · simpa using hr_pos
      have hℬw_res : IsResolvingSet σw (ℬw : Set (Bracket (subtournament S w))) := by
        dsimp [ℬw]; split_ifs with hne
        · exact hℬw₀_res
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
          exact hℬw₀_res.mono (by simp)
      let Pout : Finset W := (players S) \ reachingPlayers S w
      have hPout_le : Pout.card ≤ r := hcompl_le
      have hPout_pos : 1 ≤ Pout.card := by
        have hsub_w : reachingPlayers S w ⊂ reachingPlayers S hS.sink :=
          hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hw_in)
        have hlt_w := Finset.card_lt_card hsub_w
        have hsub_w' : reachingPlayers S w ⊆ players S := reachingPlayers_subset_players S w
        dsimp [Pout]; rw [Finset.card_sdiff_of_subset hsub_w', ← hS.reachingPlayers_sink]; omega
      let e₁ : ℬw ≃ Fin ℬw.card := Finset.equivFin ℬw
      let e₂ : Pout ≃ Fin Pout.card := Finset.equivFin Pout
      let f : Fin r → Bracket (subtournament S w) :=
        fun i ↦ (e₁.symm ⟨min i.1 (ℬw.card - 1), by omega⟩).1
      let g : Fin r → Pout :=
        fun i ↦ e₂.symm ⟨min i.1 (Pout.card - 1), by omega⟩
      let Bfam : Fin r → Bracket S := fun i ↦
        modifyBracket S (hS.liftBracket w (f i)) (g i).1 (Finset.mem_sdiff.mp (g i).2).1
      let ℬ : Finset (Bracket S) := Finset.univ.image Bfam
      have hℬ_res : IsResolvingSet σ (ℬ : Set (Bracket S)) := by
        refine hS.isResolvingSet_of_subtournament_lifting (u := w) ?_ ?_ ?_
        · refine hℬw_res.mono fun Btilde hBt ↦ ?_
          obtain ⟨j, hj⟩ := e₁.symm.surjective ⟨Btilde, Finset.mem_coe.mp hBt⟩
          have hj_lt := j.2
          let i : Fin r := ⟨j.1, by omega⟩
          have hfi : f i = Btilde := by
            have hmin : min i.1 (ℬw.card - 1) = j.1 := by dsimp [i]; omega
            have hidx : (⟨min i.1 (ℬw.card - 1), by omega⟩ : Fin ℬw.card) = j := Fin.ext hmin
            dsimp only [f]; rw [hidx, hj]
          refine ⟨Bfam i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), ?_⟩
          dsimp only [Bfam]; rw [hfi]
          exact hS.restrictSubtournament_modifyBracket_liftBracket w Btilde
            (Finset.mem_sdiff.mp (g i).2).1 (Finset.mem_sdiff.mp (g i).2).2
        · intro B₀ hB₀ x _ hx_out
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₀)
          exact hS.modifyBracket_liftBracket_apply_notMem_of_not_subset w (f i)
            (Finset.mem_sdiff.mp (g i).2).1 (Finset.mem_sdiff.mp (g i).2).2 hx_out
        · intro B B' hsc a ha hau x hx_m
          have ha_out : a ∈ Pout := Finset.mem_sdiff.mpr ⟨ha, hau⟩
          obtain ⟨j, hj⟩ := e₂.symm.surjective ⟨a, ha_out⟩
          have hj_lt := j.2
          let i : Fin r := ⟨j.1, by omega⟩
          have hgi : (g i).1 = a := by
            have hmin : min i.1 (Pout.card - 1) = j.1 := by dsimp [i]; omega
            have hidx : (⟨min i.1 (Pout.card - 1), by omega⟩ : Fin Pout.card) = j := Fin.ext hmin
            dsimp only [g]; rw [hidx, hj]
          have hBfam_mem : Bfam i ∈ (ℬ : Set (Bracket S)) :=
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          have hiff := eq_iff_of_score_eq_of_hasDistinctSubsetSums hdist (hsc (Bfam i) hBfam_mem)
            ⟨x, hx_m⟩
          by_cases hax : a ∈ reachingPlayers S x
          · have hval_i : Bfam i x = a := by
              have h1 := modifyBracket_apply_of_mem (B := hS.liftBracket w (f i))
                (Finset.mem_sdiff.mp (g i).2).1 (u := x) (by rwa [hgi])
              exact h1.trans hgi
            rw [hval_i] at hiff
            exact ⟨fun h ↦ (hiff.mp h.symm).symm, fun h ↦ (hiff.mpr h.symm).symm⟩
          · refine iff_of_false ?_ ?_
            · intro hBx; exact hax (hBx ▸ hS.bracket_apply_mem_reachingPlayers B x)
            · intro hB'x; exact hax (hB'x ▸ hS.bracket_apply_mem_reachingPlayers B' x)
      exact (metricDim_le_of_isResolvingSet hℬ_res).trans
        (Finset.card_image_le.trans (by simp [r]))
    · have hempty : matchVertices S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact h2 (hS.matchVertices_nonempty_iff_two_le_card_players.mp ⟨x, hx⟩)
      have hgap0 : maxPlayerGap hS = 0 := by
        rw [Nat.eq_zero_of_le_zero ((maxPlayerGap_le_iff hS 0).mpr fun x ↦ by
          exfalso
          have hx : x.1 ∈ matchVertices S := x.2
          rw [Finset.eq_empty_iff_forall_notMem] at hempty
          exact hempty x.1 hx)]
      have hsub_br : Subsingleton (Bracket S) := ⟨fun B B' ↦ by
        ext v
        exact Finset.card_le_one.mp (by omega : (players S).card ≤ 1)
          _ (B.apply_mem_players v) _ (B'.apply_mem_players v)⟩
      have hemp_res : IsResolvingSet σ ((∅ : Finset (Bracket S)) : Set (Bracket S)) :=
        fun B B' hne ↦ absurd (Subsingleton.elim B' B) hne
      rw [hgap0]
      exact (metricDim_le_of_isResolvingSet hemp_res).trans (by simp)

/-- **Theorem 3 (lower bound)**: For every single-elimination tournament
`S` and any scoring system `σ`, `dim(S, σ) ≥ max_{x ∈ M(S)} (|P(x)| - max_{u ∈ N⁻(x)} |P(u)|)`.
-/
theorem metricDim_ge_maxPlayerGap {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (σ : ScoringSystem S) : maxPlayerGap hS ≤ metricDim S σ :=
  maxPlayerGap_le_metricDim hS σ

/-- **Theorem 3 (tightness)**: For every single-elimination tournament
`S`, there exists a scoring system `σ` achieving equality in the lower bound. -/
theorem exists_scoringSystem_metricDim_eq_maxPlayerGap {S : Digraph V}
    (hS : IsSingleEliminationTournament S) :
    ∃ σ : ScoringSystem S, metricDim S σ = maxPlayerGap hS := by
  obtain ⟨σ, hdist⟩ := exists_scoringSystem_hasDistinctSubsetSums S
  exact ⟨σ, metricDim_eq_maxPlayerGap_of_hasDistinctSubsetSums hS rfl hdist⟩

end Tightness
end Papers.arxiv_2602_06950
