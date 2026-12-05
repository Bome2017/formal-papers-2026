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

public import Papers.arxiv_2602_06950.FavoriteTeam

/-!
# Minimum Win Probability `q_min`, Bracket Choice Counting, and Repaired Upper Bound

Formalization of Section 5.4 and the repaired `q_min` resolving-number upper bound from Sam Spiro,
*Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`), together with the product
formulas for choice-constrained brackets and player win counts.

## Main declarations

- **Choice-constrained bracket counting**: `card_filter_univ_eq_one`, `card_filter_univ_eq_card`,
  `bracket_apply_eq_bracketEquivChoice`, `card_bracket_filter_choice`, `winnerCount_eq_prod`,
  `isAcyclic_of_adj_lt`
- **Minimum winning probability & repaired upper bound (`Brackets.tex:821–844`)**:
  `qMin`, `qMin_def`, `winnerCount_pos`, `winProb_pos`, `qMin_pos`, `qMin_le_one`,
  `exists_modifyBracket_eq_iff`, `card_filter_agree_notMem_mul_winnerCount`,
  `card_filter_exists_modifyBracket_mul_winnerCount`,
  `card_le_one_sub_qMin_mul_card_of_not_isResolvingSet`,
  `resolvingNumber_le_one_sub_qMin_mul_card_add_one`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Section 5.4 (`lines 821–844`).

## Formalization Notes

- `Brackets.tex:280, 824, 839–840, 891`: Theorem 4 and Theorem 9 claim
  `res(S, σ) ≤ (1 - q_max) * N`. In the double-counting proof (`lines 838–840`),
  `1 / Pr[R(z) = b] ≤ q_max⁻¹` inverts `Pr[R(z) = b] ≤ q_max` in the wrong direction; the true
  upper bound on `1 / Pr[R(z) = b]` is `q_min⁻¹`, yielding `|ℬ| ≤ (1 - q_min) * N` for every
  non-resolving set `ℬ` and `res(S, σ) ≤ (1 - q_min) * N + 1`.
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Repaired `q_min` Upper Bound & Double Counting (`Brackets.tex:821–844`) -/

section RepairedUpperBound
variable {V : Type*} [Fintype V]

/-- Finite digraphs on `Fin n` whose edges strictly decrease vertex indices are acyclic. -/
theorem isAcyclic_of_adj_lt {n : ℕ} {D : Digraph (Fin n)}
    (hstep : ∀ x y : Fin n, D.Adj x y → y.1 < x.1) : D.IsAcyclic := by
  intro v h
  have htr : ∀ {x y : Fin n}, TransGen D.Adj x y → y.1 < x.1 := fun hp ↦ by
    induction hp with
    | single hxy => exact hstep _ _ hxy
    | tail _ hyz ih => exact Nat.lt_trans (hstep _ _ hyz) ih
  exact Nat.lt_irrefl v.1 (htr h)

/-- Minimum championship probability `q_min = min_{a ∈ P(S)} Pr[R(z) = a]` for a uniformly random
bracket `R`. -/
noncomputable def qMin {S : Digraph V} (hS : IsSingleEliminationTournament S) : ℝ :=
  Finset.inf' (players S) hS.players_nonempty (winProb hS)

lemma qMin_def {S : Digraph V} (hS : IsSingleEliminationTournament S) :
    qMin hS = Finset.inf' (players S) hS.players_nonempty (winProb hS) := by rw [qMin]

theorem qMin_le_winProb {S : Digraph V} (hS : IsSingleEliminationTournament S) {a : V}
    (ha : a ∈ players S) : qMin hS ≤ winProb hS a := by
  rw [qMin_def]; exact Finset.inf'_le (winProb hS) ha

theorem exists_winProb_eq_qMin {S : Digraph V} (hS : IsSingleEliminationTournament S) :
    ∃ a ∈ players S, winProb hS a = qMin hS := by
  rw [qMin_def]
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hS.players_nonempty (winProb hS)
  exact ⟨a, ha, heq.symm⟩

theorem winnerCount_pos {S : Digraph V} (hS : IsSingleEliminationTournament S) {a : V}
    (ha : a ∈ players S) : 0 < winnerCount hS a := by
  classical
  obtain ⟨Bhat⟩ := hS.nonempty_bracket
  let B := modifyBracket S Bhat a ha
  have hmem : B ∈ (@Finset.filter (Bracket S) (fun C ↦ C hS.sink = a)
      (Classical.decPred _) Finset.univ) :=
    (@Finset.mem_filter (Bracket S) _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, modifyBracket_apply_of_mem ha (hS.reachingPlayers_sink.symm ▸ ha)⟩
  rw [winnerCount_def]
  exact Finset.card_pos.mpr ⟨B, hmem⟩

theorem winProb_pos {S : Digraph V} (hS : IsSingleEliminationTournament S) {a : V}
    (ha : a ∈ players S) : 0 < winProb hS a := by
  rw [winProb_def]
  exact div_pos (Nat.cast_pos.mpr (winnerCount_pos hS ha)) (Nat.cast_pos.mpr hS.card_bracket_pos)

theorem qMin_pos {S : Digraph V} (hS : IsSingleEliminationTournament S) : 0 < qMin hS := by
  obtain ⟨a, ha, heq⟩ := exists_winProb_eq_qMin hS
  exact heq ▸ winProb_pos hS ha

theorem winProb_le_one {S : Digraph V} (hS : IsSingleEliminationTournament S) (a : V) :
    winProb hS a ≤ 1 := by
  classical
  rw [winProb_def]
  have hle : winnerCount hS a ≤ Fintype.card (Bracket S) := by
    rw [winnerCount_def]; exact (Finset.card_filter_le _ _).trans Finset.card_univ.le
  exact (div_le_one (Nat.cast_pos.mpr hS.card_bracket_pos)).mpr (Nat.cast_le.mpr hle)

theorem qMin_le_one {S : Digraph V} (hS : IsSingleEliminationTournament S) : qMin hS ≤ 1 := by
  obtain ⟨a, ha⟩ := hS.players_nonempty
  exact (qMin_le_winProb hS ha).trans (winProb_le_one hS a)

lemma card_filter_univ_eq_one {α : Type*} [Fintype α] {P : α → Prop} {a : α}
    (h : ∀ x, P x ↔ x = a) :
    (@Finset.filter α P (Classical.decPred _) Finset.univ).card = 1 := by
  have hs : (@Finset.filter α P (Classical.decPred _) Finset.univ) = {a} := by
    ext x
    simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ,
      true_and, Finset.mem_singleton, h]
  rw [hs, Finset.card_singleton]

lemma card_filter_univ_eq_card {α : Type*} [Fintype α] {P : α → Prop}
    (h : ∀ x, P x) :
    (@Finset.filter α P (Classical.decPred _) Finset.univ).card = Fintype.card α := by
  have hs : (@Finset.filter α P (Classical.decPred _) Finset.univ) = Finset.univ := by
    ext x
    simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ,
      true_and, iff_true]
    exact h x
  rw [hs, Finset.card_univ]

lemma bracket_apply_eq_bracketEquivChoice {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (B : Bracket S) (u : matchVertices S) :
    B u.1 = B (hS.bracketEquivChoice B u).1 := by
  have h1 : hS.bracketOfChoice (hS.bracketEquivChoice B) = B :=
    hS.bracketEquivChoice.symm_apply_apply B
  have h2 := hS.bracketOfChoiceFun_match (hS.bracketEquivChoice B) u
  change (hS.bracketOfChoice (hS.bracketEquivChoice B)) u.1 =
    (hS.bracketOfChoice (hS.bracketEquivChoice B)) (hS.bracketEquivChoice B u).1 at h2
  rwa [h1] at h2

private lemma existsUnique_inNeighbor_of_mem_reachingPlayers {S : Digraph V}
    (hS : IsSingleEliminationTournament S) {b x : V} (hx : x ∈ matchVertices S)
    (hbx : b ∈ reachingPlayers S x) :
    ∃! v : V, v ∈ inNeighbors S x ∧ b ∈ reachingPlayers S v := by
  classical
  have hbi : b ∈ (inNeighbors S x).biUnion (reachingPlayers S) := by
    rwa [← reachingPlayers_eq_biUnion_inNeighbors (mem_matchVertices_iff.mp hx)]
  obtain ⟨v, hv_in, hbv⟩ := Finset.mem_biUnion.mp hbi
  refine ⟨v, ⟨hv_in, hbv⟩, fun v' ⟨hv'_in, hbv'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hv'_in hv_in hne) hbv' hbv

private noncomputable def uniqueInNeighbor {S : Digraph V}
    (hS : IsSingleEliminationTournament S) {b : V} (x : matchVertices S)
    (hbx : b ∈ reachingPlayers S x.1) : { v : V // v ∈ inNeighbors S x.1 } :=
  let h := existsUnique_inNeighbor_of_mem_reachingPlayers hS x.2 hbx
  ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩

private lemma uniqueInNeighbor_mem {S : Digraph V} (hS : IsSingleEliminationTournament S) {b : V}
    (x : matchVertices S) (hbx : b ∈ reachingPlayers S x.1) :
    b ∈ reachingPlayers S (uniqueInNeighbor hS x hbx).1 :=
  (Classical.choose_spec (existsUnique_inNeighbor_of_mem_reachingPlayers hS x.2 hbx)).1.2

private lemma eq_uniqueInNeighbor_of_mem {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {b : V} (x : matchVertices S) (hbx : b ∈ reachingPlayers S x.1)
    {v : { w : V // w ∈ inNeighbors S x.1 }} (hbv : b ∈ reachingPlayers S v.1) :
    v = uniqueInNeighbor hS x hbx :=
  Subtype.ext ((Classical.choose_spec
    (existsUnique_inNeighbor_of_mem_reachingPlayers hS x.2 hbx)).2 v.1 ⟨v.2, hbv⟩)

/-- **Preimage characterization (`Brackets.tex:837`)**: `B ∈ {Bhat_a | a ∈ P(S)}` iff `Bhat`
agrees with `B` on every match `x` not reachable from `B hS.sink`. -/
theorem exists_modifyBracket_eq_iff {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (Bhat B : Bracket S) :
    (∃ (a : V) (ha : a ∈ players S), modifyBracket S Bhat a ha = B) ↔
      ∀ x ∈ matchVertices S, B hS.sink ∉ reachingPlayers S x → Bhat x = B x := by
  constructor
  · rintro ⟨a, ha, rfl⟩ x _ hnot
    have hsink : modifyBracket S Bhat a ha hS.sink = a :=
      modifyBracket_apply_of_mem ha (hS.reachingPlayers_sink.symm ▸ ha)
    rw [hsink] at hnot
    exact (modifyBracket_apply_of_notMem ha hnot).symm
  · intro hagree
    let b := B hS.sink
    have hb : b ∈ players S := B.apply_mem_players hS.sink
    refine ⟨b, hb, ?_⟩; ext u
    by_cases hu : S.IsSource u
    · rw [Bracket.map_source _ hu, Bracket.map_source _ hu]
    · by_cases hbu : b ∈ reachingPlayers S u
      · rw [modifyBracket_apply_of_mem hb hbu]
        have hsub : reachingPlayers S u ⊆ reachingPlayers S hS.sink := by
          rw [hS.reachingPlayers_sink]; exact reachingPlayers_subset_players S u
        exact (hS.bracket_apply_eq_of_reachingPlayers_subset B hbu hsub).symm
      · rw [modifyBracket_apply_of_notMem hb hbu]
        exact hagree u (mem_matchVertices_iff.mpr hu) hbu

private lemma bracketEquivChoice_eq_iff_agree_of_notMem {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (Bhat B : Bracket S) (b : V) :
    (∀ x ∈ matchVertices S, b ∉ reachingPlayers S x → Bhat x = B x) ↔
      ∀ x : matchVertices S, b ∉ reachingPlayers S x.1 →
        hS.bracketEquivChoice Bhat x = hS.bracketEquivChoice B x := by
  constructor
  · intro hagree x hbx
    let v₁ := (hS.bracketEquivChoice Bhat x).1
    let v₂ := (hS.bracketEquivChoice B x).1
    have hv₁x : S.Adj v₁ x.1 := mem_inNeighbors_iff.mp (hS.bracketEquivChoice Bhat x).2
    have hv₂x : S.Adj v₂ x.1 := mem_inNeighbors_iff.mp (hS.bracketEquivChoice B x).2
    have hagree_v₁ : Bhat v₁ = B v₁ := by
      by_cases hv₁s : S.IsSource v₁
      · rw [Bhat.map_source hv₁s, B.map_source hv₁s]
      · exact hagree v₁ (mem_matchVertices_iff.mpr hv₁s)
          (fun h ↦ hbx (reachingPlayers_mono_of_adj hv₁x h))
    have heq_v : B v₁ = B v₂ := by
      calc B v₁ = Bhat v₁ := hagree_v₁.symm
        _ = Bhat x.1 := (bracket_apply_eq_bracketEquivChoice hS Bhat x).symm
        _ = B x.1 := hagree x.1 x.2 hbx
        _ = B v₂ := bracket_apply_eq_bracketEquivChoice hS B x
    exact Subtype.ext (hS.eq_of_adj_of_bracket_eq B hv₁x hv₂x heq_v)
  · intro hcagree x _ hbx
    have hall : ∀ u : V, b ∉ reachingPlayers S u → Bhat u = B u := fun u ↦ by
      induction u using hS.wf_transGen.induction with
      | h u ih =>
        intro hbu
        by_cases hus : S.IsSource u
        · rw [Bhat.map_source hus, B.map_source hus]
        · let um : matchVertices S := ⟨u, mem_matchVertices_iff.mpr hus⟩
          let v := (hS.bracketEquivChoice B um).1
          have hvx : S.Adj v u := mem_inNeighbors_iff.mp (hS.bracketEquivChoice B um).2
          have hBv := ih v (.single hvx) (fun h ↦ hbu (reachingPlayers_mono_of_adj hvx h))
          have heq₁ : Bhat u = Bhat v := by
            have := bracket_apply_eq_bracketEquivChoice hS Bhat um
            rwa [hcagree um hbu] at this
          exact heq₁.trans (hBv.trans (bracket_apply_eq_bracketEquivChoice hS B um).symm)
    exact hall x hbx

private lemma bracket_sink_eq_iff_bracketEquivChoice {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (C : Bracket S) {b : V} (hb : b ∈ players S) :
    C hS.sink = b ↔
      ∀ x : matchVertices S, ∀ hbx : b ∈ reachingPlayers S x.1,
        hS.bracketEquivChoice C x = uniqueInNeighbor hS x hbx := by
  constructor
  · intro hsink x hbx
    have hsub : reachingPlayers S x.1 ⊆ reachingPlayers S hS.sink := by
      rw [hS.reachingPlayers_sink]; exact reachingPlayers_subset_players S x.1
    have hCx : C x.1 = b :=
      hsink ▸ hS.bracket_apply_eq_of_reachingPlayers_subset C (hsink.symm ▸ hbx) hsub
    have hCv : C (hS.bracketEquivChoice C x).1 = b :=
      (bracket_apply_eq_bracketEquivChoice hS C x).symm.trans hCx
    exact eq_uniqueInNeighbor_of_mem hS x hbx (hCv ▸ hS.bracket_apply_mem_reachingPlayers C _)
  · intro hc
    have hall : ∀ u : V, b ∈ reachingPlayers S u → C u = b := fun u ↦ by
      induction u using hS.wf_transGen.induction with
      | h u ih =>
        intro hbu
        by_cases hus : S.IsSource u
        · rw [reachingPlayers_of_isSource hus, Finset.mem_singleton] at hbu
          subst hbu; exact C.map_source hus
        · let um : matchVertices S := ⟨u, mem_matchVertices_iff.mpr hus⟩
          let v := (uniqueInNeighbor hS um hbu).1
          have hvu : S.Adj v u := mem_inNeighbors_iff.mp (uniqueInNeighbor hS um hbu).2
          have hCv : C v = b := ih v (.single hvu) (uniqueInNeighbor_mem hS um hbu)
          have hCu : C u = C v := by
            have := bracket_apply_eq_bracketEquivChoice hS C um; rwa [hc um hbu] at this
          exact hCu.trans hCv
    exact hall hS.sink (hS.reachingPlayers_sink.symm ▸ hb)

/-- Product formula for the number of brackets satisfying independent per-match choice predicates
`Q x` under `bracketEquivChoice`. -/
theorem card_bracket_filter_choice {S : Digraph V}
    (hS : IsSingleEliminationTournament S)
    (Q : (x : matchVertices S) → { v : V // v ∈ inNeighbors S x.1 } → Prop) :
    (@Finset.filter (Bracket S)
      (fun B ↦ ∀ x : matchVertices S, Q x (hS.bracketEquivChoice B x))
      (Classical.decPred _) Finset.univ).card =
      ∏ x : matchVertices S,
        (@Finset.filter { w : V // w ∈ inNeighbors S x.1 }
          (Q x) (Classical.decPred _) Finset.univ).card := by
  classical
  let s := @Finset.filter (Bracket S)
    (fun B ↦ ∀ x : matchVertices S, Q x (hS.bracketEquivChoice B x))
    (Classical.decPred _) Finset.univ
  let e0 : ↥s ≃ { B : Bracket S // ∀ x, Q x (hS.bracketEquivChoice B x) } :=
    Equiv.subtypeEquivRight fun B ↦ by
      simp only [s, (@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ, true_and]
  let e1 : { B : Bracket S // ∀ x, Q x (hS.bracketEquivChoice B x) } ≃
      ((x : matchVertices S) → { v : { w : V // w ∈ inNeighbors S x.1 } // Q x v }) :=
    { toFun := fun B x ↦ ⟨hS.bracketEquivChoice B.1 x, B.2 x⟩
      invFun := fun f ↦ ⟨hS.bracketEquivChoice.symm (fun x ↦ (f x).1), fun x ↦ by
        rw [hS.bracketEquivChoice.apply_symm_apply]; exact (f x).2⟩
      left_inv := fun B ↦ Subtype.ext (hS.bracketEquivChoice.symm_apply_apply B.1)
      right_inv := fun f ↦ by
        funext x; apply Subtype.ext
        exact congrArg (fun g ↦ g x) (hS.bracketEquivChoice.apply_symm_apply (fun y ↦ (f y).1)) }
  let e2 : ((x : matchVertices S) → { v : { w : V // w ∈ inNeighbors S x.1 } // Q x v }) ≃
      ((x : matchVertices S) → ↥(@Finset.filter { w : V // w ∈ inNeighbors S x.1 }
        (Q x) (Classical.decPred _) Finset.univ)) :=
    Equiv.piCongrRight fun x ↦ Equiv.subtypeEquivRight fun v ↦ by
      simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ, true_and]
  change s.card = _
  rw [← Fintype.card_coe, Fintype.card_congr ((e0.trans e1).trans e2), Fintype.card_pi]
  refine Finset.prod_congr rfl fun x _ ↦ Fintype.card_coe _

/-- Product formula `winnerCount hS b = ∏_{x ∈ M(S), b ∉ P(x)} inDegree x`. -/
theorem winnerCount_eq_prod {S : Digraph V} (hS : IsSingleEliminationTournament S)
    {b : V} (hb : b ∈ players S) :
    winnerCount hS b = ∏ x : matchVertices S,
      @ite ℕ (b ∈ reachingPlayers S x.1) (Classical.propDecidable _) 1 (S.inDegree x.1) := by
  classical
  let Q : (x : matchVertices S) → { v : V // v ∈ inNeighbors S x.1 } → Prop :=
    fun x v ↦ ∀ hbx : b ∈ reachingPlayers S x.1, v = uniqueInNeighbor hS x hbx
  have hfilt :
      (@Finset.filter (Bracket S) (fun C ↦ C hS.sink = b) (Classical.decPred _) Finset.univ) =
      (@Finset.filter (Bracket S) (fun C ↦ ∀ x, Q x (hS.bracketEquivChoice C x))
        (Classical.decPred _) Finset.univ) := by
    ext C
    simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ, true_and]
    exact bracket_sink_eq_iff_bracketEquivChoice hS C hb
  rw [winnerCount_def, hfilt, card_bracket_filter_choice]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hbx : b ∈ reachingPlayers S x.1
  · simp only [hbx, ↓reduceIte]
    exact card_filter_univ_eq_one fun v ↦ ⟨fun hv ↦ hv hbx, fun heq _ ↦ heq⟩
  · simp only [hbx, ↓reduceIte]
    rw [card_filter_univ_eq_card (fun _ h ↦ absurd h hbx), Fintype.card_coe, card_inNeighbors]

/-- **Preimage count formula (`Brackets.tex:838`)**: For any bracket `B` with winner `b = B z`,
the number of brackets `Bhat` agreeing with `B` outside `{x ∈ M(S) | b ∈ P(x)}` times
`winnerCount hS b` equals `Fintype.card (Bracket S)`. -/
theorem card_filter_agree_notMem_mul_winnerCount {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (B : Bracket S) :
    (@Finset.filter (Bracket S)
      (fun Bhat ↦ ∀ x ∈ matchVertices S, B hS.sink ∉ reachingPlayers S x → Bhat x = B x)
      (Classical.decPred _) Finset.univ).card * winnerCount hS (B hS.sink) =
      Fintype.card (Bracket S) := by
  classical
  let b := B hS.sink
  have hb : b ∈ players S := B.apply_mem_players hS.sink
  let Q : (x : matchVertices S) → { v : V // v ∈ inNeighbors S x.1 } → Prop :=
    fun x v ↦ b ∉ reachingPlayers S x.1 → v = hS.bracketEquivChoice B x
  have hfilt :
      (@Finset.filter (Bracket S)
        (fun Bhat ↦ ∀ x ∈ matchVertices S, b ∉ reachingPlayers S x → Bhat x = B x)
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter (Bracket S) (fun Bhat ↦ ∀ x, Q x (hS.bracketEquivChoice Bhat x))
        (Classical.decPred _) Finset.univ) := by
    ext Bhat
    simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ, true_and]
    exact bracketEquivChoice_eq_iff_agree_of_notMem hS Bhat B b
  have hpre :
      (@Finset.filter (Bracket S)
        (fun Bhat ↦ ∀ x ∈ matchVertices S, b ∉ reachingPlayers S x → Bhat x = B x)
        (Classical.decPred _) Finset.univ).card =
      ∏ x : matchVertices S,
        @ite ℕ (b ∈ reachingPlayers S x.1) (Classical.propDecidable _) (S.inDegree x.1) 1 := by
    rw [hfilt, card_bracket_filter_choice]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hbx : b ∈ reachingPlayers S x.1
    · simp only [hbx, ↓reduceIte]
      rw [card_filter_univ_eq_card (fun _ h ↦ absurd hbx h), Fintype.card_coe, card_inNeighbors]
    · simp only [hbx, ↓reduceIte]
      exact card_filter_univ_eq_one fun v ↦ ⟨fun hv ↦ hv hbx, fun heq _ ↦ heq⟩
  rw [hpre, winnerCount_eq_prod hS hb, ← Finset.prod_mul_distrib]
  have hprod :
      (∏ x : matchVertices S,
        (@ite ℕ (b ∈ reachingPlayers S x.1) (Classical.propDecidable _) (S.inDegree x.1) 1) *
        (@ite ℕ (b ∈ reachingPlayers S x.1) (Classical.propDecidable _) 1 (S.inDegree x.1))) =
      ∏ x : matchVertices S, S.inDegree x.1 := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hbx : b ∈ reachingPlayers S x.1 <;> simp [hbx]
  rw [hprod, Finset.prod_coe_sort (matchVertices S) (fun x ↦ S.inDegree x),
    ← hS.card_bracket_eq_prod_inDegree]

theorem card_filter_exists_modifyBracket_mul_winnerCount {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (B : Bracket S) :
    (@Finset.filter (Bracket S)
      (fun Bhat ↦ ∃ (a : V) (ha : a ∈ players S), modifyBracket S Bhat a ha = B)
      (Classical.decPred _) Finset.univ).card * winnerCount hS (B hS.sink) =
      Fintype.card (Bracket S) := by
  classical
  have heq :
      (@Finset.filter (Bracket S)
        (fun Bhat ↦ ∃ (a : V) (ha : a ∈ players S), modifyBracket S Bhat a ha = B)
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter (Bracket S)
        (fun Bhat ↦ ∀ x ∈ matchVertices S, B hS.sink ∉ reachingPlayers S x → Bhat x = B x)
        (Classical.decPred _) Finset.univ) := by
    ext Bhat
    simp only [(@Finset.mem_filter _ _ (Classical.decPred _) _ _), Finset.mem_univ, true_and]
    exact exists_modifyBracket_eq_iff hS Bhat B
  rw [heq]
  exact card_filter_agree_notMem_mul_winnerCount hS B

/-- **Double-counting bound (`Brackets.tex:841–843`, `q_min` repair)**: Every non-resolving
finset `ℬ` of brackets has size `|ℬ| ≤ (1 - q_min) * N`. -/
theorem card_le_one_sub_qMin_mul_card_of_not_isResolvingSet {S : Digraph V}
    (hS : IsSingleEliminationTournament S) {σ : ScoringSystem S} {ℬ : Finset (Bracket S)}
    (hnot : ¬ IsResolvingSet σ (ℬ : Set (Bracket S))) :
    (ℬ.card : ℝ) ≤ (1 - qMin hS) * (Fintype.card (Bracket S) : ℝ) := by
  classical
  let pairs : Finset (Bracket S × Bracket S) :=
    Finset.univ.filter fun p ↦
      (∃ (a : V) (ha : a ∈ players S), modifyBracket S p.1 a ha = p.2) ∧ p.2 ∉ ℬ
  have hlower : Fintype.card (Bracket S) ≤ pairs.card := by
    have huniv : (Finset.univ : Finset (Bracket S)) ⊆ pairs.image Prod.fst := by
      intro Bhat _
      by_contra hmiss
      have hsub : { B : Bracket S | ∃ (a : V) (ha : a ∈ players S),
          modifyBracket S Bhat a ha = B } ⊆ (ℬ : Set (Bracket S)) := by
        rintro B ⟨a, ha, rfl⟩
        by_contra hB_mem
        exact hmiss (Finset.mem_image.mpr ⟨(Bhat, modifyBracket S Bhat a ha),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, ha, rfl⟩, hB_mem⟩, rfl⟩)
      have heq_set :
          { B : Bracket S | ∃ (a : V) (ha : a ∈ players S), B = modifyBracket S Bhat a ha } =
          { B : Bracket S | ∃ (a : V) (ha : a ∈ players S), modifyBracket S Bhat a ha = B } := by
        ext B; simp [eq_comm]
      exact hnot ((hS.isResolvingSet_modifyBracket_players σ Bhat).mono (heq_set ▸ hsub))
    calc Fintype.card (Bracket S)
        = (Finset.univ : Finset (Bracket S)).card := Finset.card_univ.symm
      _ ≤ (pairs.image Prod.fst).card := Finset.card_le_card huniv
      _ ≤ pairs.card := Finset.card_image_le
  have hfiber_sum : pairs.card =
      ∑ B ∈ Finset.univ \ ℬ, (pairs.filter fun p ↦ p.2 = B).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
  have hqpos : 0 < qMin hS := qMin_pos hS
  have hupper_each : ∀ B ∈ Finset.univ \ ℬ,
      ((pairs.filter fun p ↦ p.2 = B).card : ℝ) ≤ (qMin hS)⁻¹ := by
    intro B _
    let preB : Finset (Bracket S) := @Finset.filter (Bracket S)
      (fun Bhat ↦ ∃ (a : V) (ha : a ∈ players S), modifyBracket S Bhat a ha = B)
      (Classical.decPred _) Finset.univ
    have hcard_le : (pairs.filter fun p ↦ p.2 = B).card ≤ preB.card := by
      have himg : (pairs.filter fun p ↦ p.2 = B).image Prod.fst ⊆ preB := by
        intro Bhat hmem
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hp_P, hp2⟩ := Finset.mem_filter.mp hp
        have hex := (Finset.mem_filter.mp hp_P).2.1
        rw [hp2] at hex
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hex⟩
      have hinj : Set.InjOn Prod.fst
          ((pairs.filter fun p ↦ p.2 = B) : Set (Bracket S × Bracket S)) := by
        intro p₁ hp₁ p₂ hp₂ hfst
        exact Prod.ext hfst
          ((Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.symm)
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
    have hmul := card_filter_exists_modifyBracket_mul_winnerCount hS B
    have hpre_eq : (preB.card : ℝ) = (winProb hS (B hS.sink))⁻¹ := by
      have hwpos : (0 : ℝ) < (winnerCount hS (B hS.sink) : ℝ) :=
        Nat.cast_pos.mpr (winnerCount_pos hS (B.apply_mem_players hS.sink))
      have hmul_r : (preB.card : ℝ) * (winnerCount hS (B hS.sink) : ℝ) =
          (Fintype.card (Bracket S) : ℝ) := by exact_mod_cast hmul
      rw [winProb_def, inv_div]; exact (eq_div_iff hwpos.ne').mpr hmul_r
    exact (Nat.cast_le.mpr hcard_le).trans
      (hpre_eq ▸ inv_anti₀ hqpos (qMin_le_winProb hS (B.apply_mem_players _)))
  have hupper : (pairs.card : ℝ) ≤
      (qMin hS)⁻¹ * ((Fintype.card (Bracket S) : ℝ) - (ℬ.card : ℝ)) := by
    rw [hfiber_sum, Nat.cast_sum]
    have hsum_le :
        (∑ B ∈ Finset.univ \ ℬ, ((pairs.filter fun p ↦ p.2 = B).card : ℝ)) ≤
          ∑ _B ∈ Finset.univ \ ℬ, (qMin hS)⁻¹ := Finset.sum_le_sum hupper_each
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ ℬ),
      Finset.card_univ, Nat.cast_sub (Finset.card_le_univ ℬ), mul_comm] at hsum_le
    exact hsum_le
  have hmul_q : qMin hS * (Fintype.card (Bracket S) : ℝ) ≤
      (Fintype.card (Bracket S) : ℝ) - (ℬ.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hlower).trans hupper) hqpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul] at h1
  linarith

/-- **Repaired Theorem 4 / Theorem 9 upper bound (`Brackets.tex:841–843`)**: For every
single-elimination tournament `S` and scoring system `σ`,
`res(S, σ) ≤ (1 - q_min) * N + 1`. -/
theorem resolvingNumber_le_one_sub_qMin_mul_card_add_one {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (σ : ScoringSystem S) :
    (resolvingNumber S σ : ℝ) ≤ (1 - qMin hS) * (Fintype.card (Bracket S) : ℝ) + 1 := by
  by_cases h0 : resolvingNumber S σ = 0
  · rw [h0, Nat.cast_zero]
    have h1 : 0 ≤ 1 - qMin hS := sub_nonneg.mpr (qMin_le_one hS)
    have h2 : (0 : ℝ) ≤ (Fintype.card (Bracket S) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hnot_le : ¬ (resolvingNumber S σ ≤ resolvingNumber S σ - 1) := by omega
    rw [resolvingNumber_le_iff] at hnot_le
    push Not at hnot_le
    obtain ⟨ℬ, hcard, hnot⟩ := hnot_le
    have hle := card_le_one_sub_qMin_mul_card_of_not_isResolvingSet hS hnot
    have hcast : (resolvingNumber S σ : ℝ) = (ℬ.card : ℝ) + 1 := by
      have : resolvingNumber S σ = ℬ.card + 1 := by omega
      exact_mod_cast this
    linarith

end RepairedUpperBound
end Papers.arxiv_2602_06950
