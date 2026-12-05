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
# General Upper Bounds for the Metric Dimension of Tournaments

Formalization of Section 5.3 and Theorem 2 (including 1-match sharpness) from Sam Spiro,
*Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`).

## Main declarations

- **Iterated bracket lifting (Lemma 5.9)**: `exists_liftBracket_of_pairCondition`
- **Resolving set from a paired partition (Proposition 5.10)**:
  `exists_isResolvingSet_of_partition`
- **Upper-bound vertices and paired partitions (Lemma 5.11)**: `IsUpperBoundVertex`,
  `upperBoundVertices`, `exists_isUpperBoundVertex`, `exists_partition_of_isUpperBoundVertex`
- **Technical metric-dimension upper bound (Theorem 5)**:
  `metricDim_le_upperBoundTechnical`, `metricDim_le_inf_upperBoundVertices`
- **Universal upper bound and 1-match sharpness (Theorem 2)**:
  `metricDim_eq_card_players_sub_one_of_card_matchVertices_eq_one`,
  `metricDim_le_card_players_sub_one`, `starTournament`,
  `isSingleEliminationTournament_starTournament`,
  `exists_tournament_metricDim_eq_card_players_sub_one`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Lemma 5.9 (`\label{constructing better lifting brackets}`,
  `lines 699–711`), Prop. 5.10 (`\label{metric upper bound given partition}`, `lines 715–736`),
  Lemma 5.11 (`\label{partitions exist}`, `lines 738–769`), Theorem 5
  (`\label{upper bound technical}`, `lines 772–781`), Theorem 2 (`\label{upper bound}` and
  1-match sharpness, `lines 250–255, 784–796`).

## Formalization Notes

- `Brackets.tex:702`: `M(\tour) \setminus P(\tour_u)` is a notation typo for
  `M(\tour) \setminus V(\tour_u)`.
- `Brackets.tex:789`: `N^-(x)` means `N^-(x_a)`.
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

private lemma mem_reachingPlayers_self_of_mem_players {V : Type*} [Fintype V]
    {S : Digraph V} {a : V} (ha_p : a ∈ players S) : a ∈ reachingPlayers S a := by
  rw [reachingPlayers_of_isSource (mem_players_iff.mp ha_p)]
  exact Finset.mem_singleton_self a

private lemma outNeighbor_mem_matchVertices {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    {a : V} (ha_p : a ∈ players S) :
    hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p) ∈ matchVertices S :=
  mem_matchVertices_iff.mpr fun hs ↦
    hs a (hS.adj_outNeighbor (hS.not_isSink_of_mem_players hV ha_p))

private lemma not_reachingPlayers_outNeighbor_subset {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    {u a : V} (ha_p : a ∈ players S) (ha_nu : a ∉ reachingPlayers S u) :
    ¬ (reachingPlayers S (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)) ⊆
      reachingPlayers S u) :=
  fun hsub ↦ ha_nu
    (hsub (reachingPlayers_mono_of_adj
      (hS.adj_outNeighbor (hS.not_isSink_of_mem_players hV ha_p))
      (mem_reachingPlayers_self_of_mem_players ha_p)))

/-! ## Section 1: Iterated Bracket Lifting (Lemma 5.9) -/

section IteratedLifting
variable {V : Type*} [Fintype V]

private noncomputable def foldModifyBracket (S : Digraph V) (B : Bracket S) :
    (L : List V) → (∀ c ∈ L, c ∈ players S) → Bracket S
  | [], _ => B
  | c :: cs, hc =>
      foldModifyBracket S (modifyBracket S B c (hc c (by simp))) cs
        fun d hd ↦ hc d (by simp [hd])

private lemma modifyBracket_preserves_liftProps {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (u : V) (Btilde : Bracket (subtournament S u))
    {B : Bracket S}
    (hrest : B.restrictSubtournament hS u = Btilde)
    (hout : ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
      B x ∉ reachingPlayers S u)
    {c : V} (hc : c ∈ players S) (hcu : c ∉ reachingPlayers S u) :
    (modifyBracket S B c hc).restrictSubtournament hS u = Btilde ∧
      ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
        modifyBracket S B c hc x ∉ reachingPlayers S u := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Bracket.restrictSubtournament_apply]
    have hcv : c ∉ reachingPlayers S v.1 := fun h ↦ hcu (v.2 h)
    rw [modifyBracket_apply_of_notMem hc hcv]
    exact congrArg (fun C : Bracket (subtournament S u) ↦ (C v).1) hrest
  · intro x hx hx_out
    by_cases hcx : c ∈ reachingPlayers S x
    · rwa [modifyBracket_apply_of_mem hc hcx]
    · rw [modifyBracket_apply_of_notMem hc hcx]
      exact hout x hx hx_out

private lemma foldModifyBracket_preserves_liftProps {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (u : V) (Btilde : Bracket (subtournament S u))
    (B : Bracket S)
    (hrest : B.restrictSubtournament hS u = Btilde)
    (hout : ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
      B x ∉ reachingPlayers S u)
    (L : List V) (hc : ∀ c ∈ L, c ∈ players S) (hcu : ∀ c ∈ L, c ∉ reachingPlayers S u) :
    (foldModifyBracket S B L hc).restrictSubtournament hS u = Btilde ∧
      ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
        foldModifyBracket S B L hc x ∉ reachingPlayers S u := by
  induction L generalizing B with
  | nil => exact ⟨hrest, hout⟩
  | cons c cs ih =>
    have hc_mem : c ∈ players S := hc c (by simp)
    have hc_not : c ∉ reachingPlayers S u := hcu c (by simp)
    have hstep := modifyBracket_preserves_liftProps hS u Btilde hrest hout hc_mem hc_not
    exact ih (modifyBracket S B c hc_mem) hstep.1 hstep.2
      (fun d hd ↦ hc d (by simp [hd])) (fun d hd ↦ hcu d (by simp [hd]))

private lemma foldModifyBracket_apply_of_forall_notMem {S : Digraph V} (B : Bracket S)
    (L : List V) (hc : ∀ c ∈ L, c ∈ players S) {v : V}
    (hnot : ∀ c ∈ L, c ∉ reachingPlayers S v) :
    foldModifyBracket S B L hc v = B v := by
  induction L generalizing B with
  | nil => rfl
  | cons c cs ih =>
    have h1 : foldModifyBracket S (modifyBracket S B c (hc c (by simp))) cs
        (fun d hd ↦ hc d (by simp [hd])) v = modifyBracket S B c (hc c (by simp)) v :=
      ih _ (fun d hd ↦ hc d (by simp [hd])) (fun d hd ↦ hnot d (by simp [hd]))
    exact h1.trans (modifyBracket_apply_of_notMem _ (hnot c (by simp)))

private lemma foldModifyBracket_apply_of_exists_mem {S : Digraph V} (B : Bracket S)
    (L : List V) (hc : ∀ c ∈ L, c ∈ players S) {v : V}
    (hex : ∃ c ∈ L, c ∈ reachingPlayers S v) :
    ∃ d ∈ L, d ∈ reachingPlayers S v ∧ foldModifyBracket S B L hc v = d := by
  induction L generalizing B with
  | nil => rcases hex with ⟨c, hc_mem, _⟩; simp at hc_mem
  | cons c cs ih =>
    by_cases hcs : ∃ d ∈ cs, d ∈ reachingPlayers S v
    · obtain ⟨d, hd_cs, hd_v, heq⟩ := ih _ (fun d hd ↦ hc d (by simp [hd])) hcs
      exact ⟨d, List.mem_cons_of_mem _ hd_cs, hd_v, heq⟩
    · have hcv : c ∈ reachingPlayers S v := by
        rcases hex with ⟨d, hd_mem, hd_v⟩
        rcases List.mem_cons.mp hd_mem with rfl | hd_cs
        · exact hd_v
        · exact False.elim (hcs ⟨d, hd_cs, hd_v⟩)
      refine ⟨c, by simp, hcv, ?_⟩
      have hcs_not : ∀ d ∈ cs, d ∉ reachingPlayers S v := fun d hd hdv ↦ hcs ⟨d, hd, hdv⟩
      rw [foldModifyBracket, foldModifyBracket_apply_of_forall_notMem _ cs _ hcs_not,
        modifyBracket_apply_of_mem _ hcv]

/-- **Lemma 5.9**: If `A ⊆ P(S) \ P(u)` satisfies
the pairing condition, then every bracket `Btilde` on `S_u` lifts to a bracket `Bhat` on `S`
whose restriction to `S_u` is `Btilde`, which avoids `P(u)` on `M(S) \ V(S_u)` (even after any
further modification by `c ∈ P(S) \ P(u)`), and such that for every `a ∈ A` there exists
`b ∈ A \ {a}` with `b ∈ {Bhat v | v ∈ N⁻(x_a)}`. -/
theorem exists_liftBracket_of_pairCondition [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    (u : V) (Btilde : Bracket (subtournament S u)) (A : Finset V)
    (hA_sub : A ⊆ players S \ reachingPlayers S u)
    (hA_pair : ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧
      ∀ x ∈ matchVertices S, a ∈ reachingPlayers S x → b ∈ reachingPlayers S x) :
    ∃ Bhat : Bracket S,
      (Bhat.restrictSubtournament hS u = Btilde ∧
        ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
          Bhat x ∉ reachingPlayers S u) ∧
      (∀ (c : V) (hc : c ∈ players S), c ∉ reachingPlayers S u →
        (modifyBracket S Bhat c hc).restrictSubtournament hS u = Btilde ∧
          ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
            modifyBracket S Bhat c hc x ∉ reachingPlayers S u) ∧
      (∀ (a : V) (ha : a ∈ A), ∃ b ∈ A, b ≠ a ∧
        ∃ v ∈ inNeighbors S
          (hS.outNeighbor (hS.not_isSink_of_mem_players hV (Finset.mem_sdiff.mp (hA_sub ha)).1)),
          Bhat v = b) := by
  let L : List V := A.toList
  have hL_A : ∀ c ∈ L, c ∈ A := fun c hc ↦ Finset.mem_toList.mp hc
  have hL_players : ∀ c ∈ L, c ∈ players S := fun c hc ↦
    (Finset.mem_sdiff.mp (hA_sub (hL_A c hc))).1
  have hL_notMem : ∀ c ∈ L, c ∉ reachingPlayers S u := fun c hc ↦
    (Finset.mem_sdiff.mp (hA_sub (hL_A c hc))).2
  let B₀ : Bracket S := hS.liftBracket u Btilde
  have hB₀_rest : B₀.restrictSubtournament hS u = Btilde :=
    hS.restrictSubtournament_liftBracket u Btilde
  have hB₀_out : ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
      B₀ x ∉ reachingPlayers S u := fun _ _ hx ↦
    hS.liftBracket_apply_notMem_of_not_subset u Btilde hx
  let Bhat : Bracket S := foldModifyBracket S B₀ L hL_players
  have hprop : Bhat.restrictSubtournament hS u = Btilde ∧
      ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
        Bhat x ∉ reachingPlayers S u :=
    foldModifyBracket_preserves_liftProps hS u Btilde B₀ hB₀_rest hB₀_out L hL_players hL_notMem
  refine ⟨Bhat, hprop, fun c hc hcu ↦ ?_, fun a ha ↦ ?_⟩
  · exact modifyBracket_preserves_liftProps hS u Btilde hprop.1 hprop.2 hc hcu
  · have ha_p : a ∈ players S := (Finset.mem_sdiff.mp (hA_sub ha)).1
    let xa := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)
    have haxa : S.Adj a xa := hS.adj_outNeighbor (hS.not_isSink_of_mem_players hV ha_p)
    have hxa_m : xa ∈ matchVertices S := outNeighbor_mem_matchVertices hS hV ha_p
    have haa : a ∈ reachingPlayers S a := mem_reachingPlayers_self_of_mem_players ha_p
    have haxa_reach : a ∈ reachingPlayers S xa := reachingPlayers_mono_of_adj haxa haa
    obtain ⟨b', hb'A, hb'a, hb'all⟩ := hA_pair a ha
    have hb'xa : b' ∈ reachingPlayers S xa := hb'all xa hxa_m haxa_reach
    have hbi : b' ∈ (inNeighbors S xa).biUnion (reachingPlayers S) := by
      rw [← reachingPlayers_eq_biUnion_inNeighbors (mem_matchVertices_iff.mp hxa_m)]
      exact hb'xa
    obtain ⟨v, hv_in, hb'v⟩ := Finset.mem_biUnion.mp hbi
    have hva : v ≠ a := by
      intro heq; subst heq
      rw [reachingPlayers_of_isSource (mem_players_iff.mp ha_p), Finset.mem_singleton] at hb'v
      exact hb'a hb'v
    have hav : a ∉ reachingPlayers S v := fun hav' ↦
      Finset.disjoint_left.mp
        (hS.pairwiseDisjoint_reachingPlayers_inNeighbors xa
          (mem_inNeighbors_iff.mpr haxa) hv_in hva.symm)
        haa hav'
    have hex : ∃ c ∈ L, c ∈ reachingPlayers S v :=
      ⟨b', Finset.mem_toList.mpr hb'A, hb'v⟩
    obtain ⟨b, hb_L, hb_v, hb_eq⟩ :=
      foldModifyBracket_apply_of_exists_mem B₀ L hL_players hex
    have hba : b ≠ a := fun heq ↦ hav (heq ▸ hb_v)
    exact ⟨b, hL_A b hb_L, hba, v, hv_in, hb_eq⟩

end IteratedLifting

/-! ## Section 2: Resolving Set from a Paired Partition (Proposition 5.10) -/

section PartitionLifting
variable {V : Type*} [Fintype V]

/-- **Proposition 5.10**: Given a nonempty set
`ℬu` of brackets on `S_u` and a partition `𝒜` of `P(S) \ P(u)` satisfying the pairing condition,
there exists a bracket set `ℬ` on `S` (independent of `σ`) of size
`|P(S) \ P(u)| + (|ℬu| - |𝒜|)` which is `σ`-resolving whenever `ℬu` is `σ_u`-resolving. -/
theorem exists_isResolvingSet_of_partition [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (u : V)
    (ℬu : Finset (Bracket (subtournament S u))) (hℬu_ne : ℬu.Nonempty)
    (𝒜 : Finset (Finset V))
    (h𝒜_ne : ∀ A ∈ 𝒜, A.Nonempty)
    (h𝒜_disj : Set.PairwiseDisjoint (𝒜 : Set (Finset V)) id)
    (h𝒜_union : 𝒜.biUnion id = players S \ reachingPlayers S u)
    (h𝒜_pair : ∀ A ∈ 𝒜, ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧
      ∀ x ∈ matchVertices S, a ∈ reachingPlayers S x → b ∈ reachingPlayers S x) :
    ∃ ℬ : Finset (Bracket S),
      ℬ.card = (players S \ reachingPlayers S u).card + (ℬu.card - 𝒜.card) ∧
      ∀ σ : ScoringSystem S,
        IsResolvingSet (subScoringSystem hS u σ)
          (ℬu : Set (Bracket (subtournament S u))) →
        IsResolvingSet σ (ℬ : Set (Bracket S)) := by
  classical
  by_cases hV : 2 ≤ Fintype.card V
  · let t := 𝒜.card
    let m := ℬu.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hℬu_ne
    let eA : 𝒜 ≃ Fin t := Finset.equivFin 𝒜
    let eB : ℬu ≃ Fin m := Finset.equivFin ℬu
    let Aof : Fin t → Finset V := fun i ↦ (eA.symm i).1
    let Btof : Fin m → Bracket (subtournament S u) := fun j ↦ (eB.symm j).1
    let idx : Fin t → Fin m := fun i ↦ ⟨min i.1 (m - 1), by omega⟩
    have hAof_mem : ∀ i : Fin t, Aof i ∈ 𝒜 := fun i ↦ (eA.symm i).2
    have hAof_sub : ∀ i : Fin t, Aof i ⊆ players S \ reachingPlayers S u := fun i ↦ by
      rw [← h𝒜_union]
      exact Finset.subset_biUnion_of_mem id (hAof_mem i)
    have hlift : ∀ i : Fin t, ∃ Bhat : Bracket S,
        (Bhat.restrictSubtournament hS u = Btof (idx i) ∧
          ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
            Bhat x ∉ reachingPlayers S u) ∧
        (∀ (c : V) (hc : c ∈ players S), c ∉ reachingPlayers S u →
          (modifyBracket S Bhat c hc).restrictSubtournament hS u = Btof (idx i) ∧
            ∀ x ∈ matchVertices S, ¬ (reachingPlayers S x ⊆ reachingPlayers S u) →
              modifyBracket S Bhat c hc x ∉ reachingPlayers S u) ∧
        (∀ (a : V) (ha : a ∈ Aof i), ∃ b ∈ Aof i, b ≠ a ∧
          ∃ v ∈ inNeighbors S
            (hS.outNeighbor (hS.not_isSink_of_mem_players hV
              (Finset.mem_sdiff.mp (hAof_sub i ha)).1)),
            Bhat v = b) := fun i ↦
      exists_liftBracket_of_pairCondition hS hV u (Btof (idx i)) (Aof i)
        (hAof_sub i) (h𝒜_pair (Aof i) (hAof_mem i))
    let Bhat : Fin t → Bracket S := fun i ↦ Classical.choose (hlift i)
    have hBhat_spec : ∀ i : Fin t, _ := fun i ↦ Classical.choose_spec (hlift i)
    let piece : Fin t → Finset (Bracket S) := fun i ↦
      (Aof i).attach.image fun a ↦
        modifyBracket S (Bhat i) a.1 (Finset.mem_sdiff.mp (hAof_sub i a.2)).1
    let ℬ₁ : Finset (Bracket S) := (Finset.univ : Finset (Fin t)).biUnion piece
    let ℬ₂ : Finset (Bracket S) :=
      ((Finset.univ : Finset (Fin m)).filter fun j ↦ t ≤ j.1).image fun j ↦
        hS.liftBracket u (Btof j)
    let ℬ : Finset (Bracket S) := ℬ₁ ∪ ℬ₂
    have hpiece_sink : ∀ (i : Fin t) (a : {x : V // x ∈ Aof i}),
        modifyBracket S (Bhat i) a.1 (Finset.mem_sdiff.mp (hAof_sub i a.2)).1 hS.sink = a.1 := by
      intro i a
      have ha_p : a.1 ∈ players S := (Finset.mem_sdiff.mp (hAof_sub i a.2)).1
      rw [modifyBracket_apply_of_mem ha_p (hS.reachingPlayers_sink ▸ ha_p)]
    have hpiece_card : ∀ i : Fin t, (piece i).card = (Aof i).card := by
      intro i
      rw [← Finset.card_attach (s := Aof i)]
      refine Finset.card_image_of_injective _ fun a₁ a₂ heq ↦ Subtype.ext ?_
      have h1 := congrArg (fun B : Bracket S ↦ B hS.sink) heq
      rwa [hpiece_sink i a₁, hpiece_sink i a₂] at h1
    have hpiece_disj :
        Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t)) piece := by
      intro i₁ _ i₂ _ hi
      change Disjoint (piece i₁) (piece i₂)
      rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨a₂, _, heq⟩ := Finset.mem_image.mp hB₂
      have hsink : a₁.1 = a₂.1 := by
        have h1 := congrArg (fun C : Bracket S ↦ C hS.sink) heq
        rw [hpiece_sink i₁ a₁, hpiece_sink i₂ a₂] at h1
        exact h1.symm
      have hA_ne : Aof i₁ ≠ Aof i₂ := fun hA ↦ hi (eA.symm.injective (Subtype.ext hA))
      exact Finset.disjoint_left.mp (h𝒜_disj (hAof_mem i₁) (hAof_mem i₂) hA_ne) a₁.2
        (hsink ▸ a₂.2)
    have hℬ₁_card : ℬ₁.card = (players S \ reachingPlayers S u).card := by
      calc ℬ₁.card
          = ∑ i : Fin t, (piece i).card := Finset.card_biUnion hpiece_disj
        _ = ∑ i : Fin t, (Aof i).card := Finset.sum_congr rfl fun i _ ↦ hpiece_card i
        _ = ∑ A : 𝒜, A.1.card := Fintype.sum_equiv eA.symm _ _ fun _ ↦ rfl
        _ = ∑ A ∈ 𝒜, A.card := Finset.sum_coe_sort 𝒜 Finset.card
        _ = (𝒜.biUnion id).card := (Finset.card_biUnion h𝒜_disj).symm
        _ = (players S \ reachingPlayers S u).card := by rw [h𝒜_union]
    have hℬ₂_card : ℬ₂.card = m - t := by
      have hinj : Function.Injective (fun j : Fin m ↦ hS.liftBracket u (Btof j)) := by
        intro j₁ j₂ heq
        have h1 := congrArg (Bracket.restrictSubtournament hS u) heq
        rw [hS.restrictSubtournament_liftBracket, hS.restrictSubtournament_liftBracket] at h1
        exact eB.symm.injective (Subtype.ext h1)
      rw [Finset.card_image_of_injective _ hinj]
      have hmap : ((Finset.univ : Finset (Fin m)).filter fun j ↦ t ≤ j.1).map
          Fin.valEmbedding = Finset.Ico t m := by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_Ico]
        refine ⟨fun ⟨j, hj, hk⟩ ↦ ⟨hk ▸ hj, hk ▸ j.2⟩, fun ⟨htk, hkm⟩ ↦
          ⟨⟨k, hkm⟩, htk, rfl⟩⟩
      rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    have hℬ_disj : Disjoint ℬ₁ ℬ₂ := by
      rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      obtain ⟨i, _, hBi⟩ := Finset.mem_biUnion.mp hB₁
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hBi
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hB₂
      have hj_ge : t ≤ j.1 := (Finset.mem_filter.mp hj).2
      have h1 := congrArg (Bracket.restrictSubtournament hS u) heq
      have ha_p : a.1 ∈ players S := (Finset.mem_sdiff.mp (hAof_sub i a.2)).1
      have ha_nu : a.1 ∉ reachingPlayers S u := (Finset.mem_sdiff.mp (hAof_sub i a.2)).2
      rw [((hBhat_spec i).2.1 a.1 ha_p ha_nu).1, hS.restrictSubtournament_liftBracket] at h1
      have hij : idx i = j := eB.symm.injective (Subtype.ext h1.symm)
      have hval := congrArg Fin.val hij
      have hle : (idx i).1 ≤ i.1 := Nat.min_le_left _ _
      omega
    refine ⟨ℬ, ?_, fun σ hℬu_res ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hℬ_disj, hℬ₁_card, hℬ₂_card]
    · refine hS.isResolvingSet_of_subtournament_lifting (u := u) ?_ ?_ ?_
      · refine hℬu_res.mono ?_
        intro Btilde hBt
        let j : Fin m := eB ⟨Btilde, Finset.mem_coe.mp hBt⟩
        have hBtof : Btof j = Btilde := by
          dsimp [Btof, j]; rw [eB.symm_apply_apply]
        by_cases hj : t ≤ j.1
        · refine ⟨hS.liftBracket u (Btof j), Finset.mem_coe.mpr (Finset.mem_union_right _ ?_), ?_⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
          · rw [hS.restrictSubtournament_liftBracket, hBtof]
        · have hj_lt : j.1 < t := Nat.lt_of_not_le hj
          let i : Fin t := ⟨j.1, hj_lt⟩
          have hj_m : j.1 < m := j.2
          have hidx : idx i = j := Fin.ext (Nat.min_eq_left (by dsimp [i]; omega))
          obtain ⟨a, ha⟩ := h𝒜_ne (Aof i) (hAof_mem i)
          have ha_p : a ∈ players S := (Finset.mem_sdiff.mp (hAof_sub i ha)).1
          have ha_nu : a ∉ reachingPlayers S u := (Finset.mem_sdiff.mp (hAof_sub i ha)).2
          refine ⟨modifyBracket S (Bhat i) a ha_p,
            Finset.mem_coe.mpr (Finset.mem_union_left _ ?_), ?_⟩
          · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
          · rw [((hBhat_spec i).2.1 a ha_p ha_nu).1, hidx, hBtof]
      · intro B₀ hB₀ x hx hx_out
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hB₀) with h₁ | h₂
        · obtain ⟨i, _, hBi⟩ := Finset.mem_biUnion.mp h₁
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hBi
          have ha_p : a.1 ∈ players S := (Finset.mem_sdiff.mp (hAof_sub i a.2)).1
          have ha_nu : a.1 ∉ reachingPlayers S u := (Finset.mem_sdiff.mp (hAof_sub i a.2)).2
          exact ((hBhat_spec i).2.1 a.1 ha_p ha_nu).2 x hx hx_out
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
          exact hS.liftBracket_apply_notMem_of_not_subset u (Btof j) hx_out
      · intro B B' hsc a ha hau x hx
        have ha_diff : a ∈ players S \ reachingPlayers S u := Finset.mem_sdiff.mpr ⟨ha, hau⟩
        rw [← h𝒜_union] at ha_diff
        obtain ⟨A, hA_mem, ha_A⟩ := Finset.mem_biUnion.mp ha_diff
        let i : Fin t := eA ⟨A, hA_mem⟩
        have hAof : Aof i = A := by dsimp [Aof, i]; rw [eA.symm_apply_apply]
        have ha_Ai : a ∈ Aof i := hAof.symm ▸ ha_A
        obtain ⟨b, hb_Ai, hba, v, hv_in, hv_eq⟩ := (hBhat_spec i).2.2 a ha_Ai
        have hb_p : b ∈ players S := (Finset.mem_sdiff.mp (hAof_sub i hb_Ai)).1
        have hBa_mem : modifyBracket S (Bhat i) a ha ∈ (ℬ : Set (Bracket S)) :=
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
              ⟨⟨a, ha_Ai⟩, Finset.mem_attach _ _, rfl⟩⟩))
        have hBb_mem : modifyBracket S (Bhat i) b hb_p ∈ (ℬ : Set (Bracket S)) :=
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
              ⟨⟨b, hb_Ai⟩, Finset.mem_attach _ _, rfl⟩⟩))
        exact hS.apply_eq_iff_of_score_modifyBracket_eq hV (Bhat i) ha hb_p hba.symm
          ⟨v, hv_in, hv_eq⟩ σ B B' (hsc _ hBa_mem) (hsc _ hBb_mem) x hx
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hu_sink : u = hS.sink := Subsingleton.elim u hS.sink
    have hdiff_empty : players S \ reachingPlayers S u = ∅ := by
      rw [hu_sink, hS.reachingPlayers_sink, Finset.sdiff_self]
    have h𝒜_empty : 𝒜 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨a, ha⟩ := h𝒜_ne A hA
      have ha_in : a ∈ players S \ reachingPlayers S u := by
        rw [← h𝒜_union]; exact Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
      rw [hdiff_empty] at ha_in
      exact Finset.notMem_empty a ha_in
    let ℬ : Finset (Bracket S) := ℬu.image (hS.liftBracket u)
    have hinj : Function.Injective (hS.liftBracket u) := fun B₁ B₂ heq ↦ by
      have h1 := congrArg (Bracket.restrictSubtournament hS u) heq
      rwa [hS.restrictSubtournament_liftBracket, hS.restrictSubtournament_liftBracket] at h1
    refine ⟨ℬ, ?_, fun σ _ ↦ ?_⟩
    · rw [hdiff_empty, h𝒜_empty, Finset.card_empty, Finset.card_empty, Nat.sub_zero, zero_add,
        Finset.card_image_of_injective _ hinj]
    · have hsub_br : Subsingleton (Bracket S) :=
        ⟨fun B₁ B₂ ↦ by ext v; exact Subsingleton.elim _ _⟩
      intro B₁ B₂ hne
      exact absurd (Subsingleton.elim B₂ B₁) hne

end PartitionLifting

/-! ## Section 3: Upper-Bound Vertices and Paired Partitions (Lemma 5.11) -/

section UpperBoundPartitions

section PairChunk
variable {V : Type*} [DecidableEq V]

private noncomputable def pairChunk (S₀ : Finset V) (j : Fin (S₀.card / 2)) : Finset V :=
  let e : S₀ ≃ Fin S₀.card := Finset.equivFin S₀
  (S₀.attach.filter fun v ↦ min ((e v).1 / 2) (S₀.card / 2 - 1) = j.1).image Subtype.val

private lemma pairChunk_subset (S₀ : Finset V) (j : Fin (S₀.card / 2)) :
    pairChunk S₀ j ⊆ S₀ := by
  intro a ha
  dsimp only [pairChunk] at ha
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
  exact v.2

private lemma two_le_card_pairChunk (S₀ : Finset V) (j : Fin (S₀.card / 2)) :
    2 ≤ (pairChunk S₀ j).card := by
  let e : S₀ ≃ Fin S₀.card := Finset.equivFin S₀
  have hj := j.2
  have hlt₀ : 2 * j.1 < S₀.card := by omega
  have hlt₁ : 2 * j.1 + 1 < S₀.card := by omega
  let v₀ : S₀ := e.symm ⟨2 * j.1, hlt₀⟩
  let v₁ : S₀ := e.symm ⟨2 * j.1 + 1, hlt₁⟩
  have hv_ne : v₀.1 ≠ v₁.1 := by
    intro heq
    have h2 : e v₀ = e v₁ := congrArg e (Subtype.ext heq)
    dsimp [v₀, v₁] at h2
    rw [e.apply_symm_apply, e.apply_symm_apply] at h2
    have hval := congrArg Fin.val h2
    dsimp at hval
    omega
  have hm₀ : min ((e v₀).1 / 2) (S₀.card / 2 - 1) = j.1 := by
    dsimp [v₀]; rw [e.apply_symm_apply]; dsimp; omega
  have hm₁ : min ((e v₁).1 / 2) (S₀.card / 2 - 1) = j.1 := by
    dsimp [v₁]; rw [e.apply_symm_apply]; dsimp; omega
  have hv₀_mem : v₀.1 ∈ pairChunk S₀ j := by
    dsimp only [pairChunk]
    exact Finset.mem_image.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm₀⟩, rfl⟩
  have hv₁_mem : v₁.1 ∈ pairChunk S₀ j := by
    dsimp only [pairChunk]
    exact Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm₁⟩, rfl⟩
  exact Finset.one_lt_card.mpr ⟨v₀.1, hv₀_mem, v₁.1, hv₁_mem, hv_ne⟩

private lemma disjoint_pairChunk (S₀ : Finset V) {j₁ j₂ : Fin (S₀.card / 2)} (hj : j₁ ≠ j₂) :
    Disjoint (pairChunk S₀ j₁) (pairChunk S₀ j₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  dsimp only [pairChunk] at ha₁ ha₂
  obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.mem_image.mp ha₁
  obtain ⟨v₂, hv₂, hv₂_eq⟩ := Finset.mem_image.mp ha₂
  have hveq : v₁ = v₂ := Subtype.ext (hv₁_eq.trans hv₂_eq.symm)
  subst hveq
  have h1 := (Finset.mem_filter.mp hv₁).2
  have h2 := (Finset.mem_filter.mp hv₂).2
  exact hj (Fin.ext (h1.symm.trans h2))

private lemma mem_biUnion_pairChunk {S₀ : Finset V} (h2 : 2 ≤ S₀.card) {a : V} (ha : a ∈ S₀) :
    ∃ j : Fin (S₀.card / 2), a ∈ pairChunk S₀ j := by
  let e : S₀ ≃ Fin S₀.card := Finset.equivFin S₀
  have hq : 0 < S₀.card / 2 := by omega
  let jval := min ((e ⟨a, ha⟩).1 / 2) (S₀.card / 2 - 1)
  have hj_lt : jval < S₀.card / 2 := by dsimp [jval]; omega
  refine ⟨⟨jval, hj_lt⟩, ?_⟩
  dsimp only [pairChunk]
  exact Finset.mem_image.mpr
    ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩

end PairChunk

variable {V : Type*} [Fintype V]

/-- A vertex `u` is an *upper-bound vertex* (`u ∈ U`) if there is no out-neighbor `x ∈ N⁺(u)`
with `N⁻(x) = {a, u}` for some player `a ∈ P(S)`. -/
def IsUpperBoundVertex [DecidableEq V] (S : Digraph V) (u : V) : Prop :=
  ¬ ∃ x ∈ outNeighbors S u, ∃ a ∈ players S, inNeighbors S x = {a, u}

/-- Definitional expansion of `IsUpperBoundVertex`. -/
theorem isUpperBoundVertex_def [DecidableEq V] (S : Digraph V) (u : V) :
    IsUpperBoundVertex S u =
      ¬ ∃ x ∈ outNeighbors S u, ∃ a ∈ players S, inNeighbors S x = {a, u} := by rfl

/-- Characterization of `IsUpperBoundVertex`. -/
@[simp, grind =] theorem isUpperBoundVertex_iff [DecidableEq V] (S : Digraph V) (u : V) :
    IsUpperBoundVertex S u ↔
      ¬ ∃ x ∈ outNeighbors S u, ∃ a ∈ players S, inNeighbors S x = {a, u} := by rfl

/-- The finite set `U` of upper-bound vertices of `S`. -/
noncomputable def upperBoundVertices [DecidableEq V] (S : Digraph V) : Finset V :=
  @Finset.filter V (IsUpperBoundVertex S) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `upperBoundVertices`. -/
theorem upperBoundVertices_def [DecidableEq V] (S : Digraph V) :
    upperBoundVertices S =
      @Finset.filter V (IsUpperBoundVertex S) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `upperBoundVertices`. -/
@[simp, grind =] theorem mem_upperBoundVertices_iff [DecidableEq V] {S : Digraph V} {u : V} :
    u ∈ upperBoundVertices S ↔ IsUpperBoundVertex S u := by
  simp [upperBoundVertices_def]

/-- The sink `hS.sink` is always an upper-bound vertex (it has no out-neighbors). -/
theorem exists_isUpperBoundVertex [DecidableEq V] {S : Digraph V}
    (hS : IsSingleEliminationTournament S) : ∃ u : V, IsUpperBoundVertex S u := by
  refine ⟨hS.sink, ?_⟩
  rw [isUpperBoundVertex_iff]
  rintro ⟨x, hx, _⟩
  exact hS.isSink_sink x (mem_outNeighbors_iff.mp hx)

/-- The set `upperBoundVertices S` is always nonempty (it contains `hS.sink`). -/
theorem upperBoundVertices_nonempty [DecidableEq V] {S : Digraph V}
    (hS : IsSingleEliminationTournament S) : (upperBoundVertices S).Nonempty :=
  let ⟨u, hu⟩ := exists_isUpperBoundVertex hS
  ⟨u, mem_upperBoundVertices_iff.mpr hu⟩

private lemma exists_min_match_card_two_le [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    (u : V) (hu : IsUpperBoundVertex S u) {a : V}
    (ha_p : a ∈ players S) (ha_nu : a ∉ reachingPlayers S u) :
    ∃ y ∈ (matchVertices S).filter (fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)),
      2 ≤ ((inNeighbors S y) ∩ (players S \ reachingPlayers S u)).card ∧
      reachingPlayers S y ⊆
        reachingPlayers S (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)) := by
  let Pout := players S \ reachingPlayers S u
  let Mx := (matchVertices S).filter (fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u))
  let xa := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)
  have hxa_m : xa ∈ matchVertices S := outNeighbor_mem_matchVertices hS hV ha_p
  have hxa_out : ¬ (reachingPlayers S xa ⊆ reachingPlayers S u) :=
    not_reachingPlayers_outNeighbor_subset hS hV ha_p ha_nu
  let C := Mx.filter (fun y ↦ reachingPlayers S y ⊆ reachingPlayers S xa)
  have hxa_C : xa ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxa_m, hxa_out⟩, Finset.Subset.refl _⟩
  obtain ⟨y, hyC, hy_min⟩ :=
    Finset.exists_min_image C (fun v ↦ (reachingPlayers S v).card) ⟨xa, hxa_C⟩
  obtain ⟨hy_Mx, hy_sub⟩ := Finset.mem_filter.mp hyC
  obtain ⟨hy_m, hy_nu⟩ := Finset.mem_filter.mp hy_Mx
  have hv_eq_u : ∀ v ∈ inNeighbors S y, reachingPlayers S v ⊆ reachingPlayers S u → v = u := by
    intro v hv hvu
    by_contra hne
    have htr : TransGen S.Adj v u :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp
        (hS.reachingPlayers_subset_iff.mp hvu)).resolve_left (Ne.symm hne)
    obtain ⟨w, hvw, hwu⟩ := TransGen.head'_iff.mp htr
    have hwy : w = y := hS.eq_of_adj_left hvw (mem_inNeighbors_iff.mp hv)
    rw [hwy] at hwu
    exact hy_nu (reachingPlayers_mono_of_reflTransGen hwu)
  have hv_Pout : ∀ v ∈ (inNeighbors S y).erase u, v ∈ Pout := by
    intro v hv
    obtain ⟨hvu, hv_in⟩ := Finset.mem_erase.mp hv
    have hv_nu : ¬ (reachingPlayers S v ⊆ reachingPlayers S u) := fun hsub ↦
      hvu (hv_eq_u v hv_in hsub)
    have hv_p : v ∈ players S := by
      by_contra hnp
      have hv_m : v ∈ matchVertices S :=
        mem_matchVertices_iff.mpr fun hs ↦ hnp (mem_players_iff.mpr hs)
      have hv_C : v ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hv_m, hv_nu⟩,
          (reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hv_in)).trans hy_sub⟩
      have hlt := Finset.card_lt_card
        (hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hv_in))
      exact Nat.not_lt.mpr (hy_min v hv_C) hlt
    refine Finset.mem_sdiff.mpr ⟨hv_p, fun hvu' ↦ hv_nu ?_⟩
    rw [reachingPlayers_of_isSource (mem_players_iff.mp hv_p), Finset.singleton_subset_iff]
    exact hvu'
  have herase_ge2 : 2 ≤ ((inNeighbors S y).erase u).card := by
    have hin_ge2 := hS.two_le_card_inNeighbors_of_mem_matchVertices hy_m
    by_cases hu_in : u ∈ inNeighbors S y
    · have hcard_e : ((inNeighbors S y).erase u).card = (inNeighbors S y).card - 1 :=
        Finset.card_erase_of_mem hu_in
      by_contra hlt2
      have he1 : ((inNeighbors S y).erase u).card = 1 := by omega
      obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp he1
      have ha'_mem : a' ∈ (inNeighbors S y).erase u := ha' ▸ Finset.mem_singleton_self a'
      have ha'_Pout := hv_Pout a' ha'_mem
      have ha'_p : a' ∈ players S := (Finset.mem_sdiff.mp ha'_Pout).1
      have ha'_ne : a' ≠ u := (Finset.mem_erase.mp ha'_mem).1
      have ha'_in : a' ∈ inNeighbors S y := (Finset.mem_erase.mp ha'_mem).2
      have hin_eq : inNeighbors S y = {a', u} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · by_cases hwu : w = u
          · exact .inr hwu
          · have : w ∈ (inNeighbors S y).erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
            rw [ha', Finset.mem_singleton] at this
            exact .inl this
        · rcases hw with rfl | rfl <;> assumption
      exact (isUpperBoundVertex_iff S u).mp hu
        ⟨y, mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp hu_in), a', ha'_p, hin_eq⟩
    · rw [Finset.erase_eq_of_notMem hu_in]; exact hin_ge2
  have hsub_Px : (inNeighbors S y).erase u ⊆ (inNeighbors S y) ∩ Pout := fun v hv ↦
    Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hv).2, hv_Pout v hv⟩
  exact ⟨y, hy_Mx, herase_ge2.trans (Finset.card_le_card hsub_Px), hy_sub⟩

/-- **Lemma 5.11**: For every upper-bound vertex `u` of `S` (with
`|V| ≥ 2`), there exists a paired partition `𝒜` of `P(S) \ P(u)` of size
`∑_{x ∈ M(S) \ V(S_u)} ⌊|N⁻(x) ∩ (P(S) \ P(u))| / 2⌋`. -/
theorem exists_partition_of_isUpperBoundVertex [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (hV : 2 ≤ Fintype.card V)
    (u : V) (hu : IsUpperBoundVertex S u) :
    ∃ 𝒜 : Finset (Finset V),
      (∀ A ∈ 𝒜, A.Nonempty) ∧
      Set.PairwiseDisjoint (𝒜 : Set (Finset V)) id ∧
      𝒜.biUnion id = players S \ reachingPlayers S u ∧
      (∀ A ∈ 𝒜, ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧
        ∀ x ∈ matchVertices S, a ∈ reachingPlayers S x → b ∈ reachingPlayers S x) ∧
      𝒜.card = ∑ x ∈ (matchVertices S).filter
        (fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)),
        ((inNeighbors S x) ∩ (players S \ reachingPlayers S u)).card / 2 := by
  classical
  let Pout : Finset V := players S \ reachingPlayers S u
  let Mx : Finset V :=
    (matchVertices S).filter fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)
  let Px : V → Finset V := fun x ↦ inNeighbors S x ∩ Pout
  have hPx_disj : Set.PairwiseDisjoint (Mx : Set V) Px := by
    intro x₁ _ x₂ _ hne
    change Disjoint (Px x₁) (Px x₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne (hS.eq_of_adj_left
      (mem_inNeighbors_iff.mp (Finset.mem_inter.mp ha₁).1)
      (mem_inNeighbors_iff.mp (Finset.mem_inter.mp ha₂).1))
  have hPout_mem : ∀ a ∈ Pout, ∃ x ∈ Mx, a ∈ Px x := by
    intro a ha
    have ha_p : a ∈ players S := (Finset.mem_sdiff.mp ha).1
    have ha_nu : a ∉ reachingPlayers S u := (Finset.mem_sdiff.mp ha).2
    let xa := hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)
    exact ⟨xa, Finset.mem_filter.mpr ⟨outNeighbor_mem_matchVertices hS hV ha_p,
        not_reachingPlayers_outNeighbor_subset hS hV ha_p ha_nu⟩,
      Finset.mem_inter.mpr
        ⟨mem_inNeighbors_iff.mpr (hS.adj_outNeighbor (hS.not_isSink_of_mem_players hV ha_p)),
          ha⟩⟩
  let singletons : Finset V := Pout.filter fun a ↦ ∃ x ∈ Mx, a ∈ Px x ∧ (Px x).card < 2
  have hsing_sub : singletons ⊆ Pout := Finset.filter_subset _ _
  have hsing_not_ge2 : ∀ a ∈ singletons, ∀ y ∈ Mx, 2 ≤ (Px y).card → a ∉ Px y := by
    intro a ha y _ hy_ge2 hay
    obtain ⟨_, z, _, haz, hz_lt2⟩ := Finset.mem_filter.mp ha
    have hyz : y = z := hS.eq_of_adj_left
      (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hay).1)
      (mem_inNeighbors_iff.mp (Finset.mem_inter.mp haz).1)
    subst hyz; omega
  have hclaim2 : ∀ (a : V) (ha : a ∈ singletons),
      ∃ y ∈ Mx, 2 ≤ (Px y).card ∧
        reachingPlayers S y ⊆
          reachingPlayers S (hS.outNeighbor
            (hS.not_isSink_of_mem_players hV (Finset.mem_sdiff.mp (hsing_sub ha)).1)) :=
    fun a ha ↦
      exists_min_match_card_two_le hS hV u hu
        (Finset.mem_sdiff.mp (hsing_sub ha)).1 (Finset.mem_sdiff.mp (hsing_sub ha)).2
  let target : V → V := fun a ↦ if ha : a ∈ singletons then Classical.choose (hclaim2 a ha) else u
  have htarget_spec : ∀ a (ha : a ∈ singletons), target a ∈ Mx ∧ 2 ≤ (Px (target a)).card ∧
      reachingPlayers S (target a) ⊆
        reachingPlayers S (hS.outNeighbor
          (hS.not_isSink_of_mem_players hV (Finset.mem_sdiff.mp (hsing_sub ha)).1)) := by
    intro a ha
    have h := Classical.choose_spec (hclaim2 a ha)
    simpa [target, ha] using h
  let Extra : V → Finset V := fun x ↦ singletons.filter fun a ↦ target a = x
  let part : (x : V) → Fin ((Px x).card / 2) → Finset V := fun x j ↦
    if j.1 = 0 then pairChunk (Px x) j ∪ Extra x else pairChunk (Px x) j
  let group : V → Finset (Finset V) := fun x ↦
    (Finset.univ : Finset (Fin ((Px x).card / 2))).image (part x)
  let 𝒜 : Finset (Finset V) := Mx.biUnion group
  have hpart_ge2 : ∀ x (j : Fin ((Px x).card / 2)), 2 ≤ (part x j).card := by
    intro x j
    dsimp [part]
    split_ifs
    · exact (two_le_card_pairChunk (Px x) j).trans (Finset.card_le_card Finset.subset_union_left)
    · exact two_le_card_pairChunk (Px x) j
  have hExtra_disj_chunk : ∀ x y (j : Fin ((Px y).card / 2)), y ∈ Mx →
      Disjoint (Extra x) (pairChunk (Px y) j) := by
    intro x y j hy
    rw [Finset.disjoint_left]
    intro a haE haC
    have hy_ge2 : 2 ≤ (Px y).card := by have := j.2; omega
    exact hsing_not_ge2 a (Finset.mem_filter.mp haE).1 y hy hy_ge2 (pairChunk_subset (Px y) j haC)
  have hpart_disj : ∀ x₁ ∈ Mx, ∀ j₁ : Fin ((Px x₁).card / 2),
      ∀ x₂ ∈ Mx, ∀ j₂ : Fin ((Px x₂).card / 2),
      x₁ ≠ x₂ ∨ j₁.1 ≠ j₂.1 → Disjoint (part x₁ j₁) (part x₂ j₂) := by
    intro x₁ hx₁ j₁ x₂ hx₂ j₂ hne
    have hC12 : Disjoint (pairChunk (Px x₁) j₁) (pairChunk (Px x₂) j₂) := by
      by_cases hx : x₁ = x₂
      · subst hx
        have hj_val : j₁.1 ≠ j₂.1 := hne.resolve_left (not_not_intro rfl)
        exact disjoint_pairChunk (Px x₁) (Fin.ne_of_val_ne hj_val)
      · exact (hPx_disj hx₁ hx₂ hx).mono (pairChunk_subset _ _) (pairChunk_subset _ _)
    dsimp [part]
    split_ifs with h1 h2
    · have hE12 : Disjoint (Extra x₁) (Extra x₂) := by
        rw [Finset.disjoint_left]; intro a ha₁ ha₂
        have he1 := (Finset.mem_filter.mp ha₁).2
        have he2 := (Finset.mem_filter.mp ha₂).2
        have hx12 : x₁ = x₂ := he1.symm.trans he2
        subst hx12
        rcases hne with hne' | hj'
        · exact hne' rfl
        · exact hj' (h1.trans h2.symm)
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hC12, (hExtra_disj_chunk x₂ x₁ j₁ hx₁).symm⟩,
         Finset.disjoint_union_right.mpr ⟨hExtra_disj_chunk x₁ x₂ j₂ hx₂, hE12⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hC12, hExtra_disj_chunk x₁ x₂ j₂ hx₂⟩
    · exact Finset.disjoint_union_right.mpr ⟨hC12, (hExtra_disj_chunk x₂ x₁ j₁ hx₁).symm⟩
    · exact hC12
  have hgroup_disj : Set.PairwiseDisjoint (Mx : Set V) group := by
    intro x₁ hx₁ x₂ hx₂ hx
    change Disjoint (group x₁) (group x₂)
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hA₂
    have hdisj := hpart_disj x₁ hx₁ j₁ x₂ hx₂ j₂ (.inl hx)
    rw [heq] at hdisj
    have hcard : 2 ≤ (part x₁ j₁).card := hpart_ge2 x₁ j₁
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (part x₁ j₁).card)
    exact Finset.disjoint_left.mp hdisj hw hw
  have hgroup_card : ∀ x ∈ Mx, (group x).card = (Px x).card / 2 := by
    intro x hx
    refine (Finset.card_image_of_injective _ fun j₁ j₂ heq ↦ ?_).trans (Finset.card_fin _)
    by_contra hj
    have hdisj := hpart_disj x hx j₁ x hx j₂ (.inr (Fin.val_ne_of_ne hj))
    rw [heq] at hdisj
    have hcard : 2 ≤ (part x j₂).card := hpart_ge2 x j₂
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (part x j₂).card)
    exact Finset.disjoint_left.mp hdisj hw hw
  refine ⟨𝒜, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, _, hAx⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hAx
    exact Finset.card_pos.mp (by have := hpart_ge2 x j; omega)
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨x₁, hx₁, hAx₁⟩ := Finset.mem_biUnion.mp hA₁
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hAx₁
    obtain ⟨x₂, hx₂, hAx₂⟩ := Finset.mem_biUnion.mp hA₂
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hAx₂
    apply hpart_disj x₁ hx₁ j₁ x₂ hx₂ j₂
    by_contra hnot; push Not at hnot
    obtain ⟨rfl, hj_eq⟩ := hnot
    exact hne (congrArg (part x₁) (Fin.ext hj_eq))
  · ext a
    simp only [Finset.mem_biUnion, id_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, hA, haA⟩
      obtain ⟨x, _, hAx⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hAx
      dsimp [part] at haA
      split_ifs at haA
      · rcases Finset.mem_union.mp haA with haC | haE
        · exact (Finset.mem_inter.mp (pairChunk_subset (Px x) j haC)).2
        · exact hsing_sub (Finset.mem_filter.mp haE).1
      · exact (Finset.mem_inter.mp (pairChunk_subset (Px x) j haA)).2
    · intro ha
      by_cases ha_sing : a ∈ singletons
      · obtain ⟨hy_Mx, hy_ge2, _⟩ := htarget_spec a ha_sing
        have hq : 0 < (Px (target a)).card / 2 := by omega
        let j₀ : Fin ((Px (target a)).card / 2) := ⟨0, hq⟩
        refine ⟨part (target a) j₀, Finset.mem_biUnion.mpr ⟨target a, hy_Mx,
          Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩⟩, ?_⟩
        simp only [part, j₀, ↓reduceIte]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha_sing, rfl⟩)
      · obtain ⟨x, hx_Mx, hax⟩ := hPout_mem a ha
        have hx_ge2 : 2 ≤ (Px x).card := by
          by_contra hlt2; push Not at hlt2
          exact ha_sing (Finset.mem_filter.mpr ⟨ha, x, hx_Mx, hax, hlt2⟩)
        obtain ⟨j, haj⟩ := mem_biUnion_pairChunk hx_ge2 hax
        refine ⟨part x j, Finset.mem_biUnion.mpr ⟨x, hx_Mx,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, ?_⟩
        dsimp [part]
        split_ifs
        · exact Finset.mem_union_left _ haj
        · exact haj
  · intro A hA a haA
    obtain ⟨x, hx_Mx, hAx⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hAx
    have hchunk_or : a ∈ pairChunk (Px x) j ∨ (j.1 = 0 ∧ a ∈ Extra x) := by
      dsimp [part] at haA
      split_ifs at haA with hj0
      · rcases Finset.mem_union.mp haA with hC | hE
        · exact .inl hC
        · exact .inr ⟨hj0, hE⟩
      · exact .inl haA
    rcases hchunk_or with haC | ⟨hj0, haE⟩
    · have ha_Px : a ∈ Px x := pairChunk_subset (Px x) j haC
      have ha_p : a ∈ players S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha_Px).2).1
      have haxa : S.Adj a x := mem_inNeighbors_iff.mp (Finset.mem_inter.mp ha_Px).1
      have hx_eq : x = hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p) :=
        hS.eq_outNeighbor_of_adj (hS.not_isSink_of_mem_players hV ha_p) haxa
      have hne_pair : 1 < (pairChunk (Px x) j).card := by
        have := two_le_card_pairChunk (Px x) j; omega
      obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp hne_pair
      obtain ⟨b, hbC, hba⟩ : ∃ b ∈ pairChunk (Px x) j, b ≠ a :=
        if h : b₁ = a then ⟨b₂, hb₂, h ▸ hb₁₂.symm⟩ else ⟨b₁, hb₁, h⟩
      have hb_part : b ∈ part x j := by
        dsimp [part]; split_ifs
        · exact Finset.mem_union_left _ hbC
        · exact hbC
      have hb_Px : b ∈ Px x := pairChunk_subset (Px x) j hbC
      have hbx : S.Adj b x := mem_inNeighbors_iff.mp (Finset.mem_inter.mp hb_Px).1
      have hb_p : b ∈ players S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb_Px).2).1
      have hbb : b ∈ reachingPlayers S b := by
        rw [reachingPlayers_of_isSource (mem_players_iff.mp hb_p)]
        exact Finset.mem_singleton_self b
      have hb_xa : b ∈ reachingPlayers S
          (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)) := by
        rw [← hx_eq]; exact reachingPlayers_mono_of_adj hbx hbb
      exact ⟨b, hb_part, hba, fun m hm ham ↦
        hS.mem_reachingPlayers_match_of_mem_outNeighbor hV ha_p ⟨hb_xa, hba⟩ hm ham⟩
    · have ha_sing : a ∈ singletons := (Finset.mem_filter.mp haE).1
      have htx : target a = x := (Finset.mem_filter.mp haE).2
      have ha_p : a ∈ players S := (Finset.mem_sdiff.mp (hsing_sub ha_sing)).1
      obtain ⟨_, _, hy_sub⟩ := htarget_spec a ha_sing
      rw [htx] at hy_sub
      have hne_chunk : (pairChunk (Px x) j).Nonempty :=
        Finset.card_pos.mp (by have := two_le_card_pairChunk (Px x) j; omega)
      obtain ⟨b, hbC⟩ := hne_chunk
      have hba : b ≠ a := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp (hExtra_disj_chunk x x j hx_Mx) haE hbC
      have hb_part : b ∈ part x j := by
        simp only [part, hj0, ↓reduceIte]; exact Finset.mem_union_left _ hbC
      have hb_Px : b ∈ Px x := pairChunk_subset (Px x) j hbC
      have hbx : S.Adj b x := mem_inNeighbors_iff.mp (Finset.mem_inter.mp hb_Px).1
      have hb_p : b ∈ players S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb_Px).2).1
      have hbb : b ∈ reachingPlayers S b := by
        rw [reachingPlayers_of_isSource (mem_players_iff.mp hb_p)]
        exact Finset.mem_singleton_self b
      have hb_xa : b ∈ reachingPlayers S
          (hS.outNeighbor (hS.not_isSink_of_mem_players hV ha_p)) :=
        hy_sub (reachingPlayers_mono_of_adj hbx hbb)
      exact ⟨b, hb_part, hba, fun m hm ham ↦
        hS.mem_reachingPlayers_match_of_mem_outNeighbor hV ha_p ⟨hb_xa, hba⟩ hm ham⟩
  · rw [Finset.card_biUnion hgroup_disj]
    exact Finset.sum_congr rfl fun x hx ↦ hgroup_card x hx

end UpperBoundPartitions

/-! ## Section 4: Technical Upper Bound (Theorem 5) -/

section TechnicalUpperBound
variable {V : Type*} [Fintype V]

/-- **Theorem 5** (`\label{upper bound technical}`, pointwise form): For every upper-bound vertex
`u` (`IsUpperBoundVertex S u`) and every scoring system `σ`, `dim(S, σ)` is at most
`(|P(S)| - |P(u)|) + (dim(S_u, σ_u) - ∑_{x ∈ M(S) \ V(S_u)} ⌊|N⁻(x) ∩ (P(S) \ P(u))| / 2⌋)`. -/
theorem metricDim_le_upperBoundTechnical [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (σ : ScoringSystem S)
    {u : V} (hu : IsUpperBoundVertex S u) :
    metricDim S σ ≤
      ((players S).card - (reachingPlayers S u).card) +
        (metricDim (subtournament S u) (subScoringSystem hS u σ) -
          ∑ x ∈ (matchVertices S).filter
            (fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)),
            ((inNeighbors S x) ∩ (players S \ reachingPlayers S u)).card / 2) := by
  classical
  by_cases hV : 2 ≤ Fintype.card V
  · obtain ⟨𝒜, h𝒜_ne, h𝒜_disj, h𝒜_union, h𝒜_pair, h𝒜_card⟩ :=
      exists_partition_of_isUpperBoundVertex hS hV u hu
    obtain ⟨ℬu₀, hℬu₀_card, hℬu₀_res⟩ :=
      metricDim_spec (subtournament S u) (subScoringSystem hS u σ)
    have hsub_u : reachingPlayers S u ⊆ players S := reachingPlayers_subset_players S u
    have hcard_diff :
        (players S \ reachingPlayers S u).card =
          (players S).card - (reachingPlayers S u).card :=
      Finset.card_sdiff_of_subset hsub_u
    by_cases hℬu₀_ne : ℬu₀.Nonempty
    · obtain ⟨ℬ, hℬ_card, hℬ_res⟩ := exists_isResolvingSet_of_partition hS u ℬu₀ hℬu₀_ne
        𝒜 h𝒜_ne h𝒜_disj h𝒜_union h𝒜_pair
      refine (metricDim_le_of_isResolvingSet (hℬ_res σ hℬu₀_res)).trans ?_
      rw [hℬ_card, hcard_diff, hℬu₀_card, h𝒜_card]
    · rw [Finset.not_nonempty_iff_eq_empty] at hℬu₀_ne
      have hdim0 : metricDim (subtournament S u) (subScoringSystem hS u σ) = 0 := by
        rw [← hℬu₀_card, hℬu₀_ne, Finset.card_empty]
      let hSu := hS.isSingleEliminationTournament_subtournament u
      have hsub_br : Subsingleton (Bracket (subtournament S u)) := ⟨fun B₁ B₂ ↦ by
        by_contra hne
        obtain ⟨B₀, hB₀, _⟩ := hℬu₀_res B₁ (Ne.symm hne)
        rw [hℬu₀_ne, Finset.coe_empty] at hB₀
        exact Set.notMem_empty B₀ hB₀⟩
      have hplayers_sub_le : (players (subtournament S u)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        let B₀ := Classical.choice hSu.nonempty_bracket
        let B₁ := modifyBracket (subtournament S u) B₀ a ha
        let B₂ := modifyBracket (subtournament S u) B₀ b hb
        have h1 : B₁ hSu.sink = a := by
          dsimp [B₁]
          exact modifyBracket_apply_of_mem ha (hSu.reachingPlayers_sink ▸ ha)
        have h2 : B₂ hSu.sink = b := by
          dsimp [B₂]
          exact modifyBracket_apply_of_mem hb (hSu.reachingPlayers_sink ▸ hb)
        exact hab (h1.symm.trans ((congrArg (fun C : Bracket (subtournament S u) ↦ C hSu.sink)
          (Subsingleton.elim B₁ B₂)).trans h2))
      have hPu_le1 : (reachingPlayers S u).card ≤ 1 := by
        have hmap : (players (subtournament S u)).card = (reachingPlayers S u).card := by
          rw [← hSu.reachingPlayers_sink, hS.subtournament_sink u,
            subtournament_card_reachingPlayers S u ⟨u, Finset.Subset.refl _⟩]
        exact hmap ▸ hplayers_sub_le
      have hp_ge2 : 2 ≤ (players S).card := by
        by_contra hlt2; push Not at hlt2
        have hm_empty : matchVertices S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          exact absurd (hS.matchVertices_nonempty_iff_two_le_card_players.mp ⟨x, hx⟩)
            (not_le_of_gt hlt2)
        have hV1 := card_players_add_card_matchVertices S
        rw [hm_empty, Finset.card_empty, add_zero] at hV1
        omega
      have h𝒜_pos : 1 ≤ 𝒜.card := by
        by_contra h0; push Not at h0
        have h𝒜_e : 𝒜 = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [h𝒜_e, Finset.biUnion_empty] at h𝒜_union
        have hdiff_empty := congrArg Finset.card h𝒜_union
        rw [Finset.card_empty, hcard_diff] at hdiff_empty
        omega
      let B₀ := Classical.choice hSu.nonempty_bracket
      let ℬu' : Finset (Bracket (subtournament S u)) := {B₀}
      have hℬu'_res : IsResolvingSet (subScoringSystem hS u σ)
          (ℬu' : Set (Bracket (subtournament S u))) :=
        hℬu₀_res.mono (by simp [hℬu₀_ne])
      obtain ⟨ℬ, hℬ_card, hℬ_res⟩ := exists_isResolvingSet_of_partition hS u ℬu'
        (Finset.singleton_nonempty B₀) 𝒜 h𝒜_ne h𝒜_disj h𝒜_union h𝒜_pair
      refine (metricDim_le_of_isResolvingSet (hℬ_res σ hℬu'_res)).trans ?_
      rw [hℬ_card, hcard_diff, hdim0, Finset.card_singleton]
      have h1 : 1 - 𝒜.card = 0 := by omega
      have h2 : 0 - ∑ x ∈ (matchVertices S).filter
          (fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)),
          ((inNeighbors S x) ∩ (players S \ reachingPlayers S u)).card / 2 = 0 :=
        Nat.zero_sub _
      rw [h1, h2]
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsub_br : Subsingleton (Bracket S) := ⟨fun B₁ B₂ ↦ by ext v; exact hsub.elim _ _⟩
    have hemp_res : IsResolvingSet σ ((∅ : Finset (Bracket S)) : Set (Bracket S)) :=
      fun B₁ B₂ hne ↦ absurd (hsub_br.elim B₂ B₁) hne
    exact (metricDim_le_of_isResolvingSet hemp_res).trans (by simp)

/-- **Theorem 5** (`\label{upper bound technical}`, `Finset.inf'` form): For every
single-elimination tournament `S` and scoring system `σ`, `dim(S, σ)` is at most the minimum over
`u ∈ upperBoundVertices S` of
`(|P(S)| - |P(u)|) + (dim(S_u, σ_u) - ∑_{x ∈ M(S) \ V(S_u)} ⌊|N⁻(x) ∩ (P(S) \ P(u))| / 2⌋)`. -/
theorem metricDim_le_inf_upperBoundVertices [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) (σ : ScoringSystem S) :
    metricDim S σ ≤
      (upperBoundVertices S).inf' (upperBoundVertices_nonempty hS) fun u ↦
        ((players S).card - (reachingPlayers S u).card) +
          (metricDim (subtournament S u) (subScoringSystem hS u σ) -
            ∑ x ∈ (matchVertices S).filter
              (fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)),
              ((inNeighbors S x) ∩ (players S \ reachingPlayers S u)).card / 2) := by
  refine Finset.le_inf' _ _ fun u hu ↦ ?_
  exact metricDim_le_upperBoundTechnical hS σ (mem_upperBoundVertices_iff.mp hu)

end TechnicalUpperBound

/-! ## Section 5: Universal Upper Bound (Theorem 2) and 1-Match Sharpness -/

section UniversalUpperBound
variable {V : Type*} [Fintype V]

/-- A 1-match single-elimination tournament has metric dimension `|P(S)| - 1` under every
scoring system `σ`. -/
theorem metricDim_eq_card_players_sub_one_of_card_matchVertices_eq_one
    {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (hm1 : (matchVertices S).card = 1) (σ : ScoringSystem S) :
    metricDim S σ = (players S).card - 1 := by
  classical
  have hm_ne : (matchVertices S).Nonempty := Finset.card_pos.mp (by omega)
  have hp_ge2 : 2 ≤ (players S).card := hS.matchVertices_nonempty_iff_two_le_card_players.mp hm_ne
  have hz_m : hS.sink ∈ matchVertices S := by
    rw [mem_matchVertices_iff]
    intro hs
    have h1 := hS.reachingPlayers_sink
    rw [reachingPlayers_of_isSource hs] at h1
    rw [← h1, Finset.card_singleton] at hp_ge2
    omega
  have hm_eq : matchVertices S = {hS.sink} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hz_m, fun y hy ↦ by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hm1
        have hz' : hS.sink = z := by simpa [hz] using hz_m
        have hy' : y = z := by simpa [hz] using hy
        exact hy'.trans hz'.symm⟩
  have hge : (players S).card - 1 ≤ metricDim S σ := by
    have hin_card1 : ∀ v ∈ inNeighbors S hS.sink, (reachingPlayers S v).card = 1 := by
      intro v hv
      have hv_nsink : v ≠ hS.sink := fun heq ↦ by
        rw [heq] at hv
        exact hS.isAcyclic.isLoopless hS.sink (mem_inNeighbors_iff.mp hv)
      have hv_src : S.IsSource v := by
        by_contra hns
        have hv_m : v ∈ matchVertices S := mem_matchVertices_iff.mpr hns
        rw [hm_eq, Finset.mem_singleton] at hv_m
        exact hv_nsink hv_m
      rw [reachingPlayers_of_isSource hv_src, Finset.card_singleton]
    have hsup : Finset.sup' (inNeighbors S hS.sink)
        (mem_matchVertices_iff_inNeighbors_nonempty.mp hz_m)
        (fun v ↦ (reachingPlayers S v).card) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun v hv ↦ (hin_card1 v hv).le) ?_
      obtain ⟨v, hv⟩ := mem_matchVertices_iff_inNeighbors_nonempty.mp hz_m
      calc 1 = (reachingPlayers S v).card := (hin_card1 v hv).symm
        _ ≤ _ := Finset.le_sup' (fun v ↦ (reachingPlayers S v).card) hv
    have hgap : vertexPlayerGap hS ⟨hS.sink, hz_m⟩ = (players S).card - 1 := by
      rw [vertexPlayerGap_def, hS.reachingPlayers_sink, hsup]
    exact hgap ▸ (vertexPlayerGap_le_maxPlayerGap hS ⟨hS.sink, hz_m⟩).trans
      (maxPlayerGap_le_metricDim hS σ)
  have hle : metricDim S σ ≤ (players S).card - 1 := by
    obtain ⟨a₀, ha₀⟩ := hS.players_nonempty
    let singletonBracket : {a : V // a ∈ (players S).erase a₀} → Bracket S := fun a ↦
      let ha_p : a.1 ∈ players S := (Finset.mem_erase.mp a.2).2
      { toFun := fun v ↦ if S.IsSource v then v else a.1
        isSource_apply' := fun v ↦ by
          by_cases hv : S.IsSource v
          · simp [hv]
          · simp [hv, mem_players_iff.mp ha_p]
        map_source' := fun v hv ↦ by simp [hv]
        exists_adj_apply_eq' := fun u hu ↦ by
          have hu_sink : u = hS.sink := by
            have hu_m : u ∈ matchVertices S := mem_matchVertices_iff.mpr hu
            rwa [hm_eq, Finset.mem_singleton] at hu_m
          subst hu_sink
          have ha_ns : ¬ S.IsSink a.1 := fun hs ↦ by
            have := hS.eq_sink_of_isSink hs
            rw [this] at ha_p
            exact (mem_matchVertices_iff.mp hz_m) (mem_players_iff.mp ha_p)
          have hout_m : hS.outNeighbor ha_ns ∈ matchVertices S :=
            mem_matchVertices_iff.mpr fun hs ↦ hs a.1 (hS.adj_outNeighbor ha_ns)
          rw [hm_eq, Finset.mem_singleton] at hout_m
          refine ⟨a.1, hout_m ▸ hS.adj_outNeighbor ha_ns, ?_⟩
          simp [hu, mem_players_iff.mp ha_p] }
    let ℬ : Finset (Bracket S) := ((players S).erase a₀).attach.image singletonBracket
    have hℬ_res : IsResolvingSet σ (ℬ : Set (Bracket S)) := by
      rw [isResolvingSet_iff]
      intro B B' hne
      have hsink_ne : B hS.sink ≠ B' hS.sink := by
        intro heq
        apply hne; ext v
        by_cases hv : S.IsSource v
        · exact (B.map_source hv).trans (B'.map_source hv).symm
        · have hv_m : v ∈ matchVertices S := mem_matchVertices_iff.mpr hv
          rw [hm_eq, Finset.mem_singleton] at hv_m
          exact hv_m ▸ heq
      have hmem_of_ne : ∀ {b : V}, b ∈ players S → b ≠ a₀ →
          ∃ B₀ ∈ ℬ, B₀ hS.sink = b := by
        intro b hb hb_ne
        let sb := singletonBracket ⟨b, Finset.mem_erase.mpr ⟨hb_ne, hb⟩⟩
        refine ⟨sb, Finset.mem_image.mpr ⟨⟨b, _⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        dsimp [sb, singletonBracket]
        simp [mem_matchVertices_iff.mp hz_m]
      have hscore_of_match : ∀ B₀ B₁ : Bracket S,
          score σ B₀ B₁ = if B₀ hS.sink = B₁ hS.sink then σ ⟨hS.sink, hz_m⟩ else 0 := by
        intro B₀ B₁
        have huniv : (Finset.univ : Finset (matchVertices S)) = {⟨hS.sink, hz_m⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          rw [hm_eq, Finset.mem_singleton] at hx; exact hx
        rw [score_def, Finset.sum_filter, huniv, Finset.sum_singleton]
      by_cases hB_eq : B hS.sink = a₀
      · have hB'_ne : B' hS.sink ≠ a₀ := fun h ↦ hsink_ne (hB_eq.trans h.symm)
        obtain ⟨B₀, hB₀_mem, hB₀_val⟩ := hmem_of_ne (B'.apply_mem_players hS.sink) hB'_ne
        refine ⟨B₀, Finset.mem_coe.mpr hB₀_mem, ?_⟩
        rw [hscore_of_match, hscore_of_match, hB₀_val,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsink_ne.symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        exact (σ.pos ⟨hS.sink, hz_m⟩).ne
      · obtain ⟨B₀, hB₀_mem, hB₀_val⟩ := hmem_of_ne (B.apply_mem_players hS.sink) hB_eq
        refine ⟨B₀, Finset.mem_coe.mpr hB₀_mem, ?_⟩
        rw [hscore_of_match, hscore_of_match, hB₀_val,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsink_ne)]
        exact (σ.pos ⟨hS.sink, hz_m⟩).ne'
    calc metricDim S σ
        ≤ ℬ.card := metricDim_le_of_isResolvingSet hℬ_res
      _ ≤ ((players S).erase a₀).attach.card := Finset.card_image_le
      _ = ((players S).erase a₀).card := Finset.card_attach
      _ = (players S).card - 1 := Finset.card_erase_of_mem ha₀
  exact le_antisymm hle hge

/-- **Theorem 2**: For every single-elimination tournament `S` with `n`
players and every scoring system `σ`, `dim(S, σ) ≤ n - 1`. -/
theorem metricDim_le_card_players_sub_one {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (σ : ScoringSystem S) : metricDim S σ ≤ (players S).card - 1 := by
  classical
  by_cases hp2 : 2 ≤ (players S).card
  · have hV : 2 ≤ Fintype.card V :=
      hp2.trans (Finset.card_le_univ (players S) |>.trans_eq (Finset.card_univ))
    by_cases hex : ∃ a ∈ players S, IsUpperBoundVertex S a
    · obtain ⟨a, ha, ha_ub⟩ := hex
      have htech := metricDim_le_upperBoundTechnical hS σ ha_ub
      have hPa : (reachingPlayers S a).card = 1 := by
        rw [reachingPlayers_of_isSource (mem_players_iff.mp ha), Finset.card_singleton]
      have hdim_a : metricDim (subtournament S a) (subScoringSystem hS a σ) = 0 := by
        have hsub : Subsingleton (SubtournamentVertex S a) := ⟨fun v₁ v₂ ↦ Subtype.ext (by
          have heq : ∀ v : SubtournamentVertex S a, v.1 = a := fun v ↦ by
            obtain ⟨b, hb⟩ := hS.reachingPlayers_nonempty v.1
            have hba : b = a := by
              have h1 := v.2 hb
              rwa [reachingPlayers_of_isSource (mem_players_iff.mp ha),
                Finset.mem_singleton] at h1
            have hsub' : reachingPlayers S a ⊆ reachingPlayers S v.1 := fun c hc ↦ by
              rw [reachingPlayers_of_isSource (mem_players_iff.mp ha),
                Finset.mem_singleton] at hc
              subst hba
              rw [hc]
              exact hb
            exact hS.reachingPlayers_eq_iff.mp (Finset.Subset.antisymm v.2 hsub')
          exact (heq v₁).trans (heq v₂).symm)⟩
        have hsub_br : Subsingleton (Bracket (subtournament S a)) :=
          ⟨fun B₁ B₂ ↦ Bracket.ext (funext fun v ↦ hsub.elim (B₁ v) (B₂ v))⟩
        have hemp_res : IsResolvingSet (subScoringSystem hS a σ)
            ((∅ : Finset (Bracket (subtournament S a))) : Set (Bracket (subtournament S a))) :=
          fun B₁ B₂ hne ↦ absurd (hsub_br.elim B₂ B₁) hne
        exact Nat.eq_zero_of_le_zero ((metricDim_le_of_isResolvingSet hemp_res).trans (by simp))
      rw [hPa, hdim_a, Nat.zero_sub, add_zero] at htech
      exact htech
    · push Not at hex
      have hm_ne : (matchVertices S).Nonempty :=
        hS.matchVertices_nonempty_iff_two_le_card_players.mpr hp2
      obtain ⟨x, hx_m, hx_min⟩ :=
        Finset.exists_min_image (matchVertices S) (fun y ↦ (reachingPlayers S y).card) hm_ne
      have hx_ub : IsUpperBoundVertex S x := by
        rw [isUpperBoundVertex_iff]
        rintro ⟨y, hy_out, a, ha_p, hin_eq⟩
        have ha_not_ub := hex a ha_p
        rw [isUpperBoundVertex_iff, not_not] at ha_not_ub
        obtain ⟨y', hy'_out, a', ha'_p, hin'_eq⟩ := ha_not_ub
        have hay : S.Adj a y := by
          have : a ∈ inNeighbors S y := by rw [hin_eq]; simp
          exact mem_inNeighbors_iff.mp this
        have hay' : S.Adj a y' := mem_outNeighbors_iff.mp hy'_out
        have hy_eq : y' = y := hS.eq_of_adj_left hay' hay
        rw [hy_eq] at hin'_eq
        have hx_in : x ∈ inNeighbors S y := by rw [hin_eq]; simp
        rw [hin'_eq, Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | rfl
        · exact absurd ha'_p (not_mem_players_iff_mem_matchVertices.mpr hx_m)
        · exact absurd ha_p (not_mem_players_iff_mem_matchVertices.mpr hx_m)
      let hSx := hS.isSingleEliminationTournament_subtournament x
      have hm_sub : matchVertices (subtournament S x) = {⟨x, Finset.Subset.refl _⟩} := by
        ext v
        simp only [subtournament_mem_matchVertices_iff, Finset.mem_singleton, Subtype.ext_iff]
        refine ⟨fun hv_m ↦ ?_, fun hvx ↦ ?_⟩
        · by_contra hne
          have hss : reachingPlayers S v.1 ⊂ reachingPlayers S x :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨v.2, fun heq ↦ hne (hS.reachingPlayers_eq_iff.mp heq)⟩
          have hlt := Finset.card_lt_card hss
          exact Nat.not_lt.mpr (hx_min v.1 hv_m) hlt
        · rw [hvx]; exact hx_m
      have hm_sub_card : (matchVertices (subtournament S x)).card = 1 := by
        rw [hm_sub, Finset.card_singleton]
      have hdim_x : metricDim (subtournament S x) (subScoringSystem hS x σ) =
          (reachingPlayers S x).card - 1 := by
        rw [metricDim_eq_card_players_sub_one_of_card_matchVertices_eq_one hSx hm_sub_card,
          ← hSx.reachingPlayers_sink, hS.subtournament_sink x,
          subtournament_card_reachingPlayers S x ⟨x, Finset.Subset.refl _⟩]
      have hPx_ge2 : 2 ≤ (reachingPlayers S x).card :=
        hS.two_le_card_reachingPlayers_of_mem_matchVertices hx_m
      have hPx_le : (reachingPlayers S x).card ≤ (players S).card :=
        Finset.card_le_card (reachingPlayers_subset_players S x)
      have htech := metricDim_le_upperBoundTechnical hS σ hx_ub
      rw [hdim_x] at htech
      omega
  · have hm_empty : matchVertices S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx; exact hp2 (hS.matchVertices_nonempty_iff_two_le_card_players.mp ⟨x, hx⟩)
    have hV1 := card_players_add_card_matchVertices S
    rw [hm_empty, Finset.card_empty, add_zero] at hV1
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsub_br : Subsingleton (Bracket S) := ⟨fun B₁ B₂ ↦ by ext v; exact hsub.elim _ _⟩
    have hemp_res : IsResolvingSet σ ((∅ : Finset (Bracket S)) : Set (Bracket S)) :=
      fun B₁ B₂ hne ↦ absurd (hsub_br.elim B₂ B₁) hne
    exact (metricDim_le_of_isResolvingSet hemp_res).trans (by simp)

/-- The star 1-match tournament on `Fin (n + 1)` with players `0, ..., n - 1` and sink `n`. -/
def starTournament (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj u v := u.1 < n ∧ v.1 = n

/-- Definitional expansion of `starTournament`. -/
theorem starTournament_def (n : ℕ) :
    starTournament n = { Adj := fun u v : Fin (n + 1) ↦ u.1 < n ∧ v.1 = n } := by rfl

/-- Adjacency characterization for `starTournament`. -/
@[simp, grind =] theorem starTournament_adj {n : ℕ} {u v : Fin (n + 1)} :
    (starTournament n).Adj u v ↔ u.1 < n ∧ v.1 = n := by rfl

private lemma starTournament_isSink_iff {n : ℕ} {v : Fin (n + 1)} :
    (starTournament n).IsSink v ↔ v = Fin.last n := by
  refine ⟨fun hv ↦ Fin.ext ?_, fun hv w hw ↦ ?_⟩
  · by_contra hne
    have hne' : v.1 ≠ n := fun h ↦ hne (by simpa [Fin.val_last] using h)
    have hlt : v.1 < n := by have := v.2; omega
    exact hv (Fin.last n) ((starTournament_adj).mpr ⟨hlt, rfl⟩)
  · rw [hv, starTournament_adj] at hw
    have : (Fin.last n).1 < n := hw.1
    simp only [Fin.val_last] at this
    omega

private lemma starTournament_isSource_iff {n : ℕ} (hn : 2 ≤ n) {v : Fin (n + 1)} :
    (starTournament n).IsSource v ↔ v ≠ Fin.last n := by
  refine ⟨fun hv hlast ↦ ?_, fun hne w hw ↦ ?_⟩
  · rw [hlast] at hv
    exact hv ⟨0, by omega⟩ ((starTournament_adj).mpr ⟨by dsimp; omega, rfl⟩)
  · rw [starTournament_adj] at hw
    exact hne (Fin.ext hw.2)

/-- For every `n ≥ 2`, `starTournament n` is a single-elimination tournament. -/
theorem isSingleEliminationTournament_starTournament {n : ℕ} (hn : 2 ≤ n) :
    IsSingleEliminationTournament (starTournament n) := by
  classical
  refine ⟨⟨Fin.last n, starTournament_isSink_iff.mpr rfl,
      fun z hz ↦ starTournament_isSink_iff.mp hz⟩, ?_, ?_, ?_⟩
  · intro v hv
    have hv_ne : v ≠ Fin.last n := mt starTournament_isSink_iff.mpr hv
    have hne' : v.1 ≠ n := fun h ↦ hv_ne (Fin.ext (by simpa [Fin.val_last] using h))
    have hlt : v.1 < n := by have := v.2; omega
    have hout : outNeighbors (starTournament n) v = {Fin.last n} := by
      ext w
      simp only [mem_outNeighbors_iff, starTournament_adj, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_last]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hlt, hw⟩⟩
    rw [← card_outNeighbors, hout, Finset.card_singleton]
  · intro v htr
    obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp htr
    rw [starTournament_adj] at hvw
    have hwn : w = Fin.last n := Fin.ext hvw.2
    subst hwn
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with heq | htr'
    · have h1 := hvw.1
      rw [heq, Fin.val_last] at h1
      exact Nat.lt_irrefl n h1
    · obtain ⟨u, hwu, _⟩ := TransGen.head'_iff.mp htr'
      exact starTournament_isSink_iff.mpr rfl u hwu
  · intro v
    by_cases hv : v = Fin.last n
    · subst hv
      have hin : inNeighbors (starTournament n) (Fin.last n) =
          Finset.univ.erase (Fin.last n) := by
        ext u
        simp only [mem_inNeighbors_iff, starTournament_adj, Finset.mem_erase, Finset.mem_univ,
          and_true, ne_eq, Fin.ext_iff, Fin.val_last]
        have := u.2; omega
      rw [← card_inNeighbors, hin, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    · rw [isSource_iff_inDegree_eq_zero.mp ((starTournament_isSource_iff hn).mpr hv)]
      omega

/-- **1-match sharpness of Theorem 2** (`Brackets.tex:255`): For every `n ≥ 2`, there exists a
single-elimination tournament `S` with `n` players such that `dim(S, σ) = n - 1` for every scoring
system `σ`. -/
theorem exists_tournament_metricDim_eq_card_players_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ (S : Digraph (Fin (n + 1))) (_ : IsSingleEliminationTournament S),
      (players S).card = n ∧ ∀ σ : ScoringSystem S, metricDim S σ = n - 1 := by
  classical
  let S := starTournament n
  have hS := isSingleEliminationTournament_starTournament hn
  have hp : players S = Finset.univ.erase (Fin.last n) := by
    ext v; simp [S, starTournament_isSource_iff hn]
  have hm : matchVertices S = {Fin.last n} := by
    ext v; simp [S, starTournament_isSource_iff hn]
  have hp_card : (players S).card = n := by
    rw [hp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hm_card : (matchVertices S).card = 1 := by rw [hm, Finset.card_singleton]
  refine ⟨S, hS, hp_card, fun σ ↦ ?_⟩
  rw [metricDim_eq_card_players_sub_one_of_card_matchVertices_eq_one hS hm_card σ, hp_card]

end UniversalUpperBound
end Papers.arxiv_2602_06950
