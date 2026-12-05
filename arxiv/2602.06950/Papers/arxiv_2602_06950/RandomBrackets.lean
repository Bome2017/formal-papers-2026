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

public import Papers.arxiv_2602_06950.StandardTournaments

/-!
# Random Brackets and Resolution Probability Bounds (Section 6, Problem 1)

Formalization of Section 6 (`Problem 1`, `Brackets.tex:858–868`) from Sam Spiro,
*Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`), concerning the probability
`Pr[ℬ σ-resolves R]` that a set `ℬ` of `t` brackets distinguishes a uniformly random bracket `R`
from every other bracket under scoring system `σ`.

## Main declarations

- **Resolution count, uniform probability, and maximum over `t`-bracket sets**:
  `resolvedBracketCount`, `resolvedBracketCount_def`, `resolvedBracketProb`,
  `resolvedBracketProb_def`, `maxResolvedProb`, `maxResolvedProb_def`,
  `resolvedBracketCount_le_card`, `resolvedBracketProb_nonneg`, `resolvedBracketProb_le_one`,
  `resolvedBracketProb_eq_one_of_isResolvingSet`, `resolvedBracketProb_empty`,
  `resolvedBracketProb_le_maxResolvedProb`, `maxResolvedProb_le_of_forall`,
  `resolvedBracketProb_mapIso`, `half_card_players_le_card_bracket_of_isStandardTournament`
- **Standard tournament uniform bound & tightness at `t = n / 2` (`Brackets.tex:864–865, 868`)**:
  `resolvedBracketProb_le_one_sub_sq_of_isStandardTournament`, `one_sub_sq_two_mul_div_eq`,
  `maxResolvedProb_le_one_sub_sq_of_isStandardTournament`,
  `exists_resolvedBracketProb_eq_one_at_half_of_isStandardTournament`,
  `maxResolvedProb_eq_one_at_half_of_isStandardTournament`,
  `exists_resolvedBracketProb_gt_one_sub_sq_above_half`
- **Bounded score-value & identically-1 bounds (`Brackets.tex:866–867`)**:
  `resolvedBracketCount_le_pow_of_score_mem`, `resolvedBracketCount_le_pow`,
  `resolvedBracketProb_le_pow_div_card`, `resolvedBracketProb_ones_le_of_isStandardTournament`,
  `maxResolvedProb_ones_le_of_isStandardTournament`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Section 6, Problem 1 (`lines 858–868`).

## Formalization Notes

None.
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Resolution Count, Uniform Probability, and Maximum Over `t`-Bracket Sets -/

section ProbabilityAPI
variable {V : Type*} [Fintype V]

/-- Number of brackets `R` of `S` that are `σ`-resolved by the bracket set `ℬ`. -/
noncomputable def resolvedBracketCount {S : Digraph V} (σ : ScoringSystem S)
    (ℬ : Finset (Bracket S)) : ℕ :=
  (@Finset.filter (Bracket S) (fun R ↦ ResolvesBracket σ (ℬ : Set (Bracket S)) R)
    (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `resolvedBracketCount`. -/
theorem resolvedBracketCount_def {S : Digraph V} (σ : ScoringSystem S) (ℬ : Finset (Bracket S)) :
    resolvedBracketCount σ ℬ = (@Finset.filter (Bracket S)
      (fun R ↦ ResolvesBracket σ (ℬ : Set (Bracket S)) R)
      (Classical.decPred _) Finset.univ).card := by rfl

/-- Uniform probability `Pr[ℬ σ-resolves R]` that a uniformly random bracket `R` of `S` is
`σ`-resolved by `ℬ`. -/
noncomputable def resolvedBracketProb {S : Digraph V} (σ : ScoringSystem S)
    (ℬ : Finset (Bracket S)) : ℝ :=
  (resolvedBracketCount σ ℬ : ℝ) / (Fintype.card (Bracket S) : ℝ)

/-- Definitional expansion of `resolvedBracketProb`. -/
theorem resolvedBracketProb_def {S : Digraph V} (σ : ScoringSystem S) (ℬ : Finset (Bracket S)) :
    resolvedBracketProb σ ℬ =
      (resolvedBracketCount σ ℬ : ℝ) / (Fintype.card (Bracket S) : ℝ) := by rfl

/-- Maximum resolution probability `max_{|ℬ| = t} Pr[ℬ σ-resolves R]` over all `t`-element
sets of brackets of a single-elimination tournament `S`. -/
noncomputable def maxResolvedProb {S : Digraph V} (_hS : IsSingleEliminationTournament S)
    (σ : ScoringSystem S) (t : ℕ) (ht : t ≤ Fintype.card (Bracket S)) : ℝ :=
  Finset.sup' ((Finset.univ : Finset (Bracket S)).powersetCard t)
    (Finset.powersetCard_nonempty.mpr (by simpa using ht)) (resolvedBracketProb σ)

/-- Definitional expansion of `maxResolvedProb`. -/
theorem maxResolvedProb_def {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (σ : ScoringSystem S) (t : ℕ) (ht : t ≤ Fintype.card (Bracket S)) :
    maxResolvedProb hS σ t ht = Finset.sup' ((Finset.univ : Finset (Bracket S)).powersetCard t)
      (Finset.powersetCard_nonempty.mpr (by simpa using ht)) (resolvedBracketProb σ) := by rfl

theorem resolvedBracketCount_le_card {S : Digraph V} (σ : ScoringSystem S)
    (ℬ : Finset (Bracket S)) : resolvedBracketCount σ ℬ ≤ Fintype.card (Bracket S) := by
  classical
  rw [resolvedBracketCount_def]
  exact (Finset.card_filter_le _ _).trans Finset.card_univ.le

theorem resolvedBracketCount_mono {S : Digraph V} (σ : ScoringSystem S)
    {ℬ₁ ℬ₂ : Finset (Bracket S)} (hsub : ℬ₁ ⊆ ℬ₂) :
    resolvedBracketCount σ ℬ₁ ≤ resolvedBracketCount σ ℬ₂ := by
  classical
  rw [resolvedBracketCount_def, resolvedBracketCount_def]
  refine Finset.card_le_card fun R hR ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
  intro R' hne; obtain ⟨B₀, hB₀, hsc⟩ := hR hne
  exact ⟨B₀, Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hB₀)), hsc⟩

theorem resolvedBracketProb_nonneg {S : Digraph V} (σ : ScoringSystem S)
    (ℬ : Finset (Bracket S)) : 0 ≤ resolvedBracketProb σ ℬ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem resolvedBracketProb_le_one {S : Digraph V} (σ : ScoringSystem S)
    (ℬ : Finset (Bracket S)) : resolvedBracketProb σ ℬ ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (resolvedBracketCount_le_card σ ℬ)) (Nat.cast_nonneg _)

theorem resolvedBracketProb_mono {S : Digraph V} (σ : ScoringSystem S)
    {ℬ₁ ℬ₂ : Finset (Bracket S)} (hsub : ℬ₁ ⊆ ℬ₂) :
    resolvedBracketProb σ ℬ₁ ≤ resolvedBracketProb σ ℬ₂ :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (resolvedBracketCount_mono σ hsub)) (Nat.cast_nonneg _)

/-- Every `σ`-resolving set resolves a uniformly random bracket with probability `1`. -/
theorem resolvedBracketProb_eq_one_of_isResolvingSet {S : Digraph V}
    (hS : IsSingleEliminationTournament S) {σ : ScoringSystem S} {ℬ : Finset (Bracket S)}
    (hres : IsResolvingSet σ (ℬ : Set (Bracket S))) : resolvedBracketProb σ ℬ = 1 := by
  classical
  have huniv : (@Finset.filter (Bracket S) (fun R ↦ ResolvesBracket σ (ℬ : Set (Bracket S)) R)
      (Classical.decPred _) Finset.univ) = Finset.univ := by
    ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hres R
  rw [resolvedBracketProb_def, resolvedBracketCount_def, huniv, Finset.card_univ,
    div_self (Nat.cast_ne_zero.mpr hS.card_bracket_pos.ne')]

/-- On a single-elimination tournament with at least `2` players, the empty set resolves no
bracket and thus has resolution probability `0`. -/
theorem resolvedBracketProb_empty {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (h2 : 2 ≤ (players S).card) (σ : ScoringSystem S) : resolvedBracketProb σ ∅ = 0 := by
  classical
  obtain ⟨a, ha, b, hb, hab, _⟩ := hS.exists_players_meetMatch_eq_sink h2
  have hcnt : resolvedBracketCount σ ∅ = 0 := by
    rw [resolvedBracketCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro R _ hR
    let c := if R hS.sink = a then b else a
    have hc : c ∈ players S := by dsimp [c]; split_ifs <;> assumption
    have hne : modifyBracket S R c hc ≠ R := fun heq ↦ by
      have hs := congrArg (fun B : Bracket S ↦ B hS.sink) heq
      rw [modifyBracket_apply_of_mem hc (hS.reachingPlayers_sink.symm ▸ hc)] at hs
      dsimp [c] at hs; split_ifs at hs with hRa
      · exact hab (hs.trans hRa).symm
      · exact hRa hs.symm
    obtain ⟨B₀, hB₀, _⟩ := hR hne; exact Finset.notMem_empty B₀ hB₀
  rw [resolvedBracketProb_def, hcnt, Nat.cast_zero, zero_div]

theorem resolvedBracketProb_le_maxResolvedProb {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (σ : ScoringSystem S) {t : ℕ}
    (ht : t ≤ Fintype.card (Bracket S)) {ℬ : Finset (Bracket S)} (hcard : ℬ.card = t) :
    resolvedBracketProb σ ℬ ≤ maxResolvedProb hS σ t ht :=
  Finset.le_sup' (resolvedBracketProb σ)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ ℬ, hcard⟩)

theorem resolvedBracketProb_le_maxResolvedProb_of_card_le {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (σ : ScoringSystem S) {t : ℕ}
    (ht : t ≤ Fintype.card (Bracket S)) {ℬ : Finset (Bracket S)} (hcard : ℬ.card ≤ t) :
    resolvedBracketProb σ ℬ ≤ maxResolvedProb hS σ t ht := by
  obtain ⟨ℬ', hsub, hcard'⟩ := Finset.exists_superset_card_eq hcard (by simpa using ht)
  exact (resolvedBracketProb_mono σ hsub).trans
    (resolvedBracketProb_le_maxResolvedProb hS σ ht hcard')

theorem maxResolvedProb_le_of_forall {S : Digraph V} (hS : IsSingleEliminationTournament S)
    (σ : ScoringSystem S) {t : ℕ} (ht : t ≤ Fintype.card (Bracket S)) {c : ℝ}
    (hc : ∀ ℬ : Finset (Bracket S), ℬ.card = t → resolvedBracketProb σ ℬ ≤ c) :
    maxResolvedProb hS σ t ht ≤ c :=
  Finset.sup'_le _ _ fun ℬ hℬ ↦ hc ℬ (Finset.mem_powersetCard.mp hℬ).2

/-- Bracket resolution is preserved under digraph isomorphism. -/
theorem resolvesBracket_mapIso_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (σ : ScoringSystem D) (ℬ : Finset (Bracket D)) (R : Bracket D) :
    ResolvesBracket (σ.mapIso φ)
      ((ℬ.map (Bracket.equivOfIso φ).toEmbedding : Finset (Bracket E)) : Set (Bracket E))
      (R.mapIso φ) ↔ ResolvesBracket σ (ℬ : Set (Bracket D)) R := by
  rw [resolvesBracket_iff, resolvesBracket_iff]
  refine ⟨fun h R' hne ↦ ?_, fun h C' hne ↦ ?_⟩
  · obtain ⟨C₀, hC₀, hsc⟩ := h (fun heq ↦ hne ((Bracket.equivOfIso φ).injective heq))
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hC₀)
    refine ⟨B₀, Finset.mem_coe.mpr hB₀, fun heq ↦ hsc ?_⟩
    change score (σ.mapIso φ) (B₀.mapIso φ) (R.mapIso φ) =
      score (σ.mapIso φ) (B₀.mapIso φ) (R'.mapIso φ)
    rw [score_mapIso, score_mapIso, heq]
  · let R' := C'.mapIso φ.symm
    have hC' : C' = R'.mapIso φ := by ext w; simp [R']
    obtain ⟨B₀, hB₀, hsc⟩ := h (show R' ≠ R from fun heq ↦ hne (by rw [hC', heq]))
    refine ⟨B₀.mapIso φ, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨B₀, hB₀, rfl⟩), fun heq ↦ hsc ?_⟩
    rw [hC', score_mapIso, score_mapIso] at heq; exact heq

/-- Uniform resolution probability is invariant under digraph isomorphism. -/
theorem resolvedBracketProb_mapIso {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (σ : ScoringSystem D) (ℬ : Finset (Bracket D)) :
    resolvedBracketProb (σ.mapIso φ) (ℬ.map (Bracket.equivOfIso φ).toEmbedding) =
      resolvedBracketProb σ ℬ := by
  classical
  let e : {R : Bracket D // ResolvesBracket σ (ℬ : Set (Bracket D)) R} ≃
      {C : Bracket E // ResolvesBracket (σ.mapIso φ)
        ((ℬ.map (Bracket.equivOfIso φ).toEmbedding : Finset (Bracket E)) : Set (Bracket E)) C} :=
    { toFun := fun ⟨R, hR⟩ ↦ ⟨R.mapIso φ, (resolvesBracket_mapIso_iff φ σ ℬ R).mpr hR⟩
      invFun := fun ⟨C, hC⟩ ↦ ⟨C.mapIso φ.symm, by
        have h : (C.mapIso φ.symm).mapIso φ = C := by ext w; simp
        exact (resolvesBracket_mapIso_iff φ σ ℬ (C.mapIso φ.symm)).mp (by rwa [h])⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext; simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext; simp) }
  rw [resolvedBracketProb_def, resolvedBracketProb_def, resolvedBracketCount_def,
    resolvedBracketCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr e, Fintype.card_congr (Bracket.equivOfIso φ)]

/-- In any standard single-elimination tournament with `n` players, `n / 2 ≤ N`, where `N` is
the total number of brackets. -/
theorem half_card_players_le_card_bracket_of_isStandardTournament {S : Digraph V}
    (hS : IsStandardTournament S) : (players S).card / 2 ≤ Fintype.card (Bracket S) := by
  obtain ⟨k, hk⟩ := hS.card_players_eq_two_pow; rw [hS.card_bracket_eq, hk]
  cases k with
  | zero => norm_num
  | succ m =>
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Nat.lt_two_pow_self (n := m); omega)

end ProbabilityAPI

/-! ## Section 2: Standard Tournament Bound and Tightness (`Brackets.tex:864–865, 868`) -/

section StandardTournamentBound

private noncomputable def splitSinkEquiv {V : Type*} [Fintype V] [DecidableEq V] {S : Digraph V}
    (hS : IsSingleEliminationTournament S) {u₀ u₁ : V} (hne : u₀ ≠ u₁)
    (hin : inNeighbors S hS.sink = {u₀, u₁}) :
    Bracket S ≃ Bracket (subtournament S u₀) × Bracket (subtournament S u₁) × Bool := by
  classical
  have hu₀_in : u₀ ∈ inNeighbors S hS.sink := by rw [hin]; simp
  have hu₁_in : u₁ ∈ inNeighbors S hS.sink := by rw [hin]; simp
  have hsink_ns : ¬ S.IsSource hS.sink := fun hs ↦ hs u₀ (mem_inNeighbors_iff.mp hu₀_in)
  have hdisj : Disjoint (reachingPlayers S u₀) (reachingPlayers S u₁) :=
    hS.pairwiseDisjoint_reachingPlayers_inNeighbors hS.sink hu₀_in hu₁_in hne
  have hnot_sink : ∀ {u : V}, u ∈ inNeighbors S hS.sink →
      ¬ reachingPlayers S hS.sink ⊆ reachingPlayers S u := fun hu h ↦
    have hss := hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hu)
    hss.ne (Finset.Subset.antisymm hss.1 h)
  have hnot_sub₀ : ∀ {v : V}, reachingPlayers S v ⊆ reachingPlayers S u₁ →
      ¬ reachingPlayers S v ⊆ reachingPlayers S u₀ := fun {v} h₁ h₀ ↦ by
    obtain ⟨a, ha⟩ := hS.reachingPlayers_nonempty v
    exact Finset.disjoint_left.mp hdisj (h₀ ha) (h₁ ha)
  have hsub₁_of : ∀ {v : V}, v ≠ hS.sink → ¬ reachingPlayers S v ⊆ reachingPlayers S u₀ →
      reachingPlayers S v ⊆ reachingPlayers S u₁ := fun {v} hvs hnot₀ ↦ by
    have htr := (Relation.reflTransGen_iff_eq_or_transGen.mp
      (hS.reflTransGen_sink v)).resolve_left hvs.symm
    obtain ⟨u, hvu, hus⟩ := TransGen.tail'_iff.mp htr
    have hu_in : u ∈ inNeighbors S hS.sink := mem_inNeighbors_iff.mpr hus
    rw [hin, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl
    · exact absurd (reachingPlayers_mono_of_reflTransGen hvu) hnot₀
    · exact reachingPlayers_mono_of_reflTransGen hvu
  have hmem_sub : ∀ {u : V} (B : Bracket (subtournament S u)) (x : SubtournamentVertex S u),
      (B x).1 ∈ reachingPlayers S u := fun B x ↦ (B x).2 <| by
    rw [reachingPlayers_of_isSource ((subtournament_isSource_iff _ _ _).mp (B.isSource_apply x))]
    exact Finset.mem_singleton_self _
  let toF : Bracket S → Bracket (subtournament S u₀) × Bracket (subtournament S u₁) × Bool :=
    fun B ↦ (B.restrictSubtournament hS u₀, B.restrictSubtournament hS u₁,
      decide (B hS.sink ∈ reachingPlayers S u₁))
  let invF : Bracket (subtournament S u₀) × Bracket (subtournament S u₁) × Bool → Bracket S :=
    fun p ↦
      { toFun := fun v ↦
          if _ : v = hS.sink then
            if p.2.2 then (p.2.1 ⟨u₁, Subset.refl _⟩).1 else (p.1 ⟨u₀, Subset.refl _⟩).1
          else if h₀ : reachingPlayers S v ⊆ reachingPlayers S u₀ then (p.1 ⟨v, h₀⟩).1
          else (p.2.1 ⟨v, hsub₁_of ‹_› h₀⟩).1
        isSource_apply' := fun v ↦ by
          split_ifs <;> exact (subtournament_isSource_iff S _ _).mp (Bracket.isSource_apply _ _)
        map_source' := fun v hv ↦ by
          have hv_ne : v ≠ hS.sink := fun h ↦ hsink_ns (h ▸ hv)
          simp only [hv_ne, ↓reduceDIte]
          split_ifs with h₀ <;> exact congrArg Subtype.val
            (Bracket.map_source _ ((subtournament_isSource_iff S _ _).mpr hv))
        exists_adj_apply_eq' := fun v hv ↦ by
          by_cases hvs : v = hS.sink
          · subst hvs; cases hp : p.2.2
            · exact ⟨u₀, mem_inNeighbors_iff.mp hu₀_in, by
                simp [show u₀ ≠ hS.sink from fun h ↦ hnot_sink hu₀_in (h ▸ Subset.refl _)]⟩
            · exact ⟨u₁, mem_inNeighbors_iff.mp hu₁_in, by
                simp [show u₁ ≠ hS.sink from fun h ↦ hnot_sink hu₁_in (h ▸ Subset.refl _),
                  hnot_sub₀ (Subset.refl _)]⟩
          · simp only [hvs, ↓reduceDIte]
            by_cases h₀ : reachingPlayers S v ⊆ reachingPlayers S u₀
            · obtain ⟨w, hwv, heq⟩ := p.1.exists_adj_apply_eq (u := ⟨v, h₀⟩)
                (mt (subtournament_isSource_iff S u₀ ⟨v, h₀⟩).mp hv)
              refine ⟨w.1, (subtournament_adj _ _).mp hwv, ?_⟩
              simp [h₀, show w.1 ≠ hS.sink from fun h ↦ hnot_sink hu₀_in (h ▸ w.2), w.2,
                congrArg Subtype.val heq]
            · obtain ⟨w, hwv, heq⟩ := p.2.1.exists_adj_apply_eq (u := ⟨v, hsub₁_of hvs h₀⟩)
                (mt (subtournament_isSource_iff S u₁ ⟨v, hsub₁_of hvs h₀⟩).mp hv)
              refine ⟨w.1, (subtournament_adj _ _).mp hwv, ?_⟩
              simp [h₀, show w.1 ≠ hS.sink from fun h ↦ hnot_sink hu₁_in (h ▸ w.2),
                hnot_sub₀ w.2, congrArg Subtype.val heq] }
  refine ⟨toF, invF, fun B ↦ ?_, fun ⟨B₀, B₁, b⟩ ↦ ?_⟩
  · apply Bracket.ext; funext v; dsimp [toF, invF]
    by_cases hvs : v = hS.sink
    · subst hvs; simp only [↓reduceIte]
      obtain ⟨u, hu, heq⟩ := B.exists_adj_apply_eq hsink_ns
      have hu_in : u ∈ inNeighbors S hS.sink := mem_inNeighbors_iff.mpr hu
      rw [hin, Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with hu_eq | hu_eq <;> rw [hu_eq] at heq
      · simp [Finset.disjoint_left.mp hdisj
          (heq ▸ hS.bracket_apply_mem_reachingPlayers B u₀), heq.symm]
      · simp [heq ▸ hS.bracket_apply_mem_reachingPlayers B u₁, heq.symm]
    · simp only [hvs, ↓reduceIte]; split_ifs <;> rfl
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Bracket.ext; funext x; apply Subtype.ext; dsimp [toF, invF]
      simp [show x.1 ≠ hS.sink from fun h ↦ hnot_sink hu₀_in (h ▸ x.2), x.2]
    · apply Bracket.ext; funext x; apply Subtype.ext; dsimp [toF, invF]
      simp [show x.1 ≠ hS.sink from fun h ↦ hnot_sink hu₁_in (h ▸ x.2), hnot_sub₀ x.2]
    · dsimp [toF, invF]; simp only [↓reduceDIte]; cases b
      · simp [Finset.disjoint_left.mp hdisj (hmem_sub B₀ ⟨u₀, Subset.refl _⟩)]
      · simp [hmem_sub B₁ ⟨u₁, Subset.refl _⟩]

private lemma not_resolvesBracket_splitSinkEquiv_symm {V : Type*} [Fintype V] [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) {u₀ u₁ : V} (hne : u₀ ≠ u₁)
    (hin : inNeighbors S hS.sink = {u₀, u₁}) (σ : ScoringSystem S) (ℬ : Finset (Bracket S))
    (B₀ : Bracket (subtournament S u₀)) (B₁ : Bracket (subtournament S u₁)) (b : Bool)
    (h₀ : ∀ B' ∈ ℬ, B' hS.sink ≠ (B₀ ⟨u₀, Subset.refl _⟩).1)
    (h₁ : ∀ B' ∈ ℬ, B' hS.sink ≠ (B₁ ⟨u₁, Subset.refl _⟩).1) :
    ¬ ResolvesBracket σ (ℬ : Set (Bracket S)) ((splitSinkEquiv hS hne hin).symm (B₀, B₁, b)) := by
  let e := splitSinkEquiv hS hne hin
  let B := e.symm (B₀, B₁, b); let B' := e.symm (B₀, B₁, !b)
  have hneB : B' ≠ B := fun heq ↦ by
    have h2 := congrArg (fun C : Bracket S ↦ (e C).2.2) heq
    dsimp [B, B'] at h2; rw [e.apply_symm_apply, e.apply_symm_apply] at h2; cases b <;> simp at h2
  intro hres; obtain ⟨Bi, hBi, hsc⟩ := hres hneB; apply hsc
  have hBi_mem : Bi ∈ ℬ := Finset.mem_coe.mp hBi
  have hsink_ne : ∀ c : Bool, Bi hS.sink ≠ e.symm (B₀, B₁, c) hS.sink := fun c ↦ by
    dsimp [e, splitSinkEquiv]; simp only [↓reduceDIte]
    cases c <;> simp [h₀ Bi hBi_mem, h₁ Bi hBi_mem]
  rw [score_def, score_def]; congr 1; ext m
  simp only [@Finset.mem_filter (matchVertices S) _ (Classical.decPred _) _ _, Finset.mem_univ,
    true_and]
  by_cases hm : m.1 = hS.sink
  · rw [hm]; exact iff_of_false (hsink_ne b) (hsink_ne !b)
  · rw [show B m.1 = B' m.1 by dsimp [B, B', e, splitSinkEquiv]; simp only [hm, ↓reduceDIte]]

private lemma stdHalfRoot_ne_of_false_true (m : ℕ) :
    stdHalfRoot m false ≠ stdHalfRoot m true := fun heq ↦ by
  rw [stdHalfRoot_def, stdHalfRoot_def] at heq
  simpa using congrArg (fun x : (d : Fin (m + 2)) × (Fin d.1 → Bool) ↦
    if h : 0 < x.1.1 then x.2 ⟨0, h⟩ else false) heq

private lemma inNeighbors_sink_standardTournament_succ (m : ℕ) :
    inNeighbors (standardTournament (m + 1))
      (isSingleEliminationTournament_standardTournament (m + 1)).sink =
      {stdHalfRoot m false, stdHalfRoot m true} := by
  rw [standardTournament_sink]; ext u
  rw [mem_inNeighbors_iff, standardTournament_adj, stdSink_def,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hu1, _⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hu_eq : u = stdHalfRoot m (u.2 ⟨0, by omega⟩) := by
      rw [stdHalfRoot_def]; rcases u with ⟨⟨du, hdu⟩, fu⟩
      have hdu1 : du = 1 := hu1; subst hdu1; congr 1; funext i
      rw [(Fin.ext (Nat.lt_one_iff.mp i.2) : i = ⟨0, by simp⟩)]
    cases hb : u.2 ⟨0, by omega⟩ <;> [left; right] <;> { rw [← hb]; exact hu_eq }
  · rcases hu with rfl | rfl <;> rw [stdHalfRoot_def] <;> exact ⟨rfl, fun i ↦ Fin.elim0 i⟩

private lemma standardTournament_resolvedBracketProb_le_one_sub_sq (m : ℕ)
    (σ : ScoringSystem (standardTournament (m + 1))) {t : ℕ} (ht : t ≤ 2 ^ m)
    {ℬ : Finset (Bracket (standardTournament (m + 1)))} (hcard : ℬ.card ≤ t) :
    resolvedBracketProb σ ℬ ≤
      1 - (1 - 2 * (t : ℝ) / ((players (standardTournament (m + 1))).card : ℝ)) ^ 2 := by
  classical
  let S := standardTournament (m + 1); let Sm := standardTournament m
  let hS := isSingleEliminationTournament_standardTournament (m + 1)
  let hSm := isSingleEliminationTournament_standardTournament m
  have hne := stdHalfRoot_ne_of_false_true m
  have hin := inNeighbors_sink_standardTournament_succ m
  let φ₀ := standardTournamentSubIso m false; let φ₁ := standardTournamentSubIso m true
  let e : Bracket S ≃ Bracket Sm × Bracket Sm × Bool := (splitSinkEquiv hS hne hin).trans
    (Equiv.prodCongr (Bracket.equivOfIso φ₀)
      (Equiv.prodCongr (Bracket.equivOfIso φ₁) (Equiv.refl Bool)))
  let W : Finset (StdTourVert (m + 1)) := ℬ.image fun B' ↦ B' hS.sink
  let W₀ : Finset (StdTourVert m) := (players Sm).filter fun a ↦ (φ₀.symm a).1 ∈ W
  let W₁ : Finset (StdTourVert m) := (players Sm).filter fun a ↦ (φ₁.symm a).1 ∈ W
  have hW_le : ∀ {u : StdTourVert (m + 1)} (φ : (subtournament S u).Iso Sm),
      ((players Sm).filter fun a ↦ (φ.symm a).1 ∈ W).card ≤ t := fun φ ↦
    (Finset.card_le_card_of_injOn (fun a ↦ (φ.symm a).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ heq ↦ φ.symm.injective (Subtype.ext heq))).trans
      (Finset.card_image_le.trans hcard)
  let U₀ : Finset (Bracket Sm) := Finset.univ.filter fun B₀ ↦ B₀ hSm.sink ∉ W₀
  let U₁ : Finset (Bracket Sm) := Finset.univ.filter fun B₁ ↦ B₁ hSm.sink ∉ W₁
  have hU_card : ∀ (Wi : Finset (StdTourVert m)), Wi ⊆ players Sm →
      (Finset.univ.filter fun B : Bracket Sm ↦ B hSm.sink ∉ Wi).card =
        (2 ^ m - Wi.card) * 2 ^ (2 ^ m - 1 - m) := fun Wi hWi ↦ by
    have hGi : (Finset.univ.filter fun B : Bracket Sm ↦ B hSm.sink ∉ Wi) =
        (players Sm \ Wi).biUnion fun a ↦
          Finset.univ.filter fun B : Bracket Sm ↦ B hSm.sink = a := by
      ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨B hSm.sink, ⟨B.apply_mem_players _, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, he⟩ ↦ he ▸ h⟩
    rw [hGi, Finset.card_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun B ha hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)]
    rw [Finset.sum_congr rfl (fun a ha ↦
        show (Finset.univ.filter fun B : Bracket Sm ↦ B hSm.sink = a).card =
            2 ^ (2 ^ m - 1 - m) by
          have hw := winnerCount_standardTournament m (Finset.mem_sdiff.mp ha).1
          rw [winnerCount_def] at hw; convert hw),
      Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hWi,
      card_players_standardTournament]
  let Bad : Finset (Bracket S) :=
    (U₀ ×ˢ (U₁ ×ˢ (Finset.univ : Finset Bool))).map e.symm.toEmbedding
  have hsink_sub : ∀ {u : StdTourVert (m + 1)} (φ : (subtournament S u).Iso Sm) (B : Bracket Sm),
      (B.mapIso φ.symm ⟨u, Subset.refl _⟩).1 = (φ.symm (B hSm.sink)).1 := fun {u} φ B ↦ by
    have hs : φ.symm hSm.sink = ⟨u, Subset.refl _⟩ :=
      ((hS.isSingleEliminationTournament_subtournament u).eq_sink_of_isSink
        ((Digraph.Iso.isSink_iff φ.symm).mpr hSm.isSink_sink)).trans (hS.subtournament_sink u)
    rw [← hs, Bracket.mapIso_apply, φ.symm.symm_apply_apply]
  have hBad_not : ∀ R ∈ Bad, ¬ ResolvesBracket σ (ℬ : Set (Bracket S)) R := by
    intro R hR; obtain ⟨⟨B₀, B₁, b⟩, hmem, rfl⟩ := Finset.mem_map.mp hR
    obtain ⟨hB₀, hB₁⟩ := Finset.mem_product.mp hmem; obtain ⟨hB₁, _⟩ := Finset.mem_product.mp hB₁
    have hnot : ∀ {u} (φ : (subtournament S u).Iso Sm) (B : Bracket Sm)
        (Wi : Finset (StdTourVert m)), Wi = ((players Sm).filter fun a ↦ (φ.symm a).1 ∈ W) →
        B ∈ Finset.univ.filter (fun B : Bracket Sm ↦ B hSm.sink ∉ Wi) →
        ∀ B' ∈ ℬ, B' hS.sink ≠ (B.mapIso φ.symm ⟨u, Subset.refl _⟩).1 :=
      fun φ B _ hWi hB B' hB' hEq ↦ (Finset.mem_filter.mp hB).2 <| hWi ▸
        Finset.mem_filter.mpr ⟨B.apply_mem_players _,
          hsink_sub φ B ▸ hEq ▸ Finset.mem_image.mpr ⟨B', hB', rfl⟩⟩
    exact not_resolvesBracket_splitSinkEquiv_symm hS hne hin σ ℬ
      (B₀.mapIso φ₀.symm) (B₁.mapIso φ₁.symm) b (hnot φ₀ B₀ W₀ rfl hB₀) (hnot φ₁ B₁ W₁ rfl hB₁)
  have hdisj : Disjoint
      (@Finset.filter (Bracket S) (fun R ↦ ResolvesBracket σ (ℬ : Set (Bracket S)) R)
        (Classical.decPred _) Finset.univ) Bad :=
    Finset.disjoint_left.mpr fun R hR hBad ↦
      hBad_not R hBad ((@Finset.mem_filter (Bracket S) _ (Classical.decPred _) _ _).mp hR).2
  have hsum_le : resolvedBracketCount σ ℬ + Bad.card ≤ Fintype.card (Bracket S) := by
    rw [resolvedBracketCount_def, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hBad_card : 2 * (2 ^ m - t) ^ 2 * (2 ^ (2 ^ m - 1 - m)) ^ 2 ≤ Bad.card := by
    have hprod : (2 ^ m - t) ^ 2 ≤ (2 ^ m - W₀.card) * (2 ^ m - W₁.card) := by
      rw [sq]; exact Nat.mul_le_mul (Nat.sub_le_sub_left (hW_le φ₀) _)
        (Nat.sub_le_sub_left (hW_le φ₁) _)
    dsimp [Bad]; rw [Finset.card_map, Finset.card_product, Finset.card_product]
    change U₀.card * (U₁.card * ({true, false} : Finset Bool).card) ≥ _
    rw [show ({true, false} : Finset Bool).card = 2 from rfl,
      hU_card W₀ (Finset.filter_subset _ _), hU_card W₁ (Finset.filter_subset _ _)]
    have halg : ((2 ^ m - W₀.card) * 2 ^ (2 ^ m - 1 - m)) *
        ((2 ^ m - W₁.card) * 2 ^ (2 ^ m - 1 - m) * 2) =
        2 * ((2 ^ m - W₀.card) * (2 ^ m - W₁.card)) * (2 ^ (2 ^ m - 1 - m)) ^ 2 := by ring
    rw [halg]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hprod)
  have hN_eq : Fintype.card (Bracket S) = (2 ^ m) ^ 2 * (2 * (2 ^ (2 ^ m - 1 - m)) ^ 2) := by
    rw [card_bracket_standardTournament]
    have hexp : 2 ^ (m + 1) - 1 = 2 * m + 1 + 2 * (2 ^ m - 1 - m) := by
      have := Nat.lt_two_pow_self (n := m); rw [Nat.pow_succ]; omega
    rw [hexp, pow_add, pow_add, pow_one, ← pow_mul, ← pow_mul, mul_comm 2 m]; ring
  have hN_pos : (0 : ℝ) < (Fintype.card (Bracket S) : ℝ) := Nat.cast_pos.mpr hS.card_bracket_pos
  have hcount_le : (resolvedBracketCount σ ℬ : ℝ) ≤ (Fintype.card (Bracket S) : ℝ) -
      (2 : ℝ) * (((2 ^ m : ℕ) : ℝ) - (t : ℝ)) ^ 2 * ((2 ^ (2 ^ m - 1 - m) : ℕ) : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) * (((2 ^ m : ℕ) : ℝ) - (t : ℝ)) ^ 2 *
        ((2 ^ (2 ^ m - 1 - m) : ℕ) : ℝ) ^ 2 ≤ (Bad.card : ℝ) := by
      rw [← Nat.cast_sub ht]; exact_mod_cast hBad_card
    linarith [show (resolvedBracketCount σ ℬ : ℝ) + (Bad.card : ℝ) ≤
      (Fintype.card (Bracket S) : ℝ) from by exact_mod_cast hsum_le]
  have hN_real : (Fintype.card (Bracket S) : ℝ) =
      ((2 ^ m : ℕ) : ℝ) ^ 2 * ((2 : ℝ) * ((2 ^ (2 ^ m - 1 - m) : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast hN_eq
  have hplayers : ((players S).card : ℝ) = (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    rw [card_players_standardTournament, Nat.pow_succ]; push_cast; ring
  have hm_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  have hu_ne : ((2 ^ (2 ^ m - 1 - m) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [resolvedBracketProb_def]
  refine (div_le_div_of_nonneg_right hcount_le hN_pos.le).trans_eq ?_
  rw [sub_div, div_self hN_pos.ne', hN_real, hplayers]; field_simp

/-- Uniform resolution probability bound for a standard single-elimination tournament with `n ≥ 2`
players and any set of `|ℬ| ≤ t ≤ n / 2` brackets. -/
theorem resolvedBracketProb_le_one_sub_sq_of_isStandardTournament {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card)
    (σ : ScoringSystem S) {t : ℕ} (ht : t ≤ (players S).card / 2)
    {ℬ : Finset (Bracket S)} (hcard : ℬ.card ≤ t) :
    resolvedBracketProb σ ℬ ≤ 1 - (1 - 2 * (t : ℝ) / ((players S).card : ℝ)) ^ 2 := by
  obtain ⟨k, ⟨φ⟩⟩ := isStandardTournament_iff.mp hS
  have hplayers : (players S).card = 2 ^ k := by
    rw [← iso_card_players_eq φ, card_players_standardTournament]
  cases k with
  | zero => rw [pow_zero] at hplayers; omega
  | succ m =>
    have hhalf : (players S).card / 2 = 2 ^ m := by
      rw [hplayers, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have hmain := standardTournament_resolvedBracketProb_le_one_sub_sq m (σ.mapIso φ)
      (hhalf ▸ ht) (ℬ := ℬ.map (Bracket.equivOfIso φ).toEmbedding)
      (by rw [Finset.card_map]; exact hcard)
    rwa [resolvedBracketProb_mapIso, iso_card_players_eq φ] at hmain

/-- Algebraic expansion `1 - (1 - 2t/n)^2 = 4t/n - 4t^2/n^2`. -/
theorem one_sub_sq_two_mul_div_eq (t n : ℝ) :
    1 - (1 - 2 * t / n) ^ 2 = 4 * t / n - 4 * t ^ 2 / n ^ 2 := by ring

/-- Maximum resolution probability bound over all `t`-bracket sets (`t ≤ n / 2`) in a standard
single-elimination tournament with `n ≥ 2` players. -/
theorem maxResolvedProb_le_one_sub_sq_of_isStandardTournament {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card)
    (σ : ScoringSystem S) {t : ℕ} (ht : t ≤ (players S).card / 2)
    (ht_N : t ≤ Fintype.card (Bracket S)) :
    maxResolvedProb hS.isSingleEliminationTournament σ t ht_N ≤
      1 - (1 - 2 * (t : ℝ) / ((players S).card : ℝ)) ^ 2 :=
  maxResolvedProb_le_of_forall hS.isSingleEliminationTournament σ ht_N fun _ hcard ↦
    resolvedBracketProb_le_one_sub_sq_of_isStandardTournament hS h2 σ ht hcard.le

/-- For every standard single-elimination tournament with `n ≥ 2` players, `1 - (1 - 2(n/2)/n)^2`
equals `1`. -/
theorem one_sub_sq_half_card_players_eq_one {V : Type*} [Fintype V] {S : Digraph V}
    (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card) :
    1 - (1 - 2 * (((players S).card / 2 : ℕ) : ℝ) / ((players S).card : ℝ)) ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := hS.card_players_eq_two_pow
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ m =>
    have hcast : (2 : ℝ) * (((players S).card / 2 : ℕ) : ℝ) = ((players S).card : ℝ) := by
      exact_mod_cast show 2 * ((players S).card / 2) = (players S).card by
        rw [hk, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num), mul_comm]
    rw [hcast, div_self (by positivity), sub_self, sq, mul_zero, sub_zero]

/-- Tightness at `t = n / 2`: every standard tournament with `n ≥ 2` players admits a set of
`n / 2` brackets resolving a random bracket with probability `1` for every scoring system `σ`. -/
theorem exists_resolvedBracketProb_eq_one_at_half_of_isStandardTournament {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card) :
    ∃ ℬ : Finset (Bracket S), ℬ.card = (players S).card / 2 ∧
      ∀ σ : ScoringSystem S, resolvedBracketProb σ ℬ = 1 := by
  obtain ⟨_, ℬ, hcard, hres⟩ := isStandardTournament_metricDim_and_universal_resolvingSet hS h2
  exact ⟨ℬ, hcard, fun σ ↦
    resolvedBracketProb_eq_one_of_isResolvingSet hS.isSingleEliminationTournament (hres σ)⟩

/-- At `t = n / 2`, the maximum resolution probability in a standard tournament with `n ≥ 2`
players equals `1`. -/
theorem maxResolvedProb_eq_one_at_half_of_isStandardTournament {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card)
    (σ : ScoringSystem S) :
    maxResolvedProb hS.isSingleEliminationTournament σ ((players S).card / 2)
      (half_card_players_le_card_bracket_of_isStandardTournament hS) = 1 := by
  obtain ⟨ℬ, hcard, hprob⟩ :=
    exists_resolvedBracketProb_eq_one_at_half_of_isStandardTournament hS h2
  exact le_antisymm
    (maxResolvedProb_le_of_forall hS.isSingleEliminationTournament σ _
      fun ℬ' _ ↦ resolvedBracketProb_le_one σ ℬ')
    (hprob σ ▸ resolvedBracketProb_le_maxResolvedProb hS.isSingleEliminationTournament σ _ hcard)

/-- Necessity of `t ≤ n / 2`: on `figureTournament` (`n = 4`), adding one bracket to
`{figureBracket₁, figureBracket₂}` gives a `3`-bracket set whose resolution probability is `1`,
strictly exceeding `1 - (1 - 2 * 3 / 4)^2 = 3 / 4` for every scoring system `σ`. -/
theorem exists_resolvedBracketProb_gt_one_sub_sq_above_half :
    ∃ ℬ : Finset (Bracket figureTournament), ℬ.card = 3 ∧
      ∀ σ : ScoringSystem figureTournament,
        resolvedBracketProb σ ℬ = 1 ∧
        1 - (1 - 2 * (3 : ℝ) / ((players figureTournament).card : ℝ)) ^ 2 <
          resolvedBracketProb σ ℬ := by
  classical
  have h2 : 2 ≤ (players figureTournament).card :=
    isSingleEliminationTournament_figureTournament.matchVertices_nonempty_iff_two_le_card_players
      |>.mp ⟨0, figureTournament_mem_matchVertices_zero⟩
  have hhalf : (players figureTournament).card / 2 = 2 := by
    have hdim := (isStandardTournament_metricDim_and_universal_resolvingSet
      isStandardTournament_figureTournament h2).1 (ScoringSystem.ones figureTournament)
    rw [metricDim_figureTournament] at hdim; exact hdim.symm
  have hplayers : (players figureTournament).card = 4 := by
    obtain ⟨k, hk⟩ := isStandardTournament_figureTournament.card_players_eq_two_pow
    cases k with
    | zero => rw [hk, pow_zero] at hhalf; simp at hhalf
    | succ m => rw [hk, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)] at hhalf; omega
  have hN : Fintype.card (Bracket figureTournament) = 8 := by
    rw [isStandardTournament_figureTournament.card_bracket_eq, hplayers]; norm_num
  have hne₁₂ : figureBracket₁ ≠ figureBracket₂ := fun heq ↦
    absurd (congrArg (fun B : Bracket figureTournament ↦ B 0) heq)
      (by change (3 : Fin 7) ≠ 4; decide)
  let ℬ₀ : Finset (Bracket figureTournament) := {figureBracket₁, figureBracket₂}
  have hℬ₀_card : ℬ₀.card = 2 := Finset.card_pair hne₁₂
  have hdiff_pos : 0 < (Finset.univ \ ℬ₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN, hℬ₀_card]; omega
  obtain ⟨B₃, hB₃⟩ := Finset.card_pos.mp hdiff_pos
  refine ⟨insert B₃ ℬ₀,
    by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hB₃).2, hℬ₀_card], fun σ ↦ ?_⟩
  have hprob : resolvedBracketProb σ (insert B₃ ℬ₀) = 1 :=
    resolvedBracketProb_eq_one_of_isResolvingSet isSingleEliminationTournament_figureTournament
      ((isResolvingSet_figureBrackets σ).mono fun B hB ↦
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (by simpa [ℬ₀] using hB)))
  exact ⟨hprob, by rw [hprob, hplayers]; norm_num⟩

end StandardTournamentBound

/-! ## Section 3: Bounded Score-Value and Identically-1 Bounds (`Brackets.tex:866–867`) -/

section BoundedScoreBounds
variable {V : Type*} [Fintype V]

/-- If every score `score σ B₀ R` with `B₀ ∈ ℬ` takes values in `scoreVals`, then `ℬ` resolves at
most `scoreVals.card ^ ℬ.card` brackets. -/
theorem resolvedBracketCount_le_pow_of_score_mem {S : Digraph V} (σ : ScoringSystem S)
    (ℬ : Finset (Bracket S)) (scoreVals : Finset ℝ)
    (hmem : ∀ B₀ ∈ ℬ, ∀ R : Bracket S, score σ B₀ R ∈ scoreVals) :
    resolvedBracketCount σ ℬ ≤ scoreVals.card ^ ℬ.card := by
  classical
  let f : {R : Bracket S // ResolvesBracket σ (ℬ : Set (Bracket S)) R} → (↥ℬ → ↥scoreVals) :=
    fun R B₀ ↦ ⟨score σ B₀.1 R.1, hmem B₀.1 B₀.2 R.1⟩
  have hinj : Function.Injective f := fun R₁ R₂ heq ↦ Subtype.ext <| by
    by_contra hne
    obtain ⟨B₀, hB₀, hsc⟩ := R₁.2 (Ne.symm hne)
    exact hsc (congrArg Subtype.val (congrFun heq ⟨B₀, Finset.mem_coe.mp hB₀⟩))
  rw [resolvedBracketCount_def, ← Fintype.card_subtype]
  exact (Fintype.card_le_of_injective f hinj).trans_eq
    (by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe])

/-- Bounded score-value count bound for any `ℬ.card ≤ t` and `scoreVals.card ≤ s` with `1 ≤ s`. -/
theorem resolvedBracketCount_le_pow {S : Digraph V} (σ : ScoringSystem S)
    {ℬ : Finset (Bracket S)} {scoreVals : Finset ℝ} {s t : ℕ}
    (hs : 1 ≤ s) (hvals : scoreVals.card ≤ s) (hcard : ℬ.card ≤ t)
    (hmem : ∀ B₀ ∈ ℬ, ∀ R : Bracket S, score σ B₀ R ∈ scoreVals) :
    resolvedBracketCount σ ℬ ≤ s ^ t :=
  (resolvedBracketCount_le_pow_of_score_mem σ ℬ scoreVals hmem).trans
    ((Nat.pow_le_pow_left hvals ℬ.card).trans (Nat.pow_le_pow_right hs hcard))

/-- Bounded score-value probability bound `Pr[ℬ σ-resolves R] ≤ s ^ t / N`. -/
theorem resolvedBracketProb_le_pow_div_card {S : Digraph V} (σ : ScoringSystem S)
    {ℬ : Finset (Bracket S)} {scoreVals : Finset ℝ} {s t : ℕ}
    (hs : 1 ≤ s) (hvals : scoreVals.card ≤ s) (hcard : ℬ.card ≤ t)
    (hmem : ∀ B₀ ∈ ℬ, ∀ R : Bracket S, score σ B₀ R ∈ scoreVals) :
    resolvedBracketProb σ ℬ ≤ (s : ℝ) ^ t / (Fintype.card (Bracket S) : ℝ) := by
  rw [resolvedBracketProb_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast resolvedBracketCount_le_pow σ hs hvals hcard hmem) (Nat.cast_nonneg _)

/-- Identically-1 scoring system bound on a standard tournament with `n ≥ 2` players:
any set `ℬ` of at most `t` brackets resolves a random bracket with probability at most
`n ^ t * 2 ^ (1 - n)`. -/
theorem resolvedBracketProb_ones_le_of_isStandardTournament {S : Digraph V}
    (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card) {t : ℕ}
    {ℬ : Finset (Bracket S)} (hcard : ℬ.card ≤ t) :
    resolvedBracketProb (ScoringSystem.ones S) ℬ ≤
      ((players S).card : ℝ) ^ t * (2 : ℝ) ^ (1 - ((players S).card : ℤ)) := by
  classical
  obtain ⟨k, ⟨φ⟩⟩ := isStandardTournament_iff.mp hS
  have hm_card : (matchVertices S).card = (players S).card - 1 := by
    rw [← iso_card_matchVertices_eq φ, ← iso_card_players_eq φ,
      card_matchVertices_standardTournament, card_players_standardTournament]
  let scoreVals : Finset ℝ := (Finset.range (players S).card).image Nat.cast
  have hmem : ∀ B₀ ∈ ℬ, ∀ R : Bracket S, score (ScoringSystem.ones S) B₀ R ∈ scoreVals := by
    intro B₀ _ R
    let filt := @Finset.filter (matchVertices S) (fun x ↦ B₀ x.1 = R x.1)
      (Classical.decPred _) Finset.univ
    have hscore : score (ScoringSystem.ones S) B₀ R = (filt.card : ℝ) := by
      rw [score_def]
      simpa [filt] using Finset.sum_congr rfl fun x (_ : x ∈ filt) ↦ ScoringSystem.ones_apply S x
    have hlt : filt.card < (players S).card := (Finset.card_filter_le _ _).trans_lt <| by
      rw [Finset.card_univ, Fintype.card_coe (matchVertices S), hm_card]; omega
    exact hscore ▸ Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hlt, rfl⟩
  have h1 : 1 ≤ (players S).card := by omega
  refine (resolvedBracketProb_le_pow_div_card (ScoringSystem.ones S) h1
    (Finset.card_image_le.trans (Finset.card_range _).le) hcard hmem).trans_eq ?_
  rw [hS.card_bracket_eq, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℝ) ((players S).card - 1),
    Nat.cast_sub h1, Nat.cast_one, div_eq_mul_inv, ← zpow_neg, neg_sub]

/-- Maximum resolution probability bound under the identically-1 scoring system on a standard
single-elimination tournament with `n ≥ 2` players. -/
theorem maxResolvedProb_ones_le_of_isStandardTournament {S : Digraph V}
    (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card) {t : ℕ}
    (ht : t ≤ Fintype.card (Bracket S)) :
    maxResolvedProb hS.isSingleEliminationTournament (ScoringSystem.ones S) t ht ≤
      ((players S).card : ℝ) ^ t * (2 : ℝ) ^ (1 - ((players S).card : ℤ)) :=
  maxResolvedProb_le_of_forall hS.isSingleEliminationTournament (ScoringSystem.ones S) ht
    fun _ hcard ↦ resolvedBracketProb_ones_le_of_isStandardTournament hS h2 hcard.le

end BoundedScoreBounds

end Papers.arxiv_2602_06950
