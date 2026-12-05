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
# Formal Disproof of the `q_max` Resolving-Number Upper Bound

Formal counterexample and disproof under standard Lean axioms of the claimed upper bound
`res(S, σ) ≤ (1 - q_max) * N` in Theorem 4 and Theorem 9 of Sam Spiro, *Metric Dimensions of
March Madness Brackets*
(`arXiv:2602.06950`), together with a standing-hypothesis non-vacuity witness.

## Main declarations

- **9-vertex binary counterexample**: `binaryCounterexample`, `binaryCounterexample_adj`,
  `binaryCounterexample_players_eq`, `binaryCounterexample_matchVertices_eq`,
  `isSingleEliminationTournament_binaryCounterexample`, `card_bracket_binaryCounterexample`,
  `qMax_binaryCounterexample`, `binaryCounterexample_nine_le_resolvingNumber`
- **Non-vacuity & formal disproof**: `exists_theorem4_hypotheses_inhabited`,
  `not_forall_resolvingNumber_le_one_sub_qMax_mul_card`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Theorem 4 (`\label{resolving with qmax alone}`,
  `lines 276–281`), Section 5.4 (`lines 821–844`), Theorem 9 (`\label{appendix resolving}`,
  `lines 885–893`).

## Formalization Notes

- `Brackets.tex:280, 824, 839–840, 891`: Theorem 4 and Theorem 9 assert
  `res(S, σ) ≤ (1 - q_max) * N`. For `binaryCounterexample` (`5` players, `4` matches, `N = 16`,
  `q_max = 1 / 2`), every scoring system `σ` has `res(S, σ) ≥ 9 > 8 = (1 - q_max) * N`,
  refuting the literal `q_max` upper bound under standard Lean axioms.
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

section Counterexample

/-- 9-vertex binary single-elimination tournament with sink `0`, matches `{0, 1, 2, 3}`, and
players `{4, 5, 6, 7, 8}` (`1 → 0, 8 → 0, 2 → 1, 3 → 1, 4 → 2, 5 → 2, 6 → 3, 7 → 3`),
refuting the claimed upper bound `res(S, σ) ≤ (1 - q_max) * N` of Theorems 4 and 9. -/
def binaryCounterexample : Digraph (Fin 9) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 8 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨
    (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 3) ∨ (u = 7 ∧ v = 3)

@[simp] theorem binaryCounterexample_adj (u v : Fin 9) :
    binaryCounterexample.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 8 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨
      (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 3) ∨ (u = 7 ∧ v = 3) := by
  rw [binaryCounterexample]

private lemma binaryCounterexample_isSource_of_mem {a : Fin 9}
    (ha : a ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9))) : binaryCounterexample.IsSource a := by
  fin_cases a <;> dsimp at ha <;> simp at ha <;> intro w hw <;> fin_cases w <;> simp at hw

theorem binaryCounterexample_players_eq :
    players binaryCounterexample = {4, 5, 6, 7, 8} := by
  ext a; rw [mem_players_iff]
  fin_cases a <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · exact iff_of_false (fun h ↦ h 1 (by simp)) (by decide)
  · exact iff_of_false (fun h ↦ h 2 (by simp)) (by decide)
  · exact iff_of_false (fun h ↦ h 4 (by simp)) (by decide)
  · exact iff_of_false (fun h ↦ h 6 (by simp)) (by decide)
  all_goals exact iff_of_true (binaryCounterexample_isSource_of_mem (by simp)) (by decide)

theorem binaryCounterexample_matchVertices_eq :
    matchVertices binaryCounterexample = {0, 1, 2, 3} := by
  ext x; rw [mem_matchVertices_iff, ← mem_players_iff, binaryCounterexample_players_eq]
  fin_cases x <;> decide

private lemma binaryCounterexample_inNeighbors :
    inNeighbors binaryCounterexample 0 = {1, 8} ∧
    inNeighbors binaryCounterexample 1 = {2, 3} ∧
    inNeighbors binaryCounterexample 2 = {4, 5} ∧
    inNeighbors binaryCounterexample 3 = {6, 7} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext v; fin_cases v <;> simp [mem_inNeighbors_iff])

theorem isSingleEliminationTournament_binaryCounterexample :
    IsSingleEliminationTournament binaryCounterexample := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := binaryCounterexample_inNeighbors
  refine ⟨⟨0, fun w hw ↦ by fin_cases w <;> simp at hw, fun z hz ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases z
    · rfl
    · exact False.elim (hz 0 (by simp))
    · exact False.elim (hz 1 (by simp))
    · exact False.elim (hz 1 (by simp))
    · exact False.elim (hz 2 (by simp))
    · exact False.elim (hz 2 (by simp))
    · exact False.elim (hz 3 (by simp))
    · exact False.elim (hz 3 (by simp))
    · exact False.elim (hz 0 (by simp))
  · intro v hv
    have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ fun w hw ↦ by fin_cases w <;> simp at hw)
    have hout : outNeighbors binaryCounterexample v =
        {if v = 1 ∨ v = 8 then 0 else if v = 2 ∨ v = 3 then 1
         else if v = 4 ∨ v = 5 then 2 else 3} := by
      ext w; fin_cases v <;> fin_cases w <;> simp at hv0 ⊢
    rw [← card_outNeighbors, hout, Finset.card_singleton]
  · exact isAcyclic_of_adj_lt fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp at hxy ⊢
  · intro v; fin_cases v <;> dsimp
    · rw [← card_inNeighbors, hi0]; decide
    · rw [← card_inNeighbors, hi1]; decide
    · rw [← card_inNeighbors, hi2]; decide
    · rw [← card_inNeighbors, hi3]; decide
    all_goals
      rw [isSource_iff_inDegree_eq_zero.mp (binaryCounterexample_isSource_of_mem (by simp))]
      decide

private lemma binaryCounterexample_inDegree_matches :
    binaryCounterexample.inDegree 0 = 2 ∧ binaryCounterexample.inDegree 1 = 2 ∧
    binaryCounterexample.inDegree 2 = 2 ∧ binaryCounterexample.inDegree 3 = 2 := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := binaryCounterexample_inNeighbors
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← card_inNeighbors]
  · rw [hi0]; decide
  · rw [hi1]; decide
  · rw [hi2]; decide
  · rw [hi3]; decide

theorem card_bracket_binaryCounterexample :
    Fintype.card (Bracket binaryCounterexample) = 16 := by
  rw [isSingleEliminationTournament_binaryCounterexample.card_bracket_eq_prod_inDegree,
    binaryCounterexample_matchVertices_eq, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  obtain ⟨h0, h1, h2, h3⟩ := binaryCounterexample_inDegree_matches
  rw [h0, h1, h2, h3]; norm_num

private lemma binaryCounterexample_reachingPlayers :
    reachingPlayers binaryCounterexample 2 = {4, 5} ∧
    reachingPlayers binaryCounterexample 3 = {6, 7} ∧
    reachingPlayers binaryCounterexample 1 = {4, 5, 6, 7} ∧
    reachingPlayers binaryCounterexample 0 = {4, 5, 6, 7, 8} := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := binaryCounterexample_inNeighbors
  have hs : ∀ a ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)),
      reachingPlayers binaryCounterexample a = {a} := fun a ha ↦
    reachingPlayers_of_isSource (binaryCounterexample_isSource_of_mem ha)
  have hm2 : reachingPlayers binaryCounterexample 2 = {4, 5} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 4 (by simp)), hi2, Finset.biUnion_insert,
      Finset.singleton_biUnion, hs 4 (by simp), hs 5 (by simp)]; ext v; simp
  have hm3 : reachingPlayers binaryCounterexample 3 = {6, 7} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 6 (by simp)), hi3, Finset.biUnion_insert,
      Finset.singleton_biUnion, hs 6 (by simp), hs 7 (by simp)]; ext v; simp
  have hm1 : reachingPlayers binaryCounterexample 1 = {4, 5, 6, 7} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 2 (by simp)), hi1, Finset.biUnion_insert,
      Finset.singleton_biUnion, hm2, hm3]; ext v; simp; tauto
  have hm0 : reachingPlayers binaryCounterexample 0 = {4, 5, 6, 7, 8} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 1 (by simp)), hi0, Finset.biUnion_insert,
      Finset.singleton_biUnion, hm1, hs 8 (by simp)]; ext v; simp
  exact ⟨hm2, hm3, hm1, hm0⟩

private lemma binaryCounterexample_winnerCounts :
    winnerCount isSingleEliminationTournament_binaryCounterexample 8 = 8 ∧
    ∀ a ∈ ({4, 5, 6, 7} : Finset (Fin 9)),
      winnerCount isSingleEliminationTournament_binaryCounterexample a = 2 := by
  have hp : ∀ a ∈ players binaryCounterexample,
      winnerCount isSingleEliminationTournament_binaryCounterexample a =
        ∏ x ∈ matchVertices binaryCounterexample,
          @ite ℕ (a ∈ reachingPlayers binaryCounterexample x)
            (Classical.propDecidable _) 1 (binaryCounterexample.inDegree x) := fun a ha ↦ by
    rw [winnerCount_eq_prod isSingleEliminationTournament_binaryCounterexample ha,
      Finset.prod_coe_sort (matchVertices binaryCounterexample)
        (fun x ↦ @ite ℕ (a ∈ reachingPlayers binaryCounterexample x)
          (Classical.propDecidable _) 1 (binaryCounterexample.inDegree x))]
  obtain ⟨hr2, hr3, hr1, hr0⟩ := binaryCounterexample_reachingPlayers
  obtain ⟨hd0, hd1, hd2, hd3⟩ := binaryCounterexample_inDegree_matches
  have hmem : ∀ a ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)), a ∈ players binaryCounterexample :=
    fun a ha ↦ by rwa [binaryCounterexample_players_eq]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [hp 8 (hmem 8 (by simp)), binaryCounterexample_matchVertices_eq,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hr0, hr1, hr2, hr3, hd1, hd2, hd3]; simp
  · have ha' : a ∈ players binaryCounterexample :=
      hmem a (by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto)
    rw [hp a ha', binaryCounterexample_matchVertices_eq, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      hr0, hr1, hr2, hr3, hd2, hd3]
    fin_cases a <;> simp at ha ⊢

theorem qMax_binaryCounterexample :
    qMax isSingleEliminationTournament_binaryCounterexample = 1 / 2 := by
  rw [qMax_def]
  obtain ⟨w8, hw47⟩ := binaryCounterexample_winnerCounts
  have hc : (Fintype.card (Bracket binaryCounterexample) : ℝ) = 16 := by
    rw [card_bracket_binaryCounterexample]; norm_num
  have hle : ∀ a ∈ players binaryCounterexample,
      winProb isSingleEliminationTournament_binaryCounterexample a ≤ 1 / 2 := by
    intro a ha
    rw [binaryCounterexample_players_eq] at ha; rw [winProb_def, hc]
    fin_cases a <;> dsimp at ha ⊢ <;> simp at ha
    · rw [hw47 4 (by simp)]; norm_num
    · rw [hw47 5 (by simp)]; norm_num
    · rw [hw47 6 (by simp)]; norm_num
    · rw [hw47 7 (by simp)]; norm_num
    · rw [w8]; norm_num
  have h8 : winProb isSingleEliminationTournament_binaryCounterexample 8 = 1 / 2 := by
    rw [winProb_def, w8, hc]; norm_num
  exact le_antisymm (Finset.sup'_le _ _ hle)
    (h8 ▸ Finset.le_sup' (winProb isSingleEliminationTournament_binaryCounterexample)
      (by rw [binaryCounterexample_players_eq]; simp))

private lemma binaryCounterexample_card_filter_two_matches
    {m₁ m₂ v₁ v₂ : Fin 9} (hm₁ : m₁ ∈ matchVertices binaryCounterexample)
    (hm₂ : m₂ ∈ matchVertices binaryCounterexample) (hm₁₂ : m₁ ≠ m₂)
    (hv₁ : v₁ ∈ inNeighbors binaryCounterexample m₁)
    (hv₂ : v₂ ∈ inNeighbors binaryCounterexample m₂) :
    (@Finset.filter (Bracket binaryCounterexample)
      (fun B ↦ ∀ x : matchVertices binaryCounterexample,
        (x.1 = m₁ →
          (isSingleEliminationTournament_binaryCounterexample.bracketEquivChoice B x).1 = v₁) ∧
        (x.1 = m₂ →
          (isSingleEliminationTournament_binaryCounterexample.bracketEquivChoice B x).1 = v₂))
      (Classical.decPred _) Finset.univ).card = 4 := by
  classical
  let hbin := isSingleEliminationTournament_binaryCounterexample
  let Q : (x : matchVertices binaryCounterexample) →
      { w : Fin 9 // w ∈ inNeighbors binaryCounterexample x.1 } → Prop :=
    fun x w ↦ (x.1 = m₁ → w.1 = v₁) ∧ (x.1 = m₂ → w.1 = v₂)
  change (@Finset.filter (Bracket binaryCounterexample)
    (fun B ↦ ∀ x, Q x (hbin.bracketEquivChoice B x)) (Classical.decPred _) Finset.univ).card = 4
  rw [card_bracket_filter_choice]
  have hd_all : ∀ m ∈ matchVertices binaryCounterexample,
      binaryCounterexample.inDegree m = 2 := by
    intro m hm; rw [binaryCounterexample_matchVertices_eq] at hm
    obtain ⟨hd0, hd1, hd2, hd3⟩ := binaryCounterexample_inDegree_matches
    fin_cases m <;> simp at hm <;> simp_all
  have hfac : ∀ x : matchVertices binaryCounterexample,
      (@Finset.filter { w : Fin 9 // w ∈ inNeighbors binaryCounterexample x.1 }
        (Q x) (Classical.decPred _) Finset.univ).card =
      if x.1 = m₁ ∨ x.1 = m₂ then 1 else 2 := by
    intro x
    by_cases hx₁ : x.1 = m₁
    · simp only [hx₁, true_or, ↓reduceIte]
      exact card_filter_univ_eq_one (a := ⟨v₁, by rwa [hx₁]⟩) fun w ↦
        ⟨fun hw ↦ Subtype.ext (hw.1 hx₁),
         fun hw ↦ ⟨fun _ ↦ congrArg Subtype.val hw, fun h ↦ absurd (hx₁.symm.trans h) hm₁₂⟩⟩
    · by_cases hx₂ : x.1 = m₂
      · simp only [hx₂, or_true, ↓reduceIte]
        exact card_filter_univ_eq_one (a := ⟨v₂, by rwa [hx₂]⟩) fun w ↦
          ⟨fun hw ↦ Subtype.ext (hw.2 hx₂),
           fun hw ↦ ⟨fun h ↦ absurd h hx₁, fun _ ↦ congrArg Subtype.val hw⟩⟩
      · simp only [hx₁, hx₂, or_self, ↓reduceIte]
        rw [card_filter_univ_eq_card (fun _ ↦ ⟨fun h ↦ absurd h hx₁, fun h ↦ absurd h hx₂⟩),
          Fintype.card_coe, card_inNeighbors, hd_all x.1 x.2]
  simp_rw [hfac]
  let xm₁ : matchVertices binaryCounterexample := ⟨m₁, hm₁⟩
  let xm₂ : matchVertices binaryCounterexample := ⟨m₂, hm₂⟩
  have hxm₁₂ : xm₁ ≠ xm₂ := fun h ↦ hm₁₂ (congrArg Subtype.val h)
  have hxm₂_mem : xm₂ ∈ (Finset.univ : Finset (matchVertices binaryCounterexample)).erase xm₁ :=
    Finset.mem_erase.mpr ⟨hxm₁₂.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (matchVertices binaryCounterexample)) _
      (Finset.mem_univ xm₁),
    ← Finset.mul_prod_erase _ _ hxm₂_mem]
  have hf1 : (if xm₁.1 = m₁ ∨ xm₁.1 = m₂ then 1 else 2) = 1 := by simp [xm₁]
  have hf2 : (if xm₂.1 = m₁ ∨ xm₂.1 = m₂ then 1 else 2) = 1 := by simp [xm₂]
  have hrest :
      (∏ x ∈ ((Finset.univ : Finset (matchVertices binaryCounterexample)).erase xm₁).erase xm₂,
        if x.1 = m₁ ∨ x.1 = m₂ then 1 else 2) =
      ∏ _x ∈ ((Finset.univ : Finset (matchVertices binaryCounterexample)).erase xm₁).erase xm₂,
        2 := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hne₂ : x.1 ≠ m₂ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    have hne₁ : x.1 ≠ m₁ :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Subtype.ext h)
    simp [hne₁, hne₂]
  rw [hf1, hf2, hrest, Finset.prod_const, one_mul, one_mul]
  have hcard4 : (Finset.univ : Finset (matchVertices binaryCounterexample)).card = 4 := by
    rw [Finset.card_univ, Fintype.card_coe, binaryCounterexample_matchVertices_eq]; decide
  rw [Finset.card_erase_of_mem hxm₂_mem, Finset.card_erase_of_mem (Finset.mem_univ xm₁), hcard4]
  norm_num

private lemma binaryCounterexample_bracket_one_eq_iff {m v : Fin 9}
    (hm_in : m ∈ inNeighbors binaryCounterexample 1)
    (hm_m : m ∈ matchVertices binaryCounterexample)
    (hvm : v ∈ inNeighbors binaryCounterexample m)
    (hv_src : binaryCounterexample.IsSource v) (B : Bracket binaryCounterexample) :
    B 1 = v ↔
      ∀ x : matchVertices binaryCounterexample,
        (x.1 = 1 → (isSingleEliminationTournament_binaryCounterexample.bracketEquivChoice B x).1 =
          m) ∧
        (x.1 = m → (isSingleEliminationTournament_binaryCounterexample.bracketEquivChoice B x).1 =
          v) := by
  let hbin := isSingleEliminationTournament_binaryCounterexample
  have h1m : (1 : Fin 9) ∈ matchVertices binaryCounterexample := by
    rw [binaryCounterexample_matchVertices_eq]; simp
  have hc1 := bracket_apply_eq_bracketEquivChoice hbin B ⟨1, h1m⟩
  have hcm := bracket_apply_eq_bracketEquivChoice hbin B ⟨m, hm_m⟩
  constructor
  · intro hB1 x
    let u₁ := (hbin.bracketEquivChoice B ⟨1, h1m⟩).1
    have hu₁_in : u₁ ∈ inNeighbors binaryCounterexample 1 :=
      (hbin.bracketEquivChoice B ⟨1, h1m⟩).2
    have hvu₁ : v ∈ reachingPlayers binaryCounterexample u₁ := by
      rw [← hB1, hc1]; exact hbin.bracket_apply_mem_reachingPlayers B u₁
    have hvm' : v ∈ reachingPlayers binaryCounterexample m := by
      refine reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hvm) ?_
      rw [reachingPlayers_of_isSource hv_src]; exact Finset.mem_singleton_self v
    have hu₁_eq : u₁ = m := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hbin.pairwiseDisjoint_reachingPlayers_inNeighbors 1 hu₁_in hm_in hne) hvu₁ hvm'
    have hBm : B m = v := by rw [← hu₁_eq, ← hc1]; exact hB1
    have hu₂_eq : (hbin.bracketEquivChoice B ⟨m, hm_m⟩).1 = v :=
      hbin.eq_of_adj_of_bracket_eq B
        (mem_inNeighbors_iff.mp (hbin.bracketEquivChoice B ⟨m, hm_m⟩).2)
        (mem_inNeighbors_iff.mp hvm) (hcm.symm.trans (hBm.trans (B.map_source hv_src).symm))
    exact ⟨fun hx1 ↦ by have : x = ⟨1, h1m⟩ := Subtype.ext hx1; rwa [this],
           fun hxm ↦ by have : x = ⟨m, hm_m⟩ := Subtype.ext hxm; rwa [this]⟩
  · intro hall
    rw [hc1, (hall ⟨1, h1m⟩).1 rfl, hcm, (hall ⟨m, hm_m⟩).2 rfl, B.map_source hv_src]

theorem binaryCounterexample_nine_le_resolvingNumber
    (σ : ScoringSystem binaryCounterexample) :
    9 ≤ resolvingNumber binaryCounterexample σ := by
  classical
  let hbin := isSingleEliminationTournament_binaryCounterexample
  obtain ⟨_, hi1, hi2, hi3⟩ := binaryCounterexample_inNeighbors
  have h4 : (4 : Fin 9) ∈ players binaryCounterexample := by
    rw [binaryCounterexample_players_eq]; simp
  have h6 : (6 : Fin 9) ∈ players binaryCounterexample := by
    rw [binaryCounterexample_players_eq]; simp
  have h46 : (4 : Fin 9) ≠ 6 := by decide
  have hm : hbin.meetMatch h4 h6 h46 = 1 :=
    hbin.meetMatch_eq_of_inNeighbors h4 h6 h46 (u₁ := 2) (u₂ := 3)
      (by rw [hi1]; simp) (by rw [hi1]; simp) (by decide)
      (by rw [binaryCounterexample_reachingPlayers.1]; simp)
      (by rw [binaryCounterexample_reachingPlayers.2.1]; simp)
  let ℬ₄₆ : Finset (Bracket binaryCounterexample) :=
    Finset.univ.filter fun B ↦ B 1 ≠ 4 ∧ B 1 ≠ 6
  have hnot : ¬ IsResolvingSet σ (ℬ₄₆ : Set (Bracket binaryCounterexample)) := by
    refine hbin.not_isResolvingSet_of_forall_meetMatch_notMem h4 h6 h46 (fun B₀ hB₀ ↦ ?_) σ
    rw [hm]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (Finset.mem_filter.mp (Finset.mem_coe.mp hB₀)).2
  have hlt := lt_resolvingNumber_of_not_isResolvingSet hnot
  have hcompl : ℬ₄₆.card + (Finset.univ.filter
      (fun B : Bracket binaryCounterexample ↦ B 1 = 4 ∨ B 1 = 6)).card =
      Fintype.card (Bracket binaryCounterexample) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun B : Bracket binaryCounterexample ↦ B 1 = 4 ∨ B 1 = 6)
    rw [Finset.card_univ] at h1
    have heq : ℬ₄₆ = Finset.univ.filter
        (fun B : Bracket binaryCounterexample ↦ ¬ (B 1 = 4 ∨ B 1 = 6)) := by
      ext B; simp [ℬ₄₆, not_or]
    rw [heq, add_comm]; exact h1
  have hunion : Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 4 ∨ B 1 = 6) =
      Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 4) ∪
      Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 6) := by ext B; simp
  have hdisj : Disjoint
      (Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 4))
      (Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 6)) := by
    rw [Finset.disjoint_left]; intro B hB1 hB2
    exact h46 ((Finset.mem_filter.mp hB1).2.symm.trans (Finset.mem_filter.mp hB2).2)
  have hcard_eq : ∀ {m v : Fin 9}, m ∈ inNeighbors binaryCounterexample 1 →
      m ∈ matchVertices binaryCounterexample → v ∈ inNeighbors binaryCounterexample m →
      binaryCounterexample.IsSource v →
      (Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = v)).card = 4 := by
    intro m v hm_in hm_m hvm hv_src
    have hfilt : Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = v) =
        @Finset.filter (Bracket binaryCounterexample)
          (fun B ↦ ∀ x : matchVertices binaryCounterexample,
            (x.1 = 1 → (hbin.bracketEquivChoice B x).1 = m) ∧
            (x.1 = m → (hbin.bracketEquivChoice B x).1 = v))
          (Classical.decPred _) Finset.univ := by
      ext B
      simp only [Finset.mem_filter, (@Finset.mem_filter _ _ (Classical.decPred _) _ _),
        Finset.mem_univ, true_and]
      exact binaryCounterexample_bracket_one_eq_iff hm_in hm_m hvm hv_src B
    rw [hfilt]
    have hm1 : (1 : Fin 9) ∈ matchVertices binaryCounterexample := by
      rw [binaryCounterexample_matchVertices_eq]; simp
    have h1m : (1 : Fin 9) ≠ m := by
      rw [hi1] at hm_in
      rcases Finset.mem_insert.mp hm_in with rfl | h
      · decide
      · rw [Finset.mem_singleton] at h; subst h; decide
    exact binaryCounterexample_card_filter_two_matches hm1 hm_m h1m hm_in hvm
  have hc4 : (Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 4)).card = 4 :=
    hcard_eq (m := 2) (by rw [hi1]; simp) (by rw [binaryCounterexample_matchVertices_eq]; simp)
      (by rw [hi2]; simp) (binaryCounterexample_isSource_of_mem (by simp))
  have hc6 : (Finset.univ.filter (fun B : Bracket binaryCounterexample ↦ B 1 = 6)).card = 4 :=
    hcard_eq (m := 3) (by rw [hi1]; simp) (by rw [binaryCounterexample_matchVertices_eq]; simp)
      (by rw [hi3]; simp) (binaryCounterexample_isSource_of_mem (by simp))
  have h8 : (Finset.univ.filter
      (fun B : Bracket binaryCounterexample ↦ B 1 = 4 ∨ B 1 = 6)).card = 8 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hc4, hc6]
  rw [h8, card_bracket_binaryCounterexample] at hcompl
  omega

/-- **Non-vacuity witness**: The standing hypotheses of Theorems 4 and 9
(`IsSingleEliminationTournament S`, `2 ≤ (players S).card`, and `Nonempty (ScoringSystem S)`)
are jointly inhabited under standard Lean axioms. -/
theorem exists_theorem4_hypotheses_inhabited :
    ∃ (V : Type) (_ : Fintype V) (S : Digraph V) (_ : IsSingleEliminationTournament S),
      2 ≤ (players S).card ∧ Nonempty (ScoringSystem S) := by
  refine ⟨Fin 9, inferInstance, binaryCounterexample,
    isSingleEliminationTournament_binaryCounterexample, ?_, ⟨ScoringSystem.ones _⟩⟩
  rw [binaryCounterexample_players_eq]; decide

/-- **Formal disproof of Theorem 4 and Theorem 9 upper bound (`Brackets.tex:280, 891`)**:
The universal claim `res(S, σ) ≤ (1 - q_max) * N` for all single-elimination tournaments `S` on
at least `2` players and all scoring systems `σ` is false under standard Lean axioms. -/
theorem not_forall_resolvingNumber_le_one_sub_qMax_mul_card :
    ¬ (∀ {V : Type} [Fintype V] {S : Digraph V} (hS : IsSingleEliminationTournament S),
      2 ≤ (players S).card → ∀ σ : ScoringSystem S,
        (resolvingNumber S σ : ℝ) ≤ (1 - qMax hS) * (Fintype.card (Bracket S) : ℝ)) := by
  intro hforall
  have h2 : 2 ≤ (players binaryCounterexample).card := by
    rw [binaryCounterexample_players_eq]; decide
  have hbound := hforall isSingleEliminationTournament_binaryCounterexample h2
    (ScoringSystem.ones binaryCounterexample)
  rw [qMax_binaryCounterexample, card_bracket_binaryCounterexample] at hbound
  have h9 : (9 : ℝ) ≤ (resolvingNumber binaryCounterexample
      (ScoringSystem.ones binaryCounterexample) : ℝ) := by
    exact_mod_cast binaryCounterexample_nine_le_resolvingNumber
      (ScoringSystem.ones binaryCounterexample)
  linarith

end Counterexample
end Papers.arxiv_2602_06950
