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

public import Papers.arxiv_2602_06950.MetricUpperBounds
public import Papers.arxiv_2602_06950.ResolvingQuarterBound

/-!
# Balanced Sinks, Caterpillar Tournaments, and Scoring-System Dependence

Formalization of the mathematical remarks following Theorem 3 (`Brackets.tex:268`) and the
appendix `res(S, σ) ≤ (1 / 2) * N` existence remark following Corollary 7.2 (`Brackets.tex:927`)
from Sam Spiro, *Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`). All results
are proved under standard Lean axioms.

## Main declarations

- **Balanced-sink lower bound (`Brackets.tex:268`)**:
  `half_card_players_le_metricDim_of_balanced_sink`
- **Caterpillar tournaments (`Brackets.tex:268, 927`)**: `caterpillarParent`,
  `caterpillarParent_def`, `caterpillarTournament`, `caterpillarTournament_def`,
  `caterpillarTournament_adj`, `isSingleEliminationTournament_caterpillarTournament`,
  `caterpillarTournament_players_eq`, `card_players_caterpillarTournament`,
  `caterpillarTournament_matchVertices_eq`, `card_matchVertices_caterpillarTournament`,
  `card_bracket_caterpillarTournament`, `maxPlayerGap_caterpillarTournament`,
  `exists_caterpillarTournament_metricDim_eq_one`, `threePlayer_resolvingNumber_le_half`,
  `exists_caterpillarTournament_resolvingNumber_le_half`
- **Scoring-system dependence (`Brackets.tex:268`)**: `metricDim_threePlayerTwoMatch_ones`,
  `maxPlayerGap_threePlayerTwoMatch`, `exists_metricDim_depend_on_scoringSystem`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Remarks after Theorem 3 (`line 268`) and remark on
  `res(S, σ) ≤ (1 / 2) * N` after Corollary 7.2 (`line 927`).

## Formalization Notes

None.
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Balanced-Sink Lower Bound -/

section BalancedSink

/-- If the sink of a single-elimination tournament has exactly two in-neighbors, each reachable
from `n / 2` players, then `n / 2 ≤ dim(S, σ)` for every scoring system `σ`. -/
theorem half_card_players_le_metricDim_of_balanced_sink
    {V : Type*} [Fintype V] [DecidableEq V] {S : Digraph V}
    (hS : IsSingleEliminationTournament S) (h2 : 2 ≤ (players S).card)
    {u v : V} (hin : inNeighbors S hS.sink = {u, v})
    (hu : (reachingPlayers S u).card = (players S).card / 2)
    (hv : (reachingPlayers S v).card = (players S).card / 2)
    (σ : ScoringSystem S) : (players S).card / 2 ≤ metricDim S σ := by
  have hz_m : hS.sink ∈ matchVertices S := by
    rw [mem_matchVertices_iff]
    intro hs
    have h1 := hS.reachingPlayers_sink
    rw [reachingPlayers_of_isSource hs] at h1
    rw [← h1] at h2
    simp at h2
  have hsup : Finset.sup' (inNeighbors S hS.sink)
      (mem_matchVertices_iff_inNeighbors_nonempty.mp hz_m)
      (fun w ↦ (reachingPlayers S w).card) ≤ (players S).card / 2 := by
    refine Finset.sup'_le _ _ fun w hw ↦ ?_
    rw [hin, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> [exact hu.le; exact hv.le]
  have hgap : (players S).card / 2 ≤ vertexPlayerGap hS ⟨hS.sink, hz_m⟩ := by
    rw [vertexPlayerGap_def, hS.reachingPlayers_sink]
    dsimp only; omega
  exact hgap.trans ((vertexPlayerGap_le_maxPlayerGap hS ⟨hS.sink, hz_m⟩).trans
    (maxPlayerGap_le_metricDim hS σ))

end BalancedSink

/-! ## Section 2: Caterpillar Tournaments (`maxPlayerGap = 1` and `res ≤ (1 / 2) * N`) -/

section CaterpillarTournament

/-- Parent vertex index for a non-sink vertex `u` in the `n`-player caterpillar tournament on
`Fin (2 * n - 1)`. -/
def caterpillarParent (n : ℕ) (u : Fin (2 * n - 1)) : ℕ :=
  if u.1 ≤ n - 2 then u.1 - 1
  else if u.1 < 2 * n - 3 then u.1 - (n - 1)
  else n - 2

/-- Definitional expansion of `caterpillarParent`. -/
theorem caterpillarParent_def (n : ℕ) (u : Fin (2 * n - 1)) :
    caterpillarParent n u =
      if u.1 ≤ n - 2 then u.1 - 1
      else if u.1 < 2 * n - 3 then u.1 - (n - 1)
      else n - 2 := by rw [caterpillarParent]

/-- The caterpillar single-elimination tournament with `n` players on `Fin (2 * n - 1)`, having
matches `0, ..., n - 2` (with sink `0`) and players `n - 1, ..., 2 * n - 2`. -/
def caterpillarTournament (n : ℕ) : Digraph (Fin (2 * n - 1)) where
  Adj u v := 2 ≤ n ∧ u.1 ≠ 0 ∧ v.1 = caterpillarParent n u

/-- Definitional expansion of `caterpillarTournament`. -/
theorem caterpillarTournament_def (n : ℕ) :
    caterpillarTournament n =
      { Adj := fun u v : Fin (2 * n - 1) ↦
          2 ≤ n ∧ u.1 ≠ 0 ∧ v.1 = caterpillarParent n u } := by rw [caterpillarTournament]

/-- Adjacency characterization for `caterpillarTournament`. -/
@[simp] theorem caterpillarTournament_adj {n : ℕ} {u v : Fin (2 * n - 1)} :
    (caterpillarTournament n).Adj u v ↔ 2 ≤ n ∧ u.1 ≠ 0 ∧ v.1 = caterpillarParent n u := by
  rw [caterpillarTournament_def]

private lemma caterpillarParent_bounds {n : ℕ} (hn : 2 ≤ n) {u : Fin (2 * n - 1)}
    (hu : u.1 ≠ 0) : caterpillarParent n u < u.1 ∧ caterpillarParent n u ≤ n - 2 := by
  rw [caterpillarParent_def]
  split_ifs <;> omega

private lemma caterpillarTournament_isSink_iff {n : ℕ} (hn : 2 ≤ n) {v : Fin (2 * n - 1)} :
    (caterpillarTournament n).IsSink v ↔ v.1 = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv w hw ↦ (caterpillarTournament_adj.mp hw).2.1 hv⟩
  by_contra hv0
  have hpb := caterpillarParent_bounds hn hv0
  exact hv ⟨caterpillarParent n v, by omega⟩ (caterpillarTournament_adj.mpr ⟨hn, hv0, rfl⟩)

private lemma caterpillarTournament_inNeighbors_eq_of_lt {n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} (hv : v.1 < n - 2) :
    inNeighbors (caterpillarTournament n) v =
      {⟨v.1 + 1, by omega⟩, ⟨v.1 + (n - 1), by omega⟩} := by
  ext u
  simp only [mem_inNeighbors_iff, caterpillarTournament_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, caterpillarParent_def]
  refine ⟨fun ⟨_, hu0, huv⟩ ↦ ?_, fun h ↦ ?_⟩
  · split_ifs at huv <;> [exact .inl (by omega); exact .inr (by omega); omega]
  · rcases h with h | h <;> refine ⟨hn, by omega, ?_⟩ <;> split_ifs <;> omega

private lemma caterpillarTournament_inNeighbors_eq_last {n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} (hv : v.1 = n - 2) :
    inNeighbors (caterpillarTournament n) v =
      {⟨2 * n - 3, by omega⟩, ⟨2 * n - 2, by omega⟩} := by
  ext u
  simp only [mem_inNeighbors_iff, caterpillarTournament_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, caterpillarParent_def]
  refine ⟨fun ⟨_, hu0, huv⟩ ↦ ?_, fun h ↦ ?_⟩
  · split_ifs at huv <;> [omega; omega; exact by have := u.2; omega]
  · rcases h with h | h <;> refine ⟨hn, by omega, ?_⟩ <;> split_ifs <;> omega

private lemma caterpillarTournament_isSource_of_ge {n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} (hv : n - 1 ≤ v.1) :
    (caterpillarTournament n).IsSource v := fun u hu ↦ by
  rw [caterpillarTournament_adj] at hu
  have := caterpillarParent_bounds hn hu.2.1; omega

private lemma caterpillarTournament_inNeighbors_pair {n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} (hv : v.1 ≤ n - 2) :
    ∃ u p : Fin (2 * n - 1), u ≠ p ∧ (caterpillarTournament n).IsSource p ∧
      inNeighbors (caterpillarTournament n) v = {u, p} := by
  by_cases hv_lt : v.1 < n - 2
  · refine ⟨⟨v.1 + 1, by omega⟩, ⟨v.1 + (n - 1), by omega⟩, ?_,
        caterpillarTournament_isSource_of_ge hn (by dsimp; omega),
        caterpillarTournament_inNeighbors_eq_of_lt hn hv_lt⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · have hv_eq : v.1 = n - 2 := by omega
    refine ⟨⟨2 * n - 3, by omega⟩, ⟨2 * n - 2, by omega⟩, ?_,
        caterpillarTournament_isSource_of_ge hn (by dsimp; omega),
        caterpillarTournament_inNeighbors_eq_last hn hv_eq⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma caterpillarTournament_isSource_iff {n : ℕ} (hn : 2 ≤ n) {v : Fin (2 * n - 1)} :
    (caterpillarTournament n).IsSource v ↔ n - 1 ≤ v.1 := by
  refine ⟨fun hv ↦ ?_, caterpillarTournament_isSource_of_ge hn⟩
  by_contra hlt; push Not at hlt
  obtain ⟨_, p, _, _, hin⟩ := caterpillarTournament_inNeighbors_pair hn (by omega : v.1 ≤ n - 2)
  exact hv p (mem_inNeighbors_iff.mp (by rw [hin]; simp))

/-- For every `n ≥ 2`, `caterpillarTournament n` is a single-elimination tournament. -/
theorem isSingleEliminationTournament_caterpillarTournament {n : ℕ} (hn : 2 ≤ n) :
    IsSingleEliminationTournament (caterpillarTournament n) := by
  refine ⟨⟨⟨0, by omega⟩, (caterpillarTournament_isSink_iff hn).mpr rfl,
      fun z hz ↦ Fin.ext ((caterpillarTournament_isSink_iff hn).mp hz)⟩, ?_, ?_, ?_⟩
  · intro v hv
    have hv0 : v.1 ≠ 0 := mt (caterpillarTournament_isSink_iff hn).mpr hv
    have hpb := caterpillarParent_bounds hn hv0
    have hout : outNeighbors (caterpillarTournament n) v =
        {⟨caterpillarParent n v, by omega⟩} := by
      ext w
      simp only [mem_outNeighbors_iff, caterpillarTournament_adj, Finset.mem_singleton,
        Fin.ext_iff]
      exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ ⟨hn, hv0, hw⟩⟩
    rw [← card_outNeighbors, hout, Finset.card_singleton]
  · exact isAcyclic_of_adj_lt fun x y hxy ↦ by
      rw [caterpillarTournament_adj] at hxy
      exact hxy.2.2 ▸ (caterpillarParent_bounds hn hxy.2.1).1
  · intro v
    by_cases hv_s : n - 1 ≤ v.1
    · rw [isSource_iff_inDegree_eq_zero.mp ((caterpillarTournament_isSource_iff hn).mpr hv_s)]
      omega
    · obtain ⟨u, p, hup, _, hin⟩ :=
        caterpillarTournament_inNeighbors_pair hn (by omega : v.1 ≤ n - 2)
      rw [← card_inNeighbors, hin, Finset.card_pair hup]; decide

/-- Player set of the `n`-player caterpillar tournament. -/
theorem caterpillarTournament_players_eq {n : ℕ} (hn : 2 ≤ n) :
    players (caterpillarTournament n) =
      Finset.univ.filter fun u : Fin (2 * n - 1) ↦ n - 1 ≤ u.1 := by
  ext u; simp [mem_players_iff, caterpillarTournament_isSource_iff hn]

/-- The `n`-player caterpillar tournament has exactly `n` players. -/
theorem card_players_caterpillarTournament {n : ℕ} (hn : 2 ≤ n) :
    (players (caterpillarTournament n)).card = n := by
  let f : Fin n → Fin (2 * n - 1) := fun k ↦ ⟨k.1 + (n - 1), by omega⟩
  have hinj : Function.Injective f := fun k₁ k₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : (Finset.univ : Finset (Fin n)).image f = players (caterpillarTournament n) := by
    ext u; rw [caterpillarTournament_players_eq hn, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨Finset.mem_univ _, by subst hk; dsimp [f]; omega⟩,
      fun ⟨_, hu⟩ ↦ ⟨⟨u.1 - (n - 1), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [f]; omega)⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Match set of the `n`-player caterpillar tournament. -/
theorem caterpillarTournament_matchVertices_eq {n : ℕ} (hn : 2 ≤ n) :
    matchVertices (caterpillarTournament n) =
      Finset.univ.filter fun u : Fin (2 * n - 1) ↦ u.1 ≤ n - 2 := by
  ext u
  simp only [mem_matchVertices_iff, caterpillarTournament_isSource_iff hn, Finset.mem_filter,
    Finset.mem_univ, true_and]
  omega

/-- The `n`-player caterpillar tournament has `n - 1` matches. -/
theorem card_matchVertices_caterpillarTournament {n : ℕ} (hn : 2 ≤ n) :
    (matchVertices (caterpillarTournament n)).card = n - 1 := by
  have hsum := card_players_add_card_matchVertices (caterpillarTournament n)
  rw [card_players_caterpillarTournament hn, Fintype.card_fin] at hsum; omega

private lemma caterpillarTournament_inDegree_of_mem_matchVertices {n : ℕ} (hn : 2 ≤ n)
    {u : Fin (2 * n - 1)} (hu : u ∈ matchVertices (caterpillarTournament n)) :
    (caterpillarTournament n).inDegree u = 2 := by
  rw [caterpillarTournament_matchVertices_eq hn, Finset.mem_filter] at hu
  obtain ⟨v, p, hvp, _, hin⟩ := caterpillarTournament_inNeighbors_pair hn hu.2
  rw [← card_inNeighbors, hin, Finset.card_pair hvp]

/-- The `n`-player caterpillar tournament has `2 ^ (n - 1)` brackets. -/
theorem card_bracket_caterpillarTournament {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Bracket (caterpillarTournament n)) = 2 ^ (n - 1) := by
  rw [(isSingleEliminationTournament_caterpillarTournament hn).card_bracket_eq_prod_inDegree]
  have hprod :
      ∏ u ∈ matchVertices (caterpillarTournament n), (caterpillarTournament n).inDegree u =
      ∏ _u ∈ matchVertices (caterpillarTournament n), 2 :=
    Finset.prod_congr rfl fun u hu ↦ caterpillarTournament_inDegree_of_mem_matchVertices hn hu
  rw [hprod, Finset.prod_const, card_matchVertices_caterpillarTournament hn]

private lemma caterpillarTournament_vertexPlayerGap_eq_one {n : ℕ} (hn : 2 ≤ n)
    (x : matchVertices (caterpillarTournament n)) :
    vertexPlayerGap (isSingleEliminationTournament_caterpillarTournament hn) x = 1 := by
  classical
  let S := caterpillarTournament n
  let hS := isSingleEliminationTournament_caterpillarTournament hn
  obtain ⟨xv, hx⟩ := x
  have hx_le : xv.1 ≤ n - 2 := by
    have hx' := hx
    rw [caterpillarTournament_matchVertices_eq hn, Finset.mem_filter] at hx'; exact hx'.2
  obtain ⟨u, p, hup, hp_src, hin_eq⟩ := caterpillarTournament_inNeighbors_pair hn hx_le
  have hp_card : (reachingPlayers S p).card = 1 := by
    rw [reachingPlayers_of_isSource hp_src, Finset.card_singleton]
  have hu_pos : 1 ≤ (reachingPlayers S u).card :=
    Finset.card_pos.mpr (hS.reachingPlayers_nonempty u)
  have hx_card : (reachingPlayers S xv).card = (reachingPlayers S u).card + 1 := by
    rw [← hS.sum_card_reachingPlayers_inNeighbors (mem_matchVertices_iff.mp hx),
      hin_eq, Finset.sum_pair hup, hp_card]
  have hsup : Finset.sup' (inNeighbors S xv)
      (mem_matchVertices_iff_inNeighbors_nonempty.mp hx)
      (fun w ↦ (reachingPlayers S w).card) = (reachingPlayers S u).card := by
    refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_) ?_
    · rw [hin_eq, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> omega
    · refine Finset.le_sup' (fun w ↦ (reachingPlayers S w).card) ?_
      rw [hin_eq]; exact Finset.mem_insert_self _ _
  rw [vertexPlayerGap_def]; dsimp only
  rw [hx_card, hsup]; omega

/-- Every match of `caterpillarTournament n` has player gap `1`, so `maxPlayerGap = 1`. -/
theorem maxPlayerGap_caterpillarTournament {n : ℕ} (hn : 2 ≤ n) :
    maxPlayerGap (isSingleEliminationTournament_caterpillarTournament hn) = 1 := by
  refine le_antisymm ((maxPlayerGap_le_iff _ 1).mpr fun x ↦
    (caterpillarTournament_vertexPlayerGap_eq_one hn x).le) ?_
  have h0_m : (⟨0, by omega⟩ : Fin (2 * n - 1)) ∈
      matchVertices (caterpillarTournament n) := by
    rw [caterpillarTournament_matchVertices_eq hn, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  let x₀ : matchVertices (caterpillarTournament n) := ⟨⟨0, by omega⟩, h0_m⟩
  exact (caterpillarTournament_vertexPlayerGap_eq_one hn x₀).symm.trans_le
    (vertexPlayerGap_le_maxPlayerGap _ x₀)

/-- For every `n ≥ 2`, there exists a single-elimination tournament with `n` players and a
scoring system `σ` such that `dim(S, σ) = 1`. -/
theorem exists_caterpillarTournament_metricDim_eq_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (S : Digraph V) (_ : IsSingleEliminationTournament S),
      (players S).card = n ∧ ∃ σ : ScoringSystem S, metricDim S σ = 1 := by
  let S := caterpillarTournament n
  let hS := isSingleEliminationTournament_caterpillarTournament hn
  obtain ⟨σ, hσ⟩ := exists_scoringSystem_metricDim_eq_maxPlayerGap hS
  rw [maxPlayerGap_caterpillarTournament hn] at hσ
  exact ⟨Fin (2 * n - 1), inferInstance, S, hS, card_players_caterpillarTournament hn, σ, hσ⟩

private lemma caterpillarTournament_reflTransGen_of_le {n : ℕ} (hn : 2 ≤ n) :
    ∀ d (k m : ℕ) (hk : k < 2 * n - 1) (hm : m ≤ n - 2), m - k = d → k ≤ m →
      ReflTransGen (caterpillarTournament n).Adj ⟨m, by omega⟩ ⟨k, hk⟩
  | 0, k, m, hk, _, _, _ => by
    have heq : m = k := by omega
    subst heq; exact .refl
  | d + 1, k, m, hk, hm, _, hkm => by
    have hadj : (caterpillarTournament n).Adj ⟨m, by omega⟩ ⟨m - 1, by omega⟩ := by
      rw [caterpillarTournament_adj]
      refine ⟨hn, by dsimp; omega, ?_⟩
      rw [caterpillarParent_def]; dsimp; split_ifs; omega
    exact .head hadj (caterpillarTournament_reflTransGen_of_le hn d k (m - 1) hk
      (by omega) (by omega) (by omega))

private lemma caterpillarTournament_pairWinCount_ge {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin (2 * n - 1)} (ha : a ∈ players (caterpillarTournament n))
    (hb : b ∈ players (caterpillarTournament n)) (hab : a ≠ b) :
    2 ^ (n - 2) + 1 ≤
      pairWinCount (isSingleEliminationTournament_caterpillarTournament hn) ha hb hab := by
  classical
  let S := caterpillarTournament n
  let hS := isSingleEliminationTournament_caterpillarTournament hn
  suffices hlt : ∀ {a b : Fin (2 * n - 1)} (ha : a ∈ players S) (hb : b ∈ players S)
      (hab : a ≠ b), a.1 < b.1 → 2 ^ (n - 2) + 1 ≤ pairWinCount hS ha hb hab by
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact hlt ha hb hab h
    · exact absurd (Fin.ext h) hab
    · have hcomm : pairWinCount hS ha hb hab = pairWinCount hS hb ha hab.symm := by
        simp only [pairWinCount_def, hS.meetMatch_comm ha hb hab]; congr 1; ext B; simp [or_comm]
      rw [hcomm]; exact hlt hb ha hab.symm h
  clear a b ha hb hab
  intro a b ha hb hab hab_lt
  have ha_ge : n - 1 ≤ a.1 := (caterpillarTournament_isSource_iff hn).mp (mem_players_iff.mp ha)
  have hb_lt : b.1 < 2 * n - 1 := b.2
  let x : Fin (2 * n - 1) := ⟨a.1 - (n - 1), by omega⟩
  have hx_le : x.1 ≤ n - 2 := by dsimp [x]; omega
  have hx_m : x ∈ matchVertices S := by
    rw [caterpillarTournament_matchVertices_eq hn, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx_le⟩
  have ha_in : a ∈ inNeighbors S x := by
    rw [mem_inNeighbors_iff, caterpillarTournament_adj]
    refine ⟨hn, by omega, ?_⟩; dsimp [x]; rw [caterpillarParent_def]; split_ifs <;> omega
  have haa : a ∈ reachingPlayers S a := by
    rw [reachingPlayers_of_isSource (mem_players_iff.mp ha)]; exact Finset.mem_singleton_self a
  have hbb : b ∈ reachingPlayers S b := by
    rw [reachingPlayers_of_isSource (mem_players_iff.mp hb)]; exact Finset.mem_singleton_self b
  have hmeet : hS.meetMatch ha hb hab = x := by
    by_cases ha_last : a.1 = 2 * n - 3
    · have hb_in : b ∈ inNeighbors S x := by
        rw [mem_inNeighbors_iff, caterpillarTournament_adj]
        refine ⟨hn, by omega, ?_⟩; dsimp [x]; rw [caterpillarParent_def]; split_ifs <;> omega
      exact hS.meetMatch_eq_of_inNeighbors ha hb hab ha_in hb_in hab haa hbb
    · have hx_lt : x.1 < n - 2 := by dsimp [x]; omega
      let u : Fin (2 * n - 1) := ⟨x.1 + 1, by omega⟩
      have hu_in : u ∈ inNeighbors S x := by
        rw [mem_inNeighbors_iff, caterpillarTournament_adj]
        refine ⟨hn, by dsimp [u]; omega, ?_⟩
        rw [caterpillarParent_def]; dsimp [x, u]; split_ifs <;> omega
      have hau : a ≠ u := by intro h; have := congrArg Fin.val h; dsimp [x, u] at this; omega
      have hbu : b ∈ reachingPlayers S u := by
        have hbp_le : u.1 ≤ caterpillarParent n b ∧ caterpillarParent n b ≤ n - 2 := by
          rw [caterpillarParent_def]; dsimp [x, u]; split_ifs <;> omega
        have hbp_adj : S.Adj b ⟨caterpillarParent n b, by omega⟩ :=
          caterpillarTournament_adj.mpr ⟨hn, by omega, rfl⟩
        have hreach := caterpillarTournament_reflTransGen_of_le hn
          (caterpillarParent n b - u.1) u.1 (caterpillarParent n b) u.2 hbp_le.2 rfl hbp_le.1
        exact mem_reachingPlayers_iff_reflTransGen.mpr
          ⟨mem_players_iff.mp hb, .head hbp_adj hreach⟩
      exact hS.meetMatch_eq_of_inNeighbors ha hb hab ha_in hu_in hau haa hbu
  let xm : matchVertices S := ⟨x, hx_m⟩
  let Q : (y : matchVertices S) → { v : Fin (2 * n - 1) // v ∈ inNeighbors S y.1 } → Prop :=
    fun y v ↦ y = xm → v.1 = a
  let Wa : Finset (Bracket S) := @Finset.filter (Bracket S)
    (fun B ↦ ∀ y : matchVertices S, Q y (hS.bracketEquivChoice B y))
    (Classical.decPred _) Finset.univ
  have hWa_card : Wa.card = 2 ^ (n - 2) := by
    dsimp only [Wa]; rw [card_bracket_filter_choice]
    have hprod_eq : (∏ y : matchVertices S,
        (@Finset.filter { w : Fin (2 * n - 1) // w ∈ inNeighbors S y.1 }
          (Q y) (Classical.decPred _) Finset.univ).card) =
        ∏ y : matchVertices S, if y = xm then 1 else 2 := by
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      by_cases hy : y = xm
      · subst hy; simp only [↓reduceIte]
        exact card_filter_univ_eq_one (a := ⟨a, ha_in⟩) fun v ↦
          ⟨fun hv ↦ Subtype.ext (hv rfl), fun hv _ ↦ congrArg Subtype.val hv⟩
      · simp only [hy, ↓reduceIte]
        rw [card_filter_univ_eq_card (fun _ h ↦ absurd h hy), Fintype.card_coe, card_inNeighbors]
        exact caterpillarTournament_inDegree_of_mem_matchVertices hn y.2
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ xm)]
    simp only [↓reduceIte, one_mul]
    rw [Finset.prod_congr (g := fun _ ↦ 2) rfl
        fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ xm), Finset.card_univ,
      Fintype.card_coe, card_matchVertices_caterpillarTournament hn,
      (by omega : n - 1 - 1 = n - 2)]
  let W : Finset (Bracket S) := @Finset.filter (Bracket S)
    (fun B ↦ B (hS.meetMatch ha hb hab) = a ∨ B (hS.meetMatch ha hb hab) = b)
    (Classical.decPred _) Finset.univ
  have hWa_apply : ∀ B ∈ Wa, B x = a := fun B hB ↦ by
    have hQ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hB).2 xm rfl
    have h1 := bracket_apply_eq_bracketEquivChoice hS B xm
    rwa [hQ, B.map_source (mem_players_iff.mp ha)] at h1
  have hWa_sub : Wa ⊆ W := fun B hB ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_univ _, hmeet ▸ .inl (hWa_apply B hB)⟩
  obtain ⟨B₀⟩ := hS.nonempty_bracket
  let Bb : Bracket S := modifyBracket S B₀ b hb
  have hBb_val : Bb x = b :=
    modifyBracket_apply_of_mem hb (hmeet ▸ hS.right_mem_reachingPlayers_meetMatch ha hb hab)
  have hBb_mem : Bb ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_univ _, hmeet ▸ .inr hBb_val⟩
  have hBb_not : Bb ∉ Wa := fun hmem ↦ hab.symm (hBb_val.symm.trans (hWa_apply Bb hmem))
  have hcard_ins : (insert Bb Wa).card = Wa.card + 1 := Finset.card_insert_of_notMem hBb_not
  change _ ≤ W.card
  linarith [Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hBb_mem, hWa_sub⟩)]

/-- The 3-player, 2-match tournament witnesses `res(S, σ) ≤ (1 / 2) * N`. -/
theorem threePlayer_resolvingNumber_le_half :
    ∃ σ : ScoringSystem threePlayerTwoMatch,
      (resolvingNumber threePlayerTwoMatch σ : ℝ) ≤
        (1 / 2 : ℝ) * (Fintype.card (Bracket threePlayerTwoMatch) : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_threePlayer_resolvingNumber_eq_two
  exact ⟨σ, by rw [hσ, card_bracket_threePlayerTwoMatch]; norm_num⟩

/-- For every `n ≥ 2`, there exists a single-elimination tournament with `n` players and a
scoring system `σ` such that `res(S, σ) ≤ (1 / 2) * N`. -/
theorem exists_caterpillarTournament_resolvingNumber_le_half (n : ℕ) (hn : 2 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (S : Digraph V)
      (_ : IsSingleEliminationTournament S) (σ : ScoringSystem S),
      (players S).card = n ∧
      (resolvingNumber S σ : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card (Bracket S) : ℝ) := by
  let S := caterpillarTournament n
  let hS := isSingleEliminationTournament_caterpillarTournament hn
  have h2 : 2 ≤ (players S).card := by rw [card_players_caterpillarTournament hn]; exact hn
  obtain ⟨σ, hdist⟩ := exists_scoringSystem_hasDistinctSubsetSums S
  refine ⟨Fin (2 * n - 1), inferInstance, S, hS, σ, card_players_caterpillarTournament hn, ?_⟩
  obtain ⟨a, ha, b, hb, hab, hmin⟩ := minPairWinCount_spec hS h2
  have hmin_ge : 2 ^ (n - 2) + 1 ≤ minPairWinCount hS h2 :=
    hmin ▸ caterpillarTournament_pairWinCount_ge hn ha hb hab
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
  have hpow_ge : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by decide)
  have hres_nat : resolvingNumber S σ ≤ 2 ^ (n - 2) := by
    rw [resolvingNumber_eq_of_hasDistinctSubsetSums hS h2 hdist,
      card_bracket_caterpillarTournament hn]; omega
  have hcast : (resolvingNumber S σ : ℝ) ≤ ((2 ^ (n - 2) : ℕ) : ℝ) := Nat.cast_le.mpr hres_nat
  rw [card_bracket_caterpillarTournament hn, hpow]
  push_cast at hcast ⊢; linarith

end CaterpillarTournament

/-! ## Section 3: Dependence of `metricDim` on `σ` -/

section ScoringDependence

/-- Under the identically-1 scoring system on `threePlayerTwoMatch`, `dim(S, σ) = 2`. -/
theorem metricDim_threePlayerTwoMatch_ones :
    metricDim threePlayerTwoMatch (ScoringSystem.ones threePlayerTwoMatch) = 2 := by
  have hle : metricDim threePlayerTwoMatch (ScoringSystem.ones threePlayerTwoMatch) ≤ 2 := by
    calc metricDim threePlayerTwoMatch (ScoringSystem.ones threePlayerTwoMatch)
        ≤ (players threePlayerTwoMatch).card - 1 :=
          metricDim_le_card_players_sub_one isSingleEliminationTournament_threePlayerTwoMatch _
      _ = 2 := by rw [card_players_threePlayerTwoMatch]
  have hge : 2 ≤ metricDim threePlayerTwoMatch (ScoringSystem.ones threePlayerTwoMatch) := by
    classical
    by_contra hlt; push Not at hlt
    obtain ⟨ℬ, hcard, hres⟩ :=
      metricDim_spec threePlayerTwoMatch (ScoringSystem.ones threePlayerTwoMatch)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : ℬ.card ≤ 1) with h0 | h1
    · have hemp : ℬ = ∅ := Finset.card_eq_zero.mp h0
      obtain ⟨B₁, B₂, hne⟩ := Fintype.one_lt_card_iff.mp
        (by rw [card_bracket_threePlayerTwoMatch]; decide :
          1 < Fintype.card (Bracket threePlayerTwoMatch))
      obtain ⟨B₀, hB₀, _⟩ := hres B₁ hne.symm
      rw [hemp, Finset.coe_empty] at hB₀; exact Set.notMem_empty B₀ hB₀
    · obtain ⟨B₀, rfl⟩ := Finset.card_eq_one.mp h1
      let f : Bracket threePlayerTwoMatch → ℕ := fun B ↦
        (@Finset.filter (matchVertices threePlayerTwoMatch)
          (fun x ↦ B₀ x.1 = B x.1) (Classical.decPred _) Finset.univ).card
      have hmaps : ∀ B ∈ (Finset.univ : Finset (Bracket threePlayerTwoMatch)),
          f B ∈ Finset.range 3 := fun B _ ↦ by
        rw [Finset.mem_range]
        have hcard_f : f B ≤ (Finset.univ : Finset (matchVertices threePlayerTwoMatch)).card :=
          @Finset.card_filter_le _ _ _ (Classical.decPred _)
        have hm_card : (Finset.univ : Finset (matchVertices threePlayerTwoMatch)).card = 2 := by
          rw [Finset.card_univ, Fintype.card_coe, threePlayerTwoMatch_matchVertices_eq]; decide
        omega
      have hlt_card : (Finset.range 3).card <
          (Finset.univ : Finset (Bracket threePlayerTwoMatch)).card := by
        rw [Finset.card_range, Finset.card_univ, card_bracket_threePlayerTwoMatch]; decide
      obtain ⟨B₁, _, B₂, _, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
      have hsc_f : ∀ B : Bracket threePlayerTwoMatch,
          score (ScoringSystem.ones threePlayerTwoMatch) B₀ B = (f B : ℝ) := fun B ↦ by
        rw [score_def]
        trans ∑ _x ∈ (@Finset.filter (matchVertices threePlayerTwoMatch)
            (fun x ↦ B₀ x.1 = B x.1) (Classical.decPred _) Finset.univ), (1 : ℝ)
        · exact Finset.sum_congr rfl fun _ _ ↦ rfl
        · simp [f]
      have hsc : score (ScoringSystem.ones threePlayerTwoMatch) B₀ B₁ =
          score (ScoringSystem.ones threePlayerTwoMatch) B₀ B₂ := by
        rw [hsc_f B₁, hsc_f B₂, heq]
      obtain ⟨B', hB', hdiff⟩ := hres B₁ hne.symm
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hB'; subst hB'; exact hdiff hsc
  exact le_antisymm hle hge

private lemma threePlayerTwoMatch_inNeighbors_zero_and_one :
    inNeighbors threePlayerTwoMatch 0 = {1, 4} ∧
    inNeighbors threePlayerTwoMatch 1 = {2, 3} := by
  refine ⟨?_, ?_⟩ <;> (ext v; fin_cases v <;> simp [mem_inNeighbors_iff])

private lemma threePlayerTwoMatch_isSource_two_three_four {a : Fin 5}
    (ha : a ∈ ({2, 3, 4} : Finset (Fin 5))) : threePlayerTwoMatch.IsSource a := by
  fin_cases a <;> dsimp at ha <;> simp at ha <;> intro w hw <;> fin_cases w <;> simp at hw

/-- The maximum player gap of `threePlayerTwoMatch` is `1`. -/
theorem maxPlayerGap_threePlayerTwoMatch :
    maxPlayerGap isSingleEliminationTournament_threePlayerTwoMatch = 1 := by
  classical
  let h3 := isSingleEliminationTournament_threePlayerTwoMatch
  obtain ⟨hi0, hi1⟩ := threePlayerTwoMatch_inNeighbors_zero_and_one
  have hs : ∀ a ∈ ({2, 3, 4} : Finset (Fin 5)),
      reachingPlayers threePlayerTwoMatch a = {a} := fun a ha ↦
    reachingPlayers_of_isSource (threePlayerTwoMatch_isSource_two_three_four ha)
  have hr1 : reachingPlayers threePlayerTwoMatch 1 = {2, 3} := by
    rw [reachingPlayers_eq_biUnion_inNeighbors (fun h ↦ h 2 (by simp)), hi1,
      Finset.biUnion_insert, Finset.singleton_biUnion, hs 2 (by simp), hs 3 (by simp)]
    ext v; simp
  have hr0 : reachingPlayers threePlayerTwoMatch 0 = {2, 3, 4} := by
    have hs0 : (0 : Fin 5) = h3.sink :=
      h3.eq_sink_of_isSink fun w hw ↦ by fin_cases w <;> simp at hw
    rw [hs0, h3.reachingPlayers_sink, threePlayerTwoMatch_players_eq]
  have hgap : ∀ x : matchVertices threePlayerTwoMatch, vertexPlayerGap h3 x = 1 := by
    intro ⟨x, hx⟩
    have hx' := hx
    rw [threePlayerTwoMatch_matchVertices_eq, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl <;> rw [vertexPlayerGap_def] <;> dsimp only
    · have hsup : Finset.sup' (inNeighbors threePlayerTwoMatch 0)
          (mem_matchVertices_iff_inNeighbors_nonempty.mp hx)
          (fun w ↦ (reachingPlayers threePlayerTwoMatch w).card) = 2 := by
        refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_) ?_
        · rw [hi0, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> [rw [hr1]; rw [hs 4 (by simp)]] <;> decide
        · have := Finset.le_sup' (fun w ↦ (reachingPlayers threePlayerTwoMatch w).card)
            (by rw [hi0]; simp : (1 : Fin 5) ∈ inNeighbors threePlayerTwoMatch 0)
          rwa [hr1] at this
      rw [hr0, hsup]; decide
    · have hsup : Finset.sup' (inNeighbors threePlayerTwoMatch 1)
          (mem_matchVertices_iff_inNeighbors_nonempty.mp hx)
          (fun w ↦ (reachingPlayers threePlayerTwoMatch w).card) = 1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_) ?_
        · rw [hi1, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> [rw [hs 2 (by simp)]; rw [hs 3 (by simp)]] <;> decide
        · have := Finset.le_sup' (fun w ↦ (reachingPlayers threePlayerTwoMatch w).card)
            (by rw [hi1]; simp : (2 : Fin 5) ∈ inNeighbors threePlayerTwoMatch 1)
          rwa [hs 2 (by simp)] at this
      rw [hr1, hsup]; decide
  refine le_antisymm ((maxPlayerGap_le_iff h3 1).mpr fun x ↦ (hgap x).le) ?_
  have h0_m : (0 : Fin 5) ∈ matchVertices threePlayerTwoMatch := by
    rw [threePlayerTwoMatch_matchVertices_eq]; simp
  exact (hgap ⟨0, h0_m⟩).symm.trans_le (vertexPlayerGap_le_maxPlayerGap h3 ⟨0, h0_m⟩)

/-- There exists a single-elimination tournament `S` and scoring systems `σ₁, σ₂` on `S` such
that `dim(S, σ₁) ≠ dim(S, σ₂)` and `maxPlayerGap hS < dim(S, σ₂)`. -/
theorem exists_metricDim_depend_on_scoringSystem :
    ∃ (V : Type) (_ : Fintype V) (S : Digraph V) (hS : IsSingleEliminationTournament S)
      (σ₁ σ₂ : ScoringSystem S),
      metricDim S σ₁ ≠ metricDim S σ₂ ∧ maxPlayerGap hS < metricDim S σ₂ := by
  obtain ⟨σ₁, hσ₁⟩ := exists_scoringSystem_metricDim_eq_maxPlayerGap
    isSingleEliminationTournament_threePlayerTwoMatch
  rw [maxPlayerGap_threePlayerTwoMatch] at hσ₁
  refine ⟨Fin 5, inferInstance, threePlayerTwoMatch,
    isSingleEliminationTournament_threePlayerTwoMatch, σ₁,
    ScoringSystem.ones threePlayerTwoMatch, ?_, ?_⟩
  · rw [hσ₁, metricDim_threePlayerTwoMatch_ones]; decide
  · rw [maxPlayerGap_threePlayerTwoMatch, metricDim_threePlayerTwoMatch_ones]; decide

end ScoringDependence

end Papers.arxiv_2602_06950
