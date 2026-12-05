module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.ConcentrationEvents

/-!
# Greedy Heavy-Edge Cell Walks and Coordinate Locality

This module defines the deterministic greedy heavy-edge walk inside a grid cell `U` and proves
its spanning-tree lower bound and finite edge-set locality properties for Ghurumuruhan Ganesan,
*Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`, Section 2, proof of Theorem 1(a), `\eqref{wj_def}`–`\eqref{neha_tits}`):

1. **Greedy heavy-edge walk**: `greedyStepVertex`, `greedyStepActive`, `greedyStepWeight`, and
   `greedyGoodCount`, counting heavy edges (`≥ z`) along `m` self-avoiding steps starting from `v₀`.
2. **Cell spanning tree comparison**: `mul_greedyGoodCount_le_maxSpanningTreeWeight_cellSubgraph`
   shows that the greedy heavy-edge weight lower-bounds `maxSpanningTreeWeight (cellSubgraph ...)`.
3. **Coordinate locality**: `starEdges` and `freeEdges` witness that each greedy step depends only
   on incident edges into `U \ S`, disjoint from edges supported on future unvisited vertices.

## Main declarations

* `Papers.arxiv_2608_08529.mkEdge`, `Papers.arxiv_2608_08529.greedyStepVertex`,
  `Papers.arxiv_2608_08529.greedyStepActive`, `Papers.arxiv_2608_08529.greedyStepWeight`,
  `Papers.arxiv_2608_08529.greedyGoodCount`.
* `Papers.arxiv_2608_08529.mul_greedyGoodCount_le_maxSpanningTreeWeight_cellSubgraph`.
* `Papers.arxiv_2608_08529.EdgeSample`, `Papers.arxiv_2608_08529.edgeProdMeasure`,
  `Papers.arxiv_2608_08529.starEdges`, `Papers.arxiv_2608_08529.freeEdges`,
  `Papers.arxiv_2608_08529.disjoint_starEdges_freeEdges_insert`,
  `Papers.arxiv_2608_08529.greedyStep_congr_on_starEdges`,
  `Papers.arxiv_2608_08529.greedyGoodCount_congr_on_freeEdges`.

## Source correspondence

* Section 2 proof of Theorem 1(a) (eqs. `\eqref{wj_def}`–`\eqref{neha_tits}`):
  `greedyStepVertex`, `greedyGoodCount`,
  `mul_greedyGoodCount_le_maxSpanningTreeWeight_cellSubgraph`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Greedy Heavy-Edge Walk in a Grid Cell -/

section GreedyWalk

/-- Non-diagonal unordered edge between distinct vertices `u ≠ v` in `Fin n`. -/
@[expose] def mkEdge {n : ℕ} {u v : Fin n} (huv : u ≠ v) : EdgeIdx n :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩

/-- Candidate open neighbors of `v` inside `U \ S`. -/
@[expose] noncomputable def openCandidates {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (Z : EdgeIdx n → Bool) : Finset (Fin n) := by
  classical
  exact (U \ S).filter fun u ↦ ∃ huv : v ≠ u, Z (mkEdge huv) = true

/-- Membership characterization for `openCandidates`. -/
@[simp]
theorem mem_openCandidates {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    {Z : EdgeIdx n → Bool} {u : Fin n} :
    u ∈ openCandidates U S v Z ↔ u ∈ U \ S ∧ ∃ huv : v ≠ u, Z (mkEdge huv) = true := by
  classical
  simp [openCandidates]

private lemma maxCand_nonempty {n : ℕ} {cand : Finset (Fin n)} (hcand : cand.Nonempty)
    (v : Fin n) (W : EdgeIdx n → ℝ) :
    (cand.filter fun u ↦
      edgeWeight W s(v, u) =
        (cand.image fun x ↦ edgeWeight W s(v, x)).max' (hcand.image _)).Nonempty := by
  obtain ⟨u, hu, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem
    (cand.image fun x ↦ edgeWeight W s(v, x)) (hcand.image _))
  exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmax⟩⟩

/-- Next vertex chosen by the greedy heavy-edge walk from `(S, v)` in `U`: the smallest-index
open neighbor in `U \ S` maximizing `W(v, u)` if one exists, and otherwise `min' (U \ S)` (or
`v` if `U \ S` is empty). -/
@[expose] noncomputable def greedyStepVertex {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ) : Fin n := by
  classical
  let cand := openCandidates U S v Z
  by_cases hcand : cand.Nonempty
  · let maxW := (cand.image fun x ↦ edgeWeight W s(v, x)).max' (hcand.image _)
    exact (cand.filter fun u ↦ edgeWeight W s(v, u) = maxW).min' (by
      obtain ⟨u, hu, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem
        (cand.image fun x ↦ edgeWeight W s(v, x)) (hcand.image _))
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmax⟩⟩)
  · by_cases hrem : (U \ S).Nonempty
    · exact (U \ S).min' hrem
    · exact v

/-- Whether the greedy step from `(S, v)` in `U` traversed an actual open edge into `U \ S`. -/
@[expose] noncomputable def greedyStepActive {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (Z : EdgeIdx n → Bool) : Bool := by
  classical
  exact decide (openCandidates U S v Z).Nonempty

/-- Edge weight collected at the greedy step from `(S, v)` in `U` (`0` if no open neighbor in
`U \ S` exists). -/
@[expose] noncomputable def greedyStepWeight {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ) : ℝ :=
  if greedyStepActive U S v Z = true then
    edgeWeight W s(v, greedyStepVertex U S v Z W)
  else 0

/-- Definitional unfolding of `greedyStepWeight`. -/
theorem greedyStepWeight_def {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ) :
    greedyStepWeight U S v Z W =
      if greedyStepActive U S v Z = true then
        edgeWeight W s(v, greedyStepVertex U S v Z W)
      else 0 :=
  rfl

/-- Whenever `U \ S` is nonempty, `greedyStepVertex U S v Z W` belongs to `U \ S`. -/
theorem greedyStepVertex_mem_sdiff {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    (hrem : (U \ S).Nonempty) (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ) :
    greedyStepVertex U S v Z W ∈ U \ S := by
  classical
  dsimp [greedyStepVertex]
  split_ifs with hcand
  · have hmem := Finset.min'_mem _ (maxCand_nonempty hcand v W)
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
  · exact Finset.min'_mem (U \ S) hrem

/-- Characterization of when `greedyStepActive U S v Z` is `true`. -/
theorem greedyStepActive_eq_true_iff {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    {Z : EdgeIdx n → Bool} :
    greedyStepActive U S v Z = true ↔
      ∃ u ∈ U \ S, ∃ huv : v ≠ u, Z (mkEdge huv) = true := by
  classical
  dsimp [greedyStepActive, openCandidates]
  simp only [decide_eq_true_eq, Finset.Nonempty, Finset.mem_filter]

private lemma greedyStepActive_adj {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ)
    (hact : greedyStepActive U S v Z = true) :
    ∃ huv : v ≠ greedyStepVertex U S v Z W, Z (mkEdge huv) = true := by
  classical
  have hcand : (openCandidates U S v Z).Nonempty := by
    dsimp [greedyStepActive] at hact
    exact of_decide_eq_true hact
  have hmem : greedyStepVertex U S v Z W ∈ openCandidates U S v Z := by
    dsimp [greedyStepVertex]
    rw [dite_eq_left hcand]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (maxCand_nonempty hcand v W))).1
  exact (Finset.mem_filter.mp hmem).2

/-- When `greedyStepActive U S v Z = true`, `greedyStepWeight` equals the weight of the chosen
edge. -/
theorem greedyStepWeight_eq_of_active {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    {Z : EdgeIdx n → Bool} {W : EdgeIdx n → ℝ}
    (hact : greedyStepActive U S v Z = true) :
    greedyStepWeight U S v Z W = edgeWeight W s(v, greedyStepVertex U S v Z W) := by
  dsimp [greedyStepWeight]
  rw [ite_eq_left hact]

private lemma greedyStepWeight_eq_zero_of_not_active {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    {Z : EdgeIdx n → Bool} {W : EdgeIdx n → ℝ}
    (hact : ¬ greedyStepActive U S v Z = true) :
    greedyStepWeight U S v Z W = 0 := by
  dsimp [greedyStepWeight]
  rw [ite_eq_right hact]

/-- Any open candidate edge `(v, u)` with `u ∈ U \ S` lower-bounds `greedyStepWeight` and forces
`greedyStepActive = true`. -/
theorem le_greedyStepWeight_of_cand {n : ℕ} {U S : Finset (Fin n)} {v u : Fin n}
    {Z : EdgeIdx n → Bool} {W : EdgeIdx n → ℝ}
    (hu : u ∈ U \ S) (huv : v ≠ u) (hZ : Z (mkEdge huv) = true) :
    greedyStepActive U S v Z = true ∧ W (mkEdge huv) ≤ greedyStepWeight U S v Z W := by
  classical
  have hucand : u ∈ openCandidates U S v Z :=
    Finset.mem_filter.mpr ⟨hu, huv, hZ⟩
  have hcand : (openCandidates U S v Z).Nonempty := ⟨u, hucand⟩
  have hact : greedyStepActive U S v Z = true := by
    dsimp [greedyStepActive]
    exact decide_eq_true hcand
  refine ⟨hact, ?_⟩
  rw [greedyStepWeight_eq_of_active hact]
  have hmax : edgeWeight W s(v, u) ≤ edgeWeight W s(v, greedyStepVertex U S v Z W) := by
    dsimp [greedyStepVertex]
    rw [dite_eq_left hcand]
    have hmem := Finset.min'_mem
      ((openCandidates U S v Z).filter fun x ↦
        edgeWeight W s(v, x) =
          ((openCandidates U S v Z).image fun y ↦ edgeWeight W s(v, y)).max' (hcand.image _))
      (maxCand_nonempty hcand v W)
    rw [(Finset.mem_filter.mp hmem).2]
    exact Finset.le_max' ((openCandidates U S v Z).image fun y ↦ edgeWeight W s(v, y))
      _ (Finset.mem_image_of_mem _ hucand)
  rwa [edgeWeight_mk W huv] at hmax

/-- Explicit order-and-maximality characterization of `greedyStepVertex U S v Z W = u₀`. -/
theorem greedyStepVertex_eq_iff {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    (hrem : (U \ S).Nonempty) (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ) (u₀ : Fin n) :
    greedyStepVertex U S v Z W = u₀ ↔
      let cand := openCandidates U S v Z
      (cand.Nonempty ∧ u₀ ∈ cand ∧
        (∀ u ∈ cand, edgeWeight W s(v, u) ≤ edgeWeight W s(v, u₀)) ∧
        (∀ u ∈ cand, u < u₀ → edgeWeight W s(v, u) < edgeWeight W s(v, u₀))) ∨
      (¬ cand.Nonempty ∧ (U \ S).min' hrem = u₀) := by
  classical
  dsimp [greedyStepVertex]
  by_cases hcand : (openCandidates U S v Z).Nonempty
  · rw [dite_eq_left hcand]
    set cand := openCandidates U S v Z
    set maxW := (cand.image fun x ↦ edgeWeight W s(v, x)).max' (hcand.image _)
    set M := cand.filter fun u ↦ edgeWeight W s(v, u) = maxW
    have hM : M.Nonempty := maxCand_nonempty hcand v W
    simp only [cand] at hcand
    simp only [hcand, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro rfl
      have hmem := Finset.mem_filter.mp (Finset.min'_mem M hM)
      refine ⟨hmem.1, fun u hu ↦ ?_, fun u hu hlt ↦ ?_⟩
      · rw [hmem.2]
        dsimp only [maxW]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x ↦ edgeWeight W s(v, x)) hu)
      · have hle : edgeWeight W s(v, u) ≤ maxW := by
          dsimp only [maxW]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x ↦ edgeWeight W s(v, x)) hu)
        refine lt_of_le_of_ne (hmem.2 ▸ hle) fun heq ↦ ?_
        have huM : u ∈ M := Finset.mem_filter.mpr ⟨hu, heq.trans hmem.2⟩
        exact (Finset.min'_le M u huM).not_gt hlt
    · rintro ⟨hu0, hle, hlt⟩
      have hmax_eq : edgeWeight W s(v, u₀) = maxW := by
        dsimp only [maxW]
        refine le_antisymm
          (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x ↦ edgeWeight W s(v, x)) hu0)) ?_
        obtain ⟨u₁, hu₁, hmax₁⟩ := Finset.mem_image.mp
          (Finset.max'_mem (cand.image fun x ↦ edgeWeight W s(v, x)) (hcand.image _))
        rw [← hmax₁]
        exact hle u₁ hu₁
      have hu0M : u₀ ∈ M := Finset.mem_filter.mpr ⟨hu0, hmax_eq⟩
      refine le_antisymm (Finset.min'_le M u₀ hu0M) ?_
      by_contra hlt_min
      push Not at hlt_min
      have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem M hM)
      exact (hlt _ hmin_mem.1 hlt_min).ne (hmin_mem.2.trans hmax_eq.symm)
  · rw [dite_eq_right hcand, dite_eq_left hrem]
    simp [hcand]

/-- Sequence of `m + 1` vertices generated by `m` greedy steps starting at `(S, v)`. -/
private noncomputable def greedyWalkVerts {n : ℕ} (U : Finset (Fin n)) (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) : (m : ℕ) → Finset (Fin n) → Fin n → Fin (m + 1) → Fin n
  | 0, _, v => fun _ ↦ v
  | m + 1, S, v =>
    let u := greedyStepVertex U S v Z W
    Fin.cons v (greedyWalkVerts U Z W m (insert u S) u)

/-- Sequence of `m` active-edge indicators along `greedyWalkVerts`. -/
private noncomputable def greedyWalkActive {n : ℕ} (U : Finset (Fin n)) (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) : (m : ℕ) → Finset (Fin n) → Fin n → Fin m → Bool
  | 0, _, _ => Fin.elim0
  | m + 1, S, v =>
    let u := greedyStepVertex U S v Z W
    Fin.cons (greedyStepActive U S v Z) (greedyWalkActive U Z W m (insert u S) u)

/-- Sequence of `m` step weights along `greedyWalkVerts`. -/
private noncomputable def greedyWalkWeights {n : ℕ} (U : Finset (Fin n)) (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) : (m : ℕ) → Finset (Fin n) → Fin n → Fin m → ℝ
  | 0, _, _ => Fin.elim0
  | m + 1, S, v =>
    let u := greedyStepVertex U S v Z W
    Fin.cons (greedyStepWeight U S v Z W) (greedyWalkWeights U Z W m (insert u S) u)

/-- Number of active steps among the `m` greedy steps whose edge weight is at least `z`. -/
@[expose] noncomputable def greedyGoodCount {n : ℕ} (U : Finset (Fin n)) (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) (z : ℝ) : (m : ℕ) → Finset (Fin n) → Fin n → ℕ
  | 0, _, _ => 0
  | m + 1, S, v =>
    let u := greedyStepVertex U S v Z W
    (if greedyStepActive U S v Z = true ∧ z ≤ greedyStepWeight U S v Z W then 1 else 0) +
      greedyGoodCount U Z W z m (insert u S) u

/-- Base-case evaluation of `greedyGoodCount` at `0` steps. -/
@[simp]
theorem greedyGoodCount_zero {n : ℕ} (U : Finset (Fin n)) (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) (z : ℝ) (S : Finset (Fin n)) (v : Fin n) :
    greedyGoodCount U Z W z 0 S v = 0 :=
  rfl

/-- Inductive step expansion for `greedyGoodCount`. -/
theorem greedyGoodCount_succ {n : ℕ} (U : Finset (Fin n)) (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) (z : ℝ) (m : ℕ) (S : Finset (Fin n)) (v : Fin n) :
    greedyGoodCount U Z W z (m + 1) S v =
      (if greedyStepActive U S v Z = true ∧ z ≤ greedyStepWeight U S v Z W then 1 else 0) +
        greedyGoodCount U Z W z m (insert (greedyStepVertex U S v Z W) S)
          (greedyStepVertex U S v Z W) :=
  rfl

private lemma insert_sdiff_singleton_eq {n : ℕ} {S : Finset (Fin n)} {u : Fin n} (huS : u ∉ S) :
    insert u S \ {u} = S := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hy, hne⟩
    · exact False.elim (hne rfl)
    · exact hy
  · intro hy
    exact ⟨Or.inr hy, fun hyu ↦ huS (hyu ▸ hy)⟩

/-- When `S ⊆ U` and `S.card + (m + 1) ≤ U.card`, `U \ S` is nonempty. -/
theorem rem_nonempty_of_subset {n : ℕ} {U S : Finset (Fin n)} {m : ℕ}
    (hSU : S ⊆ U) (hcard : S.card + (m + 1) ≤ U.card) : (U \ S).Nonempty := by
  have hrem_card : 1 ≤ (U \ S).card := by
    rw [Finset.card_sdiff_of_subset hSU]
    omega
  exact Finset.card_pos.mp (by omega)

/-- State-invariant maintenance for a single step of the greedy walk. -/
theorem greedyStep_next_state {n : ℕ} {U S : Finset (Fin n)} {v : Fin n} {m : ℕ}
    (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ)
    (hSU : S ⊆ U) (hcard : S.card + (m + 1) ≤ U.card) :
    let u := greedyStepVertex U S v Z W
    u ∈ U \ S ∧ insert u S ⊆ U ∧ u ∈ insert u S ∧ (insert u S).card + m ≤ U.card := by
  have hrem : (U \ S).Nonempty := rem_nonempty_of_subset hSU hcard
  have hu_rem : greedyStepVertex U S v Z W ∈ U \ S := greedyStepVertex_mem_sdiff hrem Z W
  obtain ⟨huU, huS⟩ := Finset.mem_sdiff.mp hu_rem
  refine ⟨hu_rem, Finset.insert_subset huU hSU, Finset.mem_insert_self _ S, ?_⟩
  rw [Finset.card_insert_of_notMem huS]
  omega

private lemma greedyWalkVerts_mem_sdiff {n : ℕ} {U : Finset (Fin n)} (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) :
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      ∀ i : Fin (m + 1), greedyWalkVerts U Z W m S v i ∈ U \ (S \ {v})
  | 0, S, v, hSU, hvS, _, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    dsimp [greedyWalkVerts]
    exact Finset.mem_sdiff.mpr ⟨hSU hvS, by simp⟩
  | m + 1, S, v, hSU, hvS, hcard, i => by
    let u := greedyStepVertex U S v Z W
    obtain ⟨hu_rem, hSU', huS', hcard'⟩ := greedyStep_next_state (v := v) Z W hSU hcard
    have huS : u ∉ S := (Finset.mem_sdiff.mp hu_rem).2
    refine Fin.cases ?_ ?_ i
    · dsimp [greedyWalkVerts]
      exact Finset.mem_sdiff.mpr ⟨hSU hvS, by simp⟩
    · intro j
      dsimp [greedyWalkVerts]
      have hmem := greedyWalkVerts_mem_sdiff Z W m hSU' huS' hcard' j
      rw [insert_sdiff_singleton_eq huS] at hmem
      obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hmem
      exact Finset.mem_sdiff.mpr ⟨hxU, fun h ↦ hxS (Finset.mem_sdiff.mp h).1⟩

private lemma greedyWalkVerts_injective {n : ℕ} {U : Finset (Fin n)} (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) :
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      Function.Injective (greedyWalkVerts U Z W m S v)
  | 0, _, _, _, _, _ => fun i₁ i₂ _ ↦ (Fin.eq_zero i₁).trans (Fin.eq_zero i₂).symm
  | m + 1, S, v, hSU, hvS, hcard => by
    set u := greedyStepVertex U S v Z W
    obtain ⟨hu_rem, hSU', huS', hcard'⟩ := greedyStep_next_state (v := v) Z W hSU hcard
    have huS : u ∉ S := (Finset.mem_sdiff.mp hu_rem).2
    have hinj_tail := greedyWalkVerts_injective Z W m hSU' huS' hcard'
    have hnot_v : ∀ j : Fin (m + 1), greedyWalkVerts U Z W m (insert u S) u j ≠ v := by
      intro j hveq
      have hmem := greedyWalkVerts_mem_sdiff Z W m hSU' huS' hcard' j
      rw [hveq, insert_sdiff_singleton_eq huS] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hvS
    intro i₁ i₂
    rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩ <;> intro h
    · rfl
    · simp only [greedyWalkVerts, Fin.cons_zero, Fin.cons_succ] at h
      exact False.elim (hnot_v _ h.symm)
    · simp only [greedyWalkVerts, Fin.cons_zero, Fin.cons_succ] at h
      exact False.elim (hnot_v _ h)
    · simp only [greedyWalkVerts, Fin.cons_succ] at h
      exact congrArg Fin.succ (hinj_tail h)

private lemma greedyWalkStep_spec {n : ℕ} {U : Finset (Fin n)} (Z : EdgeIdx n → Bool)
    (W : EdgeIdx n → ℝ) :
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      ∀ j : Fin m,
        let a := greedyWalkVerts U Z W m S v ⟨j.1, by omega⟩
        let b := greedyWalkVerts U Z W m S v ⟨j.1 + 1, by omega⟩
        (greedyWalkActive U Z W m S v j = true →
          ∃ hab : a ≠ b, Z (mkEdge hab) = true ∧ greedyWalkWeights U Z W m S v j = W (mkEdge hab)) ∧
        (greedyWalkActive U Z W m S v j ≠ true → greedyWalkWeights U Z W m S v j = 0)
  | 0, _, _, _, _, _, j => Fin.elim0 j
  | m + 1, S, v, hSU, hvS, hcard, j => by
    set u := greedyStepVertex U S v Z W
    obtain ⟨_, hSU', huS', hcard'⟩ := greedyStep_next_state (v := v) Z W hSU hcard
    refine Fin.cases ?_ ?_ j
    · dsimp only [greedyWalkVerts, greedyWalkActive, greedyWalkWeights]
      rw [show (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) = 0 from rfl,
        show (⟨(0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 2)) = Fin.succ 0 from rfl,
        Fin.cons_zero, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
      have h0 : greedyWalkVerts U Z W m (insert u S) u 0 = u := by
        cases m <;> rfl
      rw [h0]
      refine ⟨fun hact ↦ ?_, fun hnact ↦ greedyStepWeight_eq_zero_of_not_active hnact⟩
      obtain ⟨hvu, hZ⟩ := greedyStepActive_adj Z W hact
      refine ⟨hvu, hZ, ?_⟩
      rw [greedyStepWeight_eq_of_active hact, edgeWeight_mk W hvu]
      rfl
    · intro j'
      dsimp only [greedyWalkVerts, greedyWalkActive, greedyWalkWeights]
      rw [show (⟨j'.succ.1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨j'.1, by omega⟩ from rfl,
        show (⟨j'.succ.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨j'.1 + 1, by omega⟩ from rfl,
        Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      exact greedyWalkStep_spec Z W m hSU' huS' hcard' j'

private lemma greedyWalkWeights_nonneg {n : ℕ} {U : Finset (Fin n)} {Z : EdgeIdx n → Bool}
    {W : EdgeIdx n → ℝ} (hW : ∀ e, 0 ≤ W e) {m : ℕ} {S : Finset (Fin n)} {v : Fin n}
    (hSU : S ⊆ U) (hvS : v ∈ S) (hcard : S.card + m ≤ U.card) (j : Fin m) :
    0 ≤ greedyWalkWeights U Z W m S v j := by
  have hspec := greedyWalkStep_spec Z W m hSU hvS hcard j
  by_cases hact : greedyWalkActive U Z W m S v j = true
  · obtain ⟨hab, _, hwt⟩ := hspec.1 hact
    rw [hwt]
    exact hW _
  · rw [hspec.2 hact]

private lemma mul_greedyGoodCount_le_sum_weights {n : ℕ} {U : Finset (Fin n)}
    {Z : EdgeIdx n → Bool} {W : EdgeIdx n → ℝ} (hW : ∀ e, 0 ≤ W e) {z : ℝ} (hz : 0 ≤ z) :
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      z * (greedyGoodCount U Z W z m S v : ℝ) ≤ ∑ j : Fin m, greedyWalkWeights U Z W m S v j
  | 0, _, _, _, _, _ => by simp [greedyGoodCount]
  | m + 1, S, v, hSU, hvS, hcard => by
    let u := greedyStepVertex U S v Z W
    obtain ⟨_, hSU', huS', hcard'⟩ := greedyStep_next_state (v := v) Z W hSU hcard
    rw [Fin.sum_univ_succ]
    dsimp [greedyGoodCount, greedyWalkWeights]
    rw [Fin.cons_zero]
    simp only [Fin.cons_succ]
    push_cast
    rw [mul_add]
    have htail := mul_greedyGoodCount_le_sum_weights (Z := Z) hW hz m hSU' huS' hcard'
    have hhead : z * ((if greedyStepActive U S v Z = true ∧ z ≤ greedyStepWeight U S v Z W
        then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ greedyStepWeight U S v Z W := by
      split_ifs with h
      · push_cast; linarith [h.2]
      · push_cast; rw [mul_zero]
        have h0 := greedyWalkWeights_nonneg (Z := Z) hW hSU hvS hcard 0
        simpa [greedyWalkWeights] using h0
    push_cast at hhead
    linarith

/-- If `cellSubgraph` is connected and all vertices of `U` lie in
`cellSquare (gridSideCount r) idx`, then `z * greedyGoodCount` is bounded above by
`maxSpanningTreeWeight (cellSubgraph ...)`. -/
theorem mul_greedyGoodCount_le_maxSpanningTreeWeight_cellSubgraph
    {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {X : Fin n → Point2} {Z : EdgeIdx n → Bool} {W : EdgeIdx n → ℝ}
    (hW : ∀ e, 0 ≤ W e)
    (idx : Fin (gridSideCount r * gridSideCount r))
    (hconn : (cellSubgraph r X Z ∅ (gridSideCount r)
      (by have := four_le_gridSideCount hr0 hr1; omega) idx).Connected)
    (hXunit : ∀ v : Fin n, X v ∈ unitSquare)
    {U : Finset (Fin n)}
    (hU : ∀ x ∈ U, cellOf (gridSideCount r)
      (by have := four_le_gridSideCount hr0 hr1; omega) (X x) = idx)
    {m : ℕ} {v₀ : Fin n} (hv₀ : v₀ ∈ U) (hm : 1 + m ≤ U.card)
    {z : ℝ} (hz : 0 ≤ z) :
    z * (greedyGoodCount U Z W z m {v₀} v₀ : ℝ) ≤
      maxSpanningTreeWeight
        (cellSubgraph r X Z ∅ (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx)
        (fun e ↦ edgeWeight W (e.map Subtype.val)) := by
  classical
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let Gidx := cellSubgraph r X Z ∅ k hk idx
  let Vidx := {x : Fin n // x ∉ (∅ : Set (Fin n)) ∧ cellOf k hk (X x) = idx}
  have hS0U : ({v₀} : Finset (Fin n)) ⊆ U := Finset.singleton_subset_iff.mpr hv₀
  have hv0S0 : v₀ ∈ ({v₀} : Finset (Fin n)) := Finset.mem_singleton_self v₀
  have hcard0 : ({v₀} : Finset (Fin n)).card + m ≤ U.card := by simpa using hm
  let verts := greedyWalkVerts U Z W m {v₀} v₀
  let act := greedyWalkActive U Z W m {v₀} v₀
  let wts := greedyWalkWeights U Z W m {v₀} v₀
  have hverts_memU : ∀ i : Fin (m + 1), verts i ∈ U := fun i ↦
    (Finset.mem_sdiff.mp (greedyWalkVerts_mem_sdiff Z W m hS0U hv0S0 hcard0 i)).1
  have hverts_inj : Function.Injective verts :=
    greedyWalkVerts_injective Z W m hS0U hv0S0 hcard0
  let verts' : Fin (m + 1) → Vidx := fun i ↦
    ⟨verts i, Set.notMem_empty _, hU (verts i) (hverts_memU i)⟩
  have hverts'_inj : Function.Injective verts' := fun i₁ i₂ h ↦
    hverts_inj (congrArg Subtype.val h)
  let epair : Fin m → Sym2 Vidx := fun j ↦
    s(verts' ⟨j.1, by omega⟩, verts' ⟨j.1 + 1, by omega⟩)
  let Eact : Set (Sym2 Vidx) := {e : Sym2 Vidx | ∃ j : Fin m, act j = true ∧ e = epair j}
  let A : SimpleGraph Vidx := fromEdgeSet Eact
  have hA_le_path : A ≤ fromEdgeSet {e : Sym2 Vidx | ∃ j : Fin m, e = epair j} :=
    fromEdgeSet_mono fun _ ⟨j, _, heq⟩ ↦ ⟨j, heq⟩
  have hA_acyc : A.IsAcyclic :=
    (fromEdgeSet_path_isAcyclic hverts'_inj).anti hA_le_path
  have hA_le_G : A ≤ Gidx := by
    refine Gidx.fromEdgeSet_le.mpr ?_
    rintro e ⟨⟨j, hj_act, rfl⟩, -⟩
    rw [Gidx.mem_edgeSet, cellSubgraph_adj, brggGraph_adj]
    obtain ⟨hab, hZ, _⟩ := (greedyWalkStep_spec Z W m hS0U hv0S0 hcard0 j).1 hj_act
    have ha_cell : X (verts ⟨j.1, by omega⟩) ∈ cellSquare k idx := by
      have h := mem_cellSquare_cellOf hk (hXunit (verts ⟨j.1, by omega⟩))
      rwa [hU (verts ⟨j.1, by omega⟩) (hverts_memU ⟨j.1, by omega⟩)] at h
    have hb_cell : X (verts ⟨j.1 + 1, by omega⟩) ∈ cellSquare k idx := by
      have h := mem_cellSquare_cellOf hk (hXunit (verts ⟨j.1 + 1, by omega⟩))
      rwa [hU (verts ⟨j.1 + 1, by omega⟩) (hverts_memU ⟨j.1 + 1, by omega⟩)] at h
    exact ⟨hab, dist_lt_of_mem_cellSquare hr0 hr1 ha_cell hb_cell, hZ⟩
  have hwG_nn : ∀ e ∈ Gidx.edgeSet, 0 ≤ edgeWeight W (e.map Subtype.val) := fun e _ ↦
    edgeWeight_nonneg hW _
  have hdisj_diag : Disjoint Eact Sym2.diagSet := by
    rw [Set.disjoint_left]
    rintro e ⟨j, _, rfl⟩ hdiag
    rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
    have hfin := congrArg Fin.val (hverts'_inj hdiag)
    dsimp only at hfin
    omega
  have hEA : A.edgeSet = Eact := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdisj_diag]
  have hwt_A : (graphWeight A) (fun e ↦ edgeWeight W (e.map Subtype.val)) = ∑ j : Fin m, wts j := by
    let F_act : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ act j = true
    have hsum_act : ∑ j : Fin m, wts j = ∑ j ∈ F_act, wts j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
      have hnact : act j ≠ true := by
        simpa [F_act] using hj_not
      exact (greedyWalkStep_spec Z W m hS0U hv0S0 hcard0 j).2 hnact
    rw [graphWeight_eq_sum_edgeFinset, hsum_act]
    symm
    refine Finset.sum_bij (fun (j : Fin m) _ ↦ epair j)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun j hj ↦ ?_)
    · rw [SimpleGraph.mem_edgeFinset, hEA]
      exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val (hverts'_inj h1))
      · have ha := congrArg Fin.val (hverts'_inj h1)
        have hb := congrArg Fin.val (hverts'_inj h2)
        dsimp only at ha hb
        omega
    · rw [SimpleGraph.mem_edgeFinset, hEA] at he
      obtain ⟨j, hj_act, rfl⟩ := he
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_act⟩, rfl⟩
    · have hj_act : act j = true := (Finset.mem_filter.mp hj).2
      obtain ⟨hab, _, hwt_eq⟩ := (greedyWalkStep_spec Z W m hS0U hv0S0 hcard0 j).1 hj_act
      dsimp only [epair, wts, verts]
      rw [Sym2.map_mk, edgeWeight_mk W hab, hwt_eq]
      rfl
  have hle1 := mul_greedyGoodCount_le_sum_weights (Z := Z) hW hz m hS0U hv0S0 hcard0
  have hle2 := graphWeight_le_maxSpanningTreeWeight_of_isAcyclic hconn hA_le_G hA_acyc hwG_nn
  rw [hwt_A] at hle2
  exact hle1.trans hle2

end GreedyWalk

/-! ### 2. Edge Sample Space and Coordinate Locality -/

section CoordinateLocality

/-- Per-edge sample type `EdgeIdx n → Bool × ℝ` pairing Bernoulli edge state and weight. -/
abbrev EdgeSample (n : ℕ) : Type := EdgeIdx n → Bool × ℝ

/-- Product measure on `EdgeSample n` with i.i.d. `Bernoulli(p) ⊗ μW` edge coordinates. -/
@[expose] noncomputable def edgeProdMeasure (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    Measure (EdgeSample n) :=
  Measure.pi fun _ : EdgeIdx n ↦ (bernoulliBoolMeasure p).prod μW

/-- Definitional unfolding of `edgeProdMeasure`. -/
theorem edgeProdMeasure_def (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    edgeProdMeasure n p μW = Measure.pi fun _ : EdgeIdx n ↦ (bernoulliBoolMeasure p).prod μW :=
  rfl

/-- `edgeProdMeasure n p μW` is a probability measure whenever `μW` is. -/
instance instIsProbabilityMeasureEdgeProdMeasure (n : ℕ) (p : ℝ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] : IsProbabilityMeasure (edgeProdMeasure n p μW) := by
  dsimp [edgeProdMeasure]
  infer_instance

/-- Edges incident to `v` with the other endpoint in `U \ S`. -/
noncomputable def starEdges {n : ℕ} (U S : Finset (Fin n)) (v : Fin n) :
    Finset (EdgeIdx n) := by
  classical
  exact Finset.univ.filter fun e : EdgeIdx n ↦
    ∃ u ∈ U \ S, ∃ huv : v ≠ u, e = mkEdge huv

/-- Edges whose endpoints both lie in `U \ (S \ {v})`. -/
noncomputable def freeEdges {n : ℕ} (U S : Finset (Fin n)) (v : Fin n) :
    Finset (EdgeIdx n) := by
  classical
  exact Finset.univ.filter fun e : EdgeIdx n ↦
    ∀ x ∈ e.1, x ∈ U \ (S \ {v})

private lemma starEdges_subset_freeEdges {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    (hSU : S ⊆ U) (hvS : v ∈ S) :
    starEdges U S v ⊆ freeEdges U S v := by
  classical
  intro e he
  simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨u, hu, huv, rfl⟩ := he
  simp only [freeEdges, Finset.mem_filter, Finset.mem_univ, true_and, mkEdge, Sym2.mem_iff]
  rintro x (rfl | rfl)
  · exact Finset.mem_sdiff.mpr ⟨hSU hvS, by simp⟩
  · obtain ⟨huU, huS⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨huU, fun h ↦ huS (Finset.mem_sdiff.mp h).1⟩

private lemma freeEdges_insert_subset {n : ℕ} {U S : Finset (Fin n)} {v u : Fin n}
    (hu : u ∈ U \ S) :
    freeEdges U (insert u S) u ⊆ freeEdges U S v := by
  classical
  intro e he
  simp only [freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  intro x hx
  have hx' := he x hx
  have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
  rw [insert_sdiff_singleton_eq huS] at hx'
  obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hx'
  exact Finset.mem_sdiff.mpr ⟨hxU, fun h ↦ hxS (Finset.mem_sdiff.mp h).1⟩

/-- The star edges from `v` into `U \ S` are disjoint from all edges inside `(U \ S) ∪ {u}`. -/
theorem disjoint_starEdges_freeEdges_insert {n : ℕ} {U S : Finset (Fin n)} {v u : Fin n}
    (hvS : v ∈ S) (hu : u ∈ U \ S) :
    Disjoint (starEdges U S v) (freeEdges U (insert u S) u) := by
  classical
  rw [Finset.disjoint_left]
  intro e he_star he_free
  simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_star
  obtain ⟨w, _, hvw, rfl⟩ := he_star
  simp only [freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_free
  have hv_mem := he_free v (Sym2.mem_mk_left v w)
  have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
  rw [insert_sdiff_singleton_eq huS] at hv_mem
  exact (Finset.mem_sdiff.mp hv_mem).2 hvS

/-- Extension of a subconfiguration `E → Bool × ℝ` to a full `EdgeSample n` by `(false, 0)`. -/
def extendSub {n : ℕ} (E : Finset (EdgeIdx n)) (y : E → Bool × ℝ) : EdgeSample n :=
  fun e ↦ if h : e ∈ E then y (⟨e, h⟩ : E) else (false, 0)

/-- Measurability of `extendSub E`. -/
theorem measurable_extendSub {n : ℕ} (E : Finset (EdgeIdx n)) :
    Measurable (extendSub E) := by
  rw [measurable_pi_iff]
  intro e
  dsimp [extendSub]
  split_ifs with he
  · exact measurable_pi_apply (⟨e, he⟩ : E)
  · exact measurable_const

/-- Any function determined on `E` satisfies `F (extendSub E (zw |_ E)) = F zw`. -/
theorem extendSub_restrict_eq_of_local {n : ℕ} {α : Type*} (E : Finset (EdgeIdx n))
    (F : EdgeSample n → α)
    (hloc : ∀ zw₁ zw₂ : EdgeSample n, (∀ e ∈ E, zw₁ e = zw₂ e) → F zw₁ = F zw₂)
    (zw : EdgeSample n) :
    F (extendSub E fun e : E ↦ zw e.1) = F zw := by
  refine hloc _ _ fun e he ↦ ?_
  dsimp [extendSub]
  exact dite_eq_left he

/-- One greedy step depends only on the edge coordinates in `starEdges U S v`. -/
theorem greedyStep_congr_on_starEdges {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    (hvS : v ∈ S) {zw₁ zw₂ : EdgeSample n}
    (heq : ∀ e ∈ starEdges U S v, zw₁ e = zw₂ e) :
    greedyStepVertex U S v (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) =
      greedyStepVertex U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) ∧
    greedyStepActive U S v (fun e ↦ (zw₁ e).1) =
      greedyStepActive U S v (fun e ↦ (zw₂ e).1) ∧
    greedyStepWeight U S v (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) =
      greedyStepWeight U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) := by
  classical
  have hstar : ∀ u ∈ U \ S, ∀ huv : v ≠ u, zw₁ (mkEdge huv) = zw₂ (mkEdge huv) := by
    intro u hu huv
    refine heq _ ?_
    simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hu, huv, rfl⟩
  have hcand_eq : openCandidates U S v (fun e ↦ (zw₁ e).1) =
      openCandidates U S v (fun e ↦ (zw₂ e).1) := by
    ext u
    simp only [openCandidates, Finset.mem_filter]
    refine and_congr_right fun hu ↦ exists_congr fun huv ↦ ?_
    rw [congrArg Prod.fst (hstar u hu huv)]
  have hwt_eq : ∀ u ∈ U \ S,
      edgeWeight (fun e ↦ (zw₁ e).2) s(v, u) =
        edgeWeight (fun e ↦ (zw₂ e).2) s(v, u) := by
    intro u hu
    have huv : v ≠ u := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hvS)
    rw [edgeWeight_mk _ huv, edgeWeight_mk _ huv]
    exact congrArg Prod.snd (hstar u hu huv)
  have hvert_eq : greedyStepVertex U S v (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) =
      greedyStepVertex U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) := by
    dsimp [greedyStepVertex]
    simp only [hcand_eq]
    split_ifs with hcand
    · congr 1
      ext u
      simp only [Finset.mem_filter]
      refine and_congr_right fun hu ↦ ?_
      have hu' : u ∈ U \ S := (Finset.mem_filter.mp hu).1
      rw [hwt_eq u hu']
      have himg : (openCandidates U S v (fun e ↦ (zw₂ e).1)).image
          (fun x ↦ edgeWeight (fun e ↦ (zw₁ e).2) s(v, x)) =
        (openCandidates U S v (fun e ↦ (zw₂ e).1)).image
          (fun x ↦ edgeWeight (fun e ↦ (zw₂ e).2) s(v, x)) := by
        refine Finset.image_congr fun x hx ↦ hwt_eq x (Finset.mem_filter.mp hx).1
      simp only [himg]
    · rfl
    · rfl
  have hact_eq : greedyStepActive U S v (fun e ↦ (zw₁ e).1) =
      greedyStepActive U S v (fun e ↦ (zw₂ e).1) := by
    dsimp [greedyStepActive]
    rw [hcand_eq]
  refine ⟨hvert_eq, hact_eq, ?_⟩
  dsimp [greedyStepWeight]
  rw [hact_eq, hvert_eq]
  split_ifs with hact
  · have hcand : (openCandidates U S v (fun e ↦ (zw₂ e).1)).Nonempty := by
      dsimp [greedyStepActive] at hact
      exact of_decide_eq_true hact
    have hmem : greedyStepVertex U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) ∈
        openCandidates U S v (fun e ↦ (zw₂ e).1) := by
      dsimp [greedyStepVertex]
      rw [dite_eq_left hcand]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (maxCand_nonempty hcand v _))).1
    exact hwt_eq _ (Finset.mem_filter.mp hmem).1
  · rfl

/-- `greedyGoodCount` starting at `(S, v)` depends only on edges in `freeEdges U S v`. -/
theorem greedyGoodCount_congr_on_freeEdges {n : ℕ} {U : Finset (Fin n)} (z : ℝ) :
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      ∀ {zw₁ zw₂ : EdgeSample n},
        (∀ e ∈ freeEdges U S v, zw₁ e = zw₂ e) →
        greedyGoodCount U (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) z m S v =
          greedyGoodCount U (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) z m S v
  | 0, _, _, _, _, _, _, _, _ => rfl
  | m + 1, S, v, hSU, hvS, hcard, zw₁, zw₂, heq => by
    have hstar_sub := starEdges_subset_freeEdges hSU hvS
    obtain ⟨hvert, hact, hwt⟩ :=
      greedyStep_congr_on_starEdges hvS fun e he ↦ heq e (hstar_sub he)
    let u := greedyStepVertex U S v (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2)
    obtain ⟨hu_rem, hSU', huS', hcard'⟩ :=
      greedyStep_next_state (v := v) (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) hSU hcard
    have htail := greedyGoodCount_congr_on_freeEdges z m hSU' huS' hcard'
      (zw₁ := zw₁) (zw₂ := zw₂)
      fun e he ↦ heq e (freeEdges_insert_subset hu_rem he)
    dsimp [greedyGoodCount]
    change (if greedyStepActive U S v (fun e ↦ (zw₁ e).1) = true ∧
          z ≤ greedyStepWeight U S v (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) then 1 else 0) +
        greedyGoodCount U (fun e ↦ (zw₁ e).1) (fun e ↦ (zw₁ e).2) z m (insert u S) u =
      (if greedyStepActive U S v (fun e ↦ (zw₂ e).1) = true ∧
          z ≤ greedyStepWeight U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) then 1 else 0) +
        greedyGoodCount U (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2) z m
          (insert (greedyStepVertex U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2)) S)
          (greedyStepVertex U S v (fun e ↦ (zw₂ e).1) (fun e ↦ (zw₂ e).2))
    rw [hact, hwt, ← hvert, htail]

end CoordinateLocality

end Papers.arxiv_2608_08529

end
