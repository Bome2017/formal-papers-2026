module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Basic
public import Papers.arxiv_2609_31549.Positions

/-!
# Stage 1 Greedy Switch Algorithm, Termination, and Switch-Interval Structure

This module formalizes Stage 1 of the shift-chain coloring algorithm (`edgesAfterWall`,
`greedyWall`, `greedyStepCount`, `greedyEdge`, `greedySwitches`, `greedyColoring`) uniformly
for `r`-shift-chains (`2 ≤ r`) on `Fin n`, proves monotonicity, termination in at most `n - 1`
steps, and interiority of all greedy switches, and establishes the index-interval and
consecutive-pair characterizations of `edgeSwitches (greedyColoring hr hH) f`.

## Main declarations

- **Stage 1 greedy wall recursion and termination**:
  - `Papers.arxiv_2609_31549.edgesAfterWall`: hyperedges of `H` strictly right of wall `x`.
  - `Papers.arxiv_2609_31549.greedyWall`, `Papers.arxiv_2609_31549.greedyStepCount`,
    `Papers.arxiv_2609_31549.greedyEdge`: greedy wall sequence `x_0, x_1, …`, termination count
    `s ≤ n - 1`, and active minimal edge `e(i) > x_i`.
  - `Papers.arxiv_2609_31549.greedyWall_lt_greedyWall`,
    `Papers.arxiv_2609_31549.greedyWall_le_greedyWall`,
    `Papers.arxiv_2609_31549.greedyWall_mono`,
    `Papers.arxiv_2609_31549.isInterior_greedyWall`: monotonicity, order-embedding, and
    interiority properties of `greedyWall`.
- **Stage 1 switch finset, greedy coloring, and interval/pair characterizations**:
  - `Papers.arxiv_2609_31549.greedySwitches`, `Papers.arxiv_2609_31549.greedyColoring`,
    `Papers.arxiv_2609_31549.switchesOfColoring_greedyColoring`: initial switch set `X` and
    reconstructed greedy coloring `c_0 = c_X`.
  - `Papers.arxiv_2609_31549.exists_icc_edgeSwitches_greedyColoring`,
    `Papers.arxiv_2609_31549.existsUnique_pair_of_switchCount_greedy_eq_two`: index-interval
    and unique consecutive-pair characterizations of switches inside an edge `f`.

## Source correspondence

Coverage of `main.tex`:
- Stage 1 greedy switch construction:
  `Papers.arxiv_2609_31549.edgesAfterWall`, `Papers.arxiv_2609_31549.greedyWall`,
  `Papers.arxiv_2609_31549.greedyStepCount`, `Papers.arxiv_2609_31549.greedyStepCount_le`,
  `Papers.arxiv_2609_31549.edgesAfterWall_greedyStepCount_eq_empty`,
  `Papers.arxiv_2609_31549.edgesAfterWall_greedyWall_nonempty_iff`,
  `Papers.arxiv_2609_31549.greedyEdge`, `Papers.arxiv_2609_31549.greedyWall_succ_eq`,
  `Papers.arxiv_2609_31549.greedyWall_lt_greedyWall`,
  `Papers.arxiv_2609_31549.isInterior_greedyWall`,
  `Papers.arxiv_2609_31549.greedySwitches`, `Papers.arxiv_2609_31549.greedyColoring`,
  `Papers.arxiv_2609_31549.switchesOfColoring_greedyColoring`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_31549

open TauCeti (UniformHypergraph)

/-! ### Stage 1 greedy wall recursion, termination, and switch set -/

section GreedySequence

variable {r n : ℕ}

/-- The finset `{e ∈ H.edges | x < e}` of hyperedges of `H` lying strictly right of `x : Wall n`.
-/
@[expose]
def edgesAfterWall (H : UniformHypergraph r (Fin n)) (x : Wall n) : Finset (Finset (Fin n)) :=
  H.edges.filter (WallLtEdge x ·)

lemma edgesAfterWall_def (H : UniformHypergraph r (Fin n)) (x : Wall n) :
    edgesAfterWall H x = H.edges.filter (WallLtEdge x ·) := rfl

@[simp, grind =]
theorem mem_edgesAfterWall_iff {H : UniformHypergraph r (Fin n)} {x : Wall n}
    {e : Finset (Fin n)} :
    e ∈ edgesAfterWall H x ↔ e ∈ H.edges ∧ WallLtEdge x e := Finset.mem_filter

/-- Every hyperedge in `edgesAfterWall H x` belongs to `H.edges`. -/
theorem edgesAfterWall_subset_edges (H : UniformHypergraph r (Fin n)) (x : Wall n) :
    edgesAfterWall H x ⊆ H.edges := Finset.filter_subset _ _

/-- `edgesAfterWall H` is antitone in the wall: moving a wall right shrinks the candidate set. -/
theorem edgesAfterWall_anti {H : UniformHypergraph r (Fin n)} {x y : Wall n} (hxy : x ≤ y) :
    edgesAfterWall H y ⊆ edgesAfterWall H x := fun _ he ↦ by
  obtain ⟨heH, hne, hall⟩ := mem_edgesAfterWall_iff.mp he
  exact mem_edgesAfterWall_iff.mpr ⟨heH, hne, fun v hv ↦ (hall v hv).of_le_left hxy⟩

/-- No hyperedge lies strictly to the right of the top boundary wall `⊤`. -/
@[simp]
theorem edgesAfterWall_top (H : UniformHypergraph r (Fin n)) : edgesAfterWall H ⊤ = ∅ := by
  rw [edgesAfterWall_def, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨⟨v, hv⟩, hall⟩ ↦ not_wallLtVertex.mpr (vertexLtWall_top v) (hall v hv)

/-- For `1 ≤ r`, every edge of `H` lies strictly to the right of the bottom boundary wall `⊥`. -/
theorem edgesAfterWall_bot_of_one_le (H : UniformHypergraph r (Fin n)) (hr : 1 ≤ r) :
    edgesAfterWall H ⊥ = H.edges := by
  rw [edgesAfterWall_def, Finset.filter_true_of_mem]
  exact fun e he ↦ ⟨Finset.card_pos.mp (H.edge_card e he ▸ hr), fun v _ ↦ wallLtVertex_bot v⟩

/-- Inductive `ℕ`-indexed greedy wall sequence of Stage 1 for an `r`-shift-chain `H` (`2 ≤ r`):
starts at `x_0 = ⊥`, advances `x_{i + 1} = e_{r - 1}⁻` where `e` is the `<_E`-minimal edge of `H`
satisfying `x_i < e` whenever such an edge exists, and remains stationary after termination. -/
@[expose]
noncomputable def greedyWall {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : ℕ → Wall n
  | 0 => ⊥
  | i + 1 =>
    if hne : (edgesAfterWall H (greedyWall hr hH i)).Nonempty then
      let e := hH.minEdge (edgesAfterWall H (greedyWall hr hH i))
        (edgesAfterWall_subset_edges H _) hne
      wallBefore
        (e.orderEmbOfFin (H.edge_card e (hH.minEdge_mem_edges _ _ hne)) ⟨r - 1, by omega⟩)
    else greedyWall hr hH i

/-- The greedy wall sequence starts at the left boundary wall `⊥`. -/
@[simp]
theorem greedyWall_zero {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : greedyWall hr hH 0 = ⊥ := rfl

lemma greedyWall_succ_def {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) (i : ℕ) :
    greedyWall hr hH (i + 1) =
      if hne : (edgesAfterWall H (greedyWall hr hH i)).Nonempty then
        let e := hH.minEdge (edgesAfterWall H (greedyWall hr hH i))
          (edgesAfterWall_subset_edges H _) hne
        wallBefore
          (e.orderEmbOfFin (H.edge_card e (hH.minEdge_mem_edges _ _ hne)) ⟨r - 1, by omega⟩)
      else greedyWall hr hH i := rfl

/-- Whenever `edgesAfterWall H (greedyWall hr hH i)` is nonempty, `greedyWall` advances
strictly at step `i`. -/
theorem greedyWall_lt_succ_of_nonempty {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ}
    (hne : (edgesAfterWall H (greedyWall hr hH i)).Nonempty) :
    greedyWall hr hH i < greedyWall hr hH (i + 1) := by
  let x := greedyWall hr hH i
  let e := hH.minEdge (edgesAfterWall H x) (edgesAfterWall_subset_edges H x) hne
  have he_mem : e ∈ edgesAfterWall H x := hH.minEdge_mem _ _ hne
  have he_card : #e = r := H.edge_card e (mem_edgesAfterWall_iff.mp he_mem).1
  have hx_le : x ≤ wallBefore (e.orderEmbOfFin he_card ⟨0, by omega⟩) :=
    wallLtVertex_iff_le_wallBefore.mp
      ((wallLtEdge_iff_orderEmbOfFin he_card (by omega)).mp (mem_edgesAfterWall_iff.mp he_mem).2)
  have h0_lt_last :
      e.orderEmbOfFin he_card ⟨0, by omega⟩ < e.orderEmbOfFin he_card ⟨r - 1, by omega⟩ :=
    (e.orderEmbOfFin he_card).strictMono (Fin.mk_lt_mk.mpr (by omega))
  rw [greedyWall_succ_def, dite_eq_left hne]
  exact hx_le.trans_lt (wallBefore_lt_wallBefore.mpr h0_lt_last)

/-- Whenever `edgesAfterWall H (greedyWall hr hH i)` is nonempty, `greedyWall hr hH (i + 1)` is an
interior wall. -/
theorem isInterior_greedyWall_succ_of_nonempty {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ}
    (hne : (edgesAfterWall H (greedyWall hr hH i)).Nonempty) :
    (greedyWall hr hH (i + 1)).IsInterior := by
  refine (Wall.isInterior_def _).mpr
    ⟨bot_le.trans_lt (greedyWall_lt_succ_of_nonempty hr hH hne), ?_⟩
  rw [greedyWall_succ_def, dite_eq_left hne]; exact wallBefore_lt_top _

/-- Once `edgesAfterWall H (greedyWall hr hH i)` is empty, the greedy wall stays fixed at `i + 1`.
-/
theorem greedyWall_succ_of_eq_empty {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ}
    (hemp : edgesAfterWall H (greedyWall hr hH i) = ∅) :
    greedyWall hr hH (i + 1) = greedyWall hr hH i := by
  rw [greedyWall_succ_def, dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hemp)]

/-- `greedyWall hr hH` is monotone across all `ℕ`. -/
theorem greedyWall_mono {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : Monotone (greedyWall hr hH) :=
  monotone_nat_of_le_succ fun i ↦ by
    by_cases hne : (edgesAfterWall H (greedyWall hr hH i)).Nonempty
    · exact (greedyWall_lt_succ_of_nonempty hr hH hne).le
    · rw [greedyWall_succ_def, dite_eq_right hne]

private lemma index_le_val_greedyWall_of_forall_nonempty {H : UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) (hH : UniformChain.IsShiftChain H) :
    ∀ k : ℕ, (∀ j < k, (edgesAfterWall H (greedyWall hr hH j)).Nonempty) →
      k ≤ (greedyWall hr hH k).val.val
  | 0, _ => Nat.zero_le _
  | k + 1, hall => by
    have ih := index_le_val_greedyWall_of_forall_nonempty hr hH k fun j hj ↦ hall j (by omega)
    have hlt : (greedyWall hr hH k).val.val < (greedyWall hr hH (k + 1)).val.val :=
      Wall.lt_iff_val_val.mp (greedyWall_lt_succ_of_nonempty hr hH (hall k (Nat.lt_succ_self k)))
    omega

private lemma edgesAfterWall_greedyWall_sub_one_eq_empty {H : UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) (hH : UniformChain.IsShiftChain H) :
    edgesAfterWall H (greedyWall hr hH (n - 1)) = ∅ := by
  by_contra hne_emp
  have hne := Finset.nonempty_iff_ne_empty.mpr hne_emp
  have hall : ∀ j < (n - 1) + 1, (edgesAfterWall H (greedyWall hr hH j)).Nonempty := fun j hj ↦
    hne.mono (edgesAfterWall_anti (greedyWall_mono hr hH (by omega)))
  have hge := index_le_val_greedyWall_of_forall_nonempty hr hH ((n - 1) + 1) hall
  have hlt := (Wall.isInterior_iff_val.mp (isInterior_greedyWall_succ_of_nonempty hr hH hne)).2
  omega

/-- Existence of an index `i ≤ n - 1` at which `edgesAfterWall H (greedyWall hr hH i)` is empty.
-/
theorem exists_edgesAfterWall_greedyWall_eq_empty {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : ∃ i, edgesAfterWall H (greedyWall hr hH i) = ∅ :=
  ⟨n - 1, edgesAfterWall_greedyWall_sub_one_eq_empty hr hH⟩

/-- The termination step count `s` of Stage 1: least `i : ℕ` for which no hyperedge of `H`
lies strictly to the right of `greedyWall hr hH i`. -/
@[expose]
noncomputable def greedyStepCount {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : ℕ :=
  Nat.find (exists_edgesAfterWall_greedyWall_eq_empty hr hH)

lemma greedyStepCount_def {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) :
    greedyStepCount hr hH = Nat.find (exists_edgesAfterWall_greedyWall_eq_empty hr hH) := rfl

/-- Stage 1 terminates in at most `n - 1` steps for every `n : ℕ`. -/
theorem greedyStepCount_le {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : greedyStepCount hr hH ≤ n - 1 :=
  Nat.find_min' (exists_edgesAfterWall_greedyWall_eq_empty hr hH)
    (edgesAfterWall_greedyWall_sub_one_eq_empty hr hH)

/-- At `greedyStepCount hr hH`, no hyperedge of `H` lies strictly to the right of `greedyWall`. -/
theorem edgesAfterWall_greedyStepCount_eq_empty {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) :
    edgesAfterWall H (greedyWall hr hH (greedyStepCount hr hH)) = ∅ :=
  Nat.find_spec (exists_edgesAfterWall_greedyWall_eq_empty hr hH)

/-- `edgesAfterWall H (greedyWall hr hH i)` is empty if and only if `greedyStepCount hr hH ≤ i`.
-/
theorem edgesAfterWall_greedyWall_eq_empty_iff {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} :
    edgesAfterWall H (greedyWall hr hH i) = ∅ ↔ greedyStepCount hr hH ≤ i := by
  refine ⟨Nat.find_min' (exists_edgesAfterWall_greedyWall_eq_empty hr hH), fun hle ↦ ?_⟩
  rw [← Finset.subset_empty, ← edgesAfterWall_greedyStepCount_eq_empty hr hH]
  exact edgesAfterWall_anti (greedyWall_mono hr hH hle)

/-- `edgesAfterWall H (greedyWall hr hH i)` is nonempty if and only if
`i < greedyStepCount hr hH`. -/
theorem edgesAfterWall_greedyWall_nonempty_iff {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} :
    (edgesAfterWall H (greedyWall hr hH i)).Nonempty ↔ i < greedyStepCount hr hH := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, edgesAfterWall_greedyWall_eq_empty_iff, Nat.not_le]

/-- After `greedyStepCount hr hH`, the greedy wall sequence remains constant. -/
theorem greedyWall_eq_of_greedyStepCount_le {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : greedyStepCount hr hH ≤ i) :
    greedyWall hr hH i = greedyWall hr hH (greedyStepCount hr hH) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, greedyWall_succ_of_eq_empty hr hH
      ((edgesAfterWall_greedyWall_eq_empty_iff hr hH).mpr (Nat.le_add_right _ _)),
      ih (Nat.le_add_right _ _)]

/-- The `<_E`-minimal hyperedge `e(i) ∈ H.edges` with `greedyWall hr hH i < e(i)` selected at
active greedy step `i < greedyStepCount hr hH`. -/
@[expose]
noncomputable def greedyEdge {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    Finset (Fin n) :=
  hH.minEdge (edgesAfterWall H (greedyWall hr hH i)) (edgesAfterWall_subset_edges H _)
    ((edgesAfterWall_greedyWall_nonempty_iff hr hH).mpr hi)

lemma greedyEdge_def {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    greedyEdge hr hH hi =
      hH.minEdge (edgesAfterWall H (greedyWall hr hH i)) (edgesAfterWall_subset_edges H _)
        ((edgesAfterWall_greedyWall_nonempty_iff hr hH).mpr hi) := rfl

/-- `greedyEdge hr hH hi` belongs to `edgesAfterWall H (greedyWall hr hH i)`. -/
theorem greedyEdge_mem_edgesAfterWall {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    greedyEdge hr hH hi ∈ edgesAfterWall H (greedyWall hr hH i) := hH.minEdge_mem _ _ _

/-- `greedyEdge hr hH hi` belongs to `H.edges`. -/
theorem greedyEdge_mem_edges {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    greedyEdge hr hH hi ∈ H.edges := hH.minEdge_mem_edges _ _ _

@[simp]
theorem card_greedyEdge {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    #(greedyEdge hr hH hi) = r := H.edge_card _ (greedyEdge_mem_edges hr hH hi)

/-- `greedyEdge hr hH hi` lies strictly to the right of `greedyWall hr hH i`. -/
theorem wallLtEdge_greedyEdge {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    WallLtEdge (greedyWall hr hH i) (greedyEdge hr hH hi) :=
  (mem_edgesAfterWall_iff.mp (greedyEdge_mem_edgesAfterWall hr hH hi)).2

/-- Minimality of `greedyEdge hr hH hi`: every hyperedge `f ∈ H.edges` with
`WallLtEdge (greedyWall hr hH i) f` satisfies `EdgeLe (greedyEdge hr hH hi) f`. -/
theorem greedyEdge_le {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH)
    {f : Finset (Fin n)} (hxf : WallLtEdge (greedyWall hr hH i) f) (hf : f ∈ H.edges) :
    UniformChain.EdgeLe (greedyEdge hr hH hi) f
      (H.edge_card _ (greedyEdge_mem_edges hr hH hi)) (H.edge_card f hf) :=
  hH.minEdge_le _ _ _ (mem_edgesAfterWall_iff.mpr ⟨hf, hxf⟩)

/-- Explicit step equation of Stage 1 for `i < greedyStepCount hr hH`: `x_{i + 1}` is the wall
immediately before the last vertex of `greedyEdge hr hH hi`. -/
theorem greedyWall_succ_eq {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi : i < greedyStepCount hr hH) :
    greedyWall hr hH (i + 1) =
      wallBefore ((greedyEdge hr hH hi).orderEmbOfFin
        (H.edge_card _ (greedyEdge_mem_edges hr hH hi)) ⟨r - 1, by omega⟩) := by
  rw [greedyWall_succ_def, dite_eq_left ((edgesAfterWall_greedyWall_nonempty_iff hr hH).mpr hi)]
  rfl

/-- Strict monotonicity of `greedyWall hr hH` on `[0, greedyStepCount hr hH]`. -/
theorem greedyWall_lt_greedyWall {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i j : ℕ} (hij : i < j)
    (hjs : j ≤ greedyStepCount hr hH) :
    greedyWall hr hH i < greedyWall hr hH j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact greedyWall_lt_succ_of_nonempty hr hH
      ((edgesAfterWall_greedyWall_nonempty_iff hr hH).mpr (by omega))
  | succ d ih =>
    have hstep : greedyWall hr hH (i + d + 1) < greedyWall hr hH (i + (d + 1) + 1) := by
      rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
      exact greedyWall_lt_succ_of_nonempty hr hH
        ((edgesAfterWall_greedyWall_nonempty_iff hr hH).mpr (by omega))
    exact (ih (by omega) (by omega)).trans hstep

/-- Monotonicity of `greedyWall hr hH` on `[0, greedyStepCount hr hH]`. -/
theorem greedyWall_le_greedyWall {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i j : ℕ} (hij : i ≤ j)
    (hjs : j ≤ greedyStepCount hr hH) :
    greedyWall hr hH i ≤ greedyWall hr hH j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (greedyWall_lt_greedyWall hr hH hlt hjs).le

/-- Strict order-embedding characterization of `greedyWall hr hH` for `j ≤ greedyStepCount hr hH`.
-/
theorem greedyWall_lt_iff {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i j : ℕ} (hjs : j ≤ greedyStepCount hr hH) :
    greedyWall hr hH i < greedyWall hr hH j ↔ i < j :=
  ⟨fun hlt ↦ Nat.lt_of_not_ge fun hle ↦ not_le_of_gt hlt (greedyWall_mono hr hH hle),
    fun hij ↦ greedyWall_lt_greedyWall hr hH hij hjs⟩

/-- Non-strict order-embedding characterization of `greedyWall hr hH` for
`i ≤ greedyStepCount hr hH`. -/
theorem greedyWall_le_iff {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i j : ℕ} (his : i ≤ greedyStepCount hr hH) :
    greedyWall hr hH i ≤ greedyWall hr hH j ↔ i ≤ j := by
  rw [← not_lt, greedyWall_lt_iff hr hH his, Nat.not_lt]

/-- Injectivity characterization of `greedyWall hr hH` on `[0, greedyStepCount hr hH]`. -/
theorem greedyWall_eq_iff {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i j : ℕ} (his : i ≤ greedyStepCount hr hH)
    (hjs : j ≤ greedyStepCount hr hH) :
    greedyWall hr hH i = greedyWall hr hH j ↔ i = j :=
  ⟨fun heq ↦ le_antisymm ((greedyWall_le_iff hr hH his).mp heq.le)
    ((greedyWall_le_iff hr hH hjs).mp heq.ge), fun h ↦ h ▸ rfl⟩

/-- Every greedy wall `greedyWall hr hH i` with `1 ≤ i ≤ greedyStepCount hr hH` is an interior
wall (`⊥ < x_i < ⊤`). -/
theorem isInterior_greedyWall {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi1 : 1 ≤ i)
    (his : i ≤ greedyStepCount hr hH) :
    (greedyWall hr hH i).IsInterior := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
  rw [Nat.add_comm 1 k]
  exact isInterior_greedyWall_succ_of_nonempty hr hH
    ((edgesAfterWall_greedyWall_nonempty_iff hr hH).mpr (by omega))

/-- Any greedy wall contained in an edge must have positive index `1 ≤ i` (since `x_0 = ⊥`). -/
theorem one_le_of_edgeContainsWall_greedyWall {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)} {i : ℕ}
    (h : EdgeContainsWall f (greedyWall hr hH i)) : 1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [greedyWall_zero] at h; exact (Wall.not_isInterior_bot n h.isInterior).elim
  · exact hi

/-- The Stage 1 greedy switch finset `X = {x_1, …, x_s}`, defined as the image of
`Finset.Icc 1 (greedyStepCount hr hH)` under `greedyWall hr hH`. -/
@[expose]
noncomputable def greedySwitches {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : Finset (Wall n) :=
  (Finset.Icc 1 (greedyStepCount hr hH)).image (greedyWall hr hH)

/-- The Stage 1 initial greedy two-coloring `c_0 = coloringOfSwitches (greedySwitches hr hH)`. -/
@[expose]
noncomputable def greedyColoring {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : Fin n → Bool :=
  coloringOfSwitches (greedySwitches hr hH)

lemma greedySwitches_def {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) :
    greedySwitches hr hH = (Finset.Icc 1 (greedyStepCount hr hH)).image (greedyWall hr hH) := rfl

lemma greedyColoring_def {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) :
    greedyColoring hr hH = coloringOfSwitches (greedySwitches hr hH) := rfl

@[simp, grind =]
theorem mem_greedySwitches_iff {H : UniformHypergraph r (Fin n)} {hr : 2 ≤ r}
    {hH : UniformChain.IsShiftChain H} {x : Wall n} :
    x ∈ greedySwitches hr hH ↔
      ∃ i, (1 ≤ i ∧ i ≤ greedyStepCount hr hH) ∧ greedyWall hr hH i = x := by
  simp [greedySwitches_def]

/-- For `1 ≤ i ≤ greedyStepCount hr hH`, `greedyWall hr hH i` belongs to `greedySwitches hr hH`.
-/
theorem greedyWall_mem_greedySwitches {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {i : ℕ} (hi1 : 1 ≤ i)
    (his : i ≤ greedyStepCount hr hH) :
    greedyWall hr hH i ∈ greedySwitches hr hH :=
  mem_greedySwitches_iff.mpr ⟨i, ⟨hi1, his⟩, rfl⟩

/-- Every wall in `greedySwitches hr hH` is an interior wall. -/
theorem isInterior_of_mem_greedySwitches {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) {x : Wall n} (hx : x ∈ greedySwitches hr hH) :
    x.IsInterior := by
  obtain ⟨i, ⟨hi1, his⟩, rfl⟩ := mem_greedySwitches_iff.mp hx
  exact isInterior_greedyWall hr hH hi1 his

private lemma injOn_greedyWall_icc {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) :
    Set.InjOn (greedyWall hr hH) (Finset.Icc 1 (greedyStepCount hr hH) : Set ℕ) :=
  fun _ hi _ hj heq ↦
    (greedyWall_eq_iff hr hH (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2).mp heq

/-- `greedySwitches hr hH` has cardinality equal to `greedyStepCount hr hH`. -/
@[simp]
theorem card_greedySwitches {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) : #(greedySwitches hr hH) = greedyStepCount hr hH := by
  rw [greedySwitches_def, Finset.card_image_of_injOn (injOn_greedyWall_icc hr hH), Nat.card_Icc]
  omega

/-- Because every wall of `greedySwitches hr hH` is interior, the switches of
`greedyColoring hr hH` are precisely `greedySwitches hr hH`. -/
@[simp]
theorem switchesOfColoring_greedyColoring {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) :
    switchesOfColoring (greedyColoring hr hH) = greedySwitches hr hH := by
  rw [greedyColoring_def]
  exact switchesOfColoring_coloringOfSwitches_of_isInterior fun _ hx ↦
    isInterior_of_mem_greedySwitches hr hH hx

/-- `edgeSwitches (greedyColoring hr hH) f` is the image under `greedyWall hr hH` of those indices
in `Finset.Icc 1 (greedyStepCount hr hH)` whose greedy wall is contained in `f`. -/
theorem edgeSwitches_greedyColoring_eq_image_filter {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) (f : Finset (Fin n)) :
    edgeSwitches (greedyColoring hr hH) f =
      ((Finset.Icc 1 (greedyStepCount hr hH)).filter
        fun i ↦ EdgeContainsWall f (greedyWall hr hH i)).image (greedyWall hr hH) := by
  rw [greedyColoring_def, edgeSwitches_coloringOfSwitches, greedySwitches_def,
    Finset.filter_image]

/-- **Index-interval characterization of `edgeSwitches (greedyColoring hr hH) f`.** For any finset
`f : Finset (Fin n)`, there exist `a b : ℕ` with `1 ≤ a` and `b ≤ greedyStepCount hr hH` such that
the set of indices in `Finset.Icc 1 (greedyStepCount hr hH)` whose greedy wall lies in `f` equals
`Finset.Icc a b`, `edgeSwitches (greedyColoring hr hH) f` is `(Finset.Icc a b).image` of
`greedyWall hr hH`, and `switchCount (greedyColoring hr hH) f = b + 1 - a`. -/
theorem exists_icc_edgeSwitches_greedyColoring {H : UniformHypergraph r (Fin n)} (hr : 2 ≤ r)
    (hH : UniformChain.IsShiftChain H) (f : Finset (Fin n)) :
    ∃ a b : ℕ, 1 ≤ a ∧ b ≤ greedyStepCount hr hH ∧
      (Finset.Icc 1 (greedyStepCount hr hH)).filter
        (fun i ↦ EdgeContainsWall f (greedyWall hr hH i)) = Finset.Icc a b ∧
      edgeSwitches (greedyColoring hr hH) f = (Finset.Icc a b).image (greedyWall hr hH) ∧
      switchCount (greedyColoring hr hH) f = b + 1 - a := by
  let J := (Finset.Icc 1 (greedyStepCount hr hH)).filter
    fun i ↦ EdgeContainsWall f (greedyWall hr hH i)
  by_cases hJ : J.Nonempty
  · let a := J.min' hJ; let b := J.max' hJ
    have haJ : a ∈ J := J.min'_mem hJ; have hbJ : b ∈ J := J.max'_mem hJ
    have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp haJ).1
    have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hbJ).1
    have hJ_eq : J = Finset.Icc a b := by
      ext j; simp only [J, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun hj ↦ ⟨J.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj.1, hj.2⟩),
          J.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj.1, hj.2⟩)⟩,
        fun ⟨haj, hjb⟩ ↦ ⟨⟨by omega, by omega⟩, edgeContainsWall_of_le_of_le
          (Finset.mem_filter.mp haJ).2 (Finset.mem_filter.mp hbJ).2
          (greedyWall_mono hr hH haj) (greedyWall_mono hr hH hjb)⟩⟩
    have himg : edgeSwitches (greedyColoring hr hH) f =
        (Finset.Icc a b).image (greedyWall hr hH) :=
      (edgeSwitches_greedyColoring_eq_image_filter hr hH f).trans
        (congrArg (Finset.image _) hJ_eq)
    have hinj : Set.InjOn (greedyWall hr hH) (Finset.Icc a b : Set ℕ) :=
      (injOn_greedyWall_icc hr hH).mono fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega
    refine ⟨a, b, ha_icc.1, hb_icc.2, hJ_eq, himg, ?_⟩
    rw [switchCount_def, himg, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  · have hJ_emp : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    have himg : edgeSwitches (greedyColoring hr hH) f = ∅ :=
      (edgeSwitches_greedyColoring_eq_image_filter hr hH f).trans
        ((congrArg (Finset.image (greedyWall hr hH)) hJ_emp).trans
          (Finset.image_empty (greedyWall hr hH)))
    have hicc0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by simp
    refine ⟨1, 0, le_rfl, Nat.zero_le _, hJ_emp.trans hicc0.symm, ?_, ?_⟩
    · rw [himg, hicc0, Finset.image_empty]
    · rw [switchCount_def, himg, Finset.card_empty]

/-- **Consecutive-pair characterization for two-switch edges in `c_0`.** If an edge `f` has
`switchCount (greedyColoring hr hH) f = 2`, there exists a unique index `i` with `1 ≤ i` and
`i + 1 ≤ greedyStepCount hr hH` such that
`edgeSwitches (greedyColoring hr hH) f = {greedyWall hr hH i, greedyWall hr hH (i + 1)}`. -/
theorem existsUnique_pair_of_switchCount_greedy_eq_two {H : UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) (hH : UniformChain.IsShiftChain H) {f : Finset (Fin n)}
    (hsc : switchCount (greedyColoring hr hH) f = 2) :
    ∃! i : ℕ, 1 ≤ i ∧ i + 1 ≤ greedyStepCount hr hH ∧
      edgeSwitches (greedyColoring hr hH) f =
        {greedyWall hr hH i, greedyWall hr hH (i + 1)} := by
  obtain ⟨a, b, ha1, hbs, _, himg, hcard⟩ := exists_icc_edgeSwitches_greedyColoring hr hH f
  obtain rfl : b = a + 1 := by omega
  have hpair : Finset.Icc a (a + 1) = {a, a + 1} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have ha_eq : edgeSwitches (greedyColoring hr hH) f =
      {greedyWall hr hH a, greedyWall hr hH (a + 1)} := by
    rw [himg, hpair, Finset.image_insert, Finset.image_singleton]
  refine ⟨a, ⟨ha1, hbs, ha_eq⟩, fun j ⟨_, hjs, hj_eq⟩ ↦ ?_⟩
  have hmem1 : greedyWall hr hH j ∈ ({greedyWall hr hH a, greedyWall hr hH (a + 1)} :
      Finset (Wall n)) := by rw [← ha_eq, hj_eq]; exact Finset.mem_insert_self _ _
  have hmem2 : greedyWall hr hH (j + 1) ∈ ({greedyWall hr hH a, greedyWall hr hH (a + 1)} :
      Finset (Wall n)) := by
    rw [← ha_eq, hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases hmem1 with hja | hja1
  · exact (greedyWall_eq_iff hr hH (by omega) (by omega)).mp hja
  · have hjeq : j = a + 1 := (greedyWall_eq_iff hr hH (by omega) hbs).mp hja1
    rcases hmem2 with hj1a | hj1a1
    · have := (greedyWall_eq_iff hr hH hjs (by omega)).mp hj1a; omega
    · have := (greedyWall_eq_iff hr hH hjs hbs).mp hj1a1; omega

end GreedySequence

end Papers.arxiv_2609_31549
