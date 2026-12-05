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

public import Papers.arxiv_2608_08529.CellOccupancy

/-!
# High-Probability Connectivity Events for BRGGs

This module defines the cell connectivity and cross-edge events `eventCon`, `eventCross`, and
`eventTot` on the canonical BRGG product space `BRGGSample n` and establishes their exponential
tail bounds and structural graph consequences from Section 2 of Ghurumuruhan Ganesan, *Maximum
Spanning Trees of Random Geometric Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`):

* **Cell connectivity and cross edges (`eventCon`, `eventCross`, `eventTot`,
  eqs. `\eqref{e_con_est}`–`\eqref{e_tot_est}`)**: every cell subgraph `cellSubgraph` is connected
  and consecutive cells in the snake ordering are joined by at least one open edge, implying
  `(vertexDeletedGraph r ω.1 ω.2.1 Vdel).Connected` with failure probability
  `≤ exp (-C₃ * n * r² * p)`.

## Main declarations

* `Papers.arxiv_2608_08529.eventCon`, `Papers.arxiv_2608_08529.eventCross`,
  `Papers.arxiv_2608_08529.eventTot`, `Papers.arxiv_2608_08529.measurableSet_eventCon_xz`,
  `Papers.arxiv_2608_08529.measurableSet_eventCross_xz`,
  `Papers.arxiv_2608_08529.connected_of_mem_eventTot`,
  `Papers.arxiv_2608_08529.brggGraph_connected_of_mem_eventTot_empty`,
  `Papers.arxiv_2608_08529.exists_const_measureReal_compl_eventTot_le`.

## Source correspondence

* Section 2 proof of Theorem 1(a) (eqs. `\eqref{e_con_est}`–`\eqref{e_tot_est}`):
  `eventCon`, `eventCross`, `eventTot`, `connected_of_mem_eventTot`,
  `exists_const_measureReal_compl_eventTot_le`.

## Formalization Notes

* In Section 2, eqs. `\eqref{gilma}` and `\eqref{gilpa}`, the lower summation index in the union
  bound over connected components of size `1 ≤ l ≤ n_i / 2` is printed as `l = 3` instead of
  `l = 1`; `exists_const_measureReal_compl_eventTot_le` invokes the repaired `l = 1` bound
  `measureReal_not_connected_le_exp` from `ChernoffAndConnectivity.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### Cell Connectivity, Cross Edges, and `eventTot` -/

section ConnectivityEvents

/-- Event `E_con(Vdel)`: for every grid sub-square `idx`, the induced cell subgraph
`cellSubgraph` is connected. -/
noncomputable def eventCon {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (Vdel : Set (Fin n)) :
    Set (BRGGSample n) :=
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  {ω | ∀ idx : Fin (k * k), (cellSubgraph r ω.1 ω.2.1 Vdel k hk idx).Connected}

/-- Unfolding lemma for `eventCon`. -/
theorem eventCon_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (Vdel : Set (Fin n)) :
    eventCon r hr0 hr1 Vdel =
      let k := gridSideCount r
      have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
      {ω | ∀ idx : Fin (k * k), (cellSubgraph r ω.1 ω.2.1 Vdel k hk idx).Connected} :=
  (rfl)

/-- Membership characterization for `eventCon`. -/
@[simp, grind =]
theorem mem_eventCon {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (Vdel : Set (Fin n))
    (ω : BRGGSample n) :
    ω ∈ eventCon r hr0 hr1 Vdel ↔
      ∀ idx : Fin (gridSideCount r * gridSideCount r),
        (cellSubgraph r ω.1 ω.2.1 Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx).Connected :=
  Iff.rfl

/-- Event `E_cross(Vdel)`: for every `j < k² - 1`, there is an edge in `vertexDeletedGraph`
connecting a vertex in cell `j` with a vertex in cell `j + 1`. -/
noncomputable def eventCross {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (Vdel : Set (Fin n)) :
    Set (BRGGSample n) :=
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  {ω | ∀ j : Fin (k * k - 1),
    ∃ u v : {v : Fin n // v ∉ Vdel},
      cellOf k hk (ω.1 u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
      cellOf k hk (ω.1 v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
      (vertexDeletedGraph r ω.1 ω.2.1 Vdel).Adj u v}

/-- Unfolding lemma for `eventCross`. -/
theorem eventCross_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (Vdel : Set (Fin n)) :
    eventCross r hr0 hr1 Vdel =
      let k := gridSideCount r
      have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
      {ω | ∀ j : Fin (k * k - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (ω.1 u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (ω.1 v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r ω.1 ω.2.1 Vdel).Adj u v} :=
  (rfl)

/-- Membership characterization for `eventCross`. -/
@[simp, grind =]
theorem mem_eventCross {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (Vdel : Set (Fin n))
    (ω : BRGGSample n) :
    ω ∈ eventCross r hr0 hr1 Vdel ↔
      ∀ j : Fin (gridSideCount r * gridSideCount r - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf (gridSideCount r) (by have := four_le_gridSideCount hr0 hr1; omega) (ω.1 u.1) =
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf (gridSideCount r) (by have := four_le_gridSideCount hr0 hr1; omega) (ω.1 v.1) =
            ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r ω.1 ω.2.1 Vdel).Adj u v :=
  Iff.rfl

/-- Joint high-probability connectivity event
`E_tot(Vdel) = E_vert(Vdel) ∩ E_con(Vdel) ∩ E_cross(Vdel)`. -/
noncomputable def eventTot {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) : Set (BRGGSample n) :=
  eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩ eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel

/-- Unfolding lemma for `eventTot`. -/
theorem eventTot_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) :
    eventTot r hr0 hr1 ε₁ ε₂ Vdel =
      eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩ eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel :=
  (rfl)

/-- Membership characterization for `eventTot`. -/
@[simp, grind =]
theorem mem_eventTot {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) (ω : BRGGSample n) :
    ω ∈ eventTot r hr0 hr1 ε₁ ε₂ Vdel ↔
      (ω ∈ eventVert r hr0 hr1 ε₁ ε₂ Vdel ∧ ω ∈ eventCon r hr0 hr1 Vdel) ∧
        ω ∈ eventCross r hr0 hr1 Vdel :=
  Iff.rfl

private lemma measurable_cell_brggGraph (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    @Measurable _
      ((Fin n → Fin (gridSideCount r * gridSideCount r)) × SimpleGraph (Fin n)) _
      (⊤ : MeasurableSpace
        ((Fin n → Fin (gridSideCount r * gridSideCount r)) × SimpleGraph (Fin n)))
      (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
        (fun v ↦ cellOf (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) (xz.1 v),
         brggGraph r xz.1 xz.2)) := by
  classical
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let Φ : (Fin n → Point2) × (EdgeIdx n → Bool) →
      (Fin n → Fin (k * k)) × SimpleGraph (Fin n) :=
    fun xz ↦ (fun v ↦ cellOf k hk (xz.1 v), brggGraph r xz.1 xz.2)
  intro S _
  have hS : S = ⋃ p ∈ S, ({p} : Set ((Fin n → Fin (k * k)) × SimpleGraph (Fin n))) :=
    (Set.biUnion_of_singleton S).symm
  rw [hS, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite S).countable fun ⟨c, G⟩ _ ↦ ?_
  have hp : Φ ⁻¹' {(c, G)} =
      (⋂ v : Fin n,
        (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ cellOf k hk (xz.1 v)) ⁻¹' {c v}) ∩
      ((fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ brggGraph r xz.1 xz.2) ⁻¹' {G}) := by
    ext xz
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Φ, Prod.ext_iff, funext_iff]
  rw [hp]
  exact (MeasurableSet.iInter fun v ↦
    ((measurable_cellOf hk).comp ((measurable_pi_apply v).comp measurable_fst))
      (measurableSet_singleton (c v))).inter
    (@measurable_brggGraph n r {G} trivial)

/-- Measurability of `eventCon` on `(Fin n → Point2) × (EdgeIdx n → Bool)`. -/
theorem measurableSet_eventCon_xz {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) :
    MeasurableSet {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      ∀ idx : Fin (gridSideCount r * gridSideCount r),
        (cellSubgraph r xz.1 xz.2 Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx).Connected} := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let T : Set ((Fin n → Fin (k * k)) × SimpleGraph (Fin n)) :=
    {p | ∀ idx : Fin (k * k),
      (p.2.induce {v : Fin n | v ∉ Vdel ∧ p.1 v = idx}).Connected}
  have hpre : {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      ∀ idx : Fin (k * k), (cellSubgraph r xz.1 xz.2 Vdel k hk idx).Connected} =
      (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
        (fun v ↦ cellOf k hk (xz.1 v), brggGraph r xz.1 xz.2)) ⁻¹' T := by
    ext xz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, cellSubgraph_def]
  rw [hpre]
  exact (measurable_cell_brggGraph n r hr0 hr1) trivial

/-- Measurability of `eventCross` on `(Fin n → Point2) × (EdgeIdx n → Bool)`. -/
theorem measurableSet_eventCross_xz {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) :
    MeasurableSet {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      ∀ j : Fin (gridSideCount r * gridSideCount r - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf (gridSideCount r) (by have := four_le_gridSideCount hr0 hr1; omega) (xz.1 u.1) =
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf (gridSideCount r) (by have := four_le_gridSideCount hr0 hr1; omega) (xz.1 v.1) =
            ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r xz.1 xz.2 Vdel).Adj u v} := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let T : Set ((Fin n → Fin (k * k)) × SimpleGraph (Fin n)) :=
    {p | ∀ j : Fin (k * k - 1),
      ∃ u v : {v : Fin n // v ∉ Vdel},
        p.1 u.1 = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
        p.1 v.1 = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
        (p.2.induce {v : Fin n | v ∉ Vdel}).Adj u v}
  have hpre : {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      ∀ j : Fin (k * k - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (xz.1 u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (xz.1 v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r xz.1 xz.2 Vdel).Adj u v} =
      (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
        (fun v ↦ cellOf k hk (xz.1 v), brggGraph r xz.1 xz.2)) ⁻¹' T := by
    ext xz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, vertexDeletedGraph_def]
  rw [hpre]
  exact (measurable_cell_brggGraph n r hr0 hr1) trivial

/-- On `eventTot r hr0 hr1 ε₁ ε₂ Vdel`, the vertex-deleted graph `vertexDeletedGraph` is
connected. -/
theorem connected_of_mem_eventTot {n : ℕ} {r : ℝ} {hr0 : 0 < r} {hr1 : r < 1} {ε₁ ε₂ : ℝ}
    {Vdel : Set (Fin n)} {ω : BRGGSample n}
    (hω : ω ∈ eventTot r hr0 hr1 ε₁ ε₂ Vdel) :
    (vertexDeletedGraph r ω.1 ω.2.1 Vdel).Connected := by
  rw [mem_eventTot, mem_eventCon, mem_eventCross] at hω
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hN_pos : 0 < k * k := Nat.mul_pos hk hk
  let Gdel := vertexDeletedGraph r ω.1 ω.2.1 Vdel
  let part : {v : Fin n // v ∉ Vdel} → Fin (k * k) := fun v ↦ cellOf k hk (ω.1 v.1)
  have hcell : ∀ idx : Fin (k * k), (Gdel.induce {v | part v = idx}).Connected := by
    intro idx
    let e : (Gdel.induce {v | part v = idx}) ≃g cellSubgraph r ω.1 ω.2.1 Vdel k hk idx :=
      { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mpr (hω.1.2 idx)
  have hcross : ∀ j : Fin (k * k), ∀ hj : j.1 + 1 < k * k,
      ∃ u v : {v : Fin n // v ∉ Vdel}, part u = j ∧ part v = ⟨j.1 + 1, hj⟩ ∧ Gdel.Adj u v := by
    intro j hj
    have hj_sub : j.1 < gridSideCount r * gridSideCount r - 1 := by
      change j.1 + 1 < gridSideCount r * gridSideCount r at hj
      omega
    obtain ⟨u, v, hu, hv, hadj⟩ := hω.2 ⟨j.1, hj_sub⟩
    exact ⟨u, v, hu, hv, hadj⟩
  obtain ⟨⟨x₀, hx₀⟩⟩ := (hcell ⟨0, hN_pos⟩).nonempty
  have hcell_reach : ∀ idx : Fin (k * k), ∀ a b : {v : Fin n // v ∉ Vdel},
      part a = idx → part b = idx → Gdel.Reachable a b := by
    intro idx a b ha hb
    have hr := (hcell idx).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact hr.map (Embedding.induce {v | part v = idx}).toHom
  have hreach_ind : ∀ m : ℕ, ∀ hm : m < k * k, ∀ a : {v : Fin n // v ∉ Vdel},
      part a = ⟨m, hm⟩ → Gdel.Reachable x₀ a := by
    intro m
    induction m with
    | zero =>
      intro hm a ha
      exact hcell_reach ⟨0, hN_pos⟩ x₀ a hx₀ ha
    | succ m ih =>
      intro hm a ha
      obtain ⟨u, v, hu, hv, hadj⟩ := hcross ⟨m, by omega⟩ hm
      exact (ih (by omega) u hu).trans (hadj.reachable.trans (hcell_reach ⟨m + 1, hm⟩ v a hv ha))
  have _ : Nonempty {v : Fin n // v ∉ Vdel} := ⟨x₀⟩
  exact Connected.mk fun a b ↦
    (hreach_ind (part a).1 (part a).2 a (Fin.eta _ _).symm).symm.trans
      (hreach_ind (part b).1 (part b).2 b (Fin.eta _ _).symm)

/-- On `eventTot r hr0 hr1 ε₁ ε₂ ∅`, the full BRGG `brggGraph r ω.1 ω.2.1` is connected. -/
theorem brggGraph_connected_of_mem_eventTot_empty {n : ℕ} {r : ℝ} {hr0 : 0 < r} {hr1 : r < 1}
    {ε₁ ε₂ : ℝ} {ω : BRGGSample n} (hω : ω ∈ eventTot r hr0 hr1 ε₁ ε₂ ∅) :
    (brggGraph r ω.1 ω.2.1).Connected := by
  have hdel := connected_of_mem_eventTot hω
  let e : vertexDeletedGraph r ω.1 ω.2.1 ∅ ≃g brggGraph r ω.1 ω.2.1 :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Set.notMem_empty v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ (vertexDeletedGraph_adj r ω.1 ω.2.1 ∅ a b).symm }
  exact e.connected_iff.mp hdel

/-- Conditional failure probability of `eventCon ∩ eventCross` given fixed vertex locations `X`
satisfying `eventVert`. -/
private theorem measureReal_z_not_con_cross_of_mem_eventVert {n : ℕ}
    {r p ε₁ ε₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    {Vdel : Set (Fin n)} {X : Fin n → Point2}
    (hXunit : ∀ v : Fin n, X v ∈ unitSquare)
    (hXcnt : ∀ idx : Fin (gridSideCount r * gridSideCount r),
      ε₁ * (n : ℝ) * r ^ 2 / 100 ≤
        (cellCount Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ∧
      (cellCount Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ≤
        2 * ε₂ * (n : ℝ) * r ^ 2)
    (hsmall : Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p *
      Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2) ≤ 1 / 2)
    (hcard2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100) :
    let k := gridSideCount r
    have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
    let μZ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p
    μZ.real {Z : EdgeIdx n → Bool |
      ¬ ((∀ idx : Fin (k * k), (cellSubgraph r X Z Vdel k hk idx).Connected) ∧
         (∀ j : Fin (k * k - 1),
           ∃ u v : {v : Fin n // v ∉ Vdel},
             cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
             cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
             (vertexDeletedGraph r X Z Vdel).Adj u v))} ≤
      ((k * k : ℕ) : ℝ) *
        (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) *
          Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2)) +
      ((k * k - 1 : ℕ) : ℝ) *
        Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2) := by
  classical
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let μZ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p
  have hZ_indep : iIndepFun (fun e (Z : EdgeIdx n → Bool) ↦ Z e) μZ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZp : ∀ e : EdgeIdx n, μZ.real {Z | Z e = true} = p := by
    intro e
    have mp := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p) e
    change (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p).real
      (Function.eval e ⁻¹' {true}) = p
    rw [measureReal_def, mp.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
      ← measureReal_def, bernoulliBoolMeasure_real_true hp0.le hp1]
  have hsub : {Z : EdgeIdx n → Bool |
      ¬ ((∀ idx : Fin (k * k), (cellSubgraph r X Z Vdel k hk idx).Connected) ∧
         (∀ j : Fin (k * k - 1),
           ∃ u v : {v : Fin n // v ∉ Vdel},
             cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
             cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
             (vertexDeletedGraph r X Z Vdel).Adj u v))} ⊆
      (⋃ idx : Fin (k * k),
        {Z : EdgeIdx n → Bool | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected}) ∪
      (⋃ j : Fin (k * k - 1), {Z : EdgeIdx n → Bool |
        ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v}) := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall, Set.mem_union, Set.mem_iUnion] at hZ ⊢
    rcases hZ with ⟨idx, hidx⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨idx, hidx⟩
    · exact Or.inr ⟨j, hj⟩
  have hcell_bound : ∀ idx : Fin (k * k),
      μZ.real {Z : EdgeIdx n → Bool | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected} ≤
        2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) *
          Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2) := by
    intro idx
    let Vidx := {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx}
    have hcard_eq : Fintype.card Vidx = cellCount Vdel k hk idx X := by
      rw [cellCount_def, Fintype.card_subtype]
      congr 2
    have hcnt := hXcnt idx
    rw [← hcard_eq] at hcnt
    have hcard2_nat : 2 ≤ Fintype.card Vidx := by
      have : (2 : ℝ) ≤ (Fintype.card Vidx : ℝ) := hcard2.trans hcnt.1
      exact_mod_cast this
    let emb : {e : Sym2 Vidx // ¬ e.IsDiag} → EdgeIdx n :=
      fun e ↦ ⟨e.1.map Subtype.val, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
          exact fun hval ↦ hs (Subtype.ext hval)⟩
    have hemb_inj : Function.Injective emb := by
      intro e₁ e₂ h
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
    have hgraph_eq : ∀ Z : EdgeIdx n → Bool,
        cellSubgraph r X Z Vdel k hk idx = edgeGraph (fun e ↦ Z (emb e)) := by
      intro Z
      ext a b
      simp only [cellSubgraph_adj, brggGraph_adj, edgeGraph_adj, emb, Sym2.map_mk]
      constructor
      · rintro ⟨huv, _, hz⟩
        exact ⟨fun h ↦ huv (congrArg Subtype.val h), hz⟩
      · rintro ⟨hab, hz⟩
        have huv : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        have ha_cell : X a.1 ∈ cellSquare k idx := by
          have h := mem_cellSquare_cellOf hk (hXunit a.1)
          rwa [a.2.2] at h
        have hb_cell : X b.1 ∈ cellSquare k idx := by
          have h := mem_cellSquare_cellOf hk (hXunit b.1)
          rwa [b.2.2] at h
        exact ⟨huv, dist_lt_of_mem_cellSquare hr0 hr1 ha_cell hb_cell, hz⟩
    simp_rw [hgraph_eq]
    have hexp1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
    have hsmall_idx : Real.exp 1 * (Fintype.card Vidx : ℝ) * p *
        Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2) ≤ 1 / 2 := by
      have h1 : (Fintype.card Vidx : ℝ) * p ≤ (2 * ε₂ * (n : ℝ) * r ^ 2) * p :=
        mul_le_mul_of_nonneg_right hcnt.2 hp0.le
      have h2 : Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2) ≤
          Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h3 := mul_le_mul_of_nonneg_right hcnt.1 hp0.le
        linarith
      have hfront_nn : 0 ≤ Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p := by positivity
      calc
        Real.exp 1 * (Fintype.card Vidx : ℝ) * p *
            Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2)
          ≤ Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p *
              Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2) := by
              have : Real.exp 1 * (Fintype.card Vidx : ℝ) * p ≤
                  Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p := by
                have := mul_le_mul_of_nonneg_left h1 hexp1_nn
                linarith
              exact mul_le_mul this h2 (Real.exp_nonneg _) hfront_nn
        _ ≤ 1 / 2 := hsmall
    have her := measureReal_not_connected_le_exp hcard2_nat (hZ_indep.precomp hemb_inj)
      (fun e ↦ measurable_pi_apply (emb e)) hp0 (fun e ↦ hZp (emb e)) hsmall_idx
    have hexp_le : Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2) ≤
        Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hcnt.1 hp0.le
      linarith
    refine her.trans ?_
    have hfront_nn : 0 ≤ 2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) := by positivity
    have hfront : 2 * Real.exp 1 * (Fintype.card Vidx : ℝ) ≤
        2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) :=
      mul_le_mul_of_nonneg_left hcnt.2 (by positivity)
    exact mul_le_mul hfront hexp_le (Real.exp_nonneg _) hfront_nn
  have hcross_bound : ∀ j : Fin (k * k - 1),
      μZ.real {Z : EdgeIdx n → Bool |
        ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v} ≤
        Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2) := by
    intro j
    let idx₁ : Fin (k * k) := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
    let idx₂ : Fin (k * k) := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
    let V₁ := {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx₁}
    let V₂ := {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx₂}
    have hcard₁ : Fintype.card V₁ = cellCount Vdel k hk idx₁ X := by
      rw [cellCount_def, Fintype.card_subtype]
      congr 2
    have hcard₂ : Fintype.card V₂ = cellCount Vdel k hk idx₂ X := by
      rw [cellCount_def, Fintype.card_subtype]
      congr 2
    have hne_idx : idx₁ ≠ idx₂ := by
      intro h; have := congrArg Fin.val h; dsimp [idx₁, idx₂] at this; omega
    let fedge : V₁ × V₂ → EdgeIdx n := fun ⟨u, v⟩ ↦
      ⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr fun huv ↦
        hne_idx (u.2.2.symm.trans (congrArg (cellOf k hk ∘ X) huv |>.trans v.2.2))⟩
    have hfedge_inj : Function.Injective fedge := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have hsym : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨huv, _⟩
      · exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
      · exfalso
        have hc : idx₁ = idx₂ := u₁.2.2.symm.trans (congrArg (cellOf k hk ∘ X) huv |>.trans v₂.2.2)
        exact hne_idx hc
    have hsub_j : {Z : EdgeIdx n → Bool |
        ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = idx₁ ∧ cellOf k hk (X v.1) = idx₂ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v} ⊆
        ⋂ p_pair : V₁ × V₂, {Z : EdgeIdx n → Bool | Z (fedge p_pair) = false} := by
      intro Z hZ
      rw [Set.mem_iInter]
      rintro ⟨u, v⟩
      by_contra htrue
      have hZtrue : Z (fedge (u, v)) = true := by
        cases hval : Z (fedge (u, v)) <;> simp_all
      apply hZ
      refine ⟨⟨u.1, u.2.1⟩, ⟨v.1, v.2.1⟩, u.2.2, v.2.2, ?_⟩
      rw [vertexDeletedGraph_adj, brggGraph_adj]
      have huv : u.1 ≠ v.1 := fun h ↦
        hne_idx (u.2.2.symm.trans (congrArg (cellOf k hk ∘ X) h |>.trans v.2.2))
      have hu_cell : X u.1 ∈ cellSquare k idx₁ := by
        have h := mem_cellSquare_cellOf hk (hXunit u.1)
        rwa [u.2.2] at h
      have hv_cell : X v.1 ∈ cellSquare k idx₂ := by
        have h := mem_cellSquare_cellOf hk (hXunit v.1)
        rwa [v.2.2] at h
      exact ⟨huv, dist_lt_of_mem_adj_cellSquare hr0 hr1 hu_cell hv_cell, hZtrue⟩
    let S_edges : Finset (EdgeIdx n) := Finset.univ.image fedge
    have hS_card : S_edges.card = Fintype.card V₁ * Fintype.card V₂ := by
      rw [Finset.card_image_of_injective _ hfedge_inj, Finset.card_univ, Fintype.card_prod]
    have hinter_eq : (⋂ p_pair : V₁ × V₂, {Z : EdgeIdx n → Bool | Z (fedge p_pair) = false}) =
        (S_edges : Set (EdgeIdx n)).pi (fun _ ↦ ({false} : Set Bool)) := by
      ext Z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S_edges,
        Finset.mem_image, Finset.mem_univ, true_and, Set.mem_singleton_iff]
      constructor
      · rintro h e ⟨p_pair, rfl⟩
        exact h p_pair
      · intro h p_pair
        exact h (fedge p_pair) ⟨p_pair, rfl⟩
    have hmeas_pi : μZ.real ((S_edges : Set (EdgeIdx n)).pi (fun _ ↦ ({false} : Set Bool))) =
        (1 - p) ^ (Fintype.card V₁ * Fintype.card V₂) := by
      dsimp [μZ]
      rw [measureReal_def, Measure.pi_pi_finset]
      simp [← measureReal_def, bernoulliBoolMeasure_real_false hp0.le hp1, hS_card,
        ENNReal.toReal_pow]
    have h1mp : (1 - p) ^ (Fintype.card V₁ * Fintype.card V₂) ≤
        Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2) := by
      have h1 : (1 - p) ^ (Fintype.card V₁ * Fintype.card V₂) ≤
          (Real.exp (-p)) ^ (Fintype.card V₁ * Fintype.card V₂) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hc1 : ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (Fintype.card V₁ : ℝ) := by
        rw [hcard₁]; exact (hXcnt idx₁).1
      have hc2 : ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (Fintype.card V₂ : ℝ) := by
        rw [hcard₂]; exact (hXcnt idx₂).1
      have hprod_ge : (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2 ≤
          ((Fintype.card V₁ * Fintype.card V₂ : ℕ) : ℝ) := by
        push_cast
        nlinarith
      nlinarith
    exact (measureReal_mono hsub_j (measure_ne_top μZ _)).trans
      (hinter_eq ▸ (hmeas_pi ▸ h1mp))
  calc
    μZ.real {Z : EdgeIdx n → Bool | _}
      ≤ μZ.real ((⋃ idx : Fin (k * k), {Z | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected}) ∪
          (⋃ j : Fin (k * k - 1), {Z |
            ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
              cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
              cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
              (vertexDeletedGraph r X Z Vdel).Adj u v})) :=
        measureReal_mono hsub (measure_ne_top μZ _)
    _ ≤ μZ.real (⋃ idx : Fin (k * k), {Z | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected}) +
          μZ.real (⋃ j : Fin (k * k - 1), {Z |
            ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
              cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
              cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
              (vertexDeletedGraph r X Z Vdel).Adj u v}) :=
        measureReal_union_le _ _
    _ ≤ (∑ idx : Fin (k * k), μZ.real {Z | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected}) +
          ∑ j : Fin (k * k - 1), μZ.real {Z |
            ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
              cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
              cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
              (vertexDeletedGraph r X Z Vdel).Adj u v} :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ ((k * k : ℕ) : ℝ) *
          (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) *
            Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2)) +
        ((k * k - 1 : ℕ) : ℝ) *
          Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2) := by
        refine add_le_add ?_ ?_
        · exact (Finset.sum_le_sum fun idx _ ↦ hcell_bound idx).trans (by simp)
        · exact (Finset.sum_le_sum fun j _ ↦ hcross_bound j).trans (by simp)

private def conCrossXZ {n : ℕ} (r : ℝ) (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k) :
    Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
  {xz | ∀ idx : Fin (k * k), (cellSubgraph r xz.1 xz.2 Vdel k hk idx).Connected} ∩
    {xz | ∀ j : Fin (k * k - 1),
      ∃ u v : {v : Fin n // v ∉ Vdel},
        cellOf k hk (xz.1 u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
        cellOf k hk (xz.1 v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
        (vertexDeletedGraph r xz.1 xz.2 Vdel).Adj u v}

private lemma preimage_mk_conCrossXZ_compl {n : ℕ} (r : ℝ) (Vdel : Set (Fin n))
    (k : ℕ) (hk : 0 < k) (X : Fin n → Point2) :
    Prod.mk X ⁻¹' (conCrossXZ r Vdel k hk)ᶜ =
      {Z : EdgeIdx n → Bool |
        ¬ ((∀ idx : Fin (k * k), (cellSubgraph r X Z Vdel k hk idx).Connected) ∧
           (∀ j : Fin (k * k - 1),
             ∃ u v : {v : Fin n // v ∉ Vdel},
               cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
               cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
               (vertexDeletedGraph r X Z Vdel).Adj u v))} := by
  ext Z
  simp only [Set.mem_preimage, Set.mem_compl_iff, conCrossXZ, Set.mem_inter_iff, Set.mem_ofPred_eq]

private theorem measureReal_vert_inter_not_con_cross_le {n : ℕ}
    {μX : Measure Point2} {μW : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    {r p ε₁ ε₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) {Vdel : Set (Fin n)}
    (hsmall : Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p *
      Real.exp (-(ε₁ * (n : ℝ) * r ^ 2 / 100 * p) / 2) ≤ 1 / 2)
    (hcard2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100) :
    (brggMeasure n p μX μW).real
      (eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩
        (eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel)ᶜ) ≤
      let k := gridSideCount r
      ((k * k : ℕ) : ℝ) *
        (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) *
          Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2)) +
      ((k * k - 1 : ℕ) : ℝ) *
        Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2) := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let E_vert_x : Set (Fin n → Point2) :=
    {X | (∀ v : Fin n, X v ∈ unitSquare) ∧
      ∀ idx : Fin (k * k),
        ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx X : ℝ) ∧
          (cellCount Vdel k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2}
  have hE_vert_x_meas : MeasurableSet E_vert_x := by
    have h_idx : ∀ idx : Fin (k * k),
        MeasurableSet {X : Fin n → Point2 |
          ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx X : ℝ) ∧
            (cellCount Vdel k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2} := by
      intro idx
      have hm : Measurable fun X : Fin n → Point2 ↦ (cellCount Vdel k hk idx X : ℝ) :=
        measurable_from_top.comp (measurable_cellCount Vdel k hk idx)
      exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
    have heq : E_vert_x = (⋂ v : Fin n, (fun f : Fin n → Point2 ↦ f v) ⁻¹' unitSquare) ∩
        (⋂ idx : Fin (k * k), {X : Fin n → Point2 |
          ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx X : ℝ) ∧
            (cellCount Vdel k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2}) := by
      ext X
      simp only [E_vert_x, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact (MeasurableSet.iInter fun v : Fin n ↦
      measurable_pi_apply v measurableSet_unitSquare).inter (MeasurableSet.iInter h_idx)
  let E_bad_xz : Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
    (E_vert_x ×ˢ Set.univ) ∩ (conCrossXZ r Vdel k hk)ᶜ
  have hE_bad_xz_meas : MeasurableSet E_bad_xz :=
    (hE_vert_x_meas.prod MeasurableSet.univ).inter
      ((measurableSet_eventCon_xz r hr0 hr1 Vdel).inter
        (measurableSet_eventCross_xz r hr0 hr1 Vdel)).compl
  let μX_pi : Measure (Fin n → Point2) := Measure.pi fun _ : Fin n ↦ μX
  let μZ_pi : Measure (EdgeIdx n → Bool) := Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p
  have : IsFiniteMeasure μZ_pi := by dsimp [μZ_pi]; infer_instance
  have hbad_eq_lint : (brggMeasure n p μX μW).real
      (eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩
        (eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel)ᶜ) =
      (∫⁻ X, μZ_pi (Prod.mk X ⁻¹' E_bad_xz) ∂μX_pi).toReal := by
    have hpre : {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_bad_xz} =
        eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩
          (eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel)ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, E_bad_xz, E_vert_x,
        conCrossXZ, Set.mem_prod, Set.mem_univ, and_true, mem_eventVert, mem_eventCon,
        mem_eventCross, k]
    rw [← hpre, brggMeasure_real_preimage_xz n p μX μW hE_bad_xz_meas, measureReal_def,
      brggXZMeasure_def, Measure.prod_apply hE_bad_xz_meas]
  let B_slice : ℝ := ((k * k : ℕ) : ℝ) *
      (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) *
        Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2)) +
    ((k * k - 1 : ℕ) : ℝ) *
      Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2)
  have hslice_le : ∀ X : Fin n → Point2,
      μZ_pi (Prod.mk X ⁻¹' E_bad_xz) ≤ ENNReal.ofReal B_slice := by
    intro X
    by_cases hXmem : X ∈ E_vert_x
    · have hslice_eq : Prod.mk X ⁻¹' E_bad_xz = Prod.mk X ⁻¹' (conCrossXZ r Vdel k hk)ᶜ := by
        ext Z
        exact ⟨fun hZ ↦ hZ.2, fun hZ ↦ ⟨⟨hXmem, trivial⟩, hZ⟩⟩
      rw [hslice_eq, preimage_mk_conCrossXZ_compl, ← ofReal_measureReal (measure_ne_top μZ_pi _)]
      exact ENNReal.ofReal_le_ofReal
        (measureReal_z_not_con_cross_of_mem_eventVert hr0 hr1 hp0 hp1 hε₁ hε₂
          hXmem.1 hXmem.2 hsmall hcard2)
    · have hemp : Prod.mk X ⁻¹' E_bad_xz = ∅ := by
        ext Z
        exact ⟨fun hZ ↦ False.elim (hXmem hZ.1.1), fun hZ ↦ False.elim hZ⟩
      rw [hemp, measure_empty]
      exact zero_le
  rw [hbad_eq_lint]
  have hμX_pi_univ : μX_pi Set.univ = 1 := by
    change (Measure.pi fun _ : Fin n ↦ μX) Set.univ = 1
    exact measure_univ
  have hlint : ∫⁻ X, μZ_pi (Prod.mk X ⁻¹' E_bad_xz) ∂μX_pi ≤ ENNReal.ofReal B_slice := by
    refine (lintegral_mono hslice_le).trans ?_
    rw [lintegral_const, hμX_pi_univ, mul_one]
  have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
  have hexp1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hB0 : 0 ≤ B_slice := by dsimp [B_slice]; positivity
  exact ENNReal.toReal_le_of_le_ofReal hB0 hlint

private lemma exp_slice_bound_aux {ε₁ ε₂ C₃ u n r p : ℝ} {k : ℕ}
    (hε₁ : 0 < ε₁) (hε₂_nn : 0 ≤ ε₂) (hC₃_le : C₃ ≤ ε₁ / 800)
    (hu_eq : u = n * r ^ 2 * p) (hu_ge_2 : 2 ≤ u) (hn1 : 1 ≤ n) (hr2 : r ^ 2 ≤ 1)
    (hcard2 : 2 ≤ ε₁ * n * r ^ 2 / 100) (hk2_le_25n : ((k * k : ℕ) : ℝ) ≤ 25 * n)
    (hlog_le_c3u : 2 * Real.log n ≤ C₃ * u)
    (hdist : (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u) < 1) :
    ((k * k : ℕ) : ℝ) *
        (2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2) *
          Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2)) +
      ((k * k - 1 : ℕ) : ℝ) * Real.exp (-p * (ε₁ * n * r ^ 2 / 100) ^ 2) ≤
      2 * Real.exp (-2 * C₃ * u) ∧
    3 * Real.exp (-C₃ * u) ≤ 1 := by
  have hn_pos : 0 < n := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hexp1_le : Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2) ≤ Real.exp (-4 * C₃ * u) := by
    refine Real.exp_le_exp.mpr ?_
    have hrew : -((ε₁ * n * r ^ 2 / 100) * p) / 2 = -(ε₁ / 200) * u := by rw [hu_eq]; ring
    rw [hrew]
    have h4 : 4 * C₃ ≤ ε₁ / 200 := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) hu0
  have hexp2_le : Real.exp (-p * (ε₁ * n * r ^ 2 / 100) ^ 2) ≤ Real.exp (-4 * C₃ * u) := by
    refine Real.exp_le_exp.mpr ?_
    have hrew : -p * (ε₁ * n * r ^ 2 / 100) ^ 2 =
        -(ε₁ / 100) * (ε₁ * n * r ^ 2 / 100) * u := by rw [hu_eq]; ring
    rw [hrew]
    have h1 : 4 * C₃ ≤ ε₁ / 200 := by linarith
    have h2 : (1 / 2 : ℝ) ≤ ε₁ * n * r ^ 2 / 100 := by linarith
    have hprod : 4 * C₃ ≤ (ε₁ / 100) * (ε₁ * n * r ^ 2 / 100) := by
      calc
        4 * C₃ ≤ (ε₁ / 100) * (1 / 2) := by linarith
        _ ≤ (ε₁ / 100) * (ε₁ * n * r ^ 2 / 100) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hneg : -(ε₁ / 100) * (ε₁ * n * r ^ 2 / 100) ≤ -4 * C₃ := by linarith
    exact mul_le_mul_of_nonneg_right hneg hu0
  have hk_sub_le : ((k * k - 1 : ℕ) : ℝ) ≤ 25 * n := by
    have hle : ((k * k - 1 : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (k * k) 1
    linarith
  have hn2_le_exp : n ^ 2 ≤ Real.exp (C₃ * u) := by
    calc
      n ^ 2 = (Real.exp (Real.log n)) ^ 2 := by rw [Real.exp_log hn_pos]
      _ = Real.exp (2 * Real.log n) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp (C₃ * u) := Real.exp_le_exp.mpr hlog_le_c3u
  have hn_le_exp : n ≤ Real.exp (C₃ * u) :=
    (le_self_pow₀ hn1 (by decide : 2 ≠ 0)).trans hn2_le_exp
  have hpoly_base : 25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2 =
      (100 * Real.exp 1 * ε₂) * u ^ 2 + 25 * u + 2 := by ring
  have hterm1 : ((k * k : ℕ) : ℝ) *
      (2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2) *
        Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2)) ≤
      Real.exp (-2 * C₃ * u) := by
    have hnr2 : n * r ^ 2 ≤ n := mul_le_of_le_one_right hn_pos.le hr2
    have hfront : ((k * k : ℕ) : ℝ) * (2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2)) ≤
        (100 * Real.exp 1 * ε₂) * Real.exp (C₃ * u) := by
      have hfac : 2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2) ≤ 4 * Real.exp 1 * ε₂ * n := by
        have hrew : 2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2) =
            (4 * Real.exp 1 * ε₂) * (n * r ^ 2) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hnr2 (by positivity)
      calc
        ((k * k : ℕ) : ℝ) * (2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2))
          ≤ (25 * n) * (4 * Real.exp 1 * ε₂ * n) :=
              mul_le_mul hk2_le_25n hfac (by positivity) (by positivity)
        _ = (100 * Real.exp 1 * ε₂) * n ^ 2 := by ring
        _ ≤ (100 * Real.exp 1 * ε₂) * Real.exp (C₃ * u) :=
              mul_le_mul_of_nonneg_left hn2_le_exp (by positivity)
    have hpoly100 : (100 * Real.exp 1 * ε₂) * Real.exp (-C₃ * u) ≤ 1 := by
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      have h100_le : 100 * Real.exp 1 * ε₂ ≤
          (100 * Real.exp 1 * ε₂) * u ^ 2 + 25 * u + 2 := by
        have : (100 * Real.exp 1 * ε₂) * 1 ≤ (100 * Real.exp 1 * ε₂) * u ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (by positivity)
        linarith
      rw [← hpoly_base] at h100_le
      exact (mul_le_mul_of_nonneg_right h100_le (Real.exp_nonneg _)).trans hdist.le
    calc
      ((k * k : ℕ) : ℝ) * (2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2) *
          Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2))
        = (((k * k : ℕ) : ℝ) * (2 * Real.exp 1 * (2 * ε₂ * n * r ^ 2))) *
            Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2) := by ring
      _ ≤ ((100 * Real.exp 1 * ε₂) * Real.exp (C₃ * u)) * Real.exp (-4 * C₃ * u) :=
            mul_le_mul hfront hexp1_le (Real.exp_nonneg _) (by positivity)
      _ ≤ ((100 * Real.exp 1 * ε₂) * Real.exp (-C₃ * u)) * Real.exp (-2 * C₃ * u) := by
            rw [mul_assoc, ← Real.exp_add, mul_assoc (100 * Real.exp 1 * ε₂), ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ 1 * Real.exp (-2 * C₃ * u) := mul_le_mul_of_nonneg_right hpoly100 (Real.exp_nonneg _)
      _ = Real.exp (-2 * C₃ * u) := one_mul _
  have hterm2 : ((k * k - 1 : ℕ) : ℝ) * Real.exp (-p * (ε₁ * n * r ^ 2 / 100) ^ 2) ≤
      Real.exp (-2 * C₃ * u) := by
    have h25_exp : ((k * k - 1 : ℕ) : ℝ) ≤ 25 * Real.exp (C₃ * u) := by linarith
    have h25u : (25 : ℝ) ≤ (100 * Real.exp 1 * ε₂) * u ^ 2 + 25 * u + 2 := by
      have : 0 ≤ (100 * Real.exp 1 * ε₂) * u ^ 2 := by positivity
      linarith
    rw [← hpoly_base] at h25u
    have hpoly25 : 25 * Real.exp (-C₃ * u) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h25u (Real.exp_nonneg _)).trans hdist.le
    calc
      ((k * k - 1 : ℕ) : ℝ) * Real.exp (-p * (ε₁ * n * r ^ 2 / 100) ^ 2)
        ≤ (25 * Real.exp (C₃ * u)) * Real.exp (-4 * C₃ * u) :=
            mul_le_mul h25_exp hexp2_le (Real.exp_nonneg _) (by positivity)
      _ = (25 * Real.exp (-C₃ * u)) * Real.exp (-2 * C₃ * u) := by
            have hexp : Real.exp (C₃ * u) * Real.exp (-4 * C₃ * u) =
                Real.exp (-C₃ * u) * Real.exp (-2 * C₃ * u) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            calc
              (25 * Real.exp (C₃ * u)) * Real.exp (-4 * C₃ * u)
                = 25 * (Real.exp (C₃ * u) * Real.exp (-4 * C₃ * u)) := by ring
              _ = 25 * (Real.exp (-C₃ * u) * Real.exp (-2 * C₃ * u)) := by rw [hexp]
              _ = (25 * Real.exp (-C₃ * u)) * Real.exp (-2 * C₃ * u) := by ring
      _ ≤ 1 * Real.exp (-2 * C₃ * u) :=
            mul_le_mul_of_nonneg_right hpoly25 (Real.exp_nonneg _)
      _ = Real.exp (-2 * C₃ * u) := one_mul _
  have h3le : (3 : ℝ) ≤ (100 * Real.exp 1 * ε₂) * u ^ 2 + 25 * u + 2 := by
    have : 0 ≤ (100 * Real.exp 1 * ε₂) * u ^ 2 := by positivity
    linarith
  rw [← hpoly_base] at h3le
  exact ⟨by linarith, (mul_le_mul_of_nonneg_right h3le (Real.exp_nonneg _)).trans hdist.le⟩

private lemma tendsto_poly_mul_exp_neg {ε₂ C₃ : ℝ} (hε₂_nn : 0 ≤ ε₂) (hC₃ : 0 < C₃) :
    Tendsto (fun u : ℝ ↦
      (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-C₃ * u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ 2 * Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 := h1.comp (Tendsto.const_mul_atTop hC₃ tendsto_id)
    have hscale : Tendsto (fun u : ℝ ↦ (C₃ ^ 2)⁻¹ * ((C₃ * u) ^ 2 * Real.exp (-(C₃ * u))))
        atTop (𝓝 ((C₃ ^ 2)⁻¹ * 0)) := h2.const_mul (C₃ ^ 2)⁻¹
    rw [mul_zero] at hscale
    refine hscale.congr fun u ↦ ?_
    have hneg : -(C₃ * u) = -C₃ * u := by ring
    rw [hneg]
    field_simp [hC₃.ne']
  have hdom : ∀ᶠ u : ℝ in atTop,
      0 ≤ (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u) ∧
      (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u) ≤
        (100 * Real.exp 1 * ε₂ + 27) * (u ^ 2 * Real.exp (-C₃ * u)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 ≤ u := zero_le_one.trans hu
    refine ⟨by positivity, ?_⟩
    have hu_le : u ≤ u ^ 2 := by nlinarith
    have h1_le : (1 : ℝ) ≤ u ^ 2 := by nlinarith
    have hcoeff : 25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2 ≤
        (100 * Real.exp 1 * ε₂ + 27) * u ^ 2 := by
      have hrew : 25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) =
          100 * Real.exp 1 * ε₂ * u ^ 2 := by ring
      nlinarith
    calc
      (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u)
        ≤ ((100 * Real.exp 1 * ε₂ + 27) * u ^ 2) * Real.exp (-C₃ * u) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
      _ = (100 * Real.exp 1 * ε₂ + 27) * (u ^ 2 * Real.exp (-C₃ * u)) := by ring
  have hpow_mul : Tendsto (fun u : ℝ ↦
      (100 * Real.exp 1 * ε₂ + 27) * (u ^ 2 * Real.exp (-C₃ * u))) atTop (𝓝 0) := by
    simpa using hpow.const_mul (100 * Real.exp 1 * ε₂ + 27)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_mul
    (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)

private lemma eventTot_arith_bounds {ε₁ ε₂ C₁ C₃ M n r p u : ℝ} {k : ℕ}
    (hε₁ : 0 < ε₁) (hε₂_nn : 0 ≤ ε₂) (hC₃ : 0 < C₃)
    (hC₃_1 : C₃ ≤ C₁ / 2) (hC₃_2 : C₃ ≤ ε₁ / 800)
    (hM1 : 1 ≤ M) (hM_400 : 400 / ε₁ ≤ M) (hM_8 : 8 / C₃ ≤ M)
    (hn1 : 1 ≤ n) (hlog2 : 2 ≤ Real.log n) (hnrp : M * Real.log n ≤ u)
    (hu_eq : u = n * r ^ 2 * p) (hr0 : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hk_pos : (0 : ℝ) < k)
    (hinv : r / 5 < 1 / (k : ℝ) ∧ 1 / (k : ℝ) < r / 4)
    (hdist : (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u) < 1) :
    (2 ≤ ε₁ * n * r ^ 2 / 100) ∧
    (Real.exp 1 * (2 * ε₂ * n * r ^ 2) * p *
      Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2) ≤ 1 / 2) ∧
    (Real.exp (-C₁ * n * r ^ 2) ≤ Real.exp (-2 * C₃ * u)) ∧
    (((k * k : ℕ) : ℝ) ≤ 25 * n) ∧
    (2 * Real.log n ≤ C₃ * u) ∧
    (2 ≤ u) := by
  have hlog0 : 0 ≤ Real.log n := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_400
  have hu_ge_2 : 2 ≤ u := by nlinarith
  have hu_le_nr2 : u ≤ n * r ^ 2 := by
    rw [hu_eq]
    nlinarith [show 0 ≤ n * r ^ 2 by positivity]
  have hcard2 : 2 ≤ ε₁ * n * r ^ 2 / 100 := by
    have h1 : 800 ≤ ε₁ * u := by
      have hdiv0 : 400 ≤ M * ε₁ := (div_le_iff₀ hε₁).mp hM_400
      have hM_le_u : M * 2 ≤ u := by nlinarith
      nlinarith [mul_comm ε₁ M]
    have h2 : ε₁ * u ≤ ε₁ * (n * r ^ 2) := mul_le_mul_of_nonneg_left hu_le_nr2 hε₁.le
    linarith [show ε₁ * (n * r ^ 2) = ε₁ * n * r ^ 2 by ring]
  have hsmall : Real.exp 1 * (2 * ε₂ * n * r ^ 2) * p *
      Real.exp (-((ε₁ * n * r ^ 2 / 100) * p) / 2) ≤ 1 / 2 := by
    have h1 : Real.exp 1 * (2 * ε₂ * n * r ^ 2) * p = 2 * Real.exp 1 * ε₂ * u := by
      rw [hu_eq]; ring
    have h2 : -((ε₁ * n * r ^ 2 / 100) * p) / 2 = -(ε₁ / 200) * u := by
      rw [hu_eq]; ring
    rw [h1, h2]
    have hexp_le :
        Real.exp (-(ε₁ / 200) * u) ≤ Real.exp (-2 * C₃ * u) * Real.exp (-2 * C₃ * u) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hexp_mon : Real.exp (-2 * C₃ * u) ≤ Real.exp (-C₃ * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hterm : 2 * Real.exp 1 * ε₂ * u ≤
        (25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) / 2 := by
      have hprod : 1 * (4 * Real.exp 1 * ε₂ * u) ≤ (25 * u) * (4 * Real.exp 1 * ε₂ * u) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hrew : 25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) =
          (25 * u) * (4 * Real.exp 1 * ε₂ * u) := by ring
      linarith
    have hpoly_le : (2 * Real.exp 1 * ε₂ * u) * Real.exp (-2 * C₃ * u) ≤ 1 / 2 := by
      calc
        (2 * Real.exp 1 * ε₂ * u) * Real.exp (-2 * C₃ * u)
          ≤ ((25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) / 2) *
              Real.exp (-C₃ * u) :=
              mul_le_mul hterm hexp_mon (Real.exp_nonneg _) (by positivity)
        _ = ((25 * u * (2 * Real.exp 1 * (2 * ε₂ * u)) + 25 * u + 2) * Real.exp (-C₃ * u)) / 2 := by
              ring
        _ ≤ 1 / 2 := by linarith
    calc
      2 * Real.exp 1 * ε₂ * u * Real.exp (-(ε₁ / 200) * u)
        ≤ 2 * Real.exp 1 * ε₂ * u * (Real.exp (-2 * C₃ * u) * Real.exp (-2 * C₃ * u)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((2 * Real.exp 1 * ε₂ * u) * Real.exp (-2 * C₃ * u)) * Real.exp (-2 * C₃ * u) := by ring
      _ ≤ (1 / 2) * 1 :=
            mul_le_mul hpoly_le (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_nonneg _)
              (by norm_num)
      _ = 1 / 2 := mul_one _
  have hvert_le : Real.exp (-C₁ * n * r ^ 2) ≤ Real.exp (-2 * C₃ * u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hk2_le_25n : ((k * k : ℕ) : ℝ) ≤ 25 * n := by
    push_cast
    have hk_le : (k : ℝ) ≤ 5 / r := by
      have h1 : r * (k : ℝ) < 5 := by
        have h := (div_lt_div_iff₀ (by norm_num) hk_pos).mp hinv.1
        linarith
      exact (le_div_iff₀ hr0).mpr (by linarith)
    have h1 : (k : ℝ) * r ≤ 5 := (le_div_iff₀ hr0).mp hk_le
    have hkkr : ((k : ℝ) * r) ^ 2 ≤ 25 := by
      have hkr0 : 0 ≤ (k : ℝ) * r := by positivity
      calc
        ((k : ℝ) * r) ^ 2 ≤ (5 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
        _ = 25 := by norm_num
    have hk2_r2 : (k : ℝ) * (k : ℝ) * r ^ 2 ≤ 25 := by
      linarith [show (k : ℝ) * (k : ℝ) * r ^ 2 = ((k : ℝ) * r) ^ 2 by ring]
    have hmul : (k : ℝ) * (k : ℝ) * 1 ≤ (k : ℝ) * (k : ℝ) * (n * r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hmul2 : ((k : ℝ) * (k : ℝ) * r ^ 2) * n ≤ 25 * n :=
      mul_le_mul_of_nonneg_right hk2_r2 (by linarith)
    linarith [show (k : ℝ) * (k : ℝ) * (n * r ^ 2) =
      ((k : ℝ) * (k : ℝ) * r ^ 2) * n by ring]
  have hlog_le_c3u : 2 * Real.log n ≤ C₃ * u := by
    have h1 : (8 / C₃) * Real.log n ≤ u := (mul_le_mul_of_nonneg_right hM_8 hlog0).trans hnrp
    have hmul := mul_le_mul_of_nonneg_left h1 hC₃.le
    rw [← mul_assoc, mul_div_cancel₀ (8 : ℝ) hC₃.ne'] at hmul
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hlog0).trans hmul
  exact ⟨hcard2, hsmall, hvert_le, hk2_le_25n, hlog_le_c3u, hu_ge_2⟩

/-- Exponential tail bound for `(eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ` (`\eqref{e_tot_est}`). -/
theorem exists_const_measureReal_compl_eventTot_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ C₃ > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {Vdel : Set (Fin n)}, Vdel.ncard ≤ 2 →
      (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ≤
        Real.exp (-C₃ * (n : ℝ) * r ^ 2 * p) := by
  obtain ⟨C₁, hC₁, M₁, hM₁, N₁, hvert⟩ := exists_const_measureReal_compl_eventVert_le hε₁
  have hε₂_nn : 0 ≤ ε₂ := hε₁.le.trans hε₂
  obtain ⟨C₃, hC₃, hC₃_1, hC₃_2⟩ : ∃ C₃ > 0, C₃ ≤ C₁ / 2 ∧ C₃ ≤ ε₁ / 800 :=
    ⟨min (C₁ / 2) (ε₁ / 800), lt_min (half_pos hC₁) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M₀, hM₀_1, hM₀_2, hM₀_3⟩ : ∃ M₀ : ℝ, M₁ ≤ M₀ ∧ 400 / ε₁ ≤ M₀ ∧ 8 / C₃ ≤ M₀ :=
    ⟨max M₁ (max (400 / ε₁) (8 / C₃)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hM₀ : 1 ≤ M₀ := hM₁.trans hM₀_1
  obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp (tendsto_poly_mul_exp_neg hε₂_nn hC₃) 1 zero_lt_one
  obtain ⟨N₂, hN₂_4, hN₂_N1, hN₂_exp⟩ :
      ∃ N₂ : ℕ, 4 ≤ N₂ ∧ N₁ ≤ N₂ ∧ Nat.ceil (Real.exp (max U₀ 2)) + 1 ≤ N₂ :=
    ⟨max 4 (max N₁ (Nat.ceil (Real.exp (max U₀ 2)) + 1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨C₃, hC₃, M₀, hM₀, N₂, ?_⟩
  intro n hn μX hX μW _ r p hr0 hr1 hp0 hp1 M hM hnrp Vdel hVdel
  have hn4 : 4 ≤ n := hN₂_4.trans hn
  have hnN1 : N₁ ≤ n := hN₂_N1.trans hn
  have hn_exp : Nat.ceil (Real.exp (max U₀ 2)) + 1 ≤ n := hN₂_exp.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : max U₀ 2 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have hceil : Real.exp (max U₀ 2) ≤ (Nat.ceil (Real.exp (max U₀ 2)) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (Real.exp (max U₀ 2)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn_exp
    push_cast at hcast
    linarith
  obtain ⟨u, hu_eq⟩ : ∃ u : ℝ, u = (n : ℝ) * r ^ 2 * p := ⟨_, rfl⟩
  rw [← hu_eq] at hnrp
  have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
  have hu_ge_log : Real.log (n : ℝ) ≤ u := by
    have hlog0 : 0 ≤ Real.log (n : ℝ) :=
      le_trans (le_trans (by norm_num) (le_max_right U₀ 2)) hlog_ge
    nlinarith [hM₀.trans hM]
  have hdist := hU₀ u ((le_max_left U₀ 2).trans (hlog_ge.trans hu_ge_log))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = gridSideCount r := ⟨_, rfl⟩
  have hk : 0 < k := by rw [hk_eq]; have := four_le_gridSideCount hr0 hr1; omega
  have hinv := inv_gridSideCount_bounds hr0 hr1
  rw [← hk_eq] at hinv
  obtain ⟨hcard2, hsmall, hvert_le, hk2_le_25n, hlog_le_c3u, hu_ge_2⟩ :=
    eventTot_arith_bounds hε₁ hε₂_nn hC₃ hC₃_1 hC₃_2 (hM₀.trans hM)
      (hM₀_2.trans hM) (hM₀_3.trans hM)
      (by exact_mod_cast (by omega : 1 ≤ n)) ((le_max_right U₀ 2).trans hlog_ge) hnrp
      hu_eq hr0 hp0 hp1 (Nat.cast_pos.mpr hk) hinv hdist
  have hsplit_set : (eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ⊆
      (eventVert r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ∪
      (eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩
        (eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel)ᶜ) := by
    intro ω hω
    by_cases hv : ω ∈ eventVert r hr0 hr1 ε₁ ε₂ Vdel
    · right
      refine ⟨hv, fun hcc ↦ hω ?_⟩
      exact ⟨⟨hv, hcc.1⟩, hcc.2⟩
    · exact Or.inl hv
  have hvert_est := hvert (μW := μW) hnN1 hX hr0 hr1 hp0 hp1 (hM₀_1.trans hM) (hu_eq ▸ hnrp) hVdel
  have := hX.isProb
  obtain ⟨B_slice, hB_eq⟩ : ∃ B_slice : ℝ, B_slice = ((k * k : ℕ) : ℝ) *
      (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) *
        Real.exp (-((ε₁ * (n : ℝ) * r ^ 2 / 100) * p) / 2)) +
    ((k * k - 1 : ℕ) : ℝ) *
      Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 100) ^ 2) := ⟨_, rfl⟩
  have hbad_le_B : (brggMeasure n p μX μW).real
      (eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩
        (eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel)ᶜ) ≤ B_slice := by
    rw [hB_eq, hk_eq]
    exact measureReal_vert_inter_not_con_cross_le hr0 hr1 hp0 hp1 hε₁ hε₂ hsmall hcard2
  have haux := exp_slice_bound_aux hε₁ hε₂_nn hC₃_2 hu_eq hu_ge_2
    (by exact_mod_cast (by omega : 1 ≤ n)) (by nlinarith) hcard2 hk2_le_25n hlog_le_c3u hdist
  rw [← hB_eq] at haux
  have hsplit_prob : (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ≤
      (brggMeasure n p μX μW).real (eventVert r hr0 hr1 ε₁ ε₂ Vdel)ᶜ +
        (brggMeasure n p μX μW).real
          (eventVert r hr0 hr1 ε₁ ε₂ Vdel ∩
            (eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel)ᶜ) :=
    (measureReal_mono hsplit_set (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hrew_final : -C₃ * (n : ℝ) * r ^ 2 * p = -C₃ * u := by rw [hu_eq]; ring
  rw [hrew_final]
  calc
    (brggMeasure n p μX μW).real (eventTot r hr0 hr1 ε₁ ε₂ Vdel)ᶜ
      ≤ Real.exp (-C₁ * (n : ℝ) * r ^ 2) + B_slice := by linarith
    _ ≤ Real.exp (-2 * C₃ * u) + 2 * Real.exp (-2 * C₃ * u) := by linarith [haux.1]
    _ = (3 * Real.exp (-C₃ * u)) * Real.exp (-C₃ * u) := by
          have hexp2 : Real.exp (-2 * C₃ * u) = Real.exp (-C₃ * u) * Real.exp (-C₃ * u) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp2]; ring
    _ ≤ 1 * Real.exp (-C₃ * u) := mul_le_mul_of_nonneg_right haux.2 (Real.exp_nonneg _)
    _ = Real.exp (-C₃ * u) := one_mul _

end ConnectivityEvents

end Papers.arxiv_2608_08529

end
