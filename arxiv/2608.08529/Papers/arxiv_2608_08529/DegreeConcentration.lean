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
# Vertex Degree Concentration, Edge Count Moments, and Tree Weight Integrability

This module formalizes the vertex degree concentration event `eventNei` (`\eqref{e_nei_est}`),
the handshaking edge-count moment bounds (`integral_edgeCount_sq_le` and
`integral_edgeCount_cube_le`), and measurability and integrability of `maxTreeWeight` from
Section 2 of Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With
Independent Edge Weights* (`arXiv:2608.08529v1`).

## Main declarations

* `Papers.arxiv_2608_08529.vertexDegree`, `Papers.arxiv_2608_08529.edgeCount`,
  `Papers.arxiv_2608_08529.sum_vertexDegree_eq_twice_edgeCount`,
  `Papers.arxiv_2608_08529.edgeCount_le_sq`.
* `Papers.arxiv_2608_08529.eventNei`, `Papers.arxiv_2608_08529.eventNeiXZ`,
  `Papers.arxiv_2608_08529.measurableSet_eventNei`,
  `Papers.arxiv_2608_08529.edgeCount_le_of_mem_eventNei`,
  `Papers.arxiv_2608_08529.exists_const_measureReal_compl_eventNei_le`.
* `Papers.arxiv_2608_08529.integral_edgeCount_sq_le`,
  `Papers.arxiv_2608_08529.integral_edgeCount_cube_le`.
* `Papers.arxiv_2608_08529.measurable_maxTreeWeight`,
  `Papers.arxiv_2608_08529.integrable_maxTreeWeight`.

## Source correspondence

* Section 2 proof of Theorem 1(b) (`\eqref{e_nei_est}`):
  `vertexDegree`, `edgeCount`, `eventNei`, `exists_const_measureReal_compl_eventNei_le`.
* Section 2 proof of Theorem 2 (`\eqref{hristova}` ff.):
  `integral_edgeCount_sq_le`, `integral_edgeCount_cube_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Vertex Degree Concentration `eventNei` and Edge Count Bounds -/

section DegreeConcentration

/-- Number of neighbors `N(u)` of vertex `u` in `brggGraph r X Z`. -/
@[expose] noncomputable def vertexDegree {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) (u : Fin n) : ℕ :=
  let _ := Classical.decRel (brggGraph r X Z).Adj
  ((brggGraph r X Z).neighborFinset u).card

/-- Definitional unfolding of `vertexDegree`. -/
theorem vertexDegree_def {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (u : Fin n) :
    vertexDegree r X Z u =
      let _ := Classical.decRel (brggGraph r X Z).Adj
      ((brggGraph r X Z).neighborFinset u).card :=
  rfl

/-- `vertexDegree r X Z u` counts vertices `v ≠ u` at distance `< r` with open edge `Z {u, v}`. -/
theorem vertexDegree_eq_card_filter {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (u : Fin n) :
    vertexDegree r X Z u =
      (Finset.univ.filter fun v : Fin n ↦
        ∃ huv : u ≠ v, dist (X u) (X v) < r ∧
          Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true).card := by
  classical
  rw [vertexDegree_def]
  dsimp only
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    brggGraph_adj]

/-- Total number of open edges `m_G` in `brggGraph r X Z`. -/
@[expose] noncomputable def edgeCount {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) : ℕ :=
  let _ := Classical.decPred fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
  (Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet).card

/-- `edgeCount r X Z` agrees with `(brggGraph r X Z).edgeFinset.card` for any `Fintype` instance
on `(brggGraph r X Z).edgeSet`. -/
theorem edgeCount_eq_edgeFinset_card {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) [Fintype (brggGraph r X Z).edgeSet] :
    edgeCount r X Z = (brggGraph r X Z).edgeFinset.card := by
  rw [edgeCount]
  symm
  refine Finset.card_bij (fun e he ↦ (⟨e,
    (brggGraph r X Z).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)⟩ : EdgeIdx n))
    ?_ ?_ ?_
  · intro e he
    let _ := Classical.decPred fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mp he⟩
  · intro e₁ _ e₂ _ h
    exact congrArg Subtype.val h
  · intro e he
    let _ := Classical.decPred fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
    rw [Finset.mem_filter] at he
    exact ⟨e.1, SimpleGraph.mem_edgeFinset.mpr he.2, rfl⟩

/-- Handshaking lemma: the sum of `vertexDegree` over all vertices equals `2 * edgeCount`. -/
theorem sum_vertexDegree_eq_twice_edgeCount {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) :
    ∑ u : Fin n, vertexDegree r X Z u = 2 * edgeCount r X Z := by
  classical
  rw [edgeCount_eq_edgeFinset_card]
  have hdeg : ∀ u : Fin n, vertexDegree r X Z u = (brggGraph r X Z).degree u := by
    intro u
    rw [vertexDegree_def]
    dsimp only
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simp_rw [hdeg]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges (brggGraph r X Z)

/-- The number of edges in `brggGraph r X Z` is at most `n.choose 2`. -/
theorem edgeCount_le_choose_two {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool) :
    edgeCount r X Z ≤ n.choose 2 := by
  rw [edgeCount]
  let _ := Classical.decPred fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, card_edgeIdx])

/-- The number of edges in `brggGraph r X Z` is at most `n ^ 2`. -/
theorem edgeCount_le_sq {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool) :
    edgeCount r X Z ≤ n ^ 2 := by
  refine (edgeCount_le_choose_two r X Z).trans ?_
  rw [Nat.choose_two_right]
  exact Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le n 1])

/-- Degree concentration event `E_nei` (`\eqref{e_nei_est}`): all vertices lie in the unit square
and every vertex has degree between `ε₁ * n * r^2 * p / 4` and `8 * ε₂ * n * r^2 * p`. -/
@[expose] def eventNei {n : ℕ} (r p ε₁ ε₂ : ℝ) : Set (BRGGSample n) :=
  {ω | (∀ v : Fin n, ω.1 v ∈ unitSquare) ∧
    ∀ u : Fin n,
      ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r ω.1 ω.2.1 u : ℝ) ∧
        (vertexDegree r ω.1 ω.2.1 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p}

/-- `(X, Z)`-coordinate projection of `eventNei`. -/
@[expose] def eventNeiXZ {n : ℕ} (r p ε₁ ε₂ : ℝ) : Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
  {xz | (∀ v : Fin n, xz.1 v ∈ unitSquare) ∧
    ∀ u : Fin n,
      ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
        (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p}

/-- Definitional unfolding of `eventNei`. -/
theorem eventNei_def {n : ℕ} (r p ε₁ ε₂ : ℝ) :
    eventNei r p ε₁ ε₂ =
      {ω | (∀ v : Fin n, ω.1 v ∈ unitSquare) ∧
        ∀ u : Fin n,
          ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r ω.1 ω.2.1 u : ℝ) ∧
            (vertexDegree r ω.1 ω.2.1 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p} :=
  rfl

/-- Definitional unfolding of `eventNeiXZ`. -/
theorem eventNeiXZ_def {n : ℕ} (r p ε₁ ε₂ : ℝ) :
    eventNeiXZ r p ε₁ ε₂ =
      {xz | (∀ v : Fin n, xz.1 v ∈ unitSquare) ∧
        ∀ u : Fin n,
          ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
            (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p} :=
  rfl

/-- Membership characterization for `eventNei`. -/
@[simp]
theorem mem_eventNei {n : ℕ} (r p ε₁ ε₂ : ℝ) (ω : BRGGSample n) :
    ω ∈ eventNei r p ε₁ ε₂ ↔
      (∀ v : Fin n, ω.1 v ∈ unitSquare) ∧
        ∀ u : Fin n,
          ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r ω.1 ω.2.1 u : ℝ) ∧
            (vertexDegree r ω.1 ω.2.1 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p :=
  Iff.rfl

/-- Measurability of `vertexDegree r xz.1 xz.2 u` in `(X, Z)` coordinates. -/
theorem measurable_vertexDegree (n : ℕ) (r : ℝ) (u : Fin n) :
    Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ vertexDegree r xz.1 xz.2 u := by
  let g : SimpleGraph (Fin n) → ℕ := fun G ↦
    let _ := Classical.decRel G.Adj
    (G.neighborFinset u).card
  have hcomp :
      (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ vertexDegree r xz.1 xz.2 u) =
      g ∘ (fun xz ↦ brggGraph r xz.1 xz.2) :=
    rfl
  rw [hcomp]
  have hgm : @Measurable (SimpleGraph (Fin n)) ℕ ⊤ _ g := fun _ _ ↦ trivial
  exact hgm.comp (measurable_brggGraph n r)

/-- Measurability of `eventNeiXZ` in `(X, Z)` coordinates. -/
theorem measurableSet_eventNei_xz (n : ℕ) (r p ε₁ ε₂ : ℝ) :
    MeasurableSet (eventNeiXZ (n := n) r p ε₁ ε₂) := by
  have h_deg : ∀ u : Fin n,
      MeasurableSet {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
        ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
          (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p} := by
    intro u
    have hm : Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
        (vertexDegree r xz.1 xz.2 u : ℝ) :=
      measurable_from_top.comp (measurable_vertexDegree n r u)
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have heq : eventNeiXZ (n := n) r p ε₁ ε₂ =
      (⋂ v : Fin n, (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ xz.1 v) ⁻¹' unitSquare) ∩
        (⋂ u : Fin n, {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
          ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
            (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p}) := by
    ext xz
    simp only [eventNeiXZ_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
  rw [heq]
  exact (MeasurableSet.iInter fun v : Fin n ↦
    ((measurable_pi_apply v).comp measurable_fst) measurableSet_unitSquare).inter
    (MeasurableSet.iInter h_deg)

/-- Measurability of `eventNei` on `BRGGSample n`. -/
theorem measurableSet_eventNei (n : ℕ) (r p ε₁ ε₂ : ℝ) :
    MeasurableSet (eventNei (n := n) r p ε₁ ε₂) := by
  have heq : eventNei (n := n) r p ε₁ ε₂ =
      (fun ω : BRGGSample n ↦ (ω.1, ω.2.1)) ⁻¹' eventNeiXZ (n := n) r p ε₁ ε₂ :=
    rfl
  rw [heq]
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurableSet_eventNei_xz n r p ε₁ ε₂)

/-- On `eventNei r p ε₁ ε₂`, the total edge count `m_G` satisfies
`m_G ≤ 4 * ε₂ * n^2 * r^2 * p` (and hence `≤ 8 * ε₂ * n^2 * r^2 * p`). -/
theorem edgeCount_le_of_mem_eventNei {n : ℕ} {r p ε₁ ε₂ : ℝ} {ω : BRGGSample n}
    (hω : ω ∈ eventNei r p ε₁ ε₂) :
    (edgeCount r ω.1 ω.2.1 : ℝ) ≤ 4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
  have hsum_nat := sum_vertexDegree_eq_twice_edgeCount r ω.1 ω.2.1
  have hsum_real : ∑ u : Fin n, (vertexDegree r ω.1 ω.2.1 u : ℝ) =
      2 * (edgeCount r ω.1 ω.2.1 : ℝ) := by
    exact_mod_cast hsum_nat
  have hle : ∑ u : Fin n, (vertexDegree r ω.1 ω.2.1 u : ℝ) ≤
      8 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
    calc
      ∑ u : Fin n, (vertexDegree r ω.1 ω.2.1 u : ℝ)
        ≤ ∑ _u : Fin n, 8 * ε₂ * (n : ℝ) * r ^ 2 * p :=
          Finset.sum_le_sum fun u _ ↦ (hω.2 u).2
      _ = 8 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

private noncomputable def edgeToNeighbor {n : ℕ} (u : Fin n)
    (v : {v : Fin n // v ≠ u}) : EdgeIdx n :=
  ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr v.2.symm⟩

private lemma injective_edgeToNeighbor {n : ℕ} (u : Fin n) :
    Function.Injective (edgeToNeighbor u) := by
  intro v₁ v₂ h
  have hs : s(u, v₁.1) = s(u, v₂.1) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp hs with ⟨_, hv⟩ | ⟨hu, _⟩
  · exact Subtype.ext hv
  · exact False.elim (v₂.2 hu.symm)

private def IsSimpleEvent {α : Type*} (E F : Set α) : Prop :=
  F = ∅ ∨ F = Set.univ ∨ F = E ∨ F = Eᶜ

private lemma isSimpleEvent_indicator_preimage {α : Type*} (E : Set α) (T : Set ℝ) :
    IsSimpleEvent E (E.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' T) := by
  by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T
  · right; left
    ext ω; by_cases hω : ω ∈ E <;> simp [hω, h0, h1]
  · right; right; right
    ext ω; by_cases hω : ω ∈ E <;> simp [hω, h0, h1]
  · right; right; left
    ext ω; by_cases hω : ω ∈ E <;> simp [hω, h0, h1]
  · left
    ext ω; by_cases hω : ω ∈ E <;> simp [hω, h0, h1]

private lemma iIndepFun_indicator_neighborEvent {n : ℕ} (u : Fin n)
    {μX : Measure Point2} [IsProbabilityMeasure μX] {p : ℝ} (x₀ : Point2) (r : ℝ) :
    let ι := {v : Fin n // v ≠ u}
    let P₁ : Measure (ι → Point2) := Measure.pi fun _ ↦ μX
    let P₂ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ ↦ bernoulliBoolMeasure p
    let E : ι → Set ((ι → Point2) × (EdgeIdx n → Bool)) := fun v ↦
      {X' | X' v ∈ Metric.ball x₀ r} ×ˢ {Z | Z (edgeToNeighbor u v) = true}
    iIndepFun (fun v ω ↦ (E v).indicator (fun _ ↦ (1 : ℝ)) ω) (P₁.prod P₂) := by
  intro ι P₁ P₂ E
  have hP₁_prob : IsProbabilityMeasure P₁ := by dsimp [P₁]; infer_instance
  have hP₂_prob : IsProbabilityMeasure P₂ := by dsimp [P₂]; infer_instance
  have hP_prob : IsProbabilityMeasure (P₁.prod P₂) := inferInstance
  have hEm : ∀ v : ι, MeasurableSet (E v) := fun v ↦ by
    change MeasurableSet (({X' : ι → Point2 | X' v ∈ Metric.ball x₀ r}) ×ˢ
      ((fun Z : EdgeIdx n → Bool ↦ Z (edgeToNeighbor u v)) ⁻¹' {true}))
    exact (measurable_pi_apply v Metric.isOpen_ball.measurableSet).prod
      (measurable_pi_apply (edgeToNeighbor u v) (measurableSet_singleton true))
  have hE_inter : ∀ t : Finset ι,
      (P₁.prod P₂) (⋂ v ∈ t, E v) = ∏ v ∈ t, (P₁.prod P₂) (E v) := by
    intro t
    have hsplit : (⋂ v ∈ t, E v) =
        ((t : Set ι).pi fun _ ↦ Metric.ball x₀ r) ×ˢ
          (((t.image (edgeToNeighbor u) : Finset (EdgeIdx n)) : Set (EdgeIdx n)).pi
            fun _ ↦ ({true} : Set Bool)) := by
      ext ⟨X', Z⟩
      simp only [E, Set.mem_iInter, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
        Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
        fun h v hv ↦ ⟨h.1 v hv, h.2 v hv⟩⟩
    rw [hsplit, Measure.prod_prod]
    have h1 : P₁ ((t : Set ι).pi fun _ ↦ Metric.ball x₀ r) =
        ∏ _v ∈ t, μX (Metric.ball x₀ r) := by
      dsimp [P₁]; rw [Measure.pi_pi_finset]
    have h2 : P₂ (((t.image (edgeToNeighbor u) : Finset (EdgeIdx n)) : Set (EdgeIdx n)).pi
        fun _ ↦ ({true} : Set Bool)) =
        ∏ _v ∈ t, bernoulliBoolMeasure p {true} := by
      dsimp [P₂]
      rw [Measure.pi_pi_finset, Finset.prod_image (injective_edgeToNeighbor u).injOn]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hEv : E v =
        ((({v} : Finset ι) : Set ι).pi fun _ ↦ Metric.ball x₀ r) ×ˢ
          ((({edgeToNeighbor u v} : Finset (EdgeIdx n)) : Set (EdgeIdx n)).pi
            fun _ ↦ ({true} : Set Bool)) := by
      ext ⟨X', Z⟩; simp [E]
    rw [hEv, Measure.prod_prod]
    dsimp [P₁, P₂]
    rw [Measure.pi_pi_finset, Measure.pi_pi_finset]
    simp
  have hind : ∀ (s t : Finset ι) {F : ι → Set ((ι → Point2) × (EdgeIdx n → Bool))},
      Disjoint t s →
      (∀ v ∈ s, IsSimpleEvent (E v) (F v)) →
      (∀ v ∈ s, MeasurableSet (F v)) →
      (P₁.prod P₂) ((⋂ v ∈ t, E v) ∩ ⋂ v ∈ s, F v) =
        (∏ v ∈ t, (P₁.prod P₂) (E v)) * ∏ v ∈ s, (P₁.prod P₂) (F v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro t F _ _ _
      simp [hE_inter t]
    | @insert b s hb ih =>
      intro t F hdisj hsimp hFm
      have hb_not_t : b ∉ t := (Finset.disjoint_insert_right.mp hdisj).1
      have hdisj' : Disjoint t s := (Finset.disjoint_insert_right.mp hdisj).2
      have hsimp_s : ∀ v ∈ s, IsSimpleEvent (E v) (F v) :=
        fun v hv ↦ hsimp v (Finset.mem_insert_of_mem hv)
      have hFm_s : ∀ v ∈ s, MeasurableSet (F v) :=
        fun v hv ↦ hFm v (Finset.mem_insert_of_mem hv)
      have hbi : (⋂ v ∈ insert b s, F v) = F b ∩ ⋂ v ∈ s, F v := by
        ext ω; simp [Finset.mem_insert]
      rw [hbi, Finset.prod_insert hb]
      rcases hsimp b (Finset.mem_insert_self b s) with hFb | hFb | hFb | hFb
      · simp [hFb]
      · simp [hFb, measure_univ, ih t hdisj' hsimp_s hFm_s]
      · have hrew : (⋂ v ∈ t, E v) ∩ (E b ∩ ⋂ v ∈ s, F v) =
            (⋂ v ∈ insert b t, E v) ∩ ⋂ v ∈ s, F v := by
          ext ω; simp [Finset.mem_insert]; tauto
        rw [hFb, hrew, ih (insert b t) (Finset.disjoint_insert_left.mpr ⟨hb, hdisj'⟩)
          hsimp_s hFm_s, Finset.prod_insert hb_not_t]
        ring
      · rw [hFb]
        set I := (⋂ v ∈ t, E v) ∩ ⋂ v ∈ s, F v
        have hIm : MeasurableSet I :=
          (MeasurableSet.biInter (Finset.countable_toSet t) fun v _ ↦ hEm v).inter
            (MeasurableSet.biInter (Finset.countable_toSet s) fun v hv ↦ hFm_s v hv)
        have hdiff_eq : (⋂ v ∈ t, E v) ∩ ((E b)ᶜ ∩ ⋂ v ∈ s, F v) = I \ (I ∩ E b) := by
          ext ω; simp only [I, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
        have hIE_eq : I ∩ E b = (⋂ v ∈ insert b t, E v) ∩ ⋂ v ∈ s, F v := by
          ext ω; simp [I, Finset.mem_insert]; tauto
        rw [hdiff_eq, measure_sdiff Set.inter_subset_left (hIm.inter (hEm b)).nullMeasurableSet
          (measure_ne_top _ _), hIE_eq, ih t hdisj' hsimp_s hFm_s,
          ih (insert b t) (Finset.disjoint_insert_left.mpr ⟨hb, hdisj'⟩) hsimp_s hFm_s,
          Finset.prod_insert hb_not_t, prob_compl_eq_one_sub (hEm b)]
        have hPt_ne : (∏ v ∈ t, (P₁.prod P₂) (E v)) ≠ ⊤ :=
          ENNReal.prod_ne_top fun v _ ↦ measure_ne_top _ _
        have hPs_ne : (∏ v ∈ s, (P₁.prod P₂) (F v)) ≠ ⊤ :=
          ENNReal.prod_ne_top fun v _ ↦ measure_ne_top _ _
        calc
          (∏ v ∈ t, (P₁.prod P₂) (E v)) * ∏ v ∈ s, (P₁.prod P₂) (F v) -
              (P₁.prod P₂) (E b) * (∏ v ∈ t, (P₁.prod P₂) (E v)) *
                ∏ v ∈ s, (P₁.prod P₂) (F v)
            = (∏ v ∈ t, (P₁.prod P₂) (E v)) *
                (1 * ∏ v ∈ s, (P₁.prod P₂) (F v) -
                  (P₁.prod P₂) (E b) * ∏ v ∈ s, (P₁.prod P₂) (F v)) := by
                rw [ENNReal.mul_sub (fun _ _ ↦ hPt_ne), one_mul]
                congr 1
                ring
          _ = (∏ v ∈ t, (P₁.prod P₂) (E v)) *
                ((1 - (P₁.prod P₂) (E b)) * ∏ v ∈ s, (P₁.prod P₂) (F v)) := by
                rw [ENNReal.sub_mul (fun _ _ ↦ hPs_ne)]
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have h1 := hind s ∅ (F := fun v ↦ (E v).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' sets v)
    (Finset.disjoint_empty_left s)
    (fun v _ ↦ isSimpleEvent_indicator_preimage (E v) (sets v))
    (fun v hv ↦ ((measurable_one.indicator (hEm v)) (hsets v hv)))
  simpa using h1

private noncomputable def insertVertexAt {n : ℕ} (u : Fin n) (x₀ : Point2)
    (X' : {v : Fin n // v ≠ u} → Point2) : Fin n → Point2 :=
  fun v ↦ if hv : v = u then x₀ else X' ⟨v, hv⟩

private lemma vertexDegree_insertVertexAt {n : ℕ} (r : ℝ) (u : Fin n) (x₀ : Point2)
    (X' : {v : Fin n // v ≠ u} → Point2) (Z : EdgeIdx n → Bool) :
    (vertexDegree r (insertVertexAt u x₀ X') Z u : ℝ) =
      ∑ v : {v : Fin n // v ≠ u},
        ({X' : {v : Fin n // v ≠ u} → Point2 | X' v ∈ Metric.ball x₀ r} ×ˢ
          {Z : EdgeIdx n → Bool | Z (edgeToNeighbor u v) = true}).indicator
          (fun _ ↦ (1 : ℝ)) (X', Z) := by
  classical
  rw [vertexDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  let e_sub : {v : Fin n // v ≠ u} ↪ Fin n := Function.Embedding.subtype _
  let g : Fin n → ℝ := fun v ↦
    if ∃ huv : u ≠ v, dist (insertVertexAt u x₀ X' u) (insertVertexAt u x₀ X' v) < r ∧
        Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true then 1 else 0
  have hsum_sub : (∑ v : {v : Fin n // v ≠ u}, g (e_sub v)) = ∑ v : Fin n, g v := by
    refine (Finset.sum_of_injOn (fun v ↦ e_sub v)
      (fun _ _ _ _ h ↦ e_sub.injective h)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v _ hv ↦ by
        have hvu : v = u := by
          by_contra hne
          exact hv ⟨⟨v, hne⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        subst hvu
        simp [g])
      (fun _ _ ↦ rfl))
  have hcast :
      (∑ x : Fin n,
        ((if ∃ huv : u ≠ x,
            dist (insertVertexAt u x₀ X' u) (insertVertexAt u x₀ X' x) < r ∧
              Z ⟨s(u, x), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true then (1 : ℕ) else 0 : ℕ) : ℝ)) =
      ∑ v : Fin n, g v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [g]
    split_ifs <;> norm_num
  rw [hcast, ← hsum_sub]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp [g, e_sub]
  have hxu : insertVertexAt u x₀ X' u = x₀ := dite_eq_left rfl
  have hxv : insertVertexAt u x₀ X' v.1 = X' v := dite_eq_right v.2
  by_cases hmem : X' v ∈ Metric.ball x₀ r ∧ Z (edgeToNeighbor u v) = true
  · have hcond : ∃ huv : u ≠ v.1,
        dist (insertVertexAt u x₀ X' u) (insertVertexAt u x₀ X' v.1) < r ∧
          Z ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true := by
      refine ⟨v.2.symm, ?_, hmem.2⟩
      rw [hxu, hxv, _root_.dist_comm]
      exact Metric.mem_ball.mp hmem.1
    rw [ite_eq_left hcond, Set.indicator_of_mem hmem]
  · have hcond : ¬ ∃ huv : u ≠ v.1,
        dist (insertVertexAt u x₀ X' u) (insertVertexAt u x₀ X' v.1) < r ∧
          Z ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true := by
      rintro ⟨_, hd, hz⟩
      rw [hxu, hxv, _root_.dist_comm] at hd
      exact hmem ⟨Metric.mem_ball.mpr hd, hz⟩
    rw [ite_eq_right hcond, Set.indicator_of_notMem hmem]

private lemma measureReal_slice_degree_bad_le {n : ℕ} (hn : 4 ≤ n)
    {μX : Measure Point2} {ε₁ ε₂ : ℝ} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (u : Fin n) {x₀ : Point2} (hx₀ : x₀ ∈ unitSquare) :
    let ι := {v : Fin n // v ≠ u}
    let P₁ : Measure (ι → Point2) := Measure.pi fun _ ↦ μX
    let P₂ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ ↦ bernoulliBoolMeasure p
    (P₁.prod P₂).real {xz' : (ι → Point2) × (EdgeIdx n → Bool) |
      ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤
          (vertexDegree r (insertVertexAt u x₀ xz'.1) xz'.2 u : ℝ) ∧
        (vertexDegree r (insertVertexAt u x₀ xz'.1) xz'.2 u : ℝ) ≤
          8 * ε₂ * (n : ℝ) * r ^ 2 * p)} ≤
      2 * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := by
  intro ι P₁ P₂
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hP₁_prob : IsProbabilityMeasure P₁ := by dsimp [P₁]; infer_instance
  have hP₂_prob : IsProbabilityMeasure P₂ := by dsimp [P₂]; infer_instance
  let P_u : Measure ((ι → Point2) × (EdgeIdx n → Bool)) := P₁.prod P₂
  let E : ι → Set ((ι → Point2) × (EdgeIdx n → Bool)) := fun v ↦
    {X' | X' v ∈ Metric.ball x₀ r} ×ˢ {Z | Z (edgeToNeighbor u v) = true}
  have hEm : ∀ v : ι, MeasurableSet (E v) := fun v ↦ by
    change MeasurableSet (({X' : ι → Point2 | X' v ∈ Metric.ball x₀ r}) ×ˢ
      ((fun Z : EdgeIdx n → Bool ↦ Z (edgeToNeighbor u v)) ⁻¹' {true}))
    exact (measurable_pi_apply v Metric.isOpen_ball.measurableSet).prod
      (measurable_pi_apply (edgeToNeighbor u v) (measurableSet_singleton true))
  let S : ι → (ι → Point2) × (EdgeIdx n → Bool) → ℝ := fun v ω ↦
    (E v).indicator (fun _ ↦ (1 : ℝ)) ω
  have h_indep : iIndepFun S P_u := iIndepFun_indicator_neighborEvent u x₀ r
  have hS_meas : ∀ v : ι, Measurable (S v) := fun v ↦ measurable_one.indicator (hEm v)
  have h01 : ∀ v : ι, ∀ᵐ ω ∂P_u, S v ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hω : ω ∈ E v <;> simp [S, hω]
  have hmean_each : ∀ v : ι, ∫ ω, S v ω ∂P_u = μX.real (Metric.ball x₀ r) * p := by
    intro v
    dsimp [S, P_u]
    rw [integral_indicator_const (1 : ℝ) (hEm v), smul_eq_mul, mul_one, measureReal_def]
    have hE_eq : E v = {X' : ι → Point2 | X' v ∈ Metric.ball x₀ r} ×ˢ
        {Z : EdgeIdx n → Bool | Z (edgeToNeighbor u v) = true} := rfl
    rw [hE_eq, Measure.prod_prod]
    have h1 : P₁ {X' : ι → Point2 | X' v ∈ Metric.ball x₀ r} = μX (Metric.ball x₀ r) := by
      have hpi : {X' : ι → Point2 | X' v ∈ Metric.ball x₀ r} =
          ((({v} : Finset ι) : Set ι).pi fun _ ↦ Metric.ball x₀ r) := by
        ext X'; simp
      dsimp [P₁]
      rw [hpi, Measure.pi_pi_finset]
      simp
    have h2 : P₂ {Z : EdgeIdx n → Bool | Z (edgeToNeighbor u v) = true} =
        bernoulliBoolMeasure p {true} := by
      have hpi : {Z : EdgeIdx n → Bool | Z (edgeToNeighbor u v) = true} =
          ((({edgeToNeighbor u v} : Finset (EdgeIdx n)) : Set (EdgeIdx n)).pi
            fun _ ↦ ({true} : Set Bool)) := by
        ext Z; simp
      dsimp [P₂]
      rw [hpi, Measure.pi_pi_finset]
      simp
    rw [h1, h2, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      bernoulliBoolMeasure_real_true hp0.le hp1]
  have hcard_ι : Fintype.card ι = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  set θ : ℝ := ∑ v : ι, ∫ ω, S v ω ∂P_u
  have hθ_eq : θ = ((n - 1 : ℕ) : ℝ) * (μX.real (Metric.ball x₀ r) * p) := by
    simp [θ, hmean_each, hcard_ι]
  have hball := hX.measureReal_ball_bounds hx₀ hr0 hr1
  have hε₁ : 0 < ε₁ := hX.ε₁_pos
  have hε₂ : 0 < ε₂ := hε₁.trans_le hX.ε₁_le_ε₂
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hθ_lo : (3 / 8 : ℝ) * ε₁ * (n : ℝ) * r ^ 2 * p ≤ θ := by
    have hn34 : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by linarith
    have hmul1 : (3 / 4 : ℝ) * (n : ℝ) * ((ε₁ * r ^ 2 / 2) * p) ≤
        ((n - 1 : ℕ) : ℝ) * (μX.real (Metric.ball x₀ r) * p) :=
      mul_le_mul hn34 (mul_le_mul_of_nonneg_right hball.1 hp0.le) (by positivity)
        (Nat.cast_nonneg _)
    linarith [show (3 / 8 : ℝ) * ε₁ * (n : ℝ) * r ^ 2 * p =
      (3 / 4 : ℝ) * (n : ℝ) * ((ε₁ * r ^ 2 / 2) * p) by ring]
  have hθ_hi : θ ≤ 4 * ε₂ * (n : ℝ) * r ^ 2 * p := by
    have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
    have hmul2 : ((n - 1 : ℕ) : ℝ) * (μX.real (Metric.ball x₀ r) * p) ≤
        (n : ℝ) * ((4 * ε₂ * r ^ 2) * p) :=
      mul_le_mul hn_le (mul_le_mul_of_nonneg_right hball.2 hp0.le)
        (mul_nonneg measureReal_nonneg hp0.le) (Nat.cast_nonneg _)
    linarith [show (n : ℝ) * ((4 * ε₂ * r ^ 2) * p) = 4 * ε₂ * (n : ℝ) * r ^ 2 * p by ring]
  have hsub : {xz' : (ι → Point2) × (EdgeIdx n → Bool) |
      ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤
          (vertexDegree r (insertVertexAt u x₀ xz'.1) xz'.2 u : ℝ) ∧
        (vertexDegree r (insertVertexAt u x₀ xz'.1) xz'.2 u : ℝ) ≤
          8 * ε₂ * (n : ℝ) * r ^ 2 * p)} ⊆
      {xz' | θ * (1 / 3 : ℝ) ≤ |∑ v : ι, S v xz' - θ|} := by
    intro xz' hbad
    simp only [Set.mem_ofPred_eq] at hbad ⊢
    rw [vertexDegree_insertVertexAt] at hbad
    change ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ ∑ v : ι, S v xz' ∧
      ∑ v : ι, S v xz' ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p) at hbad
    have hprod0 : 0 ≤ ε₂ * (n : ℝ) * r ^ 2 * p := by positivity
    rw [le_abs]
    by_cases hlow : ∑ v : ι, S v xz' < ε₁ * (n : ℝ) * r ^ 2 * p / 4
    · right; linarith
    · push Not at hlow
      have hhi : 8 * ε₂ * (n : ℝ) * r ^ 2 * p < ∑ v : ι, S v xz' := by
        by_contra hle; push Not at hle; exact hbad ⟨hlow, hle⟩
      left; linarith
  have hconc := measureReal_abs_sum_sub_ge_le h_indep hS_meas h01
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
  have hexp_mono : 2 * Real.exp (-((1 / 3 : ℝ) ^ 2 / 4) * θ) ≤
      2 * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := by
    have harg : -((1 / 3 : ℝ) ^ 2 / 4) * θ ≤ -(ε₁ / 96) * (n : ℝ) * r ^ 2 * p := by
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
  exact (measureReal_mono hsub (measure_ne_top P_u _)).trans (hconc.trans hexp_mono)

private noncomputable def splitXZAtEquiv {n : ℕ} (u : Fin n) :
    ((Fin n → Point2) × (EdgeIdx n → Bool)) ≃ᵐ
      Point2 × (({v : Fin n // v ≠ u} → Point2) × (EdgeIdx n → Bool)) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Point2) (Equiv.sumCompl (· = u))).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : {v : Fin n // v = u} ⊕ {v : Fin n // v ≠ u} ↦ Point2)).trans
      ((MeasurableEquiv.piUnique (fun _ : {v : Fin n // v = u} ↦ Point2)).prodCongr
        (MeasurableEquiv.refl _)))).prodCongr (MeasurableEquiv.refl _) |>.trans
    MeasurableEquiv.prodAssoc

private lemma splitXZAtEquiv_fst {n : ℕ} (u : Fin n) (X : Fin n → Point2) (Z : EdgeIdx n → Bool) :
    (splitXZAtEquiv u (X, Z)).1 = X u :=
  rfl

private lemma insertVertexAt_splitXZAtEquiv {n : ℕ} (u : Fin n) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) :
    insertVertexAt u (splitXZAtEquiv u (X, Z)).1 (splitXZAtEquiv u (X, Z)).2.1 = X := by
  funext v
  rw [splitXZAtEquiv_fst]
  by_cases hv : v = u
  · subst hv; simp [insertVertexAt]
  · rw [insertVertexAt, dite_eq_right hv]
    rfl

private lemma measurePreserving_splitXZAtEquiv {n : ℕ} (u : Fin n)
    (μX : Measure Point2) [IsProbabilityMeasure μX] (p : ℝ) :
    MeasurePreserving (splitXZAtEquiv u) (brggXZMeasure n p μX)
      (μX.prod ((Measure.pi fun _ : {v : Fin n // v ≠ u} ↦ μX).prod
        (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Point2) (Equiv.sumCompl (· = u))).symm
      (Measure.pi fun _ : Fin n ↦ μX)
      (Measure.pi fun _ : {v : Fin n // v = u} ⊕ {v : Fin n // v ≠ u} ↦ μX) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μX) (Equiv.sumCompl (· = u))).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : {v : Fin n // v = u} ⊕ {v : Fin n // v ≠ u} ↦ Point2))
      (Measure.pi fun _ : {v : Fin n // v = u} ⊕ {v : Fin n // v ≠ u} ↦ μX)
      ((Measure.pi fun _ : {v : Fin n // v = u} ↦ μX).prod
        (Measure.pi fun _ : {v : Fin n // v ≠ u} ↦ μX)) :=
    measurePreserving_sumPiEquivProdPi _
  have h3 : MeasurePreserving
      ((MeasurableEquiv.piUnique (fun _ : {v : Fin n // v = u} ↦ Point2)).prodCongr
        (MeasurableEquiv.refl ({v : Fin n // v ≠ u} → Point2)))
      ((Measure.pi fun _ : {v : Fin n // v = u} ↦ μX).prod
        (Measure.pi fun _ : {v : Fin n // v ≠ u} ↦ μX))
      (μX.prod (Measure.pi fun _ : {v : Fin n // v ≠ u} ↦ μX)) :=
    (measurePreserving_piUnique (fun _ : {v : Fin n // v = u} ↦ μX)).prod
      (MeasurePreserving.id _)
  have hX_split := (h1.trans h2).trans h3
  rw [brggXZMeasure_def, splitXZAtEquiv]
  exact (hX_split.prod (MeasurePreserving.id _)).trans
    (MeasureTheory.measurePreserving_prodAssoc _ _ _)

private lemma measureReal_single_vertex_degree_bad_le {n : ℕ} (hn : 4 ≤ n)
    {μX : Measure Point2} {ε₁ ε₂ : ℝ} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (u : Fin n) :
    (brggXZMeasure n p μX).real {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      xz.1 u ∈ unitSquare ∧
        ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
          (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p)} ≤
      2 * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := by
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  let ι := {v : Fin n // v ≠ u}
  let P₁ : Measure (ι → Point2) := Measure.pi fun _ ↦ μX
  let P₂ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ ↦ bernoulliBoolMeasure p
  let P_u : Measure ((ι → Point2) × (EdgeIdx n → Bool)) := P₁.prod P₂
  have hP_u_prob : IsProbabilityMeasure P_u := by dsimp [P_u, P₁, P₂]; infer_instance
  let B_target : Set (Point2 × ((ι → Point2) × (EdgeIdx n → Bool))) :=
    {q | q.1 ∈ unitSquare ∧
      ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤
          (vertexDegree r (insertVertexAt u q.1 q.2.1) q.2.2 u : ℝ) ∧
        (vertexDegree r (insertVertexAt u q.1 q.2.1) q.2.2 u : ℝ) ≤
          8 * ε₂ * (n : ℝ) * r ^ 2 * p)}
  have hBm : MeasurableSet B_target := by
    have hdeg_eq : (fun q : Point2 × ((ι → Point2) × (EdgeIdx n → Bool)) ↦
        (vertexDegree r (insertVertexAt u q.1 q.2.1) q.2.2 u : ℝ)) =
        fun q ↦ ∑ v : ι,
          ({q : Point2 × ((ι → Point2) × (EdgeIdx n → Bool)) |
              Dist.dist q.1 (q.2.1 v) < r ∧ q.2.2 (edgeToNeighbor u v) = true}).indicator
            (fun _ ↦ (1 : ℝ)) q := by
      ext q
      rw [vertexDegree_insertVertexAt]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hmem : q.2.1 v ∈ Metric.ball q.1 r ∧ q.2.2 (edgeToNeighbor u v) = true
      · have hmem' : Dist.dist q.1 (q.2.1 v) < r ∧ q.2.2 (edgeToNeighbor u v) = true :=
          ⟨by rw [_root_.dist_comm]; exact Metric.mem_ball.mp hmem.1, hmem.2⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : ¬ (Dist.dist q.1 (q.2.1 v) < r ∧ q.2.2 (edgeToNeighbor u v) = true) := by
          rintro ⟨hd, hz⟩
          exact hmem ⟨Metric.mem_ball.mpr (by rwa [_root_.dist_comm]), hz⟩
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    have hterm_m : ∀ v : ι, MeasurableSet
        {q : Point2 × ((ι → Point2) × (EdgeIdx n → Bool)) |
          Dist.dist q.1 (q.2.1 v) < r ∧ q.2.2 (edgeToNeighbor u v) = true} := by
      intro v
      have hdist : Measurable fun q : Point2 × ((ι → Point2) × (EdgeIdx n → Bool)) ↦
          Dist.dist q.1 (q.2.1 v) :=
        measurable_fst.dist ((measurable_pi_apply v).comp measurable_snd.fst)
      have hz : Measurable fun q : Point2 × ((ι → Point2) × (EdgeIdx n → Bool)) ↦
          q.2.2 (edgeToNeighbor u v) :=
        (measurable_pi_apply (edgeToNeighbor u v)).comp measurable_snd.snd
      exact (measurableSet_lt hdist measurable_const).inter (hz (measurableSet_singleton true))
    have hm_deg : Measurable fun q : Point2 × ((ι → Point2) × (EdgeIdx n → Bool)) ↦
        (vertexDegree r (insertVertexAt u q.1 q.2.1) q.2.2 u : ℝ) := by
      rw [hdeg_eq]
      exact Finset.measurable_sum _ fun v _ ↦ measurable_one.indicator (hterm_m v)
    exact (measurable_fst (α := Point2) measurableSet_unitSquare).inter
      ((measurableSet_le measurable_const hm_deg).inter
        (measurableSet_le hm_deg measurable_const)).compl
  have hpre : (splitXZAtEquiv u) ⁻¹' B_target =
      {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
        xz.1 u ∈ unitSquare ∧
          ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
            (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p)} := by
    ext ⟨X, Z⟩
    change (splitXZAtEquiv u (X, Z)).1 ∈ unitSquare ∧
        ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤
            (vertexDegree r (insertVertexAt u (splitXZAtEquiv u (X, Z)).1
              (splitXZAtEquiv u (X, Z)).2.1) (splitXZAtEquiv u (X, Z)).2.2 u : ℝ) ∧
          (vertexDegree r (insertVertexAt u (splitXZAtEquiv u (X, Z)).1
              (splitXZAtEquiv u (X, Z)).2.1) (splitXZAtEquiv u (X, Z)).2.2 u : ℝ) ≤
            8 * ε₂ * (n : ℝ) * r ^ 2 * p) ↔
      X u ∈ unitSquare ∧
        ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r X Z u : ℝ) ∧
          (vertexDegree r X Z u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p)
    have hZ : (splitXZAtEquiv u (X, Z)).2.2 = Z := rfl
    rw [insertVertexAt_splitXZAtEquiv, splitXZAtEquiv_fst, hZ]
  have mp := measurePreserving_splitXZAtEquiv u μX p
  rw [← hpre, measureReal_def, mp.measure_preimage hBm.nullMeasurableSet,
    Measure.prod_apply hBm]
  have hcompl0 : μX unitSquareᶜ = 0 := by
    have hr := hX.measureReal_unitSquare
    have hadd := measureReal_add_measureReal_compl measurableSet_unitSquare (μ := μX)
    have huniv : μX.real Set.univ = 1 := by simp [Measure.real]
    have hrc : μX.real unitSquareᶜ = 0 := by linarith
    exact (measureReal_eq_zero_iff (measure_ne_top μX _)).mp hrc
  have hae : ∀ᵐ x₀ ∂μX,
      P_u (Prod.mk x₀ ⁻¹' B_target) ≤
        ENNReal.ofReal (2 * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p)) := by
    rw [ae_iff]
    refine measure_mono_null (fun x₀ hx₀ ↦ ?_) hcompl0
    simp only [Set.mem_compl_iff] at hx₀ ⊢
    intro hmem
    have hslice := measureReal_slice_degree_bad_le hn hX hr0 hr1 hp0 hp1 u hmem
    have hpre_x₀ : Prod.mk x₀ ⁻¹' B_target =
        {xz' : (ι → Point2) × (EdgeIdx n → Bool) |
          ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤
              (vertexDegree r (insertVertexAt u x₀ xz'.1) xz'.2 u : ℝ) ∧
            (vertexDegree r (insertVertexAt u x₀ xz'.1) xz'.2 u : ℝ) ≤
              8 * ε₂ * (n : ℝ) * r ^ 2 * p)} := by
      ext xz'
      change x₀ ∈ unitSquare ∧ _ ↔ _
      simp [hmem]
    apply hx₀
    rw [hpre_x₀, ← ofReal_measureReal (measure_ne_top P_u _)]
    exact ENNReal.ofReal_le_ofReal hslice
  have hlint : ∫⁻ x₀, P_u (Prod.mk x₀ ⁻¹' B_target) ∂μX ≤
      ENNReal.ofReal (2 * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p)) := by
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- Exponential tail bound for `(eventNei r p ε₁ ε₂)ᶜ` (`\eqref{e_nei_est}`). -/
theorem exists_const_measureReal_compl_eventNei_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C₁ > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {ε₂ : ℝ} {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
        Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p) := by
  refine ⟨ε₁ / 192, by positivity, max 1 (384 / ε₁), le_max_left _ _, 4, ?_⟩
  intro n hn ε₂ μX hX μW _ r p hr0 hr1 hp0 hp1 M hM hnrp
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hpre : (eventNei (n := n) r p ε₁ ε₂)ᶜ =
      {ω : BRGGSample n | (ω.1, ω.2.1) ∈ (eventNeiXZ (n := n) r p ε₁ ε₂)ᶜ} :=
    rfl
  rw [hpre, brggMeasure_real_preimage_xz n p μX μW (measurableSet_eventNei_xz n r p ε₁ ε₂).compl]
  let P_xz := brggXZMeasure n p μX
  have hP_xz_prob : IsProbabilityMeasure P_xz := by dsimp [P_xz]; infer_instance
  let E_sq : Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
    {xz | ¬ ∀ v : Fin n, xz.1 v ∈ unitSquare}
  let E_deg : Fin n → Set ((Fin n → Point2) × (EdgeIdx n → Bool)) := fun u ↦
    {xz | xz.1 u ∈ unitSquare ∧
      ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
        (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p)}
  have hsub : (eventNeiXZ (n := n) r p ε₁ ε₂)ᶜ ⊆ E_sq ∪ ⋃ u : Fin n, E_deg u := by
    intro xz hxz
    by_cases hsq : ∀ v : Fin n, xz.1 v ∈ unitSquare
    · right
      have hnot : ¬ ∀ u : Fin n,
          ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ) ∧
            (vertexDegree r xz.1 xz.2 u : ℝ) ≤ 8 * ε₂ * (n : ℝ) * r ^ 2 * p :=
        fun hall ↦ hxz ⟨hsq, hall⟩
      push Not at hnot
      obtain ⟨u, hu⟩ := hnot
      by_cases hlo : ε₁ * (n : ℝ) * r ^ 2 * p / 4 ≤ (vertexDegree r xz.1 xz.2 u : ℝ)
      · exact Set.mem_iUnion.mpr ⟨u, hsq u, fun h ↦ (hu hlo).not_ge h.2⟩
      · exact Set.mem_iUnion.mpr ⟨u, hsq u, fun h ↦ hlo h.1⟩
    · exact Or.inl hsq
  have hE_sq0 : P_xz.real E_sq = 0 := by
    have hE_sq_sub : E_sq ⊆ ⋃ v : Fin n, {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
        xz.1 v ∈ unitSquareᶜ} := by
      intro xz hxz
      simp only [E_sq, Set.mem_ofPred_eq, not_forall] at hxz
      obtain ⟨v, hv⟩ := hxz
      exact Set.mem_iUnion.mpr ⟨v, hv⟩
    have hv0 : ∀ v : Fin n, P_xz.real {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
        xz.1 v ∈ unitSquareᶜ} = 0 := by
      intro v
      have heq : {xz : (Fin n → Point2) × (EdgeIdx n → Bool) | xz.1 v ∈ unitSquareᶜ} =
          {X : Fin n → Point2 | X v ∈ unitSquareᶜ} ×ˢ Set.univ := by
        ext xz; simp
      rw [heq]
      dsimp [P_xz]
      rw [measureReal_def, brggXZMeasure_def, Measure.prod_prod, measure_univ, mul_one]
      have hpi : {X : Fin n → Point2 | X v ∈ unitSquareᶜ} =
          ((({v} : Finset (Fin n)) : Set (Fin n)).pi fun _ ↦ unitSquareᶜ) := by
        ext X; simp
      rw [hpi, Measure.pi_pi_finset]
      have hcompl : μX unitSquareᶜ = 0 := by
        have hr := hX.measureReal_unitSquare
        have hadd := measureReal_add_measureReal_compl measurableSet_unitSquare (μ := μX)
        have huniv : μX.real Set.univ = 1 := by simp [Measure.real]
        have hrc : μX.real unitSquareᶜ = 0 := by linarith
        exact (measureReal_eq_zero_iff (measure_ne_top μX _)).mp hrc
      simp [hcompl]
    have hle0 : P_xz.real E_sq ≤ 0 := by
      calc
        P_xz.real E_sq ≤ P_xz.real (⋃ v : Fin n, {xz | xz.1 v ∈ unitSquareᶜ}) :=
          measureReal_mono hE_sq_sub (measure_ne_top P_xz _)
        _ ≤ ∑ v : Fin n, P_xz.real {xz | xz.1 v ∈ unitSquareᶜ} :=
          measureReal_iUnion_fintype_le _
        _ = 0 := by simp only [hv0, Finset.sum_const_zero]
    exact le_antisymm hle0 measureReal_nonneg
  have hunion : P_xz.real (eventNeiXZ (n := n) r p ε₁ ε₂)ᶜ ≤
      2 * (n : ℝ) * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := by
    calc
      P_xz.real (eventNeiXZ (n := n) r p ε₁ ε₂)ᶜ
        ≤ P_xz.real (E_sq ∪ ⋃ u : Fin n, E_deg u) :=
          measureReal_mono hsub (measure_ne_top P_xz _)
      _ ≤ P_xz.real E_sq + P_xz.real (⋃ u : Fin n, E_deg u) := measureReal_union_le _ _
      _ ≤ 0 + ∑ u : Fin n, P_xz.real (E_deg u) :=
          add_le_add (le_of_eq hE_sq0) (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _u : Fin n, 2 * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := by
          rw [zero_add]
          exact Finset.sum_le_sum fun u _ ↦
            measureReal_single_vertex_degree_bad_le hn hX hr0 hr1 hp0 hp1 u
      _ = 2 * (n : ℝ) * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hM_384 : 384 / ε₁ ≤ M := (le_max_right 1 (384 / ε₁)).trans hM
  have hlog2 : 2 * Real.log (n : ℝ) ≤ (ε₁ / 192) * (n : ℝ) * r ^ 2 * p := by
    have h1 : (384 / ε₁) * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p :=
      (mul_le_mul_of_nonneg_right hM_384 hlog0).trans hnrp
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε₁ / 192)
    have hcancel : (ε₁ / 192) * ((384 / ε₁) * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
      field_simp
      ring
    linarith
  have h2n_le : 2 * (n : ℝ) ≤ Real.exp ((ε₁ / 192) * (n : ℝ) * r ^ 2 * p) := by
    calc
      2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      _ = Real.exp (2 * Real.log (n : ℝ)) := by
          rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp ((ε₁ / 192) * (n : ℝ) * r ^ 2 * p) := Real.exp_le_exp.mpr hlog2
  calc
    P_xz.real (eventNeiXZ (n := n) r p ε₁ ε₂)ᶜ
      ≤ 2 * (n : ℝ) * Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) := hunion
    _ ≤ Real.exp ((ε₁ / 192) * (n : ℝ) * r ^ 2 * p) *
          Real.exp (-(ε₁ / 96) * (n : ℝ) * r ^ 2 * p) :=
        mul_le_mul_of_nonneg_right h2n_le (Real.exp_nonneg _)
    _ = Real.exp (-(ε₁ / 192) * (n : ℝ) * r ^ 2 * p) := by
        rw [← Real.exp_add]
        congr 1
        ring

private lemma integral_edgeCount_pow_le {n : ℕ} (k_exp : ℕ)
    {μX : Measure Point2} {ε₁ ε₂ : ℝ} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p) :
    let P := brggMeasure n p μX μW
    let E := eventNei (n := n) r p ε₁ ε₂
    ∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp ∂P ≤
      (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp +
        ((n : ℝ) ^ 2) ^ k_exp * P.real Eᶜ := by
  intro P E
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hEm : MeasurableSet E := measurableSet_eventNei n r p ε₁ ε₂
  have hm_edge : Measurable fun ω : BRGGSample n ↦ (edgeCount r ω.1 ω.2.1 : ℝ) := by
    have hsum_eq : (fun ω : BRGGSample n ↦ (edgeCount r ω.1 ω.2.1 : ℝ)) =
        fun ω ↦ (1 / 2 : ℝ) * ∑ u : Fin n, (vertexDegree r ω.1 ω.2.1 u : ℝ) := by
      ext ω
      have hhand := sum_vertexDegree_eq_twice_edgeCount r ω.1 ω.2.1
      have hreal : (∑ u : Fin n, (vertexDegree r ω.1 ω.2.1 u : ℝ)) =
          2 * (edgeCount r ω.1 ω.2.1 : ℝ) := by
        exact_mod_cast hhand
      linarith
    have hdeg_m : ∀ u : Fin n,
        Measurable fun ω : BRGGSample n ↦ (vertexDegree r ω.1 ω.2.1 u : ℝ) := by
      intro u
      have hsum_u : (fun ω : BRGGSample n ↦ (vertexDegree r ω.1 ω.2.1 u : ℝ)) =
          fun ω ↦ ∑ v : {v : Fin n // v ≠ u},
            ({ω : BRGGSample n |
              Dist.dist (ω.1 u) (ω.1 v.1) < r ∧
                ω.2.1 (edgeToNeighbor u v) = true}).indicator
              (fun _ ↦ (1 : ℝ)) ω := by
        ext ω
        classical
        rw [vertexDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
        let e_sub : {v : Fin n // v ≠ u} ↪ Fin n := Function.Embedding.subtype _
        let g : Fin n → ℝ := fun v ↦
          if ∃ huv : u ≠ v, dist (ω.1 u) (ω.1 v) < r ∧
              ω.2.1 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true then 1 else 0
        have hsum_sub : (∑ v : {v : Fin n // v ≠ u}, g (e_sub v)) = ∑ v : Fin n, g v := by
          refine Finset.sum_of_injOn (fun v ↦ e_sub v)
            (fun _ _ _ _ h ↦ e_sub.injective h)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun v _ hv ↦ by
              have hvu : v = u := by
                by_contra hne
                exact hv ⟨⟨v, hne⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
              subst hvu
              simp [g])
            (fun _ _ ↦ rfl)
        have hcast :
            (∑ x : Fin n,
              ((if ∃ huv : u ≠ x, dist (ω.1 u) (ω.1 x) < r ∧
                  ω.2.1 ⟨s(u, x), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true then
                  (1 : ℕ) else 0 : ℕ) : ℝ)) = ∑ v : Fin n, g v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp [g]
          split_ifs <;> norm_num
        rw [hcast, ← hsum_sub]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp [g, e_sub]
        by_cases hmem : Dist.dist (ω.1 u) (ω.1 v.1) < r ∧ ω.2.1 (edgeToNeighbor u v) = true
        · have hcond : ∃ huv : u ≠ v.1, dist (ω.1 u) (ω.1 v.1) < r ∧
              ω.2.1 ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true :=
            ⟨v.2.symm, hmem.1, hmem.2⟩
          rw [ite_eq_left hcond, Set.indicator_of_mem hmem]
        · have hcond : ¬ ∃ huv : u ≠ v.1, dist (ω.1 u) (ω.1 v.1) < r ∧
              ω.2.1 ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true := by
            rintro ⟨_, hd, hz⟩
            exact hmem ⟨hd, hz⟩
          rw [ite_eq_right hcond, Set.indicator_of_notMem hmem]
      rw [hsum_u]
      refine Finset.measurable_sum _ fun v _ ↦ measurable_one.indicator ?_
      have hdist : Measurable fun ω : BRGGSample n ↦ Dist.dist (ω.1 u) (ω.1 v.1) :=
        ((measurable_pi_apply u).comp measurable_fst).dist
          ((measurable_pi_apply v.1).comp measurable_fst)
      have hz : Measurable fun ω : BRGGSample n ↦ ω.2.1 (edgeToNeighbor u v) :=
        (measurable_pi_apply (edgeToNeighbor u v)).comp (measurable_fst.comp measurable_snd)
      exact (measurableSet_lt hdist measurable_const).inter (hz (measurableSet_singleton true))
    rw [hsum_eq]
    exact measurable_const.mul (Finset.measurable_sum _ fun u _ ↦ hdeg_m u)
  have hbound_all : ∀ ω : BRGGSample n,
      ‖(edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp‖ ≤ ((n : ℝ) ^ 2) ^ k_exp := by
    intro ω
    have hle : (edgeCount r ω.1 ω.2.1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast edgeCount_le_sq r ω.1 ω.2.1
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
  have hint : Integrable (fun ω : BRGGSample n ↦ (edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp) P :=
    Integrable.of_bound (hm_edge.pow_const k_exp).aestronglyMeasurable _ (ae_of_all _ hbound_all)
  rw [← integral_add_compl hEm hint]
  have hε₂_nn : 0 ≤ ε₂ := hX.ε₁_pos.le.trans hX.ε₁_le_ε₂
  have h1 : ∫ ω in E, (edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp ∂P ≤
      (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp := by
    calc
      ∫ ω in E, (edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp ∂P
        ≤ ∫ _ω in E, (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp ∂P := by
          refine setIntegral_mono_on hint.integrableOn
            (integrable_const ((4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp)).integrableOn
            hEm fun ω hω ↦ ?_
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (edgeCount_le_of_mem_eventNei hω) _
      _ = P.real E * (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp := by
          simp [Measure.real, smul_eq_mul]
      _ ≤ 1 * (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp :=
          mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ k_exp := one_mul _
  have h2 : ∫ ω in Eᶜ, (edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp ∂P ≤
      ((n : ℝ) ^ 2) ^ k_exp * P.real Eᶜ := by
    calc
      ∫ ω in Eᶜ, (edgeCount r ω.1 ω.2.1 : ℝ) ^ k_exp ∂P
        ≤ ∫ _ω in Eᶜ, ((n : ℝ) ^ 2) ^ k_exp ∂P := by
          refine setIntegral_mono_on hint.integrableOn
            (integrable_const (((n : ℝ) ^ 2) ^ k_exp)).integrableOn
            hEm.compl fun ω _ ↦ ?_
          have hle : (edgeCount r ω.1 ω.2.1 : ℝ) ≤ (n : ℝ) ^ 2 := by
            exact_mod_cast edgeCount_le_sq r ω.1 ω.2.1
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
      _ = P.real Eᶜ * ((n : ℝ) ^ 2) ^ k_exp := by simp [Measure.real, smul_eq_mul]
      _ = ((n : ℝ) ^ 2) ^ k_exp * P.real Eᶜ := mul_comm _ _
  linarith

/-- Second-moment upper bound for the edge count `m_G` (eq. after `\eqref{hristova}`). -/
theorem integral_edgeCount_sq_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ D > 0, ∃ D₀ > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 2 ∂(brggMeasure n p μX μW) ≤
        D * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 +
          (n : ℝ) ^ 4 * Real.exp (-D₀ * (n : ℝ) * r ^ 2 * p) := by
  obtain ⟨C₁, hC₁, M₀, hM₀, N₀, hnei⟩ := exists_const_measureReal_compl_eventNei_le hε₁
  refine ⟨max 1 ((4 * ε₂) ^ 2), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    C₁, hC₁, M₀, hM₀, N₀, ?_⟩
  intro n hn μX hX μW _ r p hr0 hr1 hp0 hp1 M hM hnrp
  have hbase := integral_edgeCount_pow_le (n := n) 2 hX (μW := μW) hr0 hp0
  have hcompl := hnei (μW := μW) hn hX hr0 hr1 hp0 hp1 hM hnrp
  have h1 : (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 ≤
      max 1 ((4 * ε₂) ^ 2) * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 := by
    have heq : (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 =
        (4 * ε₂) ^ 2 * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have h2 : ((n : ℝ) ^ 2) ^ 2 * (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
      (n : ℝ) ^ 4 * Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p) := by
    have hn4 : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
    rw [hn4]
    exact mul_le_mul_of_nonneg_left hcompl (by positivity)
  linarith

/-- Third-moment upper bound for the edge count `m_G` (eq. after `\eqref{hristova}`). -/
theorem integral_edgeCount_cube_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ D > 0, ∃ D₀ > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∫ ω, (edgeCount r ω.1 ω.2.1 : ℝ) ^ 3 ∂(brggMeasure n p μX μW) ≤
        D * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 +
          (n : ℝ) ^ 6 * Real.exp (-D₀ * (n : ℝ) * r ^ 2 * p) := by
  obtain ⟨C₁, hC₁, M₀, hM₀, N₀, hnei⟩ := exists_const_measureReal_compl_eventNei_le hε₁
  refine ⟨max 1 ((4 * ε₂) ^ 3), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    C₁, hC₁, M₀, hM₀, N₀, ?_⟩
  intro n hn μX hX μW _ r p hr0 hr1 hp0 hp1 M hM hnrp
  have hbase := integral_edgeCount_pow_le (n := n) 3 hX (μW := μW) hr0 hp0
  have hcompl := hnei (μW := μW) hn hX hr0 hr1 hp0 hp1 hM hnrp
  have h1 : (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 ≤
      max 1 ((4 * ε₂) ^ 3) * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 := by
    have heq : (4 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 =
        (4 * ε₂) ^ 3 * ((n : ℝ) ^ 2 * r ^ 2 * p) ^ 3 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h2 : ((n : ℝ) ^ 2) ^ 3 * (brggMeasure n p μX μW).real (eventNei r p ε₁ ε₂)ᶜ ≤
      (n : ℝ) ^ 6 * Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p) := by
    have hn6 : ((n : ℝ) ^ 2) ^ 3 = (n : ℝ) ^ 6 := by ring
    rw [hn6]
    exact mul_le_mul_of_nonneg_left hcompl (by positivity)
  linarith

end DegreeConcentration

/-! ### 2. Measurability and Integrability of `maxTreeWeight` -/

section TreeWeightMeasurability

private lemma measurable_graphWeight_edgeWeight {n : ℕ} (T : SimpleGraph (Fin n)) :
    Measurable fun ω : BRGGSample n ↦ graphWeight T (edgeWeight ω.2.2) := by
  classical
  simp_rw [graphWeight_eq_sum_edgeFinset]
  refine Finset.measurable_sum _ fun e _ ↦ ?_
  by_cases hd : ¬ e.IsDiag
  · have hew : (fun ω : BRGGSample n ↦ edgeWeight ω.2.2 e) =
        fun ω ↦ ω.2.2 ⟨e, hd⟩ := by
      ext ω
      rw [edgeWeight_def, dite_eq_left hd]
    rw [hew]
    exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  · have hew : (fun ω : BRGGSample n ↦ edgeWeight ω.2.2 e) = fun _ ↦ 0 := by
      ext ω
      rw [edgeWeight_def, dite_eq_right hd]
    rw [hew]
    exact measurable_const

private lemma measurable_finset_sup' {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.sup' hs (fun i ↦ f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i₀ t hi₀ ih =>
    by_cases ht : t.Nonempty
    · have hrew : (fun a ↦ (insert i₀ t).sup' (Finset.insert_nonempty i₀ t) (fun i ↦ f i a)) =
          fun a ↦ max (f i₀ a) (t.sup' ht (fun i ↦ f i a)) := by
        ext a
        exact Finset.sup'_insert ht _
      rw [hrew]
      exact (hf i₀ (Finset.mem_insert_self i₀ t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have hrew : (fun a ↦ (insert i₀ (∅ : Finset ι)).sup' (Finset.insert_nonempty i₀ ∅)
          (fun i ↦ f i a)) = f i₀ := by
        ext a
        simp
      rw [hrew]
      exact hf i₀ (Finset.mem_singleton_self i₀)

/-- `maxTreeWeight r` is measurable on `BRGGSample n`. -/
theorem measurable_maxTreeWeight (n : ℕ) (r : ℝ) : Measurable (maxTreeWeight (n := n) r) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have h0 : maxTreeWeight (n := 0) r = fun _ : BRGGSample 0 ↦ (0 : ℝ) := by
      ext ω
      rw [maxTreeWeight_def]
      exact maxSpanningTreeWeight_eq_zero_of_subsingleton _ _ (by simp)
    rw [h0]
    exact measurable_const
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hG_meas : ∀ G : SimpleGraph (Fin n),
        MeasurableSet {ω : BRGGSample n | brggGraph r ω.1 ω.2.1 = G} := by
      intro G
      exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (@measurable_brggGraph n r {G} trivial)
    have hG_sup_meas : ∀ G : SimpleGraph (Fin n),
        Measurable fun ω : BRGGSample n ↦ maxSpanningTreeWeight G (edgeWeight ω.2.2) := by
      intro G
      let cand : Finset (SimpleGraph (Fin n)) :=
        (Finset.univ : Finset (SimpleGraph (Fin n))).filter fun A ↦
          ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
            isLargestComponent G C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
              A = T.map (Function.Embedding.subtype _)
      obtain ⟨C₀, hC₀⟩ := exists_isLargestComponent G
      obtain ⟨T₀, hT₀G, hT₀⟩ := C₀.connected_toSimpleGraph.exists_isTree_le
      have hcand_ne : cand.Nonempty :=
        ⟨T₀.map (Function.Embedding.subtype _), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, C₀, T₀, hC₀, hT₀, hT₀G, rfl⟩⟩
      have hmax_eq : (fun ω : BRGGSample n ↦ maxSpanningTreeWeight G (edgeWeight ω.2.2)) =
          fun ω ↦ cand.sup' hcand_ne (fun A ↦ graphWeight A (edgeWeight ω.2.2)) := by
        ext ω
        rw [maxSpanningTreeWeight_def]
        let S : Set ℝ := {x : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
          isLargestComponent G C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
            x = graphWeight (T.map (Function.Embedding.subtype _)) (edgeWeight ω.2.2)}
        have hS_ne : S.Nonempty :=
          ⟨graphWeight (T₀.map (Function.Embedding.subtype _)) (edgeWeight ω.2.2),
            C₀, T₀, hC₀, hT₀, hT₀G, rfl⟩
        have hS_bdd : BddAbove S := by
          refine ⟨cand.sup' hcand_ne (fun A ↦ graphWeight A (edgeWeight ω.2.2)), ?_⟩
          rintro x ⟨C, T, hC, hT, hTG, rfl⟩
          exact Finset.le_sup' (fun A ↦ graphWeight A (edgeWeight ω.2.2))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, T, hC, hT, hTG, rfl⟩)
        refine le_antisymm ?_ ?_
        · refine csSup_le hS_ne ?_
          rintro x ⟨C, T, hC, hT, hTG, rfl⟩
          exact Finset.le_sup' (fun A ↦ graphWeight A (edgeWeight ω.2.2))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, T, hC, hT, hTG, rfl⟩)
        · refine Finset.sup'_le hcand_ne _ fun A hA ↦ ?_
          obtain ⟨C, T, hC, hT, hTG, rfl⟩ := (Finset.mem_filter.mp hA).2
          exact le_csSup hS_bdd ⟨C, T, hC, hT, hTG, rfl⟩
      rw [hmax_eq]
      exact measurable_finset_sup' cand hcand_ne _ fun A _ ↦ measurable_graphWeight_edgeWeight A
    have heq : maxTreeWeight (n := n) r = fun ω : BRGGSample n ↦
        ∑ G : SimpleGraph (Fin n),
          if brggGraph r ω.1 ω.2.1 = G then
            maxSpanningTreeWeight G (edgeWeight ω.2.2)
          else 0 := by
      ext ω
      rw [Finset.sum_eq_single_of_mem (brggGraph r ω.1 ω.2.1) (Finset.mem_univ _),
        maxTreeWeight_def, ite_eq_left rfl]
      intro G _ hne
      exact ite_eq_right hne.symm
    rw [heq]
    refine Finset.measurable_sum _ fun G _ ↦ ?_
    exact Measurable.ite (hG_meas G) (hG_sup_meas G) measurable_const

/-- When `Integrable id μW` and edge weights are a.e. positive, `maxTreeWeight r` is integrable
under `brggMeasure n p μX μW`. -/
theorem integrable_maxTreeWeight {n : ℕ} {p r : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hint : Integrable id μW) :
    Integrable (maxTreeWeight (n := n) r) (brggMeasure n p μX μW) := by
  classical
  let P := brggMeasure n p μX μW
  have hae_pos : ∀ᵐ ω ∂P, ∀ e : EdgeIdx n, 0 ≤ ω.2.2 e := by
    rw [ae_all_iff]
    intro e
    have hpos_e : ∀ᵐ ω ∂P, 0 < ω.2.2 e := by
      rw [ae_iff]
      change P {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0
      rw [← measureReal_eq_zero_iff (measure_ne_top P _)]
      have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
      have hpre2 : (MeasurableEquiv.prodAssoc.symm :
          BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹'
          (Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ)) =
          {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} := by
        ext ω
        change ((ω.1, ω.2.1), ω.2.2) ∈ Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) ↔
          ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage]
      rw [measureReal_def, ← hpre2,
        mp.measure_preimage
          (MeasurableSet.univ.prod
            ((measurable_pi_apply e) measurableSet_Ioi.compl)).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul, brggWMeasure_def,
        (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).measure_preimage
          measurableSet_Ioi.compl.nullMeasurableSet]
      have h0 : μW (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hpos
      rw [h0, ENNReal.toReal_zero]
    exact hpos_e.mono fun _ h ↦ h.le
  have hint_coord : ∀ e : EdgeIdx n, Integrable (fun ω : BRGGSample n ↦ ω.2.2 e) P := by
    intro e
    have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
    rw [brggWMeasure_def] at mp
    have mp_e := (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
      ((MeasureTheory.measurePreserving_snd).comp mp)
    exact (mp_e.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hint_sum : Integrable (fun ω : BRGGSample n ↦ ∑ e : EdgeIdx n, ω.2.2 e) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hint_coord e
  refine hint_sum.mono (measurable_maxTreeWeight n r).aestronglyMeasurable ?_
  filter_upwards [hae_pos] with ω hW
  have h1 : 0 ≤ maxTreeWeight r ω := maxTreeWeight_nonneg hW
  have h2 : maxTreeWeight r ω ≤ ∑ e : EdgeIdx n, ω.2.2 e := maxTreeWeight_le_sum_edgeWeight hW
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
  exact h2

end TreeWeightMeasurability

end Papers.arxiv_2608_08529

end
