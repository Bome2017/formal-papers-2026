module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Abdulaziz, Thomas Ammer, Christoph
   Madlener, "Formal Primal-Dual Algorithm Analysis", arXiv:2604.20807,
   https://arxiv.org/abs/2604.20807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20807.LinearProgram
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matchings, Vertex Potentials, Matrix-LP Translation, and Optimality Criteria

Graph-theoretic matching definitions, vertex potentials, slacks, tight subgraphs, matrix-LP
incidence translations, and primal-dual optimality criteria from *Formal Primal-Dual Algorithm
Analysis* (`arXiv:2604.20807`, Sections 1–3):

* **Incidence-matrix translation (`main.tex:580-581`, `642-644`, `775-779`)**:
  `incidenceMatrix`, `matchingIndicator`, and lemmas translating matchings, perfect matchings,
  feasible potentials, and mp-feasible potentials into feasible primal/dual LP solutions.
* **Lemma 1 (Weight-Maximality, `lem:maxwbpmatchcrit`, `main.tex:653-655`)**:
  `isMaxWeightMatching_of_feasible_potential`.
* **Lemma 4 (`lem:minperfbpmatchcrit`, `main.tex:782-784`)**:
  `isMinWeightPerfectMatching_of_mpFeasible_potential`.
* **Reduction of max-weight bipartite matching to min-weight perfect matching
  (`main.tex:786-789`)**: `completeBipartiteCopy`, `extWeight`, `extractBipartiteMatching`, and
  `isMaxWeightMatching_extractBipartiteMatching`.
-/

open Matrix

public section

namespace Papers.arxiv_2604_20807

section GraphMatchingDefs

variable {V : Type*}

/-- A matching `M` in a simple graph `G`: a finite set of edges of `G` that are pairwise
vertex-disjoint (`main.tex:558`). -/
structure IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop where
  /-- Every edge in `M` belongs to `G`. -/
  subset_edges : ∀ e ∈ M, e ∈ G.edgeSet
  /-- Distinct edges in `M` share no vertices. -/
  disjoint : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂

theorem IsMatching.eq_of_mem {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne
  exact hM.disjoint e₁ h₁ e₂ h₂ hne v hv₁ hv₂

theorem isMatching_empty (G : SimpleGraph V) : IsMatching G ∅ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

theorem IsMatching.mono {G₁ G₂ : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G₁ M) (hle : G₁ ≤ G₂) : IsMatching G₂ M :=
  ⟨fun e he ↦ SimpleGraph.edgeSet_mono hle (hM.subset_edges e he), hM.disjoint⟩

theorem IsMatching.subset {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM : IsMatching G M₂) (hsub : M₁ ⊆ M₂) : IsMatching G M₁ :=
  ⟨fun e he ↦ hM.subset_edges e (hsub he),
    fun e₁ h₁ e₂ h₂ ↦ hM.disjoint e₁ (hsub h₁) e₂ (hsub h₂)⟩

/-- Vertices covered (matched) by a set of edges `M` (denoted `⋃ M` in `main.tex`). -/
def matchedVertices [Fintype V] [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ M, v ∈ e

@[simp]
theorem mem_matchedVertices [Fintype V] [DecidableEq V] {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchedVertices M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchedVertices]

@[simp]
theorem matchedVertices_empty [Fintype V] [DecidableEq V] :
    matchedVertices (∅ : Finset (Sym2 V)) = ∅ := by
  ext v
  simp

/-- A perfect matching in `G`: a matching covering every vertex (`main.tex:559`). -/
structure IsPerfectMatching [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a matching in `G`. -/
  isMatching : IsMatching G M
  /-- Every vertex in `V` is covered by `M`. -/
  covers_all : ∀ v : V, v ∈ matchedVertices M

/-- A bipartition `(L, R)` of `G`: disjoint finite subsets `L, R` partitioning `V` such that
every edge of `G` connects `L` to `R` (`main.tex:658`, `798`). -/
structure IsBipartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L R : Finset V) : Prop where
  /-- `L` and `R` are disjoint. -/
  disjoint : Disjoint L R
  /-- `L` and `R` cover all vertices. -/
  union_eq_univ : L ∪ R = Finset.univ
  /-- Every edge of `G` has one endpoint in `L` and the other in `R`. -/
  adj_sides : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)

theorem IsBipartition.isBipartiteWith [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L R : Finset V} (hB : IsBipartition G L R) : G.IsBipartiteWith (L : Set V) (R : Set V) := by
  refine ⟨Finset.disjoint_coe.mpr hB.disjoint, fun {u v} huv ↦ ?_⟩
  simpa only [Finset.mem_coe] using hB.adj_sides u v huv

theorem IsBipartition.mem_L_or_R [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L R : Finset V} (hB : IsBipartition G L R) (v : V) : v ∈ L ∨ v ∈ R := by
  have hv : v ∈ L ∪ R := hB.union_eq_univ ▸ Finset.mem_univ v
  exact Finset.mem_union.mp hv

theorem IsBipartition.not_adj_of_mem_L [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L R : Finset V} (hB : IsBipartition G L R) {u v : V} (hu : u ∈ L) (hv : v ∈ L) :
    ¬ G.Adj u v := by
  intro hadj
  rcases hB.adj_sides u v hadj with ⟨_, hvR⟩ | ⟨huR, _⟩
  · exact Finset.disjoint_left.mp hB.disjoint hv hvR
  · exact Finset.disjoint_left.mp hB.disjoint hu huR

theorem IsBipartition.not_adj_of_mem_R [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L R : Finset V} (hB : IsBipartition G L R) {u v : V} (hu : u ∈ R) (hv : v ∈ R) :
    ¬ G.Adj u v := by
  intro hadj
  rcases hB.adj_sides u v hadj with ⟨huL, _⟩ | ⟨_, hvL⟩
  · exact Finset.disjoint_left.mp hB.disjoint huL hu
  · exact Finset.disjoint_left.mp hB.disjoint hvL hv

theorem IsBipartition.exists_mem_L_R [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L R : Finset V} (hB : IsBipartition G L R) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ u ∈ L, ∃ v ∈ R, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := he
    rcases hB.adj_sides a b hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- The sum of vertex potentials across the two endpoints of an edge `e = s(u, v)`. -/
@[expose] def edgePotentialSum (π : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ π u + π v, fun _ _ ↦ add_comm _ _⟩

@[simp]
theorem edgePotentialSum_mk (π : V → ℝ) (u v : V) :
    edgePotentialSum π s(u, v) = π u + π v :=
  rfl

/-- Total weight `w(M) = ∑_{e ∈ M} w(e)` of an edge set `M` (`main.tex:565`). -/
@[expose] def matchingWeight (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ M, w e

theorem matchingWeight_eq_sum (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) :
    matchingWeight w M = ∑ e ∈ M, w e :=
  rfl

theorem matchingWeight_const_one (M : Finset (Sym2 V)) :
    matchingWeight (fun _ ↦ (1 : ℝ)) M = (M.card : ℝ) := by
  simp [matchingWeight]

/-- Total vertex potential `π(V) = ∑_{v ∈ V} π(v)` (`main.tex:565`). -/
@[expose] def potentialSum [Fintype V] (π : V → ℝ) : ℝ :=
  ∑ v : V, π v

theorem potentialSum_eq_sum [Fintype V] (π : V → ℝ) :
    potentialSum π = ∑ v : V, π v :=
  rfl

/-- Edge slack `w_π({u, v}) = π(u) + π(v) - w({u, v})` (`main.tex:645`). -/
@[expose] def slack (w : Sym2 V → ℝ) (π : V → ℝ) (e : Sym2 V) : ℝ :=
  edgePotentialSum π e - w e

theorem slack_mk (w : Sym2 V → ℝ) (π : V → ℝ) (u v : V) :
    slack w π s(u, v) = π u + π v - w s(u, v) :=
  rfl

/-- Tightness of an edge `e` with respect to potential `π` (`main.tex:646`): `w_π(e) = 0`. -/
@[expose] def IsTight (w : Sym2 V → ℝ) (π : V → ℝ) (e : Sym2 V) : Prop :=
  slack w π e = 0

theorem isTight_iff {w : Sym2 V → ℝ} {π : V → ℝ} {e : Sym2 V} :
    IsTight w π e ↔ edgePotentialSum π e = w e := by
  simp [IsTight, slack, sub_eq_zero]

theorem isTight_mk_iff {w : Sym2 V → ℝ} {π : V → ℝ} {u v : V} :
    IsTight w π s(u, v) ↔ π u + π v = w s(u, v) :=
  isTight_iff

/-- The tight subgraph `G_π` of `G` with respect to `w` and `π` (`main.tex:647`). -/
@[expose] def tightGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (π : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ IsTight w π s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem tightGraph_le (G : SimpleGraph V) (w : Sym2 V → ℝ) (π : V → ℝ) :
    tightGraph G w π ≤ G :=
  fun _ _ h ↦ h.1

theorem mem_edgeSet_tightGraph_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {π : V → ℝ} {e : Sym2 V} :
    e ∈ (tightGraph G w π).edgeSet ↔ e ∈ G.edgeSet ∧ IsTight w π e := by
  induction e using Sym2.ind with
  | _ u v => rfl

/-- Tight neighborhood `Γ_π(X)`: vertices `v ∉ X` adjacent in `G_π` to some `u ∈ X`
(`main.tex:648`). -/
noncomputable def tightNeighbors [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (π : V → ℝ) (X : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∉ X ∧ ∃ u ∈ X, (tightGraph G w π).Adj u v

theorem mem_tightNeighbors_iff [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {X : Finset V} {v : V} :
    v ∈ tightNeighbors G w π X ↔ v ∉ X ∧ ∃ u ∈ X, (tightGraph G w π).Adj u v := by
  classical
  simp [tightNeighbors]

theorem disjoint_tightNeighbors [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (π : V → ℝ) (X : Finset V) : Disjoint X (tightNeighbors G w π X) := by
  rw [Finset.disjoint_left]
  intro v hvX hvN
  exact (mem_tightNeighbors_iff.mp hvN).1 hvX

/-- Feasible vertex potential for max-weight matching (`main.tex:644-645`):
`π(v) ≥ 0` for all `v` and `π(u) + π(v) ≥ w({u, v})` for all `{u, v} ∈ G`. -/
structure IsFeasiblePotential (G : SimpleGraph V) (w : Sym2 V → ℝ) (π : V → ℝ) : Prop where
  /-- Nonnegativity of all vertex potentials. -/
  nonneg : ∀ v, 0 ≤ π v
  /-- Every edge weight is bounded above by the sum of endpoint potentials. -/
  edge_le : ∀ e ∈ G.edgeSet, w e ≤ edgePotentialSum π e

theorem IsFeasiblePotential.slack_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ} {π : V → ℝ}
    (hπ : IsFeasiblePotential G w π) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    0 ≤ slack w π e :=
  sub_nonneg.mpr (hπ.edge_le e he)

/-- Min-weight perfect-matching feasible potential ("mp-feasible", `main.tex:777`):
`π(u) + π(v) ≤ w({u, v})` for all `{u, v} ∈ G`, without requiring `π(v) ≥ 0`. -/
structure IsMPFeasiblePotential (G : SimpleGraph V) (w : Sym2 V → ℝ) (π : V → ℝ) : Prop where
  /-- Sum of endpoint potentials is bounded above by the edge weight. -/
  edge_le : ∀ e ∈ G.edgeSet, edgePotentialSum π e ≤ w e

/-- A maximum-weight matching in `(G, w)` (`main.tex:641`, `654`). -/
structure IsMaxWeightMatching (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a matching in `G`. -/
  isMatching : IsMatching G M
  /-- No matching in `G` has strictly greater total weight. -/
  weight_ge : ∀ M', IsMatching G M' → matchingWeight w M' ≤ matchingWeight w M

/-- A minimum-weight perfect matching in `(G, w)` (`main.tex:783`). -/
structure IsMinWeightPerfectMatching [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a perfect matching in `G`. -/
  isPerfectMatching : IsPerfectMatching G M
  /-- No perfect matching in `G` has strictly smaller total weight. -/
  weight_le : ∀ M', IsPerfectMatching G M' → matchingWeight w M ≤ matchingWeight w M'

end GraphMatchingDefs

section BipartiteCard

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem IsMatching.card_matched_inter_left {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (matchedVertices M ∩ L).card = M.card := by
  classical
  have hmap : ∀ e ∈ M, ∃! u, u ∈ L ∧ u ∈ e := by
    intro e he
    obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R (hM.subset_edges e he)
    refine ⟨u, ⟨huL, Sym2.mem_mk_left u v⟩, ?_⟩
    rintro x ⟨hxL, hxe⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · rfl
    · exact absurd hvR (Finset.disjoint_left.mp hB.disjoint hxL)
  symm
  refine Finset.card_bij (fun e he ↦ (hmap e he).choose) ?_ ?_ ?_
  · intro e he
    have hspec := (hmap e he).choose_spec.1
    exact Finset.mem_inter.mpr ⟨mem_matchedVertices.mpr ⟨e, he, hspec.2⟩, hspec.1⟩
  · intro e₁ h₁ e₂ h₂ heq
    have hs₁ := (hmap e₁ h₁).choose_spec.1
    have hs₂ := (hmap e₂ h₂).choose_spec.1
    exact hM.eq_of_mem h₁ h₂ hs₁.2 (heq ▸ hs₂.2)
  · intro u hu
    obtain ⟨huM, huL⟩ := Finset.mem_inter.mp hu
    obtain ⟨e, heM, hue⟩ := mem_matchedVertices.mp huM
    exact ⟨e, heM, ((hmap e heM).choose_spec.2 u ⟨huL, hue⟩).symm⟩

theorem IsMatching.card_matched_inter_right {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (matchedVertices M ∩ R).card = M.card := by
  have hB' : IsBipartition G R L :=
    ⟨hB.disjoint.symm, Finset.union_comm L R ▸ hB.union_eq_univ,
      fun u v huv ↦ (hB.adj_sides u v huv).symm⟩
  exact hM.card_matched_inter_left hB'

theorem IsMatching.card_le_left {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    M.card ≤ L.card := by
  rw [← hM.card_matched_inter_left hB]
  exact Finset.card_le_card Finset.inter_subset_right

theorem IsMatching.card_le_right {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    M.card ≤ R.card := by
  rw [← hM.card_matched_inter_right hB]
  exact Finset.card_le_card Finset.inter_subset_right

theorem IsPerfectMatching.card_left_eq_card_right {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) :
    L.card = R.card := by
  have hL : matchedVertices M ∩ L = L := by
    ext v
    simp [hM.covers_all]
  have hR : matchedVertices M ∩ R = R := by
    ext v
    simp [hM.covers_all]
  rw [← hL, ← hR, hM.isMatching.card_matched_inter_left hB,
    hM.isMatching.card_matched_inter_right hB]

theorem isPerfectMatching_of_left_subset {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) (hcard : L.card = R.card) {M : Finset (Sym2 V)}
    (hM : IsMatching G M) (hL : L ⊆ matchedVertices M) :
    IsPerfectMatching G M := by
  have hML : matchedVertices M ∩ L = L := Finset.inter_eq_right.mpr hL
  have hMcard : M.card = L.card := by
    rw [← hM.card_matched_inter_left hB, hML]
  have hMRcard : (matchedVertices M ∩ R).card = R.card := by
    rw [hM.card_matched_inter_right hB, hMcard, hcard]
  have hMR : matchedVertices M ∩ R = R :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right hMRcard.ge
  refine ⟨hM, fun v ↦ ?_⟩
  rcases hB.mem_L_or_R v with hvL | hvR
  · exact hL hvL
  · exact (Finset.mem_inter.mp (hMR.symm ▸ hvR)).1

end BipartiteCard

section MatrixIncidenceTranslation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex-edge incidence matrix `A` of a finite simple graph `G` (`main.tex:564`, `642`). -/
def incidenceMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V G.edgeFinset ℝ :=
  fun v e ↦ if v ∈ (e : Sym2 V) then 1 else 0

/-- Edge indicator vector `x_M ∈ {0, 1}^{|E|}` of an edge set `M` (`main.tex:564`). -/
def matchingIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    G.edgeFinset → ℝ :=
  fun e ↦ if (e : Sym2 V) ∈ M then 1 else 0

theorem incidenceMatrix_mulVec_matchingIndicator {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsMatching G M) (v : V) :
    (incidenceMatrix G *ᵥ matchingIndicator G M) v =
      if v ∈ matchedVertices M then 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix, matchingIndicator]
  by_cases hv : v ∈ matchedVertices M
  · simp only [hv, ↓reduceIte]
    obtain ⟨e₀, he₀M, hve₀⟩ := mem_matchedVertices.mp hv
    have he₀G : e₀ ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hM.subset_edges e₀ he₀M)
    rw [Finset.sum_eq_single (⟨e₀, he₀G⟩ : G.edgeFinset)]
    · simp [hve₀, he₀M]
    · intro e _ hne
      by_cases hve : v ∈ (e : Sym2 V)
      · by_cases heM : (e : Sym2 V) ∈ M
        · exact absurd (Subtype.ext (hM.eq_of_mem heM he₀M hve hve₀)) hne
        · simp [hve, heM]
      · simp [hve]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hve : v ∈ (e : Sym2 V)
    · have heM : (e : Sym2 V) ∉ M := fun h ↦ hv (mem_matchedVertices.mpr ⟨e, h, hve⟩)
      simp [hve, heM]
    · simp [hve]

theorem incidenceMatrix_transpose_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : V → ℝ) (e : G.edgeFinset) :
    ((incidenceMatrix G)ᵀ *ᵥ π) e = edgePotentialSum π e.1 := by
  rcases e with ⟨e, he⟩
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj heG
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix,
      edgePotentialSum_mk]
    have hfilt : (Finset.univ.filter fun x : V ↦ x ∈ s(u, v)) = {u, v} := by
      ext x
      simp [Sym2.mem_iff]
    calc ∑ x : V, (if x ∈ s(u, v) then (1 : ℝ) else 0) * π x
        = ∑ x : V, if x ∈ s(u, v) then π x else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∈ s(u, v)), π x :=
          (Finset.sum_filter _ _).symm
      _ = ∑ x ∈ ({u, v} : Finset V), π x := by rw [hfilt]
      _ = π u + π v := Finset.sum_pair huv

theorem dotProduct_matchingIndicator_eq_matchingWeight {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (fun e : G.edgeFinset ↦ w e.1) ⬝ᵥ matchingIndicator G M = matchingWeight w M := by
  simp only [dotProduct, matchingIndicator, matchingWeight]
  have h1 :
      ∑ e : G.edgeFinset, w e.1 * (if e.1 ∈ M then (1 : ℝ) else 0) =
      ∑ e ∈ G.edgeFinset, if e ∈ M then w e else 0 := by
    rw [← Finset.sum_attach G.edgeFinset (fun e ↦ if e ∈ M then w e else 0)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, G.mem_edgeFinset, and_iff_right_iff_imp]
  exact hM.subset_edges e

omit [DecidableEq V] in
theorem dotProduct_one_eq_potentialSum (π : V → ℝ) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ π = potentialSum π := by
  simp [dotProduct, potentialSum]

/-- Translates a matching `M` of `G` to a feasible primal vector `x_M` of the matching LP
(`main.tex:642-643`). -/
theorem isPrimalMaxFeasible_matchingIndicator {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    IsPrimalMaxFeasible (incidenceMatrix G) (fun _ ↦ 1) (matchingIndicator G M) := by
  refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [incidenceMatrix_mulVec_matchingIndicator hM v]
    split_ifs <;> norm_num
  · simp only [Pi.zero_apply, matchingIndicator]
    split_ifs <;> norm_num

/-- Translates a perfect matching `M` of `G` to a feasible primal vector `x_M` of the
equality-constrained min-weight perfect-matching LP (`main.tex:775`). -/
theorem isPrimalMinEqFeasible_matchingIndicator {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) :
    IsPrimalMinEqFeasible (incidenceMatrix G) (fun _ ↦ 1) (matchingIndicator G M) := by
  refine ⟨funext fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [incidenceMatrix_mulVec_matchingIndicator hM.isMatching v]
    simp only [hM.covers_all v, ↓reduceIte]
  · simp only [Pi.zero_apply, matchingIndicator]
    split_ifs <;> norm_num

/-- Translates a feasible vertex potential `π` into a dual feasible vector for the max-weight
matching LP (`main.tex:644`). -/
theorem isDualMinFeasible_of_isFeasiblePotential {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} {π : V → ℝ} (hπ : IsFeasiblePotential G w π) :
    IsDualMinFeasible (incidenceMatrix G) (fun e : G.edgeFinset ↦ w e.1) π := by
  refine ⟨fun e ↦ ?_, hπ.nonneg⟩
  rw [incidenceMatrix_transpose_mulVec]
  exact hπ.edge_le e.1 (G.mem_edgeFinset.mp e.2)

/-- Translates an mp-feasible vertex potential `π` into a dual feasible vector for the min-weight
perfect-matching LP (`main.tex:776-777`). -/
theorem isDualMaxFeasible_of_isMPFeasiblePotential {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    IsDualMaxFeasible (incidenceMatrix G) (fun e : G.edgeFinset ↦ w e.1) π := by
  refine ⟨fun e ↦ ?_⟩
  rw [incidenceMatrix_transpose_mulVec]
  exact hπ.edge_le e.1 (G.mem_edgeFinset.mp e.2)

end MatrixIncidenceTranslation

section OptimalityCriteria

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Weak duality for max-weight matching (`main.tex:705`)**: the weight of any matching is at
most the total potential of any feasible vertex potential. -/
theorem matchingWeight_le_potentialSum {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} {π : V → ℝ}
    (hM : IsMatching G M) (hπ : IsFeasiblePotential G w π) :
    matchingWeight w M ≤ potentialSum π := by
  classical
  have hwd := weak_duality_max
    (isPrimalMaxFeasible_matchingIndicator hM)
    (isDualMinFeasible_of_isFeasiblePotential hπ)
  rwa [dotProduct_matchingIndicator_eq_matchingWeight w hM,
    dotProduct_one_eq_potentialSum] at hwd

/-- **Lemma 1 (Weight-Maximality, `lem:maxwbpmatchcrit`, `main.tex:653-655`)**:
Assume (1) `M` is a matching in `G`, (2) `π` is a feasible vertex potential, (3) all edges in `M`
are tight, and (4) all vertices with `π v ≠ 0` are matched. Then `M` is a max-weight matching
for `G` (with weight equal to `potentialSum π`). -/
theorem isMaxWeightMatching_of_feasible_potential {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} {π : V → ℝ}
    (hM : IsMatching G M)
    (hπ : IsFeasiblePotential G w π)
    (htight : ∀ e ∈ M, IsTight w π e)
    (hcover : ∀ v : V, π v ≠ 0 → v ∈ matchedVertices M) :
    IsMaxWeightMatching G w M ∧ matchingWeight w M = potentialSum π := by
  classical
  have hprimal_cs :
      (incidenceMatrix G *ᵥ matchingIndicator G M - fun _ ↦ (1 : ℝ)) ⬝ᵥ π = 0 := by
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [incidenceMatrix_mulVec_matchingIndicator hM v]
    by_cases hπv : π v = 0
    · simp [hπv]
    · simp [hcover v hπv]
  have hdual_cs :
      ((incidenceMatrix G)ᵀ *ᵥ π - fun e : G.edgeFinset ↦ w e.1) ⬝ᵥ
        matchingIndicator G M = 0 := by
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [incidenceMatrix_transpose_mulVec]
    by_cases heM : e.1 ∈ M
    · have ht : edgePotentialSum π e.1 = w e.1 := isTight_iff.mp (htight e.1 heM)
      simp [ht]
    · simp [matchingIndicator, heM]
  have ⟨hopt, _, heq⟩ := complementary_slackness_optimality_max
    (isPrimalMaxFeasible_matchingIndicator hM)
    (isDualMinFeasible_of_isFeasiblePotential hπ)
    hprimal_cs hdual_cs
  rw [dotProduct_matchingIndicator_eq_matchingWeight w hM,
    dotProduct_one_eq_potentialSum] at heq
  refine ⟨⟨hM, fun M' hM' ↦ ?_⟩, heq⟩
  have hle := hopt.le_obj (matchingIndicator G M') (isPrimalMaxFeasible_matchingIndicator hM')
  rwa [dotProduct_matchingIndicator_eq_matchingWeight w hM',
    dotProduct_matchingIndicator_eq_matchingWeight w hM] at hle

/-- **Weak duality for min-weight perfect matching (`main.tex:778`)**: for any mp-feasible
potential `π` and any perfect matching `M`, `π(V) ≤ w(M)`. -/
theorem potentialSum_le_matchingWeight_of_perfect {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} {π : V → ℝ}
    (hM : IsPerfectMatching G M) (hπ : IsMPFeasiblePotential G w π) :
    potentialSum π ≤ matchingWeight w M := by
  classical
  have hwd := weak_duality_min_eq
    (isPrimalMinEqFeasible_matchingIndicator hM)
    (isDualMaxFeasible_of_isMPFeasiblePotential hπ)
  rwa [dotProduct_matchingIndicator_eq_matchingWeight w hM.isMatching,
    dotProduct_one_eq_potentialSum] at hwd

/-- **Lemma 4 (`lem:minperfbpmatchcrit`, `main.tex:782-784`)**:
If (1) `M` is a perfect matching in `G`, (2) `π` is an mp-feasible vertex potential, and (3) all
edges in `M` are tight with respect to `π`, then `M` is a min-weight perfect matching for `G`
(with weight equal to `potentialSum π`). -/
theorem isMinWeightPerfectMatching_of_mpFeasible_potential {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} {π : V → ℝ}
    (hM : IsPerfectMatching G M)
    (hπ : IsMPFeasiblePotential G w π)
    (htight : ∀ e ∈ M, IsTight w π e) :
    IsMinWeightPerfectMatching G w M ∧ potentialSum π = matchingWeight w M := by
  classical
  have hcs :
      ((incidenceMatrix G)ᵀ *ᵥ π - fun e : G.edgeFinset ↦ w e.1) ⬝ᵥ
        matchingIndicator G M = 0 := by
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [incidenceMatrix_transpose_mulVec]
    by_cases heM : e.1 ∈ M
    · have ht : edgePotentialSum π e.1 = w e.1 := isTight_iff.mp (htight e.1 heM)
      simp [ht]
    · simp [matchingIndicator, heM]
  have ⟨hopt, _, heq⟩ := complementary_slackness_optimality_min_eq
    (isPrimalMinEqFeasible_matchingIndicator hM)
    (isDualMaxFeasible_of_isMPFeasiblePotential hπ)
    hcs
  rw [dotProduct_matchingIndicator_eq_matchingWeight w hM.isMatching,
    dotProduct_one_eq_potentialSum] at heq
  refine ⟨⟨hM, fun M' hM' ↦ ?_⟩, heq⟩
  have hle := hopt.obj_le (matchingIndicator G M') (isPrimalMinEqFeasible_matchingIndicator hM')
  rwa [dotProduct_matchingIndicator_eq_matchingWeight w hM'.isMatching,
    dotProduct_matchingIndicator_eq_matchingWeight w hM.isMatching] at hle

end OptimalityCriteria

section MaxToMinPerfectReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete bipartite graph on `V ⊕ V` connecting every `Sum.inl u` to every `Sum.inr v`
(`main.tex:787`). -/
@[expose] def completeBipartiteCopy (V : Type*) : SimpleGraph (V ⊕ V) where
  Adj x y := (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

theorem isBipartition_completeBipartiteCopy :
    IsBipartition (completeBipartiteCopy V)
      (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hL hR
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hR
    cases hb
  · ext x
    cases x <;> simp
  · intro x y hxy
    cases x <;> cases y <;> simp [completeBipartiteCopy] at hxy ⊢

private noncomputable def extWeightAux (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ) :
    V ⊕ V → V ⊕ V → ℝ
  | .inl u, .inr v => by
    classical
    exact if u ∈ L ∧ v ∈ R ∧ G.Adj u v then -w s(u, v) else 0
  | .inr v, .inl u => by
    classical
    exact if u ∈ L ∧ v ∈ R ∧ G.Adj u v then -w s(u, v) else 0
  | _, _ => 0

omit [Fintype V] in
private theorem extWeightAux_symm (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ)
    (x y : V ⊕ V) : extWeightAux G L R w x y = extWeightAux G L R w y x := by
  cases x <;> cases y <;> rfl

/-- Extended weights on `completeBipartiteCopy V` for reducing max-weight bipartite matching to
min-weight perfect matching (`main.tex:787-789`): `-w s(u, v)` on original `L × R` edges of `G`
and `0` on dummy edges. -/
noncomputable def extWeight (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ) :
    Sym2 (V ⊕ V) → ℝ :=
  Sym2.lift ⟨extWeightAux G L R w, extWeightAux_symm G L R w⟩

/-- Extract the original-graph edges of `(G, L, R)` selected by a matching `M'` of
`completeBipartiteCopy V` (`main.tex:789`). -/
noncomputable def extractBipartiteMatching (G : SimpleGraph V) (L R : Finset V)
    (M' : Finset (Sym2 (V ⊕ V))) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦
    ∃ u ∈ L, ∃ v ∈ R, e = s(u, v) ∧ s(Sum.inl u, Sum.inr v) ∈ M'

private theorem mem_extractBipartiteMatching_iff {G : SimpleGraph V} {L R : Finset V}
    {M' : Finset (Sym2 (V ⊕ V))} {e : Sym2 V} :
    e ∈ extractBipartiteMatching G L R M' ↔
      e ∈ G.edgeSet ∧ ∃ u ∈ L, ∃ v ∈ R, e = s(u, v) ∧ s(Sum.inl u, Sum.inr v) ∈ M' := by
  classical
  simp [extractBipartiteMatching, G.mem_edgeFinset]

theorem isMatching_extractBipartiteMatching {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M' : Finset (Sym2 (V ⊕ V))}
    (hM' : IsMatching (completeBipartiteCopy V) M') :
    IsMatching G (extractBipartiteMatching G L R M') := by
  refine ⟨fun e he ↦ (mem_extractBipartiteMatching_iff.mp he).1, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨_, u₁, hu₁L, v₁, hv₁R, rfl, h₁'⟩ := mem_extractBipartiteMatching_iff.mp h₁
  obtain ⟨_, u₂, hu₂L, v₂, hv₂R, rfl, h₂'⟩ := mem_extractBipartiteMatching_iff.mp h₂
  rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with hx | hx
  · subst hx
    have heq := hM'.eq_of_mem h₁' h₂' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hv : v₁ = v₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact Sum.inr.inj h
      · cases h
    exact hne (by rw [hv])
  · exact absurd (hx ▸ hv₂R) (Finset.disjoint_left.mp hB.disjoint hu₁L)
  · exact absurd (hx ▸ hv₁R) (Finset.disjoint_left.mp hB.disjoint hu₂L)
  · subst hx
    have heq := hM'.eq_of_mem h₁' h₂' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have hu : u₁ = u₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact Sum.inl.inj h
      · cases h
    exact hne (by rw [hu])

private theorem matchingWeight_extWeight_eq_neg_extract {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R) {M' : Finset (Sym2 (V ⊕ V))}
    (hM' : IsMatching (completeBipartiteCopy V) M') :
    matchingWeight (extWeight G L R w) M' =
      -matchingWeight w (extractBipartiteMatching G L R M') := by
  classical
  let P : Sym2 (V ⊕ V) → Prop :=
    fun e' ↦ ∃ u ∈ L, ∃ v ∈ R, G.Adj u v ∧ e' = s(Sum.inl u, Sum.inr v)
  let A : Finset (Sym2 (V ⊕ V)) := M'.filter P
  have hsumA : matchingWeight (extWeight G L R w) M' = ∑ e' ∈ A, extWeight G L R w e' := by
    rw [matchingWeight, ← Finset.sum_subset (Finset.filter_subset P M')]
    intro e' he' hnotA
    have heG : e' ∈ (completeBipartiteCopy V).edgeSet := hM'.subset_edges e' he'
    induction e' using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl u' => simp [completeBipartiteCopy] at heG
        | inr v =>
          have hnot : ¬ (u ∈ L ∧ v ∈ R ∧ G.Adj u v) := fun ⟨hu, hv, hadj⟩ ↦
            hnotA (Finset.mem_filter.mpr ⟨he', u, hu, v, hv, hadj, rfl⟩)
          change (if u ∈ L ∧ v ∈ R ∧ G.Adj u v then -w s(u, v) else 0) = 0
          simp only [hnot, ↓reduceIte]
      | inr v =>
        cases y with
        | inl u =>
          have hnot : ¬ (u ∈ L ∧ v ∈ R ∧ G.Adj u v) := fun ⟨hu, hv, hadj⟩ ↦
            hnotA (Finset.mem_filter.mpr ⟨he', u, hu, v, hv, hadj, Sym2.eq_swap⟩)
          change (if u ∈ L ∧ v ∈ R ∧ G.Adj u v then -w s(u, v) else 0) = 0
          simp only [hnot, ↓reduceIte]
        | inr v' => simp [completeBipartiteCopy] at heG
  rw [hsumA, matchingWeight, ← Finset.sum_neg_distrib]
  have hmap : ∀ e ∈ extractBipartiteMatching G L R M',
      ∃! p : V × V, p.1 ∈ L ∧ p.2 ∈ R ∧ e = s(p.1, p.2) := by
    intro e he
    obtain ⟨_, u, huL, v, hvR, rfl, _⟩ := mem_extractBipartiteMatching_iff.mp he
    refine ⟨(u, v), ⟨huL, hvR, rfl⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu'L, hv'R, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hv'R (Finset.disjoint_left.mp hB.disjoint huL)
  symm
  refine Finset.sum_bij
    (fun e he ↦ s(Sum.inl (hmap e he).choose.1, Sum.inr (hmap e he).choose.2)) ?_ ?_ ?_ ?_
  · intro e he
    have hspec := (hmap e he).choose_spec.1
    obtain ⟨heG, u, huL, v, hvR, heuv, huvM'⟩ := mem_extractBipartiteMatching_iff.mp he
    have hp : (u, v) = (hmap e he).choose :=
      (hmap e he).choose_spec.2 (u, v) ⟨huL, hvR, heuv⟩
    have hadj : G.Adj (hmap e he).choose.1 (hmap e he).choose.2 := by
      rw [← SimpleGraph.mem_edgeSet, ← hspec.2.2]
      exact heG
    refine Finset.mem_filter.mpr ⟨?_, (hmap e he).choose.1, hspec.1,
      (hmap e he).choose.2, hspec.2.1, hadj, rfl⟩
    rw [← hp]
    exact huvM'
  · intro e₁ h₁ e₂ h₂ heq
    have hs₁ := (hmap e₁ h₁).choose_spec.1
    have hs₂ := (hmap e₂ h₂).choose_spec.1
    rcases Sym2.eq_iff.mp heq with ⟨hL, hR⟩ | ⟨hbad, _⟩
    · rw [hs₁.2.2, hs₂.2.2, Sum.inl.inj hL, Sum.inr.inj hR]
    · cases hbad
  · intro e' he'
    obtain ⟨he'M', u, huL, v, hvR, hadj, rfl⟩ := Finset.mem_filter.mp he'
    have he : s(u, v) ∈ extractBipartiteMatching G L R M' :=
      mem_extractBipartiteMatching_iff.mpr ⟨hadj, u, huL, v, hvR, rfl, he'M'⟩
    refine ⟨s(u, v), he, ?_⟩
    have hp : (u, v) = (hmap s(u, v) he).choose :=
      (hmap s(u, v) he).choose_spec.2 (u, v) ⟨huL, hvR, rfl⟩
    rw [← hp]
  · intro e he
    have hspec := (hmap e he).choose_spec.1
    have heG : e ∈ G.edgeSet := (mem_extractBipartiteMatching_iff.mp he).1
    have hadj : G.Adj (hmap e he).choose.1 (hmap e he).choose.2 := by
      rw [← SimpleGraph.mem_edgeSet, ← hspec.2.2]
      exact heG
    have hcond : (hmap e he).choose.1 ∈ L ∧ (hmap e he).choose.2 ∈ R ∧
        G.Adj (hmap e he).choose.1 (hmap e he).choose.2 := ⟨hspec.1, hspec.2.1, hadj⟩
    change -w e = if (hmap e he).choose.1 ∈ L ∧ (hmap e he).choose.2 ∈ R ∧
        G.Adj (hmap e he).choose.1 (hmap e he).choose.2
      then -w s((hmap e he).choose.1, (hmap e he).choose.2) else 0
    split_ifs
    rw [← hspec.2.2]

private noncomputable def matchingInvolution {W : Type*} (M : Finset (Sym2 W)) (x : W) : W := by
  classical
  exact if h : ∃ y, s(x, y) ∈ M then h.choose else x

private theorem matchingInvolution_involutive {W : Type*} {G : SimpleGraph W} {M : Finset (Sym2 W)}
    (hM : IsMatching G M) (x : W) :
    matchingInvolution M (matchingInvolution M x) = x := by
  classical
  simp only [matchingInvolution]
  by_cases h₁ : ∃ y, s(x, y) ∈ M
  · simp only [h₁, ↓reduceDIte]
    have h₂ : ∃ y, s(h₁.choose, y) ∈ M := ⟨x, Sym2.eq_swap ▸ h₁.choose_spec⟩
    simp only [h₂, ↓reduceDIte]
    have h1 : s(x, h₁.choose) ∈ M := h₁.choose_spec
    have h2 : s(h₁.choose, h₂.choose) ∈ M := h₂.choose_spec
    have heq : s(h₁.choose, h₂.choose) = s(x, h₁.choose) :=
      hM.eq_of_mem h2 h1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have hne : x ≠ h₁.choose := G.ne_of_adj (hM.subset_edges _ h1)
    rcases Sym2.eq_iff.mp heq with ⟨hbad, _⟩ | ⟨_, hret⟩
    · exact absurd hbad.symm hne
    · exact hret
  · simp only [h₁, ↓reduceDIte]

private theorem matchingInvolution_spec {W : Type*} {G : SimpleGraph W} {M : Finset (Sym2 W)}
    (hM : IsMatching G M) {u v : W} (huv : s(u, v) ∈ M) :
    matchingInvolution M u = v := by
  classical
  have hex : ∃ y, s(u, y) ∈ M := ⟨v, huv⟩
  simp only [matchingInvolution, hex, ↓reduceDIte]
  have h1 : s(u, hex.choose) ∈ M := hex.choose_spec
  have heq : s(u, hex.choose) = s(u, v) :=
    hM.eq_of_mem h1 huv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have hne : u ≠ v := G.ne_of_adj (hM.subset_edges _ huv)
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨hbad, _⟩
  · exact h
  · exact absurd hbad hne

private noncomputable def extendMatchingToPerfect (M : Finset (Sym2 V)) :
    Finset (Sym2 (V ⊕ V)) :=
  Finset.univ.image fun x : V ↦ s(Sum.inl x, Sum.inr (matchingInvolution M x))

private theorem isPerfectMatching_extendMatchingToPerfect {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    IsPerfectMatching (completeBipartiteCopy V) (extendMatchingToPerfect M) := by
  have hinj : Function.Injective (matchingInvolution M) :=
    Function.Involutive.injective (matchingInvolution_involutive hM)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact Or.inl ⟨rfl, rfl⟩
  · intro e₁ h₁ e₂ h₂ hne z hz₁ hz₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with hz | hz
    · cases Sum.inl.inj hz; exact hne rfl
    · cases hz
    · cases hz
    · have hx : x₁ = x₂ := hinj (Sum.inr.inj hz)
      subst hx; exact hne rfl
  · intro z
    rw [mem_matchedVertices]
    cases z with
    | inl x =>
      exact ⟨s(Sum.inl x, Sum.inr (matchingInvolution M x)),
        Finset.mem_image_of_mem _ (Finset.mem_univ x), Sym2.mem_mk_left _ _⟩
    | inr y =>
      refine ⟨s(Sum.inl (matchingInvolution M y), Sum.inr (matchingInvolution M
        (matchingInvolution M y))),
        Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [matchingInvolution_involutive hM y]
      exact Sym2.mem_mk_right _ _

private theorem extract_extendMatchingToPerfect {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    extractBipartiteMatching G L R (extendMatchingToPerfect M) = M := by
  classical
  ext e
  rw [mem_extractBipartiteMatching_iff]
  constructor
  · rintro ⟨heG, u, huL, v, hvR, rfl, hmem⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    rcases Sym2.eq_iff.mp hx with ⟨hxu, hxv⟩ | ⟨hbad, _⟩
    · have hx' : x = u := Sum.inl.inj hxu
      have hv' : matchingInvolution M u = v := hx' ▸ Sum.inr.inj hxv
      simp only [matchingInvolution] at hv'
      split_ifs at hv' with hex
      · rw [← hv']
        exact hex.choose_spec
      · exact absurd (hv' ▸ hvR) (Finset.disjoint_left.mp hB.disjoint huL)
    · cases hbad
  · intro heM
    have heG : e ∈ G.edgeSet := hM.subset_edges e heM
    obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R heG
    refine ⟨heG, u, huL, v, hvR, rfl, ?_⟩
    rw [← matchingInvolution_spec hM heM]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)

/-- **Reduction of max-weight bipartite matching to min-weight perfect matching
(`main.tex:786-789`)**: if `M'` is a min-weight perfect matching of `completeBipartiteCopy V`
under `extWeight G L R w`, then `extractBipartiteMatching G L R M'` is a max-weight matching of
`(G, w)`. -/
theorem isMaxWeightMatching_extractBipartiteMatching {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R) {M' : Finset (Sym2 (V ⊕ V))}
    (hmin : IsMinWeightPerfectMatching (completeBipartiteCopy V) (extWeight G L R w) M') :
    IsMaxWeightMatching G w (extractBipartiteMatching G L R M') := by
  refine ⟨isMatching_extractBipartiteMatching hB hmin.isPerfectMatching.isMatching, fun M hM ↦ ?_⟩
  have hle := hmin.weight_le (extendMatchingToPerfect M)
    (isPerfectMatching_extendMatchingToPerfect hM)
  rw [matchingWeight_extWeight_eq_neg_extract hB hmin.isPerfectMatching.isMatching,
    matchingWeight_extWeight_eq_neg_extract hB
      (isPerfectMatching_extendMatchingToPerfect hM).isMatching,
    extract_extendMatchingToPerfect hB hM] at hle
  linarith

end MaxToMinPerfectReduction

end Papers.arxiv_2604_20807
