module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.BunemanTree
public import Papers.arxiv_2609_19372.CycleAndBipartite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Cut-Vertex Decompositions, Graph Substitution, and Path-Joining Rank Bounds

Section 2.2 of `arXiv:2609.19372v1` (`background.tex`, L256–603) under standard Lean axioms:
cut-vertex decomposition (`prop: separable graph rank`, with $W_4 \vee_v W_4$ counterexample
`twoWheelWedgeGraph`), graph substitution (`prop:graphSubstitution`), and path-joining across an
edge (`prop:joiningPath`).

## Formalization Notes
- Prop. 2.11 (L259–291): wedging minimal coordinate trees at $v$ can fail when
  $\max_j (d_{\Gamma^i_j}(x, v) + d_{\Gamma^{i'}_j}(v, y)) < d_G(x, y)$; on `twoWheelWedgeGraph`
  ($W_4 \vee_v W_4$ on `Fin 9`, cut vertex `0`), $\max_c \mathrm{prank}(D_c) = 2 < 3 =
  \mathrm{prank}(W_4 \vee_v W_4)$, whereas $\max_c \mathrm{prank}(D_c) \le \mathrm{prank}(G) \le
  \max_c \mathrm{prank}(D_c) + 1$ holds unconditionally (equality when $\max_c \mathrm{prank}(D_c)
  \le 1$ or coordinate `0` preserves distances to $v$).
- Prop. 2.14 (L552, L581, L595): text writes $m = k = \lfloor n/2\rfloor$ instead of
  $\mathrm{prank}(C_n) = \lceil n/2\rceil = (n + 1)/2$; using all $(n + 1)/2$ consecutive path maps
  proves Proposition 2.14 verbatim for $n \ge 3$.
-/

public section
namespace Papers.arxiv_2609_19372
open SimpleGraph

private abbrev TC (X : Type*) := Σ T : FinMetricTree, X → T.Point
private noncomputable def tcd {X : Type*} (t : TC X) (x y : X) : ℝ := dist (t.2 x) (t.2 y)
private lemma ad1 {A : Type*} {G : SimpleGraph A} {x y : A} (h : G.Adj x y) : G.dist x y = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h
private lemma hdl {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (hG₁ : G₁.Connected)
    (g : G₁ →g G₂) (x y : A) : G₂.dist (g x) (g y) ≤ G₁.dist x y :=
  (SimpleGraph.dist_le ((hG₁.geodesicWalk x y).map g)).trans_eq (by simp)
private lemma drl {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (hG₁ : G₁.Connected)
    (r : B → A) (hs : ∀ {x y : B}, G₂.Adj x y → G₁.dist (r x) (r y) ≤ 1) {a b : B}
    (p : G₂.Walk a b) : G₁.dist (r a) (r b) ≤ p.length := by
  induction p with | nil => simp | @cons x y z hxy _ _ =>
    have := hs hxy; have := hG₁.dist_triangle (u := r x) (v := r y) (w := r z)
    simp only [Walk.length_cons]; omega
private lemma rkAdd {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected) (a b : ℕ)
    (c₁ : Fin a → TC V) (c₂ : Fin b → TC V) (h₁ : ∀ i x y, tcd (c₁ i) x y ≤ (G.dist x y : ℝ))
    (h₂ : ∀ j x y, tcd (c₂ j) x y ≤ (G.dist x y : ℝ))
    (ha : ∀ x y : V, x ≠ y → (∃ i, (G.dist x y : ℝ) ≤ dist ((c₁ i).2 x) ((c₁ i).2 y)) ∨
      (∃ j, (G.dist x y : ℝ) ≤ dist ((c₂ j).2 x) ((c₂ j).2 y))) : phylogeneticRank G hG ≤ a + b :=
  let C : Fin (a + b) → TC V := Fin.addCases c₁ c₂
  phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofCoordMaps G hG (a + b) (fun k ↦ (C k).1)
    (fun k x ↦ (C k).2 x) (fun k x y ↦ Fin.addCases (fun i ↦ by
        change tcd (C (Fin.castAdd b i)) x y ≤ _; dsimp only [C]; rw [Fin.addCases_left]
        exact h₁ i x y) (fun j ↦ by
        change tcd (C (Fin.natAdd a j)) x y ≤ _; dsimp only [C]; rw [Fin.addCases_right]
        exact h₂ j x y) k) fun x y hxy ↦ (ha x y hxy).elim (fun ⟨i, _⟩ ↦ ⟨Fin.castAdd b i, by
      change _ ≤ tcd (C (Fin.castAdd b i)) x y; dsimp only [C]; rwa [Fin.addCases_left]⟩)
    fun ⟨j, _⟩ ↦ ⟨Fin.natAdd a j, by
      change _ ≤ tcd (C (Fin.natAdd a j)) x y; dsimp only [C]; rwa [Fin.addCases_right]⟩⟩
private noncomputable def wd {ι : Type*} {Y : ι → Type*} [∀ c, PseudoMetricSpace (Y c)]
    (b : ∀ c, Y c) (x y : Sigma Y) : ℝ := by
  classical exact if h : x.1 = y.1 then dist (h ▸ x.2) y.2 else dist x.2 (b x.1) + dist y.2 (b y.1)
@[instance_reducible] private noncomputable def pmPW {ι : Type*} {Y : ι → Type*}
    [∀ c, PseudoMetricSpace (Y c)] (b : ∀ c, Y c) : PseudoMetricSpace (Sigma Y) where
  dist := wd b; dist_self := fun ⟨_, _⟩ ↦ by classical simp [wd]
  dist_comm := fun ⟨c₁, _⟩ ⟨c₂, _⟩ ↦ by
    classical
    exact if h : c₁ = c₂ then by subst h; simp [wd, _root_.dist_comm] else by
      simp [wd, h, Ne.symm h, add_comm]
  dist_triangle := fun ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ ⟨c₃, y₃⟩ ↦ by
    classical
    dsimp only [wd]; by_cases h12 : c₁ = c₂ <;> by_cases h23 : c₂ = c₃
    · subst h12 h23; simp only [↓reduceDIte]; exact _root_.dist_triangle y₁ y₂ y₃
    · subst h12; simp only [h23, ↓reduceDIte]; linarith [_root_.dist_triangle y₁ y₂ (b c₁)]
    · subst h23; simp only [h12, ↓reduceDIte]
      linarith [_root_.dist_triangle y₃ y₂ (b c₂), _root_.dist_comm y₃ y₂]
    · by_cases h13 : c₁ = c₃
      · subst h13; simp only [h12, Ne.symm h12, ↓reduceDIte]; linarith [_root_.dist_triangle y₁
          (b c₁) y₃, _root_.dist_comm (b c₁) y₃, dist_nonneg (x := y₂) (y := b c₂)]
      · simp only [h12, h23, h13, ↓reduceDIte]; linarith [dist_nonneg (x := y₂) (y := b c₂)]
private lemma fPtPW {ι : Type*} {Y : ι → Type*} [∀ c, PseudoMetricSpace (Y c)] (b : ∀ c, Y c)
    (hY : ∀ c, Metric.SatisfiesFourPointCondition (Y c)) :
    @Metric.SatisfiesFourPointCondition (Sigma Y) (pmPW b) := by
  classical
  let _ := pmPW b; let wp c₀ (x : Sigma Y) : Y c₀ := if h : x.1 = c₀ then h ▸ x.2 else b c₀
  let wt c₀ (x : Sigma Y) : ℝ := if x.1 = c₀ then 0 else dist x.2 (b x.1)
  have hle : ∀ x y : Sigma Y, wd b x y ≤ dist x.2 (b x.1) + dist y.2 (b y.1) := by
    rintro ⟨c, y₁⟩ ⟨_, y₂⟩; dsimp only [wd]; split_ifs with h
    exacts [by subst h; linarith [_root_.dist_triangle y₁ (b c) y₂, _root_.dist_comm (b c) y₂],
      le_rfl]
  have h1 : ∀ {c₀} (r s : Sigma Y), r.1 = c₀ → wd b r s = dist (wp c₀ r) (wp c₀ s) + wt c₀ r +
      wt c₀ s := fun ⟨c₁, _⟩ ⟨c₂, _⟩ e ↦ by
    subst e; by_cases hc : c₂ = c₁; · subst hc; simp [wd, wp, wt]
    simp only [wd, wp, wt, hc, Ne.symm hc, ↓reduceDIte, ↓reduceIte]; ring
  have hmem : ∀ {c₀} {x y : Sigma Y}, x.1 = c₀ ∨ y.1 = c₀ → wd b x y = dist (wp c₀ x) (wp c₀ y) +
      wt c₀ x + wt c₀ y := fun {c₀ x y} h ↦ h.elim (h1 x y) fun hy ↦ by
    have hcm : wd b x y = wd b y x := (pmPW b).dist_comm x y
    linarith [h1 y x hy, _root_.dist_comm (wp c₀ x) (wp c₀ y)]
  have hup : ∀ c₀ (x y : Sigma Y), wd b x y ≤ dist (wp c₀ x) (wp c₀ y) + wt c₀ x + wt c₀ y :=
    fun c₀ x y ↦ if h : x.1 = c₀ ∨ y.1 = c₀ then (hmem h).le else by
      rw [not_or] at h; simp only [wt, h.1, h.2, ↓reduceIte]
      linarith [hle x y, dist_nonneg (x := wp c₀ x) (y := wp c₀ y)]
  rw [Metric.satisfiesFourPointCondition_iff]; intro x₁ x₂ x₃ x₄
  change wd b x₁ x₂ + wd b x₃ x₄ ≤ max (wd b x₁ x₃ + wd b x₂ x₄) (wd b x₁ x₄ + wd b x₃ x₂)
  have hne : ∀ {r s : Sigma Y}, r.1 ≠ s.1 → wd b r s = dist r.2 (b r.1) + dist s.2 (b s.1) :=
    fun h ↦ by simp [wd, h]
  by_cases hA : x₁.1 ≠ x₃.1 ∧ x₂.1 ≠ x₄.1
  · exact le_max_of_le_left (by linarith [hle x₁ x₂, hle x₃ x₄, hne hA.1, hne hA.2])
  by_cases hB : x₁.1 ≠ x₄.1 ∧ x₃.1 ≠ x₂.1
  · exact le_max_of_le_right (by linarith [hle x₁ x₂, hle x₃ x₄, hne hB.1, hne hB.2])
  obtain ⟨c₀, hm⟩ : ∃ c₀, (x₁.1 = c₀ ∨ x₃.1 = c₀) ∧ (x₂.1 = c₀ ∨ x₄.1 = c₀) ∧
      (x₁.1 = c₀ ∨ x₄.1 = c₀) ∧ (x₃.1 = c₀ ∨ x₂.1 = c₀) := by
    rcases (by tauto : x₁.1 = x₃.1 ∨ x₂.1 = x₄.1) with _ | _ <;> rcases (by tauto : x₁.1 = x₄.1 ∨
      x₃.1 = x₂.1) with _ | _
    exacts [⟨x₁.1, by tauto⟩, ⟨x₃.1, by tauto⟩, ⟨x₄.1, by tauto⟩, ⟨x₂.1, by tauto⟩]
  rcases le_max_iff.mp (Metric.satisfiesFourPointCondition_iff.mp (hY c₀) (wp c₀ x₁) (wp c₀ x₂)
      (wp c₀ x₃) (wp c₀ x₄)) with h | h <;> [refine le_max_of_le_left ?_; refine le_max_of_le_right
      ?_] <;> linarith [hup c₀ x₁ x₂, hup c₀ x₃ x₄, hmem hm.1, hmem hm.2.1, hmem hm.2.2.1,
        hmem hm.2.2.2]

/-! ### 1. Cut-Vertex Pieces, Pointed Tree Wedges, and Separable-Graph Rank Bounds -/
section CutVertexPieces
variable {V : Type*}
/-- Connected components of `G.induce {u : V | u ≠ v}` obtained by deleting `v`. -/
abbrev CutVertexComp (G : SimpleGraph V) (v : V) : Type _ :=
  (G.induce {u : V | u ≠ v}).ConnectedComponent
/-- Vertex set $V(C) \cup \{v\}$ of the piece associated to `c : CutVertexComp G v`. -/
def cutPieceSet (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) : Set V :=
  insert v (Subtype.val '' c.supp)
theorem cutPieceSet_def (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) :
    cutPieceSet G v c = insert v (Subtype.val '' c.supp) := by rfl
@[simp, grind =] theorem mem_cutPieceSet_iff {G : SimpleGraph V} {v : V} {c : CutVertexComp G v}
    {x : V} : x ∈ cutPieceSet G v c ↔ x = v ∨ ∃ h : x ≠ v, ⟨x, h⟩ ∈ c.supp := by
  simp only [cutPieceSet, Set.mem_insert_iff, Set.mem_image, Subtype.exists]
  exact ⟨fun h ↦ h.imp_right fun ⟨_, ha, hc, e⟩ ↦ ⟨e ▸ ha, by subst e; exact hc⟩,
    fun h ↦ h.imp_right fun ⟨hx, hc⟩ ↦ ⟨x, hx, hc, rfl⟩⟩
/-- The distinguished vertex `v` belongs to `cutPieceSet G v c` for every component `c`. -/
theorem mem_cutPieceSet_self (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) :
    v ∈ cutPieceSet G v c := Set.mem_insert v _
/-- Induced subgraph $D_c = G[V(C) \cup \{v\}]$ on `cutPieceSet G v c`. -/
def cutPieceGraph (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) :
    SimpleGraph (cutPieceSet G v c) := G.induce (cutPieceSet G v c)
theorem cutPieceGraph_def (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) :
    cutPieceGraph G v c = G.induce (cutPieceSet G v c) := by rfl
@[simp, grind =] theorem cutPieceGraph_adj_iff {G : SimpleGraph V} {v : V} {c : CutVertexComp G v}
    {x y : cutPieceSet G v c} : (cutPieceGraph G v c).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl
/-- Every `cutPieceSet G v c` contains at least two distinct vertices (`v` and a vertex of `c`). -/
instance instNontrivialCutPieceSet (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) :
    Nontrivial (cutPieceSet G v c) := let ⟨u, hu⟩ := c.nonempty_supp
  ⟨⟨v, mem_cutPieceSet_self G v c⟩, ⟨u.1, mem_cutPieceSet_iff.mpr (Or.inr ⟨u.2, hu⟩)⟩,
    fun h ↦ u.2 (congrArg Subtype.val h).symm⟩
private abbrev indG (G : SimpleGraph V) (v : V) := G.induce {u : V | u ≠ v}
private abbrev cS {G : SimpleGraph V} (v : V) (c : CutVertexComp G v) := cutPieceSet G v c
private abbrev cG {G : SimpleGraph V} (v : V) (c : CutVertexComp G v) := cutPieceGraph G v c
private abbrev vM (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) : cS v c :=
  ⟨v, mem_cutPieceSet_self G v c⟩
private lemma hmkS {G : SimpleGraph V} (v : V) {u : V} (h : u ≠ v) :
    u ∈ cS v ((indG G v).connectedComponentMk ⟨u, h⟩) :=
  mem_cutPieceSet_iff.mpr (Or.inr ⟨h, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩)
private lemma wInd {G : SimpleGraph V} {v x y : V} {hxv : x ≠ v} {hyv : y ≠ v}
    {c₁ c₂ : CutVertexComp G v} (hx : ⟨x, hxv⟩ ∈ c₁.supp) (hy : ⟨y, hyv⟩ ∈ c₂.supp) (hc : c₁ ≠ c₂)
    (p : G.Walk x y) : v ∈ p.support := by
  by_contra hnot; rw [ConnectedComponent.mem_supp_iff] at hx hy; exact hc (hx.symm.trans
    ((ConnectedComponent.eq.mpr ⟨p.induce {u : V | u ≠ v} fun _ hz e ↦ hnot (e ▸ hz)⟩).trans hy))
/-- In a connected graph `G`, `v` is a cut vertex iff `CutVertexComp G v` is nontrivial. -/
theorem isCutVertex_iff_nontrivial_connectedComponent {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : G.IsCutVertex v ↔ Nontrivial (CutVertexComp G v) := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨fun ⟨u, w, huv, hwv, _, hp⟩ ↦ ⟨(indG G v).connectedComponentMk ⟨u, huv⟩,
      (indG G v).connectedComponentMk ⟨w, hwv⟩, fun heq ↦ ?_⟩, fun ⟨c₁, c₂, hc⟩ ↦ ?_⟩
  · obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
    have hm : ∀ {a b : {x : V | x ≠ v}} (r : (indG G v).Walk a b),
        v ∉ (r.map (Embedding.induce {x | x ≠ v}).toHom).support := by
      intro _ _ r; induction r with | @nil u₁ => simp [u₁.2.symm] | @cons u₁ _ _ _ _ ih =>
        rw [Walk.map_cons, Walk.support_cons, List.mem_cons, not_or]; exact ⟨u₁.2.symm, ih⟩
    exact hm q (hp (q.map (Embedding.induce {x | x ≠ v}).toHom))
  · obtain ⟨⟨u, huv⟩, hu⟩ := c₁.nonempty_supp; obtain ⟨⟨w, hwv⟩, hw⟩ := c₂.nonempty_supp
    exact ⟨u, w, huv, hwv, hG.preconnected u w, fun p ↦ wInd hu hw hc p⟩
private lemma aCps {G : SimpleGraph V} {v a b : V} {c : CutVertexComp G v}
    (ha : a ∈ cS v c) (hav : a ≠ v) (hab : G.Adj a b) : b ∈ cS v c := by
  rw [mem_cutPieceSet_iff] at ha ⊢; obtain ⟨_, hac⟩ := ha.resolve_left hav
  by_cases hbv : b = v; · exact Or.inl hbv
  rw [ConnectedComponent.mem_supp_iff] at hac; exact Or.inr ⟨hbv, (ConnectedComponent.mem_supp_iff _
    _).mpr ((ConnectedComponent.eq.mpr ⟨Walk.cons (G := indG G v) (u := ⟨b, hbv⟩) (v := ⟨a, hav⟩)
    hab.symm .nil⟩).trans hac)⟩
private noncomputable def cRet (G : SimpleGraph V) (v : V) (c : CutVertexComp G v) (u : V) :
    cS v c := by classical exact if hu : u ∈ cS v c then ⟨u, hu⟩ else vM G v c
private lemma cpW {G : SimpleGraph V} {v a b : V} (c : CutVertexComp G v) (p : G.Walk a b) :
    ∃ q : (cG v c).Walk (cRet G v c a) (cRet G v c b), q.length ≤ p.length := by
  classical
  induction p with | nil => exact ⟨.nil, le_rfl⟩ | @cons x y _ hxy _ ih =>
    obtain ⟨q, _⟩ := ih; by_cases hx : x ∈ cS v c <;> by_cases hy : y ∈ cS v c
    · exact ⟨.cons (by simp [cRet, hx, hy, hxy]) q, by simp; omega⟩
    · have : x = v := by_contra fun h ↦ hy (aCps hx h hxy)
      exact ⟨q.copy (by simp [cRet, hy, this]) rfl, by simp; omega⟩
    · have : y = v := by_contra fun h ↦ hx (aCps hy h hxy.symm)
      exact ⟨q.copy (by simp [cRet, hx, this]) rfl, by simp; omega⟩
    · exact ⟨q.copy (by simp [cRet, hx, hy]) rfl, by simp; omega⟩
/-- If `G` is connected, every piece `cutPieceGraph G v c` is connected. -/
theorem cutPieceGraph_connected {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (c : CutVertexComp G v) : (cutPieceGraph G v c).Connected :=
  { nonempty := ⟨vM G v c⟩
    preconnected := fun x y ↦ let ⟨q, _⟩ := cpW c (hG.geodesicWalk x.1 y.1)
      ⟨q.copy (by classical simp [cRet, x.2]) (by classical simp [cRet, y.2])⟩ }
/-- Shortest-path distances in `cutPieceGraph G v c` agree with distances in `G`. -/
theorem dist_cutPieceGraph {G : SimpleGraph V} (hG : G.Connected) (v : V) (c : CutVertexComp G v)
    (x y : cutPieceSet G v c) : (cutPieceGraph G v c).dist x y = G.dist x.1 y.1 := by
  refine le_antisymm ?_ (hdl (cutPieceGraph_connected hG v c) ⟨Subtype.val, fun h ↦ h⟩ x y)
  obtain ⟨q, hq⟩ := cpW c (hG.geodesicWalk x.1 y.1)
  exact ((SimpleGraph.dist_le (q.copy (by classical simp [cRet, x.2]) (by classical simp [cRet,
    y.2]))).trans_eq (Walk.length_copy _ _ _)).trans (hq.trans_eq (hG.geodesicWalk_length x.1 y.1))
/-- Every piece `cutPieceSet G v c` is an isometric subgraph vertex set of `G`. -/
theorem isIsometricSubgraphSet_cutPieceSet {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (c : CutVertexComp G v) : IsIsometricSubgraphSet G (cutPieceSet G v c) :=
  (isIsometricSubgraphSet_iff G _).mpr fun x y ↦ (dist_cutPieceGraph hG v c x y).symm
/-- Across distinct pieces `c₁ ≠ c₂`, shortest paths pass through `v` so distances add. -/
theorem dist_eq_add_of_mem_cutPieceSet_ne {G : SimpleGraph V} (hG : G.Connected) {v x y : V}
    {c₁ c₂ : CutVertexComp G v} (hx : x ∈ cutPieceSet G v c₁) (hy : y ∈ cutPieceSet G v c₂)
    (hc : c₁ ≠ c₂) : G.dist x y = G.dist x v + G.dist v y := by
  classical
  by_cases hxv : x = v; · subst hxv; simp
  by_cases hyv : y = v; · subst hyv; simp
  refine le_antisymm (hG.dist_triangle (u := x) (v := v) (w := y)) ?_
  let p := hG.geodesicWalk x y; have hvp := wInd ((mem_cutPieceSet_iff.mp hx).resolve_left hxv).2
    ((mem_cutPieceSet_iff.mp hy).resolve_left hyv).2 hc p
  have := SimpleGraph.dist_le (p.takeUntil v hvp); have := SimpleGraph.dist_le (p.dropUntil v hvp)
  have := congrArg Walk.length (Walk.take_spec p hvp)
  rw [Walk.length_append, hG.geodesicWalk_length] at this; omega
/-- Monotonicity of phylogenetic rank from each piece `cutPieceGraph G v c` to `G`. -/
theorem phylogeneticRank_cutPieceGraph_le [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) (c : CutVertexComp G v) :
    phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c) ≤
      phylogeneticRank G hG :=
  phylogeneticRank_induce_le_of_isIsometricSubgraphSet hG (cutPieceGraph_connected hG v c)
    (isIsometricSubgraphSet_cutPieceSet hG v c)
/-- Lower bound $\max_c \mathrm{prank}(D_c) \le \mathrm{prank}(G)$ across all pieces around `v`. -/
theorem sup_phylogeneticRank_cutPieceGraph_le [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) [Fintype (CutVertexComp G v)] : Finset.univ.sup (fun c ↦
      phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)) ≤
      phylogeneticRank G hG := Finset.sup_le fun c _ ↦ phylogeneticRank_cutPieceGraph_le hG v c
private noncomputable abbrev pRk [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (c : CutVertexComp G v) : ℕ := phylogeneticRank (cG v c) (cutPieceGraph_connected hG v c)
private lemma wTC [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) (c₀ : CutVertexComp G v)
    (f : ∀ c, TC (cS v c)) (hlip : ∀ c x y, tcd (f c) x y ≤ ((cG v c).dist x y : ℝ)) :
    ∃ t : TC V, (∀ u w, tcd t u w ≤ (G.dist u w : ℝ)) ∧
      (∀ c x y, tcd t x.1 y.1 = tcd (f c) x y) ∧ (∀ {c₁ c₂} (x : cS v c₁) (y : cS v c₂), c₁ ≠ c₂ →
        tcd t x.1 y.1 = tcd (f c₁) x (vM G v c₁) + tcd (f c₂) y (vM G v c₂)) := by
  classical
  let Y c := (f c).1.Point; let b c := (f c).2 (vM G v c); let _ := pmPW b
  let q : V → Sigma Y := fun u ↦ if hu : u = v then ⟨c₀, b c₀⟩ else
    let c := (indG G v).connectedComponentMk ⟨u, hu⟩; ⟨c, (f c).2 ⟨u, hmkS v hu⟩⟩
  have hqn : ∀ c (x : cS v c), x.1 ≠ v → q x.1 = ⟨c, (f c).2 x⟩ := fun c ⟨u, hu⟩ h ↦ by
    obtain ⟨_, c'⟩ := (mem_cutPieceSet_iff.mp hu).resolve_left h
    have hc := (ConnectedComponent.mem_supp_iff _ _).mp c'; subst c; simp [q, h]
  have hqv : ∀ c (x : cS v c), dist (q v) ⟨c, (f c).2 x⟩ = dist (b c) ((f c).2 x) := fun c x ↦ by
    simp only [q, ↓reduceDIte]; change wd b ⟨c₀, b c₀⟩ ⟨c, _⟩ = _; by_cases hc : c₀ = c
    exacts [by subst hc; simp [wd, b],
      by simp only [wd, hc, ↓reduceDIte, _root_.dist_self, zero_add]; exact _root_.dist_comm _ _]
  have hwin : ∀ c (x y : cS v c), dist (q x.1) (q y.1) = tcd (f c) x y := by
    rintro c ⟨x, hx⟩ ⟨y, hy⟩; by_cases hxv : x = v <;> by_cases hyv : y = v
    · subst hxv hyv; simp [tcd]
    · subst hxv; rw [hqn c ⟨y, hy⟩ hyv, hqv c ⟨y, hy⟩]; rfl
    · subst hyv; rw [hqn c ⟨x, hx⟩ hxv, _root_.dist_comm, hqv c ⟨x, hx⟩, _root_.dist_comm]; rfl
    · rw [hqn c ⟨x, hx⟩ hxv, hqn c ⟨y, hy⟩ hyv]; change wd b ⟨c, _⟩ ⟨c, _⟩ = _; simp [wd, tcd]
  let _ : PseudoMetricSpace V := PseudoMetricSpace.induced q inferInstance
  obtain ⟨nV, nE, Γ, hΓ, g, hg⟩ :=
    Metric.satisfiesFourPointCondition_iff_exists_isMetricTree_isometry.mp
      (Metric.Isometry.satisfiesFourPointCondition (X := V) (fPtPW b fun c ↦
        Metric.IsRealTree.satisfiesFourPointCondition (Y c))
        (Isometry.of_dist_eq (f := q) fun _ _ ↦ rfl))
  have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
  have had1 : ∀ {a d : V}, G.Adj a d → a ≠ v → dist (g a) (g d) ≤ 1 := fun {a d} had hav ↦ by
    let c := (indG G v).connectedComponentMk ⟨a, hav⟩; have ha := hmkS (G := G) v hav
    have hd := aCps ha hav had; rw [hg.dist_eq a d]
    change dist (q (⟨a, ha⟩ : cS v c).1) (q (⟨d, hd⟩ : cS v c).1) ≤ 1; rw [hwin c ⟨a, ha⟩ ⟨d, hd⟩]
    exact (hlip c _ _).trans_eq
      (by simp [ad1 (G := cG v c) (show (cG v c).Adj ⟨a, ha⟩ ⟨d, hd⟩ from had)])
  refine ⟨⟨⟨nV, nE, Γ, hΓ⟩, g⟩, dist_le_graph_dist_of_adj hG (fun {x y} hadj ↦ if hxv : x = v
      then by rw [_root_.dist_comm]; exact had1 hadj.symm (hxv ▸ hadj.ne.symm) else had1 hadj hxv),
    fun c x y ↦ (hg.dist_eq x.1 y.1).trans (hwin c x y), fun {c₁ c₂} ⟨x, hx⟩ ⟨y, hy⟩ hc ↦ ?_⟩
  change dist (g x) (g y) = _; rw [hg.dist_eq x y]; change dist (q x) (q y) = _
  by_cases hxv : x = v
  · subst hxv; rw [hwin c₂ (vM G x c₂) ⟨y, hy⟩]; simp only [tcd, _root_.dist_self, zero_add]
    exact _root_.dist_comm _ _
  · by_cases hyv : y = v; · subst hyv; rw [hwin c₁ ⟨x, hx⟩ (vM G y c₁)]; simp [tcd]
    · rw [hqn c₁ ⟨x, hx⟩ hxv, hqn c₂ ⟨y, hy⟩ hyv]; change wd b ⟨c₁, _⟩ ⟨c₂, _⟩ = _
      simp [wd, hc, tcd, b]
private lemma rkPC [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) (k : ℕ)
    (P : Fin k → ∀ c, TC (cS v c)) (hlip : ∀ j c x y, tcd (P j c) x y ≤ ((cG v c).dist x y : ℝ))
    (hin : ∀ c x y, x ≠ y → ∃ j, ((cG v c).dist x y : ℝ) ≤ tcd (P j c) x y)
    (hcr : ∀ c₁ c₂ : CutVertexComp G v, c₁ ≠ c₂ → ∃ j, ∀ c (x : cS v c),
      tcd (P j c) x (vM G v c) = ((cG v c).dist x (vM G v c) : ℝ)) : phylogeneticRank G hG ≤ k := by
  classical
  by_cases hsub : Subsingleton V; · simp [(phylogeneticRank_eq_zero_iff G hG).mpr hsub]
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub; obtain ⟨u₀, hu₀⟩ := exists_ne v
  let c₀ := (indG G v).connectedComponentMk ⟨u₀, hu₀⟩
  choose W hW using fun j ↦ wTC hG v c₀ (P j) (hlip j)
  refine phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofCoordMaps G hG k (fun j ↦ (W j).1)
    (fun j u ↦ (W j).2 u) (fun j ↦ (hW j).1) fun x y hxy ↦ ?_⟩
  have hm : ∀ u : V, ∃ c, u ∈ cS v c := fun u ↦ if huv : u = v then
    ⟨c₀, huv ▸ mem_cutPieceSet_self G v c₀⟩ else ⟨_, hmkS (G := G) v huv⟩
  obtain ⟨c₁, hx₁⟩ := hm x; obtain ⟨c₂, hy₂⟩ := hm y; by_cases hc : c₁ = c₂
  · subst hc; obtain ⟨j, hj⟩ := hin c₁ ⟨x, hx₁⟩ ⟨y, hy₂⟩ fun h ↦ hxy (congrArg Subtype.val h)
    rw [dist_cutPieceGraph hG v c₁] at hj
    exact ⟨j, by rwa [← (hW j).2.1 c₁ ⟨x, hx₁⟩ ⟨y, hy₂⟩] at hj⟩
  · obtain ⟨j, hj⟩ := hcr c₁ c₂ hc; refine ⟨j, ?_⟩; change _ ≤ tcd (W j) x y
    rw [(hW j).2.2 ⟨x, hx₁⟩ ⟨y, hy₂⟩ hc, hj c₁, hj c₂, dist_cutPieceGraph hG v c₁,
      dist_cutPieceGraph hG v c₂, @SimpleGraph.dist_comm _ G y v,
      dist_eq_add_of_mem_cutPieceSet_ne hG hx₁ hy₂ hc, Nat.cast_add]
private noncomputable def pTC [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (emb : ∀ c, TreeEmbedding (cG v c) (cutPieceGraph_connected hG v c) (pRk hG v c))
    (j : ℕ) (c : CutVertexComp G v) : TC (cS v c) :=
  if hj : j < pRk hG v c then ⟨(emb c).tree ⟨j, hj⟩, fun x ↦ emb c x ⟨j, hj⟩⟩
  else ⟨FinMetricTree.trivial, fun _ ↦ Classical.choice FinMetricTree.trivial.instNonemptyPoint⟩
/-- Unconditional separable-graph rank upper bound
$\mathrm{prank}(G) \le \max_c \mathrm{prank}(D_c) + 1$. -/
theorem phylogeneticRank_le_sup_cutPieceGraph_add_one [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) [Fintype (CutVertexComp G v)] :
    phylogeneticRank G hG ≤ Finset.univ.sup (fun c ↦
      phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)) + 1 := by
  classical
  let r : ℕ := Finset.univ.sup (pRk hG v)
  let emb := fun c ↦ Classical.choice (exists_treeEmbedding_rank (cG v c)
    (cutPieceGraph_connected hG v c))
  let P : Fin (r + 1) → ∀ c, TC (cS v c) := fun j c ↦ if j.1 = r then ⟨pathMapTree _
    (cutPieceGraph_connected hG v c) (vM G v c), pathMap _ (cutPieceGraph_connected hG v c)
    (vM G v c)⟩ else pTC hG v emb j.1 c
  refine rkPC hG v (r + 1) P (fun j c x y ↦ ?_) (fun c x y hxy ↦ ?_) fun _ _ _ ↦
      ⟨⟨r, Nat.lt_succ_self r⟩, fun c x ↦ ?_⟩
  · dsimp only [P, pTC]; split_ifs with _ h
    exacts [dist_pathMap_le _ _ _ x y, (emb c).dist_coord_le ⟨j.1, h⟩ x y, by simp [tcd]]
  · obtain ⟨j₀, hj₀⟩ := (emb c).exists_coord_dist_eq (Or.inl hxy)
    have hlt := lt_of_lt_of_le j₀.2 (Finset.le_sup (f := pRk hG v) (Finset.mem_univ c))
    refine ⟨⟨j₀.1, by omega⟩, ?_⟩; dsimp only [P, pTC]; split_ifs with h1 h2
    exacts [(ne_of_lt hlt h1).elim, hj₀.ge, absurd j₀.2 h2]
  · dsimp only [P]; split_ifs with h; exacts [dist_pathMap_self_right _ _ _ x, (h rfl).elim]
/-- Exact wedge-sum rank formula $\mathrm{prank}(G) = \max_c \mathrm{prank}(D_c)$ whenever each
piece admits a minimal tree embedding whose `0`-th coordinate preserves distances to `v`. -/
theorem phylogeneticRank_eq_sup_cutPieceGraph_of_dist_base [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) [Fintype (CutVertexComp G v)]
    (hbase : ∀ c : CutVertexComp G v,
      ∃ ι : TreeEmbedding (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)
          (phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)),
        ∃ hpos : 0 < phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c),
          ∀ x : cutPieceSet G v c,
            dist (ι x ⟨0, hpos⟩) (ι ⟨v, mem_cutPieceSet_self G v c⟩ ⟨0, hpos⟩) =
              ((cutPieceGraph G v c).dist x ⟨v, mem_cutPieceSet_self G v c⟩ : ℝ)) :
    phylogeneticRank G hG = Finset.univ.sup (fun c ↦
      phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)) := by
  classical
  refine le_antisymm ?_ (sup_phylogeneticRank_cutPieceGraph_le hG v)
  let r : ℕ := Finset.univ.sup (pRk hG v); let emb := fun c ↦ (hbase c).choose
  refine rkPC hG v r (fun j c ↦ pTC hG v emb j.1 c) (fun j c x y ↦ by
      dsimp only [pTC]; split_ifs with h
      exacts [(emb c).dist_coord_le ⟨j.1, h⟩ x y, by simp [tcd]])
    (fun c x y hxy ↦ ?_) fun c₁ _ _ ↦ ⟨⟨0, lt_of_lt_of_le (hbase c₁).choose_spec.choose
      (Finset.le_sup (f := pRk hG v) (Finset.mem_univ c₁))⟩, fun c x ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := (emb c).exists_coord_dist_eq (Or.inl hxy)
    refine ⟨⟨j₀.1, lt_of_lt_of_le j₀.2 (Finset.le_sup (f := pRk hG v) (Finset.mem_univ c))⟩, ?_⟩
    dsimp only [pTC]; split_ifs with hj; exacts [hj₀.ge, absurd j₀.2 hj]
  · obtain ⟨hp, hb⟩ := (hbase c).choose_spec; dsimp only [pTC]
    split_ifs with hj; exacts [hb x, absurd hp hj]
/-- Exact wedge-sum rank formula $\mathrm{prank}(G) = \max_c \mathrm{prank}(D_c)$ whenever every
piece around `v` has phylogenetic rank at most `1`. -/
theorem phylogeneticRank_eq_sup_cutPieceGraph_of_le_one [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) [Fintype (CutVertexComp G v)]
    (hle : ∀ c : CutVertexComp G v,
      phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c) ≤ 1) :
    phylogeneticRank G hG = Finset.univ.sup (fun c ↦
      phylogeneticRank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)) := by
  refine phylogeneticRank_eq_sup_cutPieceGraph_of_dist_base hG v fun c ↦ ?_
  have h1 := le_antisymm (hle c) ((one_le_phylogeneticRank_iff _ _).mpr inferInstance)
  obtain ⟨ι⟩ := exists_treeEmbedding_rank (cutPieceGraph G v c) (cutPieceGraph_connected hG v c)
  refine ⟨ι, by omega, fun x ↦ ?_⟩; obtain ⟨j, hj⟩ := ι.exists_coord_dist_eq (u := x)
    (v := vM G v c) (Or.inr (by omega)); rwa [show j = ⟨0, by omega⟩ from Fin.ext (by omega)] at hj
end CutVertexPieces

section TwoWheelCounterexample
/-- Boolean adjacency predicate for the $9$-vertex separable graph $W_4 \vee_v W_4$ on `Fin 9`. -/
def twoWheelAdjBool (x y : Fin 9) : Bool :=
  let s (a b : ℕ) := (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) ||
    (a == 4 && b == 1)
  (x.1 == 0 && y.1 != 0) || (y.1 == 0 && x.1 != 0) || s x.1 y.1 || s y.1 x.1 ||
    (5 ≤ x.1 && 5 ≤ y.1 && (s (x.1 - 4) (y.1 - 4) || s (y.1 - 4) (x.1 - 4)))
/-- The $9$-vertex separable graph $W_4 \vee_v W_4$ on `Fin 9`, with hub `0` joined to two
vertex-disjoint $4$-cycles `{1, 2, 3, 4}` and `{5, 6, 7, 8}`. -/
def twoWheelWedgeGraph : SimpleGraph (Fin 9) where
  Adj x y := twoWheelAdjBool x y = true; symm := ⟨by decide⟩; loopless := ⟨by decide⟩
theorem twoWheelWedgeGraph_def (x y : Fin 9) :
    twoWheelWedgeGraph.Adj x y ↔ twoWheelAdjBool x y = true := Iff.rfl
/-- Decidability of adjacency in `twoWheelWedgeGraph`. -/
local instance instDecidableRelTwoWheelWedgeGraph : DecidableRel twoWheelWedgeGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (twoWheelAdjBool x y = true))
/-- `twoWheelWedgeGraph` is connected. -/
theorem twoWheelWedgeGraph_connected : twoWheelWedgeGraph.Connected :=
  have hr : ∀ z : Fin 9, twoWheelWedgeGraph.Reachable z 0 := fun z ↦ if hz : z = 0 then
    by subst hz; exact .refl 0 else
      ((by decide : ∀ w : Fin 9, w ≠ 0 → twoWheelWedgeGraph.Adj w 0) z hz).reachable
  { nonempty := ⟨0⟩, preconnected := fun x y ↦ (hr x).trans (hr y).symm }
private abbrev TW := twoWheelWedgeGraph
private abbrev hTW := twoWheelWedgeGraph_connected
private def twD (x y : Fin 9) : ℕ := if x == y then 0 else if twoWheelAdjBool x y then 1 else 2
private def twSame (a b : Fin 9) : Bool :=
  (a.1 ≤ 4 && b.1 ≤ 4) || ((a.1 == 0 || 5 ≤ a.1) && (b.1 == 0 || 5 ≤ b.1))
private lemma dist_tw (x y : Fin 9) : TW.dist x y = twD x y := by
  by_cases hxy : x = y; · subst hxy; simp [twD]
  by_cases hadj : twoWheelAdjBool x y = true; · simp [twD, hxy, hadj, ad1 (G := TW) hadj]
  obtain ⟨h1, h2⟩ := (by decide : ∀ a b : Fin 9, a ≠ b → ¬ twoWheelAdjBool a b = true →
    twoWheelAdjBool a 0 = true ∧ twoWheelAdjBool 0 b = true) x y hxy hadj
  have : TW.dist x y ≤ 2 := (SimpleGraph.dist_le (G := TW) (.cons h1 (.cons h2 .nil))).trans_eq rfl
  have : TW.dist x y ≠ 0 := mt hTW.dist_eq_zero_iff.mp hxy
  have : TW.dist x y ≠ 1 := fun h ↦ hadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
  simp only [twD, beq_iff_eq, hxy, hadj, ↓reduceIte, Bool.false_eq_true]; omega
private lemma wTwS {a b : {u : Fin 9 | u ≠ 0}}
    (q : (TW.induce {u : Fin 9 | u ≠ 0}).Walk a b) : a.1.1 ≤ 4 ↔ b.1.1 ≤ 4 :=
  Walk.rec Iff.rfl (fun hxy _ ih ↦ ((by decide : ∀ u v : {w : Fin 9 | w ≠ 0},
    (TW.induce {w | w ≠ 0}).Adj u v → (u.1.1 ≤ 4 ↔ v.1.1 ≤ 4)) _ _ hxy).trans ih) q
/-- Vertex `0` is a cut vertex of `twoWheelWedgeGraph`. -/
theorem twoWheelWedgeGraph_isCutVertex : twoWheelWedgeGraph.IsCutVertex 0 :=
  (isCutVertex_iff_nontrivial_connectedComponent hTW 0).mpr
    ⟨(TW.induce {u | u ≠ 0}).connectedComponentMk ⟨1, by decide⟩, (TW.induce
      {u | u ≠ 0}).connectedComponentMk ⟨5, by decide⟩, fun h ↦
        absurd ((wTwS (ConnectedComponent.eq.mp h).some).mp (by decide)) (by decide)⟩
private def twC (j : Fin 2) (u : Fin 9) : ℕ := if j.1 = 0 then
  (if u.1 = 1 ∨ u.1 = 5 then 0 else if u.1 = 3 ∨ u.1 = 7 then 2 else 1) else
  if u.1 = 2 ∨ u.1 = 6 then 0 else if u.1 = 4 ∨ u.1 = 8 then 2 else 1
private def twG (j : Fin 2) (a b : Fin 9) : ℕ := max (twC j a) (twC j b) - min (twC j a) (twC j b)
/-- Every piece of `twoWheelWedgeGraph` around the cut vertex `0` is a $4$-wheel of rank $\le 2$. -/
theorem phylogeneticRank_cutPieceGraph_twoWheelWedgeGraph_le
    (c : CutVertexComp twoWheelWedgeGraph 0) :
    phylogeneticRank (cutPieceGraph twoWheelWedgeGraph 0 c)
      (cutPieceGraph_connected twoWheelWedgeGraph_connected 0 c) ≤ 2 := by
  obtain ⟨u₀, hu₀⟩ := c.nonempty_supp
  have hs : ∀ z : cutPieceSet TW 0 c, z.1 = 0 ∨ (z.1.1 ≤ 4 ↔ u₀.1.1 ≤ 4) := fun ⟨z, hz⟩ ↦
    (mem_cutPieceSet_iff.mp hz).imp id fun ⟨_, hzc⟩ ↦ wTwS (ConnectedComponent.eq.mp
      (((ConnectedComponent.mem_supp_iff _ _).mp hzc).trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hu₀).symm)).some
  have hsame : ∀ x y : cutPieceSet TW 0 c, twSame x.1 y.1 = true := fun x y ↦ if hu : u₀.1.1 ≤ 4
    then (by decide : ∀ a b : Fin 9, a.1 ≤ 4 → b.1 ≤ 4 → twSame a b = true) x.1 y.1
      ((hs x).elim (fun h ↦ by rw [h]; decide) (·.mpr hu)) ((hs y).elim (fun h ↦ by rw [h]; decide)
        (·.mpr hu)) else (by decide : ∀ a b : Fin 9, (a = 0 ∨ 5 ≤ a.1) → (b = 0 ∨ 5 ≤ b.1) →
          twSame a b = true) x.1 y.1 ((hs x).elim Or.inl fun h ↦ Or.inr (by omega))
      ((hs y).elim Or.inl fun h ↦ Or.inr (by omega))
  let e := FinMetricTree.segmentIccIsometryEquiv 2 (by norm_num)
  let cd : Fin 2 → cutPieceSet TW 0 c → (FinMetricTree.segment 2 (by norm_num)).Point :=
    fun j x ↦ e.symm ⟨twC j x.1, ⟨Nat.cast_nonneg _,
      by exact_mod_cast (by decide : ∀ j u, twC j u ≤ 2) j x.1⟩⟩
  have hdc : ∀ j x y, dist (cd j x) (cd j y) = (twG j x.1 y.1 : ℝ) := fun j x y ↦ by
    rw [e.symm.isometry.dist_eq, Subtype.dist_eq, Real.dist_eq]; dsimp only [twG]
    rcases le_total (twC j x.1) (twC j y.1) with h | h <;>
      simp [h, Nat.cast_sub, abs_of_nonpos, abs_of_nonneg]
  refine phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofCoordMaps _
    (cutPieceGraph_connected hTW 0 c) 2 (fun _ ↦ FinMetricTree.segment 2 (by norm_num)) cd
    (fun j x y ↦ by rw [hdc, dist_cutPieceGraph hTW 0 c, dist_tw]; exact_mod_cast
      (by decide : ∀ j a b, twSame a b = true → twG j a b ≤ twD a b) j _ _ (hsame x y))
    fun x y _ ↦ ?_⟩
  rcases le_max_iff.mp ((by decide : ∀ a b, twSame a b = true → twD a b ≤ max (twG 0 a b)
    (twG 1 a b)) x.1 y.1 (hsame x y)) with h0 | h1 <;> [refine ⟨0, ?_⟩; refine ⟨1, ?_⟩] <;>
    rw [hdc, dist_cutPieceGraph hTW 0 c, dist_tw]
  exacts [by exact_mod_cast h0, by exact_mod_cast h1]
/-- The $9$-vertex wedge of two $4$-wheels $W_4 \vee_v W_4$ has phylogenetic rank `3`. -/
theorem phylogeneticRank_twoWheelWedgeGraph :
    phylogeneticRank twoWheelWedgeGraph twoWheelWedgeGraph_connected = 3 := by
  have hle3 : phylogeneticRank twoWheelWedgeGraph twoWheelWedgeGraph_connected ≤ 3 :=
    (phylogeneticRank_le_sup_cutPieceGraph_add_one hTW 0).trans (Nat.add_le_add_right
      (Finset.sup_le fun c _ ↦ phylogeneticRank_cutPieceGraph_twoWheelWedgeGraph_le c) 1)
  have hge2 : 2 ≤ phylogeneticRank twoWheelWedgeGraph twoWheelWedgeGraph_connected :=
    two_le_phylogeneticRank_of_fourPoint_lt hTW (s := 1) (t := 3) (u := 2) (v := 4)
      (by simp only [dist_tw]; decide)
  by_contra hne3; obtain ⟨emb⟩ := (by omega :
    phylogeneticRank twoWheelWedgeGraph twoWheelWedgeGraph_connected = 2) ▸
      exists_treeEmbedding_rank TW hTW
  have hd1 : ∀ (j : Fin 2) a b, twD a b = 1 → dist (emb a j) (emb b j) ≤ 1 :=
    fun j a b h ↦ (emb.dist_coord_le j a b).trans_eq (by rw [dist_tw, h]; simp)
  have ha2 : ∀ a c : Fin 9, twD a c = 2 → ∃ j : Fin 2, dist (emb a j) (emb c j) = 2 :=
    fun a c hac ↦ let ⟨j, hj⟩ := emb.exists_coord_dist_eq (u := a) (v := c) (Or.inl (by
      rintro rfl; revert a hac; decide)); ⟨j, hj.trans (by rw [dist_tw, hac]; norm_num)⟩
  have hh : ∀ a c b, twD a b = 1 → twD b c = 1 → twD a 0 = 1 → twD c 0 = 1 → twD a c = 2 →
      ∃ j : Fin 2, dist (emb a j) (emb c j) = 2 ∧ dist (emb b j) (emb 0 j) = 0 :=
    fun a c b hab hbc ha0 hc0 hac ↦ let ⟨j, hj⟩ := ha2 a c hac
    ⟨j, hj, by
      rcases le_max_iff.mp (Metric.satisfiesFourPointCondition_iff.mp
          (Metric.IsRealTree.satisfiesFourPointCondition (emb.tree j).Point) (emb a j) (emb c j)
          (emb b j) (emb 0 j)) with h | h <;>
        linarith [hd1 j a b hab, hd1 j b c hbc, hd1 j a 0 ha0, hd1 j c 0 hc0, dist_nonneg
          (x := emb b j) (y := emb 0 j), _root_.dist_comm (emb c j) (emb b j),
          _root_.dist_comm (emb c j) (emb 0 j)]⟩
  obtain ⟨j₁, -, hf2⟩ := hh 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨k₁, hk₁, ht6⟩ := hh 5 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨k₂, -, ht5⟩ := hh 6 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hkill : ∀ t (b : Fin 2), twD 2 t = 2 → twD 0 t = 1 → j₁ ≠ b →
      dist (emb t b) (emb 0 b) = 0 → False := fun t b h2t h0t hjb htb ↦ by
    obtain ⟨m, hm⟩ := ha2 2 t h2t
    rcases (by fin_cases m <;> fin_cases j₁ <;> fin_cases b <;> tauto : m = j₁ ∨ m = b) with
      rfl | rfl
    · linarith [hf2, hd1 m 0 t h0t, _root_.dist_triangle (emb 2 m) (emb 0 m) (emb t m)]
    · linarith [htb, hd1 m 2 0 (by decide), _root_.dist_comm (emb 0 m) (emb t m),
        _root_.dist_triangle (emb 2 m) (emb 0 m) (emb t m)]
  by_cases hjk : j₁ = k₂
  · subst hjk; refine hkill 6 k₁ (by decide) (by decide) (fun h ↦ ?_) ht6; subst h
    linarith [hk₁, ht5, hd1 j₁ 0 7 (by decide),
      _root_.dist_triangle (emb 5 j₁) (emb 0 j₁) (emb 7 j₁)]
  · exact hkill 5 k₂ (by decide) (by decide) hjk ht5
/-- On `twoWheelWedgeGraph`, the maximum piece phylogenetic rank across cut vertex `0` is `2`. -/
theorem sup_phylogeneticRank_cutPieceGraph_twoWheelWedgeGraph :
    Finset.univ.sup (fun c ↦ phylogeneticRank (cutPieceGraph twoWheelWedgeGraph 0 c)
      (cutPieceGraph_connected twoWheelWedgeGraph_connected 0 c)) = 2 :=
  have hge := phylogeneticRank_le_sup_cutPieceGraph_add_one hTW 0
  have := Finset.sup_le (s := Finset.univ) fun c _ ↦
    phylogeneticRank_cutPieceGraph_twoWheelWedgeGraph_le c
  by rw [phylogeneticRank_twoWheelWedgeGraph] at hge; omega
end TwoWheelCounterexample

/-! ### 2. Graph Substitution $G[v \to H]$ and Diameter-$2$ Rank Subadditivity -/
section GraphSubstitution
variable {V W : Type*}
/-- The *graph substitution* $G[v \to H]$ on `{u : V // u ≠ v} ⊕ W`, replacing vertex `v` of `G`
by a copy of `H` joined to the neighbourhood of `v` in `G`. -/
def graphSubst (G : SimpleGraph V) (v : V) (H : SimpleGraph W) :
    SimpleGraph ({u : V // u ≠ v} ⊕ W) where
  Adj | .inl u₁, .inl u₂ => G.Adj u₁.1 u₂.1 | .inl u, .inr _ => G.Adj u.1 v
      | .inr _, .inl u => G.Adj v u.1 | .inr w₁, .inr w₂ => H.Adj w₁ w₂
  symm := ⟨fun x y h ↦ by rcases x <;> rcases y; exacts [h.symm, h.symm, h.symm, h.symm]⟩
  loopless := ⟨fun x h ↦ by rcases x with u | w; exacts [G.ne_of_adj h rfl, H.ne_of_adj h rfl]⟩
theorem graphSubst_def (G : SimpleGraph V) (v : V) (H : SimpleGraph W)
    (x y : {u : V // u ≠ v} ⊕ W) : (graphSubst G v H).Adj x y = match x, y with
      | .inl u₁, .inl u₂ => G.Adj u₁.1 u₂.1 | .inl u, .inr _ => G.Adj u.1 v
      | .inr _, .inl u => G.Adj v u.1 | .inr w₁, .inr w₂ => H.Adj w₁ w₂ := by
  rcases x <;> rcases y <;> rfl
@[simp, grind =] theorem graphSubst_adj_iff (G : SimpleGraph V) (v : V) (H : SimpleGraph W)
    (x y : {u : V // u ≠ v} ⊕ W) : (graphSubst G v H).Adj x y ↔ match x, y with
      | .inl u₁, .inl u₂ => G.Adj u₁.1 u₂.1 | .inl u, .inr _ => G.Adj u.1 v
      | .inr _, .inl u => G.Adj u.1 v | .inr w₁, .inr w₂ => H.Adj w₁ w₂ := by
  rcases x with _ | _ <;> rcases y with u₂ | _
  exacts [Iff.rfl, Iff.rfl, G.adj_comm v u₂.1, Iff.rfl]
/-- Canonical vertex embedding of `G` into `graphSubst G v H` identifying `v` with `w₀ : W`. -/
noncomputable def graphSubstEmbed (v : V) (w₀ : W) (u : V) : {x : V // x ≠ v} ⊕ W := by
  classical exact if h : u = v then .inr w₀ else .inl ⟨u, h⟩
theorem graphSubstEmbed_def [DecidableEq V] (v : V) (w₀ : W) (u : V) :
    graphSubstEmbed v w₀ u = if h : u = v then .inr w₀ else .inl ⟨u, h⟩ := by
  dsimp only [graphSubstEmbed]; congr
@[simp, grind =] theorem graphSubstEmbed_self (v : V) (w₀ : W) :
    graphSubstEmbed v w₀ v = .inr w₀ := by classical simp [graphSubstEmbed]
@[simp, grind =] theorem graphSubstEmbed_of_ne {v u : V} (h : u ≠ v) (w₀ : W) :
    graphSubstEmbed v w₀ u = .inl ⟨u, h⟩ := by classical simp [graphSubstEmbed, h]
private def gsRet (v : V) : {u : V // u ≠ v} ⊕ W → V | .inl u => u.1 | .inr _ => v
private lemma gsEA {G : SimpleGraph V} (v : V) (H : SimpleGraph W) (w₀ : W) {x y : V}
    (h : G.Adj x y) : (graphSubst G v H).Adj (graphSubstEmbed v w₀ x) (graphSubstEmbed v w₀ y) := by
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (G.ne_of_adj h (hx.trans hy.symm)).elim
  · subst hx; simpa [graphSubstEmbed_of_ne hy] using h.symm
  · subst hy; simpa [graphSubstEmbed_of_ne hx] using h
  · simpa [graphSubstEmbed_of_ne hx, graphSubstEmbed_of_ne hy] using h
private lemma dGsRet {G : SimpleGraph V} (hG : G.Connected) (v : V) (H : SimpleGraph W)
    {a b : {u : V // u ≠ v} ⊕ W} (hGH : (graphSubst G v H).Connected) :
    G.dist (gsRet v a) (gsRet v b) ≤ (graphSubst G v H).dist a b :=
  (drl hG (gsRet v) (fun {x y} hxy ↦ by rcases x <;> rcases y; exacts [(ad1 (G := G) hxy).le,
    (ad1 (G := G) hxy).le, (ad1 (G := G) hxy).le, by simp [gsRet]])
    (hGH.geodesicWalk a b)).trans_eq (hGH.geodesicWalk_length a b)
/-- If `G` and `H` are connected, the substitution graph `graphSubst G v H` is connected. -/
theorem connected_graphSubst {G : SimpleGraph V} {v : V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) : (graphSubst G v H).Connected :=
  let w₀ := hH.nonempty.some
  have hr : ∀ z : {u : V // u ≠ v} ⊕ W, (graphSubst G v H).Reachable (.inr w₀) z := fun
    | .inl u => ⟨((hG.geodesicWalk v u.1).map ⟨graphSubstEmbed v w₀, fun h ↦ gsEA v H w₀ h⟩).copy
        (graphSubstEmbed_self v w₀) (graphSubstEmbed_of_ne u.2 w₀)⟩
    | .inr w => ⟨(hH.geodesicWalk w₀ w).map ⟨Sum.inr, fun h ↦ h⟩⟩
  { preconnected := fun x y ↦ (hr x).symm.trans (hr y), nonempty := ⟨.inr w₀⟩ }
/-- Identifying `v` with any `w₀ : W` embeds `G` isometrically into `graphSubst G v H`. -/
theorem isIsometricMap_graphSubst {G : SimpleGraph V} {v : V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (w₀ : W) :
    IsIsometricMap G (graphSubst G v H) (graphSubstEmbed v w₀) := by
  rw [isIsometricMap_iff]
  refine ⟨fun _ _ h ↦ gsEA v H w₀ h, fun x y ↦ le_antisymm (hdl hG
    ⟨graphSubstEmbed v w₀, fun h ↦ gsEA v H w₀ h⟩ x y) ?_⟩
  have hle := dGsRet hG v H (a := graphSubstEmbed v w₀ x) (b := graphSubstEmbed v w₀ y)
    (connected_graphSubst hG hH)
  rwa [show gsRet v (graphSubstEmbed v w₀ x) = x by by_cases hx : x = v <;> simp [hx, gsRet],
    show gsRet v (graphSubstEmbed v w₀ y) = y by by_cases hy : y = v <;> simp [hy, gsRet]] at hle
/-- Monotonicity $\mathrm{prank}(G) \le \mathrm{prank}(G[v \to H])$ under graph substitution. -/
theorem phylogeneticRank_le_graphSubst [Finite V] [Finite W] {G : SimpleGraph V} {v : V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    phylogeneticRank G hG ≤ phylogeneticRank (graphSubst G v H) (connected_graphSubst hG hH) :=
  phylogeneticRank_le_of_isIsometricMap hG (connected_graphSubst hG hH)
    (isIsometricMap_graphSubst hG hH hH.nonempty.some)
/-- If `H` has diameter at most `2`, then
$\mathrm{prank}(G[v \to H]) \le \mathrm{prank}(G) + \mathrm{prank}(H)$. -/
theorem phylogeneticRank_graphSubst_le_add [Finite V] [Finite W] {G : SimpleGraph V} {v : V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hdiam : ∀ w₁ w₂ : W, H.dist w₁ w₂ ≤ 2) :
    phylogeneticRank (graphSubst G v H) (connected_graphSubst hG hH) ≤
      phylogeneticRank G hG + phylogeneticRank H hH := by
  classical
  cases nonempty_fintype W; let hGH := connected_graphSubst (v := v) hG hH
  obtain ⟨ι⟩ := exists_treeEmbedding_rank G hG; obtain ⟨κ⟩ := exists_treeEmbedding_rank H hH
  have hc : ∀ j : Fin (phylogeneticRank H hH), ∃ p : (κ.tree j).Point, ∀ w : W,
      dist (κ w j) p ≤ 1 := fun j ↦
    let ⟨p, hp⟩ := Metric.IsRealTree.exists_center_dist_le_half (Finset.univ_nonempty_iff.mpr
      hH.nonempty) (fun w : W ↦ κ w j) (D := 2) (by norm_num) fun w₁ _ w₂ _ ↦
        (κ.dist_coord_le j w₁ w₂).trans (by exact_mod_cast hdiam w₁ w₂)
    ⟨p, fun w ↦ (hp w (Finset.mem_univ w)).trans_eq (by norm_num)⟩
  let c₁ : Fin _ → TC ({u : V // u ≠ v} ⊕ W) := fun i ↦ ⟨ι.tree i, fun z ↦ ι (gsRet v z) i⟩
  let c₂ : Fin _ → TC ({u : V // u ≠ v} ⊕ W) :=
    fun j ↦ ⟨κ.tree j, fun | .inl _ => (hc j).choose | .inr w => κ w j⟩
  have hl : ∀ w x y, gsRet v x ≠ gsRet v y → graphSubstEmbed v w (gsRet v x) = x →
      graphSubstEmbed v w (gsRet v y) = y →
      ∃ i, ((graphSubst G v H).dist x y : ℝ) ≤ dist ((c₁ i).2 x) ((c₁ i).2 y) :=
    fun w x y hne hx hy ↦ let ⟨i, hi⟩ := ι.exists_coord_dist_eq (Or.inl hne)
    ⟨i, by have he := ((isIsometricMap_iff _ _ _).mp
      (isIsometricMap_graphSubst (v := v) hG hH w)).2 (gsRet v x) (gsRet v y)
           rw [hx, hy] at he; dsimp only [c₁]; rw [hi, he]⟩
  refine rkAdd hGH _ _ c₁ c₂ (fun i _ _ ↦ (ι.dist_coord_le i _ _).trans (by
      exact_mod_cast dGsRet hG v H hGH)) (fun j ↦ dist_le_graph_dist_of_adj hGH fun {a b} had ↦ by
      rcases a with _ | w₁ <;> rcases b with _ | w₂; · simp [c₂]
      · dsimp only [c₂]; rw [_root_.dist_comm]; exact (hc j).choose_spec w₂
      · exact (hc j).choose_spec w₁
      · exact (κ.dist_coord_le j w₁ w₂).trans_eq (by rw [ad1 (G := H) had, Nat.cast_one]))
    fun x y hxy ↦ ?_
  rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
  exacts [Or.inl (hl hH.nonempty.some _ _ (fun h ↦ hxy (congrArg Sum.inl (Subtype.ext h)))
      (graphSubstEmbed_of_ne u₁.2 _) (graphSubstEmbed_of_ne u₂.2 _)),
    Or.inl (hl w₂ _ _ u₁.2 (graphSubstEmbed_of_ne u₁.2 w₂) (graphSubstEmbed_self v w₂)),
    Or.inl (hl w₁ _ _ u₂.2.symm (graphSubstEmbed_self v w₁) (graphSubstEmbed_of_ne u₂.2 w₁)),
    let ⟨j, hj⟩ := κ.exists_coord_dist_eq (Or.inl fun h ↦ hxy (congrArg Sum.inr h))
    Or.inr ⟨j, by dsimp only [c₂]; rw [hj]; exact_mod_cast
      (hdl (G₂ := graphSubst G v H) hH ⟨Sum.inr, fun h ↦ h⟩ w₁ w₂)⟩]
end GraphSubstitution

/-! ### 3. Joining a Path of Length $n - 1$ Across an Edge -/
section JoinPathGraph
variable {V : Type*}
/-- The graph obtained from `G` by attaching `n - 2` new vertices (`Fin (n - 2)`) as a path of
length `n - 1` between `v` and `w`. -/
def joinPathGraph (G : SimpleGraph V) (v w : V) (n : ℕ) : SimpleGraph (V ⊕ Fin (n - 2)) where
  Adj | .inl x, .inl y => G.Adj x y | .inl x, .inr i => (x = v ∧ i.1 = 0) ∨ (x = w ∧ i.1 + 3 = n)
      | .inr i, .inl x => (x = v ∧ i.1 = 0) ∨ (x = w ∧ i.1 + 3 = n)
      | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun x y h ↦ by rcases x <;> rcases y; exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | i; · exact G.ne_of_adj h rfl
    · change i.1 + 1 = i.1 ∨ i.1 + 1 = i.1 at h; omega⟩
theorem joinPathGraph_def (G : SimpleGraph V) (v w : V) (n : ℕ) (a b : V ⊕ Fin (n - 2)) :
    (joinPathGraph G v w n).Adj a b = match a, b with
      | .inl x, .inl y => G.Adj x y | .inl x, .inr i => (x = v ∧ i.1 = 0) ∨ (x = w ∧ i.1 + 3 = n)
      | .inr i, .inl x => (x = v ∧ i.1 = 0) ∨ (x = w ∧ i.1 + 3 = n)
      | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by rcases a <;> rcases b <;> rfl
@[simp, grind =] theorem joinPathGraph_adj_iff (G : SimpleGraph V) (v w : V) (n : ℕ)
    (a b : V ⊕ Fin (n - 2)) : (joinPathGraph G v w n).Adj a b ↔ match a, b with
      | .inl x, .inl y => G.Adj x y | .inl x, .inr i => (x = v ∧ i.1 = 0) ∨ (x = w ∧ i.1 + 3 = n)
      | .inr i, .inl x => (x = v ∧ i.1 = 0) ∨ (x = w ∧ i.1 + 3 = n)
      | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by rcases a <;> rcases b <;> rfl
/-- Cyclic vertex map `Fin n → V ⊕ Fin (n - 2)` tracing `v = v₁, v₂, ..., vₙ = w`. -/
def joinPathCycleMap (v w : V) {n : ℕ} (hn : 3 ≤ n) (t : Fin n) : V ⊕ Fin (n - 2) :=
  if t.1 = 0 then .inl v else if htn : t.1 < n - 1 then .inr ⟨t.1 - 1, by omega⟩ else .inl w
theorem joinPathCycleMap_def (v w : V) {n : ℕ} (hn : 3 ≤ n) (t : Fin n) :
    joinPathCycleMap v w hn t = if t.1 = 0 then .inl v
      else if htn : t.1 < n - 1 then .inr ⟨t.1 - 1, by omega⟩ else .inl w := by rfl
@[simp, grind =] theorem joinPathCycleMap_zero (v w : V) {n : ℕ} (hn : 3 ≤ n) :
    joinPathCycleMap v w hn ⟨0, by omega⟩ = .inl v := by simp [joinPathCycleMap]
@[simp, grind =] theorem joinPathCycleMap_last (v w : V) {n : ℕ} (hn : 3 ≤ n) :
    joinPathCycleMap v w hn ⟨n - 1, by omega⟩ = .inl w := by
  simp [joinPathCycleMap, show n - 1 ≠ 0 by omega]
@[simp, grind =] theorem joinPathCycleMap_succ (v w : V) {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    joinPathCycleMap v w hn ⟨i.1 + 1, by omega⟩ = .inr i := by
  simp [joinPathCycleMap, show i.1 + 1 < n - 1 by have := i.2; omega]
private abbrev jpG (G : SimpleGraph V) := joinPathGraph G
private abbrev jpM (v w : V) {n : ℕ} (hn : 3 ≤ n) := joinPathCycleMap v w hn
private abbrev jpInl (G : SimpleGraph V) (v w : V) (n : ℕ) : G →g jpG G v w n := ⟨Sum.inl, id⟩
private lemma adj1 {G : SimpleGraph V} (hG : G.Connected) {v w : V} (hvw : G.Adj v w) (x : V) :
    G.dist x v ≤ G.dist x w + 1 ∧ G.dist x w ≤ G.dist x v + 1 :=
  ⟨by have h1 := hG.dist_triangle (u := x) (v := w) (w := v)
      rwa [@SimpleGraph.dist_comm _ G w v, ad1 hvw] at h1,
    (hG.dist_triangle (u := x) (v := v) (w := w)).trans_eq (by rw [ad1 hvw])⟩
private lemma jpCA {G : SimpleGraph V} {v w : V} (hvw : G.Adj v w) {n : ℕ} (hn : 3 ≤ n)
    {s t : Fin n} (hadj : (cycleGraph n).Adj s t) :
    (jpG G v w n).Adj (jpM v w hn s) (jpM v w hn t) := by
  suffices h : ∀ a b : Fin n, (b - a).1 = 1 → (jpG G v w n).Adj (jpM v w hn a) (jpM v w hn b)
    from (cycleGraph_adj'.mp hadj).elim (fun h1 ↦ (h t s h1).symm) (h s t)
  intro a b hba; have := a.2; have := b.2; rw [Fin.sub_def] at hba; dsimp only at hba
  have hba' : b.1 = a.1 + 1 ∨ (a.1 = n - 1 ∧ b.1 = 0) := by
    by_cases hab : a.1 ≤ b.1
    · rw [show n - a.1 + b.1 = n + (b.1 - a.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at hba; left; omega
    · rw [show n - a.1 + b.1 = n - (a.1 - b.1) by omega, Nat.mod_eq_of_lt (by omega)] at hba
      right; omega
  rcases hba' with hb | ⟨ha, hb⟩
  · by_cases ha0 : a.1 = 0
    · simp only [jpM, joinPathCycleMap, ha0, show b.1 ≠ 0 by omega, ↓reduceIte,
        show b.1 < n - 1 by omega, ↓reduceDIte]; exact Or.inl ⟨rfl, by dsimp only; omega⟩
    · by_cases hbl : b.1 < n - 1 <;> simp only [jpM, joinPathCycleMap, ha0, show b.1 ≠ 0 by omega,
        ↓reduceIte, show a.1 < n - 1 by omega, hbl, ↓reduceDIte]
      exacts [Or.inl (by dsimp only; omega), Or.inr ⟨rfl, by dsimp only; omega⟩]
  · simp only [jpM, joinPathCycleMap, hb, show a.1 ≠ 0 by omega, ↓reduceIte,
      show ¬ a.1 < n - 1 by omega, ↓reduceDIte]; exact hvw.symm
private abbrev jpCyc {G : SimpleGraph V} {v w : V} (hvw : G.Adj v w) {n : ℕ} (hn : 3 ≤ n) :
    cycleGraph n →g jpG G v w n := ⟨jpM v w hn, fun h ↦ jpCA hvw hn h⟩
/-- If `G` is connected, `G.Adj v w`, and `3 ≤ n`, then `joinPathGraph G v w n` is connected. -/
theorem connected_joinPathGraph {G : SimpleGraph V} {v w : V} {n : ℕ} (hG : G.Connected)
    (hvw : G.Adj v w) (hn : 3 ≤ n) : (joinPathGraph G v w n).Connected :=
  have hr : ∀ z : V ⊕ Fin (n - 2), (jpG G v w n).Reachable (.inl v) z := fun
    | .inl x => ⟨(hG.geodesicWalk v x).map (jpInl G v w n)⟩
    | .inr i => ⟨(((connected_cycleGraph (n := n) (by omega)).geodesicWalk ⟨0, by omega⟩
        ⟨i.1 + 1, by omega⟩).map (jpCyc hvw hn)).copy (joinPathCycleMap_zero v w hn)
        (joinPathCycleMap_succ v w hn i)⟩
  { preconnected := fun x y ↦ (hr x).symm.trans (hr y), nonempty := ⟨.inl v⟩ }
private noncomputable def jpP (G : SimpleGraph V) (v w : V) (n : ℕ) (x : V) : V ⊕ Fin (n - 2) → ℕ
  | .inl y => G.dist x y | .inr i => min (G.dist x v + (i.1 + 1)) (G.dist x w + (n - 2 - i.1))
private lemma jpPL {G : SimpleGraph V} {v w : V} (hG : G.Connected) (hvw : G.Adj v w) {n : ℕ}
    (hn : 3 ≤ n) (x : V) {a b : V ⊕ Fin (n - 2)} (p : (jpG G v w n).Walk a b) :
    jpP G v w n x b ≤ jpP G v w n x a + p.length := by
  obtain ⟨_, _⟩ := adj1 hG hvw x
  induction p with | nil => simp | @cons c d _ hcd _ ih =>
    suffices jpP G v w n x d ≤ jpP G v w n x c + 1 by simp only [Walk.length_cons]; omega
    rcases c with y₁ | i <;> rcases d with y₂ | j
    · exact (hG.dist_triangle (u := x) (v := y₁) (w := y₂)).trans_eq (by rw [ad1 (G := G) hcd]; rfl)
    · have := j.2; rcases hcd with ⟨hy, _⟩ | ⟨hy, _⟩ <;> (rw [hy]; dsimp only [jpP]; omega)
    · have := i.2; rcases hcd with ⟨hy, _⟩ | ⟨hy, _⟩ <;> (rw [hy]; dsimp only [jpP]; omega)
    · have := i.2; have := j.2; rcases hcd with _ | _ <;> (dsimp only [jpP]; omega)
/-- `G` embeds isometrically into `joinPathGraph G v w n` via `Sum.inl`. -/
theorem isIsometricMap_inl_joinPathGraph {G : SimpleGraph V} {v w : V} {n : ℕ}
    (hG : G.Connected) (hvw : G.Adj v w) (hn : 3 ≤ n) :
    IsIsometricMap G (joinPathGraph G v w n) Sum.inl := by
  rw [isIsometricMap_iff]; refine ⟨fun _ _ h ↦ h, fun x y ↦ le_antisymm
    (hdl hG (jpInl G v w n) x y) ?_⟩; have hH := connected_joinPathGraph hG hvw hn
  simpa [jpP, hH.geodesicWalk_length] using jpPL hG hvw hn x (hH.geodesicWalk (.inl x) (.inl y))
/-- Exact distance in `joinPathGraph G v w n` between `x : V` and `joinPathCycleMap v w hn t`. -/
theorem dist_inl_joinPathCycleMap {G : SimpleGraph V} {v w : V} {n : ℕ} (hG : G.Connected)
    (hvw : G.Adj v w) (hn : 3 ≤ n) (x : V) (t : Fin n) :
    (joinPathGraph G v w n).dist (.inl x) (joinPathCycleMap v w hn t) =
      min (G.dist x v + t.1) (G.dist x w + (n - 1 - t.1)) := by
  have ht := t.2; have hH := connected_joinPathGraph hG hvw hn
  have hC := connected_cycleGraph (n := n) (by omega)
  have hvia : ∀ (u : V) (t₀ : Fin n), jpM v w hn t₀ = .inl u →
      (jpG G v w n).dist (.inl x) (jpM v w hn t) ≤ G.dist x u + (cycleGraph n).dist t₀ t :=
    fun u t₀ hu ↦ (SimpleGraph.dist_le (((hG.geodesicWalk x u).map (jpInl G v w n)).append
      (((hC.geodesicWalk t₀ t).map (jpCyc hvw hn)).copy hu rfl))).trans_eq (by simp)
  refine le_antisymm (le_min ((hvia v ⟨0, by omega⟩ (joinPathCycleMap_zero v w hn)).trans
      (by rw [dist_cycleGraph_val]; dsimp only; omega))
    ((hvia w ⟨n - 1, by omega⟩ (joinPathCycleMap_last v w hn)).trans
      (by rw [dist_cycleGraph_val]; dsimp only; omega))) ?_
  have hp := jpPL hG hvw hn x (hH.geodesicWalk (.inl x) (jpM v w hn t))
  rw [jpP, SimpleGraph.dist_self, zero_add, hH.geodesicWalk_length] at hp
  obtain ⟨_, _⟩ := adj1 hG hvw x; refine le_trans ?_ hp
  simp only [jpM, joinPathCycleMap]; split_ifs <;> dsimp only [jpP] <;> omega
/-- The attached $n$-cycle embeds isometrically into `joinPathGraph G v w n`. -/
theorem isIsometricMap_cycle_joinPathGraph {G : SimpleGraph V} {v w : V} {n : ℕ}
    (hG : G.Connected) (hvw : G.Adj v w) (hn : 3 ≤ n) :
    IsIsometricMap (cycleGraph n) (joinPathGraph G v w n) (joinPathCycleMap v w hn) := by
  classical
  have hC := connected_cycleGraph (n := n) (by omega)
  have hH := connected_joinPathGraph hG hvw hn; rw [isIsometricMap_iff]
  refine ⟨fun _ _ h ↦ jpCA hvw hn h, fun s t ↦ le_antisymm (hdl hC (jpCyc hvw hn) s t) ?_⟩
  let ret : V ⊕ Fin (n - 2) → Fin n
    | .inl u => by classical exact if u = w then ⟨n - 1, by omega⟩ else ⟨0, by omega⟩
    | .inr i => ⟨i.1 + 1, by omega⟩
  have hr : ∀ a : Fin n, ret (jpM v w hn a) = a := fun a ↦ by
    have := a.2; simp only [joinPathCycleMap]; split_ifs with ha0 _ <;> ext
    exacts [by simp [ret, hvw.ne, ha0], by dsimp only [ret]; omega,
      by dsimp only [ret]; simp only [↓reduceIte]; omega]
  have hle := drl hC ret (fun {x y} hxy ↦ by
    have hlr : ∀ (x : V) (j : Fin (n - 2)), (jpG G v w n).Adj (.inl x) (.inr j) →
        (cycleGraph n).dist (ret (.inl x)) (ret (.inr j)) ≤ 1 := fun x j hxy ↦ by
      have := j.2; rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
        (rw [hx]; simp only [ret, hvw.ne, ↓reduceIte, dist_cycleGraph_val]; omega)
    rcases x with x | i <;> rcases y with y | j
    · dsimp only [ret]; split_ifs <;> simp only [dist_cycleGraph_val] <;> omega
    · exact hlr x j hxy
    · rw [@SimpleGraph.dist_comm _ (cycleGraph n)]; exact hlr y i hxy.symm
    · have := i.2; have := j.2; rcases hxy with _ | _ <;>
        (simp only [ret, dist_cycleGraph_val]; omega))
    (hH.geodesicWalk (jpM v w hn s) (jpM v w hn t))
  rwa [hr s, hr t, hH.geodesicWalk_length] at hle
/-- Lower bound $\max\{\mathrm{prank}(G), \mathrm{prank}(C_n)\} \le \mathrm{prank}(H)$ when joining
a path of length $n - 1$ across an edge `v w` of `G`. -/
theorem max_phylogeneticRank_le_joinPathGraph [Finite V] {G : SimpleGraph V} {v w : V} {n : ℕ}
    (hG : G.Connected) (hvw : G.Adj v w) (hn : 3 ≤ n) :
    max (phylogeneticRank G hG)
        (phylogeneticRank (cycleGraph n) (connected_cycleGraph (by omega))) ≤
      phylogeneticRank (joinPathGraph G v w n) (connected_joinPathGraph hG hvw hn) :=
  max_le (phylogeneticRank_le_of_isIsometricMap hG (connected_joinPathGraph hG hvw hn)
      (isIsometricMap_inl_joinPathGraph hG hvw hn))
    (phylogeneticRank_le_of_isIsometricMap (connected_cycleGraph (by omega))
      (connected_joinPathGraph hG hvw hn) (isIsometricMap_cycle_joinPathGraph hG hvw hn))
/-- Subadditivity $\mathrm{prank}(H) \le \mathrm{prank}(G) + \mathrm{prank}(C_n)$ when joining a
path of length $n - 1$ across an edge `v w` of `G`. -/
theorem phylogeneticRank_joinPathGraph_le_add [Finite V] {G : SimpleGraph V} {v w : V} {n : ℕ}
    (hG : G.Connected) (hvw : G.Adj v w) (hn : 3 ≤ n) :
    phylogeneticRank (joinPathGraph G v w n) (connected_joinPathGraph hG hvw hn) ≤
      phylogeneticRank G hG +
        phylogeneticRank (cycleGraph n) (connected_cycleGraph (by omega)) := by
  let H := jpG G v w n; let hH := connected_joinPathGraph hG hvw hn
  obtain ⟨ι⟩ := exists_treeEmbedding_rank G hG
  let cr : V ⊕ Fin (n - 2) → V | .inl x => x | .inr _ => v
  let c₁ : Fin _ → TC (V ⊕ Fin (n - 2)) := fun i ↦ ⟨ι.tree i, fun z ↦ ι (cr z) i⟩
  have hcr : ∀ i a b, tcd (c₁ i) a b ≤ (H.dist a b : ℝ) := fun i ↦
    dist_le_graph_dist_of_adj hH fun {a b} hadj ↦ by
      have hlr : ∀ (x : V) (t : Fin (n - 2)), H.Adj (.inl x) (.inr t) →
          dist (ι (cr (.inl x)) i) (ι (cr (.inr t)) i) ≤ 1 := fun x _ hxt ↦ by
        rcases hxt with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx]
        exacts [by simp [cr], (ι.dist_coord_le i w v).trans_eq (by simp [ad1 hvw.symm])]
      dsimp only [c₁, tcd]; rcases a with x | s <;> rcases b with y | t
      exacts [(ι.dist_coord_le i x y).trans_eq (by simp [ad1 (G := G) hadj]), hlr x t hadj,
        by rw [_root_.dist_comm]; exact hlr y s hadj.symm, by simp [cr]]
  have hpr : ∀ {x y : V}, Sum.inl x ≠ (Sum.inl y : V ⊕ Fin (n - 2)) →
      ∃ i, (H.dist (.inl x) (.inl y) : ℝ) ≤ dist ((c₁ i).2 (.inl x)) ((c₁ i).2 (.inl y)) :=
    fun {x y} hxy ↦ let ⟨i, hi⟩ := ι.exists_coord_dist_eq (Or.inl fun h ↦ hxy (congrArg Sum.inl h))
      ⟨i, by dsimp only [c₁, cr]; rw [hi, ((isIsometricMap_iff G H Sum.inl).mp
        (isIsometricMap_inl_joinPathGraph hG hvw hn)).2]⟩
  by_cases hn3 : n = 3
  · subst hn3; rw [phylogeneticRank_cycleGraph_three]
    let c₂ : Fin 1 → TC (V ⊕ Fin 1) :=
      fun _ ↦ ⟨pathMapTree H hH (.inr ⟨0, by omega⟩), pathMap H hH (.inr ⟨0, by omega⟩)⟩
    refine rkAdd hH _ 1 c₁ c₂ hcr (fun _ ↦ dist_pathMap_le H hH _) fun a b hab ↦ ?_
    rcases a with x | s <;> rcases b with y | t
    exacts [Or.inl (hpr hab), Or.inr ⟨0, by dsimp only [c₂]; rw [show t = ⟨0, by omega⟩ from
        Fin.ext (by omega), dist_pathMap_self_right]⟩,
      Or.inr ⟨0, by dsimp only [c₂]; rw [show s = ⟨0, by omega⟩ from Fin.ext (by omega),
        dist_pathMap_self_left]⟩, (hab (congrArg Sum.inr (Fin.ext (by omega)))).elim]
  · have hn4 : 4 ≤ n := by omega
    rw [phylogeneticRank_cycleGraph hn4]
    let cyc := jpM v w hn; have hcyc := (isIsometricMap_iff (cycleGraph n) H cyc).mp
      (isIsometricMap_cycle_joinPathGraph hG hvw hn); let x₁ : Fin n := ⟨1, by omega⟩
    let base : Fin ((n + 1) / 2) → V ⊕ Fin (n - 2) := fun j ↦ cyc (cycleConsecutiveVertex x₁ j)
    let c₂ : Fin ((n + 1) / 2) → TC (V ⊕ Fin (n - 2)) :=
      fun j ↦ ⟨pathMapTree H hH (base j), pathMap H hH (base j)⟩
    have hc : ∀ x (i : Fin (n - 2)), ∃ j, (H.dist (.inl x) (.inr i) : ℝ) ≤
        dist ((c₂ j).2 (.inl x)) ((c₂ j).2 (.inr i)) := fun x i ↦ by
      let s := i.1 + 1; have := i.2
      let r := if s < n / 2 then n / 2 - 1 else if s ≤ (n + 1) / 2 then s else (n + 1) / 2
      have : 1 ≤ r ∧ r ≤ (n + 1) / 2 := by dsimp only [r]; split_ifs <;> omega
      let j : Fin ((n + 1) / 2) := ⟨r - 1, by omega⟩
      have hcv : cycleConsecutiveVertex x₁ j = ⟨r, by omega⟩ := by
        ext; rw [cycleConsecutiveVertex_def, Fin.val_add]; dsimp only [x₁, j]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨_, _⟩ := adj1 hG hvw x
      have hgeo : H.dist (base j) (.inl x) = H.dist (base j) (.inr i) + H.dist (.inr i) (.inl x) :=
        by rw [show base j = cyc ⟨r, by omega⟩ from congrArg cyc hcv,
          show (Sum.inr i : V ⊕ Fin (n - 2)) = cyc ⟨s, by omega⟩ from
            (joinPathCycleMap_succ v w hn i).symm,
          @SimpleGraph.dist_comm _ H (cyc ⟨r, _⟩) (.inl x), @SimpleGraph.dist_comm _ H (cyc ⟨s, _⟩)
            (.inl x), dist_inl_joinPathCycleMap hG hvw hn x ⟨r, by omega⟩,
          dist_inl_joinPathCycleMap hG hvw hn x ⟨s, by omega⟩, hcyc.2 ⟨r, by omega⟩ ⟨s, by omega⟩,
          dist_cycleGraph_val]; dsimp only [r]; split_ifs <;> omega
      refine ⟨j, ?_⟩; dsimp only [c₂]; rw [_root_.dist_comm, @SimpleGraph.dist_comm _ H (.inl x) _]
      exact (dist_pathMap_eq_of_dist_eq_add H hH hgeo).ge
    refine rkAdd hH (phylogeneticRank G hG) ((n + 1) / 2) c₁ c₂ hcr
      (fun j ↦ dist_pathMap_le H hH (base j)) fun a b hab ↦ ?_
    rcases a with x | i₁ <;> rcases b with y | i₂
    · exact Or.inl (hpr hab)
    · exact Or.inr (hc x i₂)
    · obtain ⟨j, hj⟩ := hc y i₁
      exact Or.inr ⟨j, by rwa [_root_.dist_comm, @SimpleGraph.dist_comm _ H (.inr i₁) (.inl y)]⟩
    · have hs_ne : (⟨i₁.1 + 1, by omega⟩ : Fin n) ≠ ⟨i₂.1 + 1, by omega⟩ := fun h ↦ hab
        (congrArg Sum.inr (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)))
      obtain ⟨j, hj⟩ := (cycleConsecutiveTreeEmbedding hn4 x₁).exists_coord_dist_eq (Or.inl hs_ne)
      refine Or.inr ⟨j, ?_⟩; dsimp only [c₂]
      rw [dist_pathMap, ← joinPathCycleMap_succ v w hn i₁, ← joinPathCycleMap_succ v w hn i₂,
        hcyc.2 (cycleConsecutiveVertex x₁ j) _, hcyc.2 (cycleConsecutiveVertex x₁ j) _,
        hcyc.2 ⟨i₁.1 + 1, by omega⟩ ⟨i₂.1 + 1, by omega⟩,
        ← (cycleConsecutiveTreeEmbedding_def hn4 x₁ j).2, hj]
end JoinPathGraph
end Papers.arxiv_2609_19372
