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

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import Papers.arxiv_2609_19372.CycleAndBipartite

/-! # Classification of Rank-One Graphs and Isometric Cycle Reduction (`arXiv:2609.19372v1`) -/
public section
namespace Papers.arxiv_2609_19372
open SimpleGraph
/-- The diamond graph $K_4 \setminus e$ on `Fin 4`: $K_4$ minus the edge `{2, 3}`. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) :=
  { Adj := fun u v ↦ u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2)
    symm := ⟨fun u v h ↦ by revert u v h; decide⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
theorem diamondGraph_def :
    diamondGraph.Adj = fun u v ↦ u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2) := rfl
@[simp, grind =] theorem diamondGraph_adj_iff (u v : Fin 4) :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2) := Iff.rfl
/-- Decidability of adjacency in `diamondGraph`. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun _ _ ↦ by rw [diamondGraph_adj_iff]; infer_instance
private lemma dAdj0 {u : Fin 4} (hu : u ≠ 0) : diamondGraph.Adj 0 u := by revert u hu; decide
theorem diamondGraph_connected : diamondGraph.Connected := ⟨fun u v ↦ by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> subst_vars; exacts [⟨.nil⟩, ⟨.cons (dAdj0 hv)
    .nil⟩, ⟨.cons (dAdj0 hu).symm .nil⟩, ⟨.cons (dAdj0 hu).symm (.cons (dAdj0 hv) .nil)⟩]⟩
private lemma dDist2 {V : Type*} {G : SimpleGraph V} (f : diamondGraph ↪g G) {x y : Fin 4}
    (hxy : x ≠ y) (hn : ¬ diamondGraph.Adj x y) : G.dist (f x) (f y) = 2 := by
  have hx0 : x ≠ 0 := fun h ↦ hn (h ▸ dAdj0 (h ▸ hxy.symm))
  have hy0 : y ≠ 0 := fun h ↦ hn (h ▸ (dAdj0 hx0).symm); let w : G.Walk (f x) (f y) :=
    .cons (f.map_adj_iff.mpr (dAdj0 hx0).symm) (.cons (f.map_adj_iff.mpr (dAdj0 hy0)) .nil)
  have : G.dist _ _ ≤ 2 := dist_le w; have := Reachable.pos_dist_of_ne ⟨w⟩ (f.injective.ne hxy)
  have : G.dist (f x) (f y) ≠ 1 := fun h ↦ hn (f.map_adj_iff.mp (dist_eq_one_iff_adj.mp h)); omega
theorem diamondGraph_dist_eq (u v : Fin 4) :
    diamondGraph.dist u v = if u = v then 0 else if diamondGraph.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  exacts [huv ▸ SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr hadj, dDist2 Embedding.refl huv hadj]
private def dDV (a b : Fin 4) : ℕ :=
  if a = b then 0 else if decide (diamondGraph.Adj a b) then 1 else 2
private lemma dDistV (a b : Fin 4) : diamondGraph.dist a b = dDV a b := by
  rw [diamondGraph_dist_eq]; simp only [dDV, decide_eq_true_eq]
theorem not_satisfiesFourPointCondition_diamondGraph : ¬ @Metric.SatisfiesFourPointCondition
    (Fin 4) diamondGraph_connected.metricSpace.toPseudoMetricSpace := by
  rw [satisfiesFourPointCondition_graph_iff]; intro h4
  have h := h4 0 1 2 3; simp only [dDistV] at h; revert h; decide
/-- Base vertices `0, 2 : Fin 4` (1-indexed `1` and `3`) of the $2$-path map of `diamondGraph`. -/
@[expose] def diamondBaseVertex : Fin 2 → Fin 4 | 0 => 0 | 1 => 2
theorem diamondBaseVertex_def : diamondBaseVertex 0 = 0 ∧ diamondBaseVertex 1 = 2 := ⟨rfl, rfl⟩
@[simp, grind =] theorem diamondBaseVertex_zero : diamondBaseVertex 0 = 0 := rfl
@[simp, grind =] theorem diamondBaseVertex_one : diamondBaseVertex 1 = 2 := rfl
/-- Explicit $2$-tree embedding $p_1 \times p_3 : K_4 \setminus e \to \Gamma_1 \times \Gamma_3$. -/
noncomputable def diamondTreeEmbedding : TreeEmbedding diamondGraph diamondGraph_connected 2 :=
  TreeEmbedding.ofCoordMaps _ _ 2
    (fun i ↦ pathMapTree diamondGraph diamondGraph_connected (diamondBaseVertex i))
    (fun i ↦ pathMap diamondGraph diamondGraph_connected (diamondBaseVertex i))
    (fun i ↦ dist_pathMap_le diamondGraph diamondGraph_connected (diamondBaseVertex i))
    fun u v huv ↦ by
      obtain ⟨i, hi | hi⟩ := (by decide : ∀ a b : Fin 4, a ≠ b → ∃ i : Fin 2,
        dDV a b + dDV (diamondBaseVertex i) b ≤ dDV (diamondBaseVertex i) a ∨
        dDV a b + dDV (diamondBaseVertex i) a ≤ dDV (diamondBaseVertex i) b) u v huv <;>
      · refine ⟨i, ?_⟩; rw [dist_pathMap, dDistV, dDistV, dDistV, le_abs]
        first | exact Or.inl (le_sub_iff_add_le.mpr (by exact_mod_cast hi)) |
          exact Or.inr (by rw [neg_sub, le_sub_iff_add_le]; exact_mod_cast hi)
theorem diamondTreeEmbedding_def (i : Fin 2) : diamondTreeEmbedding.tree i =
      pathMapTree diamondGraph diamondGraph_connected (diamondBaseVertex i) ∧
    ∀ a b : Fin 4, dist (diamondTreeEmbedding a i) (diamondTreeEmbedding b i) =
      |(diamondGraph.dist (diamondBaseVertex i) a : ℝ) -
        (diamondGraph.dist (diamondBaseVertex i) b : ℝ)| :=
  ⟨rfl, fun a b ↦ dist_pathMap diamondGraph diamondGraph_connected (diamondBaseVertex i) a b⟩
/-- The diamond graph $K_4 \setminus e$ has phylogenetic rank `2` (Example 3.6). -/
@[simp, grind =] theorem phylogeneticRank_diamondGraph :
    phylogeneticRank diamondGraph diamondGraph_connected = 2 :=
  le_antisymm (phylogeneticRank_le_of_nonempty ⟨diamondTreeEmbedding⟩) (by
    have := mt (phylogeneticRank_le_one_iff_satisfiesFourPointCondition _ _).mp
      not_satisfiesFourPointCondition_diamondGraph; omega)
theorem diamondTreeEmbedding_attainsRank : diamondTreeEmbedding.AttainsRank :=
  (TreeEmbedding.attainsRank_iff _).mpr phylogeneticRank_diamondGraph.symm
theorem diamondTreeEmbedding_isMinimal : diamondTreeEmbedding.IsMinimal :=
  diamondTreeEmbedding_attainsRank.isMinimal
/-- Induced embedding `diamondGraph ↪g G` from four vertices with `v₂ ≠ v₃` non-adjacent. -/
def diamondGraphEmbedding {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁)
    (h02 : G.Adj v₀ v₂) (h03 : G.Adj v₀ v₃) (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃)
    (h23_ne : v₂ ≠ v₃) (h23_nadj : ¬ G.Adj v₂ v₃) : diamondGraph ↪g G where
  toFun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  inj' a b h := by
    have := h01.ne; have := h02.ne; have := h03.ne; have := h12.ne; have := h13.ne
    fin_cases a <;> fin_cases b <;> dsimp only at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  map_rel_iff' {a b} := by
    have := h01.symm; have := h02.symm; have := h03.symm; have := h12.symm; have := h13.symm
    fin_cases a <;> fin_cases b <;> dsimp only <;> simp only [diamondGraph_adj_iff] <;> first
      | exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ‹_›⟩
      | exact ⟨fun h ↦ absurd h h23_nadj, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h.symm h23_nadj, fun h ↦ absurd h (by decide)⟩
theorem isIsometricMap_of_diamondGraph_embedding {V : Type*} {G : SimpleGraph V}
    (f : diamondGraph ↪g G) : IsIsometricMap diamondGraph G f :=
  (isIsometricMap_iff _ _ _).mpr ⟨fun _ _ ↦ f.map_adj_iff.mpr, fun x y ↦ by
    rw [diamondGraph_dist_eq]; split_ifs with hxy hadj
    exacts [hxy ▸ SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr (f.map_adj_iff.mpr hadj),
      dDist2 f hxy hadj]⟩
private lemma adjDF {V : Type*} {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree diamondGraph)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h03 : G.Adj v₀ v₃)
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h23_ne : v₂ ≠ v₃) : G.Adj v₂ v₃ := by_contra fun hn ↦
  ((isInducedSubgraphFree_iff G diamondGraph).mp hfree).false
    (diamondGraphEmbedding h01 h02 h03 h12 h13 h23_ne hn)
private lemma exMin {p : ℕ → Prop} (h : ∃ n, p n) : ∃ m, p m ∧ ∀ k < m, ¬ p k := by
  classical exact ⟨Nat.find h, Nat.find_spec h, fun _ hk ↦ Nat.find_min h hk⟩
private lemma pqSlice {V : Type*} {G : SimpleGraph V} {s t : ℕ} {P : Fin (s + 1) → V}
    {Q : Fin (t + 1) → V} (hinjP : Function.Injective P) (hinjQ : Function.Injective Q)
    (hadjP : ∀ a b : Fin (s + 1), G.Adj (P a) (P b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
    (hadjQ : ∀ a b : Fin (t + 1), G.Adj (Q a) (Q b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
    (h0 : P ⟨0, Nat.zero_lt_succ s⟩ = Q ⟨0, Nat.zero_lt_succ t⟩)
    (hdisj : ∀ (i : Fin (s + 1)) (j : Fin (t + 1)), 0 < i.1 → i.1 < s → P i ≠ Q j)
    (i₀ a b : ℕ) (ha : 1 ≤ a) (hia : i₀ + a ≤ s) (hb : 1 ≤ b) (hbt : b ≤ t) (hk : 4 ≤ a + b)
    (htop : G.Adj (P ⟨i₀ + (a - 1), by omega⟩) (Q ⟨b, by omega⟩))
    (hbot : G.Adj (P ⟨i₀, by omega⟩) (Q ⟨1, by omega⟩))
    (hnone : ∀ x y : ℕ, (hx : x < a) → (hy : y < b) → ¬ (x = a - 1 ∧ y = 0) →
      ¬ (x = 0 ∧ y = b - 1) → ¬ G.Adj (P ⟨i₀ + x, by omega⟩) (Q ⟨b - y, by omega⟩)) :
    ∃ g : cycleGraph (a + b) ↪g G, Set.range g ⊆ Set.range P ∪ Set.range Q := by
  have hcr x y (hx : x < a) (hy : y < b) : G.Adj (P ⟨i₀ + x, by omega⟩) (Q ⟨b - y, by omega⟩) ↔
      (x = a - 1 ∧ y = 0) ∨ (x = 0 ∧ y = b - 1) :=
    ⟨fun h ↦ by_contra fun hn ↦ hnone x y hx hy (not_or.mp hn).1 (not_or.mp hn).2 h, by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [htop, by convert hbot using 2; exact Fin.ext (by simp only; omega)]⟩
  have hne {x z : ℕ} (hx : x < a) (hz : z < b)
      (h : P ⟨i₀ + x, by omega⟩ = Q ⟨b - z, by omega⟩) : False := by
    rcases Nat.eq_zero_or_pos (i₀ + x) with h0x | hpos
    · have := Fin.val_eq_of_eq (hinjQ (h0.symm.trans ((congrArg P (Fin.ext h0x.symm)).trans h)))
      simp only at this; omega
    · exact hdisj ⟨i₀ + x, by omega⟩ ⟨b - z, by omega⟩ hpos (by simp only; omega) h
  let fn (r : Fin (a + b)) : V :=
    if hr : r.1 < a then P ⟨i₀ + r.1, by omega⟩ else Q ⟨b - (r.1 - a), by omega⟩
  have hinj : Function.Injective fn := fun r₁ r₂ h ↦ by
    have := r₁.2; have := r₂.2
    by_cases h₁ : r₁.1 < a <;> by_cases h₂ : r₂.1 < a <;> simp only [fn, h₁, h₂, ↓reduceDIte] at h
    exacts [Fin.ext (by have := Fin.val_eq_of_eq (hinjP h); simp only at this; omega),
      (hne h₁ (by omega) h).elim, (hne h₂ (by omega) h.symm).elim,
      Fin.ext (by have := Fin.val_eq_of_eq (hinjQ h); simp only at this; omega)]
  have hrel {r₁ r₂ : Fin (a + b)} : G.Adj (fn r₁) (fn r₂) ↔ (cycleGraph (a + b)).Adj r₁ r₂ := by
    have := r₁.2; have := r₂.2; rw [← dist_eq_one_iff_adj (G := cycleGraph _), dist_cycleGraph_val]
    by_cases h₁ : r₁.1 < a <;> by_cases h₂ : r₂.1 < a <;> simp only [fn, h₁, h₂, ↓reduceDIte]
    exacts [(hadjP _ _).trans (by simp only; omega), (hcr r₁.1 (r₂.1 - a) h₁ (by omega)).trans
      (by omega), (adj_comm G _ _).trans ((hcr r₂.1 (r₁.1 - a) h₂ (by omega)).trans (by omega)),
      (hadjQ _ _).trans (by simp only; omega)]
  exact ⟨⟨⟨fn, hinj⟩, hrel⟩, fun _ ⟨r, hr⟩ ↦ hr ▸ by
    change fn r ∈ _; dsimp only [fn]; split_ifs <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]⟩
private lemma walkGetVertDist {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = max a b - min a b := by
  have hle {u v : ℕ} (huv : u ≤ v) (hv : v ≤ p.length) : G.dist (p.getVert u) (p.getVert v) =
      v - u := by
    let w : G.Walk (p.getVert u) (p.getVert v) := ((p.drop u).take (v - u)).copy rfl
      (by simp [Nat.add_sub_cancel' huv])
    have hw : G.dist (p.getVert u) (p.getVert v) ≤ v - u :=
      (dist_le w).trans_eq (by simp [w, Nat.min_eq_left (by omega : v - u ≤ p.length - u)])
    obtain ⟨w₀, hopt⟩ := Reachable.exists_walk_length_eq_dist ⟨w⟩
    have htot := dist_le (((p.take u).append w₀).append (p.drop v))
    simp only [Walk.length_append, hopt, Walk.take_length, Walk.drop_length] at htot; omega
  rcases le_total a b with hab | hab <;> [rw [max_eq_right hab, min_eq_left hab];
    rw [max_eq_left hab, min_eq_right hab, SimpleGraph.dist_comm]] <;> exact hle hab ‹_›
/-- **Lemma 3.8 Claim**: internally disjoint paths with an interior cross-edge yield a cycle. -/
theorem exists_induced_cycle_of_internally_disjoint_paths_cross_edge {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree diamondGraph) {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t)
    (P : Fin (s + 1) → V) (Q : Fin (t + 1) → V) (hinjP : Function.Injective P)
    (hadjP : ∀ a b : Fin (s + 1), G.Adj (P a) (P b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
    (hinjQ : Function.Injective Q)
    (hadjQ : ∀ a b : Fin (t + 1), G.Adj (Q a) (Q b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
    (h0 : P ⟨0, Nat.zero_lt_succ s⟩ = Q ⟨0, Nat.zero_lt_succ t⟩)
    (hend : P ⟨s, Nat.lt_succ_self s⟩ = Q ⟨t, Nat.lt_succ_self t⟩)
    (hdisj : ∀ (i : Fin (s + 1)) (j : Fin (t + 1)), 0 < i.1 → i.1 < s → P i ≠ Q j)
    (hcross : ∃ (i : Fin (s + 1)) (j : Fin (t + 1)), 0 < i.1 ∧ i.1 < s ∧ 0 < j.1 ∧ j.1 < t ∧
      G.Adj (P i) (Q j)) : ∃ k : ℕ, 4 ≤ k ∧ k < s + t ∧ ∃ g : cycleGraph k ↪g G,
      Set.range g ⊆ Set.range P ∪ Set.range Q := by
  have slice := pqSlice hinjP hinjQ hadjP hadjQ h0 hdisj
  have cpq {a₁ a₂ b₁ b₂ : ℕ} {ha₁ ha₂ hb₁ hb₂} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h : G.Adj (P ⟨a₁, ha₁⟩) (Q ⟨b₁, hb₁⟩)) : G.Adj (P ⟨a₂, ha₂⟩) (Q ⟨b₂, hb₂⟩) := by
    subst ha hb; exact h
  obtain ⟨i, ⟨hi_lt, hi_pos, hexJ⟩, hi_min⟩ := exMin (p := fun i ↦ ∃ (_ : i < s), 0 < i ∧
    ∃ j, ∃ (_ : j < t), 0 < j ∧ G.Adj (P ⟨i, by omega⟩) (Q ⟨j, by omega⟩))
    (let ⟨i₀, j₀, h1, h2, h3, h4, h⟩ := hcross; ⟨i₀.1, h2, h1, j₀.1, h4, h3, h⟩)
  obtain ⟨j, ⟨hj_lt, hj_pos, hadj_ij⟩, hj_min⟩ := exMin hexJ; by_cases hij3 : 3 ≤ i + j
  · refine ⟨(i + 1) + j, by omega, by omega, slice 0 (i + 1) j (by omega) (by omega) (by omega)
      (by omega) (by omega) (cpq (by omega) rfl hadj_ij) (h0.symm ▸ (hadjQ ⟨0, Nat.zero_lt_succ t⟩
      ⟨1, by omega⟩).mpr (Or.inl rfl)) fun x y hx hy _ _ h ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · have h' := (hadjQ ⟨0, by omega⟩ ⟨j - y, by omega⟩).mp (h0 ▸ h); simp only at h'; omega
    exact (eq_or_ne x i).elim (fun _ ↦ hj_min (j - y) (by omega) ⟨by omega, by omega,
      cpq (by omega) rfl h⟩) (fun _ ↦ hi_min x (by omega) ⟨by omega, by omega, j - y, by omega,
      by omega, cpq (by omega) rfl h⟩)
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := ⟨by omega, by omega⟩
  have hP10 : G.Adj (P ⟨1, by omega⟩) (P ⟨0, Nat.zero_lt_succ s⟩) := (hadjP _ _).mpr (Or.inr rfl)
  have hQ10 : G.Adj (Q ⟨1, by omega⟩) (Q ⟨0, Nat.zero_lt_succ t⟩) := (hadjQ _ _).mpr (Or.inr rfl)
  by_cases hexJ' : ∃ j' : ℕ, ∃ (_ : j' < t), 1 < j' ∧ G.Adj (P ⟨1, by omega⟩) (Q ⟨j', by omega⟩)
  · obtain ⟨j', ⟨hj'_lt, hj'_gt1, hadj1j'⟩, hj'_min⟩ := exMin hexJ'
    have hj'_ge3 : 3 ≤ j' := by_contra fun hlt3 ↦ by
      have hq02 := (hadjQ _ _).mp (adjDF hfree hadj_ij (h0 ▸ hP10) (cpq rfl (by omega : j' = 2)
        hadj1j') hQ10 ((hadjQ ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl)) (hinjQ.ne
        (Fin.ne_of_val_ne (by simp)))); simp only at hq02; omega
    exact ⟨1 + j', by omega, by omega, slice 1 1 j' le_rfl (by omega) (by omega) (by omega)
      (by omega) hadj1j' hadj_ij fun x y hx hy _ _ h ↦
      hj'_min (j' - y) (by omega) ⟨by omega, by omega, cpq (by omega) rfl h⟩⟩
  push Not at hexJ'
  by_cases hexI' : ∃ i' : ℕ, ∃ (_ : i' < s), 1 < i' ∧ ∃ j' : ℕ, ∃ (_ : j' < t), 0 < j' ∧
      G.Adj (P ⟨i', by omega⟩) (Q ⟨j', by omega⟩)
  · obtain ⟨i', ⟨hi'_lt, hi'_gt1, hexJ2⟩, hi'_min⟩ := exMin hexI'
    obtain ⟨j₂, ⟨hj₂_lt, hj₂_pos, hadji'j₂⟩, hj₂_min⟩ := exMin hexJ2
    have hi'j₂_ge4 : 4 ≤ i' + j₂ := by_contra fun hlt4 ↦ by
      have hp02 := (hadjP _ _).mp (adjDF hfree hadj_ij hP10 ((hadjP ⟨1, by omega⟩ ⟨2,
        by omega⟩).mpr (Or.inl rfl)) (h0.symm ▸ hQ10) (cpq (by omega : i' = 2) (by omega : j₂ = 1)
        hadji'j₂).symm (hinjP.ne (Fin.ne_of_val_ne (by simp)))); simp only at hp02; omega
    refine ⟨i' + j₂, hi'j₂_ge4, by omega, slice 1 i' j₂ (by omega) (by omega) (by omega) (by omega)
      hi'j₂_ge4 (cpq (by omega) rfl hadji'j₂) hadj_ij fun x y hx hy _ _ h ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    exacts [hexJ' (j₂ - y) (by omega) (by omega) (cpq (by omega) rfl h), (eq_or_ne x (i' - 1)).elim
      (fun _ ↦ hj₂_min (j₂ - y) (by omega) ⟨by omega, by omega, cpq (by omega) rfl h⟩)
      (fun _ ↦ hi'_min (1 + x) (by omega) ⟨by omega, by omega, j₂ - y, by omega, by omega, h⟩)]
  push Not at hexI'
  refine ⟨(s - 1) + t, by omega, by omega, slice 1 (s - 1) t (by omega) (by omega) (by omega) le_rfl
    (by omega) (by rw [← hend, hadjP]; simp only; omega) hadj_ij fun x y hx hy htop _ h ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [Nat.sub_zero] at h; rw [← hend, hadjP] at h
    exact htop ⟨by simp only at h; omega, rfl⟩
  exact (eq_or_ne x 0).elim (fun _ ↦ hexJ' (t - y) (by omega) (by omega) (cpq (by omega) rfl h))
    (fun _ ↦ hexI' (1 + x) (by omega) (by omega) (t - y) (by omega) (by omega) h)
private lemma cycleLongArc {n : ℕ} (hn : 4 ≤ n) (x y : Fin n) (hd : 3 ≤ (cycleGraph n).dist x y) :
    ∃ (t : ℕ) (q : Fin (t + 1) → Fin n), 3 ≤ t ∧ t + (cycleGraph n).dist x y = n ∧
      Function.Injective q ∧ q ⟨0, by omega⟩ = x ∧ q ⟨t, by omega⟩ = y ∧
      ∀ a b : Fin (t + 1), (cycleGraph n).Adj (q a) (q b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  have : NeZero n := ⟨by omega⟩
  have hxy_ne : x ≠ y := fun h ↦ by subst h; simp only [SimpleGraph.dist_self] at hd; omega
  have hsub {a b : Fin n} (hab : a.1 < b.1) : (b - a).1 + (a - b).1 = n := by
    have := a.2; have := b.2; rw [Fin.sub_def, Fin.sub_def]; dsimp only
    rw [show n - a.1 + b.1 = n + (b.1 - a.1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsum : (y - x).1 + (x - y).1 = n :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hxy_ne)).elim hsub fun h ↦ Nat.add_comm _ _ ▸ hsub h
  have hdist := dist_cycleGraph x y; let t := max (y - x).1 (x - y).1
  have ht_lt : t < n := max_lt (y - x).2 (x - y).2; let q : Fin (t + 1) → Fin n := fun j ↦
    if (y - x).1 ≤ (x - y).1 then x - ⟨j.1, by omega⟩ else x + ⟨j.1, by omega⟩
  have hqd (a b : Fin (t + 1)) : (cycleGraph n).dist (q a) (q b) =
      min (max a.1 b.1 - min a.1 b.1) (n - (max a.1 b.1 - min a.1 b.1)) := by
    dsimp only [q]; split_ifs
    · rw [dist_cycleGraph, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, ← dist_cycleGraph,
        dist_cycleGraph_val]; simp only; rw [Nat.max_comm b.1 a.1, Nat.min_comm b.1 a.1]
    · rw [dist_cycleGraph_add_left, dist_cycleGraph_val]
  refine ⟨t, q, by omega, by omega, fun a b hab ↦ Fin.ext (by
    have := hqd a b; rw [hab, SimpleGraph.dist_self] at this; have := a.2; have := b.2; omega),
    by dsimp only [q]; split_ifs <;> simp, by
      dsimp only [q]; split_ifs with hdir <;> simp only [t]
      · exact (congrArg (x - ·) (Fin.ext (max_eq_right hdir) : _ = x - y)).trans
          (sub_sub_cancel x y)
      · exact (congrArg (x + ·) (Fin.ext (max_eq_left (le_of_not_ge hdir)) : _ = y - x)).trans
          (add_sub_cancel x y),
    fun a b ↦ by rw [← dist_eq_one_iff_adj, hqd]; have := a.2; have := b.2; omega⟩
/-- **Lemma 3.8**: an induced `n`-cycle (`4 ≤ n`) in `diamondGraph`-free `G` gives an isometric. -/
theorem exists_isometric_cycle_of_induced_cycle {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree diamondGraph) {n : ℕ} (hn : 4 ≤ n) (f : cycleGraph n ↪g G) :
    ∃ m : ℕ, 4 ≤ m ∧ m ≤ n ∧ ∃ g : cycleGraph m ↪g G, IsIsometricMap (cycleGraph m) G g := by
  induction n using Nat.strongRecOn with | ind n ih =>
    classical have hC := connected_cycleGraph (n := n) (by omega)
    have hreach (x y : Fin n) : G.Reachable (f x) (f y) :=
      let ⟨w⟩ := hC.preconnected x y; ⟨w.map f.toHom⟩
    by_cases hiso : ∀ x y : Fin n, G.dist (f x) (f y) = (cycleGraph n).dist x y
    · exact ⟨n, hn, le_rfl, f, (isIsometricMap_iff _ _ _).mpr ⟨fun _ _ ↦ f.map_adj_iff.mpr, hiso⟩⟩
    obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ := Finset.exists_min_image (Finset.univ.filter fun uv :
      Fin n × Fin n ↦ G.dist (f uv.1) (f uv.2) < (cycleGraph n).dist uv.1 uv.2)
      (fun uv ↦ G.dist (f uv.1) (f uv.2)) (by
        push Not at hiso; obtain ⟨x₀, y₀, hne₀⟩ := hiso; obtain ⟨w, hw⟩ :=
          hC.exists_walk_length_eq_dist x₀ y₀; exact ⟨(x₀, y₀), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_le_of_ne ((dist_le (w.map f.toHom)).trans_eq
          (by rw [Walk.length_map, hw])) hne₀⟩⟩)
    have hlt_xy : G.dist (f x) (f y) < (cycleGraph n).dist x y := (Finset.mem_filter.mp hxy_mem).2
    let s := G.dist (f x) (f y)
    have hs_ge2 : 2 ≤ s := by_contra fun hlt2 ↦ by
      rcases (by omega : s = 0 ∨ s = 1) with hs0 | hs1
      · obtain rfl := f.injective ((hreach x y).dist_eq_zero_iff.mp hs0)
        simp only [SimpleGraph.dist_self] at hlt_xy; omega
      · rw [dist_eq_one_iff_adj.mpr (f.map_adj_iff.mp (dist_eq_one_iff_adj.mp hs1))] at hlt_xy
        omega
    obtain ⟨p, hp_len⟩ := (hreach x y).exists_walk_length_eq_dist; change p.length = s at hp_len
    let P : Fin (s + 1) → V := fun i ↦ p.getVert i.1
    have hP_dist (a b : Fin (s + 1)) : G.dist (P a) (P b) = max a.1 b.1 - min a.1 b.1 :=
      walkGetVertDist p hp_len (by omega) (by omega)
    have hinjP : Function.Injective P := fun a b hab ↦ Fin.ext (by
      have := hP_dist a b; rw [hab, SimpleGraph.dist_self] at this; omega)
    have hadjP (a b : Fin (s + 1)) : G.Adj (P a) (P b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
      rw [← dist_eq_one_iff_adj, hP_dist]; omega
    obtain ⟨t, q, ht_ge3, ht_sum, hinjq, hq0, hqt, hadjq⟩ := cycleLongArc hn x y (by omega)
    let Q : Fin (t + 1) → V := fun j ↦ f (q j)
    have hinjQ : Function.Injective Q := f.injective.comp hinjq
    have hadjQ (a b : Fin (t + 1)) : G.Adj (Q a) (Q b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
      f.map_adj_iff.trans (hadjq a b)
    have h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩ := p.getVert_zero.trans (congrArg f hq0).symm
    have hend : P ⟨s, Nat.lt_succ_self s⟩ = Q ⟨t, Nat.lt_succ_self t⟩ := by
      change p.getVert s = f (q ⟨t, _⟩); rw [← hp_len, Walk.getVert_length, hqt]
    have hdisj (i : Fin (s + 1)) (j : Fin (t + 1)) (hi1 : 0 < i.1) (hi2 : i.1 < s)
        (heq : P i = Q j) : False := by
      have hcz (u v : Fin n) (hd : G.dist (f u) (f v) < s) :
          (cycleGraph n).dist u v ≤ G.dist (f u) (f v) := by_contra fun hgt ↦ by
        have hmin : s ≤ G.dist (f u) (f v) := hxy_min (u, v)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hgt⟩); omega
      have hfxz : G.dist (f x) (f (q j)) = i.1 := by
        have hxP : f x = P ⟨0, Nat.zero_lt_succ s⟩ := p.getVert_zero.symm
        change G.dist (f x) (Q j) = i.1; rw [hxP, ← heq, hP_dist]; simp only; omega
      have hfzy : G.dist (f (q j)) (f y) = s - i.1 := by
        change G.dist (Q j) (f y) = s - i.1; rw [show f y = P ⟨s, by omega⟩ from
          p.getVert_length.symm.trans (congrArg p.getVert hp_len), ← heq, hP_dist]; simp only; omega
      have := hcz x (q j) (hfxz.trans_lt (by omega)); have := hcz (q j) y (hfzy.trans_lt (by omega))
      have := hC.dist_triangle (u := x) (v := q j) (w := y); omega
    have step {k} (hk4 : 4 ≤ k) (hkle : k ≤ s + t) (g : cycleGraph k ↪g G) :
        ∃ m, 4 ≤ m ∧ m ≤ n ∧ ∃ g' : cycleGraph m ↪g G, IsIsometricMap (cycleGraph m) G g' :=
      let ⟨m, hm4, hmle, g', hg'⟩ := ih k (by omega) hk4 g; ⟨m, hm4, hmle.trans (by omega), g', hg'⟩
    by_cases hcross : ∃ (i : Fin (s + 1)) (j : Fin (t + 1)),
        0 < i.1 ∧ i.1 < s ∧ 0 < j.1 ∧ j.1 < t ∧ G.Adj (P i) (Q j)
    · obtain ⟨k, hk4, hklt, g, -⟩ := exists_induced_cycle_of_internally_disjoint_paths_cross_edge
        hfree hs_ge2 ht_ge3 P Q hinjP hadjP hinjQ hadjQ h0 hend hdisj hcross
      exact step hk4 hklt.le g
    push Not at hcross
    obtain ⟨g, -⟩ := pqSlice hinjP hinjQ hadjP hadjQ h0 hdisj 0 s t (by omega) (by omega)
      (by omega) le_rfl (by omega) (by rw [← hend, hadjP]; simp only; omega)
      (h0.symm ▸ (hadjQ ⟨0, Nat.zero_lt_succ t⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
      fun u v hu hv htop hbot h ↦ by
        rcases eq_or_ne v 0 with rfl | hv0
        · simp only [Nat.sub_zero] at h; rw [← hend, hadjP] at h
          exact htop ⟨by simp only at h; omega, rfl⟩
        rcases eq_or_ne u 0 with rfl | hu0
        · simp only [Nat.add_zero] at h; rw [h0, hadjQ] at h
          exact hbot ⟨rfl, by simp only at h; omega⟩
        exact hcross ⟨0 + u, by omega⟩ ⟨t - v, by omega⟩ (by simp only; omega)
          (by simp only; omega) (by simp only; omega) (by simp only; omega) h
    exact step (by omega) le_rfl g
/-- Inductive characterization of subsets `S ⊆ V` whose `G.induce S` is a $1$-sum of cliques. -/
inductive IsOneSumOfCliquesSet {V : Type*} (G : SimpleGraph V) : Set V → Prop where
  /-- Base case: any nonempty clique `S` of `G` is a $1$-sum of cliques. -/
  | clique {S : Set V} (hne : S.Nonempty) (hcl : G.IsClique S) : IsOneSumOfCliquesSet G S
  /-- Inductive step: two $1$-sums of cliques meeting at `{v}` with no cross-edges off `v`. -/
  | oneSum {S₁ S₂ : Set V} {v : V} (h₁ : IsOneSumOfCliquesSet G S₁)
      (h₂ : IsOneSumOfCliquesSet G S₂) (hinter : S₁ ∩ S₂ = {v})
      (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y) : IsOneSumOfCliquesSet G (S₁ ∪ S₂)
/-- A simple graph `G` is a *$1$-sum of cliques* if `IsOneSumOfCliquesSet G Set.univ`. -/
@[expose] def IsOneSumOfCliques {V : Type*} (G : SimpleGraph V) : Prop :=
  IsOneSumOfCliquesSet G Set.univ
theorem isOneSumOfCliques_def {V : Type*} (G : SimpleGraph V) :
    IsOneSumOfCliques G = IsOneSumOfCliquesSet G Set.univ := rfl
@[simp, grind =] theorem isOneSumOfCliques_iff {V : Type*} (G : SimpleGraph V) :
    IsOneSumOfCliques G ↔ IsOneSumOfCliquesSet G Set.univ := Iff.rfl
theorem IsOneSumOfCliques.of_isClique {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hcl : G.IsClique Set.univ) : IsOneSumOfCliques G := .clique Set.univ_nonempty hcl
theorem isOneSumOfCliques_top (V : Type*) [Nonempty V] : IsOneSumOfCliques (⊤ : SimpleGraph V) :=
  IsOneSumOfCliques.of_isClique (IsClique.top _)
theorem IsOneSumOfCliquesSet.nonempty {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsOneSumOfCliquesSet G S) : S.Nonempty := by induction hS with
  | clique hne _ => exact hne | oneSum _ _ _ _ ih _ => exact ih.mono Set.subset_union_left
theorem oneSum_clique_subset_or_subset {V : Type*} {G : SimpleGraph V} {S₁ S₂ K : Set V} {v : V}
    (hinter : S₁ ∩ S₂ = {v}) (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y)
    (hKsub : K ⊆ S₁ ∪ S₂) (hKcl : G.IsClique K) : K ⊆ S₁ ∨ K ⊆ S₂ := by
  by_contra! hnot; rw [Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨x, hxK, hx1⟩, ⟨y, hyK, hy2⟩⟩ := hnot
  have hv : v ∈ S₁ ∩ S₂ := hinter.symm ▸ Set.mem_singleton v
  exact hno_cross y ⟨(hKsub hyK).resolve_right hy2, fun h ↦ hy2 (h ▸ hv.2)⟩ x
    ⟨(hKsub hxK).resolve_left hx1, fun h ↦ hx1 (h ▸ hv.1)⟩
    (hKcl hyK hxK fun h ↦ hx1 (h ▸ (hKsub hyK).resolve_right hy2))
/-- Explicit $1$-sum decomposition of `S ⊆ V` recording the family `𝒞` of base cliques. -/
inductive IsOneSumOfCliqueFamily {V : Type*} (G : SimpleGraph V) : Set V → Set (Set V) → Prop where
  /-- Base case: a single nonempty clique `S` has clique family `{S}`. -/
  | clique {S : Set V} (hne : S.Nonempty) (hcl : G.IsClique S) : IsOneSumOfCliqueFamily G S {S}
  /-- Inductive step: the $1$-sum of `(S₁, 𝒞₁)` and `(S₂, 𝒞₂)` at `v` has family `𝒞₁ ∪ 𝒞₂`. -/
  | oneSum {S₁ S₂ : Set V} {𝒞₁ 𝒞₂ : Set (Set V)} {v : V}
      (h₁ : IsOneSumOfCliqueFamily G S₁ 𝒞₁) (h₂ : IsOneSumOfCliqueFamily G S₂ 𝒞₂)
      (hinter : S₁ ∩ S₂ = {v}) (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y) :
      IsOneSumOfCliqueFamily G (S₁ ∪ S₂) (𝒞₁ ∪ 𝒞₂)
theorem IsOneSumOfCliqueFamily.toIsOneSumOfCliquesSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    {𝒞 : Set (Set V)} (h : IsOneSumOfCliqueFamily G S 𝒞) : IsOneSumOfCliquesSet G S := by
  induction h with
  | clique hne hcl => exact .clique hne hcl | oneSum _ _ h1 h2 i1 i2 => exact .oneSum i1 i2 h1 h2
theorem IsOneSumOfCliqueFamily.clique_mem_and_exists_superset {V : Type*} {G : SimpleGraph V}
    {S : Set V} {𝒞 : Set (Set V)} (h : IsOneSumOfCliqueFamily G S 𝒞) :
    (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ S ∧ G.IsClique C) ∧
      ∀ K : Set V, K ⊆ S → G.IsClique K → ∃ C ∈ 𝒞, K ⊆ C := by induction h with
  | @clique T hne hcl => exact ⟨by rintro _ rfl; exact ⟨hne, .rfl, hcl⟩,
      fun K hKT _ ↦ ⟨T, Set.mem_singleton T, hKT⟩⟩
  | oneSum _ _ hinter hno ih₁ ih₂ =>
    refine ⟨fun C hC ↦ hC.elim (fun h₁ ↦ ⟨(ih₁.1 C h₁).1, (ih₁.1 C h₁).2.1.trans
        Set.subset_union_left, (ih₁.1 C h₁).2.2⟩) (fun h₂ ↦ ⟨(ih₂.1 C h₂).1,
        (ih₂.1 C h₂).2.1.trans Set.subset_union_right, (ih₂.1 C h₂).2.2⟩),
      fun K hK hKcl ↦ (oneSum_clique_subset_or_subset hinter hno hK hKcl).elim
        (fun hK₁ ↦ let ⟨C, hC, hKC⟩ := ih₁.2 K hK₁ hKcl; ⟨C, Or.inl hC, hKC⟩)
        (fun hK₂ ↦ let ⟨C, hC, hKC⟩ := ih₂.2 K hK₂ hKcl; ⟨C, Or.inr hC, hKC⟩)⟩
/-- **Maximal-clique characterization**: `G` is a $1$-sum of its maximal cliques. -/
theorem isOneSumOfCliques_iff_maximal_cliques {V : Type*} (G : SimpleGraph V) :
    IsOneSumOfCliques G ↔ IsOneSumOfCliqueFamily G Set.univ {M : Set V | Maximal G.IsClique M} := by
  refine ⟨fun hG ↦ ?_, fun hfam ↦ hfam.toIsOneSumOfCliquesSet⟩
  have hanti : ∀ {S}, IsOneSumOfCliquesSet G S → ∃ 𝒞, IsOneSumOfCliqueFamily G S 𝒞 ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂) ∧ (S.Nontrivial → ∀ C ∈ 𝒞, C.Nontrivial) := by
    intro S hS; induction hS with
    | @clique T hne hcl => exact ⟨{T}, .clique hne hcl, fun _ h₁ _ h₂ _ ↦
        (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm,
        fun hnt _ hC ↦ (Set.mem_singleton_iff.mp hC) ▸ hnt⟩
    | @oneSum S₁ S₂ v _ _ hinter hno ih₁ ih₂ =>
      obtain ⟨𝒞₁, hf₁, ha₁, hn₁⟩ := ih₁; obtain ⟨𝒞₂, hf₂, ha₂, hn₂⟩ := ih₂
      have hv : v ∈ S₁ ∩ S₂ := hinter.symm ▸ Set.mem_singleton v
      by_cases h1 : S₁ = {v}
      · subst h1; rw [Set.singleton_union, Set.insert_eq_of_mem hv.2]; exact ⟨𝒞₂, hf₂, ha₂, hn₂⟩
      by_cases h2 : S₂ = {v}
      · subst h2; rw [Set.union_singleton, Set.insert_eq_of_mem hv.1]; exact ⟨𝒞₁, hf₁, ha₁, hn₁⟩
      have to_nt {T : Set V} (hTv : v ∈ T) (hne : T ≠ {v}) : T.Nontrivial := by_contra fun h ↦ hne
        (Set.Subset.antisymm (fun _ hx ↦ (Set.not_nontrivial_iff.mp h) hx hTv) (by simpa))
      have hnt₁ := to_nt hv.1 h1; have hnt₂ := to_nt hv.2 h2
      have hdisj {A : Set V} (hnt : A.Nontrivial) (hA1 : A ⊆ S₁) (hA2 : A ⊆ S₂) : False :=
        ((Set.subsingleton_singleton (a := v)).anti fun _ hx ↦
          hinter ▸ (⟨hA1 hx, hA2 hx⟩ : _ ∈ S₁ ∩ S₂)).not_nontrivial hnt
      refine ⟨𝒞₁ ∪ 𝒞₂, .oneSum hf₁ hf₂ hinter hno, fun C₁ hC₁ C₂ hC₂ hsub ↦ ?_,
        fun _ C hC ↦ hC.elim (hn₁ hnt₁ C) (hn₂ hnt₂ C)⟩
      rcases hC₁ with hc₁ | hc₁ <;> rcases hC₂ with hc₂ | hc₂; exacts [ha₁ C₁ hc₁ C₂ hc₂ hsub,
        (hdisj (hn₁ hnt₁ C₁ hc₁) (hf₁.clique_mem_and_exists_superset.1 C₁ hc₁).2.1
          (hsub.trans (hf₂.clique_mem_and_exists_superset.1 C₂ hc₂).2.1)).elim,
        (hdisj (hn₂ hnt₂ C₁ hc₁) (hsub.trans (hf₁.clique_mem_and_exists_superset.1 C₂ hc₂).2.1)
          (hf₂.clique_mem_and_exists_superset.1 C₁ hc₁).2.1).elim, ha₂ C₁ hc₁ C₂ hc₂ hsub]
  obtain ⟨𝒞, hfam, ha, -⟩ := hanti hG; obtain ⟨hm, hs⟩ := hfam.clique_mem_and_exists_superset
  suffices h : 𝒞 = {M : Set V | Maximal G.IsClique M} from h ▸ hfam
  ext M; change M ∈ 𝒞 ↔ Maximal G.IsClique M; rw [isMaximalClique_iff]
  refine ⟨fun hM ↦ ⟨(hm M hM).2.2, fun K hK hMK ↦ ?_⟩, fun ⟨hM, hmax⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hKC⟩ := hs K (Set.subset_univ K) hK; exact (ha M hM C hC (hMK.trans hKC)) ▸ hKC
  · obtain ⟨C, hC, hMC⟩ := hs M (Set.subset_univ M) hM
    exact (Set.Subset.antisymm hMC (hmax C (hm C hC).2.2 hMC)) ▸ hC
theorem IsOneSumOfCliquesSet.connected_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsOneSumOfCliquesSet G S) : (G.induce S).Connected := by classical induction hS with
  | @clique T hne hcl => exact { nonempty := hne.to_subtype, preconnected := fun a b ↦
      if h : a = b then h ▸ .refl a else Adj.reachable (hcl a.2 b.2 (Subtype.coe_ne_coe.mpr h)) }
  | @oneSum S₁ S₂ v _ _ hinter _ ih₁ ih₂ =>
    have hv : v ∈ S₁ ∩ S₂ := hinter.symm ▸ Set.mem_singleton v
    have to_v (u : ↥(S₁ ∪ S₂)) : (G.induce (S₁ ∪ S₂)).Reachable u ⟨v, Or.inl hv.1⟩ := u.2.elim
      (fun h ↦ (ih₁.preconnected ⟨u.1, h⟩ ⟨v, hv.1⟩).map
        (⟨fun x ↦ ⟨x.1, Or.inl x.2⟩, id⟩ : G.induce S₁ →g G.induce (S₁ ∪ S₂)))
      (fun h ↦ (ih₂.preconnected ⟨u.1, h⟩ ⟨v, hv.2⟩).map
        (⟨fun x ↦ ⟨x.1, Or.inr x.2⟩, id⟩ : G.induce S₂ →g G.induce (S₁ ∪ S₂)))
    exact { preconnected := fun a b ↦ (to_v a).trans (to_v b).symm, nonempty := ⟨⟨v, Or.inl hv.1⟩⟩ }
theorem IsOneSumOfCliques.connected {V : Type*} {G : SimpleGraph V} (hG : IsOneSumOfCliques G) :
    G.Connected :=
  { nonempty := let ⟨x, _⟩ := hG.nonempty; ⟨x⟩, preconnected := fun a b ↦
      (hG.connected_induce.preconnected ⟨a, trivial⟩ ⟨b, trivial⟩).map (Embedding.induce _).toHom }
private noncomputable def osProj {V : Type*} (S : Set V) {v : V} (hv : v ∈ S) (u : V) : S := by
  classical exact if hu : u ∈ S then ⟨u, hu⟩ else ⟨v, hv⟩
private lemma osProj_other {V : Type*} {S₁ S₂ : Set V} {v : V} (hinter : S₁ ∩ S₂ = {v})
    (hv : v ∈ S₁) {u : V} (hu : u ∈ S₂) : osProj S₁ hv u = ⟨v, hv⟩ := by
  classical dsimp only [osProj]; split_ifs with hu₁
  exacts [Subtype.ext (Set.mem_singleton_iff.mp (hinter ▸ (⟨hu₁, hu⟩ : u ∈ S₁ ∩ S₂))), rfl]
private lemma osFourPt {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : IsOneSumOfCliquesSet G S) :
    ∀ s t u w : S, (G.induce S).dist s t + (G.induce S).dist u w ≤
      max ((G.induce S).dist s u + (G.induce S).dist t w)
        ((G.induce S).dist s w + (G.induce S).dist u t) := by
  classical induction hS with
  | @clique T _ hcl =>
    have hd (x y : T) : (G.induce T).dist x y = if x = y then 0 else 1 := by
      split_ifs with hxy; exacts [hxy ▸ SimpleGraph.dist_self,
        dist_eq_one_iff_adj.mpr (hcl x.2 y.2 (Subtype.coe_ne_coe.mpr hxy))]
    intro s t u w; simp only [hd]; split_ifs <;> subst_vars <;> first | omega | contradiction
  | @oneSum S₁ S₂ v h₁ h₂ hinter hno ih₁ ih₂ =>
    have hv : v ∈ S₁ ∩ S₂ := hinter.symm ▸ Set.mem_singleton v
    have c₁ := h₁.connected_induce; have c₂ := h₂.connected_induce
    have cU := (IsOneSumOfCliquesSet.oneSum h₁ h₂ hinter hno).connected_induce
    let v₁ : S₁ := ⟨v, hv.1⟩; let v₂ : S₂ := ⟨v, hv.2⟩
    let ρ₁ (x : ↥(S₁ ∪ S₂)) := osProj S₁ hv.1 x.1; let ρ₂ (x : ↥(S₁ ∪ S₂)) := osProj S₂ hv.2 x.1
    have hρ₁₁ x (hx : x.1 ∈ S₁) : ρ₁ x = ⟨x.1, hx⟩ := by simp [ρ₁, osProj, hx]
    have hρ₂₂ x (hx : x.1 ∈ S₂) : ρ₂ x = ⟨x.1, hx⟩ := by simp [ρ₂, osProj, hx]
    have hρ₂ x (hx : x.1 ∈ S₁) : ρ₂ x = v₂ := osProj_other (Set.inter_comm S₁ S₂ ▸ hinter) hv.2 hx
    have hρ₁ x (hx : x.1 ∈ S₂) : ρ₁ x = v₁ := osProj_other hinter hv.1 hx
    let D (x y : ↥(S₁ ∪ S₂)) := (G.induce S₁).dist (ρ₁ x) (ρ₁ y) + (G.induce S₂).dist (ρ₂ x) (ρ₂ y)
    have hD (a b : ↥(S₁ ∪ S₂)) : (G.induce (S₁ ∪ S₂)).dist a b = D a b := by
      have hlb {x y : ↥(S₁ ∪ S₂)} (p : (G.induce (S₁ ∪ S₂)).Walk x y) : D x y ≤ p.length := by
        induction p with | nil => simp [D] | @cons x w y hadj _ ih =>
          have hs : D x w ≤ 1 := by
            rcases oneSum_clique_subset_or_subset hinter hno (Set.pair_subset x.2 w.2)
              (by rintro z₁ (rfl | rfl) z₂ (rfl | rfl) hne
                  exacts [absurd rfl hne, hadj, hadj.symm, absurd rfl hne]) with h' | h'
            · have hx := h' (Or.inl rfl); have hw := h' (Or.inr rfl)
              simp only [D, hρ₂ x hx, hρ₂ w hw, hρ₁₁ x hx, hρ₁₁ w hw, SimpleGraph.dist_self,
                add_zero]; exact ((dist_eq_one_iff_adj (G := G.induce S₁)).mpr (by exact hadj)).le
            · have hx := h' (Or.inl rfl); have hw := h' (Or.inr rfl)
              simp only [D, hρ₁ x hx, hρ₁ w hw, hρ₂₂ x hx, hρ₂₂ w hw, SimpleGraph.dist_self,
                zero_add]; exact ((dist_eq_one_iff_adj (G := G.induce S₂)).mpr (by exact hadj)).le
          have := c₁.dist_triangle (u := ρ₁ x) (v := ρ₁ w) (w := ρ₁ y)
          have := c₂.dist_triangle (u := ρ₂ x) (v := ρ₂ w) (w := ρ₂ y)
          dsimp only [D] at hs ih ⊢; simp only [Walk.length_cons]; omega
      have hle {T} (hT : (G.induce T).Connected) (hsub : T ⊆ S₁ ∪ S₂) (x y : T) :
          (G.induce (S₁ ∪ S₂)).dist ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ ≤ (G.induce T).dist x y :=
        let ⟨w, hw⟩ := hT.exists_walk_length_eq_dist x y; (dist_le (w.map (⟨fun z ↦ ⟨z.1, hsub z.2⟩,
          id⟩ : G.induce T →g G.induce (S₁ ∪ S₂)))).trans_eq (by rw [Walk.length_map, hw])
      have hcrU {x y : ↥(S₁ ∪ S₂)} (hx : x.1 ∈ S₁) (hy : y.1 ∈ S₂) :
          (G.induce (S₁ ∪ S₂)).dist x y ≤ D x y := by
        dsimp only [D]; rw [hρ₁₁ x hx, hρ₁ y hy, hρ₂ x hx, hρ₂₂ y hy]
        exact (cU.dist_triangle (v := ⟨v, Or.inl hv.1⟩)).trans (add_le_add
          (hle c₁ Set.subset_union_left ⟨x.1, hx⟩ ⟨v, hv.1⟩)
          (hle c₂ Set.subset_union_right ⟨v, hv.2⟩ ⟨y.1, hy⟩))
      refine le_antisymm ?_ (let ⟨p, hp⟩ := cU.exists_walk_length_eq_dist a b; (hlb p).trans_eq hp)
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · simp only [D, hρ₁₁ a ha, hρ₁₁ b hb, hρ₂ a ha, hρ₂ b hb, SimpleGraph.dist_self, add_zero]
        exact hle c₁ Set.subset_union_left ⟨a.1, ha⟩ ⟨b.1, hb⟩
      · exact hcrU ha hb
      · rw [SimpleGraph.dist_comm, show D a b = D b a from congrArg₂ (· + ·) dist_comm dist_comm]
        exact hcrU hb ha
      · simp only [D, hρ₂₂ a ha, hρ₂₂ b hb, hρ₁ a ha, hρ₁ b hb, SimpleGraph.dist_self, zero_add]
        exact hle c₂ Set.subset_union_right ⟨a.1, ha⟩ ⟨b.1, hb⟩
    have hDc x y : D x y = D y x := congrArg₂ (· + ·) dist_comm dist_comm
    have c3L {a b c e} (ha : ρ₂ a = v₂) (hb : ρ₂ b = v₂) (hc : ρ₂ c = v₂) :
        D a b + D c e ≤ max (D a c + D b e) (D a e + D c b) := by
      have := ih₁ (ρ₁ a) (ρ₁ b) (ρ₁ c) (ρ₁ e); dsimp only [D]
      rw [ha, hb, hc, SimpleGraph.dist_self, SimpleGraph.dist_comm (u := v₂)]; omega
    have c3R {a b c e} (ha : ρ₁ a = v₁) (hb : ρ₁ b = v₁) (hc : ρ₁ c = v₁) :
        D a b + D c e ≤ max (D a c + D b e) (D a e + D c b) := by
      have := ih₂ (ρ₂ a) (ρ₂ b) (ρ₂ c) (ρ₂ e); dsimp only [D]
      rw [ha, hb, hc, SimpleGraph.dist_self, SimpleGraph.dist_comm (u := v₁)]; omega
    have c22 {a b c e} (ha : ρ₂ a = v₂) (hb : ρ₂ b = v₂) (hc : ρ₁ c = v₁) (he : ρ₁ e = v₁) :
        D a b + D c e ≤ max (D a c + D b e) (D a e + D c b) := by
      dsimp only [D]; rw [ha, hb, hc, he, SimpleGraph.dist_self, SimpleGraph.dist_self]
      have t₁ := c₁.dist_triangle (u := ρ₁ a) (v := v₁) (w := ρ₁ b)
      have t₂ := c₂.dist_triangle (u := ρ₂ c) (v := v₂) (w := ρ₂ e)
      rw [SimpleGraph.dist_comm (u := v₁)] at t₁; rw [SimpleGraph.dist_comm (u := v₂)]; omega
    have c22_cr {a b c e} (ha : ρ₂ a = v₂) (hc : ρ₂ c = v₂) (hb : ρ₁ b = v₁) (he : ρ₁ e = v₁) :
        D a b + D c e ≤ max (D a c + D b e) (D a e + D c b) := by
      dsimp only [D]; rw [ha, hc, hb, he]; omega
    intro s t u w; simp only [hD]; have := hDc s t; have := hDc s u; have := hDc s w
    have := hDc t u; have := hDc t w; have := hDc u w
    rcases s.2.imp (hρ₂ s) (hρ₁ s) with hs | hs <;> rcases t.2.imp (hρ₂ t) (hρ₁ t) with ht | ht <;>
      rcases u.2.imp (hρ₂ u) (hρ₁ u) with hu | hu <;> rcases w.2.imp (hρ₂ w) (hρ₁ w) with hw | hw
    all_goals first
      | exact c3L hs ht hu | exact c3R hs ht hu | exact c22 hs ht hu hw | exact c22_cr hs hu ht hw
      | (have := c3L hs ht hw (e := u); omega) | (have := c3L hu hw hs (e := t); omega)
      | (have := c3L hu hw ht (e := s); omega) | (have := c3R hs ht hw (e := u); omega)
      | (have := c3R hu hw hs (e := t); omega) | (have := c3R hu hw ht (e := s); omega)
      | (have := c22 hu hw hs ht; omega) | (have := c22_cr hs hw ht hu; omega)
      | (have := c22_cr ht hu hs hw; omega) | (have := c22_cr ht hw hs hu; omega)
/-- Explicit $1$-tree embedding of any finite $1$-sum of cliques `G` (`examples.tex`, L401–402). -/
noncomputable def TreeEmbedding.ofIsOneSumOfCliques {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsOneSumOfCliques G) : TreeEmbedding G h.connected 1 :=
  let _ : MetricSpace V := h.connected.metricSpace
  let isoU : G ≃g G.induce Set.univ := ⟨(Equiv.Set.univ V).symm, fun {_ _} ↦ Iff.rfl⟩
  have hex := Metric.satisfiesFourPointCondition_iff_exists_isMetricTree_isometry.mp
    ((satisfiesFourPointCondition_graph_iff G h.connected).mpr fun s t u w ↦ by
      simpa only [isoU.dist_eq] using osFourPt h (isoU s) (isoU t) (isoU u) (isoU w))
  Classical.choice (by
    rcases hex with ⟨_, _, Γ, hΓ, f, hf⟩; have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
    exact ⟨TreeEmbedding.ofCoordMaps G h.connected 1 (fun _ ↦ ⟨_, _, Γ, hΓ⟩) (fun _ x ↦ f x)
      (fun _ x y ↦ (hf.dist_eq x y).le) (fun x y _ ↦ ⟨0, (hf.dist_eq x y).ge⟩)⟩)
theorem TreeEmbedding.ofIsOneSumOfCliques_def {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsOneSumOfCliques G) (u v : V) : dist (TreeEmbedding.ofIsOneSumOfCliques h u 0)
      (TreeEmbedding.ofIsOneSumOfCliques h v 0) = (G.dist u v : ℝ) :=
  le_antisymm ((TreeEmbedding.ofIsOneSumOfCliques h).dist_coord_le 0 u v) (by
    rw [← (TreeEmbedding.ofIsOneSumOfCliques h).dist_toFun u v]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦ by rw [Subsingleton.elim j 0])
theorem diamondFree_and_cycleFree_iff_isChordal_and_diamondFree {V : Type*} (G : SimpleGraph V) :
    (G.IsInducedSubgraphFree diamondGraph ∧ ∀ n ≥ 4, G.IsInducedSubgraphFree (cycleGraph n)) ↔
    (G.IsChordal ∧ G.IsInducedSubgraphFree diamondGraph) := by
  rw [and_comm, isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact and_congr_left fun _ ↦ forall₂_congr fun _ _ ↦ isInducedSubgraphFree_iff _ _
private lemma osSet_of_induce {V : Type*} {G : SimpleGraph V} {U : Set V} {T : Set U}
    (hT : IsOneSumOfCliquesSet (G.induce U) T) : IsOneSumOfCliquesSet G (Subtype.val '' T) := by
  induction hT with
  | @clique S hne hcl => exact .clique (hne.image Subtype.val) fun x ⟨_, ha, h₁⟩ y ⟨_, hb, h₂⟩
      hne' ↦ h₁ ▸ h₂ ▸ hcl ha hb (fun h ↦ hne' (h₁ ▸ h₂ ▸ congrArg Subtype.val h))
  | @oneSum S₁ S₂ v _ _ hinter hno ih₁ ih₂ =>
    rw [Set.image_union]; refine .oneSum ih₁ ih₂
      (by rw [← Set.image_inter Subtype.val_injective, hinter, Set.image_singleton]) ?_
    rintro _ ⟨⟨x, hx₁, rfl⟩, hxv⟩ _ ⟨⟨y, hy₂, rfl⟩, hyv⟩ hadj
    exact hno x ⟨hx₁, (hxv <| congrArg Subtype.val ·)⟩ y ⟨hy₂, (hyv <| congrArg Subtype.val ·)⟩ hadj
private lemma reachCompl {V : Type*} {G : SimpleGraph V} {v : V}
    (hs : G.IsClique (G.neighborSet v)) : ∀ (n : ℕ) {a b : V} (ha : a ≠ v) (hb : b ≠ v)
      (p : G.Walk a b), p.length ≤ n → (G.induce ({v}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | 0, _, _, _, _, p, hn => by
    cases p <;> [exact .refl _; (simp only [Walk.length_cons] at hn; omega)]
  | n + 1, a, _, ha, hb, p, hn => by
    classical cases p with | nil => exact .refl _ | @cons _ w _ h₁ p₁ =>
    simp only [Walk.length_cons] at hn; by_cases hw : w = v
    · subst w; cases p₁ with | nil => exact absurd rfl hb | @cons _ y _ h₂ p₂ =>
      simp only [Walk.length_cons] at hn; have hr := reachCompl hs n h₂.ne' hb p₂ (by omega)
      exact if hay : a = y then hay ▸ hr else (Adj.reachable
        (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨y, h₂.ne'⟩ from hs h₁.symm h₂ hay)).trans hr
    · exact (Adj.reachable (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨w, hw⟩ from h₁)).trans
        (reachCompl hs n hw hb p₁ (by omega))
private lemma insertSimpOS {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree diamondGraph) {v : V} {S : Set V} (hvS : v ∉ S)
    (hNsub : G.neighborSet v ⊆ S) (hNcl : G.IsClique (G.neighborSet v))
    (hN2 : ∃ y ∈ G.neighborSet v, ∃ z ∈ G.neighborSet v, y ≠ z) (hS : IsOneSumOfCliquesSet G S) :
    IsOneSumOfCliquesSet G (insert v S) := by induction hS with
  | @clique C _ hcl =>
    have hCN : C = G.neighborSet v := Set.Subset.antisymm (fun x hxC ↦ by_contra fun hxN ↦
      let ⟨y, hyN, z, hzN, hyz⟩ := hN2
      hxN (adjDF hfree (hcl (hNsub hyN) (hNsub hzN) hyz) hyN.symm
        (hcl (hNsub hyN) hxC fun h ↦ hxN (h.symm ▸ hyN)) hzN.symm
        (hcl (hNsub hzN) hxC fun h ↦ hxN (h.symm ▸ hzN)) fun h ↦ hvS (h ▸ hxC))) hNsub
    refine .clique (Set.insert_nonempty v C) fun a ha b hb hab ↦ ?_
    rcases ha with rfl | haC <;> rcases hb with rfl | hbC
    exacts [absurd rfl hab, by rw [hCN] at hbC; exact hbC, by rw [hCN] at haC; exact haC.symm,
      hcl haC hbC hab]
  | @oneSum S₁ S₂ w h₁ h₂ hinter hno ih₁ ih₂ =>
    have insL {A B : Set V} (hvB : v ∉ B) (hNA : G.neighborSet v ⊆ A)
        (hA : IsOneSumOfCliquesSet G (insert v A)) (hB : IsOneSumOfCliquesSet G B)
        (hi : A ∩ B = {w}) (hn : ∀ x ∈ A \ {w}, ∀ y ∈ B \ {w}, ¬ G.Adj x y) :
        IsOneSumOfCliquesSet G (insert v (A ∪ B)) := by
      rw [← Set.insert_union]; refine .oneSum (v := w) hA hB ?_ ?_
      · ext z; exact ⟨fun ⟨h₁', h₂'⟩ ↦ hi ▸ ⟨h₁'.resolve_left (hvB <| · ▸ h₂'), h₂'⟩,
          fun h ↦ ⟨Or.inr (hi ▸ h).1, (hi ▸ h).2⟩⟩
      · rintro x ⟨rfl | hxA, hxw⟩ y ⟨hy, hyw⟩ hadj; exacts
          [hyw (hi ▸ (⟨hNA hadj, hy⟩ : y ∈ A ∩ B)), hn x ⟨hxA, hxw⟩ y ⟨hy, hyw⟩ hadj]
    rcases oneSum_clique_subset_or_subset hinter hno hNsub hNcl with hN₁ | hN₂
    · exact insL (hvS <| Or.inr ·) hN₁ (ih₁ (hvS <| Or.inl ·) hN₁) h₂ hinter hno
    · rw [Set.union_comm]; exact insL (hvS <| Or.inl ·) hN₂ (ih₂ (hvS <| Or.inr ·) hN₂) h₁
        (Set.inter_comm S₂ S₁ ▸ hinter) fun x hx y hy hadj ↦ hno y hy x hx hadj.symm
private lemma osChordalDiamondAux : ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
    Fintype.card W = n → H.Connected → H.IsChordal → H.IsInducedSubgraphFree diamondGraph →
    IsOneSumOfCliques H
  | 0, W, _, H, hn, hH, _, _ =>
    absurd hH.nonempty (not_nonempty_iff.mpr (Fintype.card_eq_zero_iff.mp hn))
  | m + 1, W, _, H, hn, hH, hch, hfree => by
    classical rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact @IsOneSumOfCliques.of_isClique _ hH.nonempty _ fun _ _ _ _ h ↦
        absurd (Subsingleton.elim _ _) h
    have : NeZero (Fintype.card W) := ⟨by omega⟩
    obtain ⟨σ, hσ⟩ := H.isChordal_iff_exists_isPerfectElimination.mp hch; let v : W := σ 0
    have hNcl : H.IsClique (H.neighborSet v) := fun x hx y hy hxy ↦ by
      have hp z (hz : H.Adj v z) : 0 < σ.symm z := Fin.pos_iff_ne_zero.mpr fun h0 ↦
        H.ne_of_adj hz (by simpa [v] using (congrArg σ h0).symm)
      simpa using hσ (hp x hx) (hp y hy) (σ.symm.injective.ne hxy)
        (by simpa [v] using hx) (by simpa [v] using hy)
    let w₀ := σ ⟨1, by omega⟩; have hw₀ : w₀ ≠ v := σ.injective.ne (Fin.ne_of_val_ne (by simp))
    have hN_ne : (H.neighborSet v).Nonempty := by
      have aux : ∀ {a b : W} (q : H.Walk a b), a ≠ b → ∃ w, H.Adj a w := fun q hne ↦ by
        cases q with | nil => exact (hne rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨p⟩ := hH.preconnected v w₀; exact aux p hw₀.symm
    let V' : Set W := {v}ᶜ; have : Fintype V' := Fintype.ofFinite V'
    have hconnV' : (H.induce V').Connected := { nonempty := ⟨⟨w₀, hw₀⟩⟩, preconnected := fun a b ↦
      let ⟨p⟩ := hH.preconnected a.1 b.1; reachCompl hNcl p.length a.2 b.2 p le_rfl }
    have hV'set : IsOneSumOfCliquesSet H V' := (Subtype.coe_image_univ V') ▸ osSet_of_induce
      (osChordalDiamondAux m _ (by simp [V', hn]) hconnV' (hch.induce V') (hfree.induce V'))
    have hNsub : H.neighborSet v ⊆ V' := fun x hx hxv ↦ H.loopless.irrefl v (hxv ▸ hx)
    by_cases hN2 : ∃ y ∈ H.neighborSet v, ∃ z ∈ H.neighborSet v, y ≠ z
    · rw [isOneSumOfCliques_iff, ← show insert v V' = Set.univ by ext x; simp [V', em]]
      exact insertSimpOS hfree (by simp [V']) hNsub hNcl hN2 hV'set
    push Not at hN2; obtain ⟨u, huN⟩ := hN_ne; have hNeq : H.neighborSet v = {u} :=
      Set.Subset.antisymm (fun x hx ↦ hN2 x hx u huN) (Set.singleton_subset_iff.mpr huN)
    have hK₂ : IsOneSumOfCliquesSet H {v, u} := .clique ⟨v, Or.inl rfl⟩ fun a ha b hb hab ↦ by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact huN | exact huN.symm
    have hinter : V' ∩ {v, u} = {u} := Set.Subset.antisymm (fun _ ⟨h1, h2⟩ ↦ h2.resolve_left h1)
      (Set.singleton_subset_iff.mpr ⟨(H.ne_of_adj huN).symm, Or.inr rfl⟩)
    have hno : ∀ x ∈ V' \ {u}, ∀ y ∈ ({v, u} : Set W) \ {u}, ¬ H.Adj x y := by
      rintro x ⟨_, hxu⟩ y ⟨rfl | rfl, hyu⟩ hadj; exacts [hxu (hNeq ▸ hadj.symm), hyu rfl]
    rw [isOneSumOfCliques_iff, ← show V' ∪ {v, u} = Set.univ by ext x; simp [V']; tauto]
    exact IsOneSumOfCliquesSet.oneSum hV'set hK₂ hinter hno
section RankOneTFAE
variable {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected)
/-- **Theorem 3.7 (`\label{thm: phylogenetic rank one}`, unconditional rank-`≤ 1` `List.TFAE`)**. -/
theorem phylogeneticRank_le_one_tfae : List.TFAE [phylogeneticRank G hG ≤ 1,
      G.IsInducedSubgraphFree diamondGraph ∧ ∀ n ≥ 4, G.IsInducedSubgraphFree (cycleGraph n),
      G.IsChordal ∧ G.IsInducedSubgraphFree diamondGraph, IsOneSumOfCliques G] := by
  tfae_have 1 → 2 := fun hrank ↦ by
    have hfree : G.IsInducedSubgraphFree diamondGraph := (isInducedSubgraphFree_iff _ _).mpr
      ⟨fun f ↦ by
        have := phylogeneticRank_le_of_isIsometricMap diamondGraph_connected hG
          (isIsometricMap_of_diamondGraph_embedding f)
        rw [phylogeneticRank_diamondGraph] at this; omega⟩
    refine ⟨hfree, fun n hn ↦ (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
    obtain ⟨m, hm4, -, g, hg⟩ := exists_isometric_cycle_of_induced_cycle hfree hn f
    have := phylogeneticRank_le_of_isIsometricMap (connected_cycleGraph (by omega)) hG hg
    rw [phylogeneticRank_cycleGraph hm4] at this; omega
  tfae_have 2 → 3 := (diamondFree_and_cycleFree_iff_isChordal_and_diamondFree G).mp
  tfae_have 3 → 4 := fun ⟨hch, hfree⟩ ↦ by
    cases nonempty_fintype V; exact osChordalDiamondAux (Fintype.card V) G rfl hG hch hfree
  tfae_have 4 → 1 := fun h ↦ phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofIsOneSumOfCliques h⟩
  tfae_finish
theorem phylogeneticRank_le_one_iff_diamondFree_and_cycleFree : phylogeneticRank G hG ≤ 1 ↔
    G.IsInducedSubgraphFree diamondGraph ∧ ∀ n ≥ 4, G.IsInducedSubgraphFree (cycleGraph n) :=
  (phylogeneticRank_le_one_tfae G hG).out 1 2
theorem phylogeneticRank_le_one_iff_isChordal_and_diamondFree :
    phylogeneticRank G hG ≤ 1 ↔ G.IsChordal ∧ G.IsInducedSubgraphFree diamondGraph :=
  (phylogeneticRank_le_one_tfae G hG).out 1 3
theorem phylogeneticRank_le_one_iff_isOneSumOfCliques :
    phylogeneticRank G hG ≤ 1 ↔ IsOneSumOfCliques G := (phylogeneticRank_le_one_tfae G hG).out 1 4
theorem diamondFree_and_cycleFree_iff_isOneSumOfCliques (hG : G.Connected) :
    (G.IsInducedSubgraphFree diamondGraph ∧ ∀ n ≥ 4, G.IsInducedSubgraphFree (cycleGraph n)) ↔
      IsOneSumOfCliques G := (phylogeneticRank_le_one_tfae G hG).out 2 4
theorem isChordal_and_diamondFree_iff_isOneSumOfCliques (hG : G.Connected) :
    (G.IsChordal ∧ G.IsInducedSubgraphFree diamondGraph) ↔ IsOneSumOfCliques G :=
  (phylogeneticRank_le_one_tfae G hG).out 3 4
section RankOneExact
variable [Nontrivial V]
/-- **Theorem 3.7 (`\label{thm: phylogenetic rank one}`, exact `= 1` TFAE on `[Nontrivial V]`)**. -/
theorem phylogeneticRank_eq_one_tfae : List.TFAE [phylogeneticRank G hG = 1,
      G.IsInducedSubgraphFree diamondGraph ∧ ∀ n ≥ 4, G.IsInducedSubgraphFree (cycleGraph n),
      G.IsChordal ∧ G.IsInducedSubgraphFree diamondGraph, IsOneSumOfCliques G] := by
  have h1 : 1 ≤ phylogeneticRank G hG := (one_le_phylogeneticRank_iff G hG).mpr inferInstance
  tfae_have 1 ↔ 2 := (by omega : phylogeneticRank G hG = 1 ↔ phylogeneticRank G hG ≤ 1).trans
    (phylogeneticRank_le_one_iff_diamondFree_and_cycleFree G hG)
  tfae_have 2 ↔ 3 := (phylogeneticRank_le_one_tfae G hG).out 2 3
  tfae_have 3 ↔ 4 := (phylogeneticRank_le_one_tfae G hG).out 3 4; tfae_finish
theorem phylogeneticRank_eq_one_iff_diamondFree_and_cycleFree : phylogeneticRank G hG = 1 ↔
    G.IsInducedSubgraphFree diamondGraph ∧ ∀ n ≥ 4, G.IsInducedSubgraphFree (cycleGraph n) :=
  (phylogeneticRank_eq_one_tfae G hG).out 1 2
theorem phylogeneticRank_eq_one_iff_isChordal_and_diamondFree :
    phylogeneticRank G hG = 1 ↔ G.IsChordal ∧ G.IsInducedSubgraphFree diamondGraph :=
  (phylogeneticRank_eq_one_tfae G hG).out 1 3
theorem phylogeneticRank_eq_one_iff_isOneSumOfCliques :
    phylogeneticRank G hG = 1 ↔ IsOneSumOfCliques G := (phylogeneticRank_eq_one_tfae G hG).out 1 4
end RankOneExact
end RankOneTFAE
theorem isOneSumOfCliques_of_isTree {V : Type*} [Finite V] {G : SimpleGraph V} (hT : G.IsTree) :
    IsOneSumOfCliques G :=
  (phylogeneticRank_le_one_iff_isOneSumOfCliques G hT.connected).mp
    (phylogeneticRank_le_one_of_isTree hT)
/-- **Boundary counterexample ($K_1$)**: `(⊥ : SimpleGraph Unit)` has `phylogeneticRank = 0`. -/
theorem bot_unit_chordal_diamondFree_oneSum_and_rank_zero :
    ((⊥ : SimpleGraph Unit).IsInducedSubgraphFree diamondGraph ∧
      ∀ n ≥ 4, (⊥ : SimpleGraph Unit).IsInducedSubgraphFree (cycleGraph n)) ∧
    ((⊥ : SimpleGraph Unit).IsChordal ∧ (⊥ : SimpleGraph Unit).IsInducedSubgraphFree diamondGraph) ∧
    IsOneSumOfCliques (⊥ : SimpleGraph Unit) ∧
    phylogeneticRank (⊥ : SimpleGraph Unit) isTree_bot_unit.connected = 0 ∧
    phylogeneticRank (⊥ : SimpleGraph Unit) isTree_bot_unit.connected ≠ 1 :=
  ⟨(phylogeneticRank_le_one_iff_diamondFree_and_cycleFree _ _).mp
      (by rw [phylogeneticRank_bot_unit]; omega),
    (phylogeneticRank_le_one_iff_isChordal_and_diamondFree _ _).mp
      (by rw [phylogeneticRank_bot_unit]; omega),
    (phylogeneticRank_le_one_iff_isOneSumOfCliques _ _).mp
      (by rw [phylogeneticRank_bot_unit]; omega),
    phylogeneticRank_bot_unit, phylogeneticRank_bot_unit ▸ by decide⟩
/-- **Connected-hereditariness (`c-hereditary`) of rank `≤ 1`** (`computations.tex`). -/
theorem phylogeneticRank_le_one_of_embedding {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (f : H ↪g G) (hrank : phylogeneticRank G hG ≤ 1) : phylogeneticRank H hH ≤ 1 :=
  (phylogeneticRank_le_one_iff_isChordal_and_diamondFree H hH).mpr
    ⟨f.isChordal ((phylogeneticRank_le_one_iff_isChordal_and_diamondFree G hG).mp hrank).1,
      ((phylogeneticRank_le_one_iff_isChordal_and_diamondFree G hG).mp hrank).2.of_embedding f⟩
theorem phylogeneticRank_induce_le_one_of_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hrank : phylogeneticRank G hG ≤ 1) {S : Set V}
    (hS : (G.induce S).Connected) : phylogeneticRank (G.induce S) hS ≤ 1 :=
  phylogeneticRank_le_one_of_embedding hG hS (Embedding.induce S) hrank
theorem phylogeneticRank_induce_eq_one_of_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hrank : phylogeneticRank G hG = 1) {S : Set V}
    [Nontrivial S] (hS : (G.induce S).Connected) : phylogeneticRank (G.induce S) hS = 1 :=
  le_antisymm (phylogeneticRank_induce_le_one_of_le_one hG hrank.le hS)
    ((one_le_phylogeneticRank_iff (G.induce S) hS).mpr inferInstance)
theorem phylogeneticRank_eq_one_of_embedding {V W : Type*} [Finite V] [Finite W]
    [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (f : H ↪g G) (hrank : phylogeneticRank G hG = 1) : phylogeneticRank H hH = 1 :=
  le_antisymm (phylogeneticRank_le_one_of_embedding hG hH f hrank.le)
    ((one_le_phylogeneticRank_iff H hH).mpr inferInstance)
end Papers.arxiv_2609_19372
