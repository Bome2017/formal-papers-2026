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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2609_19372.Defs

/-!
# Graph Families of Half-Vertex Phylogenetic Rank and the $K_8 \setminus 2 C_4$ Sharpness Example

Formalizes the five half-vertex phylogenetic-rank graph families, the exact rank of the $3$-prism,
and the $K_8 \setminus 2 C_4$ sharpness example from `arXiv:2609.19372v1` under standard Lean
axioms.

## Main declarations
- `connected_compl_cycleGraph`, `dist_compl_cycleGraph`, `phylogeneticRank_compl_cycleGraph`,
  `prismGraphIsoComplCycleSix`, `phylogeneticRank_prismGraph_eq_three`,
  `prismTreeEmbedding_attainsRank`: even-cycle complements $(C_n)^c$ and the $3$-prism.
- `even_card_of_compl_degree_one`, `connected_of_compl_degree_one`, `completeMinusMatching`,
  `phylogeneticRank_of_compl_degree_one`, `phylogeneticRank_completeMinusMatching`: $K_n - M$.
- `phylogeneticRank_hypercubeGraph`, `phylogeneticRank_hypercubeGraph_eq_card_div_two`,
  `even_and_six_le_card_hypercube`: hypercube graphs $Q_k$.
- `yBranchTree`, `complCycleGraphSumTreeEmbedding`, `phylogeneticRank_compl_cycleGraph_sum`,
  `phylogeneticRank_of_iso_compl_cycleGraph_sum`: $K_n \setminus (C_{k_1} \sqcup C_{k_2})$.
- `preconnected_johnsonGraph`, `connected_johnsonGraph`, `dist_johnsonGraph`,
  `even_and_six_le_centralBinom`, `phylogeneticRank_johnsonGraph_two_mul`: $J_{2k,k}$.
- `doubleCherryTree`, `complCycleFourSumTreeEmbedding`, `phylogeneticRank_compl_cycleFour_sum`,
  `complCycleFourSumTreeEmbedding_attainsRank`: rank $2$ of $K_8 \setminus (C_4 \sqcup C_4)$.

## Source correspondence
- `background.tex` (`arXiv:2609.19372v1`, Example 2.5, L168) and
  `examples.tex` (Theorem 3.3 `\label{thm: examples with rank n/2}` L77–212; Example 3.4 & Figure 3
  `\label{example: K8 minus 2x C4}`, `\label{fig: K8 minus 2x C4 embed}` L217–275).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2609_19372
open SimpleGraph

/-! ### 1. Private Helpers: Pair-Partition Bound, Path-Map Subsets, Cycles, and Small Trees -/
/-- Local decidability of adjacency on a disjoint sum of graphs `G ⊕g H`. -/
local instance instDecidableRelSumAdj {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v | .inr u, .inr v => ‹DecidableRel H.Adj› u v
  | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm
private lemma le_rank_of_pair_lt {V α : Type*} [Finite V] [Fintype α] {G : SimpleGraph V} (hG :
    G.Connected) (P : α → V × V) (hne : ∀ a, (P a).1 ≠ (P a).2) (hviol : ∀ a b, a ≠ b → max (G.dist
    (P a).1 (P b).1 + G.dist (P a).2 (P b).2) (G.dist (P a).1 (P b).2 + G.dist (P a).2 (P b).1) <
    G.dist (P a).1 (P a).2 + G.dist (P b).1 (P b).2) : Fintype.card α ≤ phylogeneticRank G hG := by
  obtain ⟨ι⟩ := exists_treeEmbedding_rank G hG
  choose c hc using fun a : α ↦ ι.exists_coord_dist_eq (Or.inl (hne a))
  refine (Fintype.card_le_of_injective c fun a b hab ↦ ?_).trans_eq (by simp); by_contra hne_ab
  have h4 := (Metric.IsRealTree.four_point_ineq (ι (P a).1 (c a)) (ι (P a).2 (c a)) (ι (P b).1 (c
    a)) (ι (P b).2 (c a))).trans (max_le_max (add_le_add (ι.dist_coord_le (c a) (P a).1 (P b).1)
    (ι.dist_coord_le (c a) (P a).2 (P b).2)) (add_le_add (ι.dist_coord_le (c a) (P a).1 (P b).2)
    (ι.dist_coord_le (c a) (P a).2 (P b).1)))
  rw [hc a, hab, hc b] at h4; rcases max_lt_iff.mp (hviol a b hne_ab) with ⟨hv1, hv2⟩
  exact absurd h4 (not_le_of_gt (max_lt (by exact_mod_cast hv1) (by exact_mod_cast hv2)))
private lemma card_of_involution {V : Type*} [Fintype V] (σ : V → V) (hσ : Function.Involutive σ) (p
    : V → Prop) [DecidablePred p] (hp : ∀ v, p (σ v) ↔ ¬ p v) : 2 * Fintype.card {v : V // p v} =
    Fintype.card V := by
  let e : {v : V // p v} ≃ {v : V // ¬ p v} := ⟨fun x ↦ ⟨σ x.1, fun h ↦ ((hp x.1).mp h) x.2⟩, fun y
    ↦ ⟨σ y.1, (hp y.1).mpr y.2⟩, fun x ↦ Subtype.ext (hσ x.1), fun y ↦ Subtype.ext (hσ y.1)⟩
  have hsum := Fintype.card_congr (Equiv.sumCompl p)
  rw [Fintype.card_sum, ← Fintype.card_congr e] at hsum; omega
private lemma rank_le_of_pathMaps {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (p
    : V → Prop) [DecidablePred p] (hboth : ∀ u v, u ≠ v → ¬ p u → ¬ p v → ∃ x, p x ∧ (G.dist x u +
    G.dist u v ≤ G.dist x v ∨ G.dist x v + G.dist u v ≤ G.dist x u)) : phylogeneticRank G hG ≤
    Fintype.card {x : V // p x} := by
  classical
  let e : Fin (Fintype.card {x : V // p x}) ≃ {x : V // p x} := (Fintype.equivFin _).symm
  refine phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofCoordMaps G hG _ (fun i ↦ pathMapTree G hG
    (e i).1) (fun i u ↦ pathMap G hG (e i).1 u) (fun i u v ↦ dist_pathMap_le G hG (e i).1 u v) fun u
    v huv ↦ ?_⟩
  if hu : p u then exact ⟨e.symm ⟨u, hu⟩, by rw [e.apply_symm_apply, dist_pathMap_self_left]⟩
  else if hv : p v then exact ⟨e.symm ⟨v, hv⟩, by rw [e.apply_symm_apply, dist_pathMap_self_right]⟩
  else
    obtain ⟨x, hx, h1 | h2⟩ := hboth u v huv hu hv <;> refine ⟨e.symm ⟨x, hx⟩, ?_⟩ <;> rw
      [e.apply_symm_apply, dist_pathMap, le_abs]
    · exact Or.inr (by have : (G.dist x u : ℝ) + G.dist u v ≤ G.dist x v := mod_cast h1; linarith)
    · exact Or.inl (by have : (G.dist x v : ℝ) + G.dist u v ≤ G.dist x u := mod_cast h2; linarith)
private lemma compl_connected_of_two_hop {V : Type*} {H : SimpleGraph V}
    [Nonempty V] (h2 : ∀ {u v}, H.Adj u v → ∃ z, Hᶜ.Adj u z ∧ Hᶜ.Adj z v) :
    Hᶜ.Connected := by
  classical
  exact
    { nonempty := inferInstance
      preconnected u v := if huv : u = v then huv ▸ ⟨.nil⟩
        else if hs : H.Adj u v then let ⟨_, h1, h2'⟩ := h2 hs; ⟨.cons h1 (.cons h2' .nil)⟩
        else ⟨.cons ((H.compl_adj u v).mpr ⟨huv, hs⟩) .nil⟩ }
private lemma compl_dist_of_two_hop {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel
    H.Adj] [Nonempty V] (h2 : ∀ {u v}, H.Adj u v → ∃ z, Hᶜ.Adj u z ∧ Hᶜ.Adj z v) (u v : V) : Hᶜ.dist
    u v = if u = v then 0 else if H.Adj u v then 2 else 1 := by
  have hconn := compl_connected_of_two_hop h2; split_ifs with huv hs
  · subst huv; simp
  · obtain ⟨_, h1, h2'⟩ := h2 hs; have : Hᶜ.dist u v ≤ 2 := dist_le (.cons h1 (.cons h2' .nil))
    have := mt hconn.dist_eq_zero_iff.mp huv
    have : Hᶜ.dist u v ≠ 1 := fun h ↦ ((H.compl_adj u v).mp (dist_eq_one_iff_adj.mp h)).2 hs; omega
  · exact dist_eq_one_iff_adj.mpr ((H.compl_adj u v).mpr ⟨huv, hs⟩)
private lemma cycle_adj_val {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : (cycleGraph n).Adj u v ↔ u.1 + 1 =
    v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 + 1 = n) ∨ (v.1 = 0 ∧ u.1 + 1 = n) := by
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 + 1 = n) := fun a b ↦
    by have := a.isLt; have := b.isLt; rcases le_or_gt b.1 a.1 with hle | hlt
       · rw [Fin.sub_val_of_le hle]; omega
       · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega
  rw [cycleGraph_adj', hsub u v, hsub v u]; omega
private def cyclePred {k : ℕ} (a : Fin k) : Fin k :=
  ⟨if a.1 = 0 then k - 1 else a.1 - 1, by have := a.isLt; split_ifs <;> omega⟩
private def cycleSucc {k : ℕ} (a : Fin k) : Fin k :=
  ⟨if a.1 + 1 = k then 0 else a.1 + 1, by have := a.isLt; split_ifs <;> omega⟩
private lemma cycle_adj_pred_succ {k : ℕ} (hk : 3 ≤ k) (u v : Fin k) : (cycleGraph k).Adj u v ↔ v =
    cyclePred u ∨ v = cycleSucc u := by
  have := u.isLt; have := v.isLt; rw [cycle_adj_val hk]
  simp only [Fin.ext_iff, cyclePred, cycleSucc]; split_ifs <;> omega
private def flipEven {m : ℕ} (v : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by have := v.isLt; split_ifs <;> omega⟩
private lemma flipEven_involutive {m : ℕ} : Function.Involutive (@flipEven m) := fun v ↦ Fin.ext
    (by have := v.isLt; dsimp [flipEven]; split_ifs <;> omega)
private lemma flipEven_mod_two {m : ℕ} (v : Fin (2 * m)) : (flipEven v).1 % 2 = 0 ↔ v.1 % 2 ≠ 0 :=
  by have := v.isLt; dsimp [flipEven]; split_ifs <;> omega
private lemma card_even_fin (m : ℕ) : Fintype.card {v : Fin (2 * m) // v.1 % 2 = 0} = m := by
  have h := card_of_involution (@flipEven m) flipEven_involutive (fun v ↦ v.1 % 2 = 0)
    flipEven_mod_two; rw [Fintype.card_fin] at h; omega
private def pairLo {m : ℕ} (a : Fin m) : Fin (2 * m) := ⟨2 * a.1, by have := a.isLt; omega⟩
private def pairHi {m : ℕ} (a : Fin m) : Fin (2 * m) := ⟨2 * a.1 + 1, by have := a.isLt; omega⟩
private lemma compl_cycle_four_pt {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin (2 * m) → V) (hdist : ∀ x y, G.dist (f x) (f y) =
      if x = y then 0 else if (cycleGraph (2 * m)).Adj x y then 2 else 1)
    {a b : Fin m} (hab : a ≠ b) :
    max (G.dist (f (pairLo a)) (f (pairLo b)) + G.dist (f (pairHi a)) (f (pairHi b))) (G.dist (f
      (pairLo a)) (f (pairHi b)) + G.dist (f (pairHi a)) (f (pairLo b))) <
      G.dist (f (pairLo a)) (f (pairHi a)) + G.dist (f (pairLo b)) (f (pairHi b)) := by
  have := a.isLt; have := b.isLt; have := Fin.val_ne_of_ne hab
  have hd0 : ∀ c : Fin m, G.dist (f (pairLo c)) (f (pairHi c)) = 2 := fun c ↦ by
    have := c.isLt; simp [hdist, Fin.ext_iff, cycle_adj_val (by omega : 3 ≤ 2 * m), pairLo, pairHi]
  rw [hd0 a, hd0 b]; simp only [hdist, Fin.ext_iff, cycle_adj_val (by omega : 3 ≤ 2 * m)]
  dsimp only [pairLo, pairHi]; split_ifs <;> grind
private noncomputable def halfTreeGraph {m : ℕ} (p : Fin m → Fin (m + 1)) (w : Fin m → ℕ) (hw : ∀ e,
    0 < w e) : MetricGraph (Fin (m + 1)) (Fin m) Empty :=
  MetricGraph.ofEdgeLen p Fin.succ (fun e ↦ (w e : ℝ) / 2) (fun e ↦ by have := hw e; positivity)
    Empty.elim
private lemma halfTreeGraph_walk {m : ℕ} (p : Fin m → Fin (m + 1)) (hp : ∀ e, (p e).1 ≤ e.1) (w :
    Fin m → ℕ) (hw : ∀ e, 0 < w e) : ∀ k (v : Fin (m + 1)), v.1 ≤ k → Nonempty ((halfTreeGraph p w
    hw).Walk 0 v)
  | 0, v, hv => by obtain rfl : v = 0 := Fin.ext (by change v.1 = 0; omega); exact ⟨.nil 0⟩
  | k + 1, v, hv => if hv0 : v.1 = 0 then by obtain rfl : v = 0 := Fin.ext hv0; exact ⟨.nil 0⟩
    else by
      have hvm : v.1 - 1 < m := by have := v.isLt; omega
      obtain ⟨q⟩ := halfTreeGraph_walk p hp w hw k (p ⟨v.1 - 1, hvm⟩)
        (by have := hp ⟨v.1 - 1, hvm⟩; dsimp at this; omega)
      exact ⟨q.append (.consFwd ⟨v.1 - 1, hvm⟩ rfl (Fin.ext (by change (v.1 - 1) + 1 = v.1; omega))
        (.nil v))⟩
private noncomputable def halfFinTree {m : ℕ} (p : Fin m → Fin (m + 1)) (hp : ∀ e, (p e).1 ≤ e.1)
    (w : Fin m → ℕ) (hw : ∀ e, 0 < w e) : FinMetricTree :=
  ⟨m + 1, m, halfTreeGraph p w hw, by
    rw [MetricGraph.isMetricTree_iff_card_eq]; refine ⟨⟨⟨0⟩, fun u v ↦ ?_⟩, inferInstance, by simp⟩
    obtain ⟨pu⟩ := halfTreeGraph_walk p hp w hw m u (Nat.le_of_lt_succ u.isLt)
    obtain ⟨pv⟩ := halfTreeGraph_walk p hp w hw m v (Nat.le_of_lt_succ v.isLt)
    exact ⟨pu.reverse.append pv⟩⟩
private def treeHDistAux {m : ℕ} (p : Fin m → Fin (m + 1)) (w : Fin m → ℕ) : ℕ → Fin (m + 1) → Fin
    (m + 1) → ℕ
  | 0, _, _ => 0
  | k + 1, u, v => if huv : u = v then 0 else if u.1 < v.1 then
      have hv : v.1 - 1 < m := by have := v.isLt; omega
      treeHDistAux p w k u (p ⟨v.1 - 1, hv⟩) + w ⟨v.1 - 1, hv⟩
    else have hu : u.1 - 1 < m := by have := u.isLt; have := Fin.val_ne_of_ne huv; omega
      treeHDistAux p w k (p ⟨u.1 - 1, hu⟩) v + w ⟨u.1 - 1, hu⟩
private def treeHDist {m : ℕ} (p : Fin m → Fin (m + 1)) (w : Fin m → ℕ) (u v : Fin (m + 1)) : ℕ :=
    treeHDistAux p w (2 * m + 1) u v
private lemma halfTreeGraph_dist_eq {m : ℕ} (p : Fin m → Fin (m + 1)) (hp : ∀ e, (p e).1 ≤ e.1) (w :
    Fin m → ℕ) (hw : ∀ e, 0 < w e) (hcert : ∀ u e, treeHDist p w u e.succ ≤ treeHDist p w u (p e) +
    w e ∧ treeHDist p w u (p e) ≤ treeHDist p w u e.succ + w e) (u v : Fin (m + 1)) : dist (.vertex
    u : (halfFinTree p hp w hw).Point) (.vertex v) = (treeHDist p w u v : ℝ) / 2 := by
  let Γ := halfTreeGraph p w hw
  let _ : Fact Γ.IsPreconnected := (halfFinTree p hp w hw).instFactIsPreconnected
  have hedge : ∀ e : Fin m, dist (.vertex (p e) : Γ.Point) (.vertex e.succ) ≤ (w e : ℝ) / 2 := fun e
    ↦ (Γ.dist_vertex_le_walk_length (.consFwd e rfl rfl (.nil _))).trans_eq
    (by change (w e : ℝ) / 2 + 0 = _; ring)
  have hle : ∀ k (x y : Fin (m + 1)), x.1 + y.1 ≤ k →
      dist (.vertex x : Γ.Point) (.vertex y) ≤ (treeHDistAux p w k x y : ℝ) / 2 := by
    intro k; induction k with
    | zero => intro x y hk; obtain rfl : x = y := Fin.ext (by omega); simp [treeHDistAux]
    | succ k ih =>
      intro x y hk; simp only [treeHDistAux]; split_ifs with hxy hlt
      · subst hxy; simp
      · let e : Fin m := ⟨y.1 - 1, by have := y.isLt; omega⟩
        have h1 := ih x (p e) (by have h := hp e; change (p e).1 ≤ y.1 - 1 at h; omega)
        have h2 : dist (.vertex (p e) : Γ.Point) (.vertex y) ≤ (w e : ℝ) / 2 := Fin.ext
          (by change (y.1 - 1) + 1 = y.1; omega : e.succ.1 = y.1) ▸ hedge e
        exact (dist_triangle _ (.vertex (p e)) _).trans (by dsimp [e] at h1 h2; push_cast; linarith)
      · have := Fin.val_ne_of_ne hxy; let e : Fin m := ⟨x.1 - 1, by have := x.isLt; omega⟩
        have h1 := ih (p e) y (by have h := hp e; change (p e).1 ≤ x.1 - 1 at h; omega)
        have h2 : dist (.vertex x : Γ.Point) (.vertex (p e)) ≤ (w e : ℝ) / 2 := Fin.ext
          (by change (x.1 - 1) + 1 = x.1; omega : e.succ.1 = x.1) ▸ (_root_.dist_comm (.vertex (p e)
          : Γ.Point) (.vertex e.succ) ▸ hedge e)
        exact (dist_triangle _ (.vertex (p e)) _).trans (by dsimp [e] at h1 h2; push_cast; linarith)
  refine le_antisymm (hle (2 * m + 1) u v (by have := u.isLt; have := v.isLt; omega)) ?_
  let φ : Fin (m + 1) → ℝ := fun z ↦ (treeHDist p w u z : ℝ) / 2
  let uE : Fin m → ℝ → ℝ := fun e t ↦ φ (Γ.src e) + (t / Γ.edgeLen e) * (φ (Γ.tgt e) - φ (Γ.src e))
  have hb := Γ.abs_sub_le_dist_of_edge_ray_lipschitz (f := Γ.mkFun φ uE Empty.elim) (fun e s hs t ht
    ↦ ?_) (fun r ↦ r.elim) (.vertex u) (.vertex v)
  · change (treeHDist p w u v : ℝ) / 2 ≤ dist (.vertex u : Γ.Point) (.vertex v)
    simpa [φ, show treeHDist p w u u = 0 by simp [treeHDist, treeHDistAux],
      abs_of_nonneg (by positivity : 0 ≤ (treeHDist p w u v : ℝ) / 2)] using hb
  · have hne := Γ.edgeLen_ne_zero e; obtain ⟨h1, h2⟩ := hcert u e
    have h1' : (treeHDist p w u e.succ : ℝ) ≤ treeHDist p w u (p e) + w e := mod_cast h1
    have h2' : (treeHDist p w u (p e) : ℝ) ≤ treeHDist p w u e.succ + w e := mod_cast h2
    rw [Γ.mkFun_edgeMap φ uE Empty.elim e (by simp [uE]) (by simp [uE, div_self hne]) ht,
      Γ.mkFun_edgeMap φ uE Empty.elim e (by simp [uE]) (by simp [uE, div_self hne]) hs,
      show uE e t - uE e s = (t - s) * ((φ (Γ.tgt e) - φ (Γ.src e)) / Γ.edgeLen e) by
        simp [uE]; ring, abs_mul, abs_div, abs_of_pos (Γ.edgeLen_pos e)]
    refine mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (Γ.edgeLen_pos e)).mpr ?_)
    change |φ e.succ - φ (p e)| ≤ (w e : ℝ) / 2; dsimp only [φ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Complement of Even Cycles $K_n \setminus C_n$ and Exact Rank of `prismGraph` -/
private lemma exists_common_compl_cycle_adj {n : ℕ} (hn : 5 ≤ n) {u v : Fin n} (hadj : (cycleGraph
    n).Adj u v) : ∃ w : Fin n, (cycleGraph n)ᶜ.Adj u w ∧ (cycleGraph n)ᶜ.Adj w v := by
  have hsucc : ∀ a : Fin n, ∃ w, (cycleGraph n)ᶜ.Adj a w ∧ (cycleGraph n)ᶜ.Adj w (cycleSucc a) :=
    fun a ↦ ⟨⟨if a.1 + 3 < n then a.1 + 3 else a.1 + 3 - n, by have := a.isLt; split_ifs <;> omega⟩,
      by have := a.isLt; simp only [compl_adj, ne_eq, Fin.ext_iff,
           cycle_adj_val (by omega : 3 ≤ n), cycleSucc]; split_ifs <;> grind⟩
  rcases (cycle_adj_pred_succ (by omega) u v).mp hadj with rfl | rfl
  · obtain ⟨w, h1, h2⟩ := hsucc (cyclePred u)
    have hs : cycleSucc (cyclePred u) = u := Fin.ext
      (by have := u.isLt; dsimp [cyclePred, cycleSucc]; split_ifs <;> omega)
    exact ⟨w, (hs ▸ h2).symm, h1.symm⟩
  · exact hsucc u
/-- For $n \ge 5$, `(SimpleGraph.cycleGraph n)ᶜ` ($K_n \setminus C_n$) is connected. -/
theorem connected_compl_cycleGraph {n : ℕ} (hn : 5 ≤ n) : (cycleGraph n)ᶜ.Connected :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  compl_connected_of_two_hop (exists_common_compl_cycle_adj hn)
/-- Shortest-walk distance in `(SimpleGraph.cycleGraph n)ᶜ` for $n \ge 5$. -/
theorem dist_compl_cycleGraph {n : ℕ} (hn : 5 ≤ n) (u v : Fin n) :
    (cycleGraph n)ᶜ.dist u v = if u = v then 0 else if (cycleGraph n).Adj u v then 2 else 1 :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  compl_dist_of_two_hop (exists_common_compl_cycle_adj hn) u v
/-- For every even $n \ge 6$, `(SimpleGraph.cycleGraph n)ᶜ` has phylogenetic rank $n / 2$. -/
theorem phylogeneticRank_compl_cycleGraph {n : ℕ} (heven : Even n) (hn : 6 ≤ n) : phylogeneticRank
    (cycleGraph n)ᶜ (connected_compl_cycleGraph (Nat.le_of_succ_le hn)) = n / 2 := by
  have ⟨h5, h3⟩ : 5 ≤ n ∧ 3 ≤ n := ⟨Nat.le_of_succ_le hn, by omega⟩
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  let hconn := connected_compl_cycleGraph h5; refine le_antisymm ?_ ?_
  · have hle := rank_le_of_pathMaps hconn (fun v ↦ v.1 % 2 = 0) fun u v huv hu hv ↦ ?_
    · rw [card_even_fin] at hle; omega
    · have := u.isLt; have := v.isLt; have := Fin.val_ne_of_ne huv
      let z := if (cycleGraph (2 * m)).Adj (cyclePred u) v then cycleSucc u else cyclePred u
      refine ⟨z, by dsimp [z]; split_ifs <;> (dsimp [cyclePred, cycleSucc]; split_ifs <;> omega),
        Or.inr ?_⟩
      dsimp only [z]; split_ifs with hpv <;>
        simp only [dist_compl_cycleGraph h5, Fin.ext_iff, cycle_adj_val h3] at hpv ⊢ <;>
        dsimp only [cyclePred, cycleSucc] at hpv ⊢ <;> (split_ifs at hpv ⊢ <;> grind)
  · simpa [Nat.mul_div_right m (by positivity : 0 < 2)] using le_rank_of_pair_lt hconn (fun a : Fin
      m ↦ (pairLo a, pairHi a))
        (fun a h ↦ by have := congrArg Fin.val h; change 2 * a.1 = 2 * a.1 + 1 at this; omega)
        fun a b hab ↦ compl_cycle_four_pt (by omega) (fun x ↦ x) (dist_compl_cycleGraph h5) hab
private def prismPermFun : Fin 6 → Fin 6 | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 5
/-- Explicit graph isomorphism `prismGraph ≃g (SimpleGraph.cycleGraph 6)ᶜ` swapping `1` and `4`. -/
def prismGraphIsoComplCycleSix : prismGraph ≃g (cycleGraph 6)ᶜ :=
  ⟨⟨prismPermFun, prismPermFun, fun u ↦ by fin_cases u <;> rfl, fun u ↦ by fin_cases u <;> rfl⟩, by
    intro u v; change (cycleGraph 6)ᶜ.Adj (prismPermFun u) (prismPermFun v) ↔ prismGraph.Adj u v
    rw [prismGraph_adj_iff, prismAdjBool_def]; revert u v; decide⟩
/-- Vertex evaluation formula for `prismGraphIsoComplCycleSix`. -/
theorem prismGraphIsoComplCycleSix_def (u : Fin 6) : prismGraphIsoComplCycleSix u =
    match u with | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 5 := by fin_cases u <;> rfl
/-- The $6$-vertex $3$-prism graph `prismGraph` has phylogenetic rank `3`. -/
theorem phylogeneticRank_prismGraph_eq_three :
    phylogeneticRank prismGraph prismGraph_connected = 3 := by
  rw [phylogeneticRank_eq_of_iso prismGraph_connected (connected_compl_cycleGraph (by decide))
    prismGraphIsoComplCycleSix, phylogeneticRank_compl_cycleGraph (by decide) (by decide)]
/-- `prismTreeEmbedding` attains the global phylogenetic rank (`AttainsRank`). -/
theorem prismTreeEmbedding_attainsRank : prismTreeEmbedding.AttainsRank :=
  prismTreeEmbedding.attainsRank_iff.mpr phylogeneticRank_prismGraph_eq_three.symm

/-! ### 3. $K_n$ Minus a Perfect Matching -/
private lemma compl_degree_one_mate {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hM : ∀ v : V, (Gᶜ.neighborFinset v).card = 1) : ∃ (σ : V → V) (p : V →
    Prop) (_ : DecidablePred p), Function.Involutive σ ∧ (∀ v, σ v ≠ v) ∧ (∀ u v : V, G.Adj u v ↔ u
    ≠ v ∧ v ≠ σ u) ∧ (∀ v, p (σ v) ↔ ¬ p v) ∧ 2 * Fintype.card {v : V // p v} = Fintype.card V := by
  have hex : ∀ v : V, ∃! w : V, Gᶜ.Adj v w := fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hM v)
    exact ⟨w, (Gᶜ.mem_neighborFinset v w).mp (hw ▸ Finset.mem_singleton_self w), fun u hu ↦
      Finset.mem_singleton.mp (hw ▸ (Gᶜ.mem_neighborFinset v u).mpr hu)⟩
  choose σ hσ using hex
  have hinv : Function.Involutive σ := fun v ↦ ((hσ (σ v)).2 v (hσ v).1.symm).symm
  have hne : ∀ v, σ v ≠ v := fun v h ↦ Gᶜ.loopless.irrefl v (by simpa [h] using (hσ v).1)
  let p : V → Prop := fun v ↦ Fintype.equivFin V v < Fintype.equivFin V (σ v)
  have hp : ∀ v, p (σ v) ↔ ¬ p v := fun v ↦ by
    dsimp [p]; rw [hinv v]; have h := (Fintype.equivFin V).injective.ne (hne v)
    exact ⟨lt_asymm, fun hnot ↦ lt_of_le_of_ne (le_of_not_gt hnot) h⟩
  exact ⟨σ, p, inferInstance, hinv, hne, fun u v ↦ ⟨fun h ↦ ⟨G.ne_of_adj h, fun hv ↦ ((G.compl_adj u
    (σ u)).mp (hσ u).1).2 (hv ▸ h)⟩, fun ⟨h1, hv⟩ ↦ by_contra fun hn ↦ hv ((hσ u).2 v ((G.compl_adj
    u v).mpr ⟨h1, hn⟩))⟩, hp, card_of_involution σ hinv p hp⟩
private lemma exists_common_adj_mate {V : Type*} [Fintype V] {G : SimpleGraph V} (h4
    : 4 ≤ Fintype.card V) {σ : V → V} (hσ_inv : Function.Involutive σ) (hadj_iff : ∀ u v : V, G.Adj
    u v ↔ u ≠ v ∧ v ≠ σ u) (u : V) : ∃ z : V, G.Adj u z ∧ G.Adj z (σ u) := by
  classical
  have hle : ({u, σ u} : Finset V).card ≤ 2 := (Finset.card_insert_le u {σ u}).trans_eq (by simp)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [Finset.card_univ]; omega : ({u, σ u} : Finset V).card < Finset.univ.card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, (hadj_iff u z).mpr ⟨Ne.symm hz.1, hz.2⟩,
    ((hadj_iff (σ u) z).mpr ⟨Ne.symm hz.2, by rw [hσ_inv]; exact hz.1⟩).symm⟩
/-- If `∀ v, (Gᶜ.neighborFinset v).card = 1`, then `Fintype.card V` is even. -/
theorem even_card_of_compl_degree_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hM : ∀ v : V, (Gᶜ.neighborFinset v).card = 1) : Even (Fintype.card V) :=
  let ⟨_, _, _, _, _, _, _, hc⟩ := compl_degree_one_mate hM; even_iff_two_dvd.mpr ⟨_, hc.symm⟩
/-- Any graph `G : SimpleGraph V` with `4 ≤ Fintype.card V` and `1`-regular `Gᶜ` is connected. -/
theorem connected_of_compl_degree_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h4 : 4 ≤ Fintype.card V) (hM : ∀ v : V, (Gᶜ.neighborFinset v).card = 1) :
    G.Connected where
  nonempty := Fintype.card_pos_iff.mp (by omega)
  preconnected u v := if huv : u = v then huv ▸ ⟨.nil⟩
    else if hadj : G.Adj u v then ⟨.cons hadj .nil⟩ else by
      obtain ⟨σ, _, _, hσ_inv, _, ha, _, _⟩ := compl_degree_one_mate hM
      obtain rfl : v = σ u := by_contra fun h ↦ hadj ((ha u v).mpr ⟨huv, h⟩)
      let ⟨_, h1, h2⟩ := exists_common_adj_mate h4 hσ_inv ha u; exact ⟨.cons h1 (.cons h2 .nil)⟩
/-- Any graph `G : SimpleGraph V` on `4 ≤ Fintype.card V` vertices with `1`-regular `Gᶜ` has
phylogenetic rank `Fintype.card V / 2`. -/
theorem phylogeneticRank_of_compl_degree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : 4 ≤ Fintype.card V)
    (hM : ∀ v : V, (Gᶜ.neighborFinset v).card = 1) :
    phylogeneticRank G (connected_of_compl_degree_one h4 hM) = Fintype.card V / 2 := by
  let hconn := connected_of_compl_degree_one h4 hM
  obtain ⟨σ, p, _, hσ_inv, hσ_ne, hadj_iff, hp_flip, hcard⟩ := compl_degree_one_mate hM
  have hd : ∀ x y : V, G.dist x y = if x = y then 0 else if y = σ x then 2 else 1 := fun x y ↦ by
    split_ifs with h1 h2
    · subst h1; simp
    · subst h2; obtain ⟨z, hz1, hz2⟩ := exists_common_adj_mate h4 hσ_inv hadj_iff x
      have : G.dist x (σ x) ≤ 2 := dist_le (.cons hz1 (.cons hz2 .nil))
      have : G.dist x (σ x) ≠ 1 := fun h ↦ ((hadj_iff _ _).mp (dist_eq_one_iff_adj.mp h)).2 rfl
      have := mt hconn.dist_eq_zero_iff.mp (hσ_ne x).symm; omega
    · exact dist_eq_one_iff_adj.mpr ((hadj_iff x y).mpr ⟨h1, h2⟩)
  have hinv : ∀ x, σ (σ x) = x := hσ_inv; refine le_antisymm ?_ ?_
  · exact (rank_le_of_pathMaps hconn p fun u v _ hnu _ ↦ ⟨σ u, (hp_flip u).mpr hnu,
      Or.inr (by simp only [hd, hinv]; split_ifs <;> grind)⟩).trans_eq (by omega)
  · refine (by omega : Fintype.card V / 2 = Fintype.card {v : V // p v}) ▸
      le_rank_of_pair_lt hconn (fun a : {v : V // p v} ↦ (a.1, σ a.1)) (fun a ↦ (hσ_ne a.1).symm)
        fun a b hab ↦ by have := Subtype.coe_ne_coe.mpr hab; have := a.2; have := b.2
                         simp only [hd, hinv]; split_ifs <;> grind
/-- Canonical realization on `Fin n` of $K_n$ minus the matching $\{\{0, 1\}, \{2, 3\}, \dots\}$. -/
def completeMinusMatching (n : ℕ) : SimpleGraph (Fin n) := ⟨fun u v ↦ u.1 / 2 ≠ v.1 / 2, ⟨fun _ _ h
    ↦ h.symm⟩, ⟨fun _ h ↦ h rfl⟩⟩
/-- Adjacency characterization of `completeMinusMatching n`. -/
theorem completeMinusMatching_def (n : ℕ) (u v : Fin n) : (completeMinusMatching n).Adj u v ↔ u.1 /
    2 ≠ v.1 / 2 := Iff.rfl
/-- Decidable adjacency on `completeMinusMatching n`. -/
instance instDecidableRelCompleteMinusMatchingAdj (n : ℕ) : DecidableRel (completeMinusMatching
    n).Adj := fun u v ↦ inferInstanceAs (Decidable (u.1 / 2 ≠ v.1 / 2))
private lemma completeMinusMatching_compl_card {n : ℕ} (heven : Even n) (v : Fin n) :
    ((completeMinusMatching n)ᶜ.neighborFinset v).card = 1 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven; refine Finset.card_eq_one.mpr ⟨flipEven v, ?_⟩
  ext u; have := u.isLt; have := v.isLt; simp only [mem_neighborFinset, compl_adj, not_not,
    completeMinusMatching_def, Finset.mem_singleton, Fin.ext_iff, flipEven]; split_ifs <;> omega
/-- For even $n \ge 4$, `completeMinusMatching n` is connected. -/
theorem connected_completeMinusMatching {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (completeMinusMatching n).Connected := connected_of_compl_degree_one (by simpa using hn)
    (completeMinusMatching_compl_card heven)
/-- For even $n \ge 4$, `completeMinusMatching n` has phylogenetic rank $n / 2$. -/
theorem phylogeneticRank_completeMinusMatching {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    phylogeneticRank (completeMinusMatching n) (connected_completeMinusMatching heven hn) =
      n / 2 := by
  simpa using phylogeneticRank_of_compl_degree_one (G := completeMinusMatching n)
    (by simpa using hn) (completeMinusMatching_compl_card heven)

/-! ### 4. Hypercube Graphs $Q_k$ -/
/-- For every $k \ge 1$, `SimpleGraph.hypercubeGraph k` has phylogenetic rank $2^{k - 1}$. -/
theorem phylogeneticRank_hypercubeGraph {k : ℕ} (hk : 1 ≤ k) : phylogeneticRank (hypercubeGraph k)
    (connected_hypercubeGraph k) = 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let negVec : (Fin (m + 1) → Bool) → (Fin (m + 1) → Bool) := fun v i ↦ !v i
  let p : (Fin (m + 1) → Bool) → Prop := fun v ↦ v 0 = false
  have hcard : 2 * Fintype.card {v : Fin (m + 1) → Bool // p v} = 2 * 2 ^ m := by
    simpa [Fintype.card_pi, pow_succ'] using card_of_involution negVec
      (fun v ↦ funext fun i ↦ Bool.not_not (v i)) p
      (fun v ↦ by dsimp [p, negVec]; cases v 0 <;> simp)
  have hdist_neg : ∀ v : Fin (m + 1) → Bool, hammingDist v (negVec v) = m + 1 := fun v ↦ by
    rw [hammingDist, Finset.filter_eq_self.mpr fun i _ ↦ by dsimp [negVec]; cases v i <;> simp]
    simp
  rw [Nat.add_sub_cancel, show 2 ^ m = Fintype.card {v // p v} by omega]; refine le_antisymm ?_ ?_
  · refine rank_le_of_pathMaps (connected_hypercubeGraph _) p fun u v _ hnu hnv ↦ ?_
    have t {w : Fin (m + 1) → Bool} (hw : ¬ p w) : w 0 = true := by cases h : w 0 <;> simp_all [p]
    let x : Fin (m + 1) → Bool := Function.update u 0 false
    have hxu : hammingDist x u = 1 := hypercubeGraph_adj_iff_hammingDist_eq_one.mp
      (adj_hypercubeGraph_update u 0 (by simp [t hnu])).symm
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ x j ≠ v j) =
        insert 0 (Finset.univ.filter fun j : Fin (m + 1) ↦ u j ≠ v j) := by
      ext j; by_cases hj : j = 0 <;> simp [x, hj, t hnu, t hnv]
    have hxv : hammingDist x v = hammingDist u v + 1 := by
      rw [hammingDist, hfilt, Finset.card_insert_of_notMem (by simp [t hnu, t hnv]), ← hammingDist]
    refine ⟨x, by simp [p, x], Or.inl ?_⟩; simp only [dist_hypercubeGraph, hxu, hxv]; omega
  · let P : {v : Fin (m + 1) → Bool // p v} → _ × _ := fun a ↦ (a.1, negVec a.1)
    refine le_rank_of_pair_lt (connected_hypercubeGraph _) P
      (fun a h ↦ by have h0 := congrFun h 0; change a.1 0 = !(a.1 0) at h0; simp at h0)
      fun a b hab ↦ ?_
    simp only [dist_hypercubeGraph, P, hdist_neg]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hab)
    have hbnd : ∀ x y : Fin (m + 1) → Bool, ∀ i, x i = y i → hammingDist x y ≤ m :=
      fun x y i heq ↦ by
        simpa [hammingDist] using Finset.card_le_card (s := Finset.univ.filter fun q ↦ x q ≠ y q)
          (t := Finset.univ.erase i) fun q hq ↦ Finset.mem_erase.mpr
            ⟨fun h0 ↦ (Finset.mem_filter.mp hq).2 (h0 ▸ heq), Finset.mem_univ q⟩
    have hnot : ∀ u v : Bool, u ≠ v → u = !v := by decide
    have h11 := hbnd a.1 b.1 0 (a.2.trans b.2.symm)
    have h22 := hbnd (negVec a.1) (negVec b.1) 0 (congrArg Bool.not (a.2.trans b.2.symm))
    have h12 := hbnd a.1 (negVec b.1) j (hnot _ _ hj)
    have h21 := hbnd (negVec a.1) b.1 j (hnot _ _ hj.symm).symm; omega
/-- Half-vertex-count form of `phylogeneticRank_hypercubeGraph`. -/
theorem phylogeneticRank_hypercubeGraph_eq_card_div_two {k : ℕ} (hk : 1 ≤ k) : phylogeneticRank
    (hypercubeGraph k) (connected_hypercubeGraph k) = Fintype.card (Fin k → Bool) / 2 := by
  rw [phylogeneticRank_hypercubeGraph hk]
  cases k with | zero => omega | succ m => simp [Fintype.card_pi, pow_succ]
/-- For $k \ge 3$, the vertex count $2^k$ of $Q_k$ is even and at least $6$. -/
theorem even_and_six_le_card_hypercube {k : ℕ} (hk : 3 ≤ k) : Even (Fintype.card (Fin k → Bool)) ∧ 6
    ≤ Fintype.card (Fin k → Bool) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; exact ⟨even_iff_two_dvd.mpr ⟨4 * 2 ^ d, by ring⟩,
    by have := Nat.one_le_two_pow (n := d); linarith [show 2 ^ (d + 3) = 8 * 2 ^ d by ring]⟩
/-- Boundary case $k = 0$: the $1$-vertex hypercube $Q_0$ has phylogenetic rank $0$. -/
@[simp] theorem phylogeneticRank_hypercubeGraph_zero : phylogeneticRank (hypercubeGraph 0)
    (connected_hypercubeGraph 0) = 0 := (phylogeneticRank_eq_zero_iff _ _).mpr inferInstance

/-! ### 5. $K_n$ Minus Two Vertex-Disjoint Even Cycles of Length at Least $6$ -/
private def yPar : Fin 4 → Fin 5 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2
private def yW : Fin 4 → ℕ | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 1
private lemma yPar_le (e : Fin 4) : (yPar e).1 ≤ e.1 := by fin_cases e <;> decide
private lemma yW_pos (e : Fin 4) : 0 < yW e := by fin_cases e <;> decide
/-- The $5$-vertex, $4$-edge Y-shaped finite metric tree with edge lengths `1, 1/2, 1/2, 1/2`. -/
noncomputable def yBranchTree : FinMetricTree := halfFinTree yPar yPar_le yW yW_pos
/-- Vertex and edge counts of `yBranchTree`. -/
theorem yBranchTree_def : yBranchTree.numVerts = 5 ∧ yBranchTree.numEdges = 4 := ⟨rfl, rfl⟩
private lemma yBranchTree_dist (u v : Fin 5) : dist (.vertex u : yBranchTree.Point) (.vertex v) =
    (treeHDist yPar yW u v : ℝ) / 2 := halfTreeGraph_dist_eq yPar yPar_le yW yW_pos (by decide) u v
private lemma exists_common_compl_sum {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {x y : Fin k₁ ⊕ Fin
    k₂} (hs : (cycleGraph k₁ ⊕g cycleGraph k₂).Adj x y) : ∃ z, (cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.Adj
    x z ∧ (cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.Adj z y := by
  have hc : ∀ (a : Fin k₁) (b : Fin k₂), (cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.Adj (.inl a) (.inr b) :=
    fun a b ↦ ((cycleGraph k₁ ⊕g cycleGraph k₂).compl_adj _ _).mpr ⟨Sum.inl_ne_inr,
    not_adj_sum_inl_inr a b⟩
  rcases x with a | b <;> rcases y with a' | b'
  · exact ⟨.inr ⟨0, hk₂⟩, hc a ⟨0, hk₂⟩, (hc a' ⟨0, hk₂⟩).symm⟩
  · exact absurd hs (not_adj_sum_inl_inr a b')
  · exact absurd hs.symm (not_adj_sum_inl_inr a' b)
  · exact ⟨.inl ⟨0, hk₁⟩, (hc ⟨0, hk₁⟩ b).symm, hc ⟨0, hk₁⟩ b'⟩
/-- For $k_1, k_2 \ge 1$, `(cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ` is connected. -/
theorem connected_compl_cycleGraph_sum {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) : (cycleGraph k₁ ⊕g
    cycleGraph k₂)ᶜ.Connected := have : Nonempty (Fin k₁ ⊕ Fin k₂) := ⟨.inl ⟨0, hk₁⟩⟩
    compl_connected_of_two_hop (exists_common_compl_sum hk₁ hk₂)
/-- Shortest-walk distance in `(SimpleGraph.cycleGraph k₁ ⊕g SimpleGraph.cycleGraph k₂)ᶜ`. -/
theorem dist_compl_cycleGraph_sum {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : Fin k₁ ⊕ Fin k₂)
    : (cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.dist x y =
      if x = y then 0 else if (cycleGraph k₁ ⊕g cycleGraph k₂).Adj x y then 2 else 1 :=
  have : Nonempty (Fin k₁ ⊕ Fin k₂) := ⟨.inl ⟨0, hk₁⟩⟩
  compl_dist_of_two_hop (exists_common_compl_sum hk₁ hk₂) x y
private abbrev sumCyclePred {k₁ k₂ : ℕ} := Sum.map (@cyclePred k₁) (@cyclePred k₂)
private abbrev sumCycleSucc {k₁ k₂ : ℕ} := Sum.map (@cycleSucc k₁) (@cycleSucc k₂)
private def yAugMap {k₁ k₂ : ℕ} (i x : Fin k₁ ⊕ Fin k₂) : Fin 5 :=
  if x = i then 0 else if x = sumCyclePred i then 3 else if x = sumCycleSucc i then 4 else 1
private lemma sum_cycle_adj_iff {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hk₂ : 3 ≤ k₂) (i x : Fin k₁ ⊕ Fin k₂) :
    (cycleGraph k₁ ⊕g cycleGraph k₂).Adj i x ↔ x = sumCyclePred i ∨ x = sumCycleSucc i := by
  rcases i with a | b <;> rcases x with a' | b' <;> simp [sumCyclePred, sumCycleSucc,
    cycle_adj_pred_succ, hk₁, hk₂]
private lemma yAugMap_props {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hk₂ : 3 ≤ k₂) (i : Fin k₁ ⊕ Fin k₂) : (∀ x,
    dist (.vertex (yAugMap i i) : yBranchTree.Point) (.vertex (yAugMap i x)) = ((cycleGraph k₁ ⊕g
    cycleGraph k₂)ᶜ.dist i x : ℝ)) ∧ ∀ x y, dist (.vertex (yAugMap i x) : yBranchTree.Point)
    (.vertex (yAugMap i y)) ≤ ((cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.dist x y : ℝ) := by
  have ⟨h1, h2⟩ : 1 ≤ k₁ ∧ 1 ≤ k₂ := ⟨by omega, by omega⟩
  have hbase : ∀ x, dist (.vertex (yAugMap i i) : yBranchTree.Point) (.vertex (yAugMap i x)) =
      ((cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.dist i x : ℝ) := fun x ↦ by
    have ⟨d0, d1, d3, d4⟩ : treeHDist yPar yW 0 0 = 0 ∧ treeHDist yPar yW 0 1 = 2 ∧
        treeHDist yPar yW 0 3 = 4 ∧ treeHDist yPar yW 0 4 = 4 := by decide
    rw [yBranchTree_dist, dist_compl_cycleGraph_sum h1 h2 i x]
    simp only [sum_cycle_adj_iff hk₁ hk₂ i x, yAugMap, eq_comm (a := i) (b := x), ↓reduceIte]
    split_ifs <;> first | tauto | norm_num [d0, d1, d3, d4]
  refine ⟨hbase, fun x y ↦ ?_⟩; if hxy : x = y then subst hxy; simp
  else if hxi : x = i then subst hxi; exact (hbase y).le
  else if hyi : y = i then
    subst hyi; rw [_root_.dist_comm, SimpleGraph.dist_comm]; exact (hbase x).le
  else
    have ht : ∀ p q : Fin 5, p ≠ 0 → q ≠ 0 → treeHDist yPar yW p q ≤ 2 := by decide
    have h0 : ∀ z, z ≠ i → yAugMap i z ≠ 0 := fun z hz ↦ by
      dsimp [yAugMap]; rw [ite_eq_right hz]; split_ifs <;> decide
    have hd : (treeHDist yPar yW (yAugMap i x) (yAugMap i y) : ℝ) ≤ 2 := mod_cast ht _ _ (h0 x hxi)
      (h0 y hyi)
    have hg : (1 : ℝ) ≤ ((cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ.dist x y : ℝ) := by
      rw [dist_compl_cycleGraph_sum h1 h2 x y, ite_eq_right hxy]; split_ifs <;> norm_num
    rw [yBranchTree_dist]; linarith
/-- Explicit `(k₁ + k₂) / 2`-factor Y-tree embedding of `(SimpleGraph.cycleGraph k₁ ⊕g
SimpleGraph.cycleGraph k₂)ᶜ` for even $k_1, k_2 \ge 4$. -/
noncomputable def complCycleGraphSumTreeEmbedding {k₁ k₂ : ℕ} (he₁ : Even k₁) (he₂ : Even k₂)
    (hk₁ : 4 ≤ k₁) (hk₂ : 4 ≤ k₂) : TreeEmbedding (cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ
      (connected_compl_cycleGraph_sum (Nat.one_le_of_lt hk₁) (Nat.one_le_of_lt hk₂))
      ((k₁ + k₂) / 2) := by
  classical
  have ⟨h1, h2, h3₁, h3₂⟩ : 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 3 ≤ k₁ ∧ 3 ≤ k₂ :=
    ⟨Nat.one_le_of_lt hk₁, Nat.one_le_of_lt hk₂, by omega, by omega⟩
  let isEv : Fin k₁ ⊕ Fin k₂ → Prop := Sum.elim (fun a ↦ a.1 % 2 = 0) (fun b ↦ b.1 % 2 = 0)
  have hcard : Fintype.card {z : Fin k₁ ⊕ Fin k₂ // isEv z} = (k₁ + k₂) / 2 := by
    obtain ⟨m₁, rfl⟩ := even_iff_two_dvd.mp he₁; obtain ⟨m₂, rfl⟩ := even_iff_two_dvd.mp he₂
    have hc := card_of_involution (Sum.map (@flipEven m₁) (@flipEven m₂))
      (fun z ↦ by rcases z with a | b <;> simp [flipEven_involutive _])
      isEv (fun z ↦ by rcases z with a | b <;> exact flipEven_mod_two _)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc; omega
  let e : Fin ((k₁ + k₂) / 2) ≃ {z // isEv z} := (Fintype.equivFinOfCardEq hcard).symm
  refine TreeEmbedding.ofCoordMaps _ (connected_compl_cycleGraph_sum h1 h2) _ (fun _ ↦ yBranchTree)
    (fun idx u ↦ .vertex (yAugMap (e idx).1 u)) (fun idx u v ↦ (yAugMap_props h3₁ h3₂ (e idx).1).2 u
    v) fun u v huv ↦ ?_
  if hue : isEv u then
    exact ⟨e.symm ⟨u, hue⟩, by rw [e.apply_symm_apply, (yAugMap_props h3₁ h3₂ u).1]⟩
  else if hve : isEv v then
    exact ⟨e.symm ⟨v, hve⟩, by rw [e.apply_symm_apply, _root_.dist_comm, (yAugMap_props h3₁ h3₂
      v).1, SimpleGraph.dist_comm]⟩
  else
    obtain ⟨m₁, rfl⟩ := even_iff_two_dvd.mp he₁; obtain ⟨m₂, rfl⟩ := even_iff_two_dvd.mp he₂
    let z₀ := sumCyclePred u
    have ⟨hz0e, huse, hsz, hup⟩ :
        isEv z₀ ∧ isEv (sumCycleSucc u) ∧ sumCycleSucc z₀ = u ∧ u ≠ sumCyclePred z₀ := by
      rcases u with a | b <;> (have := ‹Fin _›.isLt; simp only [z₀, isEv, sumCyclePred,
        sumCycleSucc, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq, Fin.ext_iff, cyclePred, cycleSucc] at hue ⊢; split_ifs <;> grind)
    have hduv : (cycleGraph (2 * m₁) ⊕g cycleGraph (2 * m₂))ᶜ.dist u v = 1 := by
      rw [dist_compl_cycleGraph_sum h1 h2 u v, ite_eq_right huv, ite_eq_right
        (by rw [sum_cycle_adj_iff h3₁ h3₂]; rintro (rfl | rfl); exacts [hve hz0e, hve huse])]
    have ⟨d41, d43⟩ : treeHDist yPar yW 4 1 = 2 ∧ treeHDist yPar yW 4 3 = 2 := by decide
    have ⟨hu0, hv0, hvs⟩ : u ≠ z₀ ∧ v ≠ z₀ ∧ v ≠ sumCycleSucc z₀ :=
      ⟨fun h ↦ hue (h ▸ hz0e), fun h ↦ hve (h ▸ hz0e), hsz ▸ huv.symm⟩
    refine ⟨e.symm ⟨z₀, hz0e⟩, ?_⟩
    rw [e.apply_symm_apply, hduv, Nat.cast_one, yBranchTree_dist]; simp only [yAugMap]
    split_ifs <;> first | contradiction | exact absurd hsz.symm ‹_› | norm_num [d41, d43]
/-- Coordinate trees of `complCycleGraphSumTreeEmbedding`. -/
theorem complCycleGraphSumTreeEmbedding_def {k₁ k₂ : ℕ} (he₁ : Even k₁) (he₂ : Even k₂) (hk₁ : 4 ≤
    k₁) (hk₂ : 4 ≤ k₂) (idx : Fin ((k₁ + k₂) / 2)) :
    (complCycleGraphSumTreeEmbedding he₁ he₂ hk₁ hk₂).tree idx = yBranchTree := by rfl
/-- For even $k_1, k_2 \ge 6$, `(SimpleGraph.cycleGraph k₁ ⊕g SimpleGraph.cycleGraph k₂)ᶜ` has
phylogenetic rank $(k_1 + k_2) / 2$. -/
theorem phylogeneticRank_compl_cycleGraph_sum {k₁ k₂ : ℕ} (he₁ : Even k₁) (he₂ : Even k₂)
    (hk₁ : 6 ≤ k₁) (hk₂ : 6 ≤ k₂) : phylogeneticRank (cycleGraph k₁ ⊕g cycleGraph k₂)ᶜ
      (connected_compl_cycleGraph_sum (Nat.one_le_of_lt hk₁) (Nat.one_le_of_lt hk₂)) =
      (k₁ + k₂) / 2 := by
  have ⟨h1, h2⟩ : 1 ≤ k₁ ∧ 1 ≤ k₂ := ⟨Nat.one_le_of_lt hk₁, Nat.one_le_of_lt hk₂⟩
  refine le_antisymm (phylogeneticRank_le_of_nonempty ⟨complCycleGraphSumTreeEmbedding he₁ he₂
    (by omega) (by omega)⟩) ?_
  obtain ⟨m₁, rfl⟩ := even_iff_two_dvd.mp he₁; obtain ⟨m₂, rfl⟩ := even_iff_two_dvd.mp he₂
  let P : Fin m₁ ⊕ Fin m₂ → (Fin (2 * m₁) ⊕ Fin (2 * m₂)) × (Fin (2 * m₁) ⊕ Fin (2 * m₂))
    | .inl a => (.inl (pairLo a), .inl (pairHi a)) | .inr b => (.inr (pairLo b), .inr (pairHi b))
  have hc1 : ∀ x y, (cycleGraph (2 * m₁) ⊕g cycleGraph (2 * m₂))ᶜ.dist (.inl x) (.inr y) = 1 :=
    fun x y ↦ by rw [dist_compl_cycleGraph_sum h1 h2]; simp
  have hc2 : ∀ x y, (cycleGraph (2 * m₁) ⊕g cycleGraph (2 * m₂))ᶜ.dist (.inr x) (.inl y) = 1 :=
    fun x y ↦ by rw [SimpleGraph.dist_comm, hc1]
  have hpair : ∀ s, (cycleGraph (2 * m₁) ⊕g cycleGraph (2 * m₂))ᶜ.dist (P s).1 (P s).2 = 2
    | .inl a => by have := a.isLt; simp [P, dist_compl_cycleGraph_sum h1 h2, Fin.ext_iff,
        cycle_adj_val (by omega : 3 ≤ 2 * m₁), pairLo, pairHi]
    | .inr b => by have := b.isLt; simp [P, dist_compl_cycleGraph_sum h1 h2, Fin.ext_iff,
        cycle_adj_val (by omega : 3 ≤ 2 * m₂), pairLo, pairHi]
  simpa [Fintype.card_sum, show (2 * m₁ + 2 * m₂) / 2 = m₁ + m₂ by omega] using le_rank_of_pair_lt
    (connected_compl_cycleGraph_sum h1 h2) P
      (fun s h ↦ by have := hpair s; rw [h, SimpleGraph.dist_self] at this; omega) fun s t hst ↦ by
        rcases s with a | b <;> rcases t with a' | b'
        · exact compl_cycle_four_pt (by omega) Sum.inl (fun x y ↦ by
            simp [dist_compl_cycleGraph_sum h1 h2]) (fun h ↦ hst (congrArg Sum.inl h))
        · rw [hpair (.inl a), hpair (.inr b')]; dsimp [P]; rw [hc1, hc1, hc1, hc1]; omega
        · rw [hpair (.inr b), hpair (.inl a')]; dsimp [P]; rw [hc2, hc2, hc2, hc2]; omega
        · exact compl_cycle_four_pt (by omega) Sum.inr (fun x y ↦ by
            simp [dist_compl_cycleGraph_sum h1 h2]) (fun h ↦ hst (congrArg Sum.inr h))
/-- Isomorphism-transported form of `phylogeneticRank_compl_cycleGraph_sum`. -/
theorem phylogeneticRank_of_iso_compl_cycleGraph_sum {V : Type*} [Finite V] {G : SimpleGraph V} {k₁
    k₂ : ℕ} (he₁ : Even k₁) (he₂ : Even k₂) (hk₁ : 6 ≤ k₁) (hk₂ : 6 ≤ k₂) (e : G ≃g (cycleGraph k₁
    ⊕g cycleGraph k₂)ᶜ) : ∃ hG : G.Connected, phylogeneticRank G hG = Nat.card V / 2 :=
  let hsum := connected_compl_cycleGraph_sum (Nat.one_le_of_lt hk₁) (Nat.one_le_of_lt hk₂)
  ⟨e.symm.connected_iff.mp hsum, by rw [phylogeneticRank_eq_of_iso _ hsum e,
    phylogeneticRank_compl_cycleGraph_sum he₁ he₂ hk₁ hk₂, Nat.card_congr e.toEquiv, Nat.card_sum,
    Nat.card_fin, Nat.card_fin]⟩

/-! ### 6. Johnson Graphs $J_{2k, k}$ -/
private lemma sub_card_inter_le_walk_length {V : Type*} [DecidableEq V] {r : ℕ} {u v : {s : Finset V
    // s.card = r}} (p : (johnsonGraph V r).Walk u v) : r - (u.1 ∩ v.1).card ≤ p.length := by
  induction p with
  | nil => rename_i a; rw [Finset.inter_self, a.2, Nat.sub_self]; simp
  | @cons a b c hadj _ ih =>
    have hadj' : (a.1 ∩ b.1).card + 1 = r := hadj
    have hs := Finset.card_sdiff_add_card_inter b.1 a.1; rw [b.2, Finset.inter_comm] at hs
    have hsub : b.1 ∩ c.1 ⊆ (a.1 ∩ c.1) ∪ (b.1 \ a.1) := fun x hx ↦ by
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have hle_i := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle_b := (Finset.card_le_card (Finset.inter_subset_left : b.1 ∩ c.1 ⊆ b.1)).trans_eq b.2
    simp only [Walk.length_cons]; omega
private def johnsonSwap {V : Type*} [DecidableEq V] {r : ℕ} (u : {s : Finset V // s.card = r}) {a b
    : V} (hau : a ∈ u.1) (hbnu : b ∉ u.1) : {s : Finset V // s.card = r} :=
  ⟨insert b (u.1.erase a), by have := Finset.card_pos.mpr ⟨a, hau⟩; rw [Finset.card_insert_of_notMem
    (fun h ↦ hbnu (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hau, u.2]; omega⟩
private lemma johnsonSwap_adj {V : Type*} [DecidableEq V] {r : ℕ} (u : {s : Finset V // s.card = r})
    {a b : V} (hau : a ∈ u.1) (hbnu : b ∉ u.1) : (johnsonGraph V r).Adj u (johnsonSwap u hau hbnu)
    := by
  have hi : u.1 ∩ (johnsonSwap u hau hbnu).1 = u.1.erase a := by
    ext x; simp only [johnsonSwap, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]; grind
  have := Finset.card_pos.mpr ⟨a, hau⟩
  rw [johnsonGraph_adj, hi, Finset.card_erase_of_mem hau, u.2]; omega
private lemma exists_walk_johnson_of_sub_eq {V : Type*} [DecidableEq V] {r : ℕ} : ∀ (d : ℕ) (u v :
    {s : Finset V // s.card = r}), r - (u.1 ∩ v.1).card = d → ∃ p : (johnsonGraph V r).Walk u v,
    p.length = d
  | 0, u, v, hd => by
    have hle := (Finset.card_le_card (Finset.inter_subset_left : u.1 ∩ v.1 ⊆ u.1)).trans_eq u.2
    have hu := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : u.1 ∩ v.1 ⊆ u.1)
      (by rw [u.2]; omega)
    have hv := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : u.1 ∩ v.1 ⊆ v.1)
      (by rw [v.2]; omega)
    exact Subtype.ext (hu.symm.trans hv) ▸ ⟨.nil, rfl⟩
  | d + 1, u, v, hd => by
    have hs1 := Finset.card_sdiff_add_card_inter u.1 v.1; rw [u.2] at hs1
    have hs2 := Finset.card_sdiff_add_card_inter v.1 u.1; rw [v.2, Finset.inter_comm] at hs2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (u.1 \ v.1).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (v.1 \ u.1).card)
    rcases Finset.mem_sdiff.mp ha, Finset.mem_sdiff.mp hb with ⟨⟨hau, _⟩, ⟨_, hbnu⟩⟩
    let u' := johnsonSwap u hau hbnu
    have hiv : u'.1 ∩ v.1 = insert b (u.1 ∩ v.1) := by ext x; simp [u', johnsonSwap]; grind
    obtain ⟨q, hq⟩ := exists_walk_johnson_of_sub_eq d u' v
      (by rw [hiv, Finset.card_insert_of_notMem (fun h ↦ hbnu (Finset.mem_inter.mp h).1)]; omega)
    exact ⟨.cons (johnsonSwap_adj u hau hbnu) q, by simp [hq]⟩
/-- Every Johnson graph `SimpleGraph.johnsonGraph V r` is walk-preconnected. -/
theorem preconnected_johnsonGraph {V : Type*} [DecidableEq V] (r : ℕ) :
    (johnsonGraph V r).Preconnected := fun u v ↦
  let ⟨p, _⟩ := exists_walk_johnson_of_sub_eq (r - (u.1 ∩ v.1).card) u v rfl; ⟨p⟩
/-- Whenever `r ≤ Fintype.card V`, `SimpleGraph.johnsonGraph V r` is connected. -/
theorem connected_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : r ≤
    Fintype.card V) : (johnsonGraph V r).Connected where
  nonempty := let ⟨s, _, hs⟩ := Finset.univ.exists_subset_card_eq (by simpa using hr); ⟨⟨s, hs⟩⟩
  preconnected := preconnected_johnsonGraph r
/-- Canonical connectedness of the balanced Johnson graph $J_{2k, k}$ on `Fin (2 * k)`. -/
theorem connected_johnsonGraph_two_mul (k : ℕ) : (johnsonGraph (Fin (2 * k)) k).Connected :=
  connected_johnsonGraph (by simp; omega)
/-- Exact shortest-walk distance formula on `SimpleGraph.johnsonGraph V r`. -/
theorem dist_johnsonGraph {V : Type*} [DecidableEq V] {r : ℕ} (u v : {s : Finset V // s.card = r}) :
    (johnsonGraph V r).dist u v = r - (u.1 ∩ v.1).card := by
  obtain ⟨p, hp⟩ := exists_walk_johnson_of_sub_eq (r - (u.1 ∩ v.1).card) u v rfl
  let hConn : (johnsonGraph V r).Connected :=
    { nonempty := ⟨u⟩, preconnected := preconnected_johnsonGraph r }
  exact le_antisymm ((dist_le p).trans_eq hp) (by
    simpa [hConn.geodesicWalk_length] using
      sub_card_inter_le_walk_length (hConn.geodesicWalk u v))
private def johnsonCompl {k : ℕ} (v : {s : Finset (Fin (2 * k)) // s.card = k}) : {s : Finset (Fin
    (2 * k)) // s.card = k} :=
  ⟨v.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, v.2]; omega⟩
private lemma two_mul_card_mem_zero_johnson {k : ℕ} (hk : 1 ≤ k) : 2 * Fintype.card {v : {s : Finset
    (Fin (2 * k)) // s.card = k} // (⟨0, by omega⟩ : Fin (2 * k)) ∈ v.1} = (2 * k).choose k := by
  have hc := card_of_involution johnsonCompl (fun v ↦ Subtype.ext (compl_compl v.1))
    (fun v ↦ (⟨0, by omega⟩ : Fin (2 * k)) ∈ v.1) (fun _ ↦ Finset.mem_compl)
  rwa [card_finset_card_eq, Fintype.card_fin] at hc
/-- For $k \ge 2$, $\binom{2k}{k}$ is even and at least $6$. -/
theorem even_and_six_le_centralBinom {k : ℕ} (hk : 2 ≤ k) : Even ((2 * k).choose k) ∧ 6 ≤ (2 *
    k).choose k := by
  refine ⟨even_iff_two_dvd.mpr ⟨_, (two_mul_card_mem_zero_johnson (by omega)).symm⟩, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩; clear hk
  induction d with | zero => decide | succ m ih =>
    have c1 := Nat.choose_succ_succ (2 * (m + 2) + 1) (m + 2)
    have c2 := Nat.choose_succ_succ (2 * (m + 2)) (m + 1)
    simp only [Nat.succ_eq_add_one, show m + 1 + 1 = m + 2 from rfl] at c1 c2
    rw [show 2 * (m + 1 + 2) = 2 * (m + 2) + 1 + 1 by omega,
      show m + 1 + 2 = m + 2 + 1 by omega]; omega
/-- For $k \ge 1$, `SimpleGraph.johnsonGraph (Fin (2 * k)) k` has rank `(2 * k).choose k / 2`. -/
theorem phylogeneticRank_johnsonGraph_two_mul {k : ℕ} (hk : 1 ≤ k) : phylogeneticRank (johnsonGraph
    (Fin (2 * k)) k) (connected_johnsonGraph_two_mul k) = (2 * k).choose k / 2 := by
  let z₀ : Fin (2 * k) := ⟨0, by omega⟩
  let p : {s : Finset (Fin (2 * k)) // s.card = k} → Prop := fun v ↦ z₀ ∈ v.1
  have hcard := two_mul_card_mem_zero_johnson hk; refine le_antisymm ?_ ?_
  · refine (rank_le_of_pathMaps (connected_johnsonGraph_two_mul k) p
      fun u v _ hnu hnv ↦ ?_).trans_eq (by dsimp [p, z₀]; omega)
    dsimp [p] at hnu hnv; have hs := Finset.card_union_add_card_inter u.1 v.1; rw [u.2, v.2] at hs
    have hunion_le : (u.1 ∪ v.1).card ≤ 2 * k - 1 := by
      simpa using Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, fun h ↦
        (Finset.mem_union.mp h).elim hnu hnv⟩)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (u.1 ∩ v.1).card)
    rcases Finset.mem_inter.mp hi with ⟨hiu, _⟩; let x := johnsonSwap u hiu hnu
    have hxv : x.1 ∩ v.1 = (u.1 ∩ v.1).erase i := by ext y; simp [x, johnsonSwap]; grind
    have hle_k := (Finset.card_le_card (Finset.inter_subset_left : u.1 ∩ v.1 ⊆ u.1)).trans_eq u.2
    refine ⟨x, Finset.mem_insert_self z₀ _, Or.inl ?_⟩
    rw [dist_eq_one_iff_adj.mpr (johnsonSwap_adj u hiu hnu).symm, dist_johnsonGraph u v,
      dist_johnsonGraph x v, hxv, Finset.card_erase_of_mem hi]; omega
  · let P : {v // p v} → _ × _ := fun a ↦ (a.1, johnsonCompl a.1)
    refine (by dsimp [p, z₀]; omega : (2 * k).choose k / 2 = Fintype.card {v // p v}) ▸
      le_rank_of_pair_lt (connected_johnsonGraph_two_mul k) P (fun a h ↦ (Finset.mem_compl.mp
        (by have hv := congrArg Subtype.val h; dsimp [P, johnsonCompl] at hv; exact hv ▸ a.2)) a.2)
        fun a b hab ↦ ?_
    simp only [dist_johnsonGraph, P, johnsonCompl]
    have hdisj : ∀ s : Finset (Fin (2 * k)), (s ∩ sᶜ).card = 0 := fun _ ↦ Finset.card_eq_zero.mpr
      (Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right)
    have hp11 : 1 ≤ (a.1.1 ∩ b.1.1).card := Finset.one_le_card.mpr ⟨z₀, Finset.mem_inter.mpr ⟨a.2,
      b.2⟩⟩
    have hp22 : 1 ≤ (a.1.1ᶜ ∩ b.1.1ᶜ).card := by
      have hs := Finset.card_union_add_card_inter a.1.1 b.1.1; rw [a.1.2, b.1.2] at hs
      rw [← Finset.compl_union, Finset.card_compl, Fintype.card_fin]; omega
    have hd : ∀ u v : {s : Finset (Fin (2 * k)) // s.card = k}, u ≠ v → 1 ≤ (u.1 ∩ v.1ᶜ).card :=
      fun u v huv ↦ by
        obtain ⟨x, hxu, hxv⟩ := Finset.not_subset.mp fun h ↦
          huv (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [u.2, v.2])))
        exact Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, Finset.mem_compl.mpr hxv⟩⟩
    have hp12 := hd a.1 b.1 (Subtype.coe_ne_coe.mpr hab)
    have hp21 : 1 ≤ (a.1.1ᶜ ∩ b.1.1).card := Finset.inter_comm b.1.1 a.1.1ᶜ ▸
      hd b.1 a.1 (Subtype.coe_ne_coe.mpr hab.symm); rw [hdisj a.1.1, hdisj b.1.1]; omega

/-! ### 7. Sharpness Example: $K_8$ Minus Two Vertex-Disjoint $4$-Cycles Has Rank $2$ -/
private def dcPar : Fin 6 → Fin 7 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
private lemma dcPar_le (e : Fin 6) : (dcPar e).1 ≤ e.1 := by fin_cases e <;> decide
/-- The $7$-vertex, $6$-edge double-cherry finite metric tree with all edge lengths `1 / 2`. -/
noncomputable def doubleCherryTree : FinMetricTree :=
  halfFinTree dcPar dcPar_le (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
/-- Vertex and edge counts of `doubleCherryTree`. -/
theorem doubleCherryTree_def : doubleCherryTree.numVerts = 7 ∧ doubleCherryTree.numEdges = 6 :=
  ⟨rfl, rfl⟩
private def k8Vert : Fin 2 → Fin 4 ⊕ Fin 4 → Fin 7
  | 0, .inl 0 | 1, .inr 0 => 3 | 0, .inl 1 | 1, .inr 1 => 5
  | 0, .inl 2 | 1, .inr 2 => 4 | 0, .inl 3 | 1, .inr 3 => 6 | _, _ => 0
private def k8DistNat (x y : Fin 4 ⊕ Fin 4) : ℕ :=
  if x = y then 0 else if (cycleGraph 4 ⊕g cycleGraph 4).Adj x y then 2 else 1
private lemma k8_dist_pair (i : Fin 2) (x y : Fin 4 ⊕ Fin 4) :
    dist (.vertex (k8Vert i x) : doubleCherryTree.Point) (.vertex (k8Vert i y)) =
      (treeHDist dcPar (fun _ ↦ 1) (k8Vert i x) (k8Vert i y) : ℝ) / 2 ∧
    ((cycleGraph 4 ⊕g cycleGraph 4)ᶜ.dist x y : ℝ) = k8DistNat x y :=
  ⟨halfTreeGraph_dist_eq dcPar dcPar_le (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (by decide) _ _,
    congrArg Nat.cast (dist_compl_cycleGraph_sum (by decide) (by decide) x y)⟩
/-- Explicit $2$-tree embedding of `(SimpleGraph.cycleGraph 4 ⊕g SimpleGraph.cycleGraph 4)ᶜ`. -/
noncomputable def complCycleFourSumTreeEmbedding : TreeEmbedding (cycleGraph 4 ⊕g cycleGraph 4)ᶜ
    (connected_compl_cycleGraph_sum (by decide) (by decide)) 2 :=
  TreeEmbedding.ofCoordMaps _ (connected_compl_cycleGraph_sum (by decide) (by decide)) 2
    (fun _ ↦ doubleCherryTree) (fun i x ↦ .vertex (k8Vert i x))
    (fun i x y ↦ by
      rw [(k8_dist_pair i x y).1, (k8_dist_pair i x y).2, div_le_iff₀ two_pos]
      exact_mod_cast (by revert i x y; decide :
        treeHDist dcPar (fun _ ↦ 1) (k8Vert i x) (k8Vert i y) ≤ k8DistNat x y * 2))
    fun x y hxy ↦ let ⟨i, hi⟩ := (by revert x y hxy; decide :
        ∃ i, k8DistNat x y * 2 ≤ treeHDist dcPar (fun _ ↦ 1) (k8Vert i x) (k8Vert i y))
      ⟨i, by rw [(k8_dist_pair i x y).1, (k8_dist_pair i x y).2, le_div_iff₀ two_pos]
             exact_mod_cast hi⟩
/-- Coordinate trees of `complCycleFourSumTreeEmbedding`. -/
theorem complCycleFourSumTreeEmbedding_def (i : Fin 2) :
    complCycleFourSumTreeEmbedding.tree i = doubleCherryTree := by rfl
/-- `(SimpleGraph.cycleGraph 4 ⊕g SimpleGraph.cycleGraph 4)ᶜ` ($K_8 \setminus 2 C_4$) has
phylogenetic rank `2`. -/
theorem phylogeneticRank_compl_cycleFour_sum : phylogeneticRank (cycleGraph 4 ⊕g cycleGraph 4)ᶜ
    (connected_compl_cycleGraph_sum (by decide) (by decide)) = 2 :=
  le_antisymm (phylogeneticRank_le_of_nonempty ⟨complCycleFourSumTreeEmbedding⟩) (by
    let P : Fin 2 → (Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)
      | 0 => (.inl 0, .inl 1) | 1 => (.inr 0, .inr 1)
    simpa using le_rank_of_pair_lt (connected_compl_cycleGraph_sum (by decide) (by decide)) P
      (fun i ↦ by fin_cases i <;> decide) fun i j hij ↦ by
        simp only [dist_compl_cycleGraph_sum (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)]
        revert i j hij; decide)
/-- `complCycleFourSumTreeEmbedding` attains the global phylogenetic rank. -/
theorem complCycleFourSumTreeEmbedding_attainsRank : complCycleFourSumTreeEmbedding.AttainsRank :=
  complCycleFourSumTreeEmbedding.attainsRank_iff.mpr phylogeneticRank_compl_cycleFour_sum.symm

end Papers.arxiv_2609_19372
