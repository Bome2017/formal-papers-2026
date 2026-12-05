module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10062.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# One-Dimensional Bichromatic Minimum Spanning Tree and 7-Spanner Upper Bound

This module formalizes the bichromatic minimum spanning tree (`IsMinBichromaticSpanningTree`),
its existence (`exists_minBichromaticSpanningTree`), and the 7-spanner upper bound
(`oneDim_mst_is_seven_spanner`) on the real line from "Bichromatic Geometric Spanners"
(`arXiv:2607.10062v2`, Section 5).

## Main declarations

* `Papers.arxiv_2607_10062.IsMinBichromaticSpanningTree`
* `Papers.arxiv_2607_10062.exists_minBichromaticSpanningTree`
* `Papers.arxiv_2607_10062.oneDim_mst_is_seven_spanner`

## Source correspondence

* Section 5 (`onedim.tex`): `prop:1D` (existence and 7-spanner upper bound for `minBST(S)`).
-/

public section

namespace Papers.arxiv_2607_10062

private theorem dist_eq_sub_of_le_mst {x y : ℝ} (h : x ≤ y) : dist x y = y - x := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem dist_eq_sub_of_ge_mst {x y : ℝ} (h : y ≤ x) : dist x y = x - y := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]

section BichromaticMSTDefAndExistence

/-- A subgraph `T` of `bipartitePointGraph R B` is a minimum bichromatic spanning tree if its
induced graph on `R ∪ B` is a tree and its total Euclidean edge weight is minimal among all such
spanning trees. -/
@[expose]
def IsMinBichromaticSpanningTree (R B : Finset ℝ) (T : SimpleGraph ℝ) : Prop :=
  T ≤ bipartitePointGraph R B ∧ (T.induce (R ∪ B : Set ℝ)).IsTree ∧
    ∀ T' : SimpleGraph ℝ, T' ≤ bipartitePointGraph R B →
      (T'.induce (R ∪ B : Set ℝ)).IsTree →
      ∀ [Fintype T.edgeSet] [Fintype T'.edgeSet],
        ∑ e ∈ T.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e ≤
          ∑ e ∈ T'.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e

theorem isMinBichromaticSpanningTree_def (R B : Finset ℝ) (T : SimpleGraph ℝ) :
    IsMinBichromaticSpanningTree R B T =
      (T ≤ bipartitePointGraph R B ∧ (T.induce (R ∪ B : Set ℝ)).IsTree ∧
        ∀ T' : SimpleGraph ℝ, T' ≤ bipartitePointGraph R B →
          (T'.induce (R ∪ B : Set ℝ)).IsTree →
          ∀ [Fintype T.edgeSet] [Fintype T'.edgeSet],
            ∑ e ∈ T.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e ≤
              ∑ e ∈ T'.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e) :=
  rfl

theorem isMinBichromaticSpanningTree_iff (R B : Finset ℝ) (T : SimpleGraph ℝ) :
    IsMinBichromaticSpanningTree R B T ↔
      T ≤ bipartitePointGraph R B ∧ (T.induce (R ∪ B : Set ℝ)).IsTree ∧
        ∀ T' : SimpleGraph ℝ, T' ≤ bipartitePointGraph R B →
          (T'.induce (R ∪ B : Set ℝ)).IsTree →
          ∀ [Fintype T.edgeSet] [Fintype T'.edgeSet],
            ∑ e ∈ T.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e ≤
              ∑ e ∈ T'.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e :=
  Iff.rfl

theorem IsMinBichromaticSpanningTree.weight_le {R B : Finset ℝ} {T T' : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree R B T) (hT' : T' ≤ bipartitePointGraph R B)
    (hTree' : (T'.induce (R ∪ B : Set ℝ)).IsTree)
    [Fintype T.edgeSet] [Fintype T'.edgeSet] :
    ∑ e ∈ T.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e ≤
      ∑ e ∈ T'.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ e :=
  hMST.2.2 T' hT' hTree'

private noncomputable instance instFintypeUnionSet (R B : Finset ℝ) :
    Fintype ↥(R ∪ B : Set ℝ) :=
  Set.Finite.fintype ((Finset.finite_toSet R).union (Finset.finite_toSet B))

@[instance_reducible]
private noncomputable def fintypeEdgeSetOfLe {R B : Finset ℝ} {G : SimpleGraph ℝ}
    (hG : G ≤ bipartitePointGraph R B) : Fintype G.edgeSet := by
  classical
  exact (Set.Finite.subset (bipartitePointGraph R B).edgeSet.toFinite
    (SimpleGraph.edgeSet_subset_edgeSet.mpr hG)).fintype

private theorem mem_union_of_bipartite_adj {R B : Finset ℝ} {u v : ℝ}
    (h : (bipartitePointGraph R B).Adj u v) :
    u ∈ (R ∪ B : Set ℝ) ∧ v ∈ (R ∪ B : Set ℝ) := by
  rw [bipartitePointGraph_adj] at h; rcases h.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨Set.mem_union_left _ hu, Set.mem_union_right _ hv⟩
  · exact ⟨Set.mem_union_right _ hu, Set.mem_union_left _ hv⟩

private theorem walk_mem_union {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hT : T ≤ bipartitePointGraph R B) {u v : ℝ} (hu : u ∈ (R ∪ B : Set ℝ))
    (p : T.Walk u v) : ∀ z ∈ p.support, z ∈ (R ∪ B : Set ℝ) := by
  induction p with
  | nil => intro z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
  | @cons a b c hadj q ih =>
    intro z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (mem_union_of_bipartite_adj (hT hadj)).2 z hz

private def liftWalk {S : Set ℝ} {T : SimpleGraph ℝ} :
    ∀ {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v),
      (∀ z ∈ p.support, z ∈ S) → (T.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, hv, .cons hadj q, hp =>
    have hb : _ ∈ S := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    SimpleGraph.Walk.cons (G := T.induce S) (show (T.induce S).Adj ⟨_, _⟩ ⟨_, hb⟩ from hadj)
      (liftWalk hb hv q fun z hz => hp z (List.mem_cons_of_mem _ hz))

private theorem liftWalk_support_map {S : Set ℝ} {T : SimpleGraph ℝ}
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v) (hS : ∀ z ∈ p.support, z ∈ S) :
    (liftWalk hu hv p hS).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [liftWalk, SimpleGraph.Walk.support_cons, List.map_cons]
    exact congrArg (_ :: ·) (ih _ hv (fun z hz => hS z (List.mem_cons_of_mem _ hz)))

private theorem liftWalk_edges_map {S : Set ℝ} {T : SimpleGraph ℝ}
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v) (hS : ∀ z ∈ p.support, z ∈ S) :
    (liftWalk hu hv p hS).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [liftWalk, SimpleGraph.Walk.edges_cons, List.map_cons, Sym2.map_mk]
    exact congrArg (_ :: ·) (ih _ hv (fun z hz => hS z (List.mem_cons_of_mem _ hz)))

private theorem liftWalk_isPath {S : Set ℝ} {T : SimpleGraph ℝ}
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v) (hp : p.IsPath)
    (hS : ∀ z ∈ p.support, z ∈ S) :
    (liftWalk hu hv p hS).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have hnodup : ((liftWalk hu hv p hS).support.map Subtype.val).Nodup := by
    rw [liftWalk_support_map]; exact hp.support_nodup
  exact hnodup.of_map Subtype.val

private theorem exists_path_in_tree {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hTree : (T.induce (R ∪ B : Set ℝ)).IsTree)
    {u v : ℝ} (hu : u ∈ (R ∪ B : Set ℝ)) (hv : v ∈ (R ∪ B : Set ℝ)) :
    ∃ p : T.Walk u v, p.IsPath := by
  obtain ⟨p⟩ := hTree.connected ⟨u, hu⟩ ⟨v, hv⟩; let q := p.toPath
  exact ⟨q.val.map (SimpleGraph.Embedding.induce (R ∪ B : Set ℝ) (G := T)).toHom,
    q.isPath.map (SimpleGraph.Embedding.induce (R ∪ B : Set ℝ) (G := T)).injective⟩

private theorem isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  have hne : Nonempty W := ⟨e hG.connected.nonempty.some⟩
  refine ⟨SimpleGraph.Connected.mk fun v w => ?_, hG.isAcyclic.comap e.symm.toHom e.symm.injective⟩
  obtain ⟨p⟩ := hG.connected (e.symm v) (e.symm w)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply v) (e.apply_symm_apply w)⟩

private theorem isMinBichromaticSpanningTree_comm {R B : Finset ℝ} {T : SimpleGraph ℝ} :
    IsMinBichromaticSpanningTree R B T ↔ IsMinBichromaticSpanningTree B R T := by
  have hbip : bipartitePointGraph R B = bipartitePointGraph B R := by
    ext u v; simp only [bipartitePointGraph_adj, or_comm]
  have hunion : (R ∪ B : Set ℝ) = (B ∪ R : Set ℝ) := Set.union_comm (R : Set ℝ) B
  rw [isMinBichromaticSpanningTree_def, isMinBichromaticSpanningTree_def, hbip, hunion]

private theorem comap_neg_bipartite_le {R B : Finset ℝ} {G : SimpleGraph ℝ}
    (hG : G ≤ bipartitePointGraph R B) :
    G.comap Neg.neg ≤ bipartitePointGraph (R.image Neg.neg) (B.image Neg.neg) := by
  intro u v huv; have huv' := (bipartitePointGraph_adj R B (-u) (-v)).mp (hG huv)
  rw [bipartitePointGraph_adj]; refine ⟨fun h => huv'.1 (neg_inj.mpr h), ?_⟩
  rcases huv'.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨Finset.mem_image.mpr ⟨-u, hu, neg_neg u⟩,
      Finset.mem_image.mpr ⟨-v, hv, neg_neg v⟩⟩
  · exact Or.inr ⟨Finset.mem_image.mpr ⟨-u, hu, neg_neg u⟩,
      Finset.mem_image.mpr ⟨-v, hv, neg_neg v⟩⟩

private theorem isTree_comap_neg {R B : Finset ℝ} {G : SimpleGraph ℝ}
    (hG : (G.induce (R ∪ B : Set ℝ)).IsTree) :
    ((G.comap Neg.neg).induce (R.image Neg.neg ∪ B.image Neg.neg : Set ℝ)).IsTree := by
  have hmem_iff : ∀ x : ℝ, x ∈ (R.image Neg.neg ∪ B.image Neg.neg : Set ℝ) ↔
      -x ∈ (R ∪ B : Set ℝ) := by
    intro x; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun h => h.elim (fun ⟨_, hy, e⟩ => Or.inl (by simpa [← e] using hy))
      (fun ⟨_, hy, e⟩ => Or.inr (by simpa [← e] using hy)),
      fun h => h.elim (fun hx => Or.inl ⟨-x, hx, neg_neg x⟩)
        (fun hx => Or.inr ⟨-x, hx, neg_neg x⟩)⟩
  let iso : (G.induce (R ∪ B : Set ℝ)) ≃g
      ((G.comap Neg.neg).induce (R.image Neg.neg ∪ B.image Neg.neg : Set ℝ)) :=
    { toFun := fun ⟨y, hy⟩ => ⟨-y, (hmem_iff (-y)).mpr (by simpa using hy)⟩
      invFun := fun ⟨x, hx⟩ => ⟨-x, (hmem_iff x).mp hx⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (neg_neg y)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (neg_neg x)
      map_rel_iff' := fun {y₁ y₂} => by simp [SimpleGraph.comap_adj] }
  exact isTree_of_iso iso hG

private theorem image_neg_neg_finset (X : Finset ℝ) :
    (X.image Neg.neg).image Neg.neg = X := by
  ext x; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, hyz⟩, hy⟩ => by rw [← hy, ← hyz, neg_neg]; exact hz,
    fun hx => ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩

private theorem isMinBichromaticSpanningTree_neg {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree R B T) :
    IsMinBichromaticSpanningTree (R.image Neg.neg) (B.image Neg.neg) (T.comap Neg.neg) := by
  classical
  have hsum_eq : ∀ (G : SimpleGraph ℝ) [Fintype G.edgeSet] [Fintype (G.comap Neg.neg).edgeSet],
      ∑ edge ∈ (G.comap Neg.neg).edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ edge =
        ∑ edge ∈ G.edgeFinset, Sym2.lift ⟨dist, dist_comm⟩ edge := by
    intro G _ _
    refine Finset.sum_nbij (Sym2.map Neg.neg) ?_ (Sym2.map.injective neg_injective).injOn ?_ ?_
    · intro edge hedge; rw [SimpleGraph.mem_edgeFinset] at hedge ⊢
      induction edge with | h u v => exact hedge
    · intro edge hedge; refine ⟨Sym2.map Neg.neg edge, ?_, by rw [Sym2.map_map]; simp⟩
      induction edge with
      | h u v =>
        rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedge
        simpa [SimpleGraph.comap_adj] using hedge
    · intro edge _; induction edge with
      | h u v => simp only [Sym2.map_mk, Sym2.lift_mk, Real.dist_eq]; rw [← abs_neg]; congr 1; ring
  refine ⟨comap_neg_bipartite_le hMST.1, isTree_comap_neg hMST.2.1,
    fun U' hU'le hU'tree hFT' hFU' => ?_⟩
  let U := U'.comap Neg.neg
  have hUle : U ≤ bipartitePointGraph R B := by
    have h1 := comap_neg_bipartite_le hU'le
    rwa [image_neg_neg_finset R, image_neg_neg_finset B] at h1
  have hUtree : (U.induce (R ∪ B : Set ℝ)).IsTree := by
    have h1 := isTree_comap_neg hU'tree
    rwa [image_neg_neg_finset R, image_neg_neg_finset B] at h1
  have hU'eq : U' = U.comap Neg.neg := by ext u v; simp [U]
  have hFT : Fintype T.edgeSet := fintypeEdgeSetOfLe hMST.1
  have hFU : Fintype U.edgeSet := fintypeEdgeSetOfLe hUle
  have h1 := @hsum_eq T hFT hFT'
  have h2 := @hsum_eq U hFU (by rw [← hU'eq]; exact hFU')
  have h3 := @IsMinBichromaticSpanningTree.weight_le R B T U hMST hUle hUtree hFT hFU
  have h4 : @SimpleGraph.edgeFinset ℝ U' hFU' =
      @SimpleGraph.edgeFinset ℝ (U.comap Neg.neg) (by rw [← hU'eq]; exact hFU') := by
    ext e; simp [SimpleGraph.mem_edgeFinset, hU'eq]
  rw [h1, h4, h2]; exact h3

/-- For any nonempty disjoint `R, B : Finset ℝ`, a minimum bichromatic spanning tree exists. -/
theorem exists_minBichromaticSpanningTree {R B : Finset ℝ}
    (hdisj : Disjoint R B) (hR : R.Nonempty) (hB : B.Nonempty) :
    ∃ T : SimpleGraph ℝ, IsMinBichromaticSpanningTree R B T := by
  classical
  obtain ⟨r₀, hr₀⟩ := hR; obtain ⟨b₀, hb₀⟩ := hB
  let T₀ : SimpleGraph ℝ :=
    { Adj := fun u v =>
        (u = r₀ ∧ v ∈ B) ∨ (v = r₀ ∧ u ∈ B) ∨ (u = b₀ ∧ v ∈ R) ∨ (v = b₀ ∧ u ∈ R)
      symm := ⟨fun _ _ h => by tauto⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩
        · exact Finset.disjoint_left.mp hdisj hr₀ hu
        · exact Finset.disjoint_left.mp hdisj hr₀ hu
        · exact Finset.disjoint_right.mp hdisj hb₀ hu
        · exact Finset.disjoint_right.mp hdisj hb₀ hu⟩ }
  have hT₀_le : T₀ ≤ bipartitePointGraph R B := by
    intro u v huv; rw [bipartitePointGraph_adj]
    rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · exact ⟨fun h => Finset.disjoint_left.mp hdisj hr₀ (h ▸ hv), Or.inl ⟨hr₀, hv⟩⟩
    · exact ⟨fun h => Finset.disjoint_left.mp hdisj hr₀ (h ▸ hu), Or.inr ⟨hu, hr₀⟩⟩
    · exact ⟨fun h => Finset.disjoint_right.mp hdisj hb₀ (h ▸ hv), Or.inr ⟨hb₀, hv⟩⟩
    · exact ⟨fun h => Finset.disjoint_right.mp hdisj hb₀ (h ▸ hu), Or.inl ⟨hu, hb₀⟩⟩
  have hT₀_conn : (T₀.induce (R ∪ B : Set ℝ)).Connected := by
    have hne : Nonempty ↥(R ∪ B : Set ℝ) := ⟨⟨r₀, Set.mem_union_left _ hr₀⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    have hreach : ∀ z ∈ (R ∪ B : Set ℝ), ∀ hz,
        (T₀.induce (R ∪ B : Set ℝ)).Reachable ⟨r₀, Set.mem_union_left _ hr₀⟩ ⟨z, hz⟩ := by
      intro z hz hz'; rcases hz with hzR | hzB
      · have e1 : (T₀.induce (R ∪ B : Set ℝ)).Adj
            ⟨r₀, Set.mem_union_left _ hr₀⟩ ⟨b₀, Set.mem_union_right _ hb₀⟩ := Or.inl ⟨rfl, hb₀⟩
        have e2 : (T₀.induce (R ∪ B : Set ℝ)).Adj
            ⟨b₀, Set.mem_union_right _ hb₀⟩ ⟨z, hz'⟩ := Or.inr (Or.inr (Or.inl ⟨rfl, hzR⟩))
        exact e1.reachable.trans e2.reachable
      · exact (show (T₀.induce (R ∪ B : Set ℝ)).Adj ⟨r₀, Set.mem_union_left _ hr₀⟩ ⟨z, hz'⟩ from
          Or.inl ⟨rfl, hzB⟩).reachable
    exact (hreach x hx hx).symm.trans (hreach y hy hy)
  have hT₀_acyc : (T₀.induce (R ∪ B : Set ℝ)).IsAcyclic := by
    let height : ℝ → ℕ := fun x => if x = r₀ then 0 else if x = b₀ then 1 else 2
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : ↥(R ∪ B : Set ℝ) => height x.1)
      fun v u w hvu hvw huv hwv => ?_
    have hnbr : ∀ z : ℝ, T₀.Adj v.1 z → height z ≤ height v.1 →
        (v.1 ∈ R ∧ z = b₀) ∨ (v.1 ∈ B ∧ z = r₀) := by
      intro z hvz hle
      rcases hvz with ⟨hvr, hzB⟩ | ⟨hzr, hvB⟩ | ⟨hvb, hzR⟩ | ⟨hzb, hvR⟩
      · have h1 : z ≠ r₀ := fun h => Finset.disjoint_left.mp hdisj hr₀ (h ▸ hzB)
        dsimp [height] at hle ⊢; split_ifs at hle ⊢ <;> simp_all
      · exact Or.inr ⟨hvB, hzr⟩
      · have h1 : z ≠ b₀ := fun h => Finset.disjoint_right.mp hdisj hb₀ (h ▸ hzR)
        have h2 : b₀ ≠ r₀ := fun h => Finset.disjoint_right.mp hdisj hb₀ (h ▸ hr₀)
        dsimp [height] at hle ⊢; split_ifs at hle ⊢
        · exact Or.inr ⟨hvb ▸ hb₀, ‹_›⟩
        all_goals simp_all
      · exact Or.inl ⟨hvR, hzb⟩
    rcases hnbr u.1 hvu huv with ⟨hvR, hu'⟩ | ⟨hvB, hu'⟩ <;>
      rcases hnbr w.1 hvw hwv with ⟨_, hw'⟩ | ⟨hwB, hw'⟩
    · exact Subtype.ext (hu'.trans hw'.symm)
    · exact absurd hwB (Finset.disjoint_left.mp hdisj hvR)
    · exact absurd hvB (Finset.disjoint_left.mp hdisj (by assumption))
    · exact Subtype.ext (hu'.trans hw'.symm)
  let Eall := (bipartitePointGraph R B).edgeFinset
  let toGraph : Finset (Sym2 ℝ) → SimpleGraph ℝ := fun F =>
    SimpleGraph.fromEdgeSet (F : Set (Sym2 ℝ))
  let trees := Eall.powerset.filter fun F => ((toGraph F).induce (R ∪ B : Set ℝ)).IsTree
  have htoGraph_edgeFinset : ∀ F ∈ Eall.powerset, ∀ [Fintype (toGraph F).edgeSet],
      (toGraph F).edgeFinset = F := by
    intro F hF _; rw [Finset.mem_powerset] at hF; ext e; rw [SimpleGraph.mem_edgeFinset]
    induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      refine ⟨fun h => h.1, fun h1 => ⟨h1, ?_⟩⟩
      have h2 := hF h1; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h2; exact h2.ne
  have hFT₀ : Fintype T₀.edgeSet := fintypeEdgeSetOfLe hT₀_le
  have hT₀_mem : @SimpleGraph.edgeFinset ℝ T₀ hFT₀ ∈ trees := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨SimpleGraph.edgeFinset_mono hT₀_le, ?_⟩
    have hreq : toGraph (@SimpleGraph.edgeFinset ℝ T₀ hFT₀) = T₀ := by
      dsimp [toGraph]; rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    rw [hreq]; exact ⟨hT₀_conn, hT₀_acyc⟩
  obtain ⟨Fmin, hFmin, hmin⟩ :=
    Finset.exists_min_image trees (fun F => ∑ e ∈ F, Sym2.lift ⟨dist, dist_comm⟩ e)
      ⟨@SimpleGraph.edgeFinset ℝ T₀ hFT₀, hT₀_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hFmin
  refine ⟨toGraph Fmin, ?_, hFmin.2, fun T' hT'_le hT'_tree _ _ => ?_⟩
  · intro u v huv; rw [SimpleGraph.fromEdgeSet_adj] at huv
    have hmem := hFmin.1 huv.1; rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
  · have hT'_mem : T'.edgeFinset ∈ trees := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨SimpleGraph.edgeFinset_mono hT'_le, ?_⟩
      have hreq : toGraph T'.edgeFinset = T' := by
        dsimp [toGraph]; rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      rwa [hreq]
    rw [htoGraph_edgeFinset Fmin (Finset.mem_powerset.mpr hFmin.1)]
    exact hmin T'.edgeFinset hT'_mem

end BichromaticMSTDefAndExistence

section BichromaticMSTUpperBound

private theorem getVert_adj_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {i : ℕ}, i < p.length →
      s(p.getVert i, p.getVert (i + 1)) ∈ p.edges
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, i + 1, hi => by
    simp only [SimpleGraph.Walk.length_cons, Nat.add_lt_add_iff_right] at hi
    exact List.mem_cons_of_mem _ (getVert_adj_mem_edges q hi)

private theorem walkWeight_le_length_mul {V : Type*} {G : SimpleGraph V}
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (c : ℝ)
    {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, Sym2.lift ⟨w, hw⟩ e ≤ c) :
    walkWeight w p ≤ (p.length : ℝ) * c := by
  induction p with
  | nil => simp
  | @cons a b _ hadj q ih =>
    simp only [walkWeight_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : w a b ≤ c := hp s(a, b) List.mem_cons_self
    have h2 : walkWeight w q ≤ (q.length : ℝ) * c := ih fun e he => hp e (List.mem_cons_of_mem _ he)
    linarith

private theorem exists_edge_crossing_cut {V : Type*} {G : SimpleGraph V}
    (C : V → Prop) {u v : V} (hu : C u) (hv : ¬ C v) (p : G.Walk u v) :
    ∃ x y : V, s(x, y) ∈ p.edges ∧ C x ∧ ¬ C y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hadj q ih =>
    by_cases hb : C b
    · obtain ⟨x, y, hxy, hx, hy⟩ := ih hb hv; exact ⟨x, y, List.mem_cons_of_mem _ hxy, hx, hy⟩
    · exact ⟨a, b, List.mem_cons_self, hu, hb⟩

private theorem exists_walk_of_forall_mem_edges {V : Type*} {G₁ G₂ : SimpleGraph V}
    {u v : V} (p : G₁.Walk u v) (h : ∀ a b, s(a, b) ∈ p.edges → G₂.Adj a b) :
    ∃ q : G₂.Walk u v, q.support = p.support ∧ q.edges = p.edges := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons a b c hadj p ih =>
    obtain ⟨q, hsupp, hedges⟩ := ih fun x y hxy => h x y (List.mem_cons_of_mem _ hxy)
    exact ⟨.cons (h a b List.mem_cons_self) q, by simp [hsupp], by simp [hedges]⟩

private theorem length_takeUntil_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (m : ℕ) (hm : m ≤ p.length) :
    (p.takeUntil (p.getVert m) (p.getVert_mem_support m)).length = m :=
  hp.getVert_injOn (Set.mem_ofPred.mpr (p.length_takeUntil_le_length _))
    (Set.mem_ofPred.mpr hm) (p.getVert_length_takeUntil _)

private theorem length_dropUntil_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (m : ℕ) (hm : m ≤ p.length) :
    (p.dropUntil (p.getVert m) (p.getVert_mem_support m)).length = p.length - m := by
  have h := congrArg SimpleGraph.Walk.length (p.take_spec (p.getVert_mem_support m))
  rw [SimpleGraph.Walk.length_append, length_takeUntil_getVert hp m hm] at h; omega

private theorem getVert_dropUntil_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (m i : ℕ) (hm : m ≤ p.length) :
    (p.dropUntil (p.getVert m) (p.getVert_mem_support m)).getVert i = p.getVert (m + i) := by
  have hspec := p.take_spec (p.getVert_mem_support m)
  have hlen := length_takeUntil_getVert hp m hm
  have h := congrArg (fun r => r.getVert (m + i)) hspec
  rw [SimpleGraph.Walk.getVert_append] at h
  split_ifs at h with hlt
  · omega
  · rw [hlen, show m + i - m = i by omega] at h; exact h

/-- Cycle-exchange property for minimum bichromatic spanning trees: every edge `{u, v}` on the
unique tree path between `x` and `y` has length at most `dist x y`. -/
theorem mst_path_max {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree R B T) {x y : ℝ}
    (hxy : (bipartitePointGraph R B).Adj x y) {p : T.Walk x y} (hp : p.IsPath)
    {u v : ℝ} (huv : s(u, v) ∈ p.edges) :
    dist u v ≤ dist x y := by
  classical
  by_contra! hlt
  have hxy_union := mem_union_of_bipartite_adj hxy
  have hp_union : ∀ z ∈ p.support, z ∈ (R ∪ B : Set ℝ) := walk_mem_union hMST.1 hxy_union.1 p
  let pS := liftWalk hxy_union.1 hxy_union.2 p hp_union
  have hpS : pS.IsPath := liftWalk_isPath hxy_union.1 hxy_union.2 p hp hp_union
  have hadj_uv : T.Adj u v := SimpleGraph.Walk.adj_of_mem_edges p huv
  have huv_union := mem_union_of_bipartite_adj (hMST.1 hadj_uv)
  let S : Set ℝ := (R ∪ B : Set ℝ); let TS := T.induce S; have hTree : TS.IsTree := hMST.2.1
  let xS : S := ⟨x, hxy_union.1⟩; let yS : S := ⟨y, hxy_union.2⟩
  let uS : S := ⟨u, huv_union.1⟩; let vS : S := ⟨v, huv_union.2⟩
  have heS_mem : s(uS, vS) ∈ pS.edges := by
    have hmap := liftWalk_edges_map hxy_union.1 hxy_union.2 p hp_union
    rw [← hmap, List.mem_map] at huv; obtain ⟨e, he, heq⟩ := huv
    induction e with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he
      · rwa [Sym2.eq_swap]
  have hnot_reach : ¬ (TS.deleteEdges {s(uS, vS)}).Reachable xS yS :=
    (hpS.mem_edges_iff_not_reachable_deleteEdges hTree.isAcyclic).mp heS_mem
  let T' : SimpleGraph ℝ := (T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  have hT'_le : T' ≤ bipartitePointGraph R B := by
    intro a b hab; rcases hab with hab | hab
    · exact hMST.1 (SimpleGraph.deleteEdges_le {s(u, v)} hab)
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]
  let TS_del := TS.deleteEdges {s(uS, vS)}
  let TS' := TS_del ⊔ SimpleGraph.fromEdgeSet {s(xS, yS)}
  have hTS'_eq : T'.induce S = TS' := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Subtype.ext_iff, T', TS', TS_del, TS, xS, yS, uS, vS]
  have hTS'_conn : TS'.Connected := by
    have hneS : Nonempty S := ⟨xS⟩; refine SimpleGraph.Connected.mk fun z1 z2 => ?_
    have hreach : ∀ z : S, TS'.Reachable uS z := by
      intro z
      have hside_z := (hTree.connected uS z).mem_edgeSide_or_mem_edgeSide (v := vS)
      have hside_x := (hTree.connected uS xS).mem_edgeSide_or_mem_edgeSide (v := vS)
      have hside_y := (hTree.connected uS yS).mem_edgeSide_or_mem_edgeSide (v := vS)
      simp only [SimpleGraph.mem_edgeSide, Sym2.eq_swap (a := vS)] at hside_z hside_x hside_y
      have hadj_xyS : TS'.Adj xS yS :=
        Or.inr ⟨Set.mem_singleton _, fun h => hxy.ne (congrArg Subtype.val h)⟩
      have huvS_reach : TS'.Reachable uS vS := by
        rcases hside_x with hx | hx <;> rcases hside_y with hy | hy
        · exact absurd (hx.symm.trans hy) hnot_reach
        · exact (hx.mono le_sup_left).trans (hadj_xyS.reachable.trans (hy.symm.mono le_sup_left))
        · exact (hy.mono le_sup_left).trans
            (hadj_xyS.symm.reachable.trans (hx.symm.mono le_sup_left))
        · exact absurd (hx.symm.trans hy) hnot_reach
      rcases hside_z with hz | hz
      · exact hz.mono le_sup_left
      · exact huvS_reach.trans (hz.mono le_sup_left)
    exact (hreach z1).symm.trans (hreach z2)
  have hTS'_acyc : TS'.IsAcyclic := by
    have hdel_eq : TS'.deleteEdges {s(xS, yS)} = TS_del := by
      ext a b
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff, TS']
      constructor
      · rintro ⟨h1 | ⟨h1, _⟩, h2⟩ <;> [exact h1; exact absurd h1 h2]
      · intro h1; refine ⟨Or.inl h1, fun h2 => ?_⟩
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact hnot_reach h1.reachable; exact hnot_reach h1.symm.reachable]
    have hbr : TS'.IsBridge s(xS, yS) := by rw [SimpleGraph.isBridge_iff, hdel_eq]; exact hnot_reach
    intro w c hc
    have hnot_mem : s(xS, yS) ∉ c.edges := hbr.notMem_edges_of_isCycle hc
    obtain ⟨q, hsupp, hedges⟩ := exists_walk_of_forall_mem_edges (G₂ := TS_del) c fun a b hab => by
      have hadj' : TS'.Adj a b := SimpleGraph.Walk.adj_of_mem_edges c hab
      rw [← hdel_eq, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hadj', fun h => hnot_mem (h ▸ hab)⟩
    have htr : c.edges.Nodup := hc.isCircuit.isTrail.edges_nodup
    have hne_nil : c ≠ SimpleGraph.Walk.nil := hc.ne_nil
    have hsn : c.support.tail.Nodup := hc.support_nodup
    have hq_cyc : q.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, hedges, hsupp]
      refine ⟨htr, fun hnil => ?_, hsn⟩
      have hlen := congrArg List.length hsupp
      rw [hnil, SimpleGraph.Walk.support_nil, List.length_singleton] at hlen
      cases c with
      | nil => exact hne_nil rfl
      | cons _ _ => simp at hlen
    exact (hTree.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(uS, vS)})) _ hq_cyc
  have hT'_tree : (T'.induce S).IsTree := by rw [hTS'_eq]; exact ⟨hTS'_conn, hTS'_acyc⟩
  have hFT : Fintype T.edgeSet := fintypeEdgeSetOfLe hMST.1
  have hFT' : Fintype T'.edgeSet := fintypeEdgeSetOfLe hT'_le
  have hsxy_not_mem : s(x, y) ∉ @SimpleGraph.edgeFinset ℝ T hFT := by
    intro hmem; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    have hadj_xyS : TS.Adj xS yS := hmem
    have hpath1 : (SimpleGraph.Walk.cons hadj_xyS SimpleGraph.Walk.nil).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_self,
        and_true]
      exact fun h => hxy.ne (congrArg Subtype.val h)
    have huniq := Subtype.ext_iff.mp
      ((hTree.isAcyclic.subsingleton_path xS yS).elim ⟨pS, hpS⟩
        ⟨SimpleGraph.Walk.cons hadj_xyS SimpleGraph.Walk.nil, hpath1⟩)
    dsimp at huniq
    have he_eq : s(uS, vS) = s(xS, yS) := by rw [huniq] at heS_mem; simpa using heS_mem
    have he_eq' : s(u, v) = s(x, y) := by simpa [Sym2.eq_iff, Subtype.ext_iff] using he_eq
    have hdist_eq : dist u v = dist x y := by
      rw [Sym2.eq_iff] at he_eq'
      rcases he_eq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact dist_comm u v]
    linarith
  have hsuv_mem : s(u, v) ∈ @SimpleGraph.edgeFinset ℝ T hFT := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hadj_uv
  have hT'_edgeFinset : @SimpleGraph.edgeFinset ℝ T' hFT' =
      insert s(x, y) ((@SimpleGraph.edgeFinset ℝ T hFT).erase s(u, v)) := by
    ext e; rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase]
    induction e with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, SimpleGraph.mem_edgeFinset, T']
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩) <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl h1]
      · intro h; rcases h with h | ⟨h2, h1⟩
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact Or.inr ⟨rfl, hxy.ne⟩; exact Or.inr ⟨Sym2.eq_swap, hxy.ne.symm⟩]
        · exact Or.inl ⟨h1, h2⟩
  let w : Sym2 ℝ → ℝ := Sym2.lift ⟨dist, dist_comm⟩
  have hsum_T' : ∑ e ∈ @SimpleGraph.edgeFinset ℝ T' hFT', w e =
      w s(x, y) + ∑ e ∈ (@SimpleGraph.edgeFinset ℝ T hFT).erase s(u, v), w e := by
    rw [hT'_edgeFinset, Finset.sum_insert]
    intro h; exact hsxy_not_mem (Finset.mem_erase.mp h).2
  have hsum_T : w s(u, v) + ∑ e ∈ (@SimpleGraph.edgeFinset ℝ T hFT).erase s(u, v), w e =
      ∑ e ∈ @SimpleGraph.edgeFinset ℝ T hFT, w e :=
    Finset.add_sum_erase (@SimpleGraph.edgeFinset ℝ T hFT) w hsuv_mem
  have hle_w := @IsMinBichromaticSpanningTree.weight_le R B T T' hMST hT'_le hT'_tree hFT hFT'
  change ∑ e ∈ @SimpleGraph.edgeFinset ℝ T hFT, w e ≤
    ∑ e ∈ @SimpleGraph.edgeFinset ℝ T' hFT', w e at hle_w
  have hw_lt : w s(x, y) < w s(u, v) := by simpa [w, Sym2.lift_mk] using hlt
  linarith

private theorem walkWeight_le_three_mul_of_no_B_between {R B : Finset ℝ}
    (hdisj : Disjoint R B) {T : SimpleGraph ℝ} (hMST : IsMinBichromaticSpanningTree R B T)
    {a l : ℝ} (ha : a ∈ R) (hl : l ∈ B) (hal : a < l)
    (hnoB : ∀ w ∈ B, a < w → l ≤ w) :
    ∃ p : T.Walk a l, walkWeight dist p ≤ 3 * (l - a) := by
  classical
  obtain ⟨p, hp⟩ := exists_path_in_tree hMST.2.1
    (Set.mem_union_left _ ha) (Set.mem_union_right _ hl)
  have hget_le : ∀ i ≤ p.length, p.getVert i ≤ l := by
    by_contra! h; obtain ⟨i, hi_le, hilt⟩ := h
    let S := (Finset.range (p.length + 1)).filter (fun j => l < p.getVert j)
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hilt⟩⟩
    let j := S.min' hS; have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hj_lt : j < p.length + 1 := Finset.mem_range.mp hj_mem.1
    have hj_gt : l < p.getVert j := hj_mem.2
    have hj_ne_zero : j ≠ 0 := fun hj0 => by
      rw [hj0, SimpleGraph.Walk.getVert_zero] at hj_gt; linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne_zero; rw [hm] at hj_lt hj_gt
    have hm_le : m ≤ p.length := by omega
    have hm_not_gt : ¬ (l < p.getVert m) := fun hm_gt =>
      absurd (Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_gt⟩))
        (by omega)
    have hm_ne_l : p.getVert m ≠ l := fun heq => by
      have := hp.getVert_injOn (Set.mem_ofPred.mpr hm_le) (Set.mem_ofPred.mpr le_rfl)
        (by rw [p.getVert_length]; exact heq)
      omega
    have hm_lt_l : p.getVert m < l := lt_of_le_of_ne (not_lt.mp hm_not_gt) hm_ne_l
    have hadj : T.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ (by omega)
    have hedge : s(p.getVert m, p.getVert (m + 1)) ∈ p.edges := getVert_adj_mem_edges p (by omega)
    rcases ((bipartitePointGraph_adj R B _ _).mp (hMST.1 hadj)).2 with ⟨hwR, _⟩ | ⟨hwB, _⟩
    · have hwl_adj : (bipartitePointGraph R B).Adj (p.getVert m) l :=
        (bipartitePointGraph_adj R B _ l).mpr ⟨hm_lt_l.ne, Or.inl ⟨hwR, hl⟩⟩
      let q := p.dropUntil (p.getVert m) (p.getVert_mem_support m)
      have hq : q.IsPath := hp.dropUntil _
      have hq_edge : s(p.getVert m, p.getVert (m + 1)) ∈ q.edges := by
        have h1 : q.getVert 0 = p.getVert m := getVert_dropUntil_getVert hp m 0 hm_le
        have h2 : q.getVert 1 = p.getVert (m + 1) := getVert_dropUntil_getVert hp m 1 hm_le
        have hlen_eq := length_dropUntil_getVert hp m hm_le
        have hlen_q : 0 < q.length := by
          change 0 < (p.dropUntil (p.getVert m) (p.getVert_mem_support m)).length
          rw [hlen_eq]; omega
        simpa [h1, h2] using getVert_adj_mem_edges q hlen_q
      have hdist := mst_path_max hMST hwl_adj hq hq_edge
      rw [dist_eq_sub_of_le_mst (lt_trans hm_lt_l hj_gt).le,
        dist_eq_sub_of_le_mst hm_lt_l.le] at hdist
      linarith
    · have hw_le_a : p.getVert m ≤ a := by
        by_contra! haw; exact absurd (hnoB _ hwB haw) (not_le_of_gt hm_lt_l)
      have hal_adj : (bipartitePointGraph R B).Adj a l :=
        (bipartitePointGraph_adj R B a l).mpr ⟨hal.ne, Or.inl ⟨ha, hl⟩⟩
      have hdist := mst_path_max hMST hal_adj hp hedge
      rw [dist_eq_sub_of_le_mst (lt_trans hm_lt_l hj_gt).le,
        dist_eq_sub_of_le_mst hal.le] at hdist
      linarith
  have hget_lt : ∀ i < p.length, p.getVert i < l := fun i hi =>
    lt_of_le_of_ne (hget_le i hi.le) fun heq => by
      have := hp.getVert_injOn (Set.mem_ofPred.mpr hi.le) (Set.mem_ofPred.mpr le_rfl)
        (by rw [p.getVert_length]; exact heq)
      omega
  have hparity : ∀ i ≤ p.length, (Even i → p.getVert i ∈ R) ∧ (Odd i → p.getVert i ∈ B) := by
    intro i; induction i with
    | zero => intro _; exact ⟨fun _ => by simpa using ha, fun h => absurd h (by decide)⟩
    | succ i ih =>
      intro hi; obtain ⟨ihE, ihO⟩ := ih (by omega)
      have hbip := (bipartitePointGraph_adj R B (p.getVert i) (p.getVert (i + 1))).mp
        (hMST.1 (p.adj_getVert_succ (by omega)))
      refine ⟨fun hEven => ?_, fun hOdd => ?_⟩
      · have hiB := ihO (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEven))
        rcases hbip.2 with ⟨hiR, _⟩ | ⟨_, hsuccR⟩
        · exact absurd hiR (Finset.disjoint_right.mp hdisj hiB)
        · exact hsuccR
      · have hiR := ihE (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOdd))
        rcases hbip.2 with ⟨_, hsuccB⟩ | ⟨hiB, _⟩
        · exact hsuccB
        · exact absurd hiR (Finset.disjoint_right.mp hdisj hiB)
  have hlen_odd : Odd p.length := by
    by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
    exact Finset.disjoint_left.mp hdisj (by simpa using (hparity p.length le_rfl).1 hnot) hl
  have hodd_lt_a : ∀ i < p.length, Odd i → p.getVert i < a := by
    intro i hi hodd; have hiB : p.getVert i ∈ B := (hparity i hi.le).2 hodd; by_contra! hai
    exact absurd (hnoB (p.getVert i) hiB (lt_of_le_of_ne hai
      (fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hiB)))) (not_le_of_gt (hget_lt i hi))
  have hlen_le : p.length ≤ 3 := by
    by_contra! hgt
    have h5 : 5 ≤ p.length := by rcases hlen_odd with ⟨m, hm⟩; omega
    have hv1_B : p.getVert 1 ∈ B := (hparity 1 (by omega)).2 (by decide)
    have hv1_lt_a : p.getVert 1 < a := hodd_lt_a 1 (by omega) (by decide)
    have hk2_odd : Odd (p.length - 2) := by
      rcases hlen_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have hv2_B : p.getVert (p.length - 2) ∈ B := (hparity (p.length - 2) (by omega)).2 hk2_odd
    have hv2_lt_a : p.getVert (p.length - 2) < a := hodd_lt_a (p.length - 2) (by omega) hk2_odd
    have hv1_ne_v2 : p.getVert 1 ≠ p.getVert (p.length - 2) := fun heq => by
      have := hp.getVert_injOn (Set.mem_ofPred.mpr (by omega : 1 ≤ p.length))
        (Set.mem_ofPred.mpr (by omega : p.length - 2 ≤ p.length)) heq
      omega
    have hk1_even : Even (p.length - 1) := by
      rcases hlen_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hv3_R : p.getVert (p.length - 1) ∈ R := (hparity (p.length - 1) (by omega)).1 hk1_even
    have ha_le_v3 : a ≤ p.getVert (p.length - 1) := by
      have hadj3 : s(p.getVert (p.length - 1), l) ∈ p.edges := by
        have h2 := getVert_adj_mem_edges p (by omega : p.length - 1 < p.length)
        rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h2
      have hal_adj : (bipartitePointGraph R B).Adj a l :=
        (bipartitePointGraph_adj R B a l).mpr ⟨hal.ne, Or.inl ⟨ha, hl⟩⟩
      have hdist := mst_path_max hMST hal_adj hp hadj3
      rw [dist_eq_sub_of_le_mst (hget_lt (p.length - 1) (by omega)).le,
        dist_eq_sub_of_le_mst hal.le] at hdist
      linarith
    rcases lt_or_gt_of_ne hv1_ne_v2 with hv12 | hv21
    · have hav2_adj : (bipartitePointGraph R B).Adj a (p.getVert (p.length - 2)) :=
        (bipartitePointGraph_adj R B a _).mpr ⟨hv2_lt_a.ne', Or.inl ⟨ha, hv2_B⟩⟩
      let q := p.takeUntil (p.getVert (p.length - 2)) (p.getVert_mem_support (p.length - 2))
      have hq : q.IsPath := hp.takeUntil _
      have hlen_q : q.length = p.length - 2 :=
        length_takeUntil_getVert hp (p.length - 2) (by omega)
      have hq_edge : s(a, p.getVert 1) ∈ q.edges := by
        have h0 : q.getVert 0 = a := SimpleGraph.Walk.getVert_zero q
        have h1 : q.getVert 1 = p.getVert 1 := p.getVert_takeUntil
          (p.getVert_mem_support (p.length - 2)) (hlen_q.symm ▸ (by omega : 1 ≤ p.length - 2))
        have hq_pos : 0 < q.length := hlen_q.symm ▸ (by omega : 0 < p.length - 2)
        simpa [h0, h1] using getVert_adj_mem_edges q hq_pos
      have hdist := mst_path_max hMST hav2_adj hq hq_edge
      rw [dist_eq_sub_of_ge_mst hv1_lt_a.le, dist_eq_sub_of_ge_mst hv2_lt_a.le] at hdist
      linarith
    · have hv13_adj :
          (bipartitePointGraph R B).Adj (p.getVert 1) (p.getVert (p.length - 1)) :=
        (bipartitePointGraph_adj R B _ _).mpr
          ⟨(lt_of_lt_of_le hv1_lt_a ha_le_v3).ne, Or.inr ⟨hv1_B, hv3_R⟩⟩
      let p1 := p.takeUntil (p.getVert (p.length - 1)) (p.getVert_mem_support (p.length - 1))
      have hp1 : p1.IsPath := hp.takeUntil _
      have hlen_p1 : p1.length = p.length - 1 :=
        length_takeUntil_getVert hp (p.length - 1) (by omega)
      have hp1_1 : p1.getVert 1 = p.getVert 1 := p.getVert_takeUntil
        (p.getVert_mem_support (p.length - 1)) (hlen_p1.symm ▸ (by omega : 1 ≤ p.length - 1))
      have hp1_le : 1 ≤ p1.length := hlen_p1.symm ▸ (by omega : 1 ≤ p.length - 1)
      let q := p1.dropUntil (p1.getVert 1) (p1.getVert_mem_support 1)
      have hq : q.IsPath := hp1.dropUntil _
      have hlen_q : q.length = p.length - 2 := by
        have h := length_dropUntil_getVert hp1 1 hp1_le
        change q.length = p1.length - 1 at h; rw [hlen_p1] at h; omega
      have hq_edge : s(p.getVert (p.length - 2), p.getVert (p.length - 1)) ∈ q.edges := by
        have h1 : q.getVert (p.length - 3) = p.getVert (p.length - 2) := by
          have h := getVert_dropUntil_getVert hp1 1 (p.length - 3) hp1_le
          change q.getVert (p.length - 3) = p1.getVert (1 + (p.length - 3)) at h
          rw [h, show 1 + (p.length - 3) = p.length - 2 by omega]
          exact p.getVert_takeUntil (p.getVert_mem_support (p.length - 1))
            (hlen_p1.symm ▸ (by omega : p.length - 2 ≤ p.length - 1))
        have h2 : q.getVert (p.length - 2) = p.getVert (p.length - 1) := by
          have h := getVert_dropUntil_getVert hp1 1 (p.length - 2) hp1_le
          change q.getVert (p.length - 2) = p1.getVert (1 + (p.length - 2)) at h
          rw [h, show 1 + (p.length - 2) = p.length - 1 by omega]
          exact p.getVert_takeUntil (p.getVert_mem_support (p.length - 1))
            (hlen_p1.symm ▸ (by omega : p.length - 1 ≤ p.length - 1))
        have h3 : p.length - 3 + 1 = p.length - 2 := by omega
        have hq_lt : p.length - 3 < q.length :=
          hlen_q.symm ▸ (by omega : p.length - 3 < p.length - 2)
        have hmem := getVert_adj_mem_edges q hq_lt
        rwa [h3, h1, h2] at hmem
      have hv13_adj' :
          (bipartitePointGraph R B).Adj (p1.getVert 1) (p.getVert (p.length - 1)) := by
        rw [hp1_1]; exact hv13_adj
      have hdist := mst_path_max hMST hv13_adj' hq hq_edge
      rw [hp1_1, dist_eq_sub_of_le_mst (lt_of_lt_of_le hv2_lt_a ha_le_v3).le,
        dist_eq_sub_of_le_mst (lt_of_lt_of_le hv1_lt_a ha_le_v3).le] at hdist
      linarith
  refine ⟨p, ?_⟩
  have hal_adj : (bipartitePointGraph R B).Adj a l :=
    (bipartitePointGraph_adj R B a l).mpr ⟨hal.ne, Or.inl ⟨ha, hl⟩⟩
  have hle_mul := walkWeight_le_length_mul dist dist_comm (dist a l) p fun e he => by
    induction e with | h u v => exact mst_path_max hMST hal_adj hp he
  have hlenR : (p.length : ℝ) ≤ 3 := by exact_mod_cast hlen_le
  rw [dist_eq_sub_of_le_mst hal.le] at hle_mul; nlinarith

private theorem walkWeight_copy_eq {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  subst hu hv; rfl

private theorem walkWeight_le_three_mul_of_no_R_between {R B : Finset ℝ}
    (hdisj : Disjoint R B) {T : SimpleGraph ℝ} (hMST : IsMinBichromaticSpanningTree R B T)
    {r b : ℝ} (hr : r ∈ R) (hb : b ∈ B) (hrb : r < b)
    (hnoR : ∀ w ∈ R, r < w → b ≤ w) :
    ∃ p : T.Walk r b, walkWeight dist p ≤ 3 * (b - r) := by
  let R' := B.image Neg.neg; let B' := R.image Neg.neg; let T' := T.comap Neg.neg
  have hdisj' : Disjoint R' B' := Finset.disjoint_left.mpr fun x hxR hxB => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxR
    obtain ⟨v, hv, huv⟩ := Finset.mem_image.mp hxB
    exact Finset.disjoint_right.mp hdisj hu (neg_injective huv ▸ hv)
  have hMST' : IsMinBichromaticSpanningTree R' B' T' :=
    isMinBichromaticSpanningTree_neg (isMinBichromaticSpanningTree_comm.mp hMST)
  have hnoB' : ∀ w ∈ B', -b < w → -r ≤ w := by
    intro w hw hbw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hub : u < b := by simpa using neg_lt.mp hbw
    exact neg_le_neg (le_of_not_gt fun hru => absurd (hnoR u hu hru) (not_le_of_gt hub))
  obtain ⟨p', hp'⟩ := walkWeight_le_three_mul_of_no_B_between hdisj' hMST'
    (Finset.mem_image.mpr ⟨b, hb, rfl⟩) (Finset.mem_image.mpr ⟨r, hr, rfl⟩) (neg_lt_neg hrb) hnoB'
  let f : T' →g T := { toFun := Neg.neg, map_rel' := fun h => h }
  let p := (p'.map f).reverse.copy (neg_neg r) (neg_neg b)
  refine ⟨p, ?_⟩
  have hweight_map : ∀ {x y : ℝ} (q : T'.Walk x y),
      walkWeight dist (q.map f) = walkWeight dist q := by
    intro x y q; induction q with
    | nil => simp
    | @cons u v _ hadj q ih =>
      simp only [SimpleGraph.Walk.map_cons, walkWeight_cons, ih]
      congr 1; change dist (-u) (-v) = dist u v
      rw [Real.dist_eq, Real.dist_eq, ← abs_neg]; congr 1; ring
  have hweight_p : walkWeight dist p = walkWeight dist p' := by
    dsimp [p]; rw [walkWeight_copy_eq, walkWeight_reverse _ dist_comm, hweight_map]
  linarith

private theorem adj_of_no_between {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree R B T) {r l : ℝ}
    (hr : r ∈ R) (hl : l ∈ B) (hrl : r < l)
    (hno : ∀ z ∈ R ∪ B, ¬ (r < z ∧ z < l)) :
    T.Adj r l := by
  obtain ⟨p, hp⟩ := exists_path_in_tree hMST.2.1
    (Set.mem_union_left _ hr) (Set.mem_union_right _ hl)
  obtain ⟨u, v, huv, hur, hlv⟩ := exists_edge_crossing_cut (· ≤ r) le_rfl (not_le_of_gt hrl) p
  have hadj_uv : T.Adj u v := SimpleGraph.Walk.adj_of_mem_edges p huv
  have hv_mem : v ∈ R ∪ B := by simpa using (mem_union_of_bipartite_adj (hMST.1 hadj_uv)).2
  have hrv : r < v := lt_of_not_ge hlv
  have hlv' : l ≤ v := le_of_not_gt fun hvl => hno v hv_mem ⟨hrv, hvl⟩
  have hrl_adj : (bipartitePointGraph R B).Adj r l :=
    (bipartitePointGraph_adj R B r l).mpr ⟨hrl.ne, Or.inl ⟨hr, hl⟩⟩
  have hdist := mst_path_max hMST hrl_adj hp huv
  rw [dist_eq_sub_of_le_mst (lt_of_le_of_lt hur hrv).le, dist_eq_sub_of_le_mst hrl.le] at hdist
  have hu_eq : u = r := by linarith
  have hv_eq : v = l := by linarith
  rwa [hu_eq, hv_eq] at hadj_uv

private theorem mst_directed_aux :
    ∀ (n : ℕ) (R B : Finset ℝ), Disjoint R B → ∀ {T : SimpleGraph ℝ},
      IsMinBichromaticSpanningTree R B T →
      ∀ a b : ℝ, a ∈ R → b ∈ B → a < b →
        ((R ∪ B).filter fun x => a < x ∧ x ≤ b).card ≤ n →
        ∃ p : T.Walk a b, walkWeight dist p ≤ 7 * (b - a) := by
  intro n; induction n with
  | zero =>
    intro R B _ T _ a b _ hb hab hcard
    have hne : ((R ∪ B).filter fun x => a < x ∧ x ≤ b).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_union_right R hb, hab, le_rfl⟩⟩
    have hpos := Finset.card_pos.mpr hne; omega
  | succ n ih =>
    intro R B hdisj T hMST a b ha hb hab hcard
    have hBright : (B.filter (a < ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
    let l := (B.filter (a < ·)).min' hBright
    have hl_mem := Finset.mem_filter.mp (Finset.min'_mem _ hBright)
    have hl_B : l ∈ B := hl_mem.1; have hal : a < l := hl_mem.2
    have hl_le_b : l ≤ b := Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hb, hab⟩)
    have hRleft : (R.filter (· < b)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    let r := (R.filter (· < b)).max' hRleft
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem _ hRleft)
    have hr_R : r ∈ R := hr_mem.1; have hrb : r < b := hr_mem.2
    have ha_le_r : a ≤ r := Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha, hab⟩)
    have hr_ne_l : r ≠ l := fun h => Finset.disjoint_left.mp hdisj hr_R (h ▸ hl_B)
    have hnoB : ∀ w ∈ B, a < w → l ≤ w :=
      fun w hw haw => Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hw, haw⟩)
    have hnoR : ∀ w ∈ R, r < w → b ≤ w := fun w hw hrw => le_of_not_gt fun hwb =>
      absurd (Finset.le_max' _ w (Finset.mem_filter.mpr ⟨hw, hwb⟩)) (not_le_of_gt hrw)
    rcases lt_or_gt_of_ne hr_ne_l with hrl | hlr
    · have hno : ∀ z ∈ R ∪ B, ¬ (r < z ∧ z < l) := by
        intro z hz ⟨hrz, hzl⟩; rcases Finset.mem_union.mp hz with hzR | hzB
        · exact absurd (hnoR z hzR hrz) (not_le_of_gt (lt_of_lt_of_le hzl hl_le_b))
        · exact absurd (hnoB z hzB (lt_of_le_of_lt ha_le_r hrz)) (not_le_of_gt hzl)
      obtain ⟨p1, hp1⟩ := walkWeight_le_three_mul_of_no_B_between hdisj hMST ha hl_B hal hnoB
      have hadj_rl : T.Adj r l := adj_of_no_between hMST hr_R hl_B hrl hno
      obtain ⟨p2, hp2⟩ := walkWeight_le_three_mul_of_no_R_between hdisj hMST hr_R hb hrb hnoR
      refine ⟨p1.append (SimpleGraph.Walk.cons hadj_rl.symm p2), ?_⟩
      rw [walkWeight_append, walkWeight_cons, dist_eq_sub_of_ge_mst hrl.le]; linarith
    · have hssub : ((B ∪ R).filter fun x => l < x ∧ x ≤ r) ⊂
          ((R ∪ B).filter fun x => a < x ∧ x ≤ b) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_union_right R hb, hab, le_rfl⟩, ?_⟩
          intro hb'; exact absurd (Finset.mem_filter.mp hb').2.2 (not_le_of_gt hrb)
        · intro x hx; obtain ⟨hxBR, hxl, hxr⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr
            ⟨Finset.union_comm B R ▸ hxBR, lt_trans hal hxl, le_trans hxr hrb.le⟩
      have hcard' : ((B ∪ R).filter fun x => l < x ∧ x ≤ r).card ≤ n := by
        have hlt := Finset.card_lt_card hssub; omega
      obtain ⟨p1, hp1⟩ := walkWeight_le_three_mul_of_no_B_between hdisj hMST ha hl_B hal hnoB
      obtain ⟨p2, hp2⟩ :=
        ih B R hdisj.symm (isMinBichromaticSpanningTree_comm.mp hMST) l r hl_B hr_R hlr hcard'
      obtain ⟨p3, hp3⟩ := walkWeight_le_three_mul_of_no_R_between hdisj hMST hr_R hb hrb hnoR
      refine ⟨p1.append (p2.append p3), ?_⟩
      rw [walkWeight_append, walkWeight_append]; linarith

/-- Every minimum bichromatic spanning tree on disjoint `R, B : Finset ℝ` is a Euclidean
7-spanner of `bipartitePointGraph R B`. -/
theorem oneDim_mst_is_seven_spanner {R B : Finset ℝ}
    (hdisj : Disjoint R B)
    {T : SimpleGraph ℝ} (hMST : IsMinBichromaticSpanningTree R B T) :
    IsEuclideanSpanner (bipartitePointGraph R B) T 7 := by
  refine ⟨hMST.1, fun u v huv => ?_⟩
  rw [bipartitePointGraph_adj] at huv
  rcases huv with ⟨hne, ⟨huR, hvB⟩ | ⟨huB, hvR⟩⟩
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · obtain ⟨p, hp⟩ := mst_directed_aux _ R B hdisj hMST u v huR hvB huv le_rfl
      exact ⟨p, by rwa [dist_eq_sub_of_le_mst huv.le]⟩
    · obtain ⟨p, hp⟩ :=
        mst_directed_aux _ B R hdisj.symm (isMinBichromaticSpanningTree_comm.mp hMST)
          v u hvB huR hvu le_rfl
      refine ⟨p.reverse, ?_⟩
      rw [walkWeight_reverse _ dist_comm, dist_eq_sub_of_ge_mst hvu.le]; exact hp
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · obtain ⟨p, hp⟩ :=
        mst_directed_aux _ B R hdisj.symm (isMinBichromaticSpanningTree_comm.mp hMST)
          u v huB hvR huv le_rfl
      exact ⟨p, by rwa [dist_eq_sub_of_le_mst huv.le]⟩
    · obtain ⟨p, hp⟩ := mst_directed_aux _ R B hdisj hMST v u hvR huB hvu le_rfl
      refine ⟨p.reverse, ?_⟩
      rw [walkWeight_reverse _ dist_comm, dist_eq_sub_of_ge_mst hvu.le]; exact hp

end BichromaticMSTUpperBound

end Papers.arxiv_2607_10062

end
