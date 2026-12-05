module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2604_04186.Defs
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planar Scale Truncation, Contraction Minors, and Layered Shortest-Path Spanning Trees

Supporting module for `PlanarPathCover.lean` (Thorup's Lemma 2 / `lem:distancelabel`).
Provides:
1. `contractGraph` and `contractGraph_isMinor` / `contractGraph_isWagnerPlanar`: contracting a
   nonempty connected vertex subset `R` into `none : Option U` yields a graph minor.
2. `WeightedDigraph.truncate`: restricting edges to weight `≤ α`, preserving positivity, planarity,
   and all distances `≤ α`.
3. `WeightedDigraph.SimpleDipath.mapEmb`: pushing a simple dipath along an injective adjacency-
   and weight-preserving map.
4. `exists_layer_decomposition`: for any finite connected positively weighted planar digraph `H`
   with edge weights `≤ α` and root `r₀`, produces a family of pairs `(U_m, Q_m, T_m, cover_m)`
   (`m : Fin (Fintype.card W)`) such that:
   - every vertex `v ≠ r₀` appears in at most `2` sets `U_m`;
   - every `Q_m` on `Option U_m` is Wagner-planar with spanning tree `T_m ≤ Q_m`;
   - for every `x : Option U_m`, `cover_m x` is a `Finset (H.SimpleDipath)` of cardinality `≤ 4`,
     each dipath having `totalWeight ≤ ENNReal.ofReal α`, covering every `some z` on the unique
     `T_m`-path from `none` to `x`;
   - every directed walk `p : H.DWalk u v` with `p.walkWeight ≤ ENNReal.ofReal α` either passes
     through `r₀` or lies entirely inside `U_m` for some `m` (with consecutive vertices adjacent
     in `Q_m`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

section ContractionMinor

variable {V : Type*}

/-- Contraction of a vertex subset `R ⊆ V` into the root `none : Option U`, keeping vertices in
`U ⊆ V` (assumed disjoint from `R`) as `some x`. -/
def contractGraph (G : SimpleGraph V) (R U : Set V) : SimpleGraph (Option U) where
  Adj a b := match a, b with
    | none, none => False
    | none, some y => ∃ r ∈ R, G.Adj r y.1
    | some x, none => ∃ r ∈ R, G.Adj x.1 r
    | some x, some y => G.Adj x.1 y.1
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · rcases h with ⟨r, hr, hadj⟩; exact ⟨r, hr, hadj.symm⟩
    · rcases h with ⟨r, hr, hadj⟩; exact ⟨r, hr, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

lemma contractGraph_adj_none_some {G : SimpleGraph V} {R U : Set V} (y : U) :
    (contractGraph G R U).Adj none (some y) ↔ ∃ r ∈ R, G.Adj r y.1 := by
  unfold contractGraph; rfl

lemma contractGraph_adj_some_none {G : SimpleGraph V} {R U : Set V} (x : U) :
    (contractGraph G R U).Adj (some x) none ↔ ∃ r ∈ R, G.Adj x.1 r := by
  unfold contractGraph; rfl

lemma contractGraph_adj_some_some {G : SimpleGraph V} {R U : Set V} (x y : U) :
    (contractGraph G R U).Adj (some x) (some y) ↔ G.Adj x.1 y.1 := by
  unfold contractGraph; rfl

/-- Contracting a nonempty connected subset `R` disjoint from `U` produces a graph minor of `G`. -/
theorem contractGraph_isMinor {G : SimpleGraph V} {R U : Set V}
    (hRne : R.Nonempty) (hRconn : (G.induce R).Connected) (hdisj : Disjoint R U) :
    (contractGraph G R U).IsMinor G := by
  let B : Option U → Set V := fun a ↦ match a with
    | none => R
    | some x => {x.1}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a with
    | none => exact hRne
    | some x => exact Set.singleton_nonempty x.1
  · intro a
    cases a with
    | none => exact hRconn
    | some x =>
      rw [SimpleGraph.connected_iff]
      exact ⟨SimpleGraph.Preconnected.of_subsingleton, ⟨⟨x.1, Set.mem_singleton x.1⟩⟩⟩
  · intro a b hne
    cases a with
    | none => cases b with
      | none => exact (hne rfl).elim
      | some y =>
        rw [Set.disjoint_singleton_right]
        exact fun hyR ↦ Set.disjoint_left.mp hdisj hyR y.2
    | some x => cases b with
      | none =>
        rw [Set.disjoint_singleton_left]
        exact fun hxR ↦ Set.disjoint_left.mp hdisj hxR x.2
      | some y =>
        rw [Set.disjoint_singleton]
        exact fun hxy ↦ hne (congrArg some (Subtype.ext hxy))
  · intro a b hab
    cases a with
    | none => cases b with
      | none => exact hab.elim
      | some y =>
        rcases (contractGraph_adj_none_some y).mp hab with ⟨r, hr, hadj⟩
        exact ⟨r, hr, y.1, Set.mem_singleton y.1, hadj⟩
    | some x => cases b with
      | none =>
        rcases (contractGraph_adj_some_none x).mp hab with ⟨r, hr, hadj⟩
        exact ⟨x.1, Set.mem_singleton x.1, r, hr, hadj⟩
      | some y =>
        exact ⟨x.1, Set.mem_singleton x.1, y.1, Set.mem_singleton y.1,
          (contractGraph_adj_some_some x y).mp hab⟩

theorem contractGraph_isWagnerPlanar {G : SimpleGraph V} {R U : Set V}
    (hP : G.IsWagnerPlanar) (hRne : R.Nonempty) (hRconn : (G.induce R).Connected)
    (hdisj : Disjoint R U) :
    (contractGraph G R U).IsWagnerPlanar :=
  hP.of_isMinor (contractGraph_isMinor hRne hRconn hdisj)

end ContractionMinor

section TruncateAndDipathMap

variable {V W : Type*}

/-- Subgraph of `G` retaining only directed edges of weight at most `α`. -/
def WeightedDigraph.truncate (G : WeightedDigraph V) (α : ℝ) : WeightedDigraph V where
  Adj u v := G.Adj u v ∧ G.weight u v ≤ α
  loopless u h := G.loopless u h.1
  weight u v := G.weight u v
  weight_nonneg h := G.weight_nonneg h.1

lemma WeightedDigraph.truncate_adj_iff (G : WeightedDigraph V) (α : ℝ) (u v : V) :
    (G.truncate α).Adj u v ↔ G.Adj u v ∧ G.weight u v ≤ α := by
  unfold WeightedDigraph.truncate; rfl

lemma WeightedDigraph.truncate_weight (G : WeightedDigraph V) (α : ℝ) (u v : V) :
    (G.truncate α).weight u v = G.weight u v := by
  unfold WeightedDigraph.truncate; rfl

lemma WeightedDigraph.truncate_isPosWeighted {G : WeightedDigraph V} (hpos : G.IsPosWeighted)
    (α : ℝ) : (G.truncate α).IsPosWeighted :=
  WeightedDigraph.isPosWeighted_iff.mpr fun _ _ h ↦
    WeightedDigraph.isPosWeighted_iff.mp hpos ((G.truncate_adj_iff α _ _).mp h).1

lemma WeightedDigraph.truncate_isPlanar {G : WeightedDigraph V} (hP : G.IsPlanar) (α : ℝ) :
    (G.truncate α).IsPlanar := by
  rw [WeightedDigraph.isPlanar_iff] at hP ⊢
  apply hP.of_isMinor
  refine SimpleGraph.IsMinor.of_injective_of_adj Function.injective_id fun u v h ↦ ?_
  rw [WeightedDigraph.underlyingGraph_adj] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl ((G.truncate_adj_iff α u v).mp h1).1
  · exact Or.inr ((G.truncate_adj_iff α v u).mp h2).1

lemma WeightedDigraph.dist_le_truncate_dist (G : WeightedDigraph V) (α : ℝ) (u v : V) :
    G.dist u v ≤ (G.truncate α).dist u v := by
  refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
  let q : G.DWalk u v := p.map id fun _ _ h ↦ ((G.truncate_adj_iff α _ _).mp h).1
  have hwt : q.walkWeight = p.walkWeight :=
    p.walkWeight_map_eq id (fun _ _ h ↦ ((G.truncate_adj_iff α _ _).mp h).1) (fun _ _ _ ↦ rfl)
  rw [← hwt]
  exact G.dist_le_walkWeight q

/-- Any directed walk in `G` of total weight `≤ ENNReal.ofReal α` (with `0 ≤ α`) uses only edges
of weight `≤ α`, hence lifts to `G.truncate α` with the exact same support and weight. -/
lemma WeightedDigraph.DWalk.liftTruncate {G : WeightedDigraph V} {α : ℝ} (hα : 0 ≤ α)
    {u v : V} (p : G.DWalk u v) (hp : p.walkWeight ≤ ENNReal.ofReal α) :
    ∃ q : (G.truncate α).DWalk u v, q.support = p.support ∧ q.walkWeight = p.walkWeight := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | @cons a b c hab p' ih =>
    rw [WeightedDigraph.DWalk.walkWeight_cons] at hp
    have hstep : ENNReal.ofReal (G.weight a b) ≤ ENNReal.ofReal α := le_self_add.trans hp
    have hle_wt : G.weight a b ≤ α := (ENNReal.ofReal_le_ofReal_iff hα).mp hstep
    have hp'_le : p'.walkWeight ≤ ENNReal.ofReal α := le_add_self.trans hp
    obtain ⟨q', hsup', hwt'⟩ := ih hp'_le
    have hab' : (G.truncate α).Adj a b := (G.truncate_adj_iff α a b).mpr ⟨hab, hle_wt⟩
    refine ⟨.cons hab' q', ?_, ?_⟩
    · simp [hsup']
    · simp [hwt', WeightedDigraph.truncate_weight]

/-- Push a simple dipath along an injective adjacency- and weight-preserving map. -/
def WeightedDigraph.SimpleDipath.mapEmb {H : WeightedDigraph W} {G : WeightedDigraph V}
    (f : W → V) (hinj : Function.Injective f)
    (hadj : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y))
    (P : H.SimpleDipath) : G.SimpleDipath where
  verts := P.verts.map f
  nonempty := by simp [P.nonempty]
  nodup := P.nodup.map hinj
  isChain := List.isChain_map_of_isChain f (fun _ _ h ↦ hadj h) P.isChain

lemma WeightedDigraph.SimpleDipath.mem_mapEmb_iff {H : WeightedDigraph W} {G : WeightedDigraph V}
    (f : W → V) (hinj : Function.Injective f)
    (hadj : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y))
    (P : H.SimpleDipath) (v : V) :
    v ∈ (P.mapEmb f hinj hadj).verts ↔ ∃ w ∈ P.verts, f w = v := by
  simp [mapEmb]

lemma WeightedDigraph.SimpleDipath.totalWeight_mapEmb
    {H : WeightedDigraph W} {G : WeightedDigraph V}
    (f : W → V) (hinj : Function.Injective f)
    (hadj : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y))
    (hwt : ∀ ⦃x y : W⦄, H.Adj x y → G.weight (f x) (f y) = H.weight x y)
    (P : H.SimpleDipath) :
    (P.mapEmb f hinj hadj).totalWeight = P.totalWeight := by
  rw [WeightedDigraph.SimpleDipath.totalWeight_eq, WeightedDigraph.SimpleDipath.totalWeight_eq]
  change WeightedDigraph.listWeight G (P.verts.map f) = WeightedDigraph.listWeight H P.verts
  have haux : ∀ (l : List W), l.IsChain H.Adj →
      WeightedDigraph.listWeight G (l.map f) = WeightedDigraph.listWeight H l := by
    intro l
    induction l with
    | nil => intro _; simp [WeightedDigraph.listWeight_nil]
    | cons a rest ih =>
      cases rest with
      | nil => intro _; simp [WeightedDigraph.listWeight_singleton]
      | cons b tail =>
        intro hch
        have hab : H.Adj a b := (List.isChain_cons_cons.mp hch).1
        have htail : (b :: tail).IsChain H.Adj := (List.isChain_cons_cons.mp hch).2
        rw [List.map_cons, List.map_cons, WeightedDigraph.listWeight_cons_cons,
          WeightedDigraph.listWeight_cons_cons, hwt hab, ← List.map_cons, ih htail]
  exact haux P.verts P.isChain

end TruncateAndDipathMap

section LayerConstruction

variable {W : Type*}

/-- Recursive alternating forward/backward layer step at scale `α`.
Returns `(Prev_k, F_k, B_k)` where `Prev_k = ⋃_{j < k} (F_j ∪ B_j)`. -/
private noncomputable def layerTriple (H : WeightedDigraph W) (r₀ : W) (α : ℝ) :
    ℕ → Set W × Set W × Set W
  | 0 => (∅, {r₀}, ∅)
  | k + 1 =>
    let (prev, Fk, Bk) := layerTriple H r₀ α k
    let Lk := Fk ∪ Bk
    let prevNext := prev ∪ Lk
    let Hk := H.induce prevᶜ
    let Fnext : Set W := {v : W | v ∉ prevNext ∧ ∃ x ∈ Lk, ∃ (hx : x ∈ prevᶜ) (hv : v ∈ prevᶜ),
      Hk.dist ⟨x, hx⟩ ⟨v, hv⟩ ≤ ENNReal.ofReal α}
    let Bnext : Set W := {v : W | v ∉ prevNext ∧ v ∉ Fnext ∧
      ∃ x ∈ Lk, ∃ (hx : x ∈ prevᶜ) (hv : v ∈ prevᶜ),
      Hk.dist ⟨v, hv⟩ ⟨x, hx⟩ ≤ ENNReal.ofReal α}
    (prevNext, Fnext, Bnext)

private noncomputable def lPrev (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) : Set W :=
  (layerTriple H r₀ α k).1

private noncomputable def lFwd (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) : Set W :=
  (layerTriple H r₀ α k).2.1

private noncomputable def lBwd (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) : Set W :=
  (layerTriple H r₀ α k).2.2

private noncomputable def lLayer (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) : Set W :=
  lFwd H r₀ α k ∪ lBwd H r₀ α k

private lemma lPrev_zero (H : WeightedDigraph W) (r₀ : W) (α : ℝ) :
    lPrev H r₀ α 0 = ∅ := rfl

private lemma lFwd_zero (H : WeightedDigraph W) (r₀ : W) (α : ℝ) :
    lFwd H r₀ α 0 = {r₀} := rfl

private lemma lBwd_zero (H : WeightedDigraph W) (r₀ : W) (α : ℝ) :
    lBwd H r₀ α 0 = ∅ := rfl

private lemma lLayer_zero (H : WeightedDigraph W) (r₀ : W) (α : ℝ) :
    lLayer H r₀ α 0 = {r₀} := by
  simp [lLayer, lFwd_zero, lBwd_zero]

private lemma lPrev_succ (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) :
    lPrev H r₀ α (k + 1) = lPrev H r₀ α k ∪ lLayer H r₀ α k := rfl

private lemma lPrev_mono (H : WeightedDigraph W) (r₀ : W) (α : ℝ) {i j : ℕ} (hij : i ≤ j) :
    lPrev H r₀ α i ⊆ lPrev H r₀ α j := by
  induction hij with
  | refl => exact subset_rfl
  | @step m _ ih => exact ih.trans (by rw [lPrev_succ]; exact Set.subset_union_left)

private lemma lLayer_sub_lPrev_succ (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) :
    lLayer H r₀ α k ⊆ lPrev H r₀ α (k + 1) := by
  rw [lPrev_succ]; exact Set.subset_union_right

private lemma lLayer_disjoint_lPrev (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) :
    Disjoint (lPrev H r₀ α k) (lLayer H r₀ α k) := by
  cases k with
  | zero => simp [lPrev_zero]
  | succ k =>
    rw [Set.disjoint_left]
    intro v hvP hvL
    rcases hvL with hvF | hvB
    · exact hvF.1 hvP
    · exact hvB.1 hvP

private lemma lFwd_disjoint_lBwd (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) :
    Disjoint (lFwd H r₀ α k) (lBwd H r₀ α k) := by
  cases k with
  | zero => simp [lBwd_zero]
  | succ k =>
    rw [Set.disjoint_left]
    intro v hvF hvB
    exact hvB.2.1 hvF

private lemma lLayer_pairwise_disjoint (H : WeightedDigraph W) (r₀ : W) (α : ℝ) {i j : ℕ}
    (hne : i ≠ j) : Disjoint (lLayer H r₀ α i) (lLayer H r₀ α j) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lLayer_disjoint_lPrev H r₀ α j).mono_left
      ((lLayer_sub_lPrev_succ H r₀ α i).trans (lPrev_mono H r₀ α hlt))
  · exact ((lLayer_disjoint_lPrev H r₀ α i).mono_left
      ((lLayer_sub_lPrev_succ H r₀ α j).trans (lPrev_mono H r₀ α hgt))).symm

private lemma r0_mem_lPrev_succ (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) :
    r₀ ∈ lPrev H r₀ α (k + 1) := by
  have h0 : r₀ ∈ lPrev H r₀ α 1 := by simp [lPrev_succ, lLayer_zero]
  exact lPrev_mono H r₀ α (Nat.succ_le_succ (Nat.zero_le k)) h0

private lemma mem_lPrev_iff_exists_lt (H : WeightedDigraph W) (r₀ : W) (α : ℝ) (k : ℕ) (v : W) :
    v ∈ lPrev H r₀ α k ↔ ∃ j < k, v ∈ lLayer H r₀ α j := by
  induction k with
  | zero => simp [lPrev_zero]
  | succ k ih =>
    rw [lPrev_succ, Set.mem_union, ih]
    constructor
    · rintro (⟨j, hj, hv⟩ | hv)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hv⟩
      · exact ⟨k, Nat.lt_succ_self k, hv⟩
    · rintro ⟨j, hj, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, hv⟩
      · exact Or.inr hv

private lemma adj_layer_step {H : WeightedDigraph W} {r₀ : W} {α : ℝ}
    (hwt_le : ∀ ⦃u v : W⦄, H.Adj u v → H.weight u v ≤ α)
    {k : ℕ} {u v : W} (hu : u ∈ lLayer H r₀ α k) (hadj : H.underlyingGraph.Adj u v) :
    v ∈ lPrev H r₀ α (k + 2) := by
  by_cases hv : v ∈ lPrev H r₀ α (k + 1)
  · exact lPrev_mono H r₀ α (Nat.le_succ _) hv
  · have hu_not : u ∈ (lPrev H r₀ α k)ᶜ := fun h ↦
      Set.disjoint_left.mp (lLayer_disjoint_lPrev H r₀ α k) h hu
    have hv_not : v ∈ (lPrev H r₀ α k)ᶜ := fun h ↦
      hv (lPrev_mono H r₀ α (Nat.le_succ k) h)
    apply lLayer_sub_lPrev_succ H r₀ α (k + 1)
    rcases WeightedDigraph.underlyingGraph_adj.mp hadj with hdir | hdir
    · left
      refine ⟨hv, u, hu, hu_not, hv_not, ?_⟩
      have h1 : (H.induce (lPrev H r₀ α k)ᶜ).Adj ⟨u, hu_not⟩ ⟨v, hv_not⟩ :=
        WeightedDigraph.induce_adj.mpr hdir
      calc (H.induce (lPrev H r₀ α k)ᶜ).dist ⟨u, hu_not⟩ ⟨v, hv_not⟩
          ≤ ENNReal.ofReal ((H.induce (lPrev H r₀ α k)ᶜ).weight ⟨u, hu_not⟩ ⟨v, hv_not⟩) :=
            WeightedDigraph.dist_le_edge h1
        _ = ENNReal.ofReal (H.weight u v) := by rw [WeightedDigraph.induce_weight]
        _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal (hwt_le hdir)
    · by_cases hF : v ∈ lFwd H r₀ α (k + 1)
      · exact Or.inl hF
      · right
        refine ⟨hv, hF, u, hu, hu_not, hv_not, ?_⟩
        have h1 : (H.induce (lPrev H r₀ α k)ᶜ).Adj ⟨v, hv_not⟩ ⟨u, hu_not⟩ :=
          WeightedDigraph.induce_adj.mpr hdir
        calc (H.induce (lPrev H r₀ α k)ᶜ).dist ⟨v, hv_not⟩ ⟨u, hu_not⟩
            ≤ ENNReal.ofReal ((H.induce (lPrev H r₀ α k)ᶜ).weight ⟨v, hv_not⟩ ⟨u, hu_not⟩) :=
              WeightedDigraph.dist_le_edge h1
          _ = ENNReal.ofReal (H.weight v u) := by rw [WeightedDigraph.induce_weight]
          _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal (hwt_le hdir)

private lemma lPrev_card_eq_univ [Fintype W] {H : WeightedDigraph W} {r₀ : W} {α : ℝ}
    (hwt_le : ∀ ⦃u v : W⦄, H.Adj u v → H.weight u v ≤ α)
    (hconn : H.underlyingGraph.Connected) :
    lPrev H r₀ α (Fintype.card W) = Set.univ := by
  classical
  ext v
  simp only [Set.mem_univ, iff_true]
  obtain ⟨w⟩ := hconn.preconnected r₀ v
  let p := w.toPath
  have hlen : p.1.length < Fintype.card W := p.2.length_lt
  have hwalk_in : ∀ {a b : W} (q : H.underlyingGraph.Walk a b) (k : ℕ),
      a ∈ lPrev H r₀ α (k + 1) → b ∈ lPrev H r₀ α (k + q.length + 1) := by
    intro a b q
    induction q with
    | nil => intro k ha; simpa using ha
    | @cons x y z hxy q' ih =>
      intro k hx
      have hy : y ∈ lPrev H r₀ α (k + 2) := by
        obtain ⟨j, hj, hxj⟩ := (mem_lPrev_iff_exists_lt H r₀ α (k + 1) x).mp hx
        exact lPrev_mono H r₀ α (by omega) (adj_layer_step hwt_le hxj hxy)
      have hz := ih (k + 1) hy
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz
  have hv_mem := hwalk_in p.1 0 (by simp [lPrev_succ, lLayer_zero])
  exact lPrev_mono H r₀ α (by omega) hv_mem

private lemma lPrev_succ_connected [Finite W] {H : WeightedDigraph W} {r₀ : W} {α : ℝ}
    (k : ℕ) : (H.underlyingGraph.induce (lPrev H r₀ α (k + 1))).Connected := by
  have : Fintype W := Fintype.ofFinite W
  induction k with
  | zero =>
    have h1 : lPrev H r₀ α 1 = {r₀} := by simp [lPrev_succ, lPrev_zero, lLayer_zero]
    rw [h1, SimpleGraph.connected_iff]
    exact ⟨SimpleGraph.Preconnected.of_subsingleton, ⟨⟨r₀, Set.mem_singleton r₀⟩⟩⟩
  | succ k ih =>
    have hne : Nonempty (lPrev H r₀ α (k + 2)) := ⟨⟨r₀, r0_mem_lPrev_succ H r₀ α (k + 1)⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    let Ck : Set W := (lPrev H r₀ α k)ᶜ
    have hwalk_reach : ∀ {u v : Ck} (q : (H.induce Ck).DWalk u v),
        (∀ z ∈ q.support, z.1 ∈ lPrev H r₀ α (k + 2)) →
        ∀ (hu : u.1 ∈ lPrev H r₀ α (k + 2)) (hv : v.1 ∈ lPrev H r₀ α (k + 2)),
          (H.underlyingGraph.induce (lPrev H r₀ α (k + 2))).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v q
      induction q with
      | nil => intro _ hu hv; exact .refl _
      | @cons u₁ u₂ u₃ h12 q' ihq =>
        intro hsup hu₁ hu₃
        have hu₂ : u₂.1 ∈ lPrev H r₀ α (k + 2) :=
          hsup u₂ (by
            rw [WeightedDigraph.DWalk.support_cons]
            exact List.mem_cons_of_mem _ q'.start_mem_support)
        have hadj_u : (H.underlyingGraph.induce (lPrev H r₀ α (k + 2))).Adj
            ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ :=
          WeightedDigraph.underlyingGraph_adj.mpr (Or.inl (WeightedDigraph.induce_adj.mp h12))
        exact hadj_u.reachable.trans
          (ihq (fun z hz ↦ hsup z (by
            rw [WeightedDigraph.DWalk.support_cons]
            exact List.mem_cons_of_mem _ hz)) hu₂ hu₃)
    have hto_prev : ∀ c : lPrev H r₀ α (k + 2),
        ∃ r : lPrev H r₀ α (k + 1),
          (H.underlyingGraph.induce (lPrev H r₀ α (k + 2))).Reachable
            c ⟨r.1, lPrev_mono H r₀ α (Nat.le_succ _) r.2⟩ := by
      intro c
      rcases c.2 with hcP | (hcF | hcB)
      · exact ⟨⟨c.1, hcP⟩, .refl _⟩
      · rcases hcF with ⟨_, x, hxL, hx_not, hc_not, hdist⟩
        have hreach : (H.induce Ck).Reachable ⟨x, hx_not⟩ ⟨c.1, hc_not⟩ :=
          WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)
        obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
        have hp_stay : ∀ z ∈ p.support, z.1 ∈ lPrev H r₀ α (k + 2) := by
          intro z hz
          by_cases hzP : z.1 ∈ lPrev H r₀ α (k + 1)
          · exact lPrev_mono H r₀ α (Nat.le_succ _) hzP
          · apply lLayer_sub_lPrev_succ H r₀ α (k + 1)
            left
            refine ⟨hzP, x, hxL, hx_not, z.2, ?_⟩
            have hadd := WeightedDigraph.dist_add_dist_eq_of_mem_shortest p hp_wt hz
            calc (H.induce Ck).dist ⟨x, hx_not⟩ z
                ≤ (H.induce Ck).dist ⟨x, hx_not⟩ z +
                    (H.induce Ck).dist z ⟨c.1, hc_not⟩ := le_self_add
              _ = (H.induce Ck).dist ⟨x, hx_not⟩ ⟨c.1, hc_not⟩ := hadd
              _ ≤ ENNReal.ofReal α := hdist
        have hxP : x ∈ lPrev H r₀ α (k + 1) := lLayer_sub_lPrev_succ H r₀ α k hxL
        have hr := hwalk_reach p hp_stay (lPrev_mono H r₀ α (Nat.le_succ _) hxP) c.2
        exact ⟨⟨x, hxP⟩, hr.symm⟩
      · rcases hcB with ⟨_, _, x, hxL, hx_not, hc_not, hdist⟩
        have hreach : (H.induce Ck).Reachable ⟨c.1, hc_not⟩ ⟨x, hx_not⟩ :=
          WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)
        obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
        have hp_stay : ∀ z ∈ p.support, z.1 ∈ lPrev H r₀ α (k + 2) := by
          intro z hz
          by_cases hzP : z.1 ∈ lPrev H r₀ α (k + 1)
          · exact lPrev_mono H r₀ α (Nat.le_succ _) hzP
          · apply lLayer_sub_lPrev_succ H r₀ α (k + 1)
            by_cases hzF : z.1 ∈ lFwd H r₀ α (k + 1)
            · exact Or.inl hzF
            · right
              refine ⟨hzP, hzF, x, hxL, hx_not, z.2, ?_⟩
              have hadd := WeightedDigraph.dist_add_dist_eq_of_mem_shortest p hp_wt hz
              calc (H.induce Ck).dist z ⟨x, hx_not⟩
                  ≤ (H.induce Ck).dist ⟨c.1, hc_not⟩ z +
                      (H.induce Ck).dist z ⟨x, hx_not⟩ := le_add_self
                _ = (H.induce Ck).dist ⟨c.1, hc_not⟩ ⟨x, hx_not⟩ := hadd
                _ ≤ ENNReal.ofReal α := hdist
        have hxP : x ∈ lPrev H r₀ α (k + 1) := lLayer_sub_lPrev_succ H r₀ α k hxL
        exact ⟨⟨x, hxP⟩, hwalk_reach p hp_stay c.2 (lPrev_mono H r₀ α (Nat.le_succ _) hxP)⟩
    obtain ⟨ra, hra⟩ := hto_prev a
    obtain ⟨rb, hrb⟩ := hto_prev b
    have hrab : (H.underlyingGraph.induce (lPrev H r₀ α (k + 2))).Reachable
        ⟨ra.1, lPrev_mono H r₀ α (Nat.le_succ _) ra.2⟩
        ⟨rb.1, lPrev_mono H r₀ α (Nat.le_succ _) rb.2⟩ :=
      (ih.preconnected ra rb).map
        (H.underlyingGraph.induceHomOfLE (lPrev_mono H r₀ α (Nat.le_succ _))).toHom
    exact (hra.trans hrab).trans hrb.symm

/-- Extract the last directed edge from any nonempty directed walk. -/
private lemma dwalk_exists_last_edge {G : WeightedDigraph W} {s t : W} (q : G.DWalk s t)
    (hlen : 0 < q.length) :
    ∃ (a : W) (q' : G.DWalk s a) (_ : G.Adj a t),
      q.walkWeight = q'.walkWeight + ENNReal.ofReal (G.weight a t) := by
  induction q with
  | nil => simp at hlen
  | @cons s₁ s₂ s₃ h12 q' ih =>
    cases q' with
    | nil => exact ⟨s₁, .nil, h12, by simp⟩
    | @cons _ s₄ _ h24 q'' =>
      obtain ⟨a, q₀, hat, hwt⟩ := ih (by simp)
      refine ⟨a, .cons h12 q₀, hat, ?_⟩
      rw [WeightedDigraph.DWalk.walkWeight_cons, hwt, WeightedDigraph.DWalk.walkWeight_cons,
        add_assoc]

/-- Appending a single edge `a → b` to a directed path avoiding `b` preserves `IsPath`. -/
private lemma dwalk_append_single_isPath {G : WeightedDigraph W} {s a b : W}
    (p : G.DWalk s a) (hp : p.IsPath) (hab : G.Adj a b) (hb : b ∉ p.support) :
    (p.append (.cons hab .nil)).IsPath := by
  induction p with
  | nil =>
    rw [WeightedDigraph.DWalk.nil_append, WeightedDigraph.DWalk.isPath_cons_iff]
    refine ⟨?_, WeightedDigraph.DWalk.isPath_nil _⟩
    rw [WeightedDigraph.DWalk.support_nil, List.mem_singleton]
    intro h
    exact hb (by rw [WeightedDigraph.DWalk.support_nil, List.mem_singleton, h])
  | @cons x y z hxy q ih =>
    obtain ⟨hx_not, hq_path⟩ := WeightedDigraph.DWalk.isPath_cons_iff.mp hp
    have hxb : x ≠ b := fun h ↦ hb (by rw [WeightedDigraph.DWalk.support_cons, h]; simp)
    have hbq : b ∉ q.support := fun h ↦
      hb (by rw [WeightedDigraph.DWalk.support_cons]; exact List.mem_cons_of_mem _ h)
    have hih := ih hq_path hab hbq
    rw [WeightedDigraph.DWalk.cons_append, WeightedDigraph.DWalk.isPath_cons_iff]
    refine ⟨?_, hih⟩
    intro hxmem
    have hsup := WeightedDigraph.DWalk.mem_support_append_iff.mp hxmem
    rcases hsup with hxq | hxe
    · exact hx_not hxq
    · simp only [WeightedDigraph.DWalk.support_cons, WeightedDigraph.DWalk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hxe
      rcases hxe with rfl | rfl
      · exact hx_not q.end_mem_support
      · exact hxb rfl

/-- Walk whose steps strictly decrease a strict relation `lt`. -/
private def IsDescWalk {α : Type*} {G : SimpleGraph α} (lt : α → α → Prop) :
    ∀ {a b : α}, G.Walk a b → Prop
  | _, _, .nil => True
  | a, _, .cons (v := b) _ q => lt b a ∧ IsDescWalk lt q

/-- Abstract 4-stage parent-tree and `≤ 4`-dipath cover theorem on `Option U`. -/
private lemma exists_parent_tree_and_cover [Finite W] {H : WeightedDigraph W} {α : ℝ}
    (hpos : H.IsPosWeighted) {U : Set W} {Q : SimpleGraph (Option U)}
    (stage : Option U → ℕ) (hstage_none : stage none = 0)
    (hstage_pos : ∀ v : U, 1 ≤ stage (some v) ∧ stage (some v) ≤ 4)
    (pot : U → ℝ≥0∞) (hpot_le : ∀ v : U, pot v ≤ ENNReal.ofReal α)
    (parent : U → Option U)
    (hpar_adj : ∀ v : U, Q.Adj (some v) (parent v))
    (hstage_le : ∀ v : U, stage (parent v) ≤ stage (some v))
    (hsame_stage : ∀ (v u : U), parent v = some u → stage (some u) = stage (some v) →
      ((stage (some v) = 1 ∨ stage (some v) = 3) →
        H.Adj u.1 v.1 ∧ pot u + ENNReal.ofReal (H.weight u.1 v.1) ≤ pot v) ∧
      ((stage (some v) = 2 ∨ stage (some v) = 4) →
        H.Adj v.1 u.1 ∧ pot u + ENNReal.ofReal (H.weight v.1 u.1) ≤ pot v)) :
    ∃ (T : SimpleGraph (Option U)),
      T ≤ Q ∧ T.IsTree ∧
      ∃ cover : Option U → Finset H.SimpleDipath,
        (∀ x : Option U, (cover x).card ≤ 4) ∧
        (∀ x : Option U, ∀ P ∈ cover x, P.totalWeight ≤ ENNReal.ofReal α) ∧
        (∀ (x : Option U) (p : T.Walk none x), p.IsPath →
          ∀ z : U, some z ∈ p.support → ∃ P ∈ cover x, z.1 ∈ P.verts) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype U := Fintype.ofFinite U
  -- Strict lexicographic rank on `Option U`: `(stage x, pot x)`.
  let potOpt : Option U → ℝ≥0∞
    | none => 0
    | some v => pot v
  let ltRank (a b : Option U) : Prop :=
    stage a < stage b ∨ (stage a = stage b ∧ potOpt a < potOpt b)
  have hlt_irrefl : ∀ x : Option U, ¬ ltRank x x := fun x h ↦
    h.elim (lt_irrefl _) (fun h' ↦ lt_irrefl _ h'.2)
  have hlt_trans : ∀ {a b c : Option U}, ltRank a b → ltRank b c → ltRank a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  have hpot_lt : ∀ {v u : U}, parent v = some u → stage (some u) = stage (some v) →
      pot u < pot v := by
    intro v u hpar hst
    have hnt : pot v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpot_le v)
    have h4 := hstage_pos v
    have hcases : (stage (some v) = 1 ∨ stage (some v) = 3) ∨
        (stage (some v) = 2 ∨ stage (some v) = 4) := by omega
    rcases hcases with h13 | h24
    · obtain ⟨hadj, hle⟩ := (hsame_stage v u hpar hst).1 h13
      have hwpos : 0 < ENNReal.ofReal (H.weight u.1 v.1) :=
        ENNReal.ofReal_pos.mpr (WeightedDigraph.isPosWeighted_iff.mp hpos hadj)
      have hne : pot u ≠ pot v := by
        intro heq
        rw [heq] at hle
        have hlt : pot v < pot v + ENNReal.ofReal (H.weight u.1 v.1) :=
          ENNReal.lt_add_right hnt (ne_of_gt hwpos)
        exact not_lt_of_ge hle hlt
      exact lt_of_le_of_ne (le_self_add.trans hle) hne
    · obtain ⟨hadj, hle⟩ := (hsame_stage v u hpar hst).2 h24
      have hwpos : 0 < ENNReal.ofReal (H.weight v.1 u.1) :=
        ENNReal.ofReal_pos.mpr (WeightedDigraph.isPosWeighted_iff.mp hpos hadj)
      have hne : pot u ≠ pot v := by
        intro heq
        rw [heq] at hle
        have hlt : pot v < pot v + ENNReal.ofReal (H.weight v.1 u.1) :=
          ENNReal.lt_add_right hnt (ne_of_gt hwpos)
        exact not_lt_of_ge hle hlt
      exact lt_of_le_of_ne (le_self_add.trans hle) hne
  have hpar_lt : ∀ v : U, ltRank (parent v) (some v) := by
    intro v
    rcases lt_or_eq_of_le (hstage_le v) with hlt | heq
    · exact Or.inl hlt
    · cases hp : parent v with
      | none =>
        have := (hstage_pos v).1
        rw [hp, hstage_none] at heq; omega
      | some u =>
        rw [hp] at heq
        exact Or.inr ⟨heq, hpot_lt hp heq⟩
  let rankNat (x : Option U) : ℕ := (Finset.univ.filter fun y : Option U ↦ ltRank y x).card
  have hrankNat_lt : ∀ {a b : Option U}, ltRank a b → rankNat a < rankNat b := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hlt_trans hy hab
    · have ha : a ∈ Finset.univ.filter fun y : Option U ↦ ltRank y b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [← heq, Finset.mem_filter] at ha
      exact hlt_irrefl a ha.2
  -- Define the undirected parent graph `T ≤ Q`.
  let T : SimpleGraph (Option U) :=
    { Adj := fun a b ↦
        (∃ v : U, a = some v ∧ parent v = b) ∨ (∃ v : U, b = some v ∧ parent v = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨v, rfl, hp⟩ | ⟨v, rfl, hp⟩
        · exact hlt_irrefl (some v) (hp ▸ hpar_lt v)
        · exact hlt_irrefl (some v) (hp ▸ hpar_lt v)⟩ }
  have hTle : T ≤ Q := by
    intro a b h
    rcases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact hpar_adj v
    · exact (hpar_adj v).symm
  have hpar_Tadj : ∀ v : U, T.Adj (some v) (parent v) := fun v ↦ Or.inl ⟨v, rfl, rfl⟩
  -- `T` is connected: every `x` reaches `none` by strong induction on `rankNat x`.
  have hreach_none : ∀ x : Option U, T.Reachable x none := by
    intro x
    suffices ∀ m : ℕ, ∀ y : Option U, rankNat y ≤ m → T.Reachable y none from
      this (rankNat x) x le_rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro y hy
      cases y with
      | none => exact .refl _
      | some v =>
        have hlt : rankNat (parent v) < m := lt_of_lt_of_le (hrankNat_lt (hpar_lt v)) hy
        exact (hpar_Tadj v).reachable.trans (ih (rankNat (parent v)) hlt (parent v) le_rfl)
  have hTconn : T.Connected := ⟨fun a b ↦ (hreach_none a).trans (hreach_none b).symm⟩
  -- `T` has `|U|` edges, hence `T.IsTree`.
  have hT_edges : T.edgeFinset.card = Fintype.card U := by
    have hbij : (Finset.univ : Finset U).card = T.edgeFinset.card := by
      refine Finset.card_bij (fun v _ ↦ s(some v, parent v)) ?_ ?_ ?_
      · intro v _
        rw [SimpleGraph.mem_edgeFinset]
        exact hpar_Tadj v
      · intro v₁ _ v₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Option.some.inj h1
        · exfalso
          have hlt1 := hpar_lt v₁
          have hlt2 := hpar_lt v₂
          rw [h2] at hlt1
          rw [← h1] at hlt2
          exact hlt_irrefl (some v₁) (hlt_trans hlt2 hlt1)
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          rcases he with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
          · exact ⟨v, Finset.mem_univ v, rfl⟩
          · exact ⟨v, Finset.mem_univ v, Sym2.eq_swap⟩
    simpa using hbij.symm
  have hT_tree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hTconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hce : Fintype.card T.edgeSet = T.edgeFinset.card := (Set.toFinset_card T.edgeSet).symm
    rw [hce, hT_edges, Fintype.card_option]
  -- Helper: any walk along strictly decreasing `ltRank` steps is a path.
  have hdesc_all_lt : ∀ {a b : Option U} (q : T.Walk a b), IsDescWalk ltRank q →
      ∀ z ∈ q.support.tail, ltRank z a := by
    intro a b q
    induction q with
    | nil => intro _ z hz; simp at hz
    | @cons x y c hxy q' ih =>
      rintro ⟨hxy_lt, hq'⟩ z hz
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz
      cases hs : q'.support with
      | nil => exact (SimpleGraph.Walk.support_ne_nil q' hs).elim
      | cons hd tl =>
        have hhd : hd = y := by
          have h := SimpleGraph.Walk.head_support q'
          simp only [hs, List.head_cons] at h
          exact h
        rw [hs] at hz
        rcases List.mem_cons.mp hz with rfl | htl
        · rwa [hhd]
        · have hz_tl : z ∈ q'.support.tail := by rw [hs]; exact htl
          exact hlt_trans (ih hq' z hz_tl) hxy_lt
  have hdesc_isPath : ∀ {a b : Option U} (q : T.Walk a b), IsDescWalk ltRank q → q.IsPath := by
    intro a b q
    induction q with
    | nil => intro _; exact SimpleGraph.Walk.IsPath.nil
    | @cons x y c hxy q' ih =>
      rintro ⟨hxy_lt, hq'⟩
      refine SimpleGraph.Walk.IsPath.cons (ih hq') ?_
      intro hxmem
      have hx_tl : x ∈ (SimpleGraph.Walk.cons hxy q').support.tail := by
        simpa using hxmem
      exact hlt_irrefl x (hdesc_all_lt (.cons hxy q') ⟨hxy_lt, hq'⟩ x hx_tl)
  have hdesc_append : ∀ {a b c : Option U} {q₁ : T.Walk a b} {q₂ : T.Walk b c},
      IsDescWalk ltRank q₁ → IsDescWalk ltRank q₂ → IsDescWalk ltRank (q₁.append q₂) := by
    intro a b c q₁ q₂ h1 h2
    induction q₁ with
    | nil => exact h2
    | cons _ _ ih => exact ⟨h1.1, ih h1.2 h2⟩
  -- Single-stage extraction: forward stages (`2` or `4`) vs backward stages (`1` or `3`).
  have hrun_fwd : ∀ (m : ℕ) (v : U), rankNat (some v) ≤ m →
      (stage (some v) = 2 ∨ stage (some v) = 4) →
      ∃ (endV : U) (dw : H.DWalk v.1 endV.1) (y : Option U) (q : T.Walk (some v) y),
        dw.IsPath ∧ dw.walkWeight + pot endV ≤ pot v ∧
        (∀ w ∈ dw.support, ∃ u : U, u.1 = w ∧ pot u ≤ pot v) ∧
        stage y < stage (some v) ∧ IsDescWalk ltRank q ∧
        (∀ z : U, some z ∈ q.support → z.1 ∈ dw.support ∨ some z = y) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hrank h24
      by_cases hdrop : stage (parent v) < stage (some v)
      · refine ⟨v, .nil, parent v, .cons (hpar_Tadj v) .nil,
            WeightedDigraph.DWalk.isPath_nil _, by simp, ?_, hdrop,
            ⟨hpar_lt v, trivial⟩, ?_⟩
        · intro w hw
          rw [WeightedDigraph.DWalk.support_nil, List.mem_singleton] at hw
          exact ⟨v, hw.symm, le_rfl⟩
        · intro z hz
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with h1 | h2
          · left; cases h1; exact WeightedDigraph.DWalk.start_mem_support _
          · exact Or.inr h2
      · have hst_eq : stage (parent v) = stage (some v) := by
          have := hstage_le v; omega
        cases hp : parent v with
        | none =>
          have := (hstage_pos v).1
          rw [hp, hstage_none] at hst_eq; omega
        | some u =>
          rw [hp] at hst_eq
          obtain ⟨hvu, hpot_step⟩ := (hsame_stage v u hp hst_eq).2 h24
          have hlt_u : rankNat (some u) < m :=
            lt_of_lt_of_le (hrankNat_lt (hp ▸ hpar_lt v)) hrank
          obtain ⟨endV, dw', y, q', hpath', hwt', hsup_pot', hdrop', hdesc', hcov'⟩ :=
            ih (rankNat (some u)) hlt_u u le_rfl (hst_eq.symm ▸ h24)
          have hpot_uv : pot u < pot v := hpot_lt hp hst_eq
          have hv_not_mem : v.1 ∉ dw'.support := by
            intro hvmem
            obtain ⟨w, hw_eq, hw_pot⟩ := hsup_pot' v.1 hvmem
            have hwv : w = v := Subtype.ext hw_eq
            subst hwv
            exact not_lt_of_ge hw_pot hpot_uv
          refine ⟨endV, .cons hvu dw', y, .cons (hp ▸ hpar_Tadj v) q', ?_, ?_, ?_,
            hst_eq ▸ hdrop', ⟨hp ▸ hpar_lt v, hdesc'⟩, ?_⟩
          · exact WeightedDigraph.DWalk.isPath_cons_iff.mpr ⟨hv_not_mem, hpath'⟩
          · rw [WeightedDigraph.DWalk.walkWeight_cons, add_assoc]
            calc ENNReal.ofReal (H.weight v.1 u.1) + (dw'.walkWeight + pot endV)
                ≤ ENNReal.ofReal (H.weight v.1 u.1) + pot u := add_le_add le_rfl hwt'
              _ = pot u + ENNReal.ofReal (H.weight v.1 u.1) := add_comm _ _
              _ ≤ pot v := hpot_step
          · intro w hw
            rw [WeightedDigraph.DWalk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact ⟨v, rfl, le_rfl⟩
            · obtain ⟨w', hw'_eq, hw'_pot⟩ := hsup_pot' w hw'
              exact ⟨w', hw'_eq, hw'_pot.trans (le_of_lt hpot_uv)⟩
          · intro z hz
            rcases List.mem_cons.mp hz with h1 | h2
            · left; cases h1
              rw [WeightedDigraph.DWalk.support_cons]
              exact List.mem_cons_self
            · rcases hcov' z h2 with hmem | hy
              · left; rw [WeightedDigraph.DWalk.support_cons]
                exact List.mem_cons_of_mem _ hmem
              · exact Or.inr hy
  have hrun_bwd : ∀ (m : ℕ) (v : U), rankNat (some v) ≤ m →
      (stage (some v) = 1 ∨ stage (some v) = 3) →
      ∃ (startV : U) (dw : H.DWalk startV.1 v.1) (y : Option U) (q : T.Walk (some v) y),
        dw.IsPath ∧ pot startV + dw.walkWeight ≤ pot v ∧
        (∀ w ∈ dw.support, ∃ u : U, u.1 = w ∧ pot u ≤ pot v) ∧
        stage y < stage (some v) ∧ IsDescWalk ltRank q ∧
        (∀ z : U, some z ∈ q.support → z.1 ∈ dw.support ∨ some z = y) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hrank h13
      by_cases hdrop : stage (parent v) < stage (some v)
      · refine ⟨v, .nil, parent v, .cons (hpar_Tadj v) .nil,
            WeightedDigraph.DWalk.isPath_nil _, by simp, ?_, hdrop,
            ⟨hpar_lt v, trivial⟩, ?_⟩
        · intro w hw
          rw [WeightedDigraph.DWalk.support_nil, List.mem_singleton] at hw
          exact ⟨v, hw.symm, le_rfl⟩
        · intro z hz
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with h1 | h2
          · left; cases h1; exact WeightedDigraph.DWalk.start_mem_support _
          · exact Or.inr h2
      · have hst_eq : stage (parent v) = stage (some v) := by
          have := hstage_le v; omega
        cases hp : parent v with
        | none =>
          have := (hstage_pos v).1
          rw [hp, hstage_none] at hst_eq; omega
        | some u =>
          rw [hp] at hst_eq
          obtain ⟨huv, hpot_step⟩ := (hsame_stage v u hp hst_eq).1 h13
          have hlt_u : rankNat (some u) < m :=
            lt_of_lt_of_le (hrankNat_lt (hp ▸ hpar_lt v)) hrank
          obtain ⟨startV, dw', y, q', hpath', hwt', hsup_pot', hdrop', hdesc', hcov'⟩ :=
            ih (rankNat (some u)) hlt_u u le_rfl (hst_eq.symm ▸ h13)
          have hpot_uv : pot u < pot v := hpot_lt hp hst_eq
          have hv_not_mem : v.1 ∉ dw'.support := by
            intro hvmem
            obtain ⟨w, hw_eq, hw_pot⟩ := hsup_pot' v.1 hvmem
            have hwv : w = v := Subtype.ext hw_eq
            subst hwv
            exact not_lt_of_ge hw_pot hpot_uv
          refine ⟨startV, dw'.append (.cons huv .nil), y, .cons (hp ▸ hpar_Tadj v) q', ?_, ?_,
            ?_, hst_eq ▸ hdrop', ⟨hp ▸ hpar_lt v, hdesc'⟩, ?_⟩
          · exact dwalk_append_single_isPath dw' hpath' huv hv_not_mem
          · rw [WeightedDigraph.DWalk.walkWeight_append, WeightedDigraph.DWalk.walkWeight_cons,
              WeightedDigraph.DWalk.walkWeight_nil, add_zero, ← add_assoc]
            exact (add_le_add hwt' le_rfl).trans hpot_step
          · intro w hw
            rcases WeightedDigraph.DWalk.mem_support_append_iff.mp hw with hw' | hwe
            · obtain ⟨w', hw'_eq, hw'_pot⟩ := hsup_pot' w hw'
              exact ⟨w', hw'_eq, hw'_pot.trans (le_of_lt hpot_uv)⟩
            · simp only [WeightedDigraph.DWalk.support_cons, WeightedDigraph.DWalk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hwe
              rcases hwe with rfl | rfl
              · exact ⟨u, rfl, le_of_lt hpot_uv⟩
              · exact ⟨v, rfl, le_rfl⟩
          · intro z hz
            rcases List.mem_cons.mp hz with h1 | h2
            · left; cases h1
              exact WeightedDigraph.DWalk.mem_support_append_iff.mpr
                (Or.inr (by simp [WeightedDigraph.DWalk.support_cons,
                  WeightedDigraph.DWalk.support_nil]))
            · rcases hcov' z h2 with hmem | hy
              · exact Or.inl (WeightedDigraph.DWalk.mem_support_append_iff.mpr (Or.inl hmem))
              · exact Or.inr hy
  -- Combine up to `st` stages by induction on `st = 0, 1, 2, 3, 4`.
  have hcover_stage : ∀ (st : ℕ) (x : Option U), stage x ≤ st →
      ∃ (S : Finset H.SimpleDipath) (q : T.Walk x none),
        S.card ≤ st ∧ (∀ P ∈ S, P.totalWeight ≤ ENNReal.ofReal α) ∧
        IsDescWalk ltRank q ∧
        (∀ z : U, some z ∈ q.support → ∃ P ∈ S, z.1 ∈ P.verts) := by
    intro st
    induction st with
    | zero =>
      intro x hx
      cases x with
      | none =>
        refine ⟨∅, .nil, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim, trivial, fun z hz ↦ ?_⟩
        simp at hz
      | some v =>
        have := (hstage_pos v).1; omega
    | succ st ih =>
      intro x hx
      by_cases hle : stage x ≤ st
      · obtain ⟨S, q, hcard, hwt, hdesc, hcov⟩ := ih x hle
        exact ⟨S, q, hcard.trans (Nat.le_succ st), hwt, hdesc, hcov⟩
      · have hst_eq : stage x = st + 1 := by omega
        cases x with
        | none => rw [hstage_none] at hst_eq; omega
        | some v =>
          have h4 := hstage_pos v
          have hrun_any : ∃ (P : H.SimpleDipath) (y : Option U) (q₁ : T.Walk (some v) y),
              P.totalWeight ≤ ENNReal.ofReal α ∧ stage y ≤ st ∧ IsDescWalk ltRank q₁ ∧
              (∀ z : U, some z ∈ q₁.support → z.1 ∈ P.verts ∨ some z = y) := by
            have hcases : (stage (some v) = 1 ∨ stage (some v) = 3) ∨
                (stage (some v) = 2 ∨ stage (some v) = 4) := by omega
            rcases hcases with h13 | h24
            · obtain ⟨startV, dw, y, q₁, hpath, hwt, _, hdrop, hdesc, hcov⟩ :=
                hrun_bwd (rankNat (some v)) v le_rfl h13
              let P : H.SimpleDipath := WeightedDigraph.SimpleDipath.ofDWalk dw hpath
              have hPwt : P.totalWeight ≤ ENNReal.ofReal α := by
                rw [WeightedDigraph.SimpleDipath.totalWeight_eq,
                  WeightedDigraph.SimpleDipath.ofDWalk_verts,
                  WeightedDigraph.listWeight_ofDWalk dw]
                exact (le_add_self.trans hwt).trans (hpot_le v)
              refine ⟨P, y, q₁, hPwt, by omega, hdesc, fun z hz ↦ ?_⟩
              simpa [P] using hcov z hz
            · obtain ⟨endV, dw, y, q₁, hpath, hwt, _, hdrop, hdesc, hcov⟩ :=
                hrun_fwd (rankNat (some v)) v le_rfl h24
              let P : H.SimpleDipath := WeightedDigraph.SimpleDipath.ofDWalk dw hpath
              have hPwt : P.totalWeight ≤ ENNReal.ofReal α := by
                rw [WeightedDigraph.SimpleDipath.totalWeight_eq,
                  WeightedDigraph.SimpleDipath.ofDWalk_verts,
                  WeightedDigraph.listWeight_ofDWalk dw]
                exact (le_self_add.trans hwt).trans (hpot_le v)
              refine ⟨P, y, q₁, hPwt, by omega, hdesc, fun z hz ↦ ?_⟩
              simpa [P] using hcov z hz
          obtain ⟨P, y, q₁, hPwt, hy_le, hdesc₁, hcov₁⟩ := hrun_any
          obtain ⟨S', q₂, hcard', hwt', hdesc₂, hcov₂⟩ := ih y hy_le
          refine ⟨insert P S', q₁.append q₂, ?_, ?_, hdesc_append hdesc₁ hdesc₂, ?_⟩
          · exact (Finset.card_insert_le P S').trans (Nat.succ_le_succ hcard')
          · intro Q' hQ'
            rcases Finset.mem_insert.mp hQ' with rfl | hmem
            · exact hPwt
            · exact hwt' Q' hmem
          · intro z hz
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
            rcases hz with h1 | h2
            · rcases hcov₁ z h1 with hzP | hzy
              · exact ⟨P, Finset.mem_insert_self _ _, hzP⟩
              · obtain ⟨Q', hQ', hzQ⟩ := hcov₂ z (hzy ▸ q₂.start_mem_support)
                exact ⟨Q', Finset.mem_insert_of_mem hQ', hzQ⟩
            · obtain ⟨Q', hQ', hzQ⟩ := hcov₂ z (List.mem_of_mem_tail h2)
              exact ⟨Q', Finset.mem_insert_of_mem hQ', hzQ⟩
  have hcover_all : ∀ x : Option U, ∃ (S : Finset H.SimpleDipath) (q : T.Walk x none),
      S.card ≤ 4 ∧ (∀ P ∈ S, P.totalWeight ≤ ENNReal.ofReal α) ∧
      q.IsPath ∧ (∀ z : U, some z ∈ q.support → ∃ P ∈ S, z.1 ∈ P.verts) := by
    intro x
    have hx4 : stage x ≤ 4 := by
      cases x with
      | none => rw [hstage_none]; omega
      | some v => exact (hstage_pos v).2
    obtain ⟨S, q, hcard, hwt, hdesc, hcov⟩ := hcover_stage 4 x hx4
    exact ⟨S, q, hcard, hwt, hdesc_isPath q hdesc, hcov⟩
  choose cover qOf hcard_cov hwt_cov hpath_cov hmem_cov using hcover_all
  refine ⟨T, hTle, hT_tree, cover, hcard_cov, hwt_cov, fun x p hp z hz ↦ ?_⟩
  have hp_eq : p = (qOf x).reverse :=
    (hT_tree.existsUnique_path none x).unique hp (hpath_cov x).reverse
  rw [hp_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
  exact hmem_cov x z hz

/-- Build the 4-stage shortest-path spanning tree `T_m ≤ Q_m` on `Option (L_{m+1} ∪ L_{m+2})`
together with a `≤ 4`-dipath cover of every root-to-vertex tree path. -/
private lemma exists_four_stage_tree [Finite W] {H : WeightedDigraph W} {r₀ : W} {α : ℝ}
    (hpos : H.IsPosWeighted) (m : ℕ) :
    let R := lPrev H r₀ α (m + 1)
    let U := lLayer H r₀ α (m + 1) ∪ lLayer H r₀ α (m + 2)
    let Q := contractGraph H.underlyingGraph R U
    ∃ (T : SimpleGraph (Option U)),
      T ≤ Q ∧ T.IsTree ∧
      ∃ cover : Option U → Finset H.SimpleDipath,
        (∀ x : Option U, (cover x).card ≤ 4) ∧
        (∀ x : Option U, ∀ P ∈ cover x, P.totalWeight ≤ ENNReal.ofReal α) ∧
        (∀ (x : Option U) (p : T.Walk none x), p.IsPath →
          ∀ z : U, some z ∈ p.support → ∃ P ∈ cover x, z.1 ∈ P.verts) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  intro R U Q
  let F1 := lFwd H r₀ α (m + 1)
  let B1 := lBwd H r₀ α (m + 1)
  let F2 := lFwd H r₀ α (m + 2)
  let B2 := lBwd H r₀ α (m + 2)
  let Cm : Set W := (lPrev H r₀ α m)ᶜ
  let Cm1 : Set W := (lPrev H r₀ α (m + 1))ᶜ
  let stage : Option U → ℕ
    | none => 0
    | some v =>
      if v.1 ∈ F1 then 1
      else if v.1 ∈ B1 then 2
      else if v.1 ∈ F2 then 3
      else 4
  have hstage_spec : ∀ v : U,
      (stage (some v) = 1 ↔ v.1 ∈ F1) ∧
      (stage (some v) = 2 ↔ v.1 ∈ B1) ∧
      (stage (some v) = 3 ↔ v.1 ∈ F2) ∧
      (stage (some v) = 4 ↔ v.1 ∈ B2) := by
    intro v
    have hdisj12 : Disjoint (lLayer H r₀ α (m + 1)) (lLayer H r₀ α (m + 2)) :=
      lLayer_pairwise_disjoint H r₀ α (by omega)
    have hdisjF1B1 : Disjoint F1 B1 := lFwd_disjoint_lBwd H r₀ α (m + 1)
    have hdisjF2B2 : Disjoint F2 B2 := lFwd_disjoint_lBwd H r₀ α (m + 2)
    have hmem : v.1 ∈ F1 ∨ v.1 ∈ B1 ∨ v.1 ∈ F2 ∨ v.1 ∈ B2 := by
      rcases v.2 with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [stage]; split_ifs <;> simp_all
    · simp only [stage]
      split_ifs with h1 h2
      · exact ⟨by omega, fun hb ↦ (Set.disjoint_left.mp hdisjF1B1 h1 hb).elim⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
      · exact ⟨by omega, fun hb ↦ (h2 hb).elim⟩
      · exact ⟨by omega, fun hb ↦ (h2 hb).elim⟩
    · simp only [stage]
      split_ifs with h1 h2 h3
      · exact ⟨by omega, fun hf2 ↦ (Set.disjoint_left.mp hdisj12 (Or.inl h1) (Or.inl hf2)).elim⟩
      · exact ⟨by omega, fun hf2 ↦ (Set.disjoint_left.mp hdisj12 (Or.inr h2) (Or.inl hf2)).elim⟩
      · exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
      · exact ⟨by omega, fun hf2 ↦ (h3 hf2).elim⟩
    · simp only [stage]
      split_ifs with h1 h2 h3
      · exact ⟨by omega, fun hb2 ↦ (Set.disjoint_left.mp hdisj12 (Or.inl h1) (Or.inr hb2)).elim⟩
      · exact ⟨by omega, fun hb2 ↦ (Set.disjoint_left.mp hdisj12 (Or.inr h2) (Or.inr hb2)).elim⟩
      · exact ⟨by omega, fun hb2 ↦ (Set.disjoint_left.mp hdisjF2B2 h3 hb2).elim⟩
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        rcases hmem with h | h | h | h
        · exact (h1 h).elim
        · exact (h2 h).elim
        · exact (h3 h).elim
        · exact h
  let Hm := H.induce Cm
  let Hm1 := H.induce Cm1
  let pot (v : U) : ℝ≥0∞ :=
    if h1 : v.1 ∈ F1 then
      ⨅ (x : Cm) (_ : x.1 ∈ lLayer H r₀ α m),
        Hm.dist x ⟨v.1, fun hp ↦ h1.1 (lPrev_mono H r₀ α (Nat.le_succ m) hp)⟩
    else if h2 : v.1 ∈ B1 then
      ⨅ (x : Cm) (_ : x.1 ∈ lLayer H r₀ α m),
        Hm.dist ⟨v.1, fun hp ↦ h2.1 (lPrev_mono H r₀ α (Nat.le_succ m) hp)⟩ x
    else if h3 : v.1 ∈ F2 then
      ⨅ (x : Cm1) (_ : x.1 ∈ lLayer H r₀ α (m + 1)),
        Hm1.dist x ⟨v.1, fun hp ↦ h3.1 (lPrev_mono H r₀ α (Nat.le_succ _) hp)⟩
    else
      ⨅ (x : Cm1) (_ : x.1 ∈ lLayer H r₀ α (m + 1)),
        Hm1.dist ⟨v.1, fun hp ↦
          Set.disjoint_left.mp (lLayer_disjoint_lPrev H r₀ α (m + 2))
            (lPrev_mono H r₀ α (Nat.le_succ _) hp)
            (by rcases v.2 with hL | hL
                · rcases hL with hF | hB
                  · exact (h1 hF).elim
                  · exact (h2 hB).elim
                · exact hL)⟩ x
  have hfin_iInf : ∀ {ι : Type _} [Fintype ι] (S : Set ι) (f : ι → ℝ≥0∞),
      S.Nonempty → ∃ x ∈ S, f x = ⨅ (y : ι) (_ : y ∈ S), f y := by
    intro ι _ S f hSne
    let sFin : Finset ι := Finset.univ.filter fun y ↦ y ∈ S
    have hsne : sFin.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hSne
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image sFin f hsne
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
    refine ⟨x, hxS, le_antisymm ?_ (iInf₂_le x hxS)⟩
    refine le_iInf₂ fun y hy ↦ hxmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hparent_ex : ∀ v : U, ∃ par : Option U,
      Q.Adj (some v) par ∧
      pot v ≤ ENNReal.ofReal α ∧
      stage par ≤ stage (some v) ∧
      (∀ u : U, par = some u → stage (some u) = stage (some v) →
        ((stage (some v) = 1 ∨ stage (some v) = 3) →
          H.Adj u.1 v.1 ∧ pot u + ENNReal.ofReal (H.weight u.1 v.1) ≤ pot v) ∧
        ((stage (some v) = 2 ∨ stage (some v) = 4) →
          H.Adj v.1 u.1 ∧ pot u + ENNReal.ofReal (H.weight v.1 u.1) ≤ pot v)) := by
    intro v
    by_cases h1 : v.1 ∈ F1
    · have hst : stage (some v) = 1 := (hstage_spec v).1.mpr h1
      have hv_not_m : v.1 ∈ Cm := fun hp ↦ h1.1 (lPrev_mono H r₀ α (Nat.le_succ m) hp)
      have hSne : {x : Cm | x.1 ∈ lLayer H r₀ α m}.Nonempty := by
        rcases h1.2 with ⟨x, hxL, hx_not, _, _⟩
        exact ⟨⟨x, hx_not⟩, hxL⟩
      obtain ⟨x, hxL, hxmin⟩ := hfin_iInf {x : Cm | x.1 ∈ lLayer H r₀ α m}
        (fun x ↦ Hm.dist x ⟨v.1, hv_not_m⟩) hSne
      have hpot_eq : pot v = Hm.dist x ⟨v.1, hv_not_m⟩ := by
        simp only [pot, h1, ↓reduceDIte]; exact hxmin.symm
      have hpot_le : pot v ≤ ENNReal.ofReal α := by
        rcases h1.2 with ⟨x', hx'L, hx'_not, hv'_not, hdist'⟩
        simp only [pot, h1, ↓reduceDIte]
        exact (iInf₂_le (⟨x', hx'_not⟩ : Cm) hx'L).trans hdist'
      have hreach : Hm.Reachable x ⟨v.1, hv_not_m⟩ :=
        WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (hpot_eq ▸ hpot_le))
      obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
      have hlen : 0 < p.length := by
        cases p with
        | nil => exact (h1.1 (lLayer_sub_lPrev_succ H r₀ α m hxL)).elim
        | cons _ _ => simp
      obtain ⟨a, q', hav, hwt_split⟩ := dwalk_exists_last_edge p hlen
      have havH : H.Adj a.1 v.1 := WeightedDigraph.induce_adj.mp hav
      by_cases haR : a.1 ∈ R
      · refine ⟨none, (contractGraph_adj_some_none v).mpr ⟨a.1, haR,
            WeightedDigraph.underlyingGraph_adj.mpr (Or.inr havH)⟩,
          hpot_le, by simp [stage], fun _ h _ ↦ by cases h⟩
      · have haF1 : a.1 ∈ F1 := by
          refine ⟨haR, x.1, hxL, x.2, a.2, ?_⟩
          calc Hm.dist x a ≤ q'.walkWeight := Hm.dist_le_walkWeight q'
            _ ≤ q'.walkWeight + ENNReal.ofReal (Hm.weight a ⟨v.1, hv_not_m⟩) := le_self_add
            _ = Hm.dist x ⟨v.1, hv_not_m⟩ := hwt_split.symm.trans hp_wt
            _ = pot v := hpot_eq.symm
            _ ≤ ENNReal.ofReal α := hpot_le
        let aU : U := ⟨a.1, Or.inl (Or.inl haF1)⟩
        refine ⟨some aU, (contractGraph_adj_some_some v aU).mpr
            (WeightedDigraph.underlyingGraph_adj.mpr (Or.inr havH)), hpot_le,
          by rw [hst, (hstage_spec aU).1.mpr haF1], fun u hu _ ↦ ?_⟩
        cases hu
        refine ⟨fun _ ↦ ⟨havH, ?_⟩, fun h24 ↦ by omega⟩
        have hpot_a : pot aU ≤ Hm.dist x a := by
          simp only [pot, aU, haF1, ↓reduceDIte]
          exact iInf₂_le x hxL
        calc pot aU + ENNReal.ofReal (H.weight a.1 v.1)
            ≤ Hm.dist x a + ENNReal.ofReal (Hm.weight a ⟨v.1, hv_not_m⟩) := by
              rw [WeightedDigraph.induce_weight]; exact add_le_add hpot_a le_rfl
          _ ≤ q'.walkWeight + ENNReal.ofReal (Hm.weight a ⟨v.1, hv_not_m⟩) :=
              add_le_add (Hm.dist_le_walkWeight q') le_rfl
          _ = pot v := hwt_split.symm.trans (hp_wt.trans hpot_eq.symm)
    · by_cases h2 : v.1 ∈ B1
      · have hst : stage (some v) = 2 := (hstage_spec v).2.1.mpr h2
        have hv_not_m : v.1 ∈ Cm := fun hp ↦ h2.1 (lPrev_mono H r₀ α (Nat.le_succ m) hp)
        have hSne : {x : Cm | x.1 ∈ lLayer H r₀ α m}.Nonempty := by
          rcases h2.2.2 with ⟨x, hxL, hx_not, _, _⟩
          exact ⟨⟨x, hx_not⟩, hxL⟩
        obtain ⟨x, hxL, hxmin⟩ := hfin_iInf {x : Cm | x.1 ∈ lLayer H r₀ α m}
          (fun x ↦ Hm.dist ⟨v.1, hv_not_m⟩ x) hSne
        have hpot_eq : pot v = Hm.dist ⟨v.1, hv_not_m⟩ x := by
          simp only [pot, h1, h2, ↓reduceDIte]; exact hxmin.symm
        have hpot_le : pot v ≤ ENNReal.ofReal α := by
          rcases h2.2.2 with ⟨x', hx'L, hx'_not, hv'_not, hdist'⟩
          simp only [pot, h1, h2, ↓reduceDIte]
          exact (iInf₂_le (⟨x', hx'_not⟩ : Cm) hx'L).trans hdist'
        have hreach : Hm.Reachable ⟨v.1, hv_not_m⟩ x :=
          WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (hpot_eq ▸ hpot_le))
        obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
        cases p with
        | nil => exact (h2.1 (lLayer_sub_lPrev_succ H r₀ α m hxL)).elim
        | @cons _ b _ hvb q' =>
          have hvbH : H.Adj v.1 b.1 := WeightedDigraph.induce_adj.mp hvb
          by_cases hbR : b.1 ∈ R
          · refine ⟨none, (contractGraph_adj_some_none v).mpr ⟨b.1, hbR,
                WeightedDigraph.underlyingGraph_adj.mpr (Or.inl hvbH)⟩,
              hpot_le, by simp [stage], fun _ h _ ↦ by cases h⟩
          · by_cases hbF1 : b.1 ∈ F1
            · let bU : U := ⟨b.1, Or.inl (Or.inl hbF1)⟩
              have hstb : stage (some bU) = 1 := (hstage_spec bU).1.mpr hbF1
              refine ⟨some bU, (contractGraph_adj_some_some v bU).mpr
                  (WeightedDigraph.underlyingGraph_adj.mpr (Or.inl hvbH)), hpot_le,
                by rw [hst, hstb]; omega, fun u hu hst' ↦ by cases hu; omega⟩
            · have hbB1 : b.1 ∈ B1 := by
                refine ⟨hbR, hbF1, x.1, hxL, x.2, b.2, ?_⟩
                calc Hm.dist b x ≤ q'.walkWeight := Hm.dist_le_walkWeight q'
                  _ ≤ ENNReal.ofReal (Hm.weight ⟨v.1, hv_not_m⟩ b) + q'.walkWeight := le_add_self
                  _ = Hm.dist ⟨v.1, hv_not_m⟩ x := by
                      rw [← WeightedDigraph.DWalk.walkWeight_cons hvb, hp_wt]
                  _ = pot v := hpot_eq.symm
                  _ ≤ ENNReal.ofReal α := hpot_le
              let bU : U := ⟨b.1, Or.inl (Or.inr hbB1)⟩
              refine ⟨some bU, (contractGraph_adj_some_some v bU).mpr
                  (WeightedDigraph.underlyingGraph_adj.mpr (Or.inl hvbH)), hpot_le,
                by rw [hst, (hstage_spec bU).2.1.mpr hbB1], fun u hu _ ↦ ?_⟩
              cases hu
              refine ⟨fun h13 ↦ by omega, fun _ ↦ ⟨hvbH, ?_⟩⟩
              have hpot_b : pot bU ≤ Hm.dist b x := by
                simp only [pot, bU, hbF1, hbB1, ↓reduceDIte]
                exact iInf₂_le x hxL
              calc pot bU + ENNReal.ofReal (H.weight v.1 b.1)
                  ≤ Hm.dist b x + ENNReal.ofReal (Hm.weight ⟨v.1, hv_not_m⟩ b) := by
                    rw [WeightedDigraph.induce_weight]; exact add_le_add hpot_b le_rfl
                _ ≤ q'.walkWeight + ENNReal.ofReal (Hm.weight ⟨v.1, hv_not_m⟩ b) :=
                    add_le_add (Hm.dist_le_walkWeight q') le_rfl
                _ = pot v := by
                    rw [add_comm, ← WeightedDigraph.DWalk.walkWeight_cons hvb, hp_wt, hpot_eq]
      · by_cases h3 : v.1 ∈ F2
        · have hst : stage (some v) = 3 := (hstage_spec v).2.2.1.mpr h3
          have hv_not_m1 : v.1 ∈ Cm1 := fun hp ↦ h3.1 (lPrev_mono H r₀ α (Nat.le_succ _) hp)
          have hSne : {x : Cm1 | x.1 ∈ lLayer H r₀ α (m + 1)}.Nonempty := by
            rcases h3.2 with ⟨x, hxL, hx_not, _, _⟩
            exact ⟨⟨x, hx_not⟩, hxL⟩
          obtain ⟨x, hxL, hxmin⟩ := hfin_iInf {x : Cm1 | x.1 ∈ lLayer H r₀ α (m + 1)}
            (fun x ↦ Hm1.dist x ⟨v.1, hv_not_m1⟩) hSne
          have hpot_eq : pot v = Hm1.dist x ⟨v.1, hv_not_m1⟩ := by
            simp only [pot, h1, h2, h3, ↓reduceDIte]; exact hxmin.symm
          have hpot_le : pot v ≤ ENNReal.ofReal α := by
            rcases h3.2 with ⟨x', hx'L, hx'_not, hv'_not, hdist'⟩
            simp only [pot, h1, h2, h3, ↓reduceDIte]
            exact (iInf₂_le (⟨x', hx'_not⟩ : Cm1) hx'L).trans hdist'
          have hreach : Hm1.Reachable x ⟨v.1, hv_not_m1⟩ :=
            WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
              (hpot_eq ▸ hpot_le))
          obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
          have hlen : 0 < p.length := by
            cases p with
            | nil => exact (h3.1 (lLayer_sub_lPrev_succ H r₀ α (m + 1) hxL)).elim
            | cons _ _ => simp
          obtain ⟨a, q', hav, hwt_split⟩ := dwalk_exists_last_edge p hlen
          have havH : H.Adj a.1 v.1 := WeightedDigraph.induce_adj.mp hav
          by_cases haP : a.1 ∈ lPrev H r₀ α (m + 2)
          · have haL1 : a.1 ∈ lLayer H r₀ α (m + 1) := by
              rw [lPrev_succ] at haP
              exact haP.resolve_left a.2
            let aU : U := ⟨a.1, Or.inl haL1⟩
            have hsta : stage (some aU) ≤ 2 := by
              rcases haL1 with haF | haB
              · rw [(hstage_spec aU).1.mpr haF]; omega
              · rw [(hstage_spec aU).2.1.mpr haB]
            refine ⟨some aU, (contractGraph_adj_some_some v aU).mpr
                (WeightedDigraph.underlyingGraph_adj.mpr (Or.inr havH)), hpot_le,
              by rw [hst]; omega, fun u hu hst' ↦ by cases hu; omega⟩
          · have haF2 : a.1 ∈ F2 := by
              refine ⟨haP, x.1, hxL, x.2, a.2, ?_⟩
              calc Hm1.dist x a ≤ q'.walkWeight := Hm1.dist_le_walkWeight q'
                _ ≤ q'.walkWeight + ENNReal.ofReal (Hm1.weight a ⟨v.1, hv_not_m1⟩) := le_self_add
                _ = Hm1.dist x ⟨v.1, hv_not_m1⟩ := hwt_split.symm.trans hp_wt
                _ = pot v := hpot_eq.symm
                _ ≤ ENNReal.ofReal α := hpot_le
            have ha_notF1 : a.1 ∉ F1 := fun h ↦
              haP (lLayer_sub_lPrev_succ H r₀ α (m + 1) (Or.inl h))
            have ha_notB1 : a.1 ∉ B1 := fun h ↦
              haP (lLayer_sub_lPrev_succ H r₀ α (m + 1) (Or.inr h))
            let aU : U := ⟨a.1, Or.inr (Or.inl haF2)⟩
            refine ⟨some aU, (contractGraph_adj_some_some v aU).mpr
                (WeightedDigraph.underlyingGraph_adj.mpr (Or.inr havH)), hpot_le,
              by rw [hst, (hstage_spec aU).2.2.1.mpr haF2], fun u hu _ ↦ ?_⟩
            cases hu
            refine ⟨fun _ ↦ ⟨havH, ?_⟩, fun h24 ↦ by omega⟩
            have hpot_a : pot aU ≤ Hm1.dist x a := by
              simp only [pot, aU, ha_notF1, ha_notB1, haF2, ↓reduceDIte]
              exact iInf₂_le x hxL
            calc pot aU + ENNReal.ofReal (H.weight a.1 v.1)
                ≤ Hm1.dist x a + ENNReal.ofReal (Hm1.weight a ⟨v.1, hv_not_m1⟩) := by
                  rw [WeightedDigraph.induce_weight]; exact add_le_add hpot_a le_rfl
              _ ≤ q'.walkWeight + ENNReal.ofReal (Hm1.weight a ⟨v.1, hv_not_m1⟩) :=
                  add_le_add (Hm1.dist_le_walkWeight q') le_rfl
              _ = pot v := hwt_split.symm.trans (hp_wt.trans hpot_eq.symm)
        · have h4 : v.1 ∈ B2 := by
            rcases v.2 with (hF | hB) | (hF | hB)
            · exact (h1 hF).elim
            · exact (h2 hB).elim
            · exact (h3 hF).elim
            · exact hB
          have hst : stage (some v) = 4 := (hstage_spec v).2.2.2.mpr h4
          have hv_not_m1 : v.1 ∈ Cm1 := fun hp ↦ h4.1 (lPrev_mono H r₀ α (Nat.le_succ _) hp)
          have hSne : {x : Cm1 | x.1 ∈ lLayer H r₀ α (m + 1)}.Nonempty := by
            rcases h4.2.2 with ⟨x, hxL, hx_not, _, _⟩
            exact ⟨⟨x, hx_not⟩, hxL⟩
          obtain ⟨x, hxL, hxmin⟩ := hfin_iInf {x : Cm1 | x.1 ∈ lLayer H r₀ α (m + 1)}
            (fun x ↦ Hm1.dist ⟨v.1, hv_not_m1⟩ x) hSne
          have hpot_eq : pot v = Hm1.dist ⟨v.1, hv_not_m1⟩ x := by
            simp only [pot, h1, h2, h3, ↓reduceDIte]; exact hxmin.symm
          have hpot_le : pot v ≤ ENNReal.ofReal α := by
            rcases h4.2.2 with ⟨x', hx'L, hx'_not, hv'_not, hdist'⟩
            simp only [pot, h1, h2, h3, ↓reduceDIte]
            exact (iInf₂_le (⟨x', hx'_not⟩ : Cm1) hx'L).trans hdist'
          have hreach : Hm1.Reachable ⟨v.1, hv_not_m1⟩ x :=
            WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
              (hpot_eq ▸ hpot_le))
          obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
          cases p with
          | nil => exact (h4.1 (lLayer_sub_lPrev_succ H r₀ α (m + 1) hxL)).elim
          | @cons _ b _ hvb q' =>
            have hvbH : H.Adj v.1 b.1 := WeightedDigraph.induce_adj.mp hvb
            by_cases hbP : b.1 ∈ lPrev H r₀ α (m + 2)
            · have hbL1 : b.1 ∈ lLayer H r₀ α (m + 1) := by
                rw [lPrev_succ] at hbP; exact hbP.resolve_left b.2
              let bU : U := ⟨b.1, Or.inl hbL1⟩
              have hstb : stage (some bU) ≤ 2 := by
                rcases hbL1 with hbF | hbB
                · rw [(hstage_spec bU).1.mpr hbF]; omega
                · rw [(hstage_spec bU).2.1.mpr hbB]
              refine ⟨some bU, (contractGraph_adj_some_some v bU).mpr
                  (WeightedDigraph.underlyingGraph_adj.mpr (Or.inl hvbH)), hpot_le,
                by rw [hst]; omega, fun u hu hst' ↦ by cases hu; omega⟩
            · by_cases hbF2 : b.1 ∈ F2
              · let bU : U := ⟨b.1, Or.inr (Or.inl hbF2)⟩
                have hstb : stage (some bU) = 3 := (hstage_spec bU).2.2.1.mpr hbF2
                refine ⟨some bU, (contractGraph_adj_some_some v bU).mpr
                    (WeightedDigraph.underlyingGraph_adj.mpr (Or.inl hvbH)), hpot_le,
                  by rw [hst, hstb]; omega, fun u hu hst' ↦ by cases hu; omega⟩
              · have hbB2 : b.1 ∈ B2 := by
                  refine ⟨hbP, hbF2, x.1, hxL, x.2, b.2, ?_⟩
                  calc Hm1.dist b x ≤ q'.walkWeight := Hm1.dist_le_walkWeight q'
                    _ ≤ ENNReal.ofReal (Hm1.weight ⟨v.1, hv_not_m1⟩ b) + q'.walkWeight :=
                        le_add_self
                    _ = Hm1.dist ⟨v.1, hv_not_m1⟩ x := by
                        rw [← WeightedDigraph.DWalk.walkWeight_cons hvb, hp_wt]
                    _ = pot v := hpot_eq.symm
                    _ ≤ ENNReal.ofReal α := hpot_le
                have hb_notF1 : b.1 ∉ F1 := fun h ↦
                  hbP (lLayer_sub_lPrev_succ H r₀ α (m + 1) (Or.inl h))
                have hb_notB1 : b.1 ∉ B1 := fun h ↦
                  hbP (lLayer_sub_lPrev_succ H r₀ α (m + 1) (Or.inr h))
                let bU : U := ⟨b.1, Or.inr (Or.inr hbB2)⟩
                refine ⟨some bU, (contractGraph_adj_some_some v bU).mpr
                    (WeightedDigraph.underlyingGraph_adj.mpr (Or.inl hvbH)), hpot_le,
                  by rw [hst, (hstage_spec bU).2.2.2.mpr hbB2], fun u hu _ ↦ ?_⟩
                cases hu
                refine ⟨fun h13 ↦ by omega, fun _ ↦ ⟨hvbH, ?_⟩⟩
                have hpot_b : pot bU ≤ Hm1.dist b x := by
                  simp only [pot, bU, hb_notF1, hb_notB1, hbF2, ↓reduceDIte]
                  exact iInf₂_le x hxL
                calc pot bU + ENNReal.ofReal (H.weight v.1 b.1)
                    ≤ Hm1.dist b x + ENNReal.ofReal (Hm1.weight ⟨v.1, hv_not_m1⟩ b) := by
                      rw [WeightedDigraph.induce_weight]; exact add_le_add hpot_b le_rfl
                  _ ≤ q'.walkWeight + ENNReal.ofReal (Hm1.weight ⟨v.1, hv_not_m1⟩ b) :=
                      add_le_add (Hm1.dist_le_walkWeight q') le_rfl
                  _ = pot v := by
                      rw [add_comm, ← WeightedDigraph.DWalk.walkWeight_cons hvb, hp_wt, hpot_eq]
  choose parent hpar_adj hpot_le hstage_le hsame_stage using hparent_ex
  have hstage_pos : ∀ v : U, 1 ≤ stage (some v) ∧ stage (some v) ≤ 4 := fun v ↦ by
    simp only [stage]; split_ifs <;> omega
  exact exists_parent_tree_and_cover hpos stage rfl hstage_pos pot hpot_le parent
    hpar_adj hstage_le hsame_stage

/-- **Layer Decomposition Theorem for Connected Planar Digraphs at Scale `α`**:
For any finite connected positively weighted planar digraph `H` with all edge weights `≤ α` and
root `r₀`, produces `|W|` contraction layers `(U_m, Q_m, T_m, cover_m)` where each vertex `v` lies
in at most `2` layers, each `Q_m` is Wagner-planar with spanning tree `T_m ≤ Q_m` whose root paths
are covered by `≤ 4` simple dipaths of weight `≤ α`, and every directed walk of weight `≤ α`
either visits `r₀` or lies entirely inside some `U_m`. -/
theorem exists_layer_decomposition [Fintype W] {H : WeightedDigraph W} {r₀ : W} {α : ℝ}
    (hpos : H.IsPosWeighted) (hP : H.IsPlanar)
    (hwt_le : ∀ ⦃u v : W⦄, H.Adj u v → H.weight u v ≤ α)
    (hconn : H.underlyingGraph.Connected) :
    ∃ (U : Fin (Fintype.card W) → Set W)
      (Q T : (m : Fin (Fintype.card W)) → SimpleGraph (Option (U m)))
      (cover : (m : Fin (Fintype.card W)) → Option (U m) → Finset H.SimpleDipath),
      (∀ m, (Q m).IsWagnerPlanar) ∧
      (∀ m, T m ≤ Q m) ∧
      (∀ m, (T m).IsTree) ∧
      (∀ (m : Fin (Fintype.card W)) (x y : U m),
        H.underlyingGraph.Adj x.1 y.1 → (Q m).Adj (some x) (some y)) ∧
      (∀ m x, (cover m x).card ≤ 4) ∧
      (∀ m x, ∀ P ∈ cover m x, P.totalWeight ≤ ENNReal.ofReal α) ∧
      (∀ m (x : Option (U m)) (p : (T m).Walk none x), p.IsPath →
        ∀ z : U m, some z ∈ p.support → ∃ P ∈ cover m x, z.1 ∈ P.verts) ∧
      (∀ v : W, ({m : Fin (Fintype.card W) | v ∈ U m}).ncard ≤ 2) ∧
      (∀ {u v : W} (p : H.DWalk u v), p.walkWeight ≤ ENNReal.ofReal α →
        r₀ ∈ p.support ∨ ∃ m : Fin (Fintype.card W), ∀ z ∈ p.support, z ∈ U m) := by
  classical
  let U : Fin (Fintype.card W) → Set W := fun m ↦
    lLayer H r₀ α (m.1 + 1) ∪ lLayer H r₀ α (m.1 + 2)
  let Q : (m : Fin (Fintype.card W)) → SimpleGraph (Option (U m)) := fun m ↦
    contractGraph H.underlyingGraph (lPrev H r₀ α (m.1 + 1)) (U m)
  have hQ_planar : ∀ m, (Q m).IsWagnerPlanar := fun m ↦ by
    refine contractGraph_isWagnerPlanar (WeightedDigraph.isPlanar_iff.mp hP)
      ⟨r₀, r0_mem_lPrev_succ H r₀ α m.1⟩ (lPrev_succ_connected m.1) ?_
    rw [Set.disjoint_union_right]
    exact ⟨lLayer_disjoint_lPrev H r₀ α (m.1 + 1),
      (lLayer_disjoint_lPrev H r₀ α (m.1 + 2)).mono_left (lPrev_mono H r₀ α (Nat.le_succ _))⟩
  have hexT : ∀ m : Fin (Fintype.card W),
      ∃ (Tm : SimpleGraph (Option (U m))),
        Tm ≤ Q m ∧ Tm.IsTree ∧
        ∃ cov : Option (U m) → Finset H.SimpleDipath,
          (∀ x, (cov x).card ≤ 4) ∧
          (∀ x, ∀ P ∈ cov x, P.totalWeight ≤ ENNReal.ofReal α) ∧
          (∀ (x : Option (U m)) (p : Tm.Walk none x), p.IsPath →
            ∀ z : U m, some z ∈ p.support → ∃ P ∈ cov x, z.1 ∈ P.verts) := fun m ↦
    exists_four_stage_tree hpos m.1
  choose T hTle hTtree cover hcov_card hcov_wt hcov_mem using hexT
  refine ⟨U, Q, T, cover, hQ_planar, hTle, hTtree,
    fun m x y hxy ↦ (contractGraph_adj_some_some x y).mpr hxy,
    hcov_card, hcov_wt, hcov_mem, ?_, ?_⟩
  · -- Each vertex belongs to at most `2` sets `U m`.
    intro v
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hto : (Set.toFinite {m : Fin (Fintype.card W) | v ∈ U m}).toFinset =
        Finset.univ.filter fun m : Fin (Fintype.card W) ↦ v ∈ U m := by
      ext m; simp
    rw [hto]
    have hcov_v : v ∈ lPrev H r₀ α (Fintype.card W) := by
      rw [lPrev_card_eq_univ hwt_le hconn]; trivial
    obtain ⟨j, _, hvj⟩ := (mem_lPrev_iff_exists_lt H r₀ α (Fintype.card W) v).mp hcov_v
    have hsub : (Finset.univ.filter fun m : Fin (Fintype.card W) ↦ v ∈ U m) ⊆
        Finset.univ.filter fun m : Fin (Fintype.card W) ↦ m.1 + 1 = j ∨ m.1 + 2 = j := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hm.2 with h1 | h2
      · left; by_contra hne
        exact Set.disjoint_left.mp (lLayer_pairwise_disjoint H r₀ α hne) h1 hvj
      · right; by_contra hne
        exact Set.disjoint_left.mp (lLayer_pairwise_disjoint H r₀ α hne) h2 hvj
    have hcard_le2 : (Finset.univ.filter fun m : Fin (Fintype.card W) ↦
        m.1 + 1 = j ∨ m.1 + 2 = j).card ≤ 2 := by
      have h1 : (Finset.univ.filter fun m : Fin (Fintype.card W) ↦ m.1 + 1 = j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      have h2 : (Finset.univ.filter fun m : Fin (Fintype.card W) ↦ m.1 + 2 = j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      have hun : (Finset.univ.filter fun m : Fin (Fintype.card W) ↦
            m.1 + 1 = j ∨ m.1 + 2 = j) =
          (Finset.univ.filter fun m : Fin (Fintype.card W) ↦ m.1 + 1 = j) ∪
          (Finset.univ.filter fun m : Fin (Fintype.card W) ↦ m.1 + 2 = j) := by
        ext m; simp [Finset.mem_union, Finset.mem_filter]
      rw [hun]
      exact (Finset.card_union_le _ _).trans (by omega)
    exact (Finset.card_le_card hsub).trans hcard_le2
  · -- Walk confinement: every walk of weight `≤ α` either hits `r₀` or lies in some `U m`.
    intro u v p hp_wt
    have hex_layer : ∀ z : W, ∃ j < Fintype.card W, z ∈ lLayer H r₀ α j := fun z ↦ by
      have hz : z ∈ lPrev H r₀ α (Fintype.card W) := by
        rw [lPrev_card_eq_univ hwt_le hconn]; trivial
      exact (mem_lPrev_iff_exists_lt H r₀ α (Fintype.card W) z).mp hz
    choose lay hlay_lt hlay_mem using hex_layer
    let supFin : Finset W := p.support.toFinset
    have hsup_ne : supFin.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image supFin lay hsup_ne
    have hx_sup : x ∈ p.support := List.mem_toFinset.mp hx_mem
    cases hk : lay x with
    | zero =>
      left
      have hx0 : x ∈ lLayer H r₀ α 0 := hk ▸ hlay_mem x
      rw [lLayer_zero, Set.mem_singleton_iff] at hx0
      exact hx0 ▸ hx_sup
    | succ m =>
      right
      have hm_lt : m < Fintype.card W := by have := hlay_lt x; omega
      refine ⟨⟨m, hm_lt⟩, fun z hz ↦ ?_⟩
      have hmin_all : ∀ w ∈ p.support, m + 1 ≤ lay w := fun w hw ↦
        hk ▸ hx_min w (List.mem_toFinset.mpr hw)
      have hnot_prev : ∀ w ∈ p.support, w ∈ (lPrev H r₀ α (m + 1))ᶜ := by
        intro w hw hwp
        obtain ⟨j, hj, hwj⟩ := (mem_lPrev_iff_exists_lt H r₀ α (m + 1) w).mp hwp
        have hle := hmin_all w hw
        exact Set.disjoint_left.mp (lLayer_pairwise_disjoint H r₀ α (by omega))
          hwj (hlay_mem w)
      have hxL : x ∈ lLayer H r₀ α (m + 1) := hk ▸ hlay_mem x
      obtain ⟨p₁, p₂, hwt12, hsup1, hsup2, hpart⟩ := p.exists_split_cover_of_mem_support hx_sup
      have hp1_le : p₁.walkWeight ≤ ENNReal.ofReal α := by
        calc p₁.walkWeight ≤ p₁.walkWeight + p₂.walkWeight := le_self_add
          _ = p.walkWeight := hwt12
          _ ≤ ENNReal.ofReal α := hp_wt
      have hp2_le : p₂.walkWeight ≤ ENNReal.ofReal α := by
        calc p₂.walkWeight ≤ p₁.walkWeight + p₂.walkWeight := le_add_self
          _ = p.walkWeight := hwt12
          _ ≤ ENNReal.ofReal α := hp_wt
      by_cases hzP : z ∈ lPrev H r₀ α (m + 2)
      · left
        rw [lPrev_succ] at hzP
        exact hzP.resolve_left (hnot_prev z hz)
      · right
        rcases hpart z hz with hz1 | hz2
        · obtain ⟨_, q₂, hwt_q, _, _, hsub_q⟩ := p₁.exists_split_of_mem_support hz1
          have hq2_not : ∀ w ∈ q₂.support, w ∈ (lPrev H r₀ α (m + 1))ᶜ := fun w hw ↦
            hnot_prev w (hsup1.subset (hsub_q.subset hw))
          have hdist_zx : (H.induce (lPrev H r₀ α (m + 1))ᶜ).dist
              ⟨z, hnot_prev z hz⟩ ⟨x, hnot_prev x hx_sup⟩ ≤ ENNReal.ofReal α := by
            have h1 := (H.induce (lPrev H r₀ α (m + 1))ᶜ).dist_le_walkWeight
              (q₂.restrict hq2_not)
            rw [WeightedDigraph.DWalk.walkWeight_restrict] at h1
            exact h1.trans ((le_add_self.trans (le_of_eq hwt_q)).trans hp1_le)
          by_cases hzF : z ∈ lFwd H r₀ α (m + 2)
          · exact Or.inl hzF
          · exact Or.inr ⟨hzP, hzF, x, hxL, hnot_prev x hx_sup, hnot_prev z hz, hdist_zx⟩
        · obtain ⟨q₁, _, hwt_q, _, hsub_q, _⟩ := p₂.exists_split_of_mem_support hz2
          have hq1_not : ∀ w ∈ q₁.support, w ∈ (lPrev H r₀ α (m + 1))ᶜ := fun w hw ↦
            hnot_prev w (hsup2.subset (hsub_q.subset hw))
          have hdist_xz : (H.induce (lPrev H r₀ α (m + 1))ᶜ).dist
              ⟨x, hnot_prev x hx_sup⟩ ⟨z, hnot_prev z hz⟩ ≤ ENNReal.ofReal α := by
            have h1 := (H.induce (lPrev H r₀ α (m + 1))ᶜ).dist_le_walkWeight
              (q₁.restrict hq1_not)
            rw [WeightedDigraph.DWalk.walkWeight_restrict] at h1
            exact h1.trans ((le_self_add.trans (le_of_eq hwt_q)).trans hp2_le)
          exact Or.inl ⟨hzP, x, hxL, hnot_prev x hx_sup, hnot_prev z hz, hdist_xz⟩

end LayerConstruction

end Papers.arxiv_2604_04186
