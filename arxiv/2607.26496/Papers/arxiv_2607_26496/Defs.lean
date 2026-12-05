module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Alex Dumitrescu, Paul Flavian Diac,
   "An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time",
   arXiv:2607.26496, https://arxiv.org/abs/2607.26496, DOI:
   https://doi.org/10.1109/INISTA62901.2024.10683840. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.StrongProduct
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Mountain Prominence Foundations, Plateaus, and 8-Neighbor DEM Grids

This module formalizes the mathematical foundations of mountain prominence from Sections I and
III of Dumitrescu and Diac, *An Efficient Algorithm for Computing Mountain Prominence in Almost
Linear Time* (`arXiv:2607.26496`, `main.tex`):

- Bottleneck elevation (`walkMinHeight`, `walkMinWeight`) along walks in vertex- and edge-weighted
  graphs, threshold subgraphs (`thresholdGraph`), superlevel reachability (`SuperlevelReach`), and
  pairwise col height (`colHeight`) together with its ultrametric properties.
- Tie-broken (`DomLt`, `keyCol`, `prominence`) and strict-elevation (`strictKeyCol`,
  `strictProminence`) prominence definitions, the equivalence between the minimax-path and
  contour-encircling definitions (Section I), and exact agreement on plateau graphs with distinct
  peak elevations.
- The 8-neighbor Digital Elevation Model (DEM) king grid `kingGrid r c := pathGraph r ⊠ pathGraph c`
  (Section III.B), its connectivity, maximum degree `≤ 8`, and `≤ 4 * r * c` edge bound.
- Plateau contraction (`sameHeightGraph`, `plateauSetoid`, `Plateau`, `plateauHeight`,
  `plateauGraph`, `IsPeak`) and invariance of col height and strict prominence under plateau
  contraction (Section III.B).
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph

/-! ### Edge-Weighted Elevation Surfaces and Bottleneck Walks -/

section Bottleneck

variable {V : Type*} {G : SimpleGraph V}

/-- An edge weight function `w : Sym2 V → ℤ` is height-bounded with respect to `h : V → ℤ` on `G`
if every edge weight does not exceed the elevations of its endpoints. -/
def HeightBounded (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ min (h u) (h v)

theorem heightBounded_iff (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ) :
    HeightBounded G h w ↔ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ min (h u) (h v) := by
  rfl

/-- The canonical edge weight induced by vertex elevations `h`, assigning `min (h u) (h v)` to the
unordered pair `s(u, v)`. -/
def surfaceWeight (h : V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v ↦ min (h u) (h v), fun _ _ ↦ min_comm _ _⟩

@[simp]
theorem surfaceWeight_mk (h : V → ℤ) (u v : V) :
    surfaceWeight h s(u, v) = min (h u) (h v) := by
  rfl

/-- The canonical surface edge weight is height-bounded on every graph `G`. -/
theorem heightBounded_surfaceWeight (G : SimpleGraph V) (h : V → ℤ) :
    HeightBounded G h (surfaceWeight h) := by
  intro _ _ _
  exact le_rfl

/-- Height-boundedness gives an upper bound by the left endpoint elevation. -/
theorem HeightBounded.le_left {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (hadj : G.Adj u v) : w s(u, v) ≤ h u :=
  (hb hadj).trans (min_le_left _ _)

/-- Height-boundedness gives an upper bound by the right endpoint elevation. -/
theorem HeightBounded.le_right {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (hadj : G.Adj u v) : w s(u, v) ≤ h v :=
  (hb hadj).trans (min_le_right _ _)

/-- Minimum vertex elevation along a walk `p : G.Walk u v`. -/
def walkMinHeight (h : V → ℤ) : ∀ {u v : V}, G.Walk u v → ℤ
  | u, _, .nil => h u
  | u, _, .cons _ p => min (h u) (walkMinHeight h p)

@[simp]
theorem walkMinHeight_nil (h : V → ℤ) (u : V) :
    walkMinHeight h (Walk.nil : G.Walk u u) = h u := by
  rfl

@[simp]
theorem walkMinHeight_cons (h : V → ℤ) {u v z : V} (hadj : G.Adj u v) (p : G.Walk v z) :
    walkMinHeight h (Walk.cons hadj p) = min (h u) (walkMinHeight h p) := by
  rfl

/-- A threshold `t` is bounded by `walkMinHeight h p` iff every vertex on `p` has elevation `≥ t`.
-/
theorem le_walkMinHeight_iff (h : V → ℤ) {u v : V} (p : G.Walk u v) (t : ℤ) :
    t ≤ walkMinHeight h p ↔ ∀ x ∈ p.support, t ≤ h x := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [walkMinHeight_cons, le_min_iff, Walk.support_cons, List.mem_cons, forall_eq_or_imp,
      ih]

/-- Minimum elevation along a walk does not exceed the elevation of any vertex on its support. -/
theorem walkMinHeight_le_mem (h : V → ℤ) {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support) :
    walkMinHeight h p ≤ h x :=
  (le_walkMinHeight_iff h p _).mp le_rfl x hx

/-- Minimum edge/endpoint bottleneck weight along a walk `p : G.Walk u v` in an edge-weighted
surface `(G, h, w)`. -/
def walkMinWeight (h : V → ℤ) (w : Sym2 V → ℤ) : ∀ {u v : V}, G.Walk u v → ℤ
  | u, _, .nil => h u
  | u, _, .cons (v := v') _ p => min (w s(u, v')) (walkMinWeight h w p)

@[simp]
theorem walkMinWeight_nil (h : V → ℤ) (w : Sym2 V → ℤ) (u : V) :
    walkMinWeight h w (Walk.nil : G.Walk u u) = h u := by
  rfl

@[simp]
theorem walkMinWeight_cons (h : V → ℤ) (w : Sym2 V → ℤ) {u v z : V} (hadj : G.Adj u v)
    (p : G.Walk v z) :
    walkMinWeight h w (Walk.cons hadj p) = min (w s(u, v)) (walkMinWeight h w p) := by
  rfl

/-- For the canonical surface weight `min (h u) (h v)`, `walkMinWeight` equals `walkMinHeight`. -/
theorem walkMinWeight_surfaceWeight (h : V → ℤ) {u v : V} (p : G.Walk u v) :
    walkMinWeight h (surfaceWeight h) p = walkMinHeight h p := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    rw [walkMinWeight_cons, surfaceWeight_mk, ih, walkMinHeight_cons, min_assoc]
    have hle : walkMinHeight h q ≤ h b := walkMinHeight_le_mem h q (Walk.start_mem_support q)
    rw [min_eq_right hle]

/-- Under height-boundedness, `t ≤ walkMinWeight h w p` iff `t` is bounded by both endpoint heights
and every edge weight along `p`. -/
theorem le_walkMinWeight_iff {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (p : G.Walk u v) (t : ℤ) :
    t ≤ walkMinWeight h w p ↔ t ≤ h u ∧ t ≤ h v ∧ ∀ e ∈ p.edges, t ≤ w e := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    simp only [walkMinWeight_cons, le_min_iff, ih, Walk.edges_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hab, _, hc, hq⟩
      exact ⟨hab.trans (hb.le_left hadj), hc, hab, hq⟩
    · rintro ⟨_, hc, hab, hq⟩
      exact ⟨hab, hab.trans (hb.le_right hadj), hc, hq⟩

/-- Under height-boundedness, the bottleneck weight of a walk is at most its start height. -/
theorem walkMinWeight_le_left {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (p : G.Walk u v) : walkMinWeight h w p ≤ h u :=
  ((le_walkMinWeight_iff hb p _).mp le_rfl).1

/-- Under height-boundedness, the bottleneck weight of a walk is at most its end height. -/
theorem walkMinWeight_le_right {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (p : G.Walk u v) : walkMinWeight h w p ≤ h v :=
  ((le_walkMinWeight_iff hb p _).mp le_rfl).2.1

/-- Under height-boundedness, `walkMinWeight` does not exceed `walkMinHeight`. -/
theorem walkMinWeight_le_walkMinHeight {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (p : G.Walk u v) : walkMinWeight h w p ≤ walkMinHeight h p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c hadj q ih =>
    rw [walkMinWeight_cons, walkMinHeight_cons]
    exact min_le_min (hb.le_left hadj) ih

/-- Under height-boundedness, concatenating walks takes the minimum of their bottleneck weights. -/
theorem walkMinWeight_append {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    walkMinWeight h w (p.append q) = min (walkMinWeight h w p) (walkMinWeight h w q) := by
  apply le_antisymm
  · rw [le_min_iff, le_walkMinWeight_iff hb p, le_walkMinWeight_iff hb q]
    have hmem := (le_walkMinWeight_iff hb (p.append q) _).mp le_rfl
    have hv : walkMinWeight h w (p.append q) ≤ h v :=
      (walkMinWeight_le_walkMinHeight hb (p.append q)).trans
        (walkMinHeight_le_mem h (p.append q) (by
          rw [Walk.support_append]
          exact List.mem_append_left _ (Walk.end_mem_support p)))
    refine ⟨⟨hmem.1, hv, fun e he ↦ hmem.2.2 e ?_⟩, ⟨hv, hmem.2.1, fun e he ↦ hmem.2.2 e ?_⟩⟩
    · rw [Walk.edges_append]; exact List.mem_append_left _ he
    · rw [Walk.edges_append]; exact List.mem_append_right _ he
  · rw [le_walkMinWeight_iff hb (p.append q)]
    set m := min (walkMinWeight h w p) (walkMinWeight h w q)
    have hp := (le_walkMinWeight_iff hb p m).mp (min_le_left _ _)
    have hq := (le_walkMinWeight_iff hb q m).mp (min_le_right _ _)
    refine ⟨hp.1, hq.2.1, fun e he ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append] at he
    exact he.elim (hp.2.2 e) (hq.2.2 e)

/-- Under height-boundedness, reversing a walk preserves its bottleneck weight. -/
theorem walkMinWeight_reverse {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (p : G.Walk u v) : walkMinWeight h w p.reverse = walkMinWeight h w p := by
  apply le_antisymm
  · rw [le_walkMinWeight_iff hb p]
    have hr := (le_walkMinWeight_iff hb p.reverse _).mp le_rfl
    refine ⟨hr.2.1, hr.1, fun e he ↦ hr.2.2 e ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact he
  · rw [le_walkMinWeight_iff hb p.reverse]
    have hp := (le_walkMinWeight_iff hb p _).mp le_rfl
    refine ⟨hp.2.1, hp.1, fun e he ↦ hp.2.2 e ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse] at he
    exact he

/-- The bottleneck weight of any walk equals either its end vertex elevation or the weight of some
edge in the walk. -/
theorem walkMinWeight_eq_right_or_mem_edges (h : V → ℤ) (w : Sym2 V → ℤ)
    {u v : V} (p : G.Walk u v) :
    walkMinWeight h w p = h v ∨ ∃ e ∈ p.edges, walkMinWeight h w p = w e := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c hadj q ih =>
    rw [walkMinWeight_cons]
    rcases le_total (w s(a, b)) (walkMinWeight h w q) with hle | hle
    · rw [min_eq_left hle]
      exact Or.inr ⟨s(a, b), by simp, rfl⟩
    · rw [min_eq_right hle]
      rcases ih with hq | ⟨e, he, hq⟩
      · exact Or.inl hq
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hq⟩

/-- Under height-boundedness, the bottleneck weight of any non-trivial walk equals the minimum of
its edge weights, hence equals the weight of some edge on the walk. -/
theorem walkMinWeight_mem_edges_of_not_nil {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (p : G.Walk u v) (hne : ¬ p.Nil) :
    ∃ e ∈ p.edges, walkMinWeight h w p = w e := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b c hadj q ih =>
    cases q with
    | nil =>
      rw [walkMinWeight_cons, walkMinWeight_nil, min_eq_left (hb.le_right hadj)]
      exact ⟨s(a, b), List.mem_cons_self, rfl⟩
    | cons hadj' r =>
      rw [walkMinWeight_cons]
      rcases le_total (w s(a, b)) (walkMinWeight h w (Walk.cons hadj' r)) with hle | hle
      · rw [min_eq_left hle]
        exact ⟨s(a, b), List.mem_cons_self, rfl⟩
      · rw [min_eq_right hle]
        obtain ⟨e, he, hwe⟩ := ih (by intro h; cases h)
        exact ⟨e, List.mem_cons_of_mem _ he, hwe⟩

private theorem exists_edge_mem_end {u v : V} (p : G.Walk u v) (hne : ¬ p.Nil) :
    ∃ e ∈ p.edges, v ∈ e := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b c hadj q ih =>
    cases q with
    | nil => exact ⟨s(a, b), List.mem_cons_self, by simp⟩
    | cons hadj' r =>
      obtain ⟨e, he, hc⟩ := ih (by intro h; cases h)
      exact ⟨e, List.mem_cons_of_mem _ he, hc⟩

/-- Under height-boundedness, for distinct endpoints `u ≠ v`, `t ≤ walkMinWeight h w p` holds iff
every edge along `p` has weight at least `t`. -/
theorem le_walkMinWeight_iff_edges_of_ne {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (huv : u ≠ v) (p : G.Walk u v) (t : ℤ) :
    t ≤ walkMinWeight h w p ↔ ∀ e ∈ p.edges, t ≤ w e := by
  rw [le_walkMinWeight_iff hb p t]
  refine ⟨fun h ↦ h.2.2, fun hedges ↦ ?_⟩
  have hne : ¬ p.Nil := fun hnil ↦ huv (Walk.Nil.eq hnil)
  have htu : t ≤ h u := by
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact (hedges _ List.mem_cons_self).trans (hb.le_left hadj)
  have htv : t ≤ h v := by
    obtain ⟨e, he, hv⟩ := exists_edge_mem_end p hne
    have hte := hedges e he
    have hadje : e ∈ G.edgeSet := Walk.edges_subset_edgeSet p he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hte.trans (hb.le_left hadje)
      · exact hte.trans (hb.le_right hadje)
  exact ⟨htu, htv, hedges⟩

/-- The threshold subgraph of `(G, w)` at elevation `t`, retaining edges of weight `≥ t`. -/
def thresholdGraph (G : SimpleGraph V) (w : Sym2 V → ℤ) (t : ℤ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ t ≤ w s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem thresholdGraph_adj_iff (G : SimpleGraph V) (w : Sym2 V → ℤ) (t : ℤ) (u v : V) :
    (thresholdGraph G w t).Adj u v ↔ G.Adj u v ∧ t ≤ w s(u, v) := by
  rfl

/-- Threshold graphs are antitone in the threshold `t`. -/
theorem thresholdGraph_le_of_le (G : SimpleGraph V) (w : Sym2 V → ℤ) {t₁ t₂ : ℤ} (hle : t₁ ≤ t₂) :
    thresholdGraph G w t₂ ≤ thresholdGraph G w t₁ := by
  intro _ _ h
  exact ⟨h.1, hle.trans h.2⟩

/-- Vertices `u` and `v` are superlevel-reachable at threshold `t` in `(G, h, w)` if there is a
walk from `u` to `v` whose bottleneck weight is at least `t`. -/
def SuperlevelReach (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ) (t : ℤ) (u v : V) : Prop :=
  ∃ p : G.Walk u v, t ≤ walkMinWeight h w p

theorem superlevelReach_iff (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ) (t : ℤ) (u v : V) :
    SuperlevelReach G h w t u v ↔ ∃ p : G.Walk u v, t ≤ walkMinWeight h w p := by
  rfl

/-- Under height-boundedness, superlevel reachability at threshold `t` is equivalent to both
endpoints having elevation `≥ t` and being reachable in `thresholdGraph G w t`. -/
theorem superlevelReach_iff_thresholdReachable {h : V → ℤ} {w : Sym2 V → ℤ}
    (hb : HeightBounded G h w) (t : ℤ) (u v : V) :
    SuperlevelReach G h w t u v ↔
      t ≤ h u ∧ t ≤ h v ∧ (thresholdGraph G w t).Reachable u v := by
  constructor
  · rintro ⟨p, hp⟩
    have hmem := (le_walkMinWeight_iff hb p t).mp hp
    refine ⟨hmem.1, hmem.2.1, ⟨?_⟩⟩
    have hedges := hmem.2.2
    clear hmem hp
    induction p with
    | nil => exact Walk.nil
    | @cons a b c hadj q ih =>
      refine Walk.cons ⟨hadj, hedges s(a, b) List.mem_cons_self⟩ ?_
      exact ih (fun e he ↦ hedges e (List.mem_cons_of_mem _ he))
  · rintro ⟨hu, hv, ⟨q⟩⟩
    have hle : thresholdGraph G w t ≤ G := fun _ _ h ↦ h.1
    refine ⟨q.map (Hom.ofLE hle), ?_⟩
    rw [le_walkMinWeight_iff hb]
    refine ⟨hu, hv, ?_⟩
    clear hu hv
    induction q with
    | nil => simp
    | @cons a b c hadj r ih =>
      intro e he
      simp only [Walk.map_cons, Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hadj.2
      · exact ih e he

/-- Monotonicity of `SuperlevelReach` in the threshold `t`. -/
theorem SuperlevelReach.mono {h : V → ℤ} {w : Sym2 V → ℤ} {t₁ t₂ : ℤ} {u v : V}
    (hle : t₁ ≤ t₂) (hr : SuperlevelReach G h w t₂ u v) : SuperlevelReach G h w t₁ u v := by
  obtain ⟨p, hp⟩ := hr
  exact ⟨p, hle.trans hp⟩

/-- Reflexivity of `SuperlevelReach` for thresholds at most `h u`. -/
theorem superlevelReach_refl (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ) {t : ℤ} {u : V}
    (hu : t ≤ h u) : SuperlevelReach G h w t u u :=
  ⟨Walk.nil, hu⟩

/-- Symmetry of `SuperlevelReach` under height-boundedness. -/
theorem SuperlevelReach.symm {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {t : ℤ} {u v : V} (hr : SuperlevelReach G h w t u v) : SuperlevelReach G h w t v u := by
  obtain ⟨p, hp⟩ := hr
  exact ⟨p.reverse, by rwa [walkMinWeight_reverse hb]⟩

/-- Transitivity of `SuperlevelReach` under height-boundedness. -/
theorem SuperlevelReach.trans {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {t : ℤ} {u v z : V} (huv : SuperlevelReach G h w t u v) (hvz : SuperlevelReach G h w t v z) :
    SuperlevelReach G h w t u z := by
  obtain ⟨p, hp⟩ := huv
  obtain ⟨q, hq⟩ := hvz
  refine ⟨p.append q, ?_⟩
  rw [walkMinWeight_append hb]
  exact le_min hp hq

/-- For the canonical surface weight, superlevel reachability coincides with reachability in the
superlevel induced subgraph `G.induce {x | t ≤ h x}`. -/
theorem superlevelReach_surfaceWeight_iff (G : SimpleGraph V) (h : V → ℤ) (t : ℤ) (u v : V) :
    SuperlevelReach G h (surfaceWeight h) t u v ↔
      ∃ (hu : t ≤ h u) (hv : t ≤ h v),
        (G.induce {x | t ≤ h x}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    rw [walkMinWeight_surfaceWeight, le_walkMinHeight_iff] at hp
    have hu : t ≤ h u := hp u (Walk.start_mem_support p)
    have hv : t ≤ h v := hp v (Walk.end_mem_support p)
    refine ⟨hu, hv, ⟨?_⟩⟩
    induction p with
    | nil => exact Walk.nil
    | @cons a b c hadj q ih =>
      have hb' : t ≤ h b := hp b (List.mem_cons_of_mem _ (Walk.start_mem_support q))
      have hadj' : (G.induce {x | t ≤ h x}).Adj ⟨a, hu⟩ ⟨b, hb'⟩ := hadj
      exact Walk.cons hadj' (ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)) hb' hv)
  · rintro ⟨hu, hv, ⟨q⟩⟩
    suffices ∀ {a b : {x | t ≤ h x}}, (G.induce {x | t ≤ h x}).Walk a b →
        SuperlevelReach G h (surfaceWeight h) t a.1 b.1 by
      exact this q
    intro a b q'
    induction q' with
    | @nil x => exact superlevelReach_refl G h (surfaceWeight h) x.2
    | @cons x y z hadj r ih =>
      have hxy' : G.Adj x.1 y.1 := hadj
      have hxy : SuperlevelReach G h (surfaceWeight h) t x.1 y.1 := by
        refine ⟨Walk.cons hxy' Walk.nil, ?_⟩
        rw [walkMinWeight_surfaceWeight, walkMinHeight_cons, walkMinHeight_nil]
        exact le_min x.2 y.2
      exact hxy.trans (heightBounded_surfaceWeight G h) ih

/-! ### Pairwise Col Height (Widest-Path Bottleneck) -/

section ColHeight

variable [Fintype V]

omit [Fintype V] in
private theorem colCandidates_nonempty (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    {u v : V} [Fintype G.edgeSet]
    [DecidablePred (fun t ↦ SuperlevelReach G h w t u v)]
    (hreach : G.Reachable u v) :
    ((insert (h v) (G.edgeFinset.image w)).filter
      (fun t ↦ SuperlevelReach G h w t u v)).Nonempty := by
  obtain ⟨p⟩ := hreach
  refine ⟨walkMinWeight h w p, Finset.mem_filter.mpr ⟨?_, ⟨p, le_rfl⟩⟩⟩
  rcases walkMinWeight_eq_right_or_mem_edges h w p with hr | ⟨e, he, hwe⟩
  · rw [hr]; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, ?_, hwe.symm⟩)
    exact G.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet p he)

/-- The col height (highest lowest point over all walks) between two reachable vertices `u` and `v`
in a finite edge-weighted surface `(G, h, w)`. -/
noncomputable def colHeight (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (u v : V) (hreach : G.Reachable u v) : ℤ := by
  classical
  exact ((insert (h v) (G.edgeFinset.image w)).filter
    (fun t ↦ SuperlevelReach G h w t u v)).max' (colCandidates_nonempty G h w hreach)

/-- Universal characterization of `colHeight`: `t ≤ colHeight G h w u v hreach` iff `u` and `v` are
superlevel-reachable at threshold `t`. -/
theorem le_colHeight_iff (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    {u v : V} (hreach : G.Reachable u v) (t : ℤ) :
    t ≤ colHeight G h w u v hreach ↔ SuperlevelReach G h w t u v := by
  classical
  let S : Finset ℤ :=
    (insert (h v) (G.edgeFinset.image w)).filter (fun s ↦ SuperlevelReach G h w s u v)
  have hS : S.Nonempty := colCandidates_nonempty G h w hreach
  have hcol : colHeight G h w u v hreach = S.max' hS := by
    simp only [colHeight, S]
  constructor
  · intro hle
    rw [hcol] at hle
    exact ((Finset.mem_filter.mp (Finset.max'_mem S hS)).2).mono hle
  · rintro ⟨p, hp⟩
    rw [hcol]
    have hpS : walkMinWeight h w p ∈ S := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨p, le_rfl⟩⟩
      rcases walkMinWeight_eq_right_or_mem_edges h w p with hr | ⟨e, he, hwe⟩
      · rw [hr]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨e, G.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet p he), hwe.symm⟩)
    exact hp.trans (Finset.le_max' S _ hpS)

/-- Every walk from `u` to `v` has bottleneck weight at most `colHeight G h w u v`. -/
theorem walkMinWeight_le_colHeight (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    {u v : V} (p : G.Walk u v) :
    walkMinWeight h w p ≤ colHeight G h w u v ⟨p⟩ :=
  (le_colHeight_iff G h w ⟨p⟩ _).mpr ⟨p, le_rfl⟩

/-- There exists an optimal walk from `u` to `v` achieving `colHeight G h w u v`. -/
theorem exists_walk_eq_colHeight (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, walkMinWeight h w p = colHeight G h w u v hreach := by
  obtain ⟨p, hp⟩ := (le_colHeight_iff G h w hreach _).mp le_rfl
  exact ⟨p, le_antisymm (walkMinWeight_le_colHeight G h w p) hp⟩

/-- Col height from a vertex to itself equals its elevation under height-boundedness. -/
theorem colHeight_self {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w) (u : V) :
    colHeight G h w u u (Reachable.refl u) = h u := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_eq_colHeight G h w (u := u) (v := u) (Reachable.refl u)
    exact hp ▸ walkMinWeight_le_left hb p
  · exact (le_colHeight_iff G h w (Reachable.refl u) (h u)).mpr (superlevelReach_refl G h w le_rfl)

/-- Symmetry of `colHeight` under height-boundedness. -/
theorem colHeight_symm {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (hreach : G.Reachable u v) :
    colHeight G h w u v hreach = colHeight G h w v u hreach.symm := by
  apply le_antisymm
  · exact (le_colHeight_iff G h w hreach.symm _).mpr
      (((le_colHeight_iff G h w hreach _).mp le_rfl).symm hb)
  · exact (le_colHeight_iff G h w hreach _).mpr
      (((le_colHeight_iff G h w hreach.symm _).mp le_rfl).symm hb)

/-- Ultrametric inequality for `colHeight`:
`min (colHeight u v) (colHeight v z) ≤ colHeight u z`. -/
theorem colHeight_ultrametric {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v z : V} (huv : G.Reachable u v) (hvz : G.Reachable v z) :
    min (colHeight G h w u v huv) (colHeight G h w v z hvz) ≤
      colHeight G h w u z (huv.trans hvz) := by
  rw [le_colHeight_iff]
  set m := min (colHeight G h w u v huv) (colHeight G h w v z hvz)
  have h1 : SuperlevelReach G h w m u v :=
    (le_colHeight_iff G h w huv m).mp (min_le_left _ _)
  have h2 : SuperlevelReach G h w m v z :=
    (le_colHeight_iff G h w hvz m).mp (min_le_right _ _)
  exact h1.trans hb h2

/-- Under height-boundedness, `colHeight` is bounded above by the elevations of both endpoints. -/
theorem colHeight_le_min {h : V → ℤ} {w : Sym2 V → ℤ} (hb : HeightBounded G h w)
    {u v : V} (hreach : G.Reachable u v) :
    colHeight G h w u v hreach ≤ min (h u) (h v) := by
  obtain ⟨p, hp⟩ := exists_walk_eq_colHeight G h w hreach
  rw [← hp]
  exact le_min (walkMinWeight_le_left hb p) (walkMinWeight_le_right hb p)

end ColHeight

end Bottleneck

/-! ### Dominance Order, Key Col, and Prominence (Section I & Section III.A) -/

section Prominence

variable {V : Type*}

/-- Strict tie-broken dominance order on vertices: `v` dominates `u` iff `h u < h v`, or
`h u = h v` and `u < v`. Matches the unique dominant peak selection in Sections III–V. -/
@[expose] def DomLt [LinearOrder V] (h : V → ℤ) (u v : V) : Prop :=
  h u < h v ∨ (h u = h v ∧ u < v)

instance instDecidableDomLt [LinearOrder V] (h : V → ℤ) (u v : V) :
    Decidable (DomLt h u v) :=
  inferInstanceAs (Decidable (h u < h v ∨ (h u = h v ∧ u < v)))

theorem domLt_irrefl [LinearOrder V] (h : V → ℤ) (u : V) : ¬ DomLt h u u := by
  rintro (hlt | ⟨_, hlt⟩) <;> exact lt_irrefl _ hlt

theorem DomLt.trans [LinearOrder V] {h : V → ℤ} {u v z : V}
    (h1 : DomLt h u v) (h2 : DomLt h v z) : DomLt h u z := by
  rcases h1 with h1 | ⟨he1, hl1⟩
  · rcases h2 with h2 | ⟨he2, _⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (he2 ▸ h1)
  · rcases h2 with h2 | ⟨he2, hl2⟩
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩

theorem DomLt.asymm [LinearOrder V] {h : V → ℤ} {u v : V} (h1 : DomLt h u v) : ¬ DomLt h v u :=
  fun h2 ↦ domLt_irrefl h u (h1.trans h2)

theorem domLt_trichotomous [LinearOrder V] (h : V → ℤ) (u v : V) :
    DomLt h u v ∨ u = v ∨ DomLt h v u := by
  rcases lt_trichotomy (h u) (h v) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy u v with hu | rfl | hv
    · exact Or.inl (Or.inr ⟨heq, hu⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hv⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem DomLt.height_le [LinearOrder V] {h : V → ℤ} {u v : V} (h1 : DomLt h u v) : h u ≤ h v := by
  rcases h1 with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem DomLt.ne [LinearOrder V] {h : V → ℤ} {u v : V} (h1 : DomLt h u v) : u ≠ v :=
  fun heq ↦ domLt_irrefl h u (heq ▸ h1)

/-- A vertex `u` is a peak (strict local maximum) of `(G, h)` iff every neighbor has strictly
lower elevation (Section III.B, line 100). -/
def IsPeak (G : SimpleGraph V) (h : V → ℤ) (u : V) : Prop :=
  ∀ v, G.Adj u v → h v < h u

theorem isPeak_iff (G : SimpleGraph V) (h : V → ℤ) (u : V) :
    IsPeak G h u ↔ ∀ v, G.Adj u v → h v < h u := by
  rfl

/-- On any finite graph with no adjacent equal heights, every vertex has an ascending walk to a
peak. -/
theorem exists_ascending_walk_to_peak [Finite V] (G : SimpleGraph V) (h : V → ℤ)
    (hsep : ∀ ⦃u v : V⦄, G.Adj u v → h u ≠ h v) (u : V) :
    ∃ p : V, IsPeak G h p ∧ h u ≤ h p ∧ SuperlevelReach G h (surfaceWeight h) (h u) u p := by
  classical
  have := Fintype.ofFinite V
  suffices ∀ (k : ℕ) (x : V), (Finset.univ.filter fun y ↦ h x < h y).card ≤ k →
      ∃ p, IsPeak G h p ∧ h x ≤ h p ∧ SuperlevelReach G h (surfaceWeight h) (h x) x p by
    exact this (Fintype.card V) u (Finset.card_le_univ _)
  intro k
  induction k with
  | zero =>
    intro x hcard
    have hpeak : IsPeak G h x := by
      intro y hadj
      have hne := hsep hadj
      by_contra hnot
      have hlt : h x < h y := lt_of_le_of_ne (not_lt.mp hnot) hne
      have hpos : 0 < (Finset.univ.filter fun z ↦ h x < h z).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      omega
    exact ⟨x, hpeak, le_rfl, superlevelReach_refl G h (surfaceWeight h) le_rfl⟩
  | succ k ih =>
    intro x hcard
    by_cases hpeak : IsPeak G h x
    · exact ⟨x, hpeak, le_rfl, superlevelReach_refl G h (surfaceWeight h) le_rfl⟩
    · simp only [IsPeak, not_forall, not_lt] at hpeak
      obtain ⟨y, hadj, hxy⟩ := hpeak
      have hlt : h x < h y := lt_of_le_of_ne hxy (hsep hadj)
      have hsub : (Finset.univ.filter fun z ↦ h y < h z) ⊂
          (Finset.univ.filter fun z ↦ h x < h z) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans (Finset.mem_filter.mp hz).2⟩
      have hcard' : (Finset.univ.filter fun z ↦ h y < h z).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨p, hp_peak, hyp, hp_reach⟩ := ih y hcard'
      have hxy_reach : SuperlevelReach G h (surfaceWeight h) (h x) x y := by
        refine ⟨Walk.cons hadj Walk.nil, ?_⟩
        simp only [walkMinWeight_cons, walkMinWeight_nil, surfaceWeight_mk]
        omega
      exact ⟨p, hp_peak, le_of_lt (hlt.trans_le hyp),
        hxy_reach.trans (heightBounded_surfaceWeight G h) (hp_reach.mono (le_of_lt hlt))⟩

section FiniteProminence

variable [Fintype V]

/-- Key col (saddle) height of vertex `u` in a connected edge-weighted surface `(G, h, w)` under
the tie-broken dominance order `DomLt h`: the maximum `colHeight` to any higher vertex, or `0`
(sea level) if `u` is the unique global maximum. -/
noncomputable def keyCol [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) (u : V) : ℤ :=
  if hne : (Finset.univ.filter fun v ↦ DomLt h u v).Nonempty then
    ((Finset.univ.filter fun v ↦ DomLt h u v).image
      (fun v ↦ colHeight G h w u v (hconn u v))).max' (hne.image _)
  else
    0

/-- Mountain prominence of vertex `u` in a connected edge-weighted surface `(G, h, w)`:
`h u - keyCol`, which equals `h u` for the global highest peak (Section III.A, line 92). -/
noncomputable def prominence [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) (u : V) : ℤ :=
  h u - keyCol G h w hconn u

theorem prominence_eq [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) (u : V) :
    prominence G h w hconn u = h u - keyCol G h w hconn u := by
  rfl

/-- The unique global maximum under `DomLt h` has prominence equal to its height (Section III.A).
-/
theorem prominence_eq_height_of_globalMax [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ)
    (w : Sym2 V → ℤ) (hconn : G.Connected) {u : V} (hmax : ∀ v, ¬ DomLt h u v) :
    prominence G h w hconn u = h u := by
  have hempty : ¬ (Finset.univ.filter fun v ↦ DomLt h u v).Nonempty := by
    rintro ⟨v, hv⟩
    exact hmax v (Finset.mem_filter.mp hv).2
  simp [prominence, keyCol, hempty]

/-- Exact characterization of `t ≤ keyCol` for any non-global-maximum vertex `u`. -/
theorem le_keyCol_iff [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) {u : V} (hhigher : ∃ v, DomLt h u v) (t : ℤ) :
    t ≤ keyCol G h w hconn u ↔ ∃ v, DomLt h u v ∧ SuperlevelReach G h w t u v := by
  have hne : (Finset.univ.filter fun v ↦ DomLt h u v).Nonempty := by
    obtain ⟨v, hv⟩ := hhigher
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  simp only [keyCol, hne, ↓reduceDIte]
  constructor
  · intro hle
    have hmem := Finset.max'_mem
      ((Finset.univ.filter fun v ↦ DomLt h u v).image
        (fun v ↦ colHeight G h w u v (hconn u v))) (hne.image _)
    rw [Finset.mem_image] at hmem
    obtain ⟨v, hv, hveq⟩ := hmem
    refine ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
    rw [← le_colHeight_iff G h w (hconn u v), hveq]
    exact hle
  · rintro ⟨v, hv, hr⟩
    have hvmem : colHeight G h w u v (hconn u v) ∈
        (Finset.univ.filter fun x ↦ DomLt h u x).image
          (fun x ↦ colHeight G h w u x (hconn u x)) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    exact ((le_colHeight_iff G h w (hconn u v) t).mpr hr).trans (Finset.le_max' _ _ hvmem)

/-- Equivalence of the two prominence definitions (Section I, lines 48–55): a contour level `t`
encircles `u` without containing any higher vertex iff `keyCol < t`. -/
theorem keyCol_lt_iff_contour_dominant [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ)
    (w : Sym2 V → ℤ) (hconn : G.Connected) {u : V} (hhigher : ∃ v, DomLt h u v) (t : ℤ) :
    keyCol G h w hconn u < t ↔ ∀ v, SuperlevelReach G h w t u v → ¬ DomLt h u v := by
  rw [← not_le, le_keyCol_iff G h w hconn hhigher t]
  push Not
  exact ⟨fun h v hr hv ↦ h v hv hr, fun h v hv hr ↦ h v hr hv⟩

/-- Minimum vertical descent characterization of prominence (Section I, line 51): for any
non-global-maximum `u`, `prominence` is the minimum of `h u - walkMinWeight h w p` over all walks
from `u` to a higher vertex. -/
theorem prominence_le_drop [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) {u v : V} (hv : DomLt h u v) (p : G.Walk u v) :
    prominence G h w hconn u ≤ h u - walkMinWeight h w p := by
  have hle : walkMinWeight h w p ≤ keyCol G h w hconn u :=
    (le_keyCol_iff G h w hconn ⟨v, hv⟩ _).mpr ⟨v, hv, ⟨p, le_rfl⟩⟩
  unfold prominence
  omega

/-- There exists a higher vertex `v` and walk `p : G.Walk u v` achieving exact vertical drop
`prominence G h w hconn u`. -/
theorem exists_walk_drop_eq_prominence [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ)
    (w : Sym2 V → ℤ) (hconn : G.Connected) {u : V} (hhigher : ∃ v, DomLt h u v) :
    ∃ (v : V) (p : G.Walk u v),
      DomLt h u v ∧ h u - walkMinWeight h w p = prominence G h w hconn u := by
  obtain ⟨v, hv, ⟨p, hp⟩⟩ := (le_keyCol_iff G h w hconn hhigher _).mp le_rfl
  refine ⟨v, p, hv, ?_⟩
  have hle := prominence_le_drop G h w hconn hv p
  unfold prominence at hle ⊢
  omega

/-- Key col height using strictly higher elevation `h u < h v` (independent of any tie-breaking
order on vertices). -/
noncomputable def strictKeyCol (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) (u : V) : ℤ := by
  classical
  exact if hne : (Finset.univ.filter fun v ↦ h u < h v).Nonempty then
    ((Finset.univ.filter fun v ↦ h u < h v).image
      (fun v ↦ colHeight G h w u v (hconn u v))).max' (hne.image _)
  else
    0

/-- Strict-elevation prominence `h u - strictKeyCol`. -/
noncomputable def strictProminence (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) (u : V) : ℤ :=
  h u - strictKeyCol G h w hconn u

/-- Strict prominence equals elevation minus strict key col. -/
theorem strictProminence_eq (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) (u : V) :
    strictProminence G h w hconn u = h u - strictKeyCol G h w hconn u := by
  rfl

/-- At a vertex of maximum elevation, `strictKeyCol` equals `0` (sea level). -/
theorem strictKeyCol_eq_zero_of_max (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) {u : V} (hmax : ∀ v, ¬ h u < h v) :
    strictKeyCol G h w hconn u = 0 := by
  classical
  have hne : ¬ (Finset.univ.filter fun v ↦ h u < h v).Nonempty := by
    rintro ⟨v, hv⟩; exact hmax v (Finset.mem_filter.mp hv).2
  simp [strictKeyCol, hne]

/-- Exact characterization of `t ≤ strictKeyCol` when a strictly higher vertex exists. -/
theorem le_strictKeyCol_iff (G : SimpleGraph V) (h : V → ℤ) (w : Sym2 V → ℤ)
    (hconn : G.Connected) {u : V} (hhigher : ∃ v, h u < h v) (t : ℤ) :
    t ≤ strictKeyCol G h w hconn u ↔ ∃ v, h u < h v ∧ SuperlevelReach G h w t u v := by
  classical
  have hne : (Finset.univ.filter fun v ↦ h u < h v).Nonempty := by
    obtain ⟨v, hv⟩ := hhigher
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  simp only [strictKeyCol, hne, ↓reduceDIte]
  constructor
  · intro hle
    have hmem := Finset.max'_mem
      ((Finset.univ.filter fun v ↦ h u < h v).image
        (fun v ↦ colHeight G h w u v (hconn u v))) (hne.image _)
    rw [Finset.mem_image] at hmem
    obtain ⟨v, hv, hveq⟩ := hmem
    refine ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
    rw [← le_colHeight_iff G h w (hconn u v), hveq]
    exact hle
  · rintro ⟨v, hv, hr⟩
    have hvmem : colHeight G h w u v (hconn u v) ∈
        (Finset.univ.filter fun x ↦ h u < h x).image
          (fun x ↦ colHeight G h w u x (hconn u x)) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    exact ((le_colHeight_iff G h w (hconn u v) t).mpr hr).trans (Finset.le_max' _ _ hvmem)

/-- On a connected plateau graph whose peaks have pairwise distinct elevations, the tie-broken
`keyCol` and `prominence` coincide identically with `strictKeyCol` and `strictProminence` for
every peak. -/
theorem keyCol_eq_strictKeyCol_of_injOn_peaks [LinearOrder V] (G : SimpleGraph V) (h : V → ℤ)
    (hconn : G.Connected) (hsep : ∀ ⦃u v : V⦄, G.Adj u v → h u ≠ h v)
    (hinj : ∀ ⦃p q : V⦄, IsPeak G h p → IsPeak G h q → h p = h q → p = q)
    {u : V} (hu : IsPeak G h u) :
    keyCol G h (surfaceWeight h) hconn u = strictKeyCol G h (surfaceWeight h) hconn u := by
  have hiff : (∃ v, DomLt h u v) ↔ (∃ v, h u < h v) := by
    constructor
    · rintro ⟨v, hv⟩
      rcases hv with hlt | ⟨heq, hult⟩
      · exact ⟨v, hlt⟩
      · have hv_not_peak : ¬ IsPeak G h v := fun hvp ↦ (ne_of_lt hult) (hinj hu hvp heq)
        simp only [IsPeak, not_forall, not_lt] at hv_not_peak
        obtain ⟨z, hadjz, hvz⟩ := hv_not_peak
        exact ⟨z, heq ▸ lt_of_le_of_ne hvz (hsep hadjz)⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, Or.inl hv⟩
  by_cases hhigher : ∃ v, h u < h v
  · have hhigher' : ∃ v, DomLt h u v := hiff.mpr hhigher
    apply le_antisymm
    · rw [le_strictKeyCol_iff G h (surfaceWeight h) hconn hhigher]
      obtain ⟨v, hv, hr⟩ := (le_keyCol_iff G h (surfaceWeight h) hconn hhigher' _).mp le_rfl
      rcases hv with hlt | ⟨heq, hult⟩
      · exact ⟨v, hlt, hr⟩
      · have hv_not_peak : ¬ IsPeak G h v := fun hvp ↦ (ne_of_lt hult) (hinj hu hvp heq)
        simp only [IsPeak, not_forall, not_lt] at hv_not_peak
        obtain ⟨z, hadjz, hvz⟩ := hv_not_peak
        have hltz : h v < h z := lt_of_le_of_ne hvz (hsep hadjz)
        have hkc_le : keyCol G h (surfaceWeight h) hconn u ≤ h v :=
          ((superlevelReach_iff_thresholdReachable
            (heightBounded_surfaceWeight G h) _ u v).mp hr).2.1
        have hvz_reach : SuperlevelReach G h (surfaceWeight h) (h v) v z := by
          refine ⟨Walk.cons hadjz Walk.nil, ?_⟩
          simp only [walkMinWeight_cons, walkMinWeight_nil, surfaceWeight_mk, le_min_iff]
          exact ⟨⟨le_rfl, le_of_lt hltz⟩, le_of_lt hltz⟩
        exact ⟨z, heq ▸ hltz,
          hr.trans (heightBounded_surfaceWeight G h) (hvz_reach.mono hkc_le)⟩
    · rw [le_keyCol_iff G h (surfaceWeight h) hconn hhigher']
      obtain ⟨v, hv, hr⟩ := (le_strictKeyCol_iff G h (surfaceWeight h) hconn hhigher _).mp le_rfl
      exact ⟨v, Or.inl hv, hr⟩
  · have hhigher' : ¬ ∃ v, DomLt h u v := mt hiff.mp hhigher
    classical
    have h1 : ¬ (Finset.univ.filter fun v ↦ DomLt h u v).Nonempty := by
      rintro ⟨v, hv⟩; exact hhigher' ⟨v, (Finset.mem_filter.mp hv).2⟩
    have h2 : ¬ (Finset.univ.filter fun v ↦ h u < h v).Nonempty := by
      rintro ⟨v, hv⟩; exact hhigher ⟨v, (Finset.mem_filter.mp hv).2⟩
    simp [keyCol, strictKeyCol, h1, h2]

/-- Corollary: prominence agrees with strict prominence on plateau graphs with distinct peak
elevations. -/
theorem prominence_eq_strictProminence_of_injOn_peaks [LinearOrder V] (G : SimpleGraph V)
    (h : V → ℤ) (hconn : G.Connected) (hsep : ∀ ⦃u v : V⦄, G.Adj u v → h u ≠ h v)
    (hinj : ∀ ⦃p q : V⦄, IsPeak G h p → IsPeak G h q → h p = h q → p = q)
    {u : V} (hu : IsPeak G h u) :
    prominence G h (surfaceWeight h) hconn u = strictProminence G h (surfaceWeight h) hconn u := by
  simp only [prominence, strictProminence,
    keyCol_eq_strictKeyCol_of_injOn_peaks G h hconn hsep hinj hu]

end FiniteProminence

end Prominence

/-! ### 8-Neighbor DEM King Grid (Section III.B) -/

section KingGrid

/-- The 8-neighbor Digital Elevation Model (DEM) grid graph on `Fin r × Fin c`: two distinct cells
are adjacent iff their row and column indices each differ by at most `1` (sharing an edge or a
corner), realized as the strong product `pathGraph r ⊠ pathGraph c`. -/
@[expose] def kingGrid (r c : ℕ) : SimpleGraph (Fin r × Fin c) :=
  SimpleGraph.pathGraph r ⊠ SimpleGraph.pathGraph c

instance instDecidableRelKingGridAdj (r c : ℕ) : DecidableRel (kingGrid r c).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.pathGraph r ⊠ SimpleGraph.pathGraph c).Adj)

theorem kingGrid_adj_iff {r c : ℕ} (u v : Fin r × Fin c) :
    (kingGrid r c).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ (pathGraph r).Adj u.1 v.1) ∧
        (u.2 = v.2 ∨ (pathGraph c).Adj u.2 v.2) :=
  SimpleGraph.strongProd_adj

/-- Any two vertices in `pathGraph n` are reachable. -/
private theorem preconnected_pathGraph_aux (n : ℕ) : (pathGraph n).Preconnected := by
  intro u v
  suffices ∀ (k : ℕ) (a b : Fin n), a.val + k = b.val → (pathGraph n).Reachable a b by
    rcases le_total u.val v.val with hle | hle
    · exact this (v.val - u.val) u v (by omega)
    · exact (this (u.val - v.val) v u (by omega)).symm
  intro k
  induction k with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    exact Reachable.refl a
  | succ k ih =>
    intro a b hab
    have ha' : a.val + 1 < n := by omega
    let a' : Fin n := ⟨a.val + 1, ha'⟩
    have hadj : (pathGraph n).Adj a a' := by
      rw [pathGraph_adj]
      exact Or.inl rfl
    exact (Adj.reachable hadj).trans (ih a' b (by simp [a']; omega))

/-- Every nonempty `r × c` 8-neighbor DEM king grid is connected. -/
theorem kingGrid_connected {r c : ℕ} (hr : 0 < r) (hc : 0 < c) : (kingGrid r c).Connected := by
  have : Nonempty (Fin r × Fin c) := ⟨(⟨0, hr⟩, ⟨0, hc⟩)⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  obtain ⟨p⟩ := preconnected_pathGraph_aux r u1 v1
  obtain ⟨q⟩ := preconnected_pathGraph_aux c u2 v2
  have h1 : (kingGrid r c).Reachable (u1, u2) (v1, u2) := by
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b d hadj _ ih =>
      refine (Adj.reachable ?_).trans ih
      rw [kingGrid_adj_iff]
      exact ⟨fun heq ↦ hadj.ne (congrArg Prod.fst heq), Or.inr hadj, Or.inl rfl⟩
  have h2 : (kingGrid r c).Reachable (v1, u2) (v1, v2) := by
    clear h1
    induction q with
    | nil => exact Reachable.refl _
    | @cons a b d hadj _ ih =>
      refine (Adj.reachable ?_).trans ih
      rw [kingGrid_adj_iff]
      exact ⟨fun heq ↦ hadj.ne (congrArg Prod.snd heq), Or.inl rfl, Or.inr hadj⟩
  exact h1.trans h2

/-- Every vertex in `pathGraph n` has at most `3` vertices equal or adjacent to it. -/
private theorem card_eq_or_adj_pathGraph_le_three (n : ℕ) (a : Fin n) :
    (Finset.univ.filter fun b : Fin n ↦ a = b ∨ (pathGraph n).Adj a b).card ≤ 3 := by
  have hsub : (Finset.univ.filter fun b : Fin n ↦ a = b ∨ (pathGraph n).Adj a b).image Fin.val ⊆
      {a.val - 1, a.val, a.val + 1} := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    rcases (Finset.mem_filter.mp hb).2 with rfl | hadj
    · simp
    · rw [pathGraph_adj] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have hinj : Set.InjOn Fin.val
      (Finset.univ.filter fun b : Fin n ↦ a = b ∨ (pathGraph n).Adj a b : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  calc
    (Finset.univ.filter fun b : Fin n ↦ a = b ∨ (pathGraph n).Adj a b).card
        = ((Finset.univ.filter fun b : Fin n ↦ a = b ∨ (pathGraph n).Adj a b).image Fin.val).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({a.val - 1, a.val, a.val + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp

/-- Every cell in the 8-neighbor king grid has degree at most `8` (Section III.B, line 98). -/
theorem kingGrid_degree_le_eight {r c : ℕ} (v : Fin r × Fin c) :
    (kingGrid r c).degree v ≤ 8 := by
  let S₁ := Finset.univ.filter fun a : Fin r ↦ v.1 = a ∨ (pathGraph r).Adj v.1 a
  let S₂ := Finset.univ.filter fun b : Fin c ↦ v.2 = b ∨ (pathGraph c).Adj v.2 b
  have hvmem : v ∈ S₁ ×ˢ S₂ := by
    simp [S₁, S₂]
  have hsub : (kingGrid r c).neighborFinset v ⊆ (S₁ ×ˢ S₂).erase v := by
    intro w hw
    rw [mem_neighborFinset, kingGrid_adj_iff] at hw
    rw [Finset.mem_erase, Finset.mem_product]
    exact ⟨hw.1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.2⟩⟩
  calc
    (kingGrid r c).degree v = ((kingGrid r c).neighborFinset v).card := rfl
    _ ≤ ((S₁ ×ˢ S₂).erase v).card := Finset.card_le_card hsub
    _ = (S₁ ×ˢ S₂).card - 1 := Finset.card_erase_of_mem hvmem
    _ = S₁.card * S₂.card - 1 := by rw [Finset.card_product]
    _ ≤ 3 * 3 - 1 := Nat.sub_le_sub_right
        (Nat.mul_le_mul (card_eq_or_adj_pathGraph_le_three r v.1)
          (card_eq_or_adj_pathGraph_le_three c v.2)) 1
    _ = 8 := rfl

/-- An `r × c` 8-neighbor DEM king grid has at most `4 * (r * c)` undirected edges. -/
theorem kingGrid_card_edgeFinset_le (r c : ℕ) :
    (kingGrid r c).edgeFinset.card ≤ 4 * (r * c) := by
  have hsum := (kingGrid r c).sum_degrees_eq_twice_card_edges
  have hle : ∑ v : Fin r × Fin c, (kingGrid r c).degree v ≤
      ∑ _v : Fin r × Fin c, (8 : ℕ) :=
    Finset.sum_le_sum fun v _ ↦ kingGrid_degree_le_eight v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hle
  omega

end KingGrid

/-! ### Plateau Contraction and Prominence Invariance (Section III.B) -/

section Plateaus

variable {V : Type*} (G : SimpleGraph V) (h : V → ℤ)

/-- The same-elevation subgraph of `(G, h)`: two vertices are adjacent iff they are adjacent in `G`
and have identical elevation. -/
def sameHeightGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ h u = h v
  symm := ⟨fun _ _ huv ↦ ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨fun _ hu ↦ G.loopless.irrefl _ hu.1⟩

/-- Reachability in `sameHeightGraph` preserves elevation. -/
theorem sameHeightGraph_reachable_height_eq {u v : V}
    (hr : (sameHeightGraph G h).Reachable u v) : h u = h v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

/-- Equivalence relation grouping cells into connected same-height plateaus (Section III.B). -/
def plateauSetoid : Setoid V where
  r u v := (sameHeightGraph G h).Reachable u v
  iseqv := ⟨fun u ↦ Reachable.refl u, fun hr ↦ hr.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The type of plateaus (connected same-height areas) of `(G, h)`. -/
def Plateau : Type _ := Quotient (plateauSetoid G h)

/-- Canonical projection mapping each cell to its plateau. -/
def toPlateau : V → Plateau G h := Quotient.mk (plateauSetoid G h)

/-- Well-defined elevation of a plateau. -/
def plateauHeight : Plateau G h → ℤ :=
  Quotient.lift h (fun _ _ hr ↦ sameHeightGraph_reachable_height_eq G h hr)

@[simp]
theorem plateauHeight_toPlateau (u : V) : plateauHeight G h (toPlateau G h u) = h u := by
  rfl

/-- The plateau adjacency graph: two distinct plateaus are adjacent iff some pair of cells in them
are adjacent in `G` (Section III.B, line 98). -/
def plateauGraph : SimpleGraph (Plateau G h) :=
  G.map (toPlateau G h)

theorem plateauGraph_adj_iff (P Q : Plateau G h) :
    (plateauGraph G h).Adj P Q ↔
      P ≠ Q ∧ ∃ u v : V, G.Adj u v ∧ toPlateau G h u = P ∧ toPlateau G h v = Q := by
  rfl

/-- Adjacent plateaus in `plateauGraph G h` always have strictly different elevations. -/
theorem plateauGraph_adj_height_ne {P Q : Plateau G h} (hadj : (plateauGraph G h).Adj P Q) :
    plateauHeight G h P ≠ plateauHeight G h Q := by
  rw [plateauGraph_adj_iff] at hadj
  obtain ⟨hne, u, v, huv, rfl, rfl⟩ := hadj
  intro heq
  apply hne
  exact Quotient.sound (Adj.reachable ⟨huv, heq⟩)

/-- Contracting plateaus preserves superlevel reachability at every elevation threshold `t`. -/
theorem plateau_superlevelReach_iff (t : ℤ) (u v : V) :
    SuperlevelReach (plateauGraph G h) (plateauHeight G h) (surfaceWeight (plateauHeight G h))
        t (toPlateau G h u) (toPlateau G h v) ↔
      SuperlevelReach G h (surfaceWeight h) t u v := by
  classical
  have hle : sameHeightGraph G h ≤ G := fun _ _ hadj ↦ hadj.1
  constructor
  · rintro ⟨p, hp⟩
    rw [walkMinWeight_surfaceWeight, le_walkMinHeight_iff] at hp
    suffices ∀ {P Q : Plateau G h} (q : (plateauGraph G h).Walk P Q),
        (∀ R ∈ q.support, t ≤ plateauHeight G h R) →
        ∀ a b : V, toPlateau G h a = P → toPlateau G h b = Q →
          SuperlevelReach G h (surfaceWeight h) t a b by
      exact this p hp u v rfl rfl
    intro P Q q hq
    induction q with
    | nil =>
      intro a b ha hb
      have hsame : (sameHeightGraph G h).Reachable a b := Quotient.exact (ha.trans hb.symm)
      obtain ⟨r⟩ := hsame
      refine ⟨r.map (Hom.ofLE hle), ?_⟩
      rw [walkMinWeight_surfaceWeight, le_walkMinHeight_iff]
      intro x hx
      have hta : t ≤ h a := by
        have := hq _ (Walk.start_mem_support Walk.nil)
        rw [← ha, plateauHeight_toPlateau] at this
        exact this
      have hax : h a = h x := by
        rw [Walk.support_map, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact sameHeightGraph_reachable_height_eq G h (r.takeUntil y hy).reachable
      exact hax ▸ hta
    | @cons P₁ P₂ P₃ hadj r ih =>
      intro a b ha hb
      obtain ⟨_, x, y, hxy, hx, hy⟩ := (plateauGraph_adj_iff G h P₁ P₂).mp hadj
      have hax : SuperlevelReach G h (surfaceWeight h) t a x := by
        have hsame : (sameHeightGraph G h).Reachable a x := Quotient.exact (ha.trans hx.symm)
        obtain ⟨s⟩ := hsame
        refine ⟨s.map (Hom.ofLE hle), ?_⟩
        rw [walkMinWeight_surfaceWeight, le_walkMinHeight_iff]
        intro z hz
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        have hta : t ≤ h a := by
          have := hq P₁ (by simp)
          rw [← ha, plateauHeight_toPlateau] at this
          exact this
        have haw := sameHeightGraph_reachable_height_eq G h (s.takeUntil w hw).reachable
        exact haw ▸ hta
      have hxy_r : SuperlevelReach G h (surfaceWeight h) t x y := by
        refine ⟨Walk.cons hxy Walk.nil, ?_⟩
        rw [walkMinWeight_surfaceWeight, walkMinHeight_cons, walkMinHeight_nil]
        have htx : t ≤ h x := by
          have := hq P₁ (by simp); rw [← hx, plateauHeight_toPlateau] at this; exact this
        have hty : t ≤ h y := by
          have := hq P₂ (by simp [Walk.start_mem_support])
          rw [← hy, plateauHeight_toPlateau] at this; exact this
        exact le_min htx hty
      have hyb : SuperlevelReach G h (surfaceWeight h) t y b :=
        ih (fun R hR ↦ hq R (by simp [hR])) y b hy hb
      exact (hax.trans (heightBounded_surfaceWeight G h) hxy_r).trans
        (heightBounded_surfaceWeight G h) hyb
  · rintro ⟨p, hp⟩
    rw [walkMinWeight_surfaceWeight, le_walkMinHeight_iff] at hp
    induction p with
    | nil =>
      exact superlevelReach_refl _ _ _ (hp _ (by simp))
    | @cons a b c hadj q ih =>
      have ha : t ≤ h a := hp a (by simp)
      have hb : t ≤ h b := hp b (by simp [Walk.start_mem_support])
      have hq := ih (fun x hx ↦ hp x (by simp [hx]))
      by_cases heq : toPlateau G h a = toPlateau G h b
      · rwa [heq]
      · have hadjP : (plateauGraph G h).Adj (toPlateau G h a) (toPlateau G h b) :=
          (plateauGraph_adj_iff G h _ _).mpr ⟨heq, a, b, hadj, rfl, rfl⟩
        have hab : SuperlevelReach (plateauGraph G h) (plateauHeight G h)
            (surfaceWeight (plateauHeight G h)) t (toPlateau G h a) (toPlateau G h b) := by
          refine ⟨Walk.cons hadjP Walk.nil, ?_⟩
          rw [walkMinWeight_surfaceWeight, walkMinHeight_cons, walkMinHeight_nil]
          exact le_min ha hb
        exact hab.trans (heightBounded_surfaceWeight _ _) hq

/-- Contracting plateaus preserves connectedness. -/
theorem plateauGraph_connected (hconn : G.Connected) : (plateauGraph G h).Connected := by
  have : Nonempty (Plateau G h) := ⟨toPlateau G h hconn.nonempty.some⟩
  refine ⟨fun P Q ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep P
  obtain ⟨v, rfl⟩ := Quotient.exists_rep Q
  obtain ⟨p⟩ := hconn u v
  obtain ⟨q, _⟩ := (plateau_superlevelReach_iff G h (walkMinHeight h p) u v).mpr
    ⟨p, by rw [walkMinWeight_surfaceWeight]⟩
  exact ⟨q⟩

/-- Contracting plateaus preserves pairwise col height for all cells (Section III.B). -/
theorem plateau_colHeight_eq [Fintype V] [Fintype (Plateau G h)]
    {u v : V} (hreach : G.Reachable u v) :
    colHeight (plateauGraph G h) (plateauHeight G h) (surfaceWeight (plateauHeight G h))
        (toPlateau G h u) (toPlateau G h v)
        (by
          obtain ⟨p⟩ := hreach
          obtain ⟨q, _⟩ := (plateau_superlevelReach_iff G h (walkMinHeight h p) u v).mpr
            ⟨p, by rw [walkMinWeight_surfaceWeight]⟩
          exact ⟨q⟩) =
      colHeight G h (surfaceWeight h) u v hreach := by
  apply le_antisymm
  · rw [le_colHeight_iff]
    exact (plateau_superlevelReach_iff G h _ u v).mp ((le_colHeight_iff _ _ _ _ _).mp le_rfl)
  · rw [le_colHeight_iff]
    exact (plateau_superlevelReach_iff G h _ u v).mpr ((le_colHeight_iff _ _ _ _ _).mp le_rfl)

/-- Contracting plateaus preserves strict prominence of every cell (Section III.B). -/
theorem plateau_strictProminence_eq [Fintype V] [Fintype (Plateau G h)]
    (hconn : G.Connected) (u : V) :
    strictProminence (plateauGraph G h) (plateauHeight G h) (surfaceWeight (plateauHeight G h))
        (plateauGraph_connected G h hconn) (toPlateau G h u) =
      strictProminence G h (surfaceWeight h) hconn u := by
  unfold strictProminence
  rw [plateauHeight_toPlateau]
  congr 1
  have hiff : (∃ Q : Plateau G h, plateauHeight G h (toPlateau G h u) < plateauHeight G h Q) ↔
      (∃ v : V, h u < h v) := by
    constructor
    · rintro ⟨Q, hQ⟩
      obtain ⟨v, rfl⟩ := Quotient.exists_rep Q
      exact ⟨v, hQ⟩
    · rintro ⟨v, hv⟩
      exact ⟨toPlateau G h v, hv⟩
  by_cases hhigher : ∃ v : V, h u < h v
  · have hhigherP := hiff.mpr hhigher
    apply le_antisymm
    · rw [le_strictKeyCol_iff G h (surfaceWeight h) hconn hhigher]
      obtain ⟨Q, hQ, hr⟩ := (le_strictKeyCol_iff _ _ _ _ hhigherP _).mp le_rfl
      obtain ⟨v, rfl⟩ := Quotient.exists_rep Q
      exact ⟨v, hQ, (plateau_superlevelReach_iff G h _ u v).mp hr⟩
    · rw [le_strictKeyCol_iff _ _ _ _ hhigherP]
      obtain ⟨v, hv, hr⟩ := (le_strictKeyCol_iff G h (surfaceWeight h) hconn hhigher _).mp le_rfl
      exact ⟨toPlateau G h v, hv, (plateau_superlevelReach_iff G h _ u v).mpr hr⟩
  · have hhigherP : ¬ ∃ Q, plateauHeight G h (toPlateau G h u) < plateauHeight G h Q :=
      mt hiff.mp hhigher
    classical
    have h1 : ¬ (Finset.univ.filter fun Q ↦
        h u < plateauHeight G h Q).Nonempty := by
      rintro ⟨Q, hQ⟩
      exact hhigherP ⟨Q, (Finset.mem_filter.mp hQ).2⟩
    have h2 : ¬ (Finset.univ.filter fun v ↦ h u < h v).Nonempty := by
      rintro ⟨v, hv⟩
      exact hhigher ⟨v, (Finset.mem_filter.mp hv).2⟩
    simp [strictKeyCol, h1, h2]

/-- The number of plateaus is at most the number of cells (Section III.C, line 115). -/
theorem card_plateau_le [Fintype V] [Fintype (Plateau G h)] :
    Fintype.card (Plateau G h) ≤ Fintype.card V :=
  Fintype.card_le_of_surjective (toPlateau G h) Quotient.exists_rep

/-- The number of undirected edges in the plateau graph does not exceed the number of undirected
edges in the underlying cell graph (hence `≤ 4 * (r * c)` on an `r × c` 8-neighbor DEM grid). -/
theorem card_edgeFinset_plateauGraph_le
    [Fintype G.edgeSet] [Fintype (plateauGraph G h).edgeSet] :
    (plateauGraph G h).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  have hsub : (plateauGraph G h).edgeFinset ⊆ G.edgeFinset.image (Sym2.map (toPlateau G h)) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ P Q =>
      rw [mem_edgeSet] at he
      obtain ⟨_, u, v, hadj, rfl, rfl⟩ := (plateauGraph_adj_iff G h P Q).mp he
      exact Finset.mem_image.mpr ⟨s(u, v), G.mem_edgeFinset.mpr hadj, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end Plateaus

end Papers.arxiv_2607_26496
