module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, Zixuan Xu, "Generalized short
   monochromatic odd cycles", arXiv:2609.17773, https://arxiv.org/abs/2609.17773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Core Definitions for Generalized Short Monochromatic Odd Cycles

This module formalizes the foundational objects from Sammy Luo and Zixuan Xu,
"Generalized Short Monochromatic Odd Cycles" (`arXiv:2609.17773`), built on Mathlib's
`SimpleGraph` API under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_17773.closedBallVerts`, `Papers.arxiv_2609_17773.closedBall`:
  the closed graph ball $B_G(v, \rho) = \{u \in V(G) : \dist_G(u, v) \le \rho\}$ and its induced
  subgraph, together with connectedness, diameter bounds (`≤ 2 * ρ`), and local-to-global
  colorability on finite graphs.
- `Papers.arxiv_2609_17773.HasOddCycleAtMost`, `Papers.arxiv_2609_17773.oddCycleRamseyLen`:
  the Erdős–Graham odd-cycle Ramsey length $L(k)$.
- `Papers.arxiv_2609_17773.HasSmallHighChromaticSubgraph`,
  `Papers.arxiv_2609_17773.chromaticDiamRamsey`: the bounded-diameter high-chromatic-number
  Ramsey function $L_r(k)$, its attainment and threshold equivalences, and the $r = 2$
  correspondence `L(k) ≤ 2 * L_2(k) + 1`.
-/

public section

namespace Papers.arxiv_2609_17773

/-! ### 1. Closed Graph Balls -/

section ClosedBall

variable {V : Type*} (G : SimpleGraph V) (v : V) (ρ : ℕ)

/-- The vertex set of the closed graph ball `B_G(v, ρ) = {u ∈ V(G) | edist u v ≤ ρ}`. -/
def closedBallVerts : Set V := G.ball v ((ρ : ℕ∞) + 1)

/-- Definitional unfolding of `closedBallVerts`. -/
theorem closedBallVerts_def : closedBallVerts G v ρ = G.ball v ((ρ : ℕ∞) + 1) := by rfl

variable {G v ρ}

/-- Membership in `closedBallVerts G v ρ` holds iff `G.edist u v ≤ ρ`. -/
@[simp, grind =]
theorem mem_closedBallVerts_iff {u : V} :
    u ∈ closedBallVerts G v ρ ↔ G.edist u v ≤ (ρ : ℕ∞) := by
  rw [closedBallVerts, SimpleGraph.mem_ball, ENat.lt_add_one_iff (ENat.natCast_ne_top ρ)]

/-- The center vertex `v` belongs to `closedBallVerts G v ρ`. -/
theorem mem_closedBallVerts_self (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    v ∈ closedBallVerts G v ρ := by simp

/-- Every closed ball has a nonempty vertex set, containing its center `v`. -/
theorem nonempty_closedBallVerts (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    (closedBallVerts G v ρ).Nonempty := ⟨v, mem_closedBallVerts_self G v ρ⟩

/-- Monotonicity of `closedBallVerts` in the radius `ρ`. -/
theorem closedBallVerts_mono {ρ₁ ρ₂ : ℕ} (h : ρ₁ ≤ ρ₂) :
    closedBallVerts G v ρ₁ ⊆ closedBallVerts G v ρ₂ := by
  intro u hu
  rw [mem_closedBallVerts_iff] at hu ⊢
  exact hu.trans (by exact_mod_cast h)

/-- The closed ball of radius `0` consists solely of its center `v`. -/
@[simp]
theorem closedBallVerts_zero (G : SimpleGraph V) (v : V) :
    closedBallVerts G v 0 = {v} := by
  ext u
  simp [SimpleGraph.edist_eq_zero_iff]

/-- Every vertex on a walk of length at most `ρ` starting at `v` lies in
`closedBallVerts G v ρ`. -/
theorem mem_closedBallVerts_of_mem_walk_support {v u : V} {ρ : ℕ}
    {w : G.Walk v u} (hw : w.length ≤ ρ) {z : V} (hz : z ∈ w.support) :
    z ∈ closedBallVerts G v ρ := by
  classical
  rw [mem_closedBallVerts_iff, SimpleGraph.edist_comm]
  have htake : (w.takeUntil z hz).length + (w.dropUntil z hz).length = w.length := by
    rw [← SimpleGraph.Walk.length_append, w.take_spec hz]
  have hle : ((w.takeUntil z hz).length : ℕ∞) ≤ (ρ : ℕ∞) := by
    exact_mod_cast (Nat.le.intro htake).trans hw
  exact (SimpleGraph.edist_le (w.takeUntil z hz)).trans hle

/-- The closed ball `B_G(v, ρ)` viewed as the induced subgraph on `closedBallVerts G v ρ`. -/
abbrev closedBall (G : SimpleGraph V) (v : V) (ρ : ℕ) : SimpleGraph (closedBallVerts G v ρ) :=
  G.induce (closedBallVerts G v ρ)

/-- Definitional unfolding of `closedBall`. -/
theorem closedBall_def (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    closedBall G v ρ = G.induce (closedBallVerts G v ρ) := by rfl

/-- Adjacency in `closedBall G v ρ` is adjacency in `G` on the underlying vertices. -/
theorem closedBall_adj {x y : closedBallVerts G v ρ} :
    (closedBall G v ρ).Adj x y ↔ G.Adj x.1 y.1 := by rfl

/-- A closed ball of radius `0` has a single vertex and is `r`-colorable for all `r ≥ 1`. -/
theorem colorable_closedBall_zero (G : SimpleGraph V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    (closedBall G v 0).Colorable r := by
  have : Subsingleton (closedBallVerts G v 0) :=
    ⟨fun x y ↦ Subtype.ext (by
      have hx : x.1 = v := by simpa using x.2
      have hy : y.1 = v := by simpa using y.2
      exact hx.trans hy.symm)⟩
  have hbot : closedBall G v 0 = ⊥ := by
    ext x y
    exact ⟨fun h ↦ ((closedBall G v 0).ne_of_adj h (Subsingleton.elim x y)).elim, False.elim⟩
  exact (SimpleGraph.colorable_one_iff.mpr hbot).mono hr

/-- Every vertex in `closedBall G v ρ` has internal extended distance at most `ρ` from `v`. -/
theorem edist_closedBall_center_le (G : SimpleGraph V) (v : V) (ρ : ℕ)
    (u : closedBallVerts G v ρ) :
    (closedBall G v ρ).edist ⟨v, mem_closedBallVerts_self G v ρ⟩ u ≤ (ρ : ℕ∞) := by
  have hvu : G.edist v u.1 ≤ (ρ : ℕ∞) := by
    rw [SimpleGraph.edist_comm]
    exact mem_closedBallVerts_iff.mp u.2
  have hne : G.edist v u.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) hvu
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hplen : p.length ≤ ρ := by exact_mod_cast hp.symm ▸ hvu
  have hmem : ∀ z ∈ p.support, z ∈ closedBallVerts G v ρ := fun z hz ↦
    mem_closedBallVerts_of_mem_walk_support hplen hz
  let p' : (closedBall G v ρ).Walk ⟨v, mem_closedBallVerts_self G v ρ⟩ u :=
    p.induce (closedBallVerts G v ρ) hmem
  have hlen : p'.length = p.length := by
    rw [← SimpleGraph.Walk.length_map (f := (SimpleGraph.Embedding.induce _).toHom),
      SimpleGraph.Walk.map_induce]
    rfl
  calc
    (closedBall G v ρ).edist ⟨v, mem_closedBallVerts_self G v ρ⟩ u
      ≤ (p'.length : ℕ∞) := SimpleGraph.edist_le p'
    _ = (p.length : ℕ∞) := by rw [hlen]
    _ = G.edist v u.1 := hp
    _ ≤ (ρ : ℕ∞) := hvu

/-- The center `⟨v, _⟩` has eccentricity at most `ρ` inside `closedBall G v ρ`. -/
theorem eccent_closedBall_center_le (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    (closedBall G v ρ).eccent ⟨v, mem_closedBallVerts_self G v ρ⟩ ≤ (ρ : ℕ∞) :=
  (SimpleGraph.eccent_le_iff _ _).mpr (edist_closedBall_center_le G v ρ)

/-- Every closed ball `closedBall G v ρ` is connected. -/
theorem connected_closedBall (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    (closedBall G v ρ).Connected where
  nonempty := (nonempty_closedBallVerts G v ρ).to_subtype
  preconnected x y := by
    have hx := SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) (edist_closedBall_center_le G v ρ x))
    have hy := SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) (edist_closedBall_center_le G v ρ y))
    exact hx.symm.trans hy

/-- The extended diameter of `closedBall G v ρ` is at most `2 * ρ`. -/
theorem ediam_closedBall_le (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    (closedBall G v ρ).ediam ≤ 2 * (ρ : ℕ∞) := by
  refine (SimpleGraph.ediam_le_two_mul_eccent ⟨v, mem_closedBallVerts_self G v ρ⟩).trans ?_
  exact mul_le_mul_right (eccent_closedBall_center_le G v ρ) 2

/-- The diameter of `closedBall G v ρ` is at most `2 * ρ`. -/
theorem diam_closedBall_le (G : SimpleGraph V) (v : V) (ρ : ℕ) :
    (closedBall G v ρ).diam ≤ 2 * ρ := by
  have h : (closedBall G v ρ).ediam ≤ ((2 * ρ : ℕ) : ℕ∞) := by
    simpa [Nat.cast_mul] using ediam_closedBall_le G v ρ
  exact ENat.toNat_le_of_le_natCast h

/-- On a finite graph, if every closed ball of radius `Fintype.card V` is `r`-colorable, then the
entire graph `G` is `r`-colorable. -/
theorem colorable_of_forall_closedBall_colorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ}
    (hball : ∀ v : V, (closedBall G v (Fintype.card V)).Colorable r) :
    G.Colorable r := by
  rw [SimpleGraph.colorable_iff_forall_connectedComponent]
  intro c
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have hsub : ∀ u : c, u.1 ∈ closedBallVerts G v (Fintype.card V) := by
    intro u
    rw [mem_closedBallVerts_iff]
    have hreach : G.Reachable v u.1 := c.reachable_of_mem_supp hv u.2
    obtain ⟨p, hpath, hlen⟩ := hreach.exists_path_of_dist
    have hnodup : p.support.Nodup := hpath.support_nodup
    have hcard : p.support.length ≤ Fintype.card V := hnodup.length_le_card
    have hplen : p.length ≤ Fintype.card V := by
      rw [SimpleGraph.Walk.length_support] at hcard
      omega
    rw [SimpleGraph.edist_comm, ← hreach.coe_dist_eq_edist, ← hlen]
    exact_mod_cast hplen
  let f : c.toSimpleGraph →g closedBall G v (Fintype.card V) :=
    { toFun := fun u ↦ ⟨u.1, hsub u⟩
      map_rel' := fun hadj ↦ hadj }
  exact (hball v).of_hom f

end ClosedBall

/-! ### 2. Bounded-Length Odd Cycles and Bounded-Diameter High-Chromatic Subgraphs -/

section RamseyProblems

/-- Predicate asserting that `G` contains a simple odd cycle of length at most `d`. -/
def HasOddCycleAtMost {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ c.length ≤ d

/-- Definitional unfolding of `HasOddCycleAtMost`. -/
theorem hasOddCycleAtMost_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasOddCycleAtMost G d =
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ c.length ≤ d) := by rfl

/-- Characterization of `HasOddCycleAtMost`. -/
@[simp]
theorem hasOddCycleAtMost_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    HasOddCycleAtMost G d ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ c.length ≤ d := by rfl

/-- Monotonicity of `HasOddCycleAtMost` in the length bound `d`. -/
theorem HasOddCycleAtMost.mono {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasOddCycleAtMost G d₁) : HasOddCycleAtMost G d₂ :=
  let ⟨u, c, hc, hodd, hlen⟩ := h; ⟨u, c, hc, hodd, hlen.trans hd⟩

/-- The Erdős–Graham odd-cycle Ramsey length `L(k)`: the least `d` such that every
`k`-edge-coloring of `K_{2^k + 1}` contains a monochromatic odd cycle of length at most `d`. -/
noncomputable def oddCycleRamseyLen (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k),
    ∃ i : Fin k, HasOddCycleAtMost (C.labelGraph i) d}

/-- Definitional unfolding of `oddCycleRamseyLen`. -/
theorem oddCycleRamseyLen_def (k : ℕ) :
    oddCycleRamseyLen k =
      sInf {d : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k),
        ∃ i : Fin k, HasOddCycleAtMost (C.labelGraph i) d} := by rfl

/-- Predicate asserting that `G` contains a connected nonempty subgraph `H` of finite diameter
at most `d` (`H.coe.ediam ≠ ⊤` guards against `diam`'s totalized `0` on infinite-diameter graphs)
and chromatic number at least `r + 1`. -/
def HasSmallHighChromaticSubgraph {V : Type*} (G : SimpleGraph V) (r d : ℕ) : Prop :=
  ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.Connected ∧ H.coe.ediam ≠ ⊤ ∧
    H.coe.diam ≤ d ∧ ((r + 1 : ℕ) : ℕ∞) ≤ H.coe.chromaticNumber

/-- Definitional unfolding of `HasSmallHighChromaticSubgraph`. -/
theorem hasSmallHighChromaticSubgraph_def {V : Type*} (G : SimpleGraph V) (r d : ℕ) :
    HasSmallHighChromaticSubgraph G r d =
      (∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.Connected ∧ H.coe.ediam ≠ ⊤ ∧
        H.coe.diam ≤ d ∧ ((r + 1 : ℕ) : ℕ∞) ≤ H.coe.chromaticNumber) := by rfl

/-- Characterization of `HasSmallHighChromaticSubgraph`. -/
@[simp]
theorem hasSmallHighChromaticSubgraph_iff {V : Type*} {G : SimpleGraph V} {r d : ℕ} :
    HasSmallHighChromaticSubgraph G r d ↔
      ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.Connected ∧ H.coe.ediam ≠ ⊤ ∧
        H.coe.diam ≤ d ∧ ((r + 1 : ℕ) : ℕ∞) ≤ H.coe.chromaticNumber := by rfl

/-- Extended-diameter characterization of `HasSmallHighChromaticSubgraph`, guarding against
totalized `diam = 0` on infinite graphs. -/
theorem hasSmallHighChromaticSubgraph_iff_ediam {V : Type*} {G : SimpleGraph V} {r d : ℕ} :
    HasSmallHighChromaticSubgraph G r d ↔
      ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.ediam ≤ (d : ℕ∞) ∧
        ((r + 1 : ℕ) : ℕ∞) ≤ H.coe.chromaticNumber := by
  constructor
  · rintro ⟨H, hne, _, hnt, hdiam, hchi⟩
    have hed : H.coe.ediam ≤ (d : ℕ∞) := by
      rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hnt]
      exact_mod_cast hdiam
    exact ⟨H, hne, hed, hchi⟩
  · rintro ⟨H, hne, hed, hchi⟩
    have : Nonempty H.verts := hne.to_subtype
    have hnt : H.coe.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hed
    exact ⟨H, hne, SimpleGraph.connected_of_ediam_ne_top hnt, hnt,
      ENat.toNat_le_of_le_natCast hed, hchi⟩

/-- On finite graphs, connectedness prevents `ediam = ⊤`, so `HasSmallHighChromaticSubgraph`
reduces directly to `H.verts.Nonempty ∧ H.coe.Connected ∧ H.coe.diam ≤ d ∧ r + 1 ≤ χ(H)`. -/
theorem hasSmallHighChromaticSubgraph_iff_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} {r d : ℕ} :
    HasSmallHighChromaticSubgraph G r d ↔
      ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.Connected ∧
        H.coe.diam ≤ d ∧ ((r + 1 : ℕ) : ℕ∞) ≤ H.coe.chromaticNumber := by
  constructor
  · rintro ⟨H, hne, hconn, _, hdiam, hchi⟩
    exact ⟨H, hne, hconn, hdiam, hchi⟩
  · rintro ⟨H, hne, hconn, hdiam, hchi⟩
    have : Nonempty H.verts := hne.to_subtype
    have : Finite H.verts := Subtype.finite
    exact ⟨H, hne, hconn, SimpleGraph.connected_iff_ediam_ne_top.mp hconn, hdiam, hchi⟩

/-- Monotonicity of `HasSmallHighChromaticSubgraph` in the diameter bound `d`. -/
theorem HasSmallHighChromaticSubgraph.mono {V : Type*} {G : SimpleGraph V} {r d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasSmallHighChromaticSubgraph G r d₁) :
    HasSmallHighChromaticSubgraph G r d₂ :=
  let ⟨H, hne, hconn, hnt, hdiam, hchi⟩ := h; ⟨H, hne, hconn, hnt, hdiam.trans hd, hchi⟩

private lemma add_one_le_chromaticNumber_of_not_colorable {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hnc : ¬ G.Colorable r) : ((r + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  have hlt : (r : ℕ∞) < G.chromaticNumber := by
    by_contra! hle
    exact hnc (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
  exact Order.add_one_le_of_lt hlt

/-- If the closed ball `closedBall G v ρ` is not `r`-colorable, then `G` contains a connected
subgraph of diameter at most `2 * ρ` and chromatic number at least `r + 1`. -/
theorem hasSmallHighChromaticSubgraph_of_closedBall {V : Type*} {G : SimpleGraph V}
    {v : V} {ρ r : ℕ} (hnc : ¬ (closedBall G v ρ).Colorable r) :
    HasSmallHighChromaticSubgraph G r (2 * ρ) := by
  rw [hasSmallHighChromaticSubgraph_iff_ediam]
  let H : G.Subgraph := (⊤ : G.Subgraph).induce (closedBallVerts G v ρ)
  have hcoe : H.coe = closedBall G v ρ := (G.induce_eq_coe_induce_top _).symm
  refine ⟨H, nonempty_closedBallVerts G v ρ, ?_, ?_⟩
  · rw [hcoe]; exact (ediam_closedBall_le G v ρ).trans (by norm_cast)
  · rw [hcoe]; exact add_one_le_chromaticNumber_of_not_colorable hnc

/-- The generalized chromatic-diameter Ramsey length `L_r(k)`: the least `d` such that every
`k`-edge-coloring of `K_{r^k + 1}` contains a monochromatic connected subgraph of diameter at most
`d` and chromatic number at least `r + 1`. -/
noncomputable def chromaticDiamRamsey (r k : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
    ∃ i : Fin k, HasSmallHighChromaticSubgraph (C.labelGraph i) r d}

/-- Definitional unfolding of `chromaticDiamRamsey`. -/
theorem chromaticDiamRamsey_def (r k : ℕ) :
    chromaticDiamRamsey r k =
      sInf {d : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
        ∃ i : Fin k, HasSmallHighChromaticSubgraph (C.labelGraph i) r d} := by rfl

/-- Every `k`-edge-coloring of `K_{r^k + 1}` contains a monochromatic connected subgraph of
diameter at most `r ^ k` and chromatic number at least `r + 1`. -/
theorem exists_monochromatic_highChromatic_bound (r k : ℕ) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
      ∃ i : Fin k, HasSmallHighChromaticSubgraph (C.labelGraph i) r (r ^ k) := by
  intro C
  have htop_nc : ¬ (⊤ : SimpleGraph (Fin (r ^ k + 1))).Colorable (∏ _ : Fin k, r) := by
    intro hcol
    have hcard := hcol.card_le_of_pairwise_adj id (fun _ _ hne ↦ hne)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ] at hcard
    omega
  obtain ⟨i, hi⟩ :=
    SimpleGraph.exists_not_colorable_labelGraph_of_not_colorable_prod C (fun _ ↦ r) htop_nc
  rw [SimpleGraph.colorable_iff_forall_connectedComponent] at hi
  push Not at hi
  obtain ⟨c, hc⟩ := hi
  refine ⟨i, ?_⟩
  rw [hasSmallHighChromaticSubgraph_iff_ediam]
  let H : (C.labelGraph i).Subgraph := (⊤ : (C.labelGraph i).Subgraph).induce c.supp
  let e : H.coe ≃g c.toSimpleGraph :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro x y; simp [H]; rfl }
  refine ⟨H, c.nonempty_supp, ?_, ?_⟩
  · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    rw [← e.edist_eq x y]
    have hreach : c.toSimpleGraph.Reachable (e x) (e y) := c.connected_toSimpleGraph (e x) (e y)
    obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
    have hcard : (p.support.map Subtype.val).length ≤ Fintype.card (Fin (r ^ k + 1)) :=
      (hp_path.support_nodup.map Subtype.val_injective).length_le_card
    have hplen : p.length ≤ r ^ k := by
      rw [List.length_map, SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
      omega
    rw [← hreach.coe_dist_eq_edist, ← hp_len]
    exact_mod_cast hplen
  · exact add_one_le_chromaticNumber_of_not_colorable fun hcol ↦ hc (hcol.of_hom e.symm.toHom)

/-- Attainment for `chromaticDiamRamsey`: every `k`-edge-coloring of `K_{r^k + 1}` has a
monochromatic subgraph of diameter at most `chromaticDiamRamsey r k` and chromatic number at least
`r + 1`. -/
theorem chromaticDiamRamsey_spec (r k : ℕ) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
      ∃ i : Fin k,
        HasSmallHighChromaticSubgraph (C.labelGraph i) r (chromaticDiamRamsey r k) := by
  rw [chromaticDiamRamsey_def]
  let S : Set ℕ := {d : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
    ∃ i : Fin k, HasSmallHighChromaticSubgraph (C.labelGraph i) r d}
  exact Nat.sInf_mem (s := S) ⟨r ^ k, exists_monochromatic_highChromatic_bound r k⟩

/-- Upper-threshold characterization of `chromaticDiamRamsey`. -/
theorem chromaticDiamRamsey_le_iff {r k d : ℕ} :
    chromaticDiamRamsey r k ≤ d ↔
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
        ∃ i : Fin k, HasSmallHighChromaticSubgraph (C.labelGraph i) r d := by
  refine ⟨fun h C ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨i, hi⟩ := chromaticDiamRamsey_spec r k C
  exact ⟨i, hi.mono h⟩

/-- Lower-threshold characterization of `chromaticDiamRamsey`: `d ≤ L_r(k)` iff every `m < d`
admits a `k`-edge-coloring of `K_{r^k + 1}` avoiding small high-chromatic subgraphs of diameter
at most `m`. -/
theorem le_chromaticDiamRamsey_iff {r k d : ℕ} :
    d ≤ chromaticDiamRamsey r k ↔
      ∀ m < d, ∃ C : SimpleGraph.TopEdgeLabeling (Fin (r ^ k + 1)) (Fin k),
        ∀ i : Fin k, ¬ HasSmallHighChromaticSubgraph (C.labelGraph i) r m := by
  have hle : d ≤ chromaticDiamRamsey r k ↔ ∀ m < d, m < chromaticDiamRamsey r k := by
    refine ⟨fun h m hm ↦ lt_of_lt_of_le hm h, fun h ↦ by_contra fun hlt ↦ ?_⟩
    exact (lt_self_iff_false _).mp (h (chromaticDiamRamsey r k) (not_le.mp hlt))
  rw [hle]
  refine forall₂_congr fun m _ ↦ ?_
  rw [← not_le, chromaticDiamRamsey_le_iff]
  push Not
  rfl

private lemma edist_le_of_mem_closed_walk {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {r : V} (w : G.Walk r r) (hw : w.length ≤ 2 * d + 1)
    {x y : V} (hx : x ∈ w.support) (hy : y ∈ w.support) :
    G.edist x y ≤ (d : ℕ∞) := by
  classical
  have hsupp : w.support =
      (w.takeUntil x hx).support ++ (w.dropUntil x hx).support.tail := by
    conv_lhs => rw [← w.take_spec hx]
    exact SimpleGraph.Walk.support_append _ _
  have hxy : y ∈ (w.takeUntil x hx).support ∨ y ∈ (w.dropUntil x hx).support := by
    rw [hsupp, List.mem_append] at hy
    exact hy.imp_right fun ht ↦ List.mem_of_mem_tail ht
  rcases hxy with hy₁ | hy₂
  · let p₁ : G.Walk y x := (w.takeUntil x hx).dropUntil y hy₁
    let p₂ : G.Walk x y := (w.dropUntil x hx).append ((w.takeUntil x hx).takeUntil y hy₁)
    have hsum : p₁.length + p₂.length = w.length := by
      have h₁ : ((w.takeUntil x hx).takeUntil y hy₁).length + p₁.length =
          (w.takeUntil x hx).length := by
        rw [← SimpleGraph.Walk.length_append, (w.takeUntil x hx).take_spec hy₁]
      have h₂ : (w.takeUntil x hx).length + (w.dropUntil x hx).length = w.length := by
        rw [← SimpleGraph.Walk.length_append, w.take_spec hx]
      simp only [p₂, SimpleGraph.Walk.length_append]; omega
    rcases (show p₁.length ≤ d ∨ p₂.length ≤ d by omega) with h₁ | h₂
    · rw [SimpleGraph.edist_comm]; exact (SimpleGraph.edist_le p₁).trans (by exact_mod_cast h₁)
    · exact (SimpleGraph.edist_le p₂).trans (by exact_mod_cast h₂)
  · let p₁ : G.Walk x y := (w.dropUntil x hx).takeUntil y hy₂
    let p₂ : G.Walk y x := ((w.dropUntil x hx).dropUntil y hy₂).append (w.takeUntil x hx)
    have hsum : p₁.length + p₂.length = w.length := by
      have h₁ : p₁.length + ((w.dropUntil x hx).dropUntil y hy₂).length =
          (w.dropUntil x hx).length := by
        rw [← SimpleGraph.Walk.length_append, (w.dropUntil x hx).take_spec hy₂]
      have h₂ : (w.takeUntil x hx).length + (w.dropUntil x hx).length = w.length := by
        rw [← SimpleGraph.Walk.length_append, w.take_spec hx]
      simp only [p₂, SimpleGraph.Walk.length_append]; omega
    rcases (show p₁.length ≤ d ∨ p₂.length ≤ d by omega) with h₁ | h₂
    · exact (SimpleGraph.edist_le p₁).trans (by exact_mod_cast h₁)
    · rw [SimpleGraph.edist_comm]; exact (SimpleGraph.edist_le p₂).trans (by exact_mod_cast h₂)

/-- Equivalence for `r = 2`: a graph `G` contains a connected subgraph of finite diameter at most
`d` and chromatic number at least `3` if and only if it contains an odd cycle of length at most
`2 * d + 1`. -/
theorem hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost
    {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasSmallHighChromaticSubgraph G 2 d ↔ HasOddCycleAtMost G (2 * d + 1) := by
  rw [hasSmallHighChromaticSubgraph_iff_ediam, hasOddCycleAtMost_iff]
  constructor
  · rintro ⟨H, ⟨v₀, hv₀⟩, hed, hchi⟩
    have : Nonempty H.verts := ⟨⟨v₀, hv₀⟩⟩
    have hconn : H.coe.Connected :=
      SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hed)
    have hnc : ¬ H.coe.Colorable 2 := fun hcol ↦ by
      have : ((3 : ℕ) : ℕ∞) ≤ 2 := hchi.trans hcol.chromaticNumber_le
      norm_cast at this
    let col : H.verts → Fin 2 := fun x ↦ Fin.ofNat 2 (H.coe.dist ⟨v₀, hv₀⟩ x)
    have hex : ∃ x y : H.verts, H.coe.Adj x y ∧ col x = col y := by
      by_contra! hvalid
      exact hnc (SimpleGraph.Coloring.mk col (fun hadj ↦ hvalid _ _ hadj)).colorable
    obtain ⟨x, y, hadj, hcol⟩ := hex
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨v₀, hv₀⟩ x
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist ⟨v₀, hv₀⟩ y
    have hpx : p.length ≤ d := by
      have hdist : (H.coe.dist ⟨v₀, hv₀⟩ x : ℕ∞) ≤ (d : ℕ∞) := by
        rw [(hconn ⟨v₀, hv₀⟩ x).coe_dist_eq_edist]
        exact SimpleGraph.edist_le_ediam.trans hed
      rw [hp]; exact_mod_cast hdist
    have hqy : q.length ≤ d := by
      have hdist : (H.coe.dist ⟨v₀, hv₀⟩ y : ℕ∞) ≤ (d : ℕ∞) := by
        rw [(hconn ⟨v₀, hv₀⟩ y).coe_dist_eq_edist]
        exact SimpleGraph.edist_le_ediam.trans hed
      rw [hq]; exact_mod_cast hdist
    let w : H.coe.Walk ⟨v₀, hv₀⟩ ⟨v₀, hv₀⟩ := (p.concat hadj).append q.reverse
    have hmod : p.length % 2 = q.length % 2 := by simpa [col, hp, hq] using congrArg Fin.val hcol
    have hw_odd : Odd w.length := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse]
      exact Nat.odd_iff.mpr (by omega)
    have hw_len : w.length ≤ 2 * d + 1 := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse]
      omega
    obtain ⟨u', c', hc', hcodd, hclen, _⟩ :=
      SimpleGraph.Walk.exists_isCycle_odd_length_le hw_odd
    refine ⟨H.hom u', c'.map H.hom, ?_, ?_, ?_⟩
    · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.coe_injective).mpr hc'
    · rw [SimpleGraph.Walk.length_map]; exact hcodd
    · rw [SimpleGraph.Walk.length_map]; exact hclen.trans hw_len
  · rintro ⟨u, c, _, hodd, hlen⟩
    let s : Set V := {x | x ∈ c.support}
    let H : G.Subgraph := (⊤ : G.Subgraph).induce s
    have hcoe : H.coe = G.induce s := (G.induce_eq_coe_induce_top s).symm
    let c' : (G.induce s).Walk ⟨u, c.start_mem_support⟩ ⟨u, c.end_mem_support⟩ :=
      c.induce s (fun _ hx ↦ hx)
    have hclen' : c'.length = c.length := by
      rw [← SimpleGraph.Walk.length_map (f := (SimpleGraph.Embedding.induce _).toHom),
        SimpleGraph.Walk.map_induce]
      rfl
    refine ⟨H, ⟨u, c.start_mem_support⟩, ?_, ?_⟩
    · rw [hcoe]
      refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      have hx : (⟨x.1, x.2⟩ : s) ∈ c'.support := by
        simp only [c', SimpleGraph.Walk.support_induce, List.mem_attachWith]; exact x.2
      have hy : (⟨y.1, y.2⟩ : s) ∈ c'.support := by
        simp only [c', SimpleGraph.Walk.support_induce, List.mem_attachWith]; exact y.2
      exact edist_le_of_mem_closed_walk c' (hclen' ▸ hlen) hx hy
    · rw [hcoe]
      refine add_one_le_chromaticNumber_of_not_colorable fun hcol ↦ ?_
      have heven : Even c'.length :=
        SimpleGraph.isBipartite_iff_forall_walk_even.mp hcol ⟨u, c.start_mem_support⟩ c'
      exact (Nat.not_even_iff_odd.mpr (hclen' ▸ hodd)) heven

/-- Upper bound relating the odd-cycle and chromatic-diameter Ramsey lengths:
`L(k) ≤ 2 * L_2(k) + 1`. -/
theorem oddCycleRamseyLen_le_two_mul_add_one (k : ℕ) :
    oddCycleRamseyLen k ≤ 2 * chromaticDiamRamsey 2 k + 1 := by
  refine Nat.sInf_le fun C ↦ ?_
  obtain ⟨i, hi⟩ := chromaticDiamRamsey_spec 2 k C
  exact ⟨i, (hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost _ _).mp hi⟩

/-- Attainment for `oddCycleRamseyLen`: every `k`-edge-coloring of `K_{2^k + 1}` has a
monochromatic odd cycle of length at most `oddCycleRamseyLen k`. -/
theorem oddCycleRamseyLen_spec (k : ℕ) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k),
      ∃ i : Fin k, HasOddCycleAtMost (C.labelGraph i) (oddCycleRamseyLen k) := by
  rw [oddCycleRamseyLen_def]
  let S : Set ℕ := {d : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k),
    ∃ i : Fin k, HasOddCycleAtMost (C.labelGraph i) d}
  refine Nat.sInf_mem (s := S) ⟨2 * chromaticDiamRamsey 2 k + 1, fun C ↦ ?_⟩
  obtain ⟨i, hi⟩ := chromaticDiamRamsey_spec 2 k C
  exact ⟨i, (hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost _ _).mp hi⟩

/-- Upper-threshold characterization of `oddCycleRamseyLen`. -/
theorem oddCycleRamseyLen_le_iff {k d : ℕ} :
    oddCycleRamseyLen k ≤ d ↔
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k),
        ∃ i : Fin k, HasOddCycleAtMost (C.labelGraph i) d := by
  refine ⟨fun h C ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨i, hi⟩ := oddCycleRamseyLen_spec k C
  exact ⟨i, hi.mono h⟩

/-- Lower-threshold characterization of `oddCycleRamseyLen`. -/
theorem le_oddCycleRamseyLen_iff {k d : ℕ} :
    d ≤ oddCycleRamseyLen k ↔
      ∀ m < d, ∃ C : SimpleGraph.TopEdgeLabeling (Fin (2 ^ k + 1)) (Fin k),
        ∀ i : Fin k, ¬ HasOddCycleAtMost (C.labelGraph i) m := by
  have hle : d ≤ oddCycleRamseyLen k ↔ ∀ m < d, m < oddCycleRamseyLen k := by
    refine ⟨fun h m hm ↦ lt_of_lt_of_le hm h, fun h ↦ by_contra fun hlt ↦ ?_⟩
    exact (lt_self_iff_false _).mp (h (oddCycleRamseyLen k) (not_le.mp hlt))
  rw [hle]
  refine forall₂_congr fun m _ ↦ ?_
  rw [← not_le, oddCycleRamseyLen_le_iff]
  push Not
  rfl

end RamseyProblems

end Papers.arxiv_2609_17773
