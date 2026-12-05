module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Hodge, Melissa Barrientos Trinanes,
   "City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall", arXiv:2604.08374,
   https://arxiv.org/abs/2604.08374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Papers.arxiv_2604_08374.DeltaCSR
public import Papers.arxiv_2604_08374.HyperBall
public import Papers.arxiv_2604_08374.VisibilityGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Syntax VGA Metrics, Exact Bounds, Invariance, and Non-Degenerate Witnesses

This module formalizes the Visibility Graph Analysis (VGA) space-syntax metrics derived from
HyperBall distance sums and exact connected-component sizes, their exact range and stability
properties, graph-isomorphism (Hilbert-reordering) invariance, bridges to upstream `PaperLib`
graph metrics, and concrete non-degenerate intended-domain witnesses from Sections 2.1, 3.2, 3.3,
4.2, and 6 of Hodge and Barrientos Trinanes, *City-Scale Visibility Graph Analysis via
GPU-Accelerated HyperBall* (`arXiv:2604.08374`, `main.tex:144-155, 322-333, 405-435, 583-588,
964-970`).

## Main definitions

- `Papers.arxiv_2604_08374.componentFinset` and `Papers.arxiv_2604_08374.componentSize`:
  connected component `C(v)` and exact component size `N_v = |C(v)|` (`main.tex:407`).
- `Papers.arxiv_2604_08374.visualMeanDepthFromSum` and
  `Papers.arxiv_2604_08374.visualMeanDepth`: Visual Mean Depth `MD(v) = sum_d[v] / (N_v - 1)`
  (`main.tex:405-407`).
- `Papers.arxiv_2604_08374.relativeAsymmetry`, `Papers.arxiv_2604_08374.integrationPValue`,
  `Papers.arxiv_2604_08374.integrationTekl`, `Papers.arxiv_2604_08374.realRelativeAsymmetry`,
  `Papers.arxiv_2604_08374.integrationHH`, and `Papers.arxiv_2604_08374.pointFirstMoment`:
  closed-form BFS-derived VGA metrics (`main.tex:422-429`).
- `Papers.arxiv_2604_08374.visualConnectivity`,
  `Papers.arxiv_2604_08374.visualClusteringCoeff`, and
  `Papers.arxiv_2604_08374.visualControl`: local 1-hop VGA metrics (`main.tex:145-151, 430-432`),
  reusing `SimpleGraph.degreeCentrality` and `SimpleGraph.vertexClusteringCoeff` from `PaperLib`.

## Main results

- `Papers.arxiv_2604_08374.one_le_visualMeanDepth`,
  `Papers.arxiv_2604_08374.visualMeanDepth_eq_one_iff`, and
  `Papers.arxiv_2604_08374.visualMeanDepth_le_half_componentSize`: sharp bounds
  `1 ≤ MD(v) ≤ N_v / 2` on every nontrivial component (`N_v ≥ 2`).
- `Papers.arxiv_2604_08374.rel_error_visualMeanDepthFromSum`: using exact component sizes `N_v`
  in the denominator preserves relative error bounds without denominator noise amplification
  (`main.tex:408-409`).
- `Papers.arxiv_2604_08374.relativeAsymmetry_mem_Icc` and
  `Papers.arxiv_2604_08374.integrationPValue_exact_mem_Icc`: for every component of size
  `N_v ≥ 3`, `RA(v) ∈ [0, 1]` and `Integration [P-value](v) = 1 - RA(v) ∈ [0, 1]`.
- `Papers.arxiv_2604_08374.abs_integrationTekl_sub_le`: global Lipschitz bound
  `|Tekl(md₁) - Tekl(md₂)| ≤ |md₁ - md₂| / (3 * ln 2)` for `md₁, md₂ ≥ 1` (`main.tex:968-969`).
- `Papers.arxiv_2604_08374.integrationHH_lt_iff`: exact rank-order reversal between Mean Depth
  and Integration [HH] within a component (`main.tex:583-588`).
- `Papers.arxiv_2604_08374.sum_visualControl_eq_card_nonisolated`: conservation law for local
  control across non-isolated vertices.
- `Papers.arxiv_2604_08374.visualMeanDepth_iso` and derived invariance theorems: all VGA
  metrics are strictly invariant under vertex permutation / Hilbert reordering.
- `Papers.arxiv_2604_08374.witness_lShaped_visibilityGraph`,
  `Papers.arxiv_2604_08374.witness_pathGraph_four_vga_and_csr`, and
  `Papers.arxiv_2604_08374.witness_hll_pipeline`: concrete non-degenerate intended-domain
  witnesses.
-/

public section

namespace Papers.arxiv_2604_08374

/-! ### Exact Connected-Component Sizes (`main.tex:270-272, 407`) -/

/-- The connected component `C(v) = {u ∈ V | G.Reachable v u}` of vertex `v` as a `Finset V`. -/
noncomputable def componentFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.Reachable v u

/-- Exact connected-component size `N_v = |C(v)|` stored in the `VGACSR03` format
(`main.tex:317-320, 407`). -/
noncomputable def componentSize {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (componentFinset G v).card

/-- Membership in `componentFinset G v` is equivalent to `G.Reachable v u`. -/
@[simp] theorem mem_componentFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} :
    u ∈ componentFinset G v ↔ G.Reachable v u := by
  classical
  simp only [componentFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every vertex belongs to its own connected component. -/
theorem self_mem_componentFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ componentFinset G v :=
  mem_componentFinset.mpr SimpleGraph.Reachable.rfl

/-- Every vertex has component size at least `1`. -/
theorem one_le_componentSize {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    1 ≤ componentSize G v :=
  Finset.card_pos.mpr ⟨v, self_mem_componentFinset G v⟩

/-- Component size is bounded above by the total vertex count `|V|`. -/
theorem componentSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    componentSize G v ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- In a connected graph, every vertex has `componentSize G v = Fintype.card V`. -/
theorem Connected.componentSize_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    componentSize G v = Fintype.card V := by
  have huniv : componentFinset G v = Finset.univ := by
    ext u
    simp only [mem_componentFinset, Finset.mem_univ, iff_true]
    exact hG v u
  rw [componentSize, huniv, Finset.card_univ]

/-- Reachable vertices share the exact same connected component finset. -/
theorem componentFinset_eq_of_reachable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) :
    componentFinset G u = componentFinset G v := by
  ext w
  simp only [mem_componentFinset]
  exact ⟨fun huw ↦ hr.symm.trans huw, fun hvw ↦ hr.trans hvw⟩

/-- Reachable vertices have the exact same component size `N_u = N_v`. -/
theorem componentSize_eq_of_reachable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) :
    componentSize G u = componentSize G v := by
  rw [componentSize, componentSize, componentFinset_eq_of_reachable hr]

/-- At or beyond `maxComponentDiam G`, the closed ball `B(v, t)` coincides with the connected
component `C(v)`, so `|B(v, t)| = N_v` (`main.tex:407`). -/
theorem closedBallFinset_eq_componentFinset_of_ge_diam {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) {t : ℕ} (ht : maxComponentDiam G ≤ t) :
    G.closedBallFinset v t = componentFinset G v := by
  ext u
  rw [SimpleGraph.mem_closedBallFinset, mem_componentFinset]
  constructor
  · intro hle
    exact SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle)
  · intro hr
    exact (edist_le_maxComponentDiam_of_reachable hr).trans (by exact_mod_cast ht)

/-- Graph isomorphism preserves `componentSize`. -/
theorem componentSize_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    componentSize H (e v) = componentSize G v := by
  unfold componentSize
  refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
  · intro u hu
    rw [mem_componentFinset] at hu ⊢
    have h := (e.symm.reachable_iff (u := e v) (v := u)).mpr hu
    simpa only [RelIso.symm_apply_apply] using h
  · intro u₁ _ u₂ _ heq
    exact e.symm.injective heq
  · intro w hw
    refine ⟨e w, ?_, e.symm_apply_apply w⟩
    rw [mem_componentFinset] at hw ⊢
    exact (e.reachable_iff (u := v) (v := w)).mpr hw

/-! ### Visual Mean Depth and Sharp Bounds (`main.tex:405-409`) -/

/-- Visual Mean Depth computed from a distance sum `sumD` and exact component size `Nv`:
`MD = sumD / (Nv - 1)` (`main.tex:405-407`). -/
noncomputable def visualMeanDepthFromSum (sumD : ℝ) (Nv : ℕ) : ℝ :=
  sumD / ((Nv : ℝ) - 1)

/-- Exact Visual Mean Depth `MD(v) = sumDist G v / (N_v - 1)` of vertex `v` in `G`
(`main.tex:405-407`). -/
noncomputable def visualMeanDepth {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  visualMeanDepthFromSum (sumDist G v : ℝ) (componentSize G v)

/-- Error propagation identity with exact component sizes (`main.tex:408-409`): absolute error in
Mean Depth scales linearly by `1 / (N_v - 1)`. -/
theorem abs_visualMeanDepthFromSum_sub (s₁ s₂ : ℝ) {Nv : ℕ} (hN : 2 ≤ Nv) :
    |visualMeanDepthFromSum s₁ Nv - visualMeanDepthFromSum s₂ Nv| =
      |s₁ - s₂| / ((Nv : ℝ) - 1) := by
  have hden : (0 : ℝ) < (Nv : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  unfold visualMeanDepthFromSum
  rw [← sub_div, abs_div, abs_of_pos hden]

/-- Zero denominator noise amplification (`main.tex:408-409`): using exact component size `N_v`
preserves any relative error bound `|sHat - s| ≤ ε · s` verbatim for Visual Mean Depth. -/
theorem rel_error_visualMeanDepthFromSum {sHat s ε : ℝ} {Nv : ℕ} (hN : 2 ≤ Nv)
    (herr : |sHat - s| ≤ ε * s) :
    |visualMeanDepthFromSum sHat Nv - visualMeanDepthFromSum s Nv| ≤
      ε * visualMeanDepthFromSum s Nv := by
  have hden : (0 : ℝ) < (Nv : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  rw [abs_visualMeanDepthFromSum_sub sHat s hN]
  unfold visualMeanDepthFromSum
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right herr hden.le

/-- Every non-self vertex in `v`'s connected component contributes at least `1` to `sumDist G v`. -/
theorem componentSize_sub_one_le_sumDist {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    componentSize G v - 1 ≤ sumDist G v := by
  classical
  have hcard : ((componentFinset G v).erase v).card = componentSize G v - 1 := by
    rw [Finset.card_erase_of_mem (self_mem_componentFinset G v), componentSize]
  rw [sumDist_eq_sum]
  calc
    componentSize G v - 1 = ∑ _u ∈ (componentFinset G v).erase v, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
    _ ≤ ∑ u ∈ (componentFinset G v).erase v, G.dist v u := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rcases Finset.mem_erase.mp hu with ⟨hne, hmem⟩
      have hr : G.Reachable v u := mem_componentFinset.mp hmem
      have hpos : 0 < G.dist v u := by
        by_contra h0
        have hzero : G.dist v u = 0 := by omega
        exact hne ((hr.dist_eq_zero_iff).mp hzero).symm
      exact hpos
    _ ≤ ∑ u : V, G.dist v u := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Lower bound on Visual Mean Depth: for every vertex in a component of size `N_v ≥ 2`,
`1 ≤ visualMeanDepth G v`. -/
theorem one_le_visualMeanDepth {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V}
    (hN : 2 ≤ componentSize G v) :
    1 ≤ visualMeanDepth G v := by
  have hden : (0 : ℝ) < (componentSize G v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (componentSize G v : ℝ) := by exact_mod_cast hN
    linarith
  unfold visualMeanDepth visualMeanDepthFromSum
  rw [one_le_div hden]
  have hle : ((componentSize G v - 1 : ℕ) : ℝ) ≤ (sumDist G v : ℝ) := by
    exact_mod_cast componentSize_sub_one_le_sumDist G v
  have hsub : ((componentSize G v - 1 : ℕ) : ℝ) = (componentSize G v : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ componentSize G v), Nat.cast_one]
  linarith

/-- Characterization of minimal Mean Depth (`MD(v) = 1`): in a component of size `N_v ≥ 2`,
`visualMeanDepth G v = 1` if and only if `v` is directly visible to every other node in its
component (`G.degree v = componentSize G v - 1`). -/
theorem visualMeanDepth_eq_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hN : 2 ≤ componentSize G v) :
    visualMeanDepth G v = 1 ↔ G.degree v = componentSize G v - 1 := by
  classical
  have hden : (0 : ℝ) < (componentSize G v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (componentSize G v : ℝ) := by exact_mod_cast hN
    linarith
  have hsub_cast : ((componentSize G v - 1 : ℕ) : ℝ) = (componentSize G v : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ componentSize G v), Nat.cast_one]
  have hmd : visualMeanDepth G v = 1 ↔ sumDist G v = componentSize G v - 1 := by
    unfold visualMeanDepth visualMeanDepthFromSum
    rw [div_eq_one_iff_eq hden.ne', ← hsub_cast, Nat.cast_inj]
  rw [hmd]
  have hsum_comp : sumDist G v = ∑ u ∈ (componentFinset G v).erase v, G.dist v u := by
    rw [sumDist_eq_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.dist_self
    · have hnr : ¬ G.Reachable v u := fun hr ↦
        hu (Finset.mem_erase.mpr ⟨huv, mem_componentFinset.mpr hr⟩)
      exact SimpleGraph.dist_eq_zero_of_not_reachable hnr
  have hcard_erase : ((componentFinset G v).erase v).card = componentSize G v - 1 := by
    rw [Finset.card_erase_of_mem (self_mem_componentFinset G v), componentSize]
  have hnb_sub : G.neighborFinset v ⊆ (componentFinset G v).erase v := by
    intro u hu
    have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm, mem_componentFinset.mpr hadj.reachable⟩
  constructor
  · intro heq
    have hall : ∀ u ∈ (componentFinset G v).erase v, G.dist v u = 1 := by
      have h1 : ∀ u ∈ (componentFinset G v).erase v, 1 ≤ G.dist v u := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hne, hmem⟩
        have hr := mem_componentFinset.mp hmem
        by_contra h0
        have hzero : G.dist v u = 0 := by omega
        exact hne ((hr.dist_eq_zero_iff).mp hzero).symm
      have hsum_eq : ∑ u ∈ (componentFinset G v).erase v, G.dist v u =
          ∑ _u ∈ (componentFinset G v).erase v, 1 := by
        rw [← hsum_comp, heq, Finset.sum_const, smul_eq_mul, mul_one, hcard_erase]
      intro u hu
      by_contra hne1
      have hgt : 1 < G.dist v u := by have := h1 u hu; omega
      have hstrict : ∑ _w ∈ (componentFinset G v).erase v, 1 <
          ∑ w ∈ (componentFinset G v).erase v, G.dist v w :=
        Finset.sum_lt_sum h1 ⟨u, hu, hgt⟩
      omega
    have heq_sets : G.neighborFinset v = (componentFinset G v).erase v := by
      refine Finset.Subset.antisymm hnb_sub fun u hu ↦ ?_
      rw [SimpleGraph.mem_neighborFinset]
      exact SimpleGraph.dist_eq_one_iff_adj.mp (hall u hu)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq_sets, hcard_erase]
  · intro hdeg
    have hcard_eq : (G.neighborFinset v).card = ((componentFinset G v).erase v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, hcard_erase]
    have heq_sets : G.neighborFinset v = (componentFinset G v).erase v :=
      Finset.eq_of_subset_of_card_le hnb_sub hcard_eq.ge
    rw [hsum_comp, ← heq_sets]
    have hpt : ∀ u ∈ G.neighborFinset v, G.dist v u = 1 := fun u hu ↦
      SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]

private lemma walk_exists_mid_vga {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (t : ℕ), t ≤ p.length →
      ∃ w : V, (∃ p₁ : G.Walk u w, p₁.length = t) ∧
        (∃ p₂ : G.Walk w v, p₂.length = p.length - t)
  | u, _, .nil, 0, _ => ⟨u, ⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | _, _, .cons hadj q, 0, _ => ⟨_, ⟨.nil, rfl⟩, ⟨.cons hadj q, rfl⟩⟩
  | _, _, .cons hadj q, t + 1, ht => by
    obtain ⟨w, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ :=
      walk_exists_mid_vga q t (by simp only [SimpleGraph.Walk.length_cons] at ht; omega)
    exact ⟨w, ⟨.cons hadj p₁, by simp only [SimpleGraph.Walk.length_cons, hp₁]⟩,
      ⟨p₂, by simp only [SimpleGraph.Walk.length_cons, Nat.add_sub_add_right, hp₂]⟩⟩

private lemma card_closedBallFinset_eq_one_add_sum_spheres {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (e : ℕ) :
    (G.closedBallFinset v e).card = 1 + ∑ k ∈ Finset.Icc 1 e, (G.sphereFinset v k).card := by
  induction e with
  | zero =>
    simp only [SimpleGraph.closedBallFinset_zero, Finset.card_singleton,
      Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, add_zero]
  | succ e ih =>
    have hIcc : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [SimpleGraph.card_closedBallFinset_succ, ih, hIcc, Finset.sum_insert (by simp)]
    omega

private lemma two_mul_sum_Icc (e : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 e, k = e * (e + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hIcc : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    ring

/-- Sharp upper bound on vertex distance sum: in any finite simple graph,
`2 * sumDist G v ≤ componentSize G v * (componentSize G v - 1)`, with equality at path endpoints. -/
theorem two_mul_sumDist_le_componentSize_mul_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    2 * sumDist G v ≤ componentSize G v * (componentSize G v - 1) := by
  set e : ℕ := (componentFinset G v).sup fun u ↦ G.dist v u
  have hdist_le_e : ∀ u : V, G.Reachable v u → G.dist v u ≤ e := fun u hr ↦
    Finset.le_sup (f := fun w ↦ G.dist v w) (mem_componentFinset.mpr hr)
  have hball_eq : G.closedBallFinset v e = componentFinset G v := by
    ext u
    rw [SimpleGraph.mem_closedBallFinset, mem_componentFinset]
    constructor
    · intro hle
      exact SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top e) hle)
    · intro hr
      rw [← hr.coe_dist_eq_edist]
      exact_mod_cast hdist_le_e u hr
  have hsum_spheres : ∑ k ∈ Finset.Icc 1 e, (G.sphereFinset v k).card = componentSize G v - 1 := by
    have h := card_closedBallFinset_eq_one_add_sum_spheres G v e
    rw [hball_eq] at h
    unfold componentSize
    omega
  have hsumDist_eq : sumDist G v = ∑ k ∈ Finset.Icc 1 e, k * (G.sphereFinset v k).card := by
    rw [sumDist_eq_hyperball_sum G v hdist_le_e]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel, SimpleGraph.card_closedBallFinset_succ, Nat.add_sub_cancel_left]
  have hsphere_pos : ∀ k ∈ Finset.Icc 1 e, 1 ≤ (G.sphereFinset v k).card := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hke⟩
    have hne : (componentFinset G v).Nonempty := ⟨v, self_mem_componentFinset G v⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup (componentFinset G v) hne
      (fun u ↦ G.dist v u)
    have hrw : G.Reachable v w := mem_componentFinset.mp hw_mem
    obtain ⟨p, hp⟩ := hrw.exists_walk_length_eq_dist
    have hplen : p.length = e := hp.trans hw_eq.symm
    obtain ⟨z, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := walk_exists_mid_vga p k (by omega)
    have hvz : G.Reachable v z := ⟨p₁⟩
    have hzw : G.Reachable z w := ⟨p₂⟩
    have hle1 : G.dist v z ≤ k := hp₁ ▸ SimpleGraph.dist_le p₁
    have hle2 : G.dist z w ≤ e - k := by
      have := hp₂ ▸ SimpleGraph.dist_le p₂
      omega
    have htri : G.dist v w ≤ G.dist v z + G.dist z w := by
      have he := SimpleGraph.edist_triangle (G := G) (u := v) (v := z) (w := w)
      rw [← hrw.coe_dist_eq_edist, ← hvz.coe_dist_eq_edist, ← hzw.coe_dist_eq_edist] at he
      exact_mod_cast he
    have hdz : G.dist v z = k := by omega
    have hz_mem : z ∈ G.sphereFinset v k := by
      rw [SimpleGraph.mem_sphereFinset, ← hvz.coe_dist_eq_edist, hdz]
    exact Finset.card_pos.mpr ⟨z, hz_mem⟩
  have he_le : e ≤ componentSize G v - 1 := by
    calc
      e = ∑ _k ∈ Finset.Icc 1 e, 1 := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
      _ ≤ ∑ k ∈ Finset.Icc 1 e, (G.sphereFinset v k).card := Finset.sum_le_sum hsphere_pos
      _ = componentSize G v - 1 := hsum_spheres
  have hsum_bound : sumDist G v ≤
      (∑ k ∈ Finset.Icc 1 e, k) + e * (componentSize G v - 1 - e) := by
    rw [hsumDist_eq]
    have hpt : ∀ k ∈ Finset.Icc 1 e,
        k * (G.sphereFinset v k).card ≤ k + e * ((G.sphereFinset v k).card - 1) := by
      intro k hk
      have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
      have hpos := hsphere_pos k hk
      have hmul : k * ((G.sphereFinset v k).card - 1) ≤ e * ((G.sphereFinset v k).card - 1) :=
        Nat.mul_le_mul_right _ hke
      have hdecomp : k * (G.sphereFinset v k).card =
          k + k * ((G.sphereFinset v k).card - 1) := by
        calc
          k * (G.sphereFinset v k).card = k * (1 + ((G.sphereFinset v k).card - 1)) := by
            congr 1; omega
          _ = k + k * ((G.sphereFinset v k).card - 1) := by ring
      omega
    have hsub_sum : ∑ k ∈ Finset.Icc 1 e, ((G.sphereFinset v k).card - 1) =
        componentSize G v - 1 - e := by
      have hadd : ∑ k ∈ Finset.Icc 1 e, ((G.sphereFinset v k).card - 1) + e =
          ∑ k ∈ Finset.Icc 1 e, (G.sphereFinset v k).card := by
        have he_sum : e = ∑ _k ∈ Finset.Icc 1 e, 1 := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
        calc
          ∑ k ∈ Finset.Icc 1 e, ((G.sphereFinset v k).card - 1) + e
              = ∑ k ∈ Finset.Icc 1 e, ((G.sphereFinset v k).card - 1) +
                  ∑ _k ∈ Finset.Icc 1 e, 1 :=
            congrArg (fun x ↦ ∑ k ∈ Finset.Icc 1 e, ((G.sphereFinset v k).card - 1) + x) he_sum
          _ = ∑ k ∈ Finset.Icc 1 e, (((G.sphereFinset v k).card - 1) + 1) :=
            (Finset.sum_add_distrib).symm
          _ = ∑ k ∈ Finset.Icc 1 e, (G.sphereFinset v k).card := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have := hsphere_pos k hk
            omega
      omega
    calc
      ∑ k ∈ Finset.Icc 1 e, k * (G.sphereFinset v k).card
          ≤ ∑ k ∈ Finset.Icc 1 e, (k + e * ((G.sphereFinset v k).card - 1)) :=
        Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.Icc 1 e, k) +
          e * ∑ k ∈ Finset.Icc 1 e, ((G.sphereFinset v k).card - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ k ∈ Finset.Icc 1 e, k) + e * (componentSize G v - 1 - e) := by rw [hsub_sum]
  have h2 : 2 * sumDist G v ≤ e * (e + 1) + 2 * e * (componentSize G v - 1 - e) := by
    have := Nat.mul_le_mul_left 2 hsum_bound
    rw [mul_add, two_mul_sum_Icc, ← mul_assoc] at this
    exact this
  have hN1 : 1 ≤ componentSize G v := one_le_componentSize G v
  have hquad : e * (e + 1) + 2 * e * (componentSize G v - 1 - e) ≤
      componentSize G v * (componentSize G v - 1) := by
    zify [hN1, he_le]
    have hmul : 0 ≤ ((componentSize G v : ℤ) - 1 - (e : ℤ)) * ((componentSize G v : ℤ) - (e : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  exact h2.trans hquad

/-- Sharp upper bound on Visual Mean Depth: for every vertex in a component of size `N_v ≥ 2`,
`visualMeanDepth G v ≤ N_v / 2`. -/
theorem visualMeanDepth_le_half_componentSize {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V}
    (hN : 2 ≤ componentSize G v) :
    visualMeanDepth G v ≤ (componentSize G v : ℝ) / 2 := by
  have hden : (0 : ℝ) < (componentSize G v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (componentSize G v : ℝ) := by exact_mod_cast hN
    linarith
  unfold visualMeanDepth visualMeanDepthFromSum
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hnat : ((2 * sumDist G v : ℕ) : ℝ) ≤
      ((componentSize G v * (componentSize G v - 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_sumDist_le_componentSize_mul_pred G v
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ componentSize G v), Nat.cast_one] at hnat
  linarith

/-! ### Closed-Form Derived VGA Metrics (`main.tex:422-435, 583-588, 964-970`) -/

/-- Relative Asymmetry `RA = 2 · (MD - 1) / (N_v - 2)` (`main.tex:428`). -/
noncomputable def relativeAsymmetry (md : ℝ) (Nv : ℕ) : ℝ :=
  2 * (md - 1) / ((Nv : ℝ) - 2)

/-- Relative Asymmetry is strictly positive whenever `MD > 1` and `N_v ≥ 3`. -/
theorem relativeAsymmetry_pos {md : ℝ} {Nv : ℕ} (hmd : 1 < md) (hN : 3 ≤ Nv) :
    0 < relativeAsymmetry md Nv := by
  have hden : (0 : ℝ) < (Nv : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  unfold relativeAsymmetry
  exact div_pos (by linarith) hden

/-- Integration [P-value] `max(0, 1 - RA)` (`main.tex:427-428`). -/
noncomputable def integrationPValue (md : ℝ) (Nv : ℕ) : ℝ :=
  max 0 (1 - relativeAsymmetry md Nv)

/-- Teklenburg Integration `log₂((MD + 2) / 3)` (`main.tex:426`). -/
noncomputable def integrationTekl (md : ℝ) : ℝ :=
  Real.logb 2 ((md + 2) / 3)

/-- Real Relative Asymmetry `RRA = RA / D_k`, parameterized by the positive Hillier–Hanson
diamond normalization value `dVal > 0` (`main.tex:424-425`). -/
noncomputable def realRelativeAsymmetry (md : ℝ) (Nv : ℕ) (dVal : ℝ) : ℝ :=
  relativeAsymmetry md Nv / dVal

/-- Integration [HH] as the reciprocal of Real Relative Asymmetry `1 / RRA` (`main.tex:424-425`). -/
noncomputable def integrationHH (md : ℝ) (Nv : ℕ) (dVal : ℝ) : ℝ :=
  (realRelativeAsymmetry md Nv dVal)⁻¹

/-- Point First Moment `MD(v) × deg(v)` (`main.tex:428-429`). -/
noncomputable def pointFirstMoment {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℝ :=
  visualMeanDepth G v * (G.degree v : ℝ)

/-- Relative Asymmetry lies in `[0, 1]` for every vertex in a component of size `N_v ≥ 3`. -/
theorem relativeAsymmetry_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V}
    (hN : 3 ≤ componentSize G v) :
    0 ≤ relativeAsymmetry (visualMeanDepth G v) (componentSize G v) ∧
      relativeAsymmetry (visualMeanDepth G v) (componentSize G v) ≤ 1 := by
  have hN2 : 2 ≤ componentSize G v := by omega
  have hden : (0 : ℝ) < (componentSize G v : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (componentSize G v : ℝ) := by exact_mod_cast hN
    linarith
  have hlo := one_le_visualMeanDepth G hN2
  have hhi := visualMeanDepth_le_half_componentSize G hN2
  unfold relativeAsymmetry
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Relative Asymmetry is strictly increasing in Mean Depth for `N_v ≥ 3`. -/
theorem relativeAsymmetry_strictMono {Nv : ℕ} (hN : 3 ≤ Nv) {md₁ md₂ : ℝ} (h : md₁ < md₂) :
    relativeAsymmetry md₁ Nv < relativeAsymmetry md₂ Nv := by
  have hden : (0 : ℝ) < (Nv : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  unfold relativeAsymmetry
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Integration [P-value] is always non-negative. -/
theorem integrationPValue_nonneg (md : ℝ) (Nv : ℕ) : 0 ≤ integrationPValue md Nv :=
  le_max_left 0 _

/-- Integration [P-value] is antitone in Mean Depth for `N_v ≥ 3`. -/
theorem integrationPValue_anti {Nv : ℕ} (hN : 3 ≤ Nv) {md₁ md₂ : ℝ} (h : md₁ ≤ md₂) :
    integrationPValue md₂ Nv ≤ integrationPValue md₁ Nv := by
  have hden : (0 : ℝ) < (Nv : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  have hra : relativeAsymmetry md₁ Nv ≤ relativeAsymmetry md₂ Nv := by
    unfold relativeAsymmetry
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  unfold integrationPValue
  exact max_le_max_left 0 (by linarith)

/-- For exact Mean Depth on any component with `N_v ≥ 3`, the clamp in Integration [P-value] is
inactive and the metric lies in `[0, 1]`. -/
theorem integrationPValue_exact_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V}
    (hN : 3 ≤ componentSize G v) :
    integrationPValue (visualMeanDepth G v) (componentSize G v) =
        1 - relativeAsymmetry (visualMeanDepth G v) (componentSize G v) ∧
      0 ≤ integrationPValue (visualMeanDepth G v) (componentSize G v) ∧
      integrationPValue (visualMeanDepth G v) (componentSize G v) ≤ 1 := by
  obtain ⟨h0, h1⟩ := relativeAsymmetry_mem_Icc G hN
  have heq : integrationPValue (visualMeanDepth G v) (componentSize G v) =
      1 - relativeAsymmetry (visualMeanDepth G v) (componentSize G v) := by
    unfold integrationPValue
    exact max_eq_right (by linarith)
  refine ⟨heq, by linarith, by linarith⟩

/-- At minimal Mean Depth `MD = 1`, Teklenburg Integration vanishes. -/
@[simp] theorem integrationTekl_one : integrationTekl 1 = 0 := by
  unfold integrationTekl
  norm_num

/-- Teklenburg Integration is non-negative for all `MD ≥ 1`. -/
theorem integrationTekl_nonneg {md : ℝ} (hmd : 1 ≤ md) : 0 ≤ integrationTekl md := by
  unfold integrationTekl
  exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)

/-- Teklenburg Integration is strictly increasing on `(-2, ∞)`. -/
theorem integrationTekl_strictMono {md₁ md₂ : ℝ} (h₁ : -2 < md₁) (hlt : md₁ < md₂) :
    integrationTekl md₁ < integrationTekl md₂ := by
  unfold integrationTekl
  exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)

private lemma integrationTekl_sub_le_of_le {md₁ md₂ : ℝ} (h₁ : 1 ≤ md₁) (hle : md₁ ≤ md₂) :
    integrationTekl md₂ - integrationTekl md₁ ≤ (md₂ - md₁) / (3 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp₁ : 0 < (md₁ + 2) / 3 := by linarith
  have hp₂ : 0 < (md₂ + 2) / 3 := by linarith
  have hdiff : integrationTekl md₂ - integrationTekl md₁ =
      Real.log ((md₂ + 2) / (md₁ + 2)) / Real.log 2 := by
    unfold integrationTekl Real.logb
    rw [← sub_div, ← Real.log_div hp₂.ne' hp₁.ne']
    have hdiv : ((md₂ + 2) / 3) / ((md₁ + 2) / 3) = (md₂ + 2) / (md₁ + 2) := by
      field_simp
    rw [hdiv]
  have hlog_le : Real.log ((md₂ + 2) / (md₁ + 2)) ≤ (md₂ - md₁) / (md₁ + 2) := by
    have hpos : 0 < (md₂ + 2) / (md₁ + 2) := div_pos (by linarith) (by linarith)
    have hstep := Real.log_le_sub_one_of_pos hpos
    have hrew : (md₂ + 2) / (md₁ + 2) - 1 = (md₂ - md₁) / (md₁ + 2) := by
      field_simp
      ring
    linarith
  have h3 : (md₂ - md₁) / (md₁ + 2) ≤ (md₂ - md₁) / 3 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  rw [hdiff, div_le_div_iff₀ hlog2 (by positivity : 0 < 3 * Real.log 2)]
  have hcombined : Real.log ((md₂ + 2) / (md₁ + 2)) ≤ (md₂ - md₁) / 3 := hlog_le.trans h3
  nlinarith

/-- Global Lipschitz error stability of Teklenburg Integration (`main.tex:968-969`): for any
`md₁, md₂ ≥ 1`, `|Tekl(md₁) - Tekl(md₂)| ≤ |md₁ - md₂| / (3 * ln 2)`, confirming robustness to
HLL approximation noise. -/
theorem abs_integrationTekl_sub_le {md₁ md₂ : ℝ} (h₁ : 1 ≤ md₁) (h₂ : 1 ≤ md₂) :
    |integrationTekl md₁ - integrationTekl md₂| ≤ |md₁ - md₂| / (3 * Real.log 2) := by
  rcases le_total md₁ md₂ with hle | hle
  · have hmono : integrationTekl md₁ ≤ integrationTekl md₂ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (integrationTekl_strictMono (by linarith) hlt).le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact integrationTekl_sub_le_of_le h₁ hle
  · have hmono : integrationTekl md₂ ≤ integrationTekl md₁ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (integrationTekl_strictMono (by linarith) hlt).le
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact integrationTekl_sub_le_of_le h₂ hle

/-- Algebraic form `Integration [HH] = D_k / RA`. -/
theorem integrationHH_eq_dVal_div (md : ℝ) (Nv : ℕ) (dVal : ℝ) :
    integrationHH md Nv dVal = dVal / relativeAsymmetry md Nv := by
  unfold integrationHH realRelativeAsymmetry
  rw [inv_div]

/-- Integration [HH] is strictly positive whenever `MD > 1`, `N_v ≥ 3`, and `D_k > 0`. -/
theorem integrationHH_pos {md dVal : ℝ} {Nv : ℕ} (hmd : 1 < md) (hN : 3 ≤ Nv) (hd : 0 < dVal) :
    0 < integrationHH md Nv dVal := by
  rw [integrationHH_eq_dVal_div]
  have hden : (0 : ℝ) < (Nv : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  have hra : 0 < relativeAsymmetry md Nv := div_pos (by linarith) hden
  exact div_pos hd hra

/-- Exact rank-order equivalence for Integration [HH] (`main.tex:583-588`): within any component
(`N_v ≥ 3`, `dVal > 0`), `Integration [HH]` strictly reverses Mean Depth order, justifying Spearman
rank correlation for accuracy validation. -/
theorem integrationHH_lt_iff {md₁ md₂ dVal : ℝ} {Nv : ℕ} (h₁ : 1 < md₁) (h₂ : 1 < md₂)
    (hN : 3 ≤ Nv) (hd : 0 < dVal) :
    integrationHH md₁ Nv dVal < integrationHH md₂ Nv dVal ↔ md₂ < md₁ := by
  have hden : (0 : ℝ) < (Nv : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hN
    linarith
  have hra₁ : 0 < relativeAsymmetry md₁ Nv := div_pos (by linarith) hden
  have hra₂ : 0 < relativeAsymmetry md₂ Nv := div_pos (by linarith) hden
  rw [integrationHH_eq_dVal_div, integrationHH_eq_dVal_div,
    div_lt_div_iff₀ hra₁ hra₂, mul_lt_mul_iff_right₀ hd]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact (lt_asymm hlt (relativeAsymmetry_strictMono hN hgt))
  · exact relativeAsymmetry_strictMono hN

/-! ### Local 1-Hop Metrics and Upstream `PaperLib` Bridges (`main.tex:145-151, 430-432`) -/

/-- Visual Connectivity (immediate degree), directly referencing `PaperLib`'s
`SimpleGraph.degreeCentrality` (`main.tex:145, 430`). -/
public noncomputable abbrev visualConnectivity {V : Type*} (G : SimpleGraph V) (v : V) : ℝ :=
  G.degreeCentrality v

/-- Visual Clustering Coefficient, directly referencing `PaperLib`'s
`SimpleGraph.vertexClusteringCoeff` (`main.tex:149, 430`). -/
public noncomputable abbrev visualClusteringCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℝ :=
  G.vertexClusteringCoeff v

/-- Visual Control (`main.tex:148, 430`): `ctrl(v) = ∑_{w ∈ N(v)} 1 / deg(w)`. -/
noncomputable def visualControl {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, (1 : ℝ) / (G.degree w : ℝ)

/-- Visual Control is non-negative. -/
theorem visualControl_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    0 ≤ visualControl G v :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Space-syntax control conservation law: summing `visualControl G v` over all vertices equals
the number of non-isolated vertices of `G`. -/
theorem sum_visualControl_eq_card_nonisolated {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, visualControl G v = ((Finset.univ.filter fun v : V ↦ 0 < G.degree v).card : ℝ) := by
  classical
  have hrewrite : ∑ v : V, visualControl G v =
      ∑ v : V, ∑ w : V, if G.Adj v w then (1 : ℝ) / (G.degree w : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold visualControl
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ w : V,
      (∑ v : V, if G.Adj v w then (1 : ℝ) / (G.degree w : ℝ) else 0) =
        if 0 < G.degree w then (1 : ℝ) else 0 := by
    intro w
    have hfilt : (Finset.univ.filter fun v : V ↦ G.Adj v w) = G.neighborFinset w := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
        SimpleGraph.adj_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    by_cases hpos : 0 < G.degree w
    · have hne : (G.degree w : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [hpos, ↓reduceIte]
      field_simp
    · have hzero : G.degree w = 0 := by omega
      have hite : (if 0 < G.degree w then (1 : ℝ) else 0) = 0 := by simp [hpos]
      rw [hite, hzero, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ hinner w, Finset.sum_boole]

/-! ### Graph-Isomorphism (Hilbert-Reordering) Invariance (`main.tex:322-333`) -/

/-- Visual Mean Depth is invariant under graph isomorphism (in particular Hilbert reordering). -/
theorem visualMeanDepth_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    visualMeanDepth H (e v) = visualMeanDepth G v := by
  unfold visualMeanDepth
  rw [sumDist_iso e v, componentSize_iso e v]

/-- Relative Asymmetry is invariant under graph isomorphism. -/
theorem relativeAsymmetry_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    relativeAsymmetry (visualMeanDepth H (e v)) (componentSize H (e v)) =
      relativeAsymmetry (visualMeanDepth G v) (componentSize G v) := by
  rw [visualMeanDepth_iso e v, componentSize_iso e v]

/-- Integration [P-value] is invariant under graph isomorphism. -/
theorem integrationPValue_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    integrationPValue (visualMeanDepth H (e v)) (componentSize H (e v)) =
      integrationPValue (visualMeanDepth G v) (componentSize G v) := by
  rw [visualMeanDepth_iso e v, componentSize_iso e v]

/-- Integration [Tekl] is invariant under graph isomorphism. -/
theorem integrationTekl_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    integrationTekl (visualMeanDepth H (e v)) = integrationTekl (visualMeanDepth G v) := by
  rw [visualMeanDepth_iso e v]

/-- Integration [HH] is invariant under graph isomorphism. -/
theorem integrationHH_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) (dVal : ℝ) :
    integrationHH (visualMeanDepth H (e v)) (componentSize H (e v)) dVal =
      integrationHH (visualMeanDepth G v) (componentSize G v) dVal := by
  rw [visualMeanDepth_iso e v, componentSize_iso e v]

/-- Point First Moment is invariant under graph isomorphism. -/
theorem pointFirstMoment_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    pointFirstMoment H (e v) = pointFirstMoment G v := by
  unfold pointFirstMoment
  rw [visualMeanDepth_iso e v, e.degree_eq v]

/-- Visual Control is invariant under graph isomorphism. -/
theorem visualControl_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    visualControl H (e v) = visualControl G v := by
  unfold visualControl
  refine Finset.sum_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    have h := (e.symm.map_rel_iff (a := e v) (b := w)).mpr hw
    simpa only [RelIso.symm_apply_apply] using h
  · intro w₁ _ w₂ _ heq
    exact e.symm.injective heq
  · intro u hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact e.map_rel_iff.mpr hu
  · intro w _
    have hdeg : H.degree w = G.degree (e.symm w) := (e.symm.degree_eq w).symm
    rw [hdeg]

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete obstacle point `(1/2, 1/2)` in `EuclideanSpace ℝ (Fin 2)` used to block the diagonal
sightline between `(0, 0)` and `(1, 1)` in an L-shaped 3-cell corridor. -/
noncomputable def witnessObstaclePt : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun _ ↦ (1 / 2 : ℝ)

/-- Concrete 3-cell L-shaped grid visibility witness (`main.tex:138-141, 245-250`): at spacing
`s = 1`, radius `r = 2`, and obstacle `O = {witnessObstaclePt}`, the corridor edges
`(0, 0) ~ (1, 0)` and `(1, 0) ~ (1, 1)` are unobstructed while the diagonal `(0, 0) ~ (1, 1)` is
blocked by the obstacle, yielding a genuine non-complete, non-edgeless geometric visibility graph
of diameter `2`. -/
theorem witness_lShaped_visibilityGraph :
    let V : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1)}
    let O : Set (EuclideanSpace ℝ (Fin 2)) := {witnessObstaclePt}
    let G := gridVisibilityGraph O 1 2 V
    let v0 : V := ⟨(0, 0), by simp [V]⟩
    let v1 : V := ⟨(1, 0), by simp [V]⟩
    let v2 : V := ⟨(1, 1), by simp [V]⟩
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ ¬ G.Adj v0 v2 := by
  intro V O G v0 v1 v2
  have hdist01 : dist (gridPoint 1 (0, 0)) (gridPoint 1 (1, 0)) ≤ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(gridPoint 1 (0, 0) - gridPoint 1 (1, 0)) i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      simp only [PiLp.sub_apply, gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero,
        Int.cast_one, mul_zero, mul_one, sub_self, zero_sub, norm_neg, norm_one, norm_zero]
      norm_num
    rw [hsq, Real.sqrt_one]
    norm_num
  have hdist12 : dist (gridPoint 1 (1, 0)) (gridPoint 1 (1, 1)) ≤ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(gridPoint 1 (1, 0) - gridPoint 1 (1, 1)) i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      simp only [PiLp.sub_apply, gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero,
        Int.cast_one, mul_zero, mul_one, sub_self, zero_sub, norm_neg, norm_one, norm_zero]
      norm_num
    rw [hsq, Real.sqrt_one]
    norm_num
  have hne01 : gridPoint 1 (0, 0) ≠ gridPoint 1 (1, 0) :=
    fun h ↦ by
      have := gridPoint_injective (by norm_num : (1 : ℝ) ≠ 0) h
      simp at this
  have hne12 : gridPoint 1 (1, 0) ≠ gridPoint 1 (1, 1) :=
    fun h ↦ by
      have := gridPoint_injective (by norm_num : (1 : ℝ) ≠ 0) h
      simp at this
  have hdisj01 : Disjoint (segment ℝ (gridPoint 1 (0, 0)) (gridPoint 1 (1, 0))) O := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨a, b, _, _, _, hcomb⟩
    have h1 := congrFun (congrArg WithLp.ofLp hcomb) 1
    have hw : witnessObstaclePt 1 = (1 / 2 : ℝ) := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_apply_one, Int.cast_zero,
      mul_zero, add_zero] at h1
    linarith
  have hdisj12 : Disjoint (segment ℝ (gridPoint 1 (1, 0)) (gridPoint 1 (1, 1))) O := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨a, b, _, _, hab, hcomb⟩
    have h0 := congrFun (congrArg WithLp.ofLp hcomb) 0
    have hw : witnessObstaclePt 0 = (1 / 2 : ℝ) := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint_apply_zero, Int.cast_one,
      mul_one] at h0
    linarith
  have hmem02 : witnessObstaclePt ∈ segment ℝ (gridPoint 1 (0, 0)) (gridPoint 1 (1, 1)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i
    · change (1 / 2 : ℝ) * gridPoint 1 (0, 0) 0 + (1 / 2 : ℝ) * gridPoint 1 (1, 1) 0 =
        witnessObstaclePt 0
      have hw : witnessObstaclePt 0 = (1 / 2 : ℝ) := rfl
      rw [gridPoint_apply_zero, gridPoint_apply_zero, hw]
      norm_num
    · change (1 / 2 : ℝ) * gridPoint 1 (0, 0) 1 + (1 / 2 : ℝ) * gridPoint 1 (1, 1) 1 =
        witnessObstaclePt 1
      have hw : witnessObstaclePt 1 = (1 / 2 : ℝ) := rfl
      rw [gridPoint_apply_one, gridPoint_apply_one, hw]
      norm_num
  refine ⟨gridVisibilityGraph_adj.mpr ⟨hne01, hdist01, hdisj01⟩,
    gridVisibilityGraph_adj.mpr ⟨hne12, hdist12, hdisj12⟩, fun hadj ↦ ?_⟩
  exact Set.disjoint_left.mp (gridVisibilityGraph_adj.mp hadj).2.2 hmem02
    (Set.mem_singleton witnessObstaclePt)

/-- Concrete 4-vertex path witness (`pathGraph 4`, non-complete, non-edgeless, diameter `3`):
verifies exact VGA metrics strictly inside `(1, N/2)` and `(0, 1)`, lossless Delta-CSR decoding,
and the 2-byte LEB128 encoding of a representative `1200`-cell between-row jump
(`main.tex:292-293`). -/
theorem witness_pathGraph_four_vga_and_csr :
    let G := SimpleGraph.pathGraph 4
    componentSize G ⟨1, by omega⟩ = 4 ∧
      visualMeanDepth G ⟨1, by omega⟩ = (4 / 3 : ℝ) ∧
      relativeAsymmetry (visualMeanDepth G ⟨1, by omega⟩) (componentSize G ⟨1, by omega⟩) =
        (1 / 3 : ℝ) ∧
      integrationPValue (visualMeanDepth G ⟨1, by omega⟩) (componentSize G ⟨1, by omega⟩) =
        (2 / 3 : ℝ) ∧
      visualMeanDepth G ⟨0, by omega⟩ = 2 ∧
      (CompressedCsr.ofSimpleGraph G).decodeRow ⟨1, by omega⟩ = some [0, 2] ∧
      (leb128Encode 1200).length = 2 := by
  intro G
  have hdist : ∀ i j : Fin 4, G.dist i j =
      if i.val ≤ j.val then j.val - i.val else i.val - j.val := by
    intro i j
    rw [SimpleGraph.dist_pathGraph]
    split_ifs <;> omega
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun i j ↦ ?_
    have hed : G.edist i j ≠ ⊤ := by
      rw [SimpleGraph.edist_pathGraph]
      exact ENat.natCast_ne_top _
    exact SimpleGraph.reachable_of_edist_ne_top hed
  have hN1 : componentSize G ⟨1, by omega⟩ = 4 := by
    rw [Connected.componentSize_eq_card hconn, Fintype.card_fin]
  have hN0 : componentSize G ⟨0, by omega⟩ = 4 := by
    rw [Connected.componentSize_eq_card hconn, Fintype.card_fin]
  have hs1 : sumDist G ⟨1, by omega⟩ = 4 := by
    rw [sumDist_eq_sum]
    simp only [Fin.sum_univ_four, hdist]
    norm_num
  have hs0 : sumDist G ⟨0, by omega⟩ = 6 := by
    rw [sumDist_eq_sum]
    simp only [Fin.sum_univ_four, hdist]
    norm_num
  have hmd1 : visualMeanDepth G ⟨1, by omega⟩ = (4 / 3 : ℝ) := by
    unfold visualMeanDepth visualMeanDepthFromSum
    rw [hs1, hN1]
    norm_num
  have hmd0 : visualMeanDepth G ⟨0, by omega⟩ = 2 := by
    unfold visualMeanDepth visualMeanDepthFromSum
    rw [hs0, hN0]
    norm_num
  refine ⟨hN1, hmd1, ?_, ?_, hmd0, ?_, ?_⟩
  · rw [hmd1, hN1]
    unfold relativeAsymmetry
    norm_num
  · rw [hmd1, hN1]
    unfold integrationPValue relativeAsymmetry
    norm_num
  · rw [CompressedCsr.decodeRow_ofSimpleGraph, sortedNeighbors_eq_filter]
    decide
  · exact (leb128Encode_length_eq_two_iff 1200).mpr (by omega)

/-- Concrete HLL pipeline witness (`p = 2`, `m = 4` registers): verifies SplitMix64 singleton
sketches, 4-bit nibble packing round-trip, chunked union equivalence, and positive raw HLL
cardinality estimate. -/
theorem witness_hll_pipeline :
    let init : Fin 4 → HllSketch 2 := fun v ↦ singletonSketch 2 (fun w : Fin 4 ↦ splitMix64 w.val) v
    let s := hyperballState (SimpleGraph.pathGraph 4) init 2 ⟨1, by omega⟩
    0 < hllRawEstimate (0.673 : ℝ) s ∧
      unpackNibble (packNibble ⟨5, by omega⟩ ⟨11, by omega⟩) = (⟨5, by omega⟩, ⟨11, by omega⟩) ∧
      chunkedUnion (init ⟨0, by omega⟩) [[init ⟨1, by omega⟩], [init ⟨2, by omega⟩]] =
        foldUnion (init ⟨0, by omega⟩) [init ⟨1, by omega⟩, init ⟨2, by omega⟩] := by
  intro init s
  refine ⟨hllRawEstimate_pos (by norm_num : (0 : ℝ) < 0.673) s,
    unpackNibble_packNibble ⟨5, by omega⟩ ⟨11, by omega⟩,
    chunkedUnion_eq_foldUnion _ _⟩

end Papers.arxiv_2604_08374
