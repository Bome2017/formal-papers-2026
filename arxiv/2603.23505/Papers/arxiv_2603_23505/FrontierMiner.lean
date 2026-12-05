module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "The HyperFrog
   Cryptosystem: High-Genus Voxel Topology as a Trapdoor for Post-Quantum KEMs",
   arXiv:2603.23505, https://arxiv.org/abs/2603.23505, DOI:
   https://doi.org/10.5281/zenodo.18502099. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Languages.Probabilistic.Basic
public import Papers.arxiv_2603_23505.VoxelGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Formal Connected Graph Miner (`P_grow`, `P_{formal,τ}`, and Algorithm 1)

This module formalizes Section 5 of Victor Duarte Melo's preprint `arXiv:2603.23505`
(HyperFrog v36.0): the sequential connected frontier growth process on a finite
connected graph, its specialization to the `16 × 16 × 16` six-neighbor voxel grid
at exact occupied weight `W = 2048`, the induced growth law `P_grow`, the
cycle-rank-conditioned secret distribution `P_{formal,τ} = P_grow | β₁ ≥ τ`, and
the bounded-budget rejection sampler of Algorithm 1.

## Main definitions

* `Papers.arxiv_2603_23505.inducedFinset`: induced subgraph on a `Finset` of vertices.
* `Papers.arxiv_2603_23505.frontier`: unoccupied neighbors of an occupied vertex set `S`.
* `Papers.arxiv_2603_23505.frontierStepComp`, `frontierGrowComp`, `frontierGrowLaw`:
  the uniform frontier-expansion Markov step and `W`-step growth process in `ProbComp` and `PMF`.
* `Papers.arxiv_2603_23505.connectedExactWeightShapes`: the set `G_{conn,2048}` of connected
  voxel shapes of exact weight `2048`.
* `Papers.arxiv_2603_23505.pGrowComp`, `pGrow`: the HyperFrog frontier growth distribution.
* `Papers.arxiv_2603_23505.pFormal`: the conditional secret law `P_{formal,τ} = P_grow | β₁ ≥ τ`.
* `Papers.arxiv_2603_23505.formalMinerComp`: Algorithm 1 bounded-budget rejection miner
  returning `none` on timeout with no deterministic fallback.

## Main results

* `Papers.arxiv_2603_23505.frontier_insert`: incremental frontier update equation.
* `Papers.arxiv_2603_23505.frontier_nonempty_of_connected`: the frontier is nonempty while
  `1 ≤ |S| < |V|`.
* `Papers.arxiv_2603_23505.connected_inducedFinset_insert_of_mem_frontier`: frontier expansion
  preserves connectivity.
* `Papers.arxiv_2603_23505.mem_support_frontierGrowLaw_iff`: exact support characterization
  of `W`-step frontier growth on any finite connected graph.
* `Papers.arxiv_2603_23505.mem_support_pGrow_iff`: `supp(P_grow) = G_{conn,2048}`.
* `Papers.arxiv_2603_23505.pGrow_ne_uniform`: `P_grow` is a non-uniform structured law.
* `Papers.arxiv_2603_23505.mem_support_pFormal_iff`, `pFormal_apply`: support and Bayes
  conditioning identity for `P_{formal,τ}`.
* `Papers.arxiv_2603_23505.exists_shape_cycleRank_ge`: `P_{formal,τ}` is well-defined for
  every threshold `τ ≤ 3585`, witnessed by `halfGridSlab`.
* `Papers.arxiv_2603_23505.eval_formalMinerComp_none`, `eval_formalMinerComp_some`: exact
  timeout probability and exact conditional agreement of Algorithm 1 with `P_{formal,τ}`.
-/

public section

namespace Papers.arxiv_2603_23505

open SimpleGraph Cslib Cslib.Probability
open scoped ENNReal

/-! ### General Connected Frontier Growth on Finite Simple Graphs -/

section InducedWalkHelpers

variable {V : Type*}

/-- The induced subgraph of `G` on a finite subset of vertices `S : Finset V`. -/
abbrev inducedFinset (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  SimpleGraph.comap Subtype.val G

/-- Every singleton vertex set induces a connected subgraph. -/
theorem connected_inducedFinset_singleton (G : SimpleGraph V) (v : V) :
    (inducedFinset G ({v} : Finset V)).Connected := by
  have : Nonempty ({v} : Finset V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hx : x.val = v := Finset.mem_singleton.mp x.property
  have hy : y.val = v := Finset.mem_singleton.mp y.property
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst hxy
  exact SimpleGraph.Reachable.refl _

/-- Lifting a walk along a subset inclusion of induced graphs. -/
private theorem reachable_inducedFinset_of_subset {G : SimpleGraph V} {S T : Finset V}
    (hsub : S ⊆ T) {a b : S} (hreach : (inducedFinset G S).Reachable a b) :
    (inducedFinset G T).Reachable ⟨a.val, hsub a.property⟩ ⟨b.val, hsub b.property⟩ := by
  let f : inducedFinset G S →g inducedFinset G T :=
    ⟨fun x ↦ ⟨x.val, hsub x.property⟩, fun hadj ↦ hadj⟩
  exact hreach.map f

/-- Lifting a walk in `G|_S` avoiding `v` into a walk in `G|_{S.erase v}`. -/
private theorem reachable_erase_of_walk_not_mem [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {v : S} {a b : S} (p : (inducedFinset G S).Walk a b) (hnot : v ∉ p.support) :
    ∀ (ha : a.val ∈ S.erase v.val) (hb : b.val ∈ S.erase v.val),
      (inducedFinset G (S.erase v.val)).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
  induction p with
  | nil =>
    intro ha hb
    exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj q ih =>
    intro hx hz
    have hy_ne : y ≠ v := fun heq ↦
      hnot (by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (heq ▸ q.start_mem_support))
    have hy : y.val ∈ S.erase v.val :=
      Finset.mem_erase.mpr ⟨fun h ↦ hy_ne (Subtype.ext h), y.property⟩
    have hq_not : v ∉ q.support := fun hmem ↦
      hnot (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hmem)
    have hstep : (inducedFinset G (S.erase v.val)).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := hadj
    exact hstep.reachable.trans (ih hq_not hy hz)

end InducedWalkHelpers

section GeneralFrontier

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unoccupied neighbor frontier of an occupied set `S` in `G` (`main.tex:157, 184`). -/
def frontier (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun u ↦ u ∉ S ∧ ∃ v ∈ S, G.Adj v u

/-- Membership characterization of `frontier G S`. -/
theorem mem_frontier_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    u ∈ frontier G S ↔ u ∉ S ∧ ∃ v ∈ S, G.Adj v u := by
  simp only [frontier, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Incremental frontier update upon adding a vertex `v` (`main.tex:157, 189`):
`frontier(S ∪ {v}) = (frontier(S) \ {v}) ∪ (N_G(v) \ (S ∪ {v}))`. -/
theorem frontier_insert (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    frontier G (insert v S) =
      (frontier G S).erase v ∪ (G.neighborFinset v \ insert v S) := by
  ext u
  simp only [mem_frontier_iff, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
  constructor
  · rintro ⟨⟨huv, huS⟩, w, rfl | hwS, hadj⟩
    · exact Or.inr ⟨hadj, huv, huS⟩
    · exact Or.inl ⟨huv, huS, w, hwS, hadj⟩
  · rintro (⟨huv, huS, w, hwS, hadj⟩ | ⟨hadj, huv, huS⟩)
    · exact ⟨⟨huv, huS⟩, w, Or.inr hwS, hadj⟩
    · exact ⟨⟨huv, huS⟩, v, Or.inl rfl, hadj⟩

/-- Walk-boundary helper: any walk from inside `S` to outside `S` hits `frontier G S`. -/
private theorem exists_mem_frontier_of_walk {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b : V} (w : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u, u ∈ frontier G S := by
  induction w with
  | nil => exact absurd ha hb
  | @cons x y z hadj q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨y, (mem_frontier_iff G S y).mpr ⟨hy, x, ha, hadj⟩⟩

/-- In a connected finite graph, every proper nonempty occupied set has a nonempty frontier,
ensuring Algorithm 1 never stalls before reaching target weight `W ≤ |V|` (`main.tex:157–159`). -/
theorem frontier_nonempty_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) (hlt : S.card < Fintype.card V) :
    (frontier G S).Nonempty := by
  have hne : S ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ b : V, b ∉ S := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  rcases hS with ⟨a, ha⟩
  rcases hex with ⟨b, hb⟩
  rcases hG a b with ⟨w⟩
  exact exists_mem_frontier_of_walk w ha hb

/-- Adding a frontier vertex to a connected occupied set preserves connectivity
(`main.tex:159`). -/
theorem connected_inducedFinset_insert_of_mem_frontier {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hconn : (inducedFinset G S).Connected)
    {v : V} (hv : v ∈ frontier G S) :
    (inducedFinset G (insert v S)).Connected := by
  rcases (mem_frontier_iff G S v).mp hv with ⟨_, w, hwS, hadj⟩
  let wT : (insert v S : Finset V) := ⟨w, Finset.mem_insert_of_mem hwS⟩
  have : Nonempty (insert v S : Finset V) := ⟨wT⟩
  have htoW : ∀ x : (insert v S : Finset V), (inducedFinset G (insert v S)).Reachable wT x := by
    intro x
    rcases Finset.mem_insert.mp x.property with hx | hx
    · refine SimpleGraph.Adj.reachable ?_
      change G.Adj w x.val
      rw [hx]
      exact hadj
    · exact reachable_inducedFinset_of_subset (Finset.subset_insert v S)
        (hconn ⟨w, hwS⟩ ⟨x.val, hx⟩)
  exact ⟨fun x y ↦ (htoW x).symm.trans (htoW y)⟩

/-- Every connected subset `S` of size at least `2` contains a non-cut vertex `v ∈ S` whose
removal leaves `S.erase v` connected and places `v` in `frontier G (S.erase v)` (proved via a
vertex maximizing shortest-path distance from a root). -/
theorem exists_mem_frontier_erase_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hconn : (inducedFinset G S).Connected) (hcard : 2 ≤ S.card) :
    ∃ v ∈ S, (inducedFinset G (S.erase v)).Connected ∧ v ∈ frontier G (S.erase v) := by
  let H := inducedFinset G S
  have hHconn : H.Connected := hconn
  have : Nonempty S := hHconn.nonempty
  obtain ⟨r⟩ := hHconn.nonempty
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset S) (H.dist r)
    Finset.univ_nonempty
  have hS_gt : 1 < Fintype.card S := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : S, u₀ ≠ r := by
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS_gt
    exact exists_ne r
  have hv_pos : 0 < H.dist r v :=
    lt_of_lt_of_le (hHconn.pos_dist_of_ne hu₀.symm) (hvmax u₀ (Finset.mem_univ _))
  have hv_ne_r : v ≠ r := by
    intro heq
    subst heq
    rw [SimpleGraph.dist_self] at hv_pos
    exact lt_irrefl _ hv_pos
  have hv_front : v.val ∈ frontier G (S.erase v.val) := by
    obtain ⟨p, hp⟩ := hHconn.exists_walk_length_eq_dist r v
    cases hrev : p.reverse with
    | nil =>
      have hlen : p.reverse.length = 0 := by rw [hrev]; rfl
      rw [SimpleGraph.Walk.length_reverse, hp] at hlen
      omega
    | @cons _ w _ hadj _ =>
      have hw_ne : w ≠ v := (H.ne_of_adj hadj).symm
      refine (mem_frontier_iff G (S.erase v.val) v.val).mpr
        ⟨Finset.notMem_erase _ _, w.val, ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨fun h ↦ hw_ne (Subtype.ext h), w.property⟩
      · exact hadj.symm
  have herase_conn : (inducedFinset G (S.erase v.val)).Connected := by
    have hr_mem : r.val ∈ S.erase v.val :=
      Finset.mem_erase.mpr ⟨fun h ↦ hv_ne_r (Subtype.ext h.symm), r.property⟩
    have : Nonempty (S.erase v.val : Finset V) := ⟨⟨r.val, hr_mem⟩⟩
    have hto : ∀ u : (S.erase v.val : Finset V),
        (inducedFinset G (S.erase v.val)).Reachable ⟨r.val, hr_mem⟩ u := by
      intro u
      have hu_mem : u.val ∈ S := Finset.mem_of_mem_erase u.property
      have hu_ne : (⟨u.val, hu_mem⟩ : S) ≠ v := by
        intro heq
        exact (Finset.mem_erase.mp u.property).1 (congrArg Subtype.val heq)
      obtain ⟨p, hp⟩ := hHconn.exists_walk_length_eq_dist r ⟨u.val, hu_mem⟩
      have hv_not : v ∉ p.support := by
        intro hv_supp
        have hspec := p.take_spec hv_supp
        have hlen := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hlen
        have htake_ge : H.dist r v ≤ (p.takeUntil v hv_supp).length := SimpleGraph.dist_le _
        have hdrop_pos : 0 < (p.dropUntil v hv_supp).length := by
          have hne0 : (p.dropUntil v hv_supp).length ≠ 0 := fun h0 ↦
            hu_ne (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
          omega
        have hle_max : H.dist r ⟨u.val, hu_mem⟩ ≤ H.dist r v := hvmax _ (Finset.mem_univ _)
        omega
      exact reachable_erase_of_walk_not_mem p hv_not hr_mem u.property
    exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩
  exact ⟨v.val, v.property, herase_conn, hv_front⟩

/-! ### Probabilistic Frontier Growth Process (`ProbComp` and `PMF`) -/

/-- One uniform frontier-expansion step (`main.tex:157, 185–190`) as a `ProbComp` program.
If `frontier G S` is nonempty, draws a uniformly random frontier voxel and inserts it into `S`;
otherwise leaves `S` unchanged. -/
noncomputable def frontierStepComp (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ProbComp (Finset V) :=
  if h : (frontier G S).Nonempty then
    have : Nonempty (frontier G S) := h.to_subtype
    (fun v : frontier G S ↦ insert v.val S) <$> ProbComp.uniform (frontier G S)
  else
    pure S

/-- Exact `PMF` semantics of a nonempty frontier step. -/
theorem eval_frontierStepComp_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : (frontier G S).Nonempty) :
    ProbComp.eval (frontierStepComp G S) =
      (Cslib.Probability.PMF.uniformOfFinset (frontier G S) h).map (fun v ↦ insert v S) := by
  have : Nonempty (frontier G S) := h.to_subtype
  simp only [frontierStepComp, h, ↓reduceDIte, ProbComp.eval_map, ProbComp.eval_uniform]
  ext T
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Cslib.Probability.PMF.uniformOfFinset_apply, Fintype.card_coe]
  rw [tsum_fintype, tsum_eq_sum (s := frontier G S)]
  · rw [← Finset.sum_coe_sort (frontier G S)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [v.property, ↓reduceIte]
  · intro x hx
    simp [hx]

/-- Support characterization of a nonempty frontier step. -/
theorem mem_support_eval_frontierStepComp_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : (frontier G S).Nonempty) (T : Finset V) :
    T ∈ (ProbComp.eval (frontierStepComp G S)).support ↔
      ∃ v ∈ frontier G S, insert v S = T := by
  rw [eval_frontierStepComp_of_nonempty G S h, PMF.mem_support_map_iff]
  simp only [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]

/-- Iterating `n` frontier-expansion steps starting from an occupied set `S`. -/
noncomputable def frontierGrowSteps (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → ProbComp (Finset V)
  | 0, S => pure S
  | n + 1, S => frontierStepComp G S >>= frontierGrowSteps G n

/-- The `W`-step connected frontier growth sampler (`main.tex:157, 183–190`): starts from a
uniformly chosen seed voxel and performs `W - 1` uniform frontier additions (or returns `∅`
if `W = 0`). -/
noncomputable def frontierGrowComp (G : SimpleGraph V) [Nonempty V] [DecidableRel G.Adj]
    (W : ℕ) : ProbComp (Finset V) :=
  match W with
  | 0 => pure ∅
  | k + 1 => do
    let v₀ ← ProbComp.uniform V
    frontierGrowSteps G k {v₀}

/-- Probability distribution induced by `frontierGrowComp G W`. -/
noncomputable def frontierGrowLaw (G : SimpleGraph V) [Nonempty V] [DecidableRel G.Adj]
    (W : ℕ) : PMF (Finset V) :=
  ProbComp.eval (frontierGrowComp G W)

/-- Helper: commutativity of iterating `frontierGrowSteps` by peeling the last step. -/
private theorem frontierGrowSteps_succ_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (S : Finset V) :
    ProbComp.eval (frontierGrowSteps G (n + 1) S) =
      (ProbComp.eval (frontierGrowSteps G n S)).bind fun T ↦
        ProbComp.eval (frontierStepComp G T) := by
  induction n generalizing S with
  | zero =>
    simp [frontierGrowSteps]
  | succ k ih =>
    change ProbComp.eval (frontierStepComp G S >>= frontierGrowSteps G (k + 1)) = _
    rw [ProbComp.eval_bind]
    have hstep : ProbComp.eval (frontierGrowSteps G (k + 1) S) =
        (ProbComp.eval (frontierStepComp G S)).bind fun T ↦
          ProbComp.eval (frontierGrowSteps G k T) := by
      simp [frontierGrowSteps]
    rw [hstep, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun T ↦ ih T)

/-- Induction helper for `mem_support_frontierGrowLaw_iff` indexed by `k = W - 1`. -/
private theorem mem_support_frontierGrowLaw_succ_iff {G : SimpleGraph V} [Nonempty V]
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∀ k : ℕ, k + 1 ≤ Fintype.card V → ∀ S : Finset V,
      S ∈ (frontierGrowLaw G (k + 1)).support ↔
        S.card = k + 1 ∧ (inducedFinset G S).Connected := by
  intro k
  induction k with
  | zero =>
    intro _ S
    rw [frontierGrowLaw, frontierGrowComp, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    simp only [frontierGrowSteps, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_pure_iff]
    simp only [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply, ne_eq,
      ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Finset.card_singleton v, connected_inducedFinset_singleton G v⟩
    · rintro ⟨hcard, _⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨v, rfl⟩
  | succ m ih =>
    intro hle S
    have hlaw : frontierGrowLaw G (m + 2) =
        (frontierGrowLaw G (m + 1)).bind fun T ↦ ProbComp.eval (frontierStepComp G T) := by
      simp only [frontierGrowLaw, frontierGrowComp, ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun v₀ ↦ ?_)
      exact frontierGrowSteps_succ_right G m {v₀}
    rw [hlaw, PMF.mem_support_bind_iff]
    constructor
    · rintro ⟨T, hT, hS⟩
      have ⟨hTcard, hTconn⟩ := (ih (by omega) T).mp hT
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hfront : (frontier G T).Nonempty :=
        frontier_nonempty_of_connected hG hTne (by omega)
      rcases (mem_support_eval_frontierStepComp_iff G T hfront S).mp hS with ⟨v, hv, rfl⟩
      have hv_not : v ∉ T := ((mem_frontier_iff G T v).mp hv).1
      exact ⟨by rw [Finset.card_insert_of_notMem hv_not, hTcard],
        connected_inducedFinset_insert_of_mem_frontier hTconn hv⟩
    · rintro ⟨hcard, hconn⟩
      obtain ⟨v, hvS, herase_conn, hv_front⟩ :=
        exists_mem_frontier_erase_of_connected hconn (by omega)
      have herase_card : (S.erase v).card = m + 1 := by
        rw [Finset.card_erase_of_mem hvS, hcard]
        omega
      have hT : S.erase v ∈ (frontierGrowLaw G (m + 1)).support :=
        (ih (by omega) (S.erase v)).mpr ⟨herase_card, herase_conn⟩
      have hfront : (frontier G (S.erase v)).Nonempty := ⟨v, hv_front⟩
      refine ⟨S.erase v, hT, ?_⟩
      rw [mem_support_eval_frontierStepComp_iff G (S.erase v) hfront S]
      exact ⟨v, hv_front, Finset.insert_erase hvS⟩

/-- Exact support theorem for `W`-step connected frontier growth on any finite connected graph
(`main.tex:159, 165`): for `1 ≤ W ≤ |V|`, the support of `frontierGrowLaw G W` consists
precisely of all connected subsets of cardinality `W`. -/
theorem mem_support_frontierGrowLaw_iff {G : SimpleGraph V} [Nonempty V] [DecidableRel G.Adj]
    (hG : G.Connected) {W : ℕ} (hW1 : 1 ≤ W) (hW2 : W ≤ Fintype.card V) (S : Finset V) :
    S ∈ (frontierGrowLaw G W).support ↔ S.card = W ∧ (inducedFinset G S).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  exact mem_support_frontierGrowLaw_succ_iff hG k hW2 S

end GeneralFrontier

/-! ### Section 5: HyperFrog Formal Secret Distributions (`P_grow` and `P_{formal,τ}`) -/

/-- The family `G_{conn,2048}` of connected voxel shapes on the `16 × 16 × 16` lattice with
exact occupied weight `2048` (`main.tex:165`). -/
def connectedExactWeightShapes : Set (Finset Voxel) :=
  {S | S.card = formalWeight ∧ (occupiedGraph S).Connected}

/-- Membership characterization of `connectedExactWeightShapes`. -/
theorem mem_connectedExactWeightShapes_iff (S : Finset Voxel) :
    S ∈ connectedExactWeightShapes ↔ S.card = formalWeight ∧ (occupiedGraph S).Connected :=
  Iff.rfl

/-- `halfGridSlab` belongs to `G_{conn,2048}`. -/
theorem halfGridSlab_mem_connectedExactWeightShapes :
    halfGridSlab ∈ connectedExactWeightShapes :=
  ⟨card_halfGridSlab, halfGridSlab_connected⟩

/-- The `ProbComp` realization of HyperFrog's connected frontier growth process at `W = 2048`
(`main.tex:157, 183–190`). -/
noncomputable def pGrowComp : ProbComp (Finset Voxel) :=
  frontierGrowComp voxelGridGraph formalWeight

/-- HyperFrog's base growth distribution `P_grow` on voxel shapes (`main.tex:165`). -/
noncomputable def pGrow : PMF (Finset Voxel) :=
  frontierGrowLaw voxelGridGraph formalWeight

/-- `pGrow` is the distribution semantics of `pGrowComp`. -/
theorem pGrow_eq_eval : pGrow = ProbComp.eval pGrowComp := by
  rw [pGrow, pGrowComp, frontierGrowLaw]

/-- Exact support theorem for `P_grow`: `supp(P_grow) = G_{conn,2048}` (`main.tex:159, 165`). -/
theorem mem_support_pGrow_iff (S : Finset Voxel) :
    S ∈ pGrow.support ↔ S ∈ connectedExactWeightShapes := by
  rw [pGrow, mem_connectedExactWeightShapes_iff]
  convert mem_support_frontierGrowLaw_iff (G := voxelGridGraph) voxelGridGraph_connected
    (W := formalWeight) (by change 1 ≤ 2048; omega)
    (by rw [card_voxel]; change 2048 ≤ 4096; omega) S

/-- Every shape sampled by `P_grow` has exact occupied weight `2048` (`main.tex:159`). -/
theorem card_of_mem_support_pGrow {S : Finset Voxel} (hS : S ∈ pGrow.support) :
    S.card = formalWeight :=
  ((mem_support_pGrow_iff S).mp hS).1

/-- Every shape sampled by `P_grow` has Hamming weight `2048` (`main.tex:159, 240`). -/
theorem hammingWeight_occupancyVector_of_mem_support_pGrow {S : Finset Voxel}
    (hS : S ∈ pGrow.support) :
    hammingWeight (occupancyVector S) = formalWeight := by
  rw [hammingWeight_occupancyVector, card_of_mem_support_pGrow hS]

/-- Every shape sampled by `P_grow` is connected (`C = 1`, `main.tex:159`). -/
theorem connected_of_mem_support_pGrow {S : Finset Voxel} (hS : S ∈ pGrow.support) :
    (occupiedGraph S).Connected :=
  ((mem_support_pGrow_iff S).mp hS).2

/-- For every shape sampled by `P_grow`, the effective cycle-rank formula
`β₁(Γ(S)) = E + 1 - 2048` holds (`main.tex:152, 191`). -/
theorem cycleRank_of_mem_support_pGrow {S : Finset Voxel} (hS : S ∈ pGrow.support) :
    cycleRank S = (occupiedGraph S).edgeFinset.card + 1 - formalWeight := by
  rw [cycleRank_eq_of_connected (connected_of_mem_support_pGrow hS), card_of_mem_support_pGrow hS]

/-- `P_grow` is strictly non-uniform on the ambient occupancy cube (`main.tex:169`):
for example, the empty shape has zero mass under `P_grow` but positive uniform mass. -/
theorem pGrow_ne_uniform :
    pGrow ≠ Cslib.Probability.PMF.uniformOfFintype (Finset Voxel) := by
  intro heq
  have hempty : (∅ : Finset Voxel) ∈ pGrow.support := by
    rw [heq]
    simp only [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply, ne_eq,
      ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true]
  have hcard := card_of_mem_support_pGrow hempty
  simp at hcard

/-- Acceptance probability `Pr_{S ← P_grow}[β₁(Γ(S)) ≥ τ]` for threshold `τ`. -/
noncomputable def acceptProb (τ : ℕ) : ℝ≥0∞ :=
  pGrow.toOuterMeasure {S | τ ≤ cycleRank S}

/-- Rejection probability `Pr_{S ← P_grow}[β₁(Γ(S)) < τ]` for threshold `τ`. -/
noncomputable def rejectProb (τ : ℕ) : ℝ≥0∞ :=
  pGrow.toOuterMeasure {S | cycleRank S < τ}

/-- Acceptance probability equals the restricted sum over shapes meeting `β₁ ≥ τ`. -/
theorem acceptProb_eq_tsum (τ : ℕ) :
    acceptProb τ = ∑' S : Finset Voxel, if τ ≤ cycleRank S then pGrow S else 0 := by
  rw [acceptProb, PMF.toOuterMeasure_apply]
  refine tsum_congr fun S ↦ ?_
  by_cases h : τ ≤ cycleRank S
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- Rejection probability equals the restricted sum over shapes with `β₁ < τ`. -/
theorem rejectProb_eq_tsum (τ : ℕ) :
    rejectProb τ = ∑' S : Finset Voxel, if cycleRank S < τ then pGrow S else 0 := by
  rw [rejectProb, PMF.toOuterMeasure_apply]
  refine tsum_congr fun S ↦ ?_
  by_cases h : cycleRank S < τ
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- Acceptance and rejection probabilities sum to `1`. -/
theorem acceptProb_add_rejectProb (τ : ℕ) : acceptProb τ + rejectProb τ = 1 := by
  rw [acceptProb_eq_tsum, rejectProb_eq_tsum, ← tsum_add]
  have hsum : (fun S : Finset Voxel ↦
      (if τ ≤ cycleRank S then pGrow S else 0) +
      (if cycleRank S < τ then pGrow S else 0)) = fun S ↦ pGrow S := by
    funext S
    by_cases h : τ ≤ cycleRank S
    · have hlt : ¬cycleRank S < τ := not_lt.mpr h
      simp [h, hlt]
    · have hlt : cycleRank S < τ := lt_of_not_ge h
      simp [h, hlt]
  rw [hsum, pGrow.tsum_coe]

/-- Whenever some connected weight-2048 shape achieves `β₁ ≥ τ`, the acceptance probability
`acceptProb τ` is strictly positive and finite. -/
theorem acceptProb_ne_zero {τ : ℕ}
    (hτ : ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S) :
    acceptProb τ ≠ 0 := by
  rcases hτ with ⟨S₀, hS₀, hrank⟩
  have hpos : pGrow S₀ ≠ 0 := (PMF.mem_support_iff _ _).mp ((mem_support_pGrow_iff S₀).mpr hS₀)
  intro hzero
  rw [acceptProb_eq_tsum] at hzero
  have hle : pGrow S₀ ≤ ∑' S : Finset Voxel, if τ ≤ cycleRank S then pGrow S else 0 := by
    have hterm : pGrow S₀ = (if τ ≤ cycleRank S₀ then pGrow S₀ else 0) := by simp [hrank]
    rw [hterm]
    exact le_tsum (f := fun S : Finset Voxel ↦ if τ ≤ cycleRank S then pGrow S else 0) S₀
  rw [hzero, nonpos_iff_eq_zero] at hle
  exact hpos hle

/-- Acceptance probability is at most `1`, hence never `⊤`. -/
theorem acceptProb_ne_top (τ : ℕ) : acceptProb τ ≠ ⊤ := by
  have hle : acceptProb τ ≤ 1 := by
    have := acceptProb_add_rejectProb τ
    exact le_self_add.trans_eq this
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- HyperFrog's formal secret distribution `P_{formal,τ} = P_grow | (β₁ ≥ τ)` (`main.tex:167`),
defined as the exact normalized conditional distribution when `∃ S ∈ G_{conn,2048}, β₁(S) ≥ τ`. -/
noncomputable def pFormal (τ : ℕ)
    (hτ : ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S) : PMF (Finset Voxel) :=
  PMF.normalize (fun S ↦ if τ ≤ cycleRank S then pGrow S else 0)
    (by rw [← acceptProb_eq_tsum]; exact acceptProb_ne_zero hτ)
    (by rw [← acceptProb_eq_tsum]; exact acceptProb_ne_top τ)

/-- Exact Bayes conditioning identity for `P_{formal,τ}` (`main.tex:167`). -/
theorem pFormal_apply (τ : ℕ)
    (hτ : ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S) (S : Finset Voxel) :
    pFormal τ hτ S = if τ ≤ cycleRank S then pGrow S / acceptProb τ else 0 := by
  rw [pFormal, PMF.normalize_apply, ← acceptProb_eq_tsum, div_eq_mul_inv]
  split_ifs
  · rfl
  · simp

/-- Exact support characterization of `P_{formal,τ}` (`main.tex:165–167`). -/
theorem mem_support_pFormal_iff (τ : ℕ)
    (hτ : ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S) (S : Finset Voxel) :
    S ∈ (pFormal τ hτ).support ↔ S ∈ connectedExactWeightShapes ∧ τ ≤ cycleRank S := by
  rw [PMF.mem_support_iff, pFormal_apply]
  by_cases hrank : τ ≤ cycleRank S
  · simp only [hrank, ↓reduceIte, and_true, ← mem_support_pGrow_iff, PMF.mem_support_iff]
    rw [div_eq_mul_inv, mul_ne_zero_iff]
    have hinv : (acceptProb τ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (acceptProb_ne_top τ)
    simp [hinv]
  · simp [hrank]

/-- Constructive admissibility theorem: for every cycle-rank threshold `τ ≤ 3585`
(covering all benchmark thresholds `τ ∈ {6, 8, 10, 12}` and all observed values `2315–2856`),
there exists a connected weight-2048 voxel shape with `β₁ ≥ τ`, witnessed by `halfGridSlab`. -/
theorem exists_shape_cycleRank_ge (τ : ℕ) (hτ : τ ≤ 3585) :
    ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S :=
  ⟨halfGridSlab, halfGridSlab_mem_connectedExactWeightShapes,
    by rw [cycleRank_halfGridSlab]; exact hτ⟩

/-! ### Algorithm 1: Bounded-Budget Rejection Miner (`main.tex:179–195`) -/

/-- Algorithm 1 (`main.tex:179–195`): draws up to `T` independent connected weight-2048 shapes
from `pGrowComp`, returning the first shape satisfying `β₁(Γ(S)) ≥ τ`, or `none` on timeout
with no deterministic fallback (`main.tex:161, 193`). -/
noncomputable def formalMinerComp (τ : ℕ) : ℕ → ProbComp (Option (Finset Voxel))
  | 0 => pure none
  | T + 1 => do
    let S ← pGrowComp
    if τ ≤ cycleRank S then pure (some S)
    else formalMinerComp τ T

/-- Exact timeout probability of Algorithm 1 after `T` attempts: `(rejectProb τ)^T`. -/
theorem eval_formalMinerComp_none (τ T : ℕ) :
    ProbComp.eval (formalMinerComp τ T) none = (rejectProb τ) ^ T := by
  induction T with
  | zero =>
    simp [formalMinerComp]
  | succ k ih =>
    simp only [formalMinerComp, ProbComp.eval_bind, PMF.bind_apply, ← pGrow_eq_eval]
    have hterm : ∀ S : Finset Voxel,
        pGrow S *
          ProbComp.eval (if τ ≤ cycleRank S then pure (some S) else formalMinerComp τ k) none =
        (if cycleRank S < τ then pGrow S else 0) * (rejectProb τ) ^ k := fun S ↦ by
      by_cases h : τ ≤ cycleRank S
      · have hlt : ¬cycleRank S < τ := not_lt.mpr h
        simp [h, hlt]
      · have hlt : cycleRank S < τ := lt_of_not_ge h
        simp [h, hlt, ih]
    simp_rw [hterm, ENNReal.tsum_mul_right, ← rejectProb_eq_tsum, pow_succ']

/-- Exact success probability mass of Algorithm 1 at `some S` after `T` attempts:
for every finite budget `T`, the probability of outputting `some S` is a constant scalar
multiple of `pFormal τ hτ S`, so conditioning on non-timeout recovers `P_{formal,τ}` exactly. -/
theorem eval_formalMinerComp_some (τ : ℕ)
    (hτ : ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S) (T : ℕ) (S : Finset Voxel) :
    ProbComp.eval (formalMinerComp τ T) (some S) =
      (∑ k ∈ Finset.range T, (rejectProb τ) ^ k) * acceptProb τ * pFormal τ hτ S := by
  induction T with
  | zero =>
    simp [formalMinerComp]
  | succ n ih =>
    simp only [formalMinerComp, ProbComp.eval_bind, PMF.bind_apply, ← pGrow_eq_eval]
    have hsplit : ∀ S' : Finset Voxel,
        pGrow S' *
          ProbComp.eval (if τ ≤ cycleRank S' then pure (some S') else formalMinerComp τ n)
            (some S) =
        (if S' = S ∧ τ ≤ cycleRank S then pGrow S else 0) +
          (if cycleRank S' < τ then pGrow S' else 0) *
            ProbComp.eval (formalMinerComp τ n) (some S) := fun S' ↦ by
      by_cases hrank : τ ≤ cycleRank S'
      · have hlt : ¬cycleRank S' < τ := not_lt.mpr hrank
        simp only [hrank, hlt, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply,
          Option.some.injEq, zero_mul, add_zero]
        by_cases heq : S = S'
        · subst heq
          simp [hrank]
        · have hne : S' ≠ S := Ne.symm heq
          simp [heq, hne]
      · have hlt : cycleRank S' < τ := lt_of_not_ge hrank
        by_cases heq : S' = S
        · subst heq
          simp [hrank, hlt]
        · simp [hrank, hlt, heq]
    simp_rw [hsplit]
    rw [tsum_add, ENNReal.tsum_mul_right, ← rejectProb_eq_tsum, ih]
    have hfirst :
        (∑' S' : Finset Voxel, if S' = S ∧ τ ≤ cycleRank S then pGrow S else 0) =
          acceptProb τ * pFormal τ hτ S := by
      rw [tsum_eq_single S]
      · rw [pFormal_apply]
        by_cases hrank : τ ≤ cycleRank S
        · simp only [hrank, true_and, ↓reduceIte]
          rw [ENNReal.mul_div_cancel (acceptProb_ne_zero hτ) (acceptProb_ne_top τ)]
        · simp [hrank]
      · intro S' hne
        simp [hne]
    rw [hfirst, Finset.sum_range_succ']
    simp only [pow_zero]
    have hgeom :
        (∑ k ∈ Finset.range n, (rejectProb τ) ^ (k + 1)) =
          rejectProb τ * ∑ k ∈ Finset.range n, (rejectProb τ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ pow_succ' _ _
    rw [hgeom]
    ring

/-- When no shape in `G_{conn,2048}` reaches threshold `τ`, Algorithm 1 never accepts any shape. -/
private theorem eval_formalMinerComp_some_eq_zero_of_not_exists {τ : ℕ}
    (hτ : ¬∃ S₀ ∈ connectedExactWeightShapes, τ ≤ cycleRank S₀) (T : ℕ) (S : Finset Voxel) :
    ProbComp.eval (formalMinerComp τ T) (some S) = 0 := by
  induction T with
  | zero => simp [formalMinerComp]
  | succ n ih =>
    simp only [formalMinerComp, ProbComp.eval_bind, PMF.bind_apply, ← pGrow_eq_eval]
    refine tsum_eq_zero_iff.mpr fun S' ↦ ?_
    by_cases hS' : S' ∈ pGrow.support
    · have hnot : ¬τ ≤ cycleRank S' := fun hrank ↦
        hτ ⟨S', (mem_support_pGrow_iff S').mp hS', hrank⟩
      simp [hnot, ih]
    · have h0 : pGrow S' = 0 := by
        rwa [PMF.mem_support_iff, not_not] at hS'
      simp [h0]

/-- Every accepted output of Algorithm 1 (with budget `T ≥ 1`) lies in `G_{conn,2048}` and
satisfies `β₁(Γ(S)) ≥ τ`, and every such shape occurs with positive probability. -/
theorem mem_support_formalMinerComp_some_iff (τ : ℕ) {T : ℕ} (hT : 1 ≤ T) (S : Finset Voxel) :
    some S ∈ (ProbComp.eval (formalMinerComp τ T)).support ↔
      S ∈ connectedExactWeightShapes ∧ τ ≤ cycleRank S := by
  by_cases hτ : ∃ S₀ ∈ connectedExactWeightShapes, τ ≤ cycleRank S₀
  · rw [PMF.mem_support_iff, eval_formalMinerComp_some τ hτ T S, ← mem_support_pFormal_iff τ hτ S,
      PMF.mem_support_iff]
    have hsum_ne : (∑ k ∈ Finset.range T, (rejectProb τ) ^ k) ≠ 0 := by
      have h0 : 0 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      have hle : (1 : ℝ≥0∞) ≤ ∑ k ∈ Finset.range T, (rejectProb τ) ^ k := by
        simpa using Finset.single_le_sum (f := fun k ↦ (rejectProb τ) ^ k)
          (fun _ _ ↦ bot_le) h0
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hle)
    simp [hsum_ne, acceptProb_ne_zero hτ]
  · constructor
    · intro hmem
      exact absurd (eval_formalMinerComp_some_eq_zero_of_not_exists hτ T S)
        ((PMF.mem_support_iff _ _).mp hmem)
    · intro hS
      exact absurd ⟨S, hS.1, hS.2⟩ hτ

end Papers.arxiv_2603_23505
