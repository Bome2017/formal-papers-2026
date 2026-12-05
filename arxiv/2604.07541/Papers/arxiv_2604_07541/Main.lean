module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pjotr Buys, "Density of reliability roots
   of simple graphs in the unit disk", arXiv:2604.07541, https://arxiv.org/abs/2604.07541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Reliability.Basic
public import PaperLib.Combinatorics.Reliability.RealRoots
public import PaperLib.Combinatorics.Reliability.Substitution
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Combinatorics.Graph.Bipartite
import PaperLib.Combinatorics.Reliability.CycleGadget
import Papers.arxiv_2604_07541.CompleteGraph
import Papers.arxiv_2604_07541.RootsLemma

/-!
# Density of Reliability Roots of Simple Graphs in the Unit Disk

This module formalizes Section 3 (together with Section 1's main theorem and Figure 1
constructions) of Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*
(`arXiv:2604.07541`), in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Substituting each edge of an `m`-cycle `C_m` (`m ≥ 3`) with a copy of the complete graph `K_{n+1}`
(`n ≥ 1`) produces a finite connected simple graph `C_m[K_{n+1}]` whose all-terminal reliability
polynomial factors as `R(K_{n+1}; q)^(m - 1) * (R(K_{n+1}; q) + m * S(K_{n+1}; 0, 1; q))`.
Combining this formula with the complete-graph asymptotics from
`Papers.arxiv_2604_07541.CompleteGraph` and the complex-analytic roots lemma from
`Papers.arxiv_2604_07541.RootsLemma` proves both parts of the main theorem: the complex
reliability roots of connected finite simple graphs are dense in the closed unit disk, and the
closure of their real reliability roots is `[-1, 0] ∪ {1}`. The same roots lemma applied to
cycle-bundle multigraphs `C_m[K_2^{‖n}]` recovers the Brown--Colbourn multigraph density theorem.

## Main declarations

* `Papers.arxiv_2604_07541.cycleCompleteMultigraph`,
  `Papers.arxiv_2604_07541.cycleCompleteSimple`,
  `Papers.arxiv_2604_07541.cycleCompleteMultigraph_simple`,
  `Papers.arxiv_2604_07541.cycleCompleteMultigraph_connected`,
  `Papers.arxiv_2604_07541.cycleCompleteSimple_connected`: the cycle-complete gadget
  construction `C_m[K_{n+1}]`, simplicity, connectedness, and finiteness.
* `Papers.arxiv_2604_07541.reliabilityPoly_cycleCompleteSimple`,
  `Papers.arxiv_2604_07541.reliability_cycleCompleteSimple`,
  `Papers.arxiv_2604_07541.mem_reliabilityRootSetSimple_of_cycleComplete`: reliability identity
  for `C_m[K_{n+1}]` and membership criterion in `SimpleGraph.reliabilityRootSetSimple`.
* `Papers.arxiv_2604_07541.realReliabilityRootSetSimple`,
  `Papers.arxiv_2604_07541.thmMain_complex`,
  `Papers.arxiv_2604_07541.thmMain_real`,
  `Papers.arxiv_2604_07541.thmMain`: complex unit-disk density and real-axis closure
  `[-1, 0] ∪ {1}` for simple graphs.
* `Papers.arxiv_2604_07541.cycleBundleMultigraph`,
  `Papers.arxiv_2604_07541.reliabilityPoly_cycleBundleMultigraph`,
  `Papers.arxiv_2604_07541.reliability_cycleBundleMultigraph`,
  `Papers.arxiv_2604_07541.realReliabilityRootSetMulti`,
  `Papers.arxiv_2604_07541.closedBall_subset_closure_reliabilityRootSetMulti`,
  `Papers.arxiv_2604_07541.closure_realReliabilityRootSetMulti_eq`: Brown--Colbourn multigraph
  recovery via `RootsLemma` and Figure 1 instantiations `C_7[K_2^{‖5}]` and `C_7[K_6]`.

## Source correspondence

Corresponds to Sections 1 and 3 of `main.tex` (and
`{cycle_bundle_fig.tex,cycle_K6_fig.tex}`):

* `\label{eq:rel-cycle}`: `reliabilityPoly_cycleCompleteSimple`,
  `reliability_cycleCompleteSimple`, `mem_reliabilityRootSetSimple_of_cycleComplete`.
* `\label{thm:main}`: `thmMain_complex`, `thmMain_real`, `thmMain`.
* Remark 3.2: `cycleBundleMultigraph`, `reliabilityPoly_cycleBundleMultigraph`,
  `reliability_cycleBundleMultigraph`, `closedBall_subset_closure_reliabilityRootSetMulti`,
  `closure_realReliabilityRootSetMulti_eq`.
* `\label{fig:constructions}` (`cycle_bundle_fig.tex`, `cycle_K6_fig.tex`):
  `cycleBundleMultigraph_seven_five_connected`,
  `reliabilityPoly_cycleBundleMultigraph_seven_five`,
  `reliability_cycleBundleMultigraph_seven_five`,
  `cycleCompleteMultigraph_seven_five_simple`,
  `cycleCompleteSimple_seven_five_connected`,
  `reliabilityPoly_cycleCompleteSimple_seven_five`,
  `reliability_cycleCompleteSimple_seven_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_07541

open Polynomial Set Filter Topology Metric
open scoped Graph Graph.Reliability

universe u v

section CycleCompleteConstruction

/-- The multigraph `C_m[K_{n+1}]` obtained by replacing each edge of the `m`-cycle
`SimpleGraph.cycleGraph m` with a copy of `K_{n+1}` attached at terminals `0` and `1`. -/
noncomputable def cycleCompleteMultigraph (m n : ℕ) (hn : 1 ≤ n) :
    Graph (Fin m ⊕ (Sym2 (Fin m) × Fin (n + 1))) (Sym2 (Fin m) × Sym2 (Fin (n + 1))) :=
  (Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)).edgeSubst
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1)))) 0 ⟨1, by omega⟩
    (fun e ↦ e.out.1) (fun e ↦ e.out.2)
    (fun e he ↦ (Graph.ofSimpleGraph_isLink _ e e.out.1 e.out.2).mpr
      ⟨(Sym2.mk_fst_out_snd_out e).symm, Graph.edgeSet_ofSimpleGraph _ ▸ he⟩)

/-- Definitional unfolding of `cycleCompleteMultigraph`. -/
theorem cycleCompleteMultigraph_def (m n : ℕ) (hn : 1 ≤ n) :
    cycleCompleteMultigraph m n hn =
      (Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)).edgeSubst
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1)))) 0 ⟨1, by omega⟩
        (fun e ↦ e.out.1) (fun e ↦ e.out.2)
        (fun e he ↦ (Graph.ofSimpleGraph_isLink _ e e.out.1 e.out.2).mpr
          ⟨(Sym2.mk_fst_out_snd_out e).symm, Graph.edgeSet_ofSimpleGraph _ ▸ he⟩) := by
  rw [cycleCompleteMultigraph]

/-- The actual vertex set of `cycleCompleteMultigraph m n hn` is finite. -/
instance instFiniteVertexCycleComplete (m n : ℕ) (hn : 1 ≤ n) :
    Finite V(cycleCompleteMultigraph m n hn) := by
  rw [cycleCompleteMultigraph_def]
  have : Finite V(Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)) := by
    rw [Graph.vertexSet_ofSimpleGraph]
    exact Set.finite_univ.to_subtype
  have : Finite V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1)))) := by
    rw [Graph.vertexSet_ofSimpleGraph]
    exact Set.finite_univ.to_subtype
  infer_instance

/-- The actual edge set of `cycleCompleteMultigraph m n hn` is finite. -/
instance instFiniteEdgeCycleComplete (m n : ℕ) (hn : 1 ≤ n) :
    Finite E(cycleCompleteMultigraph m n hn) := by
  rw [cycleCompleteMultigraph_def]
  infer_instance

/-- The underlying simple graph `C_m[K_{n+1}]` on `V(cycleCompleteMultigraph m n hn)`. -/
noncomputable def cycleCompleteSimple (m n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph V(cycleCompleteMultigraph m n hn) :=
  (cycleCompleteMultigraph m n hn).toSimpleGraph

/-- Definitional unfolding of `cycleCompleteSimple`. -/
theorem cycleCompleteSimple_def (m n : ℕ) (hn : 1 ≤ n) :
    cycleCompleteSimple m n hn = (cycleCompleteMultigraph m n hn).toSimpleGraph := by
  rw [cycleCompleteSimple]

private lemma zero_ne_one_fin_succ {n : ℕ} (_ : 1 ≤ n) :
    (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ :=
  Fin.ne_of_val_ne Nat.zero_ne_one

private lemma graph_ofSimpleGraph_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : (Graph.ofSimpleGraph G).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨⟨v₀, by simp⟩, fun x y _ _ ↦ ?_⟩
  exact (SimpleGraph.reachable_ofSimpleGraph_iff G x y).mpr (hG.preconnected x y)

private lemma completeGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact SimpleGraph.Connected.mk fun x y ↦
    if hxy : x = y then hxy ▸ SimpleGraph.Reachable.rfl else SimpleGraph.Adj.reachable hxy

/-- For every `m` and `n ≥ 1`, the multigraph `cycleCompleteMultigraph m n hn` is simple. -/
theorem cycleCompleteMultigraph_simple (m n : ℕ) (hn : 1 ≤ n) :
    (cycleCompleteMultigraph m n hn).Simple := by
  rw [cycleCompleteMultigraph_def]
  exact Graph.edgeSubst_simple _ _ (zero_ne_one_fin_succ hn) (Or.inl inferInstance) _ _ _

/-- For every `m ≥ 3` and `n ≥ 1`, the multigraph `cycleCompleteMultigraph m n hn` is connected. -/
theorem cycleCompleteMultigraph_connected {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (cycleCompleteMultigraph m n hn).Connected := by
  rw [cycleCompleteMultigraph_def]
  have hCm : (Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)).Connected := by
    have hc : (SimpleGraph.cycleGraph m).Connected := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact SimpleGraph.connected_cycleGraph_add_one
    exact graph_ofSimpleGraph_connected hc
  have hKn : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1)))).Connected :=
    graph_ofSimpleGraph_connected (completeGraph_connected (Nat.succ_pos n))
  exact Graph.edgeSubst_connected hCm hKn (zero_ne_one_fin_succ hn)
    (by simp) (by simp) _ _ _

/-- For every `m ≥ 3` and `n ≥ 1`, the simple graph `cycleCompleteSimple m n hn` is connected. -/
theorem cycleCompleteSimple_connected {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (cycleCompleteSimple m n hn).Connected := by
  rw [cycleCompleteSimple_def]
  exact Graph.connected_iff_toSimpleGraph_connected.mp
    (cycleCompleteMultigraph_connected hm hn)

/-- All-terminal reliability polynomial of `C_m[K_{n+1}]` in `ℤ[X]` for `m ≥ 3` and `n ≥ 1`. -/
theorem reliabilityPoly_cycleCompleteSimple {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (cycleCompleteSimple m n hn).reliabilityPoly =
      ((⊤ : SimpleGraph (Fin (n + 1))).reliabilityPoly) ^ (m - 1) *
        ((⊤ : SimpleGraph (Fin (n + 1))).reliabilityPoly +
          (m : Polynomial ℤ) *
            (⊤ : SimpleGraph (Fin (n + 1))).splitReliabilityPoly 0 ⟨1, by omega⟩) := by
  have hsimp : (cycleCompleteMultigraph m n hn).Simple := cycleCompleteMultigraph_simple m n hn
  rw [cycleCompleteSimple_def, Graph.Simple.toSimpleGraph_reliabilityPoly_eq]
  have hsub := SimpleGraph.reliabilityPoly_cycleGraph_edgeSubst hm
    (H := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1))))
    (zero_ne_one_fin_succ hn) (by simp) (by simp)
    (fun e ↦ e.out.1) (fun e ↦ e.out.2)
    (fun e he ↦ (Graph.ofSimpleGraph_isLink _ e e.out.1 e.out.2).mpr
      ⟨(Sym2.mk_fst_out_snd_out e).symm, Graph.edgeSet_ofSimpleGraph _ ▸ he⟩)
  dsimp only [cycleCompleteMultigraph]
  simpa only [← SimpleGraph.reliabilityPoly_def, ← SimpleGraph.splitReliabilityPoly_def] using hsub

/-- Ring-evaluation form of the all-terminal reliability identity for `C_m[K_{n+1}]`. -/
theorem reliability_cycleCompleteSimple {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {R : Type*} [CommRing R] (q : R) :
    (cycleCompleteSimple m n hn).reliability q =
      ((⊤ : SimpleGraph (Fin (n + 1))).reliability q) ^ (m - 1) *
        ((⊤ : SimpleGraph (Fin (n + 1))).reliability q +
          (m : R) *
            (⊤ : SimpleGraph (Fin (n + 1))).splitReliability 0 ⟨1, by omega⟩ q) := by
  rw [SimpleGraph.reliability_def, Graph.reliability_def, ← SimpleGraph.reliabilityPoly_def,
    reliabilityPoly_cycleCompleteSimple hm hn]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_natCast]
  simp [SimpleGraph.reliability_def, Graph.reliability_def, SimpleGraph.reliabilityPoly_def,
    SimpleGraph.splitReliability_def, Graph.splitReliability_def,
    SimpleGraph.splitReliabilityPoly_def]

/-- Every complex root of `R(K_{n+1}; q) + m * S(K_{n+1}; 0, 1; q)` (`m ≥ 3`, `n ≥ 1`) is a
reliability root of the connected simple graph `C_m[K_{n+1}]`. -/
theorem mem_reliabilityRootSetSimple_of_cycleComplete {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {q : ℂ}
    (hq : (⊤ : SimpleGraph (Fin (n + 1))).reliability q +
      (m : ℂ) * (⊤ : SimpleGraph (Fin (n + 1))).splitReliability 0 ⟨1, by omega⟩ q = 0) :
    q ∈ SimpleGraph.reliabilityRootSetSimple := by
  have hrel : (cycleCompleteSimple m n hn).reliability q = 0 := by
    rw [reliability_cycleCompleteSimple hm hn q, hq, mul_zero]
  exact SimpleGraph.mem_reliabilityRootSetSimple_of_simpleGraph
    (cycleCompleteSimple_connected hm hn) hrel

/-- Variant of `mem_reliabilityRootSetSimple_of_cycleComplete` for arbitrary distinct terminals
`u ≠ v` in `Fin (n + 1)`. -/
theorem mem_reliabilityRootSetSimple_of_completeGraph_add_split_eq_zero
    {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) {u v : Fin (n + 1)} (huv : u ≠ v) {q : ℂ}
    (hq : (⊤ : SimpleGraph (Fin (n + 1))).reliability q +
      (m : ℂ) * (⊤ : SimpleGraph (Fin (n + 1))).splitReliability u v q = 0) :
    q ∈ SimpleGraph.reliabilityRootSetSimple := by
  have hsplit : (⊤ : SimpleGraph (Fin (n + 1))).splitReliability u v q =
      (⊤ : SimpleGraph (Fin (n + 1))).splitReliability 0 ⟨1, by omega⟩ q :=
    splitReliability_completeGraph_eq huv (zero_ne_one_fin_succ hn) q
  rw [hsplit] at hq
  exact mem_reliabilityRootSetSimple_of_cycleComplete hm hn hq

end CycleCompleteConstruction

section MainTheorem

/-- The real reliability root set `Z_simple ∩ ℝ` of all connected finite simple graphs. -/
def realReliabilityRootSetSimple : Set ℝ :=
  {q : ℝ | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ G.reliability q = 0}

/-- Definitional unfolding of `realReliabilityRootSetSimple`. -/
theorem realReliabilityRootSetSimple_def :
    realReliabilityRootSetSimple =
      {q : ℝ | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
        G.Connected ∧ G.reliability q = 0} := by
  rw [realReliabilityRootSetSimple]

/-- Membership characterization for `realReliabilityRootSetSimple`. -/
@[simp, grind =]
theorem mem_realReliabilityRootSetSimple_iff (q : ℝ) :
    q ∈ realReliabilityRootSetSimple ↔
      ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ G.reliability q = 0 := by
  exact Iff.rfl

/-- A real number lies in `realReliabilityRootSetSimple` if and only if its complex embedding
lies in `SimpleGraph.reliabilityRootSetSimple`. -/
theorem ofReal_mem_reliabilityRootSetSimple_iff (q : ℝ) :
    (q : ℂ) ∈ SimpleGraph.reliabilityRootSetSimple ↔ q ∈ realReliabilityRootSetSimple := by
  rw [SimpleGraph.reliabilityRootSetSimple_def]
  constructor
  · rintro ⟨V, hV, G, hG, hGq⟩
    rw [SimpleGraph.reliability_def, Graph.reliability_ofReal, ← SimpleGraph.reliability_def,
      Complex.ofReal_eq_zero] at hGq
    exact ⟨V, hV, G, hG, hGq⟩
  · rintro ⟨V, hV, G, hG, hGq⟩
    refine ⟨V, hV, G, hG, ?_⟩
    rw [SimpleGraph.reliability_def, Graph.reliability_ofReal, ← SimpleGraph.reliability_def, hGq,
      Complex.ofReal_zero]

/-- Universe-polymorphic membership criterion for `realReliabilityRootSetSimple`. -/
theorem mem_realReliabilityRootSetSimple_of_simpleGraph {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {q : ℝ} (hq : G.reliability q = 0) :
    q ∈ realReliabilityRootSetSimple := by
  have hC : G.reliability (q : ℂ) = 0 := by
    rw [SimpleGraph.reliability_def, Graph.reliability_ofReal, ← SimpleGraph.reliability_def, hq,
      Complex.ofReal_zero]
  exact (ofReal_mem_reliabilityRootSetSimple_iff q).mp
    (SimpleGraph.mem_reliabilityRootSetSimple_of_simpleGraph hG hC)

private noncomputable def completeRelSeq (n : ℕ) (q : ℂ) : ℂ :=
  (⊤ : SimpleGraph (Fin (n + 1))).reliability q

private noncomputable def completeSplitSeq (n : ℕ) (q : ℂ) : ℂ :=
  (⊤ : SimpleGraph (Fin (n + 1))).splitReliability 0 ⟨min n 1, by omega⟩ q

private lemma analyticOnNhd_completeRelSeq (n : ℕ) :
    AnalyticOnNhd ℂ (completeRelSeq n) (Metric.ball 0 1) := by
  have hfn : completeRelSeq n =
      fun q : ℂ ↦ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1)))).reliability q :=
    funext fun q ↦ by rw [completeRelSeq, SimpleGraph.reliability_def]
  rw [hfn]
  exact (Graph.analyticOnNhd_reliability _).mono (Set.subset_univ _)

private lemma analyticOnNhd_completeSplitSeq (n : ℕ) :
    AnalyticOnNhd ℂ (completeSplitSeq n) (Metric.ball 0 1) := by
  have hfn : completeSplitSeq n =
      fun q : ℂ ↦ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (n + 1)))).splitReliability
        0 ⟨min n 1, by omega⟩ q :=
    funext fun q ↦ by rw [completeSplitSeq, SimpleGraph.splitReliability_def]
  rw [hfn]
  exact (Graph.analyticOnNhd_splitReliability _ _ _).mono (Set.subset_univ _)

private lemma tendstoUniformlyOn_completeRelSeq {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn completeRelSeq (fun _ ↦ (1 : ℂ)) atTop K := by
  have h := tendstoUniformlyOn_completeGraph_reliability_compact hK hKsub
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  exact eventually_atTop.mpr ⟨N, fun n hn q hq ↦ hN (n + 1) (by omega) q hq⟩

private lemma tendstoUniformlyOn_completeSplitSeq {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball 0 1 \ {0}) :
    TendstoUniformlyOn (fun n z ↦ completeSplitSeq n z / z ^ n) (fun _ ↦ (2 : ℂ)) atTop K := by
  refine tendstoUniformlyOn_completeGraph_splitReliability_succ_div_compact hK hKsub
    (fun _ ↦ 0) (fun n ↦ ⟨min n 1, by omega⟩) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn h
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero, min_eq_right hn] at hv
  omega

private lemma completeSeq_real (n : ℕ) (_ : 1 ≤ n) (x : ℝ) (_ : x ∈ Set.Ioo (-1 : ℝ) 0) :
    (completeRelSeq n (x : ℂ)).im = 0 ∧ (completeSplitSeq n (x : ℂ)).im = 0 := by
  constructor
  · rw [completeRelSeq, SimpleGraph.reliability_def, Graph.reliability_ofReal, Complex.ofReal_im]
  · rw [completeSplitSeq, SimpleGraph.splitReliability_def, Graph.splitReliability_ofReal,
      Complex.ofReal_im]

private lemma rootsLemmaZeroSet_completeSeq_subset :
    rootsLemmaZeroSet completeRelSeq completeSplitSeq ⊆ SimpleGraph.reliabilityRootSetSimple := by
  intro q hq
  obtain ⟨_, n, hn, m, hm, hzero⟩ := (mem_rootsLemmaZeroSet_iff _ _ q).mp hq
  have hmin : (⟨min n 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [min_eq_right hn])
  rw [completeRelSeq, completeSplitSeq, hmin] at hzero
  exact mem_reliabilityRootSetSimple_of_cycleComplete hm hn hzero

/-- Complex reliability roots of connected finite simple graphs are dense in the open unit
disk `Metric.ball (0 : ℂ) 1`. -/
theorem ball_subset_closure_reliabilityRootSetSimple :
    Metric.ball (0 : ℂ) 1 ⊆ closure SimpleGraph.reliabilityRootSetSimple := by
  have hsub := ball_subset_closure_rootsLemmaZeroSet
    (fun n _ ↦ analyticOnNhd_completeRelSeq n) (fun n _ ↦ analyticOnNhd_completeSplitSeq n)
    (by norm_num : (2 : ℂ) ≠ 0)
    (fun K hKsub hK ↦ tendstoUniformlyOn_completeRelSeq hK hKsub)
    (fun K hKsub hK ↦ tendstoUniformlyOn_completeSplitSeq hK hKsub)
  exact hsub.trans (closure_mono rootsLemmaZeroSet_completeSeq_subset)

/-- Complex reliability roots of connected finite simple graphs are dense in the closed unit
disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem thmMain_complex :
    Metric.closedBall (0 : ℂ) 1 ⊆ closure SimpleGraph.reliabilityRootSetSimple := by
  have hsub := closedBall_subset_closure_rootsLemmaZeroSet
    (fun n _ ↦ analyticOnNhd_completeRelSeq n) (fun n _ ↦ analyticOnNhd_completeSplitSeq n)
    (by norm_num : (2 : ℂ) ≠ 0)
    (fun K hKsub hK ↦ tendstoUniformlyOn_completeRelSeq hK hKsub)
    (fun K hKsub hK ↦ tendstoUniformlyOn_completeSplitSeq hK hKsub)
  exact hsub.trans (closure_mono rootsLemmaZeroSet_completeSeq_subset)

/-- Real reliability roots of connected finite simple graphs in `(-1, 0)` are dense in
`[-1, 0]`. -/
theorem Icc_subset_closure_realReliabilityRootSetSimple_inter_Ioo :
    Set.Icc (-1 : ℝ) 0 ⊆ closure (realReliabilityRootSetSimple ∩ Set.Ioo (-1 : ℝ) 0) := by
  have hsub := real_Icc_subset_closure_rootsLemmaZeroSet
    (fun n _ ↦ analyticOnNhd_completeRelSeq n) (fun n _ ↦ analyticOnNhd_completeSplitSeq n)
    (by norm_num : (2 : ℂ) ≠ 0)
    (fun K hKsub hK ↦ tendstoUniformlyOn_completeRelSeq hK hKsub)
    (fun K hKsub hK ↦ tendstoUniformlyOn_completeSplitSeq hK hKsub)
    completeSeq_real
  refine hsub.trans (closure_mono fun x hx ↦ ?_)
  exact ⟨(ofReal_mem_reliabilityRootSetSimple_iff x).mp
    (rootsLemmaZeroSet_completeSeq_subset hx.2), hx.1⟩

/-- Real reliability roots of connected finite simple graphs are dense in `[-1, 0]`. -/
theorem Icc_subset_closure_realReliabilityRootSetSimple :
    Set.Icc (-1 : ℝ) 0 ⊆ closure realReliabilityRootSetSimple :=
  Icc_subset_closure_realReliabilityRootSetSimple_inter_Ioo.trans
    (closure_mono Set.inter_subset_left)

/-- `1` is a real reliability root of a connected finite simple graph (`K₂`). -/
theorem one_mem_realReliabilityRootSetSimple : (1 : ℝ) ∈ realReliabilityRootSetSimple :=
  (ofReal_mem_reliabilityRootSetSimple_iff 1).mp <| by
    simpa only [Complex.ofReal_one] using SimpleGraph.one_mem_reliabilityRootSetSimple

/-- Every real reliability root of a connected finite simple graph lies in `(-1, 0) ∪ {1}`. -/
theorem realReliabilityRootSetSimple_subset :
    realReliabilityRootSetSimple ⊆ Set.Ioo (-1 : ℝ) 0 ∪ {1} := by
  intro q hq
  have hC : (q : ℂ) ∈ SimpleGraph.reliabilityRootSetSimple ∩ Set.range Complex.ofReal :=
    ⟨(ofReal_mem_reliabilityRootSetSimple_iff q).mpr hq, q, rfl⟩
  obtain ⟨r, hr, heq⟩ := SimpleGraph.reliabilityRootSetSimple_inter_ofReal_subset hC
  exact (Complex.ofReal_injective heq) ▸ hr

/-- The topological closure of `realReliabilityRootSetSimple` in `ℝ` is `[-1, 0] ∪ {1}`. -/
theorem closure_realReliabilityRootSetSimple_eq :
    closure realReliabilityRootSetSimple = Set.Icc (-1 : ℝ) 0 ∪ {1} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ (isClosed_Icc.union isClosed_singleton)
    exact realReliabilityRootSetSimple_subset.trans
      (Set.union_subset_union_left _ Set.Ioo_subset_Icc_self)
  · refine Set.union_subset Icc_subset_closure_realReliabilityRootSetSimple ?_
    exact Set.singleton_subset_iff.mpr (subset_closure one_mem_realReliabilityRootSetSimple)

/-- Complex-embedded formulation of `closure_realReliabilityRootSetSimple_eq`. -/
theorem closure_reliabilityRootSetSimple_inter_ofReal_eq :
    closure (SimpleGraph.reliabilityRootSetSimple ∩ Set.range Complex.ofReal) =
      Complex.ofReal '' (Set.Icc (-1 : ℝ) 0 ∪ {1}) := by
  have himg : Complex.ofReal '' realReliabilityRootSetSimple =
      SimpleGraph.reliabilityRootSetSimple ∩ Set.range Complex.ofReal := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ ⟨(ofReal_mem_reliabilityRootSetSimple_iff x).mpr hx, x, rfl⟩,
      fun ⟨hz, x, hx⟩ ↦ ⟨x, (ofReal_mem_reliabilityRootSetSimple_iff x).mp (hx.symm ▸ hz), hx⟩⟩
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_
      ((isCompact_Icc.union isCompact_singleton).image Complex.continuous_ofReal).isClosed
    exact Set.inter_subset_inter_left _ (Subset.refl _) |>.trans
      (by
        rw [← himg]
        exact Set.image_mono realReliabilityRootSetSimple_subset |>.trans
          (Set.image_mono (Set.union_subset_union_left _ Set.Ioo_subset_Icc_self)))
  · rw [← closure_realReliabilityRootSetSimple_eq, ← himg]
    exact image_closure_subset_closure_image Complex.continuous_ofReal

/-- Real-part statement of the main theorem: real reliability roots of connected finite simple
graphs are dense in `[-1, 0]` and their closure is `[-1, 0] ∪ {1}`. -/
theorem thmMain_real :
    Set.Icc (-1 : ℝ) 0 ⊆ closure realReliabilityRootSetSimple ∧
      closure realReliabilityRootSetSimple = Set.Icc (-1 : ℝ) 0 ∪ {1} :=
  ⟨Icc_subset_closure_realReliabilityRootSetSimple, closure_realReliabilityRootSetSimple_eq⟩

/-- **Main Theorem (Buys 2026)**:
1. Complex reliability roots of connected finite simple graphs are dense in the closed unit disk
   `Metric.closedBall (0 : ℂ) 1`.
2. The closure of the real reliability roots of connected finite simple graphs is
   `[-1, 0] ∪ {1}`. -/
theorem thmMain :
    (Metric.closedBall (0 : ℂ) 1 ⊆ closure SimpleGraph.reliabilityRootSetSimple) ∧
      closure realReliabilityRootSetSimple = Set.Icc (-1 : ℝ) 0 ∪ {1} :=
  ⟨thmMain_complex, closure_realReliabilityRootSetSimple_eq⟩

end MainTheorem

section CycleBundleAndFigures

/-- The cycle-bundle multigraph `C_m[K_2^{‖n}]` obtained by replacing each edge of the `m`-cycle
`SimpleGraph.cycleGraph m` with a bundle of `n` parallel edges. -/
noncomputable def cycleBundleMultigraph (m n : ℕ) :
    Graph (Fin m ⊕ (Sym2 (Fin m) × Fin 2)) (Sym2 (Fin m) × ℕ) :=
  (Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)).edgeSubst
    (Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n})) 0 1
    (fun e ↦ e.out.1) (fun e ↦ e.out.2)
    (fun e he ↦ (Graph.ofSimpleGraph_isLink _ e e.out.1 e.out.2).mpr
      ⟨(Sym2.mk_fst_out_snd_out e).symm, Graph.edgeSet_ofSimpleGraph _ ▸ he⟩)

/-- Definitional unfolding of `cycleBundleMultigraph`. -/
theorem cycleBundleMultigraph_def (m n : ℕ) :
    cycleBundleMultigraph m n =
      (Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)).edgeSubst
        (Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n})) 0 1
        (fun e ↦ e.out.1) (fun e ↦ e.out.2)
        (fun e he ↦ (Graph.ofSimpleGraph_isLink _ e e.out.1 e.out.2).mpr
          ⟨(Sym2.mk_fst_out_snd_out e).symm, Graph.edgeSet_ofSimpleGraph _ ▸ he⟩) := by
  rw [cycleBundleMultigraph]

private lemma banana_edgeSet_eq_range (n : ℕ) :
    E(Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n})) = (Finset.range n : Set ℕ) := by
  rw [Graph.edgeSet_banana]
  ext k
  simp

/-- The actual vertex set of `cycleBundleMultigraph m n` is finite. -/
instance instFiniteVertexCycleBundle (m n : ℕ) : Finite V(cycleBundleMultigraph m n) := by
  rw [cycleBundleMultigraph_def]
  have : Finite V(Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)) := by
    rw [Graph.vertexSet_ofSimpleGraph]
    exact Set.finite_univ.to_subtype
  have : Finite V(Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n})) := by
    rw [Graph.vertexSet_banana]
    exact ((Set.finite_singleton (1 : Fin 2)).insert 0).to_subtype
  infer_instance

/-- The actual edge set of `cycleBundleMultigraph m n` is finite. -/
instance instFiniteEdgeCycleBundle (m n : ℕ) : Finite E(cycleBundleMultigraph m n) := by
  rw [cycleBundleMultigraph_def, Graph.edgeSet_edgeSubst, Graph.edgeSet_ofSimpleGraph,
    banana_edgeSet_eq_range]
  exact ((Set.toFinite _).prod (Finset.range n).finite_toSet).to_subtype

/-- For every `m ≥ 3` and `n ≥ 1`, `cycleBundleMultigraph m n` is connected. -/
theorem cycleBundleMultigraph_connected {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (cycleBundleMultigraph m n).Connected := by
  rw [cycleBundleMultigraph_def]
  have hCm : (Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact graph_ofSimpleGraph_connected SimpleGraph.connected_cycleGraph_add_one
  have hBn : (Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n})).Connected :=
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana ⟨0, hn⟩)
  exact Graph.edgeSubst_connected hCm hBn (by decide : (0 : Fin 2) ≠ 1)
    (by simp) (by simp) _ _ _

/-- All-terminal reliability polynomial of `C_m[K_2^{‖n}]` in `ℤ[X]` for `m ≥ 3`. -/
theorem reliabilityPoly_cycleBundleMultigraph {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (cycleBundleMultigraph m n).reliabilityPoly =
      (1 - (Polynomial.X : Polynomial ℤ) ^ n) ^ (m - 1) *
        (1 - (Polynomial.X : Polynomial ℤ) ^ n +
          (m : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ n) := by
  have hfin : Finite ({k : ℕ | k < n} : Set ℕ) := by
    rw [show ({k : ℕ | k < n} : Set ℕ) = (Finset.range n : Set ℕ) from by ext k; simp]
    exact (Finset.range n).finite_toSet.to_subtype
  have hEfin : Finite E(Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n})) := by
    rw [banana_edgeSet_eq_range]
    exact (Finset.range n).finite_toSet.to_subtype
  have hncard : ({k : ℕ | k < n} : Set ℕ).ncard = n := by
    rw [show ({k : ℕ | k < n} : Set ℕ) = (Finset.range n : Set ℕ) from by ext k; simp,
      Set.ncard_coe_finset, Finset.card_range]
  have hsub := SimpleGraph.reliabilityPoly_cycleGraph_edgeSubst hm
    (H := Graph.banana (0 : Fin 2) 1 ({k : ℕ | k < n}))
    (by decide : (0 : Fin 2) ≠ 1) (by simp) (by simp)
    (fun e ↦ e.out.1) (fun e ↦ e.out.2)
    (fun e he ↦ (Graph.ofSimpleGraph_isLink _ e e.out.1 e.out.2).mpr
      ⟨(Sym2.mk_fst_out_snd_out e).symm, Graph.edgeSet_ofSimpleGraph _ ▸ he⟩)
  rw [Graph.reliabilityPoly_banana (by decide : (0 : Fin 2) ≠ 1),
    Graph.splitReliabilityPoly_banana (by decide : (0 : Fin 2) ≠ 1), hncard] at hsub
  dsimp only [cycleBundleMultigraph]
  exact hsub

/-- Ring-evaluation form of the all-terminal reliability identity for `C_m[K_2^{‖n}]`. -/
theorem reliability_cycleBundleMultigraph {m : ℕ} (hm : 3 ≤ m) (n : ℕ) {R : Type*} [CommRing R]
    (q : R) :
    (cycleBundleMultigraph m n).reliability q =
      (1 - q ^ n) ^ (m - 1) * (1 - q ^ n + (m : R) * q ^ n) := by
  rw [Graph.reliability_def, reliabilityPoly_cycleBundleMultigraph hm n]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_natCast]

/-- The real reliability root set `Z_multi ∩ ℝ` of all connected finite-edge multigraphs. -/
def realReliabilityRootSetMulti : Set ℝ :=
  {q : ℝ | ∃ (V E : Type) (_ : Finite E) (G : Graph V E), G.Connected ∧ G.reliability q = 0}

/-- Definitional unfolding of `realReliabilityRootSetMulti`. -/
theorem realReliabilityRootSetMulti_def :
    realReliabilityRootSetMulti =
      {q : ℝ | ∃ (V E : Type) (_ : Finite E) (G : Graph V E),
        G.Connected ∧ G.reliability q = 0} := by
  rw [realReliabilityRootSetMulti]

/-- Membership characterization for `realReliabilityRootSetMulti`. -/
@[simp, grind =]
theorem mem_realReliabilityRootSetMulti_iff (q : ℝ) :
    q ∈ realReliabilityRootSetMulti ↔
      ∃ (V E : Type) (_ : Finite E) (G : Graph V E), G.Connected ∧ G.reliability q = 0 := by
  exact Iff.rfl

/-- A real number lies in `realReliabilityRootSetMulti` if and only if its complex embedding
lies in `Graph.reliabilityRootSetMulti`. -/
theorem ofReal_mem_reliabilityRootSetMulti_iff (q : ℝ) :
    (q : ℂ) ∈ Graph.reliabilityRootSetMulti ↔ q ∈ realReliabilityRootSetMulti := by
  rw [Graph.reliabilityRootSetMulti_def]
  constructor
  · rintro ⟨V, E, hE, G, hG, hGq⟩
    rw [Graph.reliability_ofReal, Complex.ofReal_eq_zero] at hGq
    exact ⟨V, E, hE, G, hG, hGq⟩
  · rintro ⟨V, E, hE, G, hG, hGq⟩
    refine ⟨V, E, hE, G, hG, ?_⟩
    rw [Graph.reliability_ofReal, hGq, Complex.ofReal_zero]

/-- Universe-polymorphic membership criterion for `realReliabilityRootSetMulti`. -/
theorem mem_realReliabilityRootSetMulti_of_graph {V : Type u} {E : Type v} {G : Graph V E}
    [Finite E(G)] (hG : G.Connected) {q : ℝ} (hq : G.reliability q = 0) :
    q ∈ realReliabilityRootSetMulti := by
  have hC : G.reliability (q : ℂ) = 0 := by
    rw [Graph.reliability_ofReal, hq, Complex.ofReal_zero]
  exact (ofReal_mem_reliabilityRootSetMulti_iff q).mp
    (Graph.mem_reliabilityRootSetMulti_of_graph hG hC)

/-- Every complex root of `(1 - q ^ n) + m * q ^ n` (`m ≥ 3`, `n ≥ 1`) is a reliability root
of the connected multigraph `C_m[K_2^{‖n}]`. -/
theorem mem_reliabilityRootSetMulti_of_cycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {q : ℂ} (hq : (1 - q ^ n) + (m : ℂ) * q ^ n = 0) :
    q ∈ Graph.reliabilityRootSetMulti := by
  have hrel : (cycleBundleMultigraph m n).reliability q = 0 := by
    rw [reliability_cycleBundleMultigraph hm n q, hq, mul_zero]
  exact Graph.mem_reliabilityRootSetMulti_of_graph (cycleBundleMultigraph_connected hm hn) hrel

private lemma tendstoUniformlyOn_one_sub_pow {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n (z : ℂ) ↦ 1 - z ^ n) (fun _ ↦ (1 : ℂ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hKne : K.Nonempty
  · obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hρ1 : ‖q₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hKsub hq₀
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q₀) hρ1
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_eq_norm, show (1 : ℂ) - (1 - z ^ n) = z ^ n by ring, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) (hmax hz) n).trans_lt hn
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact Eventually.of_forall fun _ _ h ↦ False.elim h

private lemma tendstoUniformlyOn_const_one {K : Set ℂ} :
    TendstoUniformlyOn (fun (_ : ℕ) (_ : ℂ) ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma rootsLemmaZeroSet_bundle_subset :
    rootsLemmaZeroSet (fun n (z : ℂ) ↦ 1 - z ^ n) (fun n (z : ℂ) ↦ z ^ n) ⊆
      Graph.reliabilityRootSetMulti := by
  intro q hq
  obtain ⟨_, n, hn, m, hm, hzero⟩ := (mem_rootsLemmaZeroSet_iff _ _ q).mp hq
  exact mem_reliabilityRootSetMulti_of_cycleBundle hm hn hzero

/-- Complex Brown--Colbourn density recovered from the roots lemma: reliability roots of
connected finite-edge multigraphs are dense in `Metric.closedBall (0 : ℂ) 1`. -/
theorem closedBall_subset_closure_reliabilityRootSetMulti :
    Metric.closedBall (0 : ℂ) 1 ⊆ closure Graph.reliabilityRootSetMulti := by
  have hsub := closedBall_subset_closure_rootsLemmaZeroSet_of_quotient
    (f := fun n (z : ℂ) ↦ 1 - z ^ n) (g := fun n (z : ℂ) ↦ z ^ n)
    (q := fun _ _ ↦ (1 : ℂ)) (c := (1 : ℂ))
    (fun n _ ↦ analyticOnNhd_const.sub (analyticOnNhd_id.pow n))
    (fun n _ ↦ analyticOnNhd_id.pow n)
    one_ne_zero
    (fun _ _ _ _ ↦ by ring)
    (fun K hKsub hK ↦ tendstoUniformlyOn_one_sub_pow hK hKsub)
    (fun _ _ _ ↦ tendstoUniformlyOn_const_one)
  exact hsub.trans (closure_mono rootsLemmaZeroSet_bundle_subset)

/-- Complex reliability roots of connected finite-edge multigraphs are dense in the open unit
disk `Metric.ball (0 : ℂ) 1`. -/
theorem ball_subset_closure_reliabilityRootSetMulti :
    Metric.ball (0 : ℂ) 1 ⊆ closure Graph.reliabilityRootSetMulti :=
  Metric.ball_subset_closedBall.trans closedBall_subset_closure_reliabilityRootSetMulti

/-- Real reliability roots of connected finite-edge multigraphs are dense in `[-1, 0]`. -/
theorem Icc_subset_closure_realReliabilityRootSetMulti :
    Set.Icc (-1 : ℝ) 0 ⊆ closure realReliabilityRootSetMulti := by
  have hsub := real_Icc_subset_closure_rootsLemmaZeroSet_of_quotient
    (f := fun n (z : ℂ) ↦ 1 - z ^ n) (g := fun n (z : ℂ) ↦ z ^ n)
    (q := fun _ _ ↦ (1 : ℂ)) (c := (1 : ℂ))
    (fun n _ ↦ analyticOnNhd_const.sub (analyticOnNhd_id.pow n))
    (fun n _ ↦ analyticOnNhd_id.pow n)
    one_ne_zero
    (fun _ _ _ _ ↦ by ring)
    (fun K hKsub hK ↦ tendstoUniformlyOn_one_sub_pow hK hKsub)
    (fun _ _ _ ↦ tendstoUniformlyOn_const_one)
    (fun n _ x _ ↦ ⟨by simp [← Complex.ofReal_pow], by simp [← Complex.ofReal_pow]⟩)
  exact hsub.trans (closure_mono fun x hx ↦
    (ofReal_mem_reliabilityRootSetMulti_iff x).mp (rootsLemmaZeroSet_bundle_subset hx.2))

/-- Every real reliability root of a connected finite-edge multigraph lies in `[-1, 0) ∪ {1}`. -/
theorem realReliabilityRootSetMulti_subset :
    realReliabilityRootSetMulti ⊆ Set.Ico (-1 : ℝ) 0 ∪ {1} := by
  intro q hq
  have hC : (q : ℂ) ∈ Graph.reliabilityRootSetMulti ∩ Set.range Complex.ofReal :=
    ⟨(ofReal_mem_reliabilityRootSetMulti_iff q).mpr hq, q, rfl⟩
  obtain ⟨r, hr, heq⟩ := Graph.reliabilityRootSetMulti_inter_ofReal_subset hC
  exact (Complex.ofReal_injective heq) ▸ hr

/-- Real Brown--Colbourn closure recovered from the roots lemma: the closure of
`realReliabilityRootSetMulti` in `ℝ` is `[-1, 0] ∪ {1}`. -/
theorem closure_realReliabilityRootSetMulti_eq :
    closure realReliabilityRootSetMulti = Set.Icc (-1 : ℝ) 0 ∪ {1} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ (isClosed_Icc.union isClosed_singleton)
    exact realReliabilityRootSetMulti_subset.trans
      (Set.union_subset_union_left _ Set.Ico_subset_Icc_self)
  · refine Set.union_subset Icc_subset_closure_realReliabilityRootSetMulti ?_
    exact Set.singleton_subset_iff.mpr (subset_closure
      ((ofReal_mem_reliabilityRootSetMulti_iff 1).mp <| by
        simpa only [Complex.ofReal_one] using
          SimpleGraph.reliabilityRootSetSimple_subset_multi
            SimpleGraph.one_mem_reliabilityRootSetSimple))

/-- The cycle-bundle multigraph `C_7[K_2^{‖5}]` is connected. -/
theorem cycleBundleMultigraph_seven_five_connected :
    (cycleBundleMultigraph 7 5).Connected :=
  cycleBundleMultigraph_connected (by decide) (by decide)

/-- All-terminal reliability polynomial of `C_7[K_2^{‖5}]` in `ℤ[X]`. -/
theorem reliabilityPoly_cycleBundleMultigraph_seven_five :
    (cycleBundleMultigraph 7 5).reliabilityPoly =
      (1 - (Polynomial.X : Polynomial ℤ) ^ 5) ^ 6 *
        (1 + 6 * (Polynomial.X : Polynomial ℤ) ^ 5) := by
  rw [reliabilityPoly_cycleBundleMultigraph (by decide) 5]
  ring

/-- Ring evaluation of the all-terminal reliability polynomial of `C_7[K_2^{‖5}]`. -/
theorem reliability_cycleBundleMultigraph_seven_five {R : Type*} [CommRing R] (q : R) :
    (cycleBundleMultigraph 7 5).reliability q =
      (1 - q ^ 5) ^ 6 * (1 + 6 * q ^ 5) := by
  rw [Graph.reliability_def, reliabilityPoly_cycleBundleMultigraph_seven_five]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]

/-- The multigraph underlying `C_7[K_6]` is simple. -/
theorem cycleCompleteMultigraph_seven_five_simple :
    (cycleCompleteMultigraph 7 5 (by decide)).Simple :=
  cycleCompleteMultigraph_simple 7 5 (by decide)

/-- The simple graph `C_7[K_6]` is connected. -/
theorem cycleCompleteSimple_seven_five_connected :
    (cycleCompleteSimple 7 5 (by decide)).Connected :=
  cycleCompleteSimple_connected (by decide) (by decide)

/-- All-terminal reliability polynomial of `C_7[K_6]` in `ℤ[X]`. -/
theorem reliabilityPoly_cycleCompleteSimple_seven_five :
    (cycleCompleteSimple 7 5 (by decide)).reliabilityPoly =
      ((⊤ : SimpleGraph (Fin 6)).reliabilityPoly) ^ 6 *
        ((⊤ : SimpleGraph (Fin 6)).reliabilityPoly +
          7 * (⊤ : SimpleGraph (Fin 6)).splitReliabilityPoly 0 1) := by
  simpa using reliabilityPoly_cycleCompleteSimple (m := 7) (n := 5) (by decide) (by decide)

/-- Ring evaluation of the all-terminal reliability polynomial of `C_7[K_6]`. -/
theorem reliability_cycleCompleteSimple_seven_five {R : Type*} [CommRing R] (q : R) :
    (cycleCompleteSimple 7 5 (by decide)).reliability q =
      ((⊤ : SimpleGraph (Fin 6)).reliability q) ^ 6 *
        ((⊤ : SimpleGraph (Fin 6)).reliability q +
          7 * (⊤ : SimpleGraph (Fin 6)).splitReliability 0 1 q) := by
  simpa using reliability_cycleCompleteSimple (m := 7) (n := 5) (by decide) (by decide) q

end CycleBundleAndFigures

end Papers.arxiv_2604_07541

end
