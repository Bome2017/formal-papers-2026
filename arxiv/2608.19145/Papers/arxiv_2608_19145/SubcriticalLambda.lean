module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Patryk Morawski, Yuval
   Wigderson, "The critical probability for percolation on finite graphs", arXiv:2608.19145,
   https://arxiv.org/abs/2608.19145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2608_19145.DeferredIteration
import Papers.arxiv_2608_19145.ExplorationProcess
import Papers.arxiv_2608_19145.SpectralWeights

/-!
# Subcritical Percolation for Arbitrary Graphs and Regular Graphs

This module formalizes the two subcritical percolation theorems from
Christoph–Morawski–Wigderson (`arXiv:2608.19145`, `alternative.tex`) under standard Lean axioms:

1. `main_lambda_subcritical` (`thm:main lambda`, Part II): for every `ε, δ > 0`, there exists
   `L > 0` such that on every finite graph `G` and every `p ≤ (1 - ε) / λ(G)`, the probability
   that `G_p` has a connected component of order at least `L √|V|` is at most `δ`. The proof
   follows the paper's global path-counting and Markov inequality argument.
2. `regular_graphs_subcritical` (`thm:regular graphs`, Part II): for every `ε > 0`, there exists
   `L > 0` such that on sufficiently large finite `d`-regular graphs `G` with `p ≤ (1 - ε) / d`,
   the probability that `G_p` has a connected component of order at least `L log |V|` is at most
   `δ`. The proof applies `subcritical_cluster_weight_tail` with unit vertex weights and `λ = d`,
   followed by a union bound over all vertices.
-/

public section

namespace Papers.arxiv_2608_19145

open MeasureTheory ProbabilityTheory unitInterval
open scoped Matrix

/-! ### 1. Cylinder Probabilities, Empty-Graph Components, and Walk Edge Sets -/

section SubcriticalHelpers

private lemma bondMeasure_real_forall_open {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    (S : Finset G.edgeSet) :
    (G.bondMeasure p).real {ω | ∀ e ∈ S, ω e = true} = (p : ℝ) ^ S.card := by
  let g : ↥S → G.edgeSet := Subtype.val
  let pull : (G.edgeSet → Bool) → (↥S → Bool) := fun ω a ↦ ω (g a)
  have hpull_meas : Measurable pull := Measurable.of_eval fun a ↦ measurable_pi_apply (g a)
  have hm_sing : MeasurableSet ({fun _ : ↥S ↦ true} : Set (↥S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hpre : {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = true} =
      pull ⁻¹' ({fun _ : ↥S ↦ true} : Set (↥S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      ext a
      exact h a.1 a.2
    · intro h e he
      exact congrFun h ⟨e, he⟩
  calc
    (G.bondMeasure p).real {ω | ∀ e ∈ S, ω e = true}
      = (bernoulliHomMeasure G.edgeSet p).real
          (pull ⁻¹' ({fun _ ↦ true} : Set (↥S → Bool))) := by
            rw [G.bondMeasure_def, hpre]
    _ = ((bernoulliHomMeasure G.edgeSet p).map pull).real
          ({fun _ ↦ true} : Set (↥S → Bool)) := by
            rw [map_measureReal_apply hpull_meas hm_sing]
    _ = (bernoulliHomMeasure ↥S p).real ({fun _ ↦ true} : Set (↥S → Bool)) := by
            rw [SimpleGraph.map_precomp_bernoulliHomMeasure (g := g) Subtype.val_injective p]
    _ = (bernoulliProdMeasure (fun _ : ↥S ↦ p)).real
          ({fun _ ↦ true} : Set (↥S → Bool)) := by
            rw [bernoulliHomMeasure_def]
    _ = ∏ _ : ↥S, (p : ℝ) := by
          rw [bernoulliProdMeasure_real_singleton]
          refine Finset.prod_congr rfl fun _ _ ↦ ?_
          simp
    _ = (p : ℝ) ^ S.card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma bondMeasure_real_zero_eq_zero_of_finite_notMem {V : Type*} [Finite V]
    (G : SimpleGraph V) {p : unitInterval} (hp : (p : ℝ) = 0) {E : Set (G.edgeSet → Bool)}
    (hE : (fun _ : G.edgeSet ↦ false) ∉ E) :
    (G.bondMeasure p).real E = 0 := by
  have hp0 : p = 0 := Subtype.ext hp
  subst hp0
  have : Finite G.edgeSet := inferInstance
  have hmeas : MeasurableSet E := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  rw [G.bondMeasure_def, bernoulliHomMeasure_zero, measureReal_def,
    Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hE, ENNReal.toReal_zero]

private lemma component_supp_ncard_le_one_of_eq_bot {V : Type*} {H : SimpleGraph V}
    (hH : H = ⊥) (C : H.ConnectedComponent) :
    C.supp.ncard ≤ 1 := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  have hsub : C.supp ⊆ {v} := by
    intro u hu
    have hvC : H.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
    have huC : H.connectedComponentMk u = C := (C.mem_supp_iff u).mp hu
    have hreach : H.Reachable v u := SimpleGraph.ConnectedComponent.eq.mp (hvC.trans huC.symm)
    rw [hH, SimpleGraph.reachable_bot] at hreach
    exact Set.mem_singleton_iff.mpr hreach.symm
  calc
    C.supp.ncard ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton v)
    _ = 1 := Set.ncard_singleton v

private def walkEdgeList {V : Type*} {G : SimpleGraph V} :
    {x y : V} → G.Walk x y → List G.edgeSet
  | _, _, .nil => []
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ hadj q =>
      ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ :: walkEdgeList q

private lemma walkEdgeList_map_val {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y), (walkEdgeList w).map Subtype.val = w.edges
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
      simp [walkEdgeList, SimpleGraph.Walk.edges_cons, walkEdgeList_map_val q]

private def walkEdgeFinset {V : Type*} {G : SimpleGraph V} [DecidableEq G.edgeSet]
    {x y : V} (w : G.Walk x y) : Finset G.edgeSet :=
  (walkEdgeList w).toFinset

private lemma mem_walkEdgeFinset {V : Type*} {G : SimpleGraph V} [DecidableEq G.edgeSet]
    {x y : V} (w : G.Walk x y) (e : G.edgeSet) :
    e ∈ walkEdgeFinset w ↔ (e : Sym2 V) ∈ w.edges := by
  rw [walkEdgeFinset, List.mem_toFinset, ← List.mem_map_of_injective Subtype.val_injective,
    walkEdgeList_map_val]

private lemma walkEdgeFinset_card_of_isPath {V : Type*} {G : SimpleGraph V}
    [DecidableEq G.edgeSet] {x y : V} {w : G.Walk x y} (hw : w.IsPath) :
    (walkEdgeFinset w).card = w.length := by
  have hnodup_edges : w.edges.Nodup := hw.isTrail.edges_nodup
  have hnodup : (walkEdgeList w).Nodup :=
    List.Nodup.of_map Subtype.val (walkEdgeList_map_val w ▸ hnodup_edges)
  have hlen : (walkEdgeList w).length = w.length := by
    rw [← List.length_map Subtype.val, walkEdgeList_map_val, w.length_edges]
  rw [walkEdgeFinset, List.toFinset_card_of_nodup hnodup, hlen]

private lemma forall_mem_walkEdgeFinset_of_bondOpenGraph {V : Type*} {G : SimpleGraph V}
    [DecidableEq G.edgeSet] (ω : G.edgeSet → Bool) {x y : V}
    (q : (G.bondOpenGraph ω).Walk x y) :
    ∀ e ∈ walkEdgeFinset (q.map (SimpleGraph.Hom.ofLE (G.bondOpenGraph_le ω))), ω e = true := by
  intro e he
  rw [mem_walkEdgeFinset, SimpleGraph.Walk.edges_map] at he
  have hid : Sym2.map (SimpleGraph.Hom.ofLE (G.bondOpenGraph_le ω)) = id := Sym2.map_id
  rw [hid, List.map_id] at he
  have hed : (e : Sym2 V) ∈ (G.bondOpenGraph ω).edgeSet := q.edges_subset_edgeSet he
  rw [G.bondOpenGraph_edgeSet ω] at hed
  obtain ⟨hG, hω⟩ := hed
  have hsub : (⟨(e : Sym2 V), hG⟩ : G.edgeSet) = e := Subtype.ext rfl
  rwa [hsub] at hω

end SubcriticalHelpers

/-! ### 2. Subcritical Phase for Arbitrary Graphs (`thm:main lambda`, Part II) -/

section ArbitraryGraphsSubcritical

private abbrev PathIdx {V : Type*} (G : SimpleGraph V) (n : ℕ) :=
  Σ (k : Fin n) (x y : V), {w : G.Walk x y // w.IsPath ∧ w.length = k.1}

private noncomputable def pathCountRV {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq G.edgeSet]
    (ω : G.edgeSet → Bool) : ℝ :=
  ∑ p : PathIdx G (Fintype.card V),
    if ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true then (1 : ℝ) else 0

private lemma pathCountRV_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq G.edgeSet]
    (ω : G.edgeSet → Bool) :
    0 ≤ pathCountRV G ω := by
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs <;> norm_num

private lemma pathCountRV_ge_of_component {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq G.edgeSet]
    {L : ℝ} (hL : 0 ≤ L) {ω : G.edgeSet → Bool}
    {C : (G.bondOpenGraph ω).ConnectedComponent}
    (hC : L * Real.sqrt (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)) :
    L ^ 2 * (Fintype.card V : ℝ) ≤ pathCountRV G ω := by
  let S : Finset V := (Set.toFinite C.supp).toFinset
  have hS_card : (S.card : ℝ) = (C.supp.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card C.supp (Set.toFinite C.supp)).symm
  have hLsq : L ^ 2 * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hmul_nn : 0 ≤ L * Real.sqrt (Fintype.card V : ℝ) :=
      mul_nonneg hL (Real.sqrt_nonneg _)
    have hpow := pow_le_pow_left₀ hmul_nn (hC.trans_eq hS_card.symm) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hpow
    exact hpow
  let openPaths : Finset (PathIdx G (Fintype.card V)) :=
    Finset.univ.filter fun p ↦ ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true
  have hreach_pair : ∀ xy : V × V, xy ∈ S ×ˢ S →
      ∃ p : PathIdx G (Fintype.card V),
        p.2.1 = xy.1 ∧ p.2.2.1 = xy.2 ∧ ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_product] at hxy
    have hxC : x ∈ C.supp := (Set.Finite.mem_toFinset _).mp hxy.1
    have hyC : y ∈ C.supp := (Set.Finite.mem_toFinset _).mp hxy.2
    have hxmk := (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hxC
    have hymk := (SimpleGraph.ConnectedComponent.mem_supp_iff C y).mp hyC
    have hreach : (G.bondOpenGraph ω).Reachable x y :=
      SimpleGraph.ConnectedComponent.eq.mp (hxmk.trans hymk.symm)
    obtain ⟨q, hq_path⟩ := hreach.exists_isPath
    let hom : (G.bondOpenGraph ω) →g G := SimpleGraph.Hom.ofLE (G.bondOpenGraph_le ω)
    let w : G.Walk x y := q.map hom
    have hw_path : w.IsPath := hq_path.map Function.injective_id
    let k : Fin (Fintype.card V) := ⟨w.length, hw_path.length_lt⟩
    refine ⟨⟨k, x, y, ⟨w, hw_path, rfl⟩⟩, rfl, rfl, ?_⟩
    exact forall_mem_walkEdgeFinset_of_bondOpenGraph ω q
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨C.nonempty_supp.some⟩
  let φ : V × V → PathIdx G (Fintype.card V) := fun xy ↦
    if hxy : xy ∈ S ×ˢ S then (hreach_pair xy hxy).choose
    else ⟨⟨0, hV_pos⟩, C.nonempty_supp.some, C.nonempty_supp.some,
      ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
  have hφ_maps : Set.MapsTo φ ↑(S ×ˢ S) ↑openPaths := by
    intro xy hxy
    have hxy' : xy ∈ S ×ˢ S := hxy
    simp only [Finset.mem_coe, openPaths, Finset.mem_filter, Finset.mem_univ, true_and,
      φ, dite_eq_left hxy']
    exact (hreach_pair xy hxy').choose_spec.2.2
  have hφ_inj : Set.InjOn φ ↑(S ×ˢ S) := by
    intro xy₁ hxy₁ xy₂ hxy₂ heq
    have h1 : xy₁ ∈ S ×ˢ S := hxy₁
    have h2 : xy₂ ∈ S ×ˢ S := hxy₂
    simp only [φ, dite_eq_left h1, dite_eq_left h2] at heq
    have hs₁ := (hreach_pair xy₁ h1).choose_spec
    have hs₂ := (hreach_pair xy₂ h2).choose_spec
    have hfst : (hreach_pair xy₁ h1).choose.2.1 = (hreach_pair xy₂ h2).choose.2.1 := by
      rw [heq]
    have hsnd : (hreach_pair xy₁ h1).choose.2.2.1 = (hreach_pair xy₂ h2).choose.2.2.1 := by
      rw [heq]
    exact Prod.ext (hs₁.1.symm.trans (hfst.trans hs₂.1))
      (hs₁.2.1.symm.trans (hsnd.trans hs₂.2.1))
  have hcard_le : S.card ^ 2 ≤ openPaths.card := by
    have hprod : (S ×ˢ S).card = S.card ^ 2 := by
      rw [Finset.card_product, sq]
    rw [← hprod]
    exact Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  have hN_eq : pathCountRV G ω = (openPaths.card : ℝ) := by
    rw [pathCountRV, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : PathIdx G (Fintype.card V) ↦ ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true)]
    have h1 :
        ∑ p ∈ openPaths,
            (if ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true then (1 : ℝ) else 0) =
          (openPaths.card : ℝ) := by
      have hconst : ∀ p ∈ openPaths,
          (if ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true then (1 : ℝ) else 0) = 1 :=
        fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hp).2 h
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 :
        ∑ p ∈ Finset.univ.filter (fun p : PathIdx G (Fintype.card V) ↦
            ¬ ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true),
          (if ∀ e ∈ walkEdgeFinset p.2.2.2.1, ω e = true then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun _ hp ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hp).2
    change ∑ p ∈ openPaths, _ + _ = _
    rw [h1, h2, add_zero]
  have hS_le_N : (S.card : ℝ) ^ 2 ≤ pathCountRV G ω := by
    rw [hN_eq]
    exact_mod_cast hcard_le
  exact hLsq.trans hS_le_N

private lemma integral_pathCountRV {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq G.edgeSet] (p : unitInterval) :
    ∫ ω, pathCountRV G ω ∂(G.bondMeasure p) =
      ∑ k : Fin (Fintype.card V),
        (p : ℝ) ^ k.1 * ∑ x : V, ∑ y : V,
          (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ) := by
  have hf_int : ∀ q ∈ (Finset.univ : Finset (PathIdx G (Fintype.card V))),
      Integrable (fun ω : G.edgeSet → Bool ↦
        if ∀ e ∈ walkEdgeFinset q.2.2.2.1, ω e = true then (1 : ℝ) else 0) (G.bondMeasure p) :=
    fun _ _ ↦ Integrable.of_finite
  calc
    ∫ ω, pathCountRV G ω ∂(G.bondMeasure p)
      = ∑ q : PathIdx G (Fintype.card V),
          ∫ ω, (if ∀ e ∈ walkEdgeFinset q.2.2.2.1, ω e = true then (1 : ℝ) else 0)
            ∂(G.bondMeasure p) := by
          simp only [pathCountRV]
          exact integral_finsetSum Finset.univ hf_int
    _ = ∑ q : PathIdx G (Fintype.card V), (p : ℝ) ^ q.1.1 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          let S := walkEdgeFinset q.2.2.2.1
          have hmS : MeasurableSet {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = true} := by
            rw [measurableSpace_pi_bool_eq_top]
            exact MeasurableSpace.measurableSet_top
          have hind : (fun ω : G.edgeSet → Bool ↦
              if ∀ e ∈ S, ω e = true then (1 : ℝ) else 0) =
              {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = true}.indicator (fun _ ↦ (1 : ℝ)) := by
            ext ω
            simp [Set.indicator]
          rw [hind, integral_indicator_const (1 : ℝ) hmS, smul_eq_mul, mul_one,
            bondMeasure_real_forall_open G p S, walkEdgeFinset_card_of_isPath q.2.2.2.2.1,
            q.2.2.2.2.2]
    _ = ∑ k : Fin (Fintype.card V),
          (p : ℝ) ^ k.1 * ∑ x : V, ∑ y : V,
            (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma geom_sum_one_sub_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 - r) ^ k ≤ 1 / r := by
  have hne : 1 - r ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hnn : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have hr_ne : r ≠ 0 := hr0.ne'
  have hdiv : ((1 - r) ^ n - 1) / (1 - r - 1) = (1 - (1 - r) ^ n) / r := by
    field_simp
    ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right (by linarith) hr0.le

private lemma integral_pathCountRV_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq G.edgeSet] {p : unitInterval} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : (p : ℝ) ≤ (1 - r) / G.adjSpectralRadius)
    (hlam : 0 < G.adjSpectralRadius) :
    ∫ ω, pathCountRV G ω ∂(G.bondMeasure p) ≤ (Fintype.card V : ℝ) / r := by
  rw [integral_pathCountRV]
  have hterm : ∀ k : Fin (Fintype.card V),
      (p : ℝ) ^ k.1 * ∑ x : V, ∑ y : V,
        (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ) ≤
        (Fintype.card V : ℝ) * (1 - r) ^ k.1 := by
    intro k
    have hcard_walk : ∀ x y : V,
        (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ) ≤
          ((G.adjMatrix ℝ ^ k.1) x y) := by
      intro x y
      rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
      let ι : {w : G.Walk x y // w.IsPath ∧ w.length = k.1} → {w : G.Walk x y | w.length = k.1} :=
        fun w ↦ ⟨w.1, w.2.2⟩
      have hinj : Function.Injective ι := fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : {w : G.Walk x y | w.length = k.1} → G.Walk x y) h)
      exact_mod_cast Fintype.card_le_of_injective ι hinj
    have hsum_xy : ∑ x : V, ∑ y : V,
        (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ) ≤
          G.adjSpectralRadius ^ k.1 * (Fintype.card V : ℝ) := by
      calc
        ∑ x : V, ∑ y : V,
            (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ)
          ≤ ∑ x : V, ∑ y : V, (G.adjMatrix ℝ ^ k.1) x y :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hcard_walk x y
        _ = ∑ x : V, ((G.adjMatrix ℝ ^ k.1) *ᵥ (fun _ ↦ 1)) x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [Matrix.mulVec, dotProduct]
        _ ≤ G.adjSpectralRadius ^ k.1 * (Fintype.card V : ℝ) :=
              sum_adjMatrix_pow_mulVec_ones_le G k.1
    have hp_lam : (p : ℝ) * G.adjSpectralRadius ≤ 1 - r := by
      have hmul := mul_le_mul_of_nonneg_right hp hlam.le
      rwa [div_mul_cancel₀ _ hlam.ne'] at hmul
    have hp_pow_nn : 0 ≤ (p : ℝ) ^ k.1 := pow_nonneg p.2.1 k.1
    have hplam_nn : 0 ≤ (p : ℝ) * G.adjSpectralRadius := mul_nonneg p.2.1 hlam.le
    calc
      (p : ℝ) ^ k.1 * ∑ x : V, ∑ y : V,
          (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ)
        ≤ (p : ℝ) ^ k.1 * (G.adjSpectralRadius ^ k.1 * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_xy hp_pow_nn
      _ = (Fintype.card V : ℝ) * ((p : ℝ) * G.adjSpectralRadius) ^ k.1 := by
            rw [mul_pow]
            ring
      _ ≤ (Fintype.card V : ℝ) * (1 - r) ^ k.1 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hplam_nn hp_lam k.1)
              (Nat.cast_nonneg _)
  calc
    ∑ k : Fin (Fintype.card V),
        (p : ℝ) ^ k.1 * ∑ x : V, ∑ y : V,
          (Fintype.card {w : G.Walk x y // w.IsPath ∧ w.length = k.1} : ℝ)
      ≤ ∑ k : Fin (Fintype.card V), (Fintype.card V : ℝ) * (1 - r) ^ k.1 :=
          Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (Fintype.card V : ℝ) * ∑ k ∈ Finset.range (Fintype.card V), (1 - r) ^ k := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    _ ≤ (Fintype.card V : ℝ) * (1 / r) :=
          mul_le_mul_of_nonneg_left (geom_sum_one_sub_le hr0 hr1 _) (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) / r := by ring

/-- **Theorem (`thm:main lambda`, Part II — Subcritical phase)**:
For every `ε, δ > 0`, there exists `L > 0` such that on every finite graph `G` and every
`p ≤ (1 - ε) / λ(G)`, the probability that `G_p` contains a connected component of order at least
`L √|V|` is at most `δ`. -/
theorem main_lambda_subcritical.{u} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {p : unitInterval}, (p : ℝ) ≤ (1 - ε) / G.adjSpectralRadius →
      (G.bondMeasure p).real
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          L * Real.sqrt (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)} ≤ δ := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let L : ℝ := max 2 (Real.sqrt (2 / (δ * ε')))
  have hL_ge_two : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge_two
  refine ⟨L, hL_pos, fun {V} [Fintype V] G _ {p} hp ↦ ?_⟩
  classical
  let E : Set (G.edgeSet → Bool) :=
    {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
      L * Real.sqrt (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)}
  rcases isEmpty_or_nonempty V with hV_empty | hV_ne
  · have hE_empty : E = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨C, _⟩ ↦
      isEmptyElim C.nonempty_supp.some
    rw [show {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
      L * Real.sqrt (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)} = E from rfl, hE_empty,
      measureReal_empty]
    exact hδ.le
  · rcases eq_or_lt_of_le p.2.1 with hp0 | hp_pos
    · have hnot : (fun _ : G.edgeSet ↦ false) ∉ E := by
        rintro ⟨C, hC⟩
        have hnc : C.supp.ncard ≤ 1 :=
          component_supp_ncard_le_one_of_eq_bot G.bondOpenGraph_false C
        have hcard_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Fintype.card_pos
        have hsqrt_ge : 1 ≤ Real.sqrt (Fintype.card V : ℝ) :=
          (Real.le_sqrt_of_sq_le (by simpa using hcard_ge))
        have h2_le : 2 ≤ L * Real.sqrt (Fintype.card V : ℝ) := by
          nlinarith
        have hnc_real : (C.supp.ncard : ℝ) ≤ 1 := by exact_mod_cast hnc
        linarith
      exact (bondMeasure_real_zero_eq_zero_of_finite_notMem G hp0.symm hnot).trans_le hδ.le
    · have hlam_pos : 0 < G.adjSpectralRadius := by
        rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with h0 | hpos
        · rw [← h0, div_zero] at hp
          linarith
        · exact hpos
      have hp' : (p : ℝ) ≤ (1 - ε') / G.adjSpectralRadius := by
        have hnum : 1 - ε ≤ 1 - ε' := by linarith
        exact hp.trans (div_le_div_of_nonneg_right hnum hlam_pos.le)
      let n : ℕ := Fintype.card V
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hind_le : E.indicator (fun _ ↦ L ^ 2 * (n : ℝ)) ≤ pathCountRV G := by
        intro ω
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω]
          obtain ⟨C, hC⟩ := hω
          exact pathCountRV_ge_of_component G hL_pos.le hC
        · rw [Set.indicator_of_notMem hω]
          exact pathCountRV_nonneg G ω
      have hmE : MeasurableSet E := by
        have : Finite G.edgeSet := inferInstance
        rw [measurableSpace_pi_bool_eq_top]
        exact MeasurableSpace.measurableSet_top
      have hint_ind : Integrable (E.indicator (fun _ ↦ L ^ 2 * (n : ℝ))) (G.bondMeasure p) :=
        Integrable.of_finite
      have hint_N : Integrable (pathCountRV G) (G.bondMeasure p) := Integrable.of_finite
      have hmarkov : (G.bondMeasure p).real E * (L ^ 2 * (n : ℝ)) ≤
          ∫ ω, pathCountRV G ω ∂(G.bondMeasure p) := by
        calc
          (G.bondMeasure p).real E * (L ^ 2 * (n : ℝ))
            = (G.bondMeasure p).real E • (L ^ 2 * (n : ℝ)) := smul_eq_mul _ _
          _ = ∫ ω, E.indicator (fun _ ↦ L ^ 2 * (n : ℝ)) ω ∂(G.bondMeasure p) := by
                rw [integral_indicator_const (L ^ 2 * (n : ℝ)) hmE]
          _ ≤ ∫ ω, pathCountRV G ω ∂(G.bondMeasure p) :=
                integral_mono hint_ind hint_N hind_le
      have hupper := integral_pathCountRV_le G hε'0 (hε'1.trans (by norm_num)) hp' hlam_pos
      have hprod_pos : 0 < L ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_pos hL_pos) hn_pos
      have hprob_le : (G.bondMeasure p).real E ≤ ((n : ℝ) / ε') / (L ^ 2 * (n : ℝ)) :=
        (le_div_iff₀ hprod_pos).mpr (hmarkov.trans hupper)
      have hdiv_eq : ((n : ℝ) / ε') / (L ^ 2 * (n : ℝ)) = 1 / (L ^ 2 * ε') := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      have hL_sq : 2 / (δ * ε') ≤ L ^ 2 := by
        have hsqrt_le : Real.sqrt (2 / (δ * ε')) ≤ L := le_max_right _ _
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        exact hsq
      have hden_ge : 2 / δ ≤ L ^ 2 * ε' := by
        have hmul := mul_le_mul_of_nonneg_right hL_sq hε'0.le
        have hcancel : (2 / (δ * ε')) * ε' = 2 / δ := by
          have hε'_ne : ε' ≠ 0 := hε'0.ne'
          field_simp
        linarith [hcancel]
      have hinv_le : 1 / (L ^ 2 * ε') ≤ δ / 2 := by
        have hdiv := one_div_le_one_div_of_le (by positivity : 0 < 2 / δ) hden_ge
        simpa using hdiv
      linarith [hprob_le, hdiv_eq, hinv_le]

end ArbitraryGraphsSubcritical

/-! ### 3. Subcritical Phase for Regular Graphs (`thm:regular graphs`, Part II) -/

section RegularGraphsSubcritical

/-- **Theorem (`thm:regular graphs`, Part II — Subcritical phase)**:
For every `ε > 0`, there exists `L > 0` such that for every `δ > 0`, there exists `N` such that
on every finite `d`-regular graph `G` with `|V| ≥ N` and every `p ≤ (1 - ε) / d`, the
probability that `G_p` contains a connected component of order at least `L log |V|` is at most
`δ`. -/
theorem regular_graphs_subcritical.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {δ : ℝ}, 0 < δ →
      ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {d : ℕ}, G.IsRegularOfDegree d → ∀ {p : unitInterval},
        N ≤ Fintype.card V →
        (p : ℝ) ≤ (1 - ε) / (d : ℝ) →
        (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            L * Real.log (Fintype.card V : ℝ) ≤ (C.supp.ncard : ℝ)} ≤ δ := by
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let L : ℝ := 12 / ε' ^ 2
  have hL_pos : 0 < L := by positivity
  refine ⟨L, hL_pos, fun {δ} hδ ↦
    ⟨max 3 (Nat.ceil δ⁻¹), fun {V} [Fintype V] G _ {d} hd {p} hN hp ↦ ?_⟩⟩
  classical
  let n : ℕ := Fintype.card V
  have h3_le : 3 ≤ n := (le_max_left 3 _).trans hN
  have hceil_le : Nat.ceil δ⁻¹ ≤ n := (le_max_right _ _).trans hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) h3_le)
  have hexp_lt : Real.exp 1 ≤ (n : ℝ) := by
    have h3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3_le
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3r
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at h
  let E : Set (G.edgeSet → Bool) :=
    {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
      L * Real.log (n : ℝ) ≤ (C.supp.ncard : ℝ)}
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp_pos
  · have hnot : (fun _ : G.edgeSet ↦ false) ∉ E := by
      rintro ⟨C, hC⟩
      have hnc : (C.supp.ncard : ℝ) ≤ 1 := by
        exact_mod_cast component_supp_ncard_le_one_of_eq_bot G.bondOpenGraph_false C
      have hε'_sq : ε' ^ 2 ≤ 1 := by nlinarith
      have hL_ge : 12 ≤ L := by
        dsimp only [L]
        rw [le_div_iff₀ (sq_pos_of_pos hε'0)]
        nlinarith
      have hC_ge : 12 ≤ L * Real.log (n : ℝ) := by nlinarith
      linarith
    exact (bondMeasure_real_zero_eq_zero_of_finite_notMem G hp0.symm hnot).trans_le hδ.le
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp at hp
        linarith
      · exact Nat.cast_pos.mpr hd0
    have hp' : (p : ℝ) ≤ (1 - ε') / (d : ℝ) :=
      hp.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
    let w : V → ℝ := fun _ ↦ 1
    have hw : ∀ x : V, w x ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
    have heig : ∀ x : V, ∑ y ∈ G.neighborFinset x, w y ≤ (d : ℝ) * w x := by
      intro x
      simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree,
        hd.degree_eq x, le_rfl]
    let thresh : ℝ := L * Real.log (n : ℝ)
    have hE_sub : E ⊆ ⋃ v : V, {ω | thresh ≤ weightSum w (clusterFinset G ω v)} := by
      intro ω ⟨C, hC⟩
      obtain ⟨v, hv⟩ := C.nonempty_supp
      have hCeq : C = (G.bondOpenGraph ω).connectedComponentMk v :=
        (C.mem_supp_iff v).mp hv |>.symm
      have hcard : C.supp.ncard = (clusterFinset G ω v).card := by
        rw [hCeq, cluster_eq_ncard G ω v]
      have hw_card : weightSum w (clusterFinset G ω v) = ((clusterFinset G ω v).card : ℝ) := by
        simp [weightSum_def, w]
      refine Set.mem_iUnion.mpr ⟨v, ?_⟩
      change thresh ≤ weightSum w (clusterFinset G ω v)
      rw [hw_card, ← hcard]
      exact hC
    have htail_v : ∀ v : V,
        (G.bondMeasure p).real {ω | thresh ≤ weightSum w (clusterFinset G ω v)} ≤
          (n : ℝ)⁻¹ ^ 2 := by
      intro v
      have htail := subcritical_cluster_weight_tail G hε'0 hε'1 hd_pos hw hp' heig v thresh
      have hexp_eq : 1 - ε' ^ 2 * thresh / 4 = 1 - 3 * Real.log (n : ℝ) := by
        have hε'_ne : ε' ≠ 0 := hε'0.ne'
        dsimp only [thresh, L]
        field_simp
        ring
      have hexp_le : 1 - 3 * Real.log (n : ℝ) ≤ -(Real.log (n : ℝ) + Real.log (n : ℝ)) := by
        linarith
      have hexp_rhs : Real.exp (-(Real.log (n : ℝ) + Real.log (n : ℝ))) = (n : ℝ)⁻¹ ^ 2 := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hn_pos, sq, mul_inv_rev]
      rw [hexp_eq] at htail
      exact htail.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq hexp_rhs)
    have hunion : (G.bondMeasure p).real E ≤
        ∑ v : V, (G.bondMeasure p).real {ω | thresh ≤ weightSum w (clusterFinset G ω v)} :=
      (measureReal_mono hE_sub).trans (measureReal_iUnion_fintype_le _)
    have hsum_le :
        (∑ v : V, (G.bondMeasure p).real {ω | thresh ≤ weightSum w (clusterFinset G ω v)}) ≤
          (n : ℝ)⁻¹ := by
      have h1 : (∑ v : V, (G.bondMeasure p).real {ω | thresh ≤ weightSum w (clusterFinset G ω v)}) ≤
          ∑ _v : V, (n : ℝ)⁻¹ ^ 2 := Finset.sum_le_sum fun v _ ↦ htail_v v
      have h2 : (∑ _v : V, (n : ℝ)⁻¹ ^ 2) = (n : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        change (n : ℝ) * (n : ℝ)⁻¹ ^ 2 = (n : ℝ)⁻¹
        field_simp
      exact h1.trans_eq h2
    have hinv_le : (n : ℝ)⁻¹ ≤ δ := by
      have hle : δ⁻¹ ≤ (n : ℝ) := Nat.le_of_ceil_le hceil_le
      exact (inv_le_iff_one_le_mul₀ hn_pos).mpr ((inv_le_iff_one_le_mul₀ hδ).mp hle |>.trans_eq
        (mul_comm _ _))
    exact (hunion.trans hsum_le).trans hinv_le

end RegularGraphsSubcritical

end Papers.arxiv_2608_19145
