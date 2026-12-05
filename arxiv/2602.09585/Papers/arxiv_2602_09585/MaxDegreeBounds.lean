module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.MaxDegreeTools

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Degree Growth Constant, Comparison Tools, and Long Δ-Paths

This module formalizes the degree growth constant (`dgc`), the asymptotic comparison relations
(`MaxDegLeFrom` and `IterContainedGe`), and the `LongDeltaPath` reduction from Section 3.1 of
Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), in Lean with standard Lean axioms, together with literal erratum
counterexamples for `prop:dgc` and `Comp1`.

## Main declarations

- **Degree growth constant (`prop:dgc`, `obs:r1todgc`, `Comp1`, `obs:r2todgc`)**:
  `eq_dgc_mul_two_pow_add_two`, `dgc_eq_of_eventually`, `dgc_ge_of_eventually_ge`,
  `proposition_dgc`, `observation_r1_to_dgc`, `lemma_comp1`, `observation_r2_to_dgc`, plus literal
  counterexamples `counterexample_dgc_pathGraph_three` (and `counterexample_comp1_literal` in
  `MaxDegreeLocalBounds`).
- **Long Δ-path lemma (`LongDeltaPath`)**: `lemma_long_delta_path`, `lemma_long_delta_path_int`.

## Source correspondence

- `Maximum_degree.tex` (`\label{prop:dgc}` through `\label{LongDeltaPath}`, lines 64–131).

## Formalization Notes

- `proposition_dgc` adds `hnpath : ¬ IsPathGraph G`, refuted on `pathGraph 3` by
  `counterexample_dgc_pathGraph_three`.
- `lemma_comp1` uses `IterContainedGe` (`y ≤ x`), refuted for `x ≤ y` by
  `counterexample_comp1_literal` on `(cpGraph 4, g1Graph)`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Degree Growth Constant (`prop:dgc`) and Comparison Tools -/

section DgcAndComparison

universe u v

variable {V : Type u} {W : Type v}

private lemma two_zpow_pos (m : ℤ) : (0 : ℚ) < (2 : ℚ) ^ m :=
  zpow_pos (by norm_num : (0 : ℚ) < 2) m

private lemma two_zpow_ne_zero : (2 : ℚ) ≠ 0 := by norm_num

/-- For any connected finite non-path graph `G` and any `k ≥ mdgpi G`,
`Δ(L^k(G)) = dgc(G) * 2^{k - 4} + 2` in `ℚ`. -/
theorem eq_dgc_mul_two_pow_add_two {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) {k : ℕ}
    (hk : mdgpi G ≤ k) :
    ((iterLineGraph G k).maxDegree : ℚ) = dgc G * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  have hbound : IsMDGPIndexBound G (mdgpi G) :=
    isMDGPIndexBound_mdgpi (exists_isMDGPIndexBound_of_not_isPathGraph hconn hnpath)
  have h1 : ((iterLineGraph G (mdgpi G + 1)).maxDegree : ℤ) =
      2 * ((iterLineGraph G (mdgpi G)).maxDegree : ℤ) - 2 := by
    have hstep := hbound (mdgpi G + 1) le_rfl
    rwa [show mdgpi G + 1 - 1 = mdgpi G by omega] at hstep
  have hk_formula := observation_mdgp_formula hbound hk
  have hq1 : ((iterLineGraph G (mdgpi G + 1)).maxDegree : ℚ) - 2 =
      2 * (((iterLineGraph G (mdgpi G)).maxDegree : ℚ) - 2) := by
    have : (((iterLineGraph G (mdgpi G + 1)).maxDegree : ℤ) : ℚ) =
        ((2 * ((iterLineGraph G (mdgpi G)).maxDegree : ℤ) - 2 : ℤ) : ℚ) := congrArg Int.cast h1
    push_cast at this; linarith
  have hqk : ((iterLineGraph G k).maxDegree : ℚ) =
      (((iterLineGraph G (mdgpi G)).maxDegree : ℚ) - 2) * (2 : ℚ) ^ (k - mdgpi G) + 2 := by
    have : (((iterLineGraph G k).maxDegree : ℤ) : ℚ) =
        (((((iterLineGraph G (mdgpi G)).maxDegree : ℤ) - 2) * (2 : ℤ) ^ (k - mdgpi G) + 2 : ℤ) :
          ℚ) := congrArg Int.cast hk_formula
    push_cast at this; exact this
  have hpow : (2 : ℚ) ^ (1 : ℤ) * (2 : ℚ) ^ (4 - ((mdgpi G + 1 : ℕ) : ℤ)) *
      (2 : ℚ) ^ ((k : ℤ) - 4) = (2 : ℚ) ^ ((k - mdgpi G : ℕ) : ℤ) := by
    rw [← zpow_add₀ two_zpow_ne_zero, ← zpow_add₀ two_zpow_ne_zero]
    congr 1; push_cast; omega
  have hpow' : (2 : ℚ) ^ (4 - ((mdgpi G + 1 : ℕ) : ℤ)) * (2 : ℚ) ^ ((k : ℤ) - 4) * 2 =
      (2 : ℚ) ^ (k - mdgpi G) := by
    calc (2 : ℚ) ^ (4 - ((mdgpi G + 1 : ℕ) : ℤ)) * (2 : ℚ) ^ ((k : ℤ) - 4) * 2
        = (2 : ℚ) ^ (1 : ℤ) * (2 : ℚ) ^ (4 - ((mdgpi G + 1 : ℕ) : ℤ)) *
            (2 : ℚ) ^ ((k : ℤ) - 4) := by simp only [zpow_one]; ring
      _ = (2 : ℚ) ^ ((k - mdgpi G : ℕ) : ℤ) := hpow
      _ = (2 : ℚ) ^ (k - mdgpi G) := zpow_natCast 2 (k - mdgpi G)
  have hexp_eq : (4 - ((mdgpi G + 1 : ℕ) : ℤ)) = 4 - ((mdgpi G + 1) : ℤ) := rfl
  rw [dgc_def, hqk, ← hpow', hq1]
  have hcast : ((mdgpi G + 1 : ℕ) : ℤ) = (mdgpi G : ℤ) + 1 := by push_cast; rfl
  rw [hcast]
  ring

/-- Uniqueness helper: if `(Δ(L^k(G)) : ℚ) = c * 2^{k-4} + 2` for all `k ≥ k₀`, then
`dgc G = c`. -/
theorem dgc_eq_of_eventually {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) {k₀ : ℕ} {c : ℚ}
    (hc : ∀ k ≥ k₀, ((iterLineGraph G k).maxDegree : ℚ) = c * (2 : ℚ) ^ ((k : ℤ) - 4) + 2) :
    dgc G = c := by
  let k := max k₀ (mdgpi G)
  have h1 := eq_dgc_mul_two_pow_add_two hconn hnpath (le_max_right k₀ (mdgpi G))
  have h2 := hc k (le_max_left k₀ (mdgpi G))
  have hpos : (2 : ℚ) ^ ((k : ℤ) - 4) ≠ 0 := (two_zpow_pos _).ne'
  have heq : dgc G * (2 : ℚ) ^ ((k : ℤ) - 4) = c * (2 : ℚ) ^ ((k : ℤ) - 4) := by linarith
  exact mul_right_cancel₀ hpos heq

/-- Lower-bound helper: if `c * 2^{k-4} + 2 ≤ (Δ(L^k(G)) : ℚ)` for all `k ≥ k₀`, then
`c ≤ dgc G`. -/
theorem dgc_ge_of_eventually_ge {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) {k₀ : ℕ} {c : ℚ}
    (hc : ∀ k ≥ k₀, c * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ)) :
    c ≤ dgc G := by
  let k := max k₀ (mdgpi G)
  have h1 := eq_dgc_mul_two_pow_add_two hconn hnpath (le_max_right k₀ (mdgpi G))
  have h2 := hc k (le_max_left k₀ (mdgpi G))
  have hle : c * (2 : ℚ) ^ ((k : ℤ) - 4) ≤ dgc G * (2 : ℚ) ^ ((k : ℤ) - 4) := by linarith
  exact le_of_mul_le_mul_right hle (two_zpow_pos _)

/-- **Proposition `prop:dgc`** (repaired with `hnpath : ¬ IsPathGraph G`): for every connected
finite non-path graph `G`, there exists a unique rational number `c'` such that
`Δ(L^k(G)) = c' * 2^{k-4} + 2` for all `k ≥ mdgpi G + 1`, and this unique constant is `dgc G`. -/
theorem proposition_dgc {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) :
    ∃! c' : ℚ, ∀ k ≥ mdgpi G + 1,
      ((iterLineGraph G k).maxDegree : ℚ) = c' * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  refine ⟨dgc G, fun k hk ↦ eq_dgc_mul_two_pow_add_two hconn hnpath (by omega), fun c' hc' ↦ ?_⟩
  exact (dgc_eq_of_eventually hconn hnpath hc').symm

/-- **Erratum counterexample for literal `prop:dgc` on paths**: `SimpleGraph.pathGraph 3` is a
connected finite graph, yet no rational `c'` satisfies `Δ(L^k(P_3)) = c' * 2^{k-4} + 2` for all
sufficiently large `k`. -/
theorem counterexample_dgc_pathGraph_three :
    (SimpleGraph.pathGraph 3).Connected ∧
      ¬ ∃ (K : ℕ) (c' : ℚ), ∀ k ≥ K,
        ((iterLineGraph (SimpleGraph.pathGraph 3) k).maxDegree : ℚ) =
          c' * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, ?_⟩
  rintro ⟨K, c', hc'⟩
  have hmax_zero : ∀ k ≥ 2, (iterLineGraph (SimpleGraph.pathGraph 3) k).maxDegree = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hiso2 : iterLineGraph (SimpleGraph.pathGraph 3) 2 ≃g SimpleGraph.pathGraph 1 :=
      (iterLineGraphSuccIso (SimpleGraph.pathGraph 3) 1).trans
        ((lineGraph_pathGraph_iso 2).lineGraph.trans (lineGraph_pathGraph_iso 1))
    have hiso_m : iterLineGraph (SimpleGraph.pathGraph 3) (2 + m) ≃g
        iterLineGraph (SimpleGraph.pathGraph 1) m :=
      (iterLineGraphAddIso (SimpleGraph.pathGraph 3) 2 m).trans (isoIterLineGraph hiso2 m)
    have hsub_one : ∀ t : ℕ, Subsingleton (iterVerts (SimpleGraph.pathGraph 1) t) := fun t ↦ by
      induction t with
      | zero => rw [iterVerts_zero]; infer_instance
      | succ t _ =>
        rw [iterVerts_succ]
        refine ⟨fun ⟨e₁, he₁⟩ _ ↦ ?_⟩
        induction e₁ using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he₁
          exact (he₁.ne (Subsingleton.elim a b)).elim
    have hsub : Subsingleton (iterVerts (SimpleGraph.pathGraph 3) (m + 2)) := by
      have : Subsingleton (iterVerts (SimpleGraph.pathGraph 1) m) := hsub_one m
      have hiso' : iterLineGraph (SimpleGraph.pathGraph 3) (m + 2) ≃g
          iterLineGraph (SimpleGraph.pathGraph 1) m := by
        rwa [show m + 2 = 2 + m by omega]
      exact hiso'.injective.subsingleton
    exact Nat.le_zero.mp (SimpleGraph.maxDegree_le_of_forall_degree_le _ 0 fun v ↦
      Nat.le_zero.mpr (SimpleGraph.degree_eq_zero_of_subsingleton v))
  have h1 := hc' (max K 2) (le_max_left K 2)
  have h2 := hc' (max K 2 + 1) (by omega)
  rw [hmax_zero (max K 2) (le_max_right K 2)] at h1
  rw [hmax_zero (max K 2 + 1) (by omega)] at h2
  have hsub : c' * (2 : ℚ) ^ (((max K 2 + 1 : ℕ) : ℤ) - 4) =
      2 * (c' * (2 : ℚ) ^ (((max K 2 : ℕ) : ℤ) - 4)) := by
    have hexp : (((max K 2 + 1 : ℕ) : ℤ) - 4) = (((max K 2 : ℕ) : ℤ) - 4) + 1 := by omega
    rw [hexp, zpow_add₀ two_zpow_ne_zero, zpow_one]; ring
  push_cast at h1 h2 hsub; linarith

/-- **Observation `obs:r1todgc`**: if `G₁ ≤_k G₂` (`MaxDegLeFrom G₁ G₂ k`) for connected
non-path graphs `G₁, G₂`, then `dgc G₁ ≤ dgc G₂`. -/
theorem observation_r1_to_dgc {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hc1 : G₁.Connected) (hnp1 : ¬ IsPathGraph G₁)
    (hc2 : G₂.Connected) (hnp2 : ¬ IsPathGraph G₂)
    {k : ℕ} (hle : MaxDegLeFrom G₁ G₂ k) : dgc G₁ ≤ dgc G₂ := by
  let r := max k (max (mdgpi G₁) (mdgpi G₂))
  have hr1 : ((iterLineGraph G₁ r).maxDegree : ℚ) = dgc G₁ * (2 : ℚ) ^ ((r : ℤ) - 4) + 2 :=
    eq_dgc_mul_two_pow_add_two hc1 hnp1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hr2 : ((iterLineGraph G₂ r).maxDegree : ℚ) = dgc G₂ * (2 : ℚ) ^ ((r : ℤ) - 4) + 2 :=
    eq_dgc_mul_two_pow_add_two hc2 hnp2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdeg : ((iterLineGraph G₁ r).maxDegree : ℚ) ≤ ((iterLineGraph G₂ r).maxDegree : ℚ) :=
    Nat.cast_le.mpr (hle r (le_max_left _ _))
  have hmul : dgc G₁ * (2 : ℚ) ^ ((r : ℤ) - 4) ≤ dgc G₂ * (2 : ℚ) ^ ((r : ℤ) - 4) := by linarith
  exact le_of_mul_le_mul_right hmul (two_zpow_pos _)

/-- Helper: every iterated line graph `iterLineGraph G x` (`x ≥ 1`) of a prolific graph contains a
triangle (`cycleGraph 3`). -/
private lemma has_triangle_iterLineGraph_of_isProlific {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hprof : IsProlific G) {x : ℕ} (hx : 1 ≤ x) :
    ∃ a b c : iterVerts G x, (iterLineGraph G x).Adj a b ∧ (iterLineGraph G x).Adj b c ∧
      (iterLineGraph G x).Adj c a := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction m with
  | zero =>
    have : Nonempty V := (isProlific_iff.mp hprof).1.nonempty
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hdeg3 : 3 ≤ G.degree v := hv ▸ (isProlific_iff.mp hprof).2.1
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
      (by rwa [SimpleGraph.card_neighborFinset_eq_degree] : 3 ≤ (G.neighborFinset v).card)
    obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hSeq⟩ := Finset.card_eq_three.mp hScard
    have hv1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hSsub (by simp [hSeq]))
    have hv2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hSsub (by simp [hSeq]))
    have hv3 : G.Adj v u₃ := (SimpleGraph.mem_neighborFinset G v u₃).mp (hSsub (by simp [hSeq]))
    have ne_edge : ∀ {y z : V} (hyz : y ≠ z) (hy : G.Adj v y) (hz : G.Adj v z),
        (⟨s(v, y), hy⟩ : G.edgeSet) ≠ ⟨s(v, z), hz⟩ := fun hyz _ hz h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyz h2
      · exact hz.ne h1
    have adj_edge : ∀ {y z : V} (hyz : y ≠ z) (hy : G.Adj v y) (hz : G.Adj v z),
        (iterLineGraph G 1).Adj ⟨s(v, y), hy⟩ ⟨s(v, z), hz⟩ := fun hyz hy hz ↦
      lineGraph_adj_iff_exists.mpr
        ⟨ne_edge hyz hy hz, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    exact ⟨⟨s(v, u₁), hv1⟩, ⟨s(v, u₂), hv2⟩, ⟨s(v, u₃), hv3⟩,
      adj_edge hu12 hv1 hv2, adj_edge hu23 hv2 hv3, adj_edge hu13.symm hv3 hv1⟩
  | succ m ih =>
    obtain ⟨a, b, c, hab, hbc, hca⟩ := ih (by omega)
    let H := iterLineGraph G (m + 1)
    have htri_ne : ∀ {x y z : iterVerts G (m + 1)} (hxy : H.Adj x y) (hyz : H.Adj y z)
        (hzx : H.Adj z x), (⟨s(x, y), hxy⟩ : H.edgeSet) ≠ ⟨s(y, z), hyz⟩ := fun hxy _ hzx h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy.ne h1
      · exact hzx.ne h1.symm
    have htri_adj : ∀ {x y z : iterVerts G (m + 1)} (hxy : H.Adj x y) (hyz : H.Adj y z)
        (hzx : H.Adj z x), (iterLineGraph G (m + 1 + 1)).Adj ⟨s(x, y), hxy⟩ ⟨s(y, z), hyz⟩ :=
      fun hxy hyz hzx ↦ lineGraph_adj_iff_exists.mpr
        ⟨htri_ne hxy hyz hzx, _, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    exact ⟨⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩,
      htri_adj hab hbc hca, htri_adj hbc hca hab, htri_adj hca hab hbc⟩

/-- Helper: if a connected graph `H` contains a triangle, then `H.maxDegree ≤ H.lineGraph.maxDegree`
(covering `K_{1,r}` since stars have no triangles!). -/
private lemma maxDegree_le_lineGraph_of_connected_of_triangle {H : SimpleGraph W} [Fintype W]
    [DecidableEq W] [DecidableRel H.Adj] (hconn : H.Connected) {a b c : W} (hab : H.Adj a b)
    (hbc : H.Adj b c) (hca : H.Adj c a) : H.maxDegree ≤ H.lineGraph.maxDegree := by
  have : Nonempty W := hconn.nonempty
  obtain ⟨v, _⟩ := H.exists_maximal_degree_vertex
  have hdeg_ge2 : ∀ x ∈ ({a, b, c} : Finset W), 2 ≤ H.degree x := fun x hx ↦ by
    have htri : ∀ {p q r : W}, H.Adj p q → H.Adj q r → H.Adj r p → 2 ≤ H.degree p :=
      fun {p q r} hpq hqr hrp ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hqr.ne]
        exact Finset.card_le_card fun z hz ↦ (Finset.mem_insert.mp hz).elim
          (fun h ↦ h ▸ (SimpleGraph.mem_neighborFinset H p q).mpr hpq)
          (fun h ↦ Finset.mem_singleton.mp h ▸ (SimpleGraph.mem_neighborFinset H p r).mpr hrp.symm)
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact htri hab hbc hca
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact htri hbc hca hab
      · rw [Finset.mem_singleton.mp hx'']; exact htri hca hab hbc
  have ha2 : 2 ≤ H.degree a := hdeg_ge2 a (by simp)
  have hb2 : 2 ≤ H.degree b := hdeg_ge2 b (by simp)
  have hc2 : 2 ≤ H.degree c := hdeg_ge2 c (by simp)
  by_cases hlt2 : H.maxDegree < 2
  · have := H.degree_le_maxDegree a; omega
  · by_contra hlt; push Not at hlt
    have hall1 : ∀ u, H.Adj v u → H.degree u = 1 := fun u hvu ↦ by
      have hd := H.lineGraph.degree_le_maxDegree ⟨s(v, u), hvu⟩
      rw [degree_lineGraph_edge hvu] at hd
      have h1 : 1 ≤ H.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr hvu.symm⟩
      omega
    have hneq_v : a ≠ v := fun heq ↦ by
      subst heq
      have hd := H.lineGraph.degree_le_maxDegree ⟨s(a, b), hab⟩
      rw [degree_lineGraph_edge hab] at hd; omega
    obtain ⟨p₀⟩ := hconn v a
    have hp : p₀.bypass.IsPath := p₀.bypass_isPath; generalize p₀.bypass = p at hp
    cases p with
    | nil => exact hneq_v rfl
    | @cons _ w _ hvw q =>
      have hdegw1 := hall1 w hvw
      obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegw1
      have hnbr_w : ∀ z, H.Adj w z → z = v :=
        fun z hwz ↦ (huniq z hwz).trans (huniq v hvw.symm).symm
      cases q with
      | nil => omega
      | @cons _ z' _ hwz' q' =>
        have hnotmem := ((Walk.cons_isPath_iff hvw (Walk.cons hwz' q')).mp hp).2
        rw [← hnbr_w z' hwz', Walk.support_cons] at hnotmem
        exact hnotmem (List.mem_cons_of_mem _ q'.start_mem_support)

/-- **Lemma `Comp1`** (repaired to `IterContainedGe G₁ G₂ x y`, i.e., `y ≤ x ∧ L^x(G₁) ⊑ L^y(G₂)`):
for prolific `G₁, G₂`, `IterContainedGe G₁ G₂ x y` implies `MaxDegLeFrom G₁ G₂ x`. -/
theorem lemma_comp1 {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hp1 : IsProlific G₁) (hp2 : IsProlific G₂) {x y : ℕ} (h : IterContainedGe G₁ G₂ x y) :
    MaxDegLeFrom G₁ G₂ x := by
  rw [iterContainedGe_def] at h; rcases h with ⟨hyx, hsub⟩
  rw [maxDegLeFrom_def]; intro r hr
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr
  have hsub_i : iterLineGraph G₁ (x + i) ⊑ iterLineGraph G₂ (y + i) :=
    (iterLineGraphAddIso G₁ x i).isContained.trans
      ((isContained_iterLineGraph hsub i).trans (iterLineGraphAddIso G₂ y i).symm.isContained)
  have hdeg_le : (iterLineGraph G₁ (x + i)).maxDegree ≤ (iterLineGraph G₂ (y + i)).maxDegree :=
    hsub_i.maxDegree_mono
  refine hdeg_le.trans ?_
  by_cases hyi : 1 ≤ y + i
  · exact maxDegree_iterLineGraph_mono_of_isProlific hp2 hyi (by omega)
  · obtain rfl : y = 0 := by omega
    obtain rfl : i = 0 := by omega
    by_cases hx0 : x = 0
    · subst hx0; exact le_rfl
    · have hx1 : 1 ≤ x := by omega
      obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀⟩ := has_triangle_iterLineGraph_of_isProlific hp1 hx1
      obtain ⟨f⟩ := hsub
      have htri : (iterLineGraph G₂ 0).maxDegree ≤
          ((iterLineGraph G₂ 0).lineGraph).maxDegree :=
        maxDegree_le_lineGraph_of_connected_of_triangle
          ((iterLineGraphZeroIso G₂).symm.connected_iff.mpr (isProlific_iff.mp hp2).1)
          (f.toHom.map_adj hab₀) (f.toHom.map_adj hbc₀) (f.toHom.map_adj hca₀)
      rw [← (iterLineGraphSuccIso G₂ 0).maxDegree_eq] at htri
      exact htri.trans (maxDegree_iterLineGraph_mono_of_isProlific hp2 (by omega) hx1)

/-- **Observation `obs:r2todgc`**: for prolific `G₁, G₂`, `IterContainedGe G₁ G₂ x y` implies
`dgc G₁ ≤ dgc G₂`. -/
theorem observation_r2_to_dgc {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hp1 : IsProlific G₁) (hp2 : IsProlific G₂) {x y : ℕ} (h : IterContainedGe G₁ G₂ x y) :
    dgc G₁ ≤ dgc G₂ :=
  observation_r1_to_dgc (isProlific_iff.mp hp1).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hp1).2.1)
    (isProlific_iff.mp hp2).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hp2).2.1)
    (lemma_comp1 hp1 hp2 h)

end DgcAndComparison

/-! ### 2. Long Δ-Path Lemma (`LongDeltaPath`) -/

section LongDeltaPathSection

universe u v

variable {V : Type u} {W : Type v}

/-- The number of edges in `H` connecting a `Δ`-vertex to a `(Δ - 1)`-vertex. -/
@[expose] noncomputable def deltaToPredEdgeCount (H : SimpleGraph W) [Fintype W]
    [DecidableRel H.Adj] : ℕ :=
  Nat.card {e : H.edgeSet //
    ∃ u v : W, (e : Sym2 W) = s(u, v) ∧ IsDeltaVertex H u ∧ IsDeltaPredVertex H v}

/-- Definitional expansion of `deltaToPredEdgeCount`. -/
theorem deltaToPredEdgeCount_def (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] :
    deltaToPredEdgeCount H =
      Nat.card {e : H.edgeSet //
        ∃ u v : W, (e : Sym2 W) = s(u, v) ∧ IsDeltaVertex H u ∧ IsDeltaPredVertex H v} := rfl

private lemma adj_of_edge_val_eq {H : SimpleGraph W} {e : H.edgeSet} {u v : W}
    (h : (e : Sym2 W) = s(u, v)) : H.Adj u v := by
  have hm := e.2
  rwa [h, SimpleGraph.mem_edgeSet] at hm

private lemma one_le_deg_of_adj {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    {u v : W} (huv : H.Adj u v) : 1 ≤ H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩

/-- Helper: in any graph `H` where the `Δ`-vertices induce `pathGraph l` (`l ≥ 1`) and
`3 ≤ deltaToPredEdgeCount H`, we automatically have `3 ≤ H.maxDegree`. -/
private lemma three_le_maxDegree_of_longDeltaPath {H : SimpleGraph W} [Fintype W]
    [DecidableRel H.Adj] {l : ℕ} (hl : 1 ≤ l)
    (hpath : Nonempty (H.induce {v | IsDeltaVertex H v} ≃g SimpleGraph.pathGraph l))
    (hedges : 3 ≤ deltaToPredEdgeCount H) : 3 ≤ H.maxDegree := by
  classical
  by_contra hlt3
  obtain ⟨iso⟩ := hpath
  let DPE := {e : H.edgeSet //
    ∃ u v : W, (e : Sym2 W) = s(u, v) ∧ IsDeltaVertex H u ∧ IsDeltaPredVertex H v}
  have hpos_card : 0 < Nat.card DPE := by rw [← deltaToPredEdgeCount_def]; omega
  obtain ⟨⟨e₀, u₀, v₀, he₀, hu₀, hv₀⟩⟩ := Nat.card_pos_iff.mp hpos_card |>.1
  have h1 : 1 ≤ H.maxDegree := by
    have := one_le_deg_of_adj (adj_of_edge_val_eq he₀); rw [isDeltaVertex_def] at hu₀; omega
  have hmax2 : H.maxDegree = 2 := by
    by_contra hne
    have hΔ1 : H.maxDegree = 1 := by omega
    have := one_le_deg_of_adj (adj_of_edge_val_eq he₀).symm
    have : H.degree v₀ + 1 = H.maxDegree := hv₀
    omega
  have hu_uniq : ∀ e : DPE, H.degree e.2.choose = 2 ∧ H.degree e.2.choose_spec.choose = 1 :=
    fun e ↦ by
      have hu := e.2.choose_spec.choose_spec.2.1; have hv := e.2.choose_spec.choose_spec.2.2
      exact ⟨by rw [isDeltaVertex_def] at hu; omega, by rw [isDeltaPredVertex_def] at hv; omega⟩
  have hle2 : Nat.card DPE ≤ 2 := by
    rcases Nat.eq_or_lt_of_le hl with rfl | hl2
    · let ustar := (iso.symm ⟨0, by omega⟩).1
      have hustar : ∀ e : DPE, e.2.choose = ustar := fun e ↦ by
        have hfin : iso ⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by have := (iso ⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩).2; omega)
        have hsub : (⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩ :
            {v | IsDeltaVertex H v}) = iso.symm ⟨0, by omega⟩ := by
          rw [← hfin, iso.symm_apply_apply]
        exact congrArg Subtype.val hsub
      let toNbr : DPE → H.neighborSet ustar := fun e ↦
        ⟨e.2.choose_spec.choose,
          hustar e ▸ adj_of_edge_val_eq e.2.choose_spec.choose_spec.1⟩
      have hinj : Function.Injective toNbr := fun e₁ e₂ h ↦ Subtype.ext <| Subtype.ext <| by
        have hv : e₁.2.choose_spec.choose = e₂.2.choose_spec.choose := congrArg Subtype.val h
        exact e₁.2.choose_spec.choose_spec.1.trans
          ((congrArg₂ Sym2.mk (hustar e₁) hv).trans
            ((congrArg₂ Sym2.mk (hustar e₂).symm rfl).trans
              e₂.2.choose_spec.choose_spec.1.symm))
      calc Nat.card DPE ≤ Nat.card (H.neighborSet ustar) :=
            Nat.card_le_card_of_injective toNbr hinj
        _ = H.degree ustar := by
            rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
        _ = 2 := by rw [show H.degree ustar = H.maxDegree from (iso.symm ⟨0, by omega⟩).2, hmax2]
    · have hiso_end : ∀ e : DPE,
          (iso ⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩).1 = 0 ∨
          (iso ⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩).1 = l - 1 := fun e ↦ by
        let i := iso ⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩
        by_contra hnot; push Not at hnot
        have hi_lt : i.1 < l := i.2
        let w1 := (iso.symm ⟨i.1 - 1, by omega⟩).1
        let w2 := (iso.symm ⟨i.1 + 1, by omega⟩).1
        let v := e.2.choose_spec.choose
        have hadj1 : H.Adj e.2.choose w1 := by
          have : (H.induce {v | IsDeltaVertex H v}).Adj
              (iso.symm i) (iso.symm ⟨i.1 - 1, by omega⟩) :=
            iso.symm.map_rel_iff.mpr (by simp [SimpleGraph.pathGraph_adj]; omega)
          simpa [i] using this
        have hadj2 : H.Adj e.2.choose w2 := by
          have : (H.induce {v | IsDeltaVertex H v}).Adj
              (iso.symm i) (iso.symm ⟨i.1 + 1, by omega⟩) :=
            iso.symm.map_rel_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
          simpa [i] using this
        have hadjv : H.Adj e.2.choose v := adj_of_edge_val_eq e.2.choose_spec.choose_spec.1
        have hw12 : w1 ≠ w2 := fun h ↦ by
          have := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext h)); dsimp at this; omega
        have hw1v : w1 ≠ v := fun h ↦ by
          have hdw : IsDeltaVertex H w1 := (iso.symm ⟨i.1 - 1, by omega⟩).2
          have hdv : H.degree v = 1 := (hu_uniq e).2
          rw [isDeltaVertex_def] at hdw; rw [← h] at hdv; omega
        have hw2v : w2 ≠ v := fun h ↦ by
          have hdw : IsDeltaVertex H w2 := (iso.symm ⟨i.1 + 1, by omega⟩).2
          have hdv : H.degree v = 1 := (hu_uniq e).2
          rw [isDeltaVertex_def] at hdw; rw [← h] at hdv; omega
        have hsub : ({w1, w2, v} : Finset W) ⊆ H.neighborFinset e.2.choose := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset H _ _).mpr ‹_›
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hw12, hw1v]),
          Finset.card_insert_of_notMem (by simp [hw2v]), Finset.card_singleton,
          SimpleGraph.card_neighborFinset_eq_degree, (hu_uniq e).1] at hcard; omega
      let toBool : DPE → Bool := fun e ↦
        decide ((iso ⟨e.2.choose, e.2.choose_spec.choose_spec.2.1⟩).1 = 0)
      have hinj : Function.Injective toBool := fun e₁ e₂ h ↦ by
        have h1val := hiso_end e₁; have h2val := hiso_end e₂
        have hid : iso ⟨e₁.2.choose, e₁.2.choose_spec.choose_spec.2.1⟩ =
            iso ⟨e₂.2.choose, e₂.2.choose_spec.choose_spec.2.1⟩ := by
          rcases h1val with h1 | h1 <;> rcases h2val with h2 | h2
          · exact Fin.ext (h1.trans h2.symm)
          · exfalso; simp [toBool, h1, h2, show l - 1 ≠ 0 by omega] at h
          · exfalso; simp [toBool, h1, h2, show l - 1 ≠ 0 by omega] at h
          · exact Fin.ext (h1.trans h2.symm)
        have hu_eq : e₁.2.choose = e₂.2.choose := congrArg Subtype.val (iso.injective hid)
        let u := e₁.2.choose
        let iu := iso ⟨u, e₁.2.choose_spec.choose_spec.2.1⟩
        have hiu_end : iu.1 = 0 ∨ iu.1 = l - 1 := h1val
        let idx : Fin l := ⟨if iu.1 = 0 then 1 else l - 2, by split_ifs <;> omega⟩
        let w : W := (iso.symm idx).1
        have hw_adj : H.Adj u w := by
          have : (H.induce {v | IsDeltaVertex H v}).Adj (iso.symm iu) (iso.symm idx) :=
            iso.symm.map_rel_iff.mpr (by
              simp only [SimpleGraph.pathGraph_adj, idx]
              rcases hiu_end with h1 | h1
              · simp [h1]
              · simp [h1, show l - 1 ≠ 0 by omega]; omega)
          simpa [iu, u] using this
        have hv1_adj : H.Adj u e₁.2.choose_spec.choose :=
          adj_of_edge_val_eq e₁.2.choose_spec.choose_spec.1
        have hv2_adj : H.Adj u e₂.2.choose_spec.choose := by
          rw [show u = e₂.2.choose from hu_eq]
          exact adj_of_edge_val_eq e₂.2.choose_spec.choose_spec.1
        have hne1 : w ≠ e₁.2.choose_spec.choose := fun heq ↦ by
          have hdw : IsDeltaVertex H w := (iso.symm idx).2
          have hdv := (hu_uniq e₁).2; rw [isDeltaVertex_def] at hdw; rw [← heq] at hdv; omega
        have hne2 : w ≠ e₂.2.choose_spec.choose := fun heq ↦ by
          have hdw : IsDeltaVertex H w := (iso.symm idx).2
          have hdv := (hu_uniq e₂).2; rw [isDeltaVertex_def] at hdw; rw [← heq] at hdv; omega
        have hv_eq : e₁.2.choose_spec.choose = e₂.2.choose_spec.choose := by
          by_contra hvne
          have hsub : ({w, e₁.2.choose_spec.choose, e₂.2.choose_spec.choose} : Finset W) ⊆
              H.neighborFinset u := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset H _ _).mpr ‹_›
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hvne]), Finset.card_singleton,
            SimpleGraph.card_neighborFinset_eq_degree, (hu_uniq e₁).1] at hcard; omega
        exact Subtype.ext <| Subtype.ext <|
          e₁.2.choose_spec.choose_spec.1.trans
            ((congrArg₂ Sym2.mk hu_eq hv_eq).trans e₂.2.choose_spec.choose_spec.1.symm)
      calc Nat.card DPE ≤ Nat.card Bool := Nat.card_le_card_of_injective toBool hinj
        _ = 2 := by simp
  rw [← deltaToPredEdgeCount_def] at hle2; omega

/-- Inductive step for `LongDeltaPath` (`l ≥ 2`): if `H` has `3 ≤ H.maxDegree`, its `Δ`-vertices
induce `pathGraph l`, and `3 ≤ deltaToPredEdgeCount H`, then in `H.lineGraph`,
`Δ(L(H)) = 2 * Δ(H) - 2`, the `Δ`-vertices induce `pathGraph (l - 1)`, and
`3 ≤ deltaToPredEdgeCount H.lineGraph`. -/
private lemma longDeltaPath_step {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hmax3 : 3 ≤ H.maxDegree) {l : ℕ} (hl2 : 2 ≤ l)
    (hpath : Nonempty (H.induce {v | IsDeltaVertex H v} ≃g SimpleGraph.pathGraph l))
    (hedges : 3 ≤ deltaToPredEdgeCount H) :
    H.lineGraph.maxDegree = 2 * H.maxDegree - 2 ∧
      Nonempty (H.lineGraph.induce {e | IsDeltaVertex H.lineGraph e} ≃g
        SimpleGraph.pathGraph (l - 1)) ∧
      3 ≤ deltaToPredEdgeCount H.lineGraph := by
  classical
  obtain ⟨iso⟩ := hpath
  let φ : Fin l → {v : W // IsDeltaVertex H v} := fun i ↦ iso.symm i
  have hφ_adj : ∀ i j : Fin l, H.Adj (φ i).1 (φ j).1 ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
    fun i j ↦ by
      have h := iso.symm.map_rel_iff (a := i) (b := j)
      simpa [SimpleGraph.pathGraph_adj, φ] using h
  have h01 : H.Adj (φ ⟨0, by omega⟩).1 (φ ⟨1, by omega⟩).1 := (hφ_adj _ _).mpr (.inl rfl)
  have hmax_eq : H.lineGraph.maxDegree = 2 * H.maxDegree - 2 := by
    have hmd := satisfiesMDGP_of_adj_delta (by omega) h01 (φ ⟨0, by omega⟩).2 (φ ⟨1, by omega⟩).2
    rw [satisfiesMDGP_def] at hmd; omega
  have hdelta_iff : ∀ e : H.edgeSet, IsDeltaVertex H.lineGraph e ↔
      ∃ i : Fin (l - 1), e = ⟨s((φ ⟨i.1, by omega⟩).1, (φ ⟨i.1 + 1, by omega⟩).1),
        (hφ_adj _ _).mpr (.inl rfl)⟩ := by
    intro ⟨f, hf⟩
    induction f using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
      rw [isDeltaVertex_def, hmax_eq]
      constructor
      · intro hdeg
        obtain ⟨ha, hb⟩ := eq_maxDegree_of_lineGraph_degree_eq (by omega) hab hdeg
        let ia := iso ⟨a, ha⟩
        let ib := iso ⟨b, hb⟩
        have hadj_ab : (SimpleGraph.pathGraph l).Adj ia ib := iso.map_rel_iff.mpr hab
        rw [SimpleGraph.pathGraph_adj] at hadj_ab
        rcases hadj_ab with h1 | h1
        · refine ⟨⟨ia.1, by omega⟩, Subtype.ext ?_⟩
          change s(a, b) = s((φ ⟨ia.1, by omega⟩).1, (φ ⟨ia.1 + 1, by omega⟩).1)
          have ha_eq : (φ ⟨ia.1, by omega⟩).1 = a := by simp [φ, ia]
          have hb_eq : (φ ⟨ia.1 + 1, by omega⟩).1 = b := by
            have : (⟨ia.1 + 1, by omega⟩ : Fin l) = ib := Fin.ext h1
            simp [φ, this, ib]
          rw [ha_eq, hb_eq]
        · refine ⟨⟨ib.1, by omega⟩, Subtype.ext ?_⟩
          change s(a, b) = s((φ ⟨ib.1, by omega⟩).1, (φ ⟨ib.1 + 1, by omega⟩).1)
          have hb_eq : (φ ⟨ib.1, by omega⟩).1 = b := by simp [φ, ib]
          have ha_eq : (φ ⟨ib.1 + 1, by omega⟩).1 = a := by
            have : (⟨ib.1 + 1, by omega⟩ : Fin l) = ia := Fin.ext h1
            simp [φ, this, ia]
          rw [hb_eq, ha_eq, Sym2.eq_swap]
      · rintro ⟨i, heq⟩
        have heq' : s(a, b) = s((φ ⟨i.1, by omega⟩).1, (φ ⟨i.1 + 1, by omega⟩).1) :=
          congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [degree_lineGraph_edge hab, (φ ⟨i.1, by omega⟩).2, (φ ⟨i.1 + 1, by omega⟩).2]
          omega
        · rw [degree_lineGraph_edge hab, (φ ⟨i.1 + 1, by omega⟩).2, (φ ⟨i.1, by omega⟩).2]
          omega
  let toE : Fin (l - 1) → {e : H.edgeSet // IsDeltaVertex H.lineGraph e} := fun i ↦
    ⟨⟨s((φ ⟨i.1, by omega⟩).1, (φ ⟨i.1 + 1, by omega⟩).1), (hφ_adj _ _).mpr (.inl rfl)⟩,
      (hdelta_iff _).mpr ⟨i, rfl⟩⟩
  have htoE_inj : Function.Injective toE := fun i j hij ↦ by
    have hv := congrArg (fun x ↦ (x.1 : Sym2 W)) hij
    rcases Sym2.eq_iff.mp hv with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have ha' := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext ha))
      exact Fin.ext ha'
    · have ha' := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext ha))
      have hb' := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext hb))
      dsimp at ha' hb'; exfalso; omega
  have htoE_surj : Function.Surjective toE := fun ⟨e, he⟩ ↦ by
    obtain ⟨i, hi⟩ := (hdelta_iff e).mp he
    exact ⟨i, Subtype.ext hi.symm⟩
  let isoL : SimpleGraph.pathGraph (l - 1) ≃g
      H.lineGraph.induce {e | IsDeltaVertex H.lineGraph e} :=
    ⟨Equiv.ofBijective toE ⟨htoE_inj, htoE_surj⟩, fun {i j} ↦ by
      change H.lineGraph.Adj (toE i).1 (toE j).1 ↔ (SimpleGraph.pathGraph (l - 1)).Adj i j
      rw [SimpleGraph.pathGraph_adj, SimpleGraph.lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨hne, w, hw1, hw2⟩
        simp only [toE, Sym2.mem_iff] at hw1 hw2
        rcases hw1 with hwa | hwb <;> rcases hw2 with hwc | hwd
        · have heq := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext (hwa.symm.trans hwc)))
          dsimp at heq; exact absurd (Fin.ext heq) fun h ↦ hne (congrArg (fun k ↦ (toE k).1) h)
        · have heq := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext (hwa.symm.trans hwd)))
          dsimp at heq; exact .inr heq.symm
        · have heq := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext (hwb.symm.trans hwc)))
          dsimp at heq; exact .inl heq
        · have heq := Fin.val_eq_of_eq (iso.symm.injective (Subtype.ext (hwb.symm.trans hwd)))
          dsimp at heq
          exact absurd (Fin.ext (by omega)) fun h ↦ hne (congrArg (fun k ↦ (toE k).1) h)
      · intro hij
        have hne : i ≠ j := by intro h; subst h; omega
        refine ⟨fun h ↦ hne (htoE_inj (Subtype.ext h)), ?_⟩
        rcases hij with h1 | h1
        · refine ⟨(φ ⟨j.1, by omega⟩).1, ?_, Sym2.mem_mk_left _ _⟩
          have : (⟨i.1 + 1, by omega⟩ : Fin l) = ⟨j.1, by omega⟩ := Fin.ext h1
          change (φ ⟨j.1, by omega⟩).1 ∈ s((φ ⟨i.1, by omega⟩).1, (φ ⟨i.1 + 1, by omega⟩).1)
          rw [this]; exact Sym2.mem_mk_right _ _
        · refine ⟨(φ ⟨i.1, by omega⟩).1, Sym2.mem_mk_left _ _, ?_⟩
          have : (⟨j.1 + 1, by omega⟩ : Fin l) = ⟨i.1, by omega⟩ := Fin.ext h1
          change (φ ⟨i.1, by omega⟩).1 ∈ s((φ ⟨j.1, by omega⟩).1, (φ ⟨j.1 + 1, by omega⟩).1)
          rw [this]; exact Sym2.mem_mk_right _ _⟩
  refine ⟨hmax_eq, ⟨isoL.symm⟩, ?_⟩
  let DPE_H := {e : H.edgeSet //
    ∃ u v : W, (e : Sym2 W) = s(u, v) ∧ IsDeltaVertex H u ∧ IsDeltaPredVertex H v}
  let DPE_L := {e : H.lineGraph.edgeSet //
    ∃ a b : H.edgeSet, (e : Sym2 H.edgeSet) = s(a, b) ∧
      IsDeltaVertex H.lineGraph a ∧ IsDeltaPredVertex H.lineGraph b}
  let getDelta : DPE_H → H.edgeSet := fun e ↦
    let u := e.2.choose
    let hu : IsDeltaVertex H u := e.2.choose_spec.choose_spec.2.1
    let iu := iso ⟨u, hu⟩
    let u' : W := if hi0 : iu.1 + 1 < l then (φ ⟨iu.1 + 1, hi0⟩).1 else (φ ⟨iu.1 - 1, by omega⟩).1
    have huu' : H.Adj u u' := by
      dsimp [u']; split_ifs with hi0
      · simpa [φ, iu] using (hφ_adj iu ⟨iu.1 + 1, hi0⟩).mpr (.inl rfl)
      · simpa [φ, iu] using
          ((hφ_adj ⟨iu.1 - 1, by omega⟩ iu).mpr (.inl (by dsimp [iu]; omega))).symm
    ⟨s(u, u'), huu'⟩
  have hgetDelta_deg : ∀ e : DPE_H, IsDeltaVertex H.lineGraph (getDelta e) := fun e ↦ by
    let u := e.2.choose; have hu : IsDeltaVertex H u := e.2.choose_spec.choose_spec.2.1
    let iu := iso ⟨u, hu⟩
    have hu' : IsDeltaVertex H (if hi0 : iu.1 + 1 < l then
        (φ ⟨iu.1 + 1, hi0⟩).1 else (φ ⟨iu.1 - 1, by omega⟩).1) := by
      split_ifs with hi0
      · exact (φ ⟨iu.1 + 1, hi0⟩).2
      · exact (φ ⟨iu.1 - 1, by omega⟩).2
    rw [isDeltaVertex_def]; dsimp [getDelta]; rw [degree_lineGraph_edge]
    have hdu : H.degree u = H.maxDegree := hu; have hdu' : H.degree _ = H.maxDegree := hu'
    rw [hdu, hdu', hmax_eq]; omega
  have he_pred : ∀ e : DPE_H, IsDeltaPredVertex H.lineGraph e.1 := fun e ↦ by
    let u := e.2.choose; let v := e.2.choose_spec.choose
    let hs := e.2.choose_spec.choose_spec; have huv : H.Adj u v := adj_of_edge_val_eq hs.1
    rw [isDeltaPredVertex_def, show e.1 = ⟨s(u, v), huv⟩ from Subtype.ext hs.1,
      degree_lineGraph_edge huv, hmax_eq]
    have hdu : H.degree u = H.maxDegree := hs.2.1; have hdv : H.degree v + 1 = H.maxDegree := hs.2.2
    omega
  let lift : DPE_H → DPE_L := fun e ↦
    let u := e.2.choose
    let v := e.2.choose_spec.choose
    have hs : (e.1 : Sym2 W) = s(u, v) := e.2.choose_spec.choose_spec.1
    have hne : getDelta e ≠ e.1 := fun heq ↦ by
      have h1 : H.lineGraph.degree (getDelta e) = H.lineGraph.maxDegree := hgetDelta_deg e
      have h2 : H.lineGraph.degree e.1 + 1 = H.lineGraph.maxDegree := he_pred e
      rw [heq] at h1; omega
    have hadj_L : H.lineGraph.Adj (getDelta e) e.1 :=
      lineGraph_adj_iff_exists.mpr ⟨hne, u, Sym2.mem_mk_left _ _, hs ▸ Sym2.mem_mk_left u v⟩
    ⟨⟨s(getDelta e, e.1), hadj_L⟩, ⟨getDelta e, e.1, rfl, hgetDelta_deg e, he_pred e⟩⟩
  have h_inj : Function.Injective lift := fun e₁ e₂ heq ↦ by
    have hsym : s(getDelta e₁, e₁.1) = s(getDelta e₂, e₂.1) :=
      congrArg (fun x : DPE_L ↦ (x.1 : Sym2 H.edgeSet)) heq
    rcases Sym2.eq_iff.mp hsym with ⟨_, horig⟩ | ⟨hd1, _⟩
    · exact Subtype.ext horig
    · exfalso
      have h1 : H.lineGraph.degree (getDelta e₁) = H.lineGraph.maxDegree := hgetDelta_deg e₁
      have h2 : H.lineGraph.degree e₂.1 + 1 = H.lineGraph.maxDegree := he_pred e₂
      rw [hd1] at h1; omega
  rw [deltaToPredEdgeCount_def] at hedges ⊢
  exact hedges.trans (Nat.card_le_card_of_injective lift h_inj)

/-- **Lemma `LongDeltaPath`**: if `G` is a finite graph whose `Δ`-vertices induce a path of
`l ≥ 1` vertices and `3 ≤ deltaToPredEdgeCount G`, then:
- for all `0 ≤ k ≤ l - 1`, `Δ(L^k(G)) = (Δ(G) - 2) * 2^k + 2`, the `Δ`-vertices of `L^k(G)`
  induce `pathGraph (l - k)`, and `3 ≤ deltaToPredEdgeCount (iterLineGraph G k)`;
- `HasDeltaTriangle (iterLineGraph G l)` and
  `(iterLineGraph G l).maxDegree = (G.maxDegree - 2) * 2 ^ l + 1` (with `3 ≤ G.maxDegree`). -/
theorem lemma_long_delta_path {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {l : ℕ} (hl : 1 ≤ l)
    (hpath : Nonempty (G.induce {v | IsDeltaVertex G v} ≃g SimpleGraph.pathGraph l))
    (hedges : 3 ≤ deltaToPredEdgeCount G) :
    3 ≤ G.maxDegree ∧
      (∀ k ≤ l - 1,
        (iterLineGraph G k).maxDegree = (G.maxDegree - 2) * 2 ^ k + 2 ∧
        Nonempty ((iterLineGraph G k).induce {v | IsDeltaVertex (iterLineGraph G k) v} ≃g
          SimpleGraph.pathGraph (l - k)) ∧
        3 ≤ deltaToPredEdgeCount (iterLineGraph G k)) ∧
      HasDeltaTriangle (iterLineGraph G l) ∧
      (iterLineGraph G l).maxDegree = (G.maxDegree - 2) * 2 ^ l + 1 := by
  classical
  have hmax3 : 3 ≤ G.maxDegree := three_le_maxDegree_of_longDeltaPath hl hpath hedges
  have hclaim : ∀ k ≤ l - 1,
      (iterLineGraph G k).maxDegree = (G.maxDegree - 2) * 2 ^ k + 2 ∧
      Nonempty ((iterLineGraph G k).induce {v | IsDeltaVertex (iterLineGraph G k) v} ≃g
        SimpleGraph.pathGraph (l - k)) ∧
      3 ≤ deltaToPredEdgeCount (iterLineGraph G k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_, hedges⟩
      · rw [(iterLineGraphZeroIso G).maxDegree_eq, pow_zero, mul_one]; omega
      · simp only [Nat.sub_zero]; exact hpath
    | succ k ih =>
      obtain ⟨hmaxk, hpathk, hedgesk⟩ := ih (by omega)
      have hmax3k : 3 ≤ (iterLineGraph G k).maxDegree := by
        rw [hmaxk]
        have := Nat.mul_pos (by omega : 1 ≤ G.maxDegree - 2) (Nat.one_le_pow k 2 (by omega))
        omega
      obtain ⟨hstep_max, ⟨hstep_path⟩, hstep_edges⟩ :=
        longDeltaPath_step hmax3k (by omega : 2 ≤ l - k) hpathk hedgesk
      let isoS := iterLineGraphSuccIso G k
      refine ⟨?_, ⟨?_⟩, ?_⟩
      · rw [isoS.maxDegree_eq, hstep_max, hmaxk, pow_succ]
        have := Nat.mul_pos (by omega : 1 ≤ G.maxDegree - 2) (Nat.one_le_pow k 2 (by omega))
        have hmul : (G.maxDegree - 2) * (2 ^ k * 2) = 2 * ((G.maxDegree - 2) * 2 ^ k) := by ring
        rw [hmul]; omega
      · have hbij : Set.BijOn isoS {v | IsDeltaVertex (iterLineGraph G (k + 1)) v}
            {e | IsDeltaVertex (iterLineGraph G k).lineGraph e} :=
          ⟨fun v hv ↦ (iso_isDeltaVertex_iff isoS v).mp hv, isoS.injective.injOn,
            fun e he ↦ ⟨isoS.symm e, (iso_isDeltaVertex_iff isoS _).mpr (by simpa using he),
              isoS.apply_symm_apply e⟩⟩
        let eCast : Fin (l - k - 1) ≃ Fin (l - (k + 1)) :=
          ⟨fun i ↦ ⟨i.1, by omega⟩, fun j ↦ ⟨j.1, by omega⟩,
            fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
        exact (isoS.induce hbij).trans (hstep_path.trans
          ⟨eCast, fun {a b} ↦ by simp only [SimpleGraph.pathGraph_adj, eCast]; rfl⟩)
      · let DPE_succ := {e : (iterLineGraph G (k + 1)).edgeSet //
          ∃ u v, (e : Sym2 (iterVerts G (k + 1))) = s(u, v) ∧
            IsDeltaVertex (iterLineGraph G (k + 1)) u ∧
            IsDeltaPredVertex (iterLineGraph G (k + 1)) v}
        let DPE_line := {e : (iterLineGraph G k).lineGraph.edgeSet //
          ∃ u v, (e : Sym2 (iterLineGraph G k).edgeSet) = s(u, v) ∧
            IsDeltaVertex (iterLineGraph G k).lineGraph u ∧
            IsDeltaPredVertex (iterLineGraph G k).lineGraph v}
        let mapBack : DPE_line → DPE_succ := fun e ↦
          let f := e.1.1; let u := e.2.choose; let v := e.2.choose_spec.choose
          let hs := e.2.choose_spec.choose_spec
          ⟨⟨f.map isoS.symm, (isoS.symm.map_mem_edgeSet_iff (e := f)).mpr e.1.2⟩,
            ⟨isoS.symm u, isoS.symm v, by
              change Sym2.map (⇑isoS.symm) f = s(isoS.symm u, isoS.symm v)
              dsimp only [f]; rw [hs.1]; rfl,
              (iso_isDeltaVertex_iff isoS.symm u).mp hs.2.1,
              (iso_isDeltaPredVertex_iff isoS.symm v).mp hs.2.2⟩⟩
        have hinj : Function.Injective mapBack := fun e₁ e₂ h ↦ Subtype.ext <| Subtype.ext <|
          (Sym2.map.injective isoS.symm.injective)
            (congrArg (fun x ↦ (x.1 : Sym2 (iterVerts G (k + 1)))) h)
        rw [deltaToPredEdgeCount_def] at hstep_edges ⊢
        exact hstep_edges.trans (Nat.card_le_card_of_injective mapBack hinj)
  obtain ⟨hmax_pred, ⟨iso_pred⟩, hedges_pred⟩ := hclaim (l - 1) le_rfl
  let H := iterLineGraph G (l - 1)
  have hH_3 : 3 ≤ H.maxDegree := by
    rw [hmax_pred]
    have := Nat.mul_pos (by omega : 1 ≤ G.maxDegree - 2) (Nat.one_le_pow (l - 1) 2 (by omega))
    omega
  let u₀ : iterVerts G (l - 1) := (iso_pred.symm ⟨0, by omega⟩).1
  have hu₀_delta : IsDeltaVertex H u₀ := (iso_pred.symm ⟨0, by omega⟩).2
  have hu_uniq : ∀ x : iterVerts G (l - 1), IsDeltaVertex H x → x = u₀ := fun x hx ↦ by
    have hfin : iso_pred ⟨x, hx⟩ = ⟨0, by omega⟩ := Fin.ext (by
      have := (iso_pred ⟨x, hx⟩).2; omega)
    have : (⟨x, hx⟩ : {v | IsDeltaVertex H v}) = iso_pred.symm ⟨0, by omega⟩ := by
      rw [← hfin, iso_pred.symm_apply_apply]
    exact congrArg Subtype.val this
  let DPE_H := {e : H.edgeSet //
    ∃ u v : iterVerts G (l - 1),
      (e : Sym2 (iterVerts G (l - 1))) = s(u, v) ∧ IsDeltaVertex H u ∧ IsDeltaPredVertex H v}
  have hcard_univ : 3 ≤ (Finset.univ : Finset DPE_H).card := by
    simpa [Nat.card_eq_fintype_card, deltaToPredEdgeCount_def] using hedges_pred
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard_univ
  obtain ⟨e₁, e₂, e₃, he12, he13, he23, _⟩ := Finset.card_eq_three.mp hScard
  have getV : ∀ e : DPE_H, ∃ v : iterVerts G (l - 1), H.Adj u₀ v ∧ IsDeltaPredVertex H v ∧
      (e.1 : Sym2 (iterVerts G (l - 1))) = s(u₀, v) := fun e ↦ by
    obtain ⟨u, v, heq, hu, hv⟩ := e.2
    obtain rfl : u = u₀ := hu_uniq u hu
    exact ⟨v, adj_of_edge_val_eq heq, hv, heq⟩
  obtain ⟨v₁, hv1_adj, hv1_pred, he1_eq⟩ := getV e₁
  obtain ⟨v₂, hv2_adj, hv2_pred, he2_eq⟩ := getV e₂
  obtain ⟨v₃, hv3_adj, hv3_pred, he3_eq⟩ := getV e₃
  have h12 : e₁.1 ≠ e₂.1 := fun h ↦ he12 (Subtype.ext h)
  have h13 : e₁.1 ≠ e₃.1 := fun h ↦ he13 (Subtype.ext h)
  have h23 : e₂.1 ≠ e₃.1 := fun h ↦ he23 (Subtype.ext h)
  have hadj_12 : H.lineGraph.Adj e₁.1 e₂.1 := lineGraph_adj_iff_exists.mpr ⟨h12, u₀,
    he1_eq ▸ Sym2.mem_mk_left _ _, he2_eq ▸ Sym2.mem_mk_left _ _⟩
  have hadj_23 : H.lineGraph.Adj e₂.1 e₃.1 := lineGraph_adj_iff_exists.mpr ⟨h23, u₀,
    he2_eq ▸ Sym2.mem_mk_left _ _, he3_eq ▸ Sym2.mem_mk_left _ _⟩
  have hadj_31 : H.lineGraph.Adj e₃.1 e₁.1 := lineGraph_adj_iff_exists.mpr ⟨h13.symm, u₀,
    he3_eq ▸ Sym2.mem_mk_left _ _, he1_eq ▸ Sym2.mem_mk_left _ _⟩
  have hdeg_e : ∀ (e : DPE_H) {v : iterVerts G (l - 1)} (hadj : H.Adj u₀ v)
      (hpred : IsDeltaPredVertex H v) (heq : (e.1 : Sym2 (iterVerts G (l - 1))) = s(u₀, v)),
      H.lineGraph.degree e.1 = 2 * H.maxDegree - 3 := fun e {v} hadj hpred heq ↦ by
    rw [show e.1 = ⟨s(u₀, v), hadj⟩ from Subtype.ext heq, degree_lineGraph_edge hadj]
    have hdu₀ : H.degree u₀ = H.maxDegree := hu₀_delta
    have hdv : H.degree v + 1 = H.maxDegree := hpred
    omega
  have hdeg1 := hdeg_e e₁ hv1_adj hv1_pred he1_eq
  have hdeg2 := hdeg_e e₂ hv2_adj hv2_pred he2_eq
  have hdeg3 := hdeg_e e₃ hv3_adj hv3_pred he3_eq
  have hlmax : H.lineGraph.maxDegree = 2 * H.maxDegree - 3 := by
    refine le_antisymm (H.lineGraph.maxDegree_le_of_forall_degree_le _ fun ⟨f, hf⟩ ↦ ?_)
      (hdeg1 ▸ H.lineGraph.degree_le_maxDegree e₁.1)
    induction f using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
      rw [degree_lineGraph_edge hab]
      have ha_le := H.degree_le_maxDegree a; have hb_le := H.degree_le_maxDegree b
      by_cases ha_eq : H.degree a = H.maxDegree <;> by_cases hb_eq : H.degree b = H.maxDegree
      · exfalso; exact hab.ne ((hu_uniq a ha_eq).trans (hu_uniq b hb_eq).symm)
      · omega
      · omega
      · omega
  have htri_L : HasDeltaTriangle H.lineGraph :=
    hasDeltaTriangle_iff_exists_triple.mpr ⟨e₁.1, e₂.1, e₃.1, hadj_12, hadj_23, hadj_31,
      by rw [hdeg1, hlmax], by rw [hdeg2, hlmax], by rw [hdeg3, hlmax]⟩
  have htri_Gl : HasDeltaTriangle (iterLineGraph G l) := by
    rw [show l = (l - 1) + 1 by omega]
    exact (iso_hasDeltaTriangle_iff (iterLineGraphSuccIso G (l - 1))).mpr htri_L
  have hmax_Gl : (iterLineGraph G l).maxDegree = (G.maxDegree - 2) * 2 ^ l + 1 := by
    have hmax_succ : (iterLineGraph G ((l - 1) + 1)).maxDegree =
        (G.maxDegree - 2) * 2 ^ ((l - 1) + 1) + 1 := by
      rw [(iterLineGraphSuccIso G (l - 1)).maxDegree_eq, hlmax, hmax_pred, pow_succ]
      have := Nat.mul_pos (by omega : 1 ≤ G.maxDegree - 2) (Nat.one_le_pow (l - 1) 2 (by omega))
      have hmul : (G.maxDegree - 2) * (2 ^ (l - 1) * 2) = 2 * ((G.maxDegree - 2) * 2 ^ (l - 1)) :=
        by ring
      rw [hmul]; omega
    rwa [show (l - 1) + 1 = l by omega] at hmax_succ
  exact ⟨hmax3, hclaim, htri_Gl, hmax_Gl⟩

/-- Integer form of `lemma_long_delta_path` conclusion:
`(Δ(L^l(G)) : ℤ) = (Δ(G) - 2) * 2^l + 1`. -/
theorem lemma_long_delta_path_int {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {l : ℕ} (hl : 1 ≤ l)
    (hpath : Nonempty (G.induce {v | IsDeltaVertex G v} ≃g SimpleGraph.pathGraph l))
    (hedges : 3 ≤ deltaToPredEdgeCount G) :
    HasDeltaTriangle (iterLineGraph G l) ∧
      ((iterLineGraph G l).maxDegree : ℤ) = ((G.maxDegree : ℤ) - 2) * (2 : ℤ) ^ l + 1 := by
  obtain ⟨hmax3, _, htri, hmax⟩ := lemma_long_delta_path hl hpath hedges
  refine ⟨htri, ?_⟩
  have hcast : ((G.maxDegree - 2 : ℕ) : ℤ) = (G.maxDegree : ℤ) - 2 := Int.ofNat_sub (by omega)
  have : ((iterLineGraph G l).maxDegree : ℤ) =
      (((G.maxDegree - 2) * 2 ^ l + 1 : ℕ) : ℤ) := congrArg Nat.cast hmax
  push_cast at this; rwa [hcast] at this

end LongDeltaPathSection

end Papers.arxiv_2602_09585

