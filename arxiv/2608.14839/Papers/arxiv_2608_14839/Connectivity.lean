module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14839.EdgeLifting

/-!
# Tree Decomposition and Connectivity of Optimal Spanning Trees

This module formalizes the tree decomposition and connectivity of globally optimal spanning trees
from Section 3 of Chung and Robertson (`arXiv:2608.14839`):

1. **Tree decomposition (Eq. (2))**:
   `exists_treeTransportDist_eq_graphTransportDist` and
   `graphTransportDist_eq_iInf_treeTransportDist`
   prove $\mathcal{W}_G(\mu, \nu) = \min_{T \in \mathcal{T}(G)} \mathcal{W}_T(\mu, \nu)$.
2. **Connectivity of optimal trees (Theorem 3.3, Theorem 1.3)**: `optimalTrees` and
   `connected_stateGraph_induce_optimalTrees` prove unconditionally that the induced subgraph
   $\mathbb{T}[X]$ on the set $X$ of globally optimal spanning trees is connected.

## Main declarations

- `Papers.arxiv_2608_14839.optimalTrees`
- `Papers.arxiv_2608_14839.optimalTrees_def`
- `Papers.arxiv_2608_14839.mem_optimalTrees_iff`
- `Papers.arxiv_2608_14839.exists_treeTransportDist_eq_graphTransportDist`
- `Papers.arxiv_2608_14839.graphTransportDist_eq_iInf_treeTransportDist`
- `Papers.arxiv_2608_14839.connected_stateGraph_induce_optimalTrees`

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839`, Section 3):
  - Eq. (2): `exists_treeTransportDist_eq_graphTransportDist`,
    `graphTransportDist_eq_iInf_treeTransportDist`.
  - Theorem 3.3, Theorem 1.3:
    `optimalTrees`, `connected_stateGraph_induce_optimalTrees`.
-/

@[expose] public section

open Convex MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

section OptimalTreeConnectivity

variable {V : Type*} (G : SimpleGraph V)

private lemma walk_dart_incidence_sum' [DecidableEq V] (v : V) {a b : V} (r : G.Walk a b) :
    (r.darts.map fun d : G.Dart ↦
      (if d.fst = v then (1 : ℝ) else 0) - (if d.snd = v then 1 else 0)).sum =
      (if a = v then (1 : ℝ) else 0) - (if b = v then 1 else 0) := by
  induction r with
  | nil => simp
  | cons _ _ ih => simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]; ring

/-- Any feasible dart flow `K` admits a cycle-peeled reduction `K' ∈ flowPolytope G μ ν` with
`∑ e, K' e ≤ ∑ e, K e`. -/
private lemma exists_mem_flowPolytope_sum_le_of_isFeasibleFlow [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K : G.Dart → ℝ} (hK : IsFeasibleFlow G μ ν K) :
    ∃ K' ∈ flowPolytope G μ ν,
      let _ : Fintype G.Dart := finDart G
      ∑ e : G.Dart, K' e ≤ ∑ e : G.Dart, K e := by
  classical
  let _ : Fintype G.Dart := finDart G
  suffices hrec : ∀ (m : ℕ) {K : G.Dart → ℝ},
      (Finset.univ.filter (fun d : G.Dart ↦ 0 < K d)).card = m →
      IsFeasibleFlow G μ ν K →
      ∃ K' ∈ flowPolytope G μ ν, ∑ e : G.Dart, K' e ≤ ∑ e : G.Dart, K e from
    hrec _ rfl hK
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K hcard hK
    by_cases h2 : ∃ d : G.Dart, 0 < K d ∧ 0 < K d.symm
    · obtain ⟨d₀, hd₀, hsym₀⟩ := h2
      let t : ℝ := min (K d₀) (K d₀.symm)
      have ht_pos : 0 < t := lt_min hd₀ hsym₀
      let K₁ : G.Dart → ℝ := fun e ↦
        if e = d₀ ∨ e = d₀.symm then K e - t else K e
      have hK₁_nn : ∀ e : G.Dart, 0 ≤ K₁ e := by
        intro e
        dsimp [K₁]
        split_ifs with he
        · rcases he with rfl | rfl
          · exact sub_nonneg.mpr (min_le_left _ _)
          · exact sub_nonneg.mpr (min_le_right _ _)
        · exact hK.nonneg e
      have hd₀_ne_symm : d₀ ≠ d₀.symm := fun h ↦
        G.ne_of_adj d₀.adj (congrArg (fun d : G.Dart ↦ d.fst) h)
      have hK₁_inc : biOrientedIncidence G K₁ = μ - ν := by
        ext v
        rw [← congrFun hK.incidence_eq v, biOrientedIncidence_apply, biOrientedIncidence_apply]
        have hpair : ∀ e : G.Dart,
            (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K₁ e =
            (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K e -
            (if e = d₀ ∨ e = d₀.symm then
              (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * t else 0) := by
          intro e; dsimp [K₁]; split_ifs <;> ring
        simp_rw [hpair, Finset.sum_sub_distrib]
        have hzero : ∑ e : G.Dart,
            (if e = d₀ ∨ e = d₀.symm then
              (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * t else 0) = 0 := by
          rw [← Finset.sum_filter]
          have hfilter : Finset.univ.filter (fun e : G.Dart ↦ e = d₀ ∨ e = d₀.symm) =
              ({d₀, d₀.symm} : Finset G.Dart) := by
            ext e; simp
          rw [hfilter, Finset.sum_pair hd₀_ne_symm]
          have hfst_ne : d₀.fst ≠ d₀.snd := G.ne_of_adj d₀.adj
          by_cases h1 : d₀.fst = v <;> by_cases h2' : d₀.snd = v
          · exact False.elim (hfst_ne (h1.trans h2'.symm))
          · simp [Dart.symm, h1, h2']
          · simp [Dart.symm, h1, h2']
          · simp [Dart.symm, h1, h2']
        rw [hzero, sub_zero]
      have hcard_lt :
          (Finset.univ.filter (fun d : G.Dart ↦ 0 < K₁ d)).card < m := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun e he ↦ ?_, ?_⟩
        · have he' := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
          dsimp [K₁] at he'
          split_ifs at he' with hor
          · linarith
          · exact he'
        · intro hsub
          rcases min_cases (K d₀) (K d₀.symm) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
          · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀⟩)
            have hpos := (Finset.mem_filter.mp hmem).2
            dsimp [K₁, t] at hpos
            simp [ht_eq] at hpos
          · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀.symm, hsym₀⟩)
            have hpos := (Finset.mem_filter.mp hmem).2
            dsimp [K₁, t] at hpos
            simp [ht_eq] at hpos
      obtain ⟨K', hK'_mem, hK'_le⟩ := ih _ hcard_lt rfl ⟨hK₁_nn, hK₁_inc⟩
      refine ⟨K', hK'_mem, hK'_le.trans (Finset.sum_le_sum fun e _ ↦ ?_)⟩
      dsimp [K₁]
      split_ifs <;> linarith
    · push Not at h2
      by_cases hcyc : ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ ∀ d ∈ p.darts, 0 < K d
      · obtain ⟨u, p, hp, hall⟩ := hcyc
        let Dfin : Finset G.Dart := p.darts.toFinset
        have hDne : Dfin.Nonempty := by
          rcases p with _ | ⟨hadj, _⟩
          · exact False.elim (hp.ne_nil rfl)
          · exact ⟨⟨_, hadj⟩, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
        let t : ℝ := Dfin.inf' hDne K
        have ht_pos : 0 < t := by
          rw [Finset.lt_inf'_iff]
          intro d hd
          exact hall d (List.mem_toFinset.mp hd)
        let K₁ : G.Dart → ℝ := fun e ↦ if e ∈ p.darts then K e - t else K e
        have hK₁_nn : ∀ e : G.Dart, 0 ≤ K₁ e := by
          intro e
          dsimp [K₁]
          split_ifs with he
          · exact sub_nonneg.mpr (Finset.inf'_le _ (List.mem_toFinset.mpr he))
          · exact hK.nonneg e
        have hnodup : p.darts.Nodup := hp.isTrail.edges_nodup.of_map Dart.edge
        have hK₁_inc : biOrientedIncidence G K₁ = μ - ν := by
          ext v
          rw [← congrFun hK.incidence_eq v, biOrientedIncidence_apply, biOrientedIncidence_apply]
          have hpair : ∀ e : G.Dart,
              (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K₁ e =
              (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K e -
              (if e ∈ p.darts then
                (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * t else 0) := by
            intro e; dsimp [K₁]; split_ifs <;> ring
          simp_rw [hpair, Finset.sum_sub_distrib]
          have hzero : ∑ e : G.Dart,
              (if e ∈ p.darts then
                (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * t else 0) = 0 := by
            have hsub : ∑ e : G.Dart,
                (if e ∈ p.darts then
                  (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * t else 0) =
                ∑ e ∈ Dfin,
                  ((if e.fst = v then (1 : ℝ) else 0) - (if e.snd = v then 1 else 0)) * t := by
              rw [← Finset.sum_filter]
              have hfilter : Finset.univ.filter (fun e : G.Dart ↦ e ∈ p.darts) = Dfin := by
                ext e; simp [Dfin]
              rw [hfilter]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              have hne : e.fst ≠ e.snd := G.ne_of_adj e.adj
              by_cases h1 : e.fst = v <;> by_cases h2' : e.snd = v
              · exact False.elim (hne (h1.trans h2'.symm))
              · simp [h1, h2']
              · simp [h1, h2']
              · simp [h1, h2']
            rw [hsub, ← Finset.sum_mul, List.sum_toFinset _ hnodup,
              walk_dart_incidence_sum' G v p, sub_self, zero_mul]
          rw [hzero, sub_zero]
        have hcard_lt :
            (Finset.univ.filter (fun d : G.Dart ↦ 0 < K₁ d)).card < m := by
          rw [← hcard]
          obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ := Finset.exists_mem_eq_inf' hDne K
          have hd₁_dart : d₁ ∈ p.darts := List.mem_toFinset.mp hd₁_mem
          refine Finset.card_lt_card ⟨fun e he ↦ ?_, ?_⟩
          · have he' := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
            dsimp [K₁] at he'
            split_ifs at he' with hp_mem
            · linarith
            · exact he'
          · intro hsub
            have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ d₁, hall d₁ hd₁_dart⟩)
            have hpos := (Finset.mem_filter.mp hmem).2
            simp [K₁, hd₁_dart, t, hd₁_eq] at hpos
        obtain ⟨K', hK'_mem, hK'_le⟩ := ih _ hcard_lt rfl ⟨hK₁_nn, hK₁_inc⟩
        refine ⟨K', hK'_mem, hK'_le.trans (Finset.sum_le_sum fun e _ ↦ ?_)⟩
        dsimp [K₁]
        split_ifs <;> linarith
      · refine ⟨K, mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle G hconn hμ hν hK
          (fun d ↦ by
            by_cases hd : 0 < K d
            · right; exact le_antisymm (h2 d hd) (hK.nonneg d.symm)
            · left; exact le_antisymm (not_lt.mp hd) (hK.nonneg d))
          (fun u p hp hall ↦ hcyc ⟨u, p, hp, hall⟩), le_rfl⟩

private lemma no_cycles_of_sum_eq_graphTransportDist [Fintype V] [Fintype G.Dart]
    (hconn : G.Connected) {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K : G.Dart → ℝ} (hK : IsFeasibleFlow G μ ν K)
    (hopt : ∑ d : G.Dart, K d = graphTransportDist G μ ν) :
    (∀ d : G.Dart, K d = 0 ∨ K d.symm = 0) ∧
      (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < K d) := by
  classical
  refine ⟨fun d ↦ ?_, fun u p hp hall ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    have hd1 : 0 < K d := lt_of_le_of_ne (hK.nonneg d) (Ne.symm hboth.1)
    have hd2 : 0 < K d.symm := lt_of_le_of_ne (hK.nonneg d.symm) (Ne.symm hboth.2)
    let δ : ℝ := min (K d) (K d.symm)
    have hδ_pos : 0 < δ := lt_min hd1 hd2
    have hd_ne_symm : d ≠ d.symm := fun heq ↦
      G.ne_of_adj d.adj (congrArg (fun x : G.Dart ↦ x.fst) heq)
    let K' : G.Dart → ℝ := fun e ↦
      K e - ((if e = d then δ else 0) + (if e = d.symm then δ else 0))
    have hK'_nn : ∀ e : G.Dart, 0 ≤ K' e := by
      intro e; dsimp [K']
      by_cases hed : e = d
      · subst hed; simp [hd_ne_symm, δ]
      · by_cases hesym : e = d.symm
        · subst hesym; simp [Ne.symm hd_ne_symm, δ]
        · simp [hed, hesym, hK.nonneg e]
    have hK'_inc : biOrientedIncidence G K' = μ - ν := by
      ext v
      rw [biOrientedIncidence_apply]
      have hsub : ∑ e : G.Dart,
          (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * K' e =
          biOrientedIncidence G K v -
            ((if d.fst = v then (1 : ℝ) else if d.snd = v then -1 else 0) * δ +
              (if d.symm.fst = v then (1 : ℝ) else if d.symm.snd = v then -1 else 0) * δ) := by
        rw [biOrientedIncidence_apply]
        simp only [K', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        congr 1; congr 1
        · exact (Finset.sum_eq_single d (fun e _ hne ↦ by simp [hne])
            (fun h ↦ False.elim (h (Finset.mem_univ d)))).trans (by simp)
        · exact (Finset.sum_eq_single d.symm (fun e _ hne ↦ by simp [hne])
            (fun h ↦ False.elim (h (Finset.mem_univ d.symm)))).trans (by simp)
      rw [hsub, congrFun hK.incidence_eq v]
      have hfst_ne_snd : d.fst ≠ d.snd := G.ne_of_adj d.adj
      have hsym_fst : d.symm.fst = d.snd := rfl
      have hsym_snd : d.symm.snd = d.fst := rfl
      rw [hsym_fst, hsym_snd]
      by_cases h1 : d.fst = v <;> by_cases h2 : d.snd = v <;>
        simp only [h1, h2, ↓reduceIte]
      · exact False.elim (hfst_ne_snd (h1.trans h2.symm))
      · ring
      · ring
      · ring
    have hle_opt : graphTransportDist G μ ν ≤ ∑ e : G.Dart, K' e :=
      graphTransportDist_le_sum_of_isFeasibleFlow G hconn hμ hν ⟨hK'_nn, hK'_inc⟩
    have hsum_eq : ∑ e : G.Dart, K' e = (∑ e : G.Dart, K e) - (δ + δ) := by
      simp only [K', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    linarith
  · have hnodup : p.darts.Nodup := hp.isTrail.edges_nodup.of_map Dart.edge
    have hne : p.darts.toFinset.Nonempty := by
      cases p with
      | nil => exact False.elim (hp.ne_nil rfl)
      | cons h q => exact ⟨⟨_, h⟩, List.mem_toFinset.mpr List.mem_cons_self⟩
    let δ : ℝ := p.darts.toFinset.inf' hne K
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun d hd ↦
      hall d (List.mem_toFinset.mp hd)
    let K' : G.Dart → ℝ := fun e ↦ if e ∈ p.darts.toFinset then K e - δ else K e
    have hK'_nn : ∀ e : G.Dart, 0 ≤ K' e := by
      intro e; dsimp [K']
      split_ifs with he
      · have hle : δ ≤ K e := Finset.inf'_le K he; linarith
      · exact hK.nonneg e
    have hK'_inc : biOrientedIncidence G K' = μ - ν := by
      ext v
      rw [biOrientedIncidence_apply]
      have hK'_eq : ∀ e : G.Dart, K' e = K e - (if e ∈ p.darts.toFinset then δ else 0) := by
        intro e; dsimp [K']; split_ifs <;> ring
      simp_rw [hK'_eq, mul_sub]
      rw [Finset.sum_sub_distrib, ← biOrientedIncidence_apply, congrFun hK.incidence_eq v]
      have hzero : ∑ e : G.Dart,
          (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
            (if e ∈ p.darts.toFinset then δ else 0) = 0 := by
        have h1 : ∑ e : G.Dart,
            (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
              (if e ∈ p.darts.toFinset then δ else 0) =
            (∑ e ∈ p.darts.toFinset,
              ((if e.fst = v then (1 : ℝ) else 0) - (if e.snd = v then 1 else 0))) * δ := by
          have hpull : ∀ e : G.Dart,
              (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
                (if e ∈ p.darts.toFinset then δ else 0) =
              if e ∈ p.darts.toFinset then
                ((if e.fst = v then (1 : ℝ) else 0) - (if e.snd = v then 1 else 0)) * δ else 0 := by
            intro e
            by_cases hm : e ∈ p.darts.toFinset <;> by_cases h1 : e.fst = v <;>
              by_cases h2 : e.snd = v <;>
              simp only [hm, h1, h2, ↓reduceIte]
            · exact False.elim (G.ne_of_adj e.adj (h1.trans h2.symm))
            all_goals ring
          simp_rw [hpull]
          rw [← Finset.sum_filter, Finset.sum_mul]
          have hfilter : Finset.univ.filter (fun e : G.Dart ↦ e ∈ p.darts.toFinset) =
              p.darts.toFinset := by
            ext e; simp
          rw [hfilter]
        rw [h1, List.sum_toFinset _ hnodup, walk_dart_incidence_sum' G v p, sub_self, zero_mul]
      linarith
    have hle_opt : graphTransportDist G μ ν ≤ ∑ e : G.Dart, K' e :=
      graphTransportDist_le_sum_of_isFeasibleFlow G hconn hμ hν ⟨hK'_nn, hK'_inc⟩
    have hK'_eq : ∀ e : G.Dart, K' e = K e - (if e ∈ p.darts.toFinset then δ else 0) := by
      intro e; dsimp [K']; split_ifs <;> ring
    have hcard_pos : (0 : ℝ) < p.darts.toFinset.card := Nat.cast_pos.mpr hne.card_pos
    have hsum_lt : ∑ e : G.Dart, K' e < graphTransportDist G μ ν := by
      simp_rw [hK'_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, hopt]
      nlinarith
    linarith

/-- The set `optimalTrees G μ ν` of spanning trees `T` of `G` achieving the global minimum
`treeTransportDist G μ ν T = graphTransportDist G μ ν` (the set `X` in
`\label{thm:connectivity-minimizers}`). -/
def optimalTrees [Fintype V] (μ ν : V → ℝ) : Set (SpanningTree G) :=
  {T : SpanningTree G | treeTransportDist G μ ν T = graphTransportDist G μ ν}

/-- Definitional equation for `optimalTrees`. -/
theorem optimalTrees_def [Fintype V] (μ ν : V → ℝ) :
    optimalTrees G μ ν =
      {T : SpanningTree G | treeTransportDist G μ ν T = graphTransportDist G μ ν} :=
  rfl

/-- Membership characterization for `optimalTrees`. -/
@[simp, grind =]
theorem mem_optimalTrees_iff [Fintype V] {μ ν : V → ℝ} {T : SpanningTree G} :
    T ∈ optimalTrees G μ ν ↔ treeTransportDist G μ ν T = graphTransportDist G μ ν :=
  Iff.rfl

/-- **Attainment in tree decomposition (`\eqref{eq:tree-decomposition}`)**: there exists a
spanning tree `T` of `G` whose tree Wasserstein distance equals `graphTransportDist G μ ν`. -/
theorem exists_treeTransportDist_eq_graphTransportDist [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ∃ T : SpanningTree G, treeTransportDist G μ ν T = graphTransportDist G μ ν := by
  classical
  let _ : Fintype G.Dart := finDart G
  obtain ⟨K, hK_feas, hK_sum⟩ := exists_isFeasibleFlow_graphTransportDist_eq G hconn hμ hν
  obtain ⟨K', hK'_mem, hK'_le⟩ :=
    exists_mem_flowPolytope_sum_le_of_isFeasibleFlow G hconn hμ hν hK_feas
  have : Nonempty (SpanningTree G) := nonempty_spanningTree G hconn
  obtain ⟨T_star, _, hT_min⟩ :=
    Finset.univ.exists_min_image (fun T : SpanningTree G ↦ treeTransportDist G μ ν T)
      Finset.univ_nonempty
  have hle_T : ∀ y ∈ flowPolytope G μ ν,
      treeTransportDist G μ ν T_star ≤ ∑ e : G.Dart, y e := by
    intro y hy
    rw [mem_flowPolytope_iff, _root_.convexHull_eq] at hy
    obtain ⟨ι, s, w, z, hw_nn, hw_sum, hz_mem, rfl⟩ := hy
    rw [Finset.centerMass_eq_of_sum_1 s z hw_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc treeTransportDist G μ ν T_star
        = (∑ i ∈ s, w i) * treeTransportDist G μ ν T_star := by rw [hw_sum, one_mul]
      _ = ∑ i ∈ s, w i * treeTransportDist G μ ν T_star := Finset.sum_mul ..
      _ ≤ ∑ i ∈ s, w i * ∑ e : G.Dart, z i e := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨Ti, hTi_eq⟩ := hz_mem i hi
        rw [← hTi_eq, sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν Ti]
        exact mul_le_mul_of_nonneg_left (hT_min Ti (Finset.mem_univ Ti)) (hw_nn i hi)
      _ = ∑ i ∈ s, ∑ e : G.Dart, w i * z i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
      _ = ∑ e : G.Dart, ∑ i ∈ s, w i * z i e := Finset.sum_comm
  refine ⟨T_star, le_antisymm ?_ (graphTransportDist_le_treeTransportDist G hμ hν T_star)⟩
  calc treeTransportDist G μ ν T_star
      ≤ ∑ e : G.Dart, K' e := hle_T K' hK'_mem
    _ ≤ ∑ e : G.Dart, K e := hK'_le
    _ = graphTransportDist G μ ν := hK_sum

/-- **Tree decomposition (`\eqref{eq:tree-decomposition}`)**: for every connected finite graph `G`
and probability distributions `μ, ν`, `graphTransportDist G μ ν` equals the infimum of
`treeTransportDist G μ ν T` over all spanning trees `T` of `G`. -/
theorem graphTransportDist_eq_iInf_treeTransportDist [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    graphTransportDist G μ ν = ⨅ T : SpanningTree G, treeTransportDist G μ ν T := by
  have : Nonempty (SpanningTree G) := nonempty_spanningTree G hconn
  obtain ⟨T_star, hT_star⟩ := exists_treeTransportDist_eq_graphTransportDist G hconn hμ hν
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun T ↦ graphTransportDist_le_treeTransportDist G hμ hν T
  · rw [← hT_star]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun T ↦ treeTransportDist_nonneg G hμ hν T⟩ T_star

/-- **Connectivity of optimal trees**: for every connected finite graph `G` and probability
distributions `μ, ν`, the induced subgraph of the spanning tree state graph `stateGraph G` on
`optimalTrees G μ ν` is connected. -/
theorem connected_stateGraph_induce_optimalTrees [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ((stateGraph G).induce (optimalTrees G μ ν)).Connected := by
  classical
  let _ : Fintype G.Dart := finDart G
  obtain ⟨T₀, hT₀⟩ := exists_treeTransportDist_eq_graphTransportDist G hconn hμ hν
  have : Nonempty ↥(optimalTrees G μ ν) := ⟨⟨T₀, hT₀⟩⟩
  let opt : ℝ := graphTransportDist G μ ν
  let costLin : (G.Dart → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun K ↦ ∑ e : G.Dart, K e
      map_add' := fun K₁ K₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r K ↦ by simp [Finset.mul_sum] }
  let P_star : Set (G.Dart → ℝ) := flowPolytope G μ ν ∩ {K : G.Dart → ℝ | costLin K = opt}
  have hP_poly := isPolytope_flowPolytope G μ ν
  have hP_star_face : IsFace (flowPolytope G μ ν) P_star := by
    rw [hP_poly.isFace_iff_convex_and_isExtreme]
    refine ⟨(convex_flowPolytope G μ ν).inter
        (Convex.linear_preimage (convex_singleton opt) costLin),
      ⟨Set.inter_subset_left, ?_⟩⟩
    intro K₁ hK₁ K₂ hK₂ K hK hopen
    obtain ⟨a, b, ha, hb, hab, hmix⟩ := hopen
    have hge₁ : opt ≤ costLin K₁ :=
      sum_ge_graphTransportDist_of_mem_flowPolytope G hconn hμ hν hK₁
    have hge₂ : opt ≤ costLin K₂ :=
      sum_ge_graphTransportDist_of_mem_flowPolytope G hconn hμ hν hK₂
    have hK_opt : costLin K = opt := hK.2
    have havg : a * costLin K₁ + b * costLin K₂ = opt := by
      have h1 := congrArg costLin hmix
      simpa [map_add, map_smul, smul_eq_mul, hK_opt] using h1
    have hsum_opt : a * opt + b * opt = opt := by linear_combination opt * hab
    have h1_eq : costLin K₁ = opt := by
      by_contra hne
      have hlt := lt_of_le_of_ne hge₁ (Ne.symm hne)
      nlinarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hge₂)]
    refine ⟨?_, ?_⟩
    · exact hK₁
    · exact h1_eq
  have hK₀_mem_P_star : canonicalTreeFlow G μ ν T₀ ∈ P_star :=
    ⟨canonicalTreeFlow_mem_flowPolytope G μ ν T₀,
      (sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T₀).trans hT₀⟩
  have hP_star_poly : IsPolytope P_star := hP_poly.of_isFace hP_star_face
  have hskel_conn : (polytopeSkeleton P_star).Connected :=
    hP_star_poly.polytopeSkeleton_connected ⟨_, hK₀_mem_P_star⟩
  have hopt_mem_ext : ∀ T ∈ optimalTrees G μ ν,
      canonicalTreeFlow G μ ν T ∈ P_star.extremePoints ℝ := by
    intro T hT
    rw [hP_star_face.extremePoints_eq]
    exact ⟨canonicalTreeFlow_mem_extremePoints G hμ hν T,
      canonicalTreeFlow_mem_flowPolytope G μ ν T,
      (sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T).trans hT⟩
  have hadj_lift : ∀ {K₁ K₂ : G.Dart → ℝ},
      IsAdjacentVertex P_star K₁ K₂ → IsAdjacentVertex (flowPolytope G μ ν) K₁ K₂ := by
    intro K₁ K₂ h12
    have hm1 := h12.1; rw [hP_star_face.extremePoints_eq] at hm1
    have hm2 := h12.2.1; rw [hP_star_face.extremePoints_eq] at hm2
    exact ⟨hm1.1, hm2.1, h12.2.2.1,
      ⟨hP_star_face.trans hP_poly h12.2.2.2.1, h12.2.2.2.2⟩⟩
  refine ⟨fun ⟨S, hS⟩ ⟨T, hT⟩ ↦ ?_⟩
  obtain ⟨w⟩ := hskel_conn ⟨canonicalTreeFlow G μ ν S, hopt_mem_ext S hS⟩
    ⟨canonicalTreeFlow G μ ν T, hopt_mem_ext T hT⟩
  have hind : ∀ {v₁ v₂ : P_star.extremePoints ℝ} (q : (polytopeSkeleton P_star).Walk v₁ v₂)
      (A : SpanningTree G) (hA : canonicalTreeFlow G μ ν A = v₁.1)
      (hA_opt : A ∈ optimalTrees G μ ν),
      ∃ (B : SpanningTree G) (hB : canonicalTreeFlow G μ ν B = v₂.1)
        (hB_opt : B ∈ optimalTrees G μ ν),
        ((stateGraph G).induce (optimalTrees G μ ν)).Reachable ⟨A, hA_opt⟩ ⟨B, hB_opt⟩ := by
    intro v₁ v₂ q
    induction q with
    | nil =>
      intro A hA hA_opt
      exact ⟨A, hA, hA_opt, SimpleGraph.Reachable.refl _⟩
    | @cons u₁ u₂ u₃ hadj_u q_rest ih =>
      intro A hA hA_opt
      have hadj_K : IsAdjacentVertex (flowPolytope G μ ν) u₁.1 u₂.1 := hadj_lift hadj_u
      have hm1 : u₁.1 ∈ (flowPolytope G μ ν).extremePoints ℝ ∩ P_star :=
        hP_star_face.extremePoints_eq ▸ u₁.2
      have hm2 : u₂.1 ∈ (flowPolytope G μ ν).extremePoints ℝ ∩ P_star :=
        hP_star_face.extremePoints_eq ▸ u₂.2
      have hu₁_star : u₁.1 ∈ P_star := hm1.2
      have hu₂_star : u₂.1 ∈ P_star := hm2.2
      let Kmid : G.Dart → ℝ := (1 / 2 : ℝ) • (u₁.1 + u₂.1)
      have hKmid_mem : Kmid ∈ flowPolytope G μ ν := by
        have hcomb := (convex_flowPolytope G μ ν) hu₁_star.1 hu₂_star.1
          (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        rwa [← smul_add] at hcomb
      have hKmid_feas : IsFeasibleFlow G μ ν Kmid :=
        isFeasibleFlow_of_mem_flowPolytope G hμ hν hKmid_mem
      have hKmid_opt : ∑ d : G.Dart, Kmid d = graphTransportDist G μ ν := by
        have h1 : costLin u₁.1 = opt := hu₁_star.2
        have h2 : costLin u₂.1 = opt := hu₂_star.2
        change costLin Kmid = opt
        simp only [Kmid, map_smul, map_add, smul_eq_mul, h1, h2]
        ring
      have hKmid_nocyc := no_cycles_of_sum_eq_graphTransportDist G hconn hμ hν hKmid_feas hKmid_opt
      have hno2 : ∀ d : G.Dart, (u₁.1 + u₂.1) d = 0 ∨ (u₁.1 + u₂.1) d.symm = 0 := by
        intro d
        rcases hKmid_nocyc.1 d with h0 | h0
        · left; simp only [Kmid, Pi.smul_apply, smul_eq_mul] at h0; linarith
        · right; simp only [Kmid, Pi.smul_apply, smul_eq_mul] at h0; linarith
      have hnodir : ∀ (u : V) (p : G.Walk u u), p.IsCycle →
          ¬ ∀ d ∈ p.darts, 0 < (u₁.1 + u₂.1) d := by
        intro u p hp hall
        refine hKmid_nocyc.2 u p hp fun d hd ↦ ?_
        have hpos := hall d hd
        simp only [Kmid, Pi.smul_apply, smul_eq_mul]
        linarith
      obtain ⟨S₁, S₂, hA_mem, hS₁_mem, wf, -, hS₁_eq, hS₂_eq, hadj_S⟩ :=
        exists_fiber_walk_then_adj_of_isAdjacentVertex G hconn hμ hν hadj_K hno2 hnodir hA
      have hS₂_opt : S₂ ∈ optimalTrees G μ ν := by
        change treeTransportDist G μ ν S₂ = opt
        rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν S₂, hS₂_eq]
        exact hu₂_star.2
      have hfib_to_opt : ∀ (X : ↥(treesContaining G (flowSupportEdges G u₁.1))),
          X.1 ∈ optimalTrees G μ ν := by
        intro X
        have hX_flow : canonicalTreeFlow G μ ν X.1 = canonicalTreeFlow G μ ν A :=
          (fiber_canonicalTreeFlow_eq G hμ hν A X.1).mpr (by rw [hA]; exact X.2)
        change treeTransportDist G μ ν X.1 = opt
        rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν X.1, hX_flow]
        rw [sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν A]
        exact hA_opt
      have hreach_A_S₁ : ((stateGraph G).induce (optimalTrees G μ ν)).Reachable
          ⟨A, hA_opt⟩ ⟨S₁, hfib_to_opt ⟨S₁, hS₁_mem⟩⟩ := by
        let f : ((stateGraph G).induce (treesContaining G (flowSupportEdges G u₁.1))) →g
            ((stateGraph G).induce (optimalTrees G μ ν)) :=
          { toFun := fun X ↦ ⟨X.1, hfib_to_opt X⟩, map_rel' := fun h ↦ h }
        exact (wf.map f).reachable
      have hadj_S₁_S₂ : ((stateGraph G).induce (optimalTrees G μ ν)).Adj
          ⟨S₁, hfib_to_opt ⟨S₁, hS₁_mem⟩⟩ ⟨S₂, hS₂_opt⟩ := hadj_S
      obtain ⟨B, hB_eq, hB_opt, hreach_rest⟩ := ih S₂ hS₂_eq hS₂_opt
      exact ⟨B, hB_eq, hB_opt,
        hreach_A_S₁.trans ((SimpleGraph.Adj.reachable hadj_S₁_S₂).trans hreach_rest)⟩
  obtain ⟨B, hB_eq, hB_opt, hreach_SB⟩ := hind w S rfl hS
  have hB_mem : B ∈ treesContaining G (flowSupportEdges G (canonicalTreeFlow G μ ν T)) := by
    rw [mem_treesContaining_iff]
    exact (fiber_canonicalTreeFlow_eq G hμ hν T B).mp hB_eq
  have hT_mem : T ∈ treesContaining G (flowSupportEdges G (canonicalTreeFlow G μ ν T)) := by
    rw [mem_treesContaining_iff]
    exact flowSupportEdges_canonicalTreeFlow_subset G μ ν T
  have hfib_BT : ∀ (X : ↥(treesContaining G (flowSupportEdges G (canonicalTreeFlow G μ ν T)))),
      X.1 ∈ optimalTrees G μ ν := by
    intro X
    have hX_flow : canonicalTreeFlow G μ ν X.1 = canonicalTreeFlow G μ ν T :=
      (fiber_canonicalTreeFlow_eq G hμ hν T X.1).mpr X.2
    change treeTransportDist G μ ν X.1 = opt
    rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν X.1, hX_flow]
    rw [sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
    exact hT
  obtain ⟨wBT⟩ := preconnected_stateGraph_induce_treesContaining G
    (flowSupportEdges G (canonicalTreeFlow G μ ν T)) ⟨B, hB_mem⟩ ⟨T, hT_mem⟩
  let fBT :
      ((stateGraph G).induce
          (treesContaining G (flowSupportEdges G (canonicalTreeFlow G μ ν T)))) →g
        ((stateGraph G).induce (optimalTrees G μ ν)) :=
    { toFun := fun X ↦ ⟨X.1, hfib_BT X⟩, map_rel' := fun h ↦ h }
  exact hreach_SB.trans (wBT.map fBT).reachable

end OptimalTreeConnectivity

end Papers.arxiv_2608_14839
