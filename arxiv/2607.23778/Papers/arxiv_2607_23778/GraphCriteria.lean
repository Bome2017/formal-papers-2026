module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doan Dai Nguyen, Ana Bušić, "Stability in
   stochastic hypergraph matching I: necessary and sufficient criteria", arXiv:2607.23778,
   https://arxiv.org/abs/2607.23778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23778.GeneralPolicies
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Stability Criteria, Intended-Domain Witnesses, and Source Discrepancy Counterexamples

This module formalizes:
1. **Lemma 6.1 (`main.tex:754-800`)**: for any finite simple graph `G`, the classical graph
   stability criterion `NCOND` is equivalent to `(eq:onlcond)` (and hence to `(eq:gencond)` and
   `(eq:inccond)`).
2. **Proposition 5.1 (`main.tex:628-630`)**: a graph matching model `(G, μ)` is stabilizable if
   and only if `(eq:inccond)` holds (equivalently, `NCOND` holds).
3. **Unconditional non-degenerate witnesses** (`k3Model` for the triangle graph `K_3`, and
   `k4ThreeUniformModel` for the complete `3`-uniform hypergraph `K_4^{(3)}`) demonstrating
   non-vacuity of all main hypotheses and theorems on genuine graphs and proper hypergraphs.
4. **Compiling counterexamples** (under standard Lean axioms) for two compiled-source discrepancies
   in `arXiv:2607.23778`:
   - `counterexample_literal_reassignment_rate_empty` and `counterexample_literal_gencond`: the
     literal per-vertex normalization `∑_{e, e' ∋ v} γ_{v, e, e'} = 1` in Definition 4.1
     (`main.tex:494-503`) is unsatisfiable at `U = ∅` for every `MatchingModel V`.
   - `counterexample_lplusMaxWeight_singleton_edge`: when singleton hyperedges `|e| = 1` are
     permitted (`main.tex:133`), `L_+`-MaxWeight can be transient at `0` even on a stabilizable
     model satisfying `(eq:inccond)` and `(eq:onlcond)` (showing sharpness of the `∀ e, 2 ≤ |e|`
     repair in `Theorem 3.1` and `Theorem 4.1`).

## Main results

* `lemma_ncond_iff_onlcond` (Lemma 6.1, `main.tex:754-800`): `OnlCond (ofSimpleGraph G μ) ↔
  NCond G μ`.
* `proposition_graph_stabilizable_iff_inccond` (Proposition 5.1, `main.tex:628-630`):
  `IsStabilizable (ofSimpleGraph G μ) ↔ IncCond (ofSimpleGraph G μ)` and `↔ NCond G μ`.
* `k3Model_witness` and `k4ThreeUniformModel_witness`: non-degenerate graph and `3`-uniform
  hypergraph witnesses.
* `counterexample_literal_gencond` and `counterexample_lplusMaxWeight_singleton_edge`: verified
  source-discrepancy counterexamples.
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

section GraphCriteria

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- For a graph matching model `M = ofSimpleGraph G μ`, every edge `e` has two distinct adjacent
endpoints `u, v`. -/
private theorem graph_edge_endpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1)
    (e : (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum).Edge) :
    ∃ u v : V, u ≠ v ∧ G.Adj u v ∧ e.1 = {u, v} := by
  have hcard : e.1.card = 2 := MatchingModel.card_ofSimpleGraph_edges G μ hμ_pos hμ_sum e.2
  obtain ⟨u, v, hne, heq⟩ := Finset.card_eq_two.1 hcard
  have hadj : G.Adj u v := by
    have hmem : ({u, v} : Finset V) ∈ (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum).edges :=
      heq ▸ e.2
    exact (MatchingModel.pair_mem_ofSimpleGraph_edges G μ hμ_pos hμ_sum).1 hmem
  exact ⟨u, v, hne, hadj, heq⟩

/-- Opposite endpoint of an incidence pair `p = (u, {u, v})` in a graph matching model. -/
private noncomputable def graphFlip (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1)
    (p : (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum).IncPair) :
    (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum).IncPair :=
  have hcard : (p.edge.1.erase p.vertex).card = 1 := by
    rw [Finset.card_erase_of_mem p.mem,
      MatchingModel.card_ofSimpleGraph_edges G μ hμ_pos hμ_sum p.edge.2]
  let v := (Finset.card_eq_one.1 hcard).choose
  have hv_mem : v ∈ p.edge.1 :=
    Finset.mem_of_mem_erase ((Finset.card_eq_one.1 hcard).choose_spec ▸ Finset.mem_singleton_self v)
  ⟨v, p.edge, hv_mem⟩

private theorem graphFlip_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1)
    (p : (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum).IncPair) :
    let q := graphFlip G μ hμ_pos hμ_sum p
    q.edge = p.edge ∧ q.vertex ≠ p.vertex ∧ G.Adj p.vertex q.vertex ∧
    p.edge.1 = {p.vertex, q.vertex} ∧ graphFlip G μ hμ_pos hμ_sum q = p := by
  intro q
  have hcard : (p.edge.1.erase p.vertex).card = 1 := by
    rw [Finset.card_erase_of_mem p.mem,
      MatchingModel.card_ofSimpleGraph_edges G μ hμ_pos hμ_sum p.edge.2]
  have herase : p.edge.1.erase p.vertex = {q.vertex} :=
    (Finset.card_eq_one.1 hcard).choose_spec
  have hqedge : q.edge = p.edge := rfl
  have hqne : q.vertex ≠ p.vertex := by
    intro heq
    have hmem : q.vertex ∈ p.edge.1.erase p.vertex := herase ▸ Finset.mem_singleton_self _
    exact (Finset.mem_erase.1 hmem).1 heq
  have hedge_eq : p.edge.1 = {p.vertex, q.vertex} := by
    rw [← Finset.insert_erase p.mem, herase]
  have hadj : G.Adj p.vertex q.vertex := by
    have hmem : ({p.vertex, q.vertex} : Finset V) ∈
        (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum).edges := hedge_eq ▸ p.edge.2
    exact (MatchingModel.pair_mem_ofSimpleGraph_edges G μ hμ_pos hμ_sum).1 hmem
  have hinv : graphFlip G μ hμ_pos hμ_sum q = p := by
    have hcardq : (q.edge.1.erase q.vertex).card = 1 := by
      rw [Finset.card_erase_of_mem q.mem,
        MatchingModel.card_ofSimpleGraph_edges G μ hμ_pos hμ_sum q.edge.2]
    have heraseq : q.edge.1.erase q.vertex = {(graphFlip G μ hμ_pos hμ_sum q).vertex} :=
      (Finset.card_eq_one.1 hcardq).choose_spec
    have hp_in : p.vertex ∈ q.edge.1.erase q.vertex := by
      rw [hqedge, hedge_eq]
      exact Finset.mem_erase.2 ⟨hqne.symm, Finset.mem_insert_self _ _⟩
    rw [heraseq, Finset.mem_singleton] at hp_in
    exact MatchingModel.IncPair.ext hp_in.symm hqedge
  exact ⟨hqedge, hqne, hadj, hedge_eq, hinv⟩

/-- Direct implication `OnlCond → NCond` on a finite simple graph (`main.tex:758-768`). -/
theorem onlcond_implies_ncond (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1)
    (hOnl : OnlCond (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum)) : NCond G μ := by
  let M := MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum
  rw [nCond_iff]
  intro I hIne hIind
  let U : Finset M.IncPair := Finset.univ.filter (fun p : M.IncPair => p.vertex ∈ I)
  have hUsupp : IsSupport M U := by
    rw [isSupport_iff]
    intro e
    obtain ⟨u, v, hne, hadj, heq⟩ := graph_edge_endpoints G μ hμ_pos hμ_sum e
    by_cases hu : u ∈ I
    · have hv : v ∉ I := by
        intro hvI
        exact hIind hu hvI hne hadj
      have hv_e : v ∈ e.1 := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      refine ⟨v, hv_e, ?_⟩
      simp [U, hv]
    · have hu_e : u ∈ e.1 := heq ▸ Finset.mem_insert_self u {v}
      refine ⟨u, hu_e, ?_⟩
      simp [U, hu]
  obtain ⟨ν, hν, hνU⟩ := (onlCond_iff M).1 hOnl U hUsupp
  have hUne : U.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hIne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = u₀), ν p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpU : p ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ p, (Finset.mem_filter.1 hp).2 ▸ hu₀⟩
      rw [hemp] at hpU
      exact absurd hpU (Finset.notMem_empty p)
    have hsum := hν.sum_vertex u₀
    have hμeq : M.arrivalRate u₀ = μ u₀ :=
      congrFun (MatchingModel.ofSimpleGraph_arrivalRate G μ hμ_pos hμ_sum) u₀
    linarith [hμ_pos u₀]
  let flip := graphFlip G μ hμ_pos hμ_sum
  have hlt : ∀ p ∈ U, ν p < ν (flip p) := by
    intro p hpU
    have hspec := graphFlip_spec G μ hμ_pos hμ_sum p
    have hcard2 : (M.edgeCard p.edge : ℝ) = 2 := by
      rw [MatchingModel.edgeCard_eq_card,
        MatchingModel.card_ofSimpleGraph_edges G μ hμ_pos hμ_sum p.edge.2]
      norm_num
    have hfilt : Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge) = {p, flip p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hqe
        have hqv : q.vertex ∈ p.edge.1 := hqe ▸ q.mem
        rw [hspec.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hqv
        rcases hqv with hv | hv
        · exact Or.inl (MatchingModel.IncPair.ext hv hqe)
        · exact Or.inr (MatchingModel.IncPair.ext hv (hqe.trans hspec.1.symm))
      · rintro (rfl | rfl)
        · rfl
        · exact hspec.1
    have hpne : p ≠ flip p := fun h => hspec.2.1 (congrArg MatchingModel.IncPair.vertex h).symm
    have hedge : edgeRate ν p.edge = ν p + ν (flip p) := by
      rw [edgeRate_eq_sum, hfilt, Finset.sum_pair hpne]
    have hstrict := hνU p hpU
    rw [hedge, hcard2] at hstrict
    linarith
  have hsum_lt : ∑ p ∈ U, ν p < ∑ p ∈ U, ν (flip p) :=
    Finset.sum_lt_sum_of_nonempty hUne hlt
  have hLHS : ∑ p ∈ U, ν p = ∑ u ∈ I, μ u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := MatchingModel.IncPair.vertex) (t := I)
      (fun p hp => (Finset.mem_filter.1 hp).2)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hfilt : U.filter (fun p : M.IncPair => p.vertex = u) =
        Finset.univ.filter (fun p : M.IncPair => p.vertex = u) := by
      ext p
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hp; exact hp ▸ hu
    rw [hfilt, hν.sum_vertex u]
    exact congrFun (MatchingModel.ofSimpleGraph_arrivalRate G μ hμ_pos hμ_sum) u
  let NI : Finset V := Finset.univ.filter (fun v : V => ∃ u ∈ I, G.Adj u v)
  let W : Finset M.IncPair := Finset.univ.filter (fun q : M.IncPair => q.vertex ∈ NI)
  have hflip_inj : Function.Injective flip := by
    intro p₁ p₂ h
    have h1 := (graphFlip_spec G μ hμ_pos hμ_sum p₁).2.2.2.2
    have h2 := (graphFlip_spec G μ hμ_pos hμ_sum p₂).2.2.2.2
    rw [← h1, ← h2]
    exact congrArg flip h
  have hmaps : ∀ p ∈ U, flip p ∈ W := by
    intro p hpU
    have hspec := graphFlip_spec G μ hμ_pos hμ_sum p
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, p.vertex, (Finset.mem_filter.1 hpU).2, hspec.2.2.1⟩⟩
  have hRHS_le : ∑ p ∈ U, ν (flip p) ≤ ∑ v ∈ NI, μ v := by
    have h1 : ∑ p ∈ U, ν (flip p) = ∑ q ∈ U.image flip, ν q :=
      (Finset.sum_image fun _ _ _ _ h => hflip_inj h).symm
    have hsub : U.image flip ⊆ W := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨p, hpU, rfl⟩
      exact hmaps p hpU
    have h2 : ∑ q ∈ U.image flip, ν q ≤ ∑ q ∈ W, ν q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hν.nonneg q
    have h3 : ∑ q ∈ W, ν q = ∑ v ∈ NI, μ v := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := MatchingModel.IncPair.vertex) (t := NI)
        (fun q hq => (Finset.mem_filter.1 hq).2)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hfilt : W.filter (fun q : M.IncPair => q.vertex = v) =
          Finset.univ.filter (fun q : M.IncPair => q.vertex = v) := by
        ext q
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hq; exact hq ▸ hv
      rw [hfilt, hν.sum_vertex v]
      exact congrFun (MatchingModel.ofSimpleGraph_arrivalRate G μ hμ_pos hμ_sum) v
    linarith
  linarith

/-- Telescoping identity for a strictly increasing threshold sequence `t : Fin (k + 1) → ℝ` with
`t 0 = 0`. -/
private theorem sum_threshold_diffs {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0)
    (j : Fin (k + 1)) :
    ∑ i : Fin k, (if i.castSucc < j then t i.succ - t i.castSucc else 0) = t j := by
  induction j using Fin.induction with
  | zero =>
    simp only [Fin.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, ht0]
  | succ j ih =>
    have hsplit : ∀ i : Fin k,
        (if i.castSucc < j.succ then t i.succ - t i.castSucc else 0) =
        (if i.castSucc < j.castSucc then t i.succ - t i.castSucc else 0) +
        (if i = j then t i.succ - t i.castSucc else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij
        have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
        simp [hlt]
      · have hiff : i.castSucc < j.succ ↔ i.castSucc < j.castSucc := by
          constructor
          · intro h
            have hle : i.val ≤ j.val := Nat.lt_succ_iff.1 h
            exact lt_of_le_of_ne hle (fun heq => hij (Fin.castSucc_injective k heq))
          · intro h
            exact lt_trans h Fin.castSucc_lt_succ
        simp [hij, hiff]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
    simp

/-- Converse implication `NCond → IncCond` on a finite simple graph via threshold-set decomposition
of any dual separating vector `y` from `exists_dual_vector_of_not_inccond`. -/
theorem ncond_implies_inccond (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1)
    (hN : NCond G μ) : IncCond (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum) := by
  classical
  let M := MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum
  by_contra hnot
  obtain ⟨y, hy_ne, hy_edge, hy_mu⟩ := exists_dual_vector_of_not_inccond M hnot
  have hμ_eq : M.arrivalRate = μ := MatchingModel.ofSimpleGraph_arrivalRate G μ hμ_pos hμ_sum
  rw [hμ_eq] at hy_mu
  have hy_adj : ∀ u v : V, G.Adj u v → y u + y v ≤ 0 := by
    intro u v huv
    let e : M.Edge := ⟨{u, v},
      (MatchingModel.pair_mem_ofSimpleGraph_edges G μ hμ_pos hμ_sum).2 huv⟩
    have hsum := hy_edge e
    have hpair : ∑ w ∈ e.1, y w = y u + y v := Finset.sum_pair huv.ne
    linarith
  have hex_pos : ∃ u : V, 0 < y u := by
    by_contra hle
    push Not at hle
    have hex_neg : ∃ u₀ : V, y u₀ < 0 := by
      by_contra hge
      push Not at hge
      apply hy_ne
      funext u
      exact le_antisymm (hle u) (hge u)
    obtain ⟨u₀, hu₀⟩ := hex_neg
    have hsum_neg : ∑ u : V, y u * μ u < 0 := by
      calc
        ∑ u : V, y u * μ u < ∑ _u : V, (0 : ℝ) :=
          Finset.sum_lt_sum (fun u _ => mul_nonpos_of_nonpos_of_nonneg (hle u) (hμ_pos u).le)
            ⟨u₀, Finset.mem_univ u₀, mul_neg_of_neg_of_pos hu₀ (hμ_pos u₀)⟩
        _ = 0 := Finset.sum_const_zero
    linarith
  have hVne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨u, _⟩ := hex_pos
    exact ⟨u, Finset.mem_univ u⟩
  obtain ⟨vmax, _, hmax_ge⟩ := Finset.exists_max_image (Finset.univ : Finset V) y hVne
  let Mmax : ℝ := y vmax
  have hMmax_pos : 0 < Mmax := by
    obtain ⟨u, hu⟩ := hex_pos
    exact lt_of_lt_of_le hu (hmax_ge u (Finset.mem_univ u))
  -- Build the sorted threshold grid `0 = t 0 < t 1 < ... < t k = Mmax`.
  let vals : Finset ℝ :=
    (({0} : Finset ℝ) ∪ Finset.univ.image (fun v : V => |y v|)).filter (· ≤ Mmax)
  have h0_mem : (0 : ℝ) ∈ vals :=
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_singleton_self 0), hMmax_pos.le⟩
  have hM_mem : Mmax ∈ vals := by
    refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, le_rfl⟩
    refine Finset.mem_image.2 ⟨vmax, Finset.mem_univ vmax, abs_of_pos hMmax_pos⟩
  have hcard_ge2 : 2 ≤ vals.card := by
    have hsub : ({0, Mmax} : Finset ℝ) ⊆ vals := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h0_mem
      · rw [Finset.mem_singleton.1 hx]; exact hM_mem
    have h2 : ({0, Mmax} : Finset ℝ).card = 2 := Finset.card_pair hMmax_pos.ne
    exact h2 ▸ Finset.card_le_card hsub
  let k : ℕ := vals.card - 1
  have hk_pos : 0 < k := by omega
  have hcard : vals.card = k + 1 := by omega
  let eIso : Fin (k + 1) ≃o vals := vals.orderIsoOfFin hcard
  let t : Fin (k + 1) → ℝ := fun i => (eIso i : ℝ)
  have ht_mono : StrictMono t := fun i j hij => eIso.strictMono hij
  have ht_nonneg : ∀ x ∈ vals, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_filter.1 hx).1 with h0 | himg
    · rw [Finset.mem_singleton.1 h0]
    · rcases Finset.mem_image.1 himg with ⟨v, _, rfl⟩
      exact abs_nonneg _
  have ht_le_M : ∀ x ∈ vals, x ≤ Mmax := fun x hx => (Finset.mem_filter.1 hx).2
  have ht0 : t 0 = 0 := by
    have hge : 0 ≤ t 0 := ht_nonneg _ (eIso 0).2
    let j0 : Fin (k + 1) := eIso.symm ⟨0, h0_mem⟩
    have hle : t 0 ≤ t j0 := ht_mono.monotone (Fin.zero_le j0)
    have hj0 : t j0 = 0 := congrArg Subtype.val (eIso.apply_symm_apply ⟨0, h0_mem⟩)
    linarith
  have htlast : t (Fin.last k) = Mmax := by
    have hle : t (Fin.last k) ≤ Mmax := ht_le_M _ (eIso (Fin.last k)).2
    let jM : Fin (k + 1) := eIso.symm ⟨Mmax, hM_mem⟩
    have hge : t jM ≤ t (Fin.last k) := ht_mono.monotone (Fin.le_last jM)
    have hjM : t jM = Mmax := congrArg Subtype.val (eIso.apply_symm_apply ⟨Mmax, hM_mem⟩)
    linarith
  -- Per-vertex layer bound `y v ≤ ∑_i Δt_i (1_{t_i < y_v} - 1_{y_v ≤ -t_{i+1}})`.
  have hv_bound : ∀ v : V,
      y v ≤ (∑ i : Fin k, (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0)) -
        (∑ i : Fin k, (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0)) := by
    intro v
    by_cases hypos : 0 < y v
    · have hmem : y v ∈ vals := by
        refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, hmax_ge v (Finset.mem_univ v)⟩
        exact Finset.mem_image.2 ⟨v, Finset.mem_univ v, abs_of_pos hypos⟩
      let jv : Fin (k + 1) := eIso.symm ⟨y v, hmem⟩
      have hjv : t jv = y v := congrArg Subtype.val (eIso.apply_symm_apply ⟨y v, hmem⟩)
      have hpos_sum :
          ∑ i : Fin k, (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0) = y v := by
        have hrew : ∀ i : Fin k,
            (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0) =
            if i.castSucc < jv then t i.succ - t i.castSucc else 0 := by
          intro i
          have hiff : t i.castSucc < y v ↔ i.castSucc < jv := by
            rw [← hjv, ht_mono.lt_iff_lt]
          by_cases h : i.castSucc < jv
          · simp [h, hiff.2 h]
          · simp [h, mt hiff.1 h]
        simp_rw [hrew]
        rw [sum_threshold_diffs t ht0 jv, hjv]
      have hneg_sum :
          ∑ i : Fin k, (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hti : 0 ≤ t i.succ := ht_nonneg _ (eIso i.succ).2
        have hnot : ¬(y v ≤ -t i.succ) := by linarith
        simp [hnot]
      rw [hpos_sum, hneg_sum, sub_zero]
    · push Not at hypos
      have hpos_sum :
          ∑ i : Fin k, (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hti : 0 ≤ t i.castSucc := ht_nonneg _ (eIso i.castSucc).2
        have hnot : ¬(t i.castSucc < y v) := by linarith
        simp [hnot]
      have hneg_le :
          ∑ i : Fin k, (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) ≤ -y v := by
        by_cases hcap : -y v ≤ Mmax
        · have hmem : -y v ∈ vals := by
            refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, hcap⟩
            exact Finset.mem_image.2 ⟨v, Finset.mem_univ v, abs_of_nonpos hypos⟩
          let jv : Fin (k + 1) := eIso.symm ⟨-y v, hmem⟩
          have hjv : t jv = -y v := congrArg Subtype.val (eIso.apply_symm_apply ⟨-y v, hmem⟩)
          have hrew : ∀ i : Fin k,
              (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) =
              if i.castSucc < jv then t i.succ - t i.castSucc else 0 := by
            intro i
            have hiff : y v ≤ -t i.succ ↔ i.castSucc < jv := by
              have h1 : y v ≤ -t i.succ ↔ t i.succ ≤ t jv := by
                rw [hjv]; constructor <;> intro h <;> linarith
              rw [h1, ht_mono.le_iff_le]
              exact ⟨fun h => Nat.lt_of_succ_le h, fun h => Nat.succ_le_of_lt h⟩
            by_cases h : i.castSucc < jv
            · simp [h, hiff.2 h]
            · simp [h, mt hiff.1 h]
          simp_rw [hrew]
          rw [sum_threshold_diffs t ht0 jv, hjv]
        · push Not at hcap
          have hrew : ∀ i : Fin k,
              (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) =
              if i.castSucc < Fin.last k then t i.succ - t i.castSucc else 0 := by
            intro i
            have hle : t i.succ ≤ Mmax := ht_le_M _ (eIso i.succ).2
            have hy : y v ≤ -t i.succ := by linarith
            have hlt : i.castSucc < Fin.last k := i.isLt
            simp [hy, hlt]
          simp_rw [hrew]
          rw [sum_threshold_diffs t ht0 (Fin.last k), htlast]
          linarith
      rw [hpos_sum]
      linarith
  -- Multiply by `μ v > 0`, sum over `v : V`, and swap sums to apply `NCond` on each layer.
  have hsum_le :
      ∑ v : V, y v * μ v ≤
      ∑ i : Fin k, (t i.succ - t i.castSucc) *
        ((∑ v ∈ Finset.univ.filter (fun v : V => t i.castSucc < y v), μ v) -
         (∑ v ∈ Finset.univ.filter (fun v : V => y v ≤ -t i.succ), μ v)) := by
    have h1 :
        ∑ v : V, y v * μ v ≤
        ∑ v : V, ((∑ i : Fin k, (t i.succ - t i.castSucc) *
            (if t i.castSucc < y v then 1 else 0)) * μ v -
          (∑ i : Fin k, (t i.succ - t i.castSucc) *
            (if y v ≤ -t i.succ then 1 else 0)) * μ v) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have := mul_le_mul_of_nonneg_right (hv_bound v) (hμ_pos v).le
      linarith
    have h2 :
        ∑ v : V, ((∑ i : Fin k, (t i.succ - t i.castSucc) *
            (if t i.castSucc < y v then 1 else 0)) * μ v -
          (∑ i : Fin k, (t i.succ - t i.castSucc) *
            (if y v ≤ -t i.succ then 1 else 0)) * μ v) =
        ∑ i : Fin k, (t i.succ - t i.castSucc) *
          ((∑ v ∈ Finset.univ.filter (fun v : V => t i.castSucc < y v), μ v) -
           (∑ v ∈ Finset.univ.filter (fun v : V => y v ≤ -t i.succ), μ v)) := by
      rw [Finset.sum_sub_distrib]
      simp_rw [Finset.sum_mul]
      have hcomm1 :
          ∑ v : V, ∑ i : Fin k,
            (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0) * μ v =
          ∑ i : Fin k, ∑ v : V,
            (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0) * μ v :=
        Finset.sum_comm
      have hcomm2 :
          ∑ v : V, ∑ i : Fin k,
            (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) * μ v =
          ∑ i : Fin k, ∑ v : V,
            (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) * μ v :=
        Finset.sum_comm
      rw [hcomm1, hcomm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hA : ∑ v : V, (t i.succ - t i.castSucc) * (if t i.castSucc < y v then 1 else 0) * μ v =
          (t i.succ - t i.castSucc) *
            ∑ v ∈ Finset.univ.filter (fun v : V => t i.castSucc < y v), μ v := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hB : ∑ v : V, (t i.succ - t i.castSucc) * (if y v ≤ -t i.succ then 1 else 0) * μ v =
          (t i.succ - t i.castSucc) *
            ∑ v ∈ Finset.univ.filter (fun v : V => y v ≤ -t i.succ), μ v := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hA, hB, mul_sub]
    linarith
  -- Every layer term is strictly negative by `NCond`.
  have hlayer_neg : ∀ i : Fin k,
      (t i.succ - t i.castSucc) *
        ((∑ v ∈ Finset.univ.filter (fun v : V => t i.castSucc < y v), μ v) -
         (∑ v ∈ Finset.univ.filter (fun v : V => y v ≤ -t i.succ), μ v)) < 0 := by
    intro i
    let Ii : Finset V := Finset.univ.filter (fun v : V => t i.castSucc < y v)
    have hIi_ne : Ii.Nonempty := by
      refine ⟨vmax, Finset.mem_filter.2 ⟨Finset.mem_univ vmax, ?_⟩⟩
      have hlt : t i.castSucc < t (Fin.last k) := ht_mono i.isLt
      rwa [htlast] at hlt
    have hIi_ind : G.IsIndepSet (Ii : Set V) := by
      intro u hu v hv _ huv
      have hu' : t i.castSucc < y u := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      have hv' : t i.castSucc < y v := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      have hti : 0 ≤ t i.castSucc := ht_nonneg _ (eIso i.castSucc).2
      linarith [hy_adj u v huv]
    have hN_sub :
        Finset.univ.filter (fun w : V => ∃ u ∈ Ii, G.Adj u w) ⊆
        Finset.univ.filter (fun w : V => y w ≤ -t i.succ) := by
      intro w hw
      rcases (Finset.mem_filter.1 hw).2 with ⟨u, huIi, huw⟩
      have hu_gt : t i.castSucc < y u := (Finset.mem_filter.1 huIi).2
      have hti : 0 ≤ t i.castSucc := ht_nonneg _ (eIso i.castSucc).2
      have hu_pos : 0 < y u := lt_of_le_of_lt hti hu_gt
      have hu_mem : y u ∈ vals := by
        refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, hmax_ge u (Finset.mem_univ u)⟩
        exact Finset.mem_image.2 ⟨u, Finset.mem_univ u, abs_of_pos hu_pos⟩
      let ju : Fin (k + 1) := eIso.symm ⟨y u, hu_mem⟩
      have hju : t ju = y u := congrArg Subtype.val (eIso.apply_symm_apply ⟨y u, hu_mem⟩)
      have hlt_idx : i.castSucc < ju := ht_mono.lt_iff_lt.1 (hju.symm ▸ hu_gt)
      have hsucc_le : i.succ ≤ ju := Nat.succ_le_of_lt hlt_idx
      have htsucc_le : t i.succ ≤ y u := hju ▸ ht_mono.monotone hsucc_le
      exact Finset.mem_filter.2 ⟨Finset.mem_univ w, by linarith [hy_adj u w huw]⟩
    have hNC := (nCond_iff G μ).1 hN Ii hIi_ne hIi_ind
    have hsub_sum :
        ∑ w ∈ Finset.univ.filter (fun w : V => ∃ u ∈ Ii, G.Adj u w), μ w ≤
        ∑ w ∈ Finset.univ.filter (fun w : V => y w ≤ -t i.succ), μ w :=
      Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun w _ _ => (hμ_pos w).le
    have hdt : 0 < t i.succ - t i.castSucc := sub_pos.2 (ht_mono Fin.castSucc_lt_succ)
    exact mul_neg_of_pos_of_neg hdt (by linarith)
  have hFin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  have hsum_neg :
      ∑ i : Fin k, (t i.succ - t i.castSucc) *
        ((∑ v ∈ Finset.univ.filter (fun v : V => t i.castSucc < y v), μ v) -
         (∑ v ∈ Finset.univ.filter (fun v : V => y v ≤ -t i.succ), μ v)) < 0 := by
    calc
      ∑ i : Fin k, (t i.succ - t i.castSucc) *
          ((∑ v ∈ Finset.univ.filter (fun v : V => t i.castSucc < y v), μ v) -
           (∑ v ∈ Finset.univ.filter (fun v : V => y v ≤ -t i.succ), μ v))
          < ∑ _i : Fin k, (0 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hFin_ne fun i _ => hlayer_neg i
      _ = 0 := Finset.sum_const_zero
  linarith

/-- **Lemma 6.1 (`main.tex:754-800`)**: for any finite simple graph `G`, `NCOND` and `(eq:onlcond)`
are equivalent. -/
theorem lemma_ncond_iff_onlcond (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1) :
    OnlCond (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum) ↔ NCond G μ :=
  ⟨onlcond_implies_ncond G μ hμ_pos hμ_sum, fun hN =>
    lemma_inccond_implies_onlcond _ (ncond_implies_inccond G μ hμ_pos hμ_sum hN)⟩

/-- **Proposition 5.1 (`main.tex:628-630`)**: a graph matching model `(G, μ)` is stabilizable if
and only if `(eq:inccond)` holds, and equivalently if and only if `NCOND` holds. -/
theorem proposition_graph_stabilizable_iff_inccond (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1) :
    (IsStabilizable (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum) ↔
      IncCond (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum)) ∧
    (IsStabilizable (MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum) ↔ NCond G μ) := by
  let M := MatchingModel.ofSimpleGraph G μ hμ_pos hμ_sum
  have h1 : IsStabilizable M ↔ IncCond M :=
    (theorem_necessity_and_sufficiency_of_gencond M).1.trans
      (theorem_equivalence_onlcond_gencond_inccond M).2.1
  have h2 : IsStabilizable M ↔ NCond G μ :=
    h1.trans ((theorem_equivalence_onlcond_gencond_inccond M).2.2.symm.trans
      (lemma_ncond_iff_onlcond G μ hμ_pos hμ_sum))
  exact ⟨h1, h2⟩

end GraphCriteria

/-! ### Unconditional non-degenerate intended-domain witnesses -/

/-- Complete triangle graph `K_3` with uniform arrival rates `(1/3, 1/3, 1/3)` as a
`MatchingModel (Fin 3)`. -/
noncomputable def k3Model : MatchingModel (Fin 3) :=
  MatchingModel.ofSimpleGraph (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ) / 3)
    (fun _ => by norm_num) (by norm_num)

/-- Unconditional non-degenerate graph witness on `K_3`: `NCOND`, `(eq:inccond)`, `(eq:onlcond)`,
`(eq:gencond)`, `IsOnlineStabilizable`, `IsStabilizable`, and `L_+`-MaxWeight positive recurrence
all hold simultaneously. -/
theorem k3Model_witness :
    NCond (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ) / 3) ∧
    IncCond k3Model ∧ OnlCond k3Model ∧ GenCond k3Model ∧
    IsOnlineStabilizable k3Model ∧ IsStabilizable k3Model ∧
    ∃ hcov : ∀ v : Fin 3, ∃ p : k3Model.IncPair, p.vertex = v,
      (lplusMaxWeightKernel k3Model hcov).IsPositiveRecurrent 0 := by
  have hN : NCond (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ) / 3) := by
    rw [nCond_iff]
    intro I hIne hIind
    obtain ⟨u, hu⟩ := hIne
    have hIeq : I = {u} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        by_contra hne
        exact hIind hw hu hne hne
      · rintro rfl; exact hu
    refine lt_of_eq_of_lt
      (show ∑ _a ∈ I, ((1 : ℝ) / 3) = 1 / 3 by rw [hIeq, Finset.sum_singleton]) ?_
    refine lt_of_lt_of_eq
      (show ((1 : ℝ) / 3) < ∑ _v ∈ Finset.univ.erase u, ((1 : ℝ) / 3) by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u)]; norm_num) ?_
    exact Finset.sum_congr (by ext v; simp [hIeq, eq_comm]) fun _ _ => rfl
  have hOnl : OnlCond k3Model := (lemma_ncond_iff_onlcond _ _ _ _).2 hN
  have hEq := theorem_equivalence_onlcond_gencond_inccond k3Model
  have hGen : GenCond k3Model := hEq.1.1 hOnl
  have hInc : IncCond k3Model := hEq.2.2.1 hOnl
  have hOnlStab : IsOnlineStabilizable k3Model :=
    (theorem_necessity_and_sufficiency_of_onlcond k3Model).1.2 hOnl
  have hStab : IsStabilizable k3Model :=
    (theorem_necessity_and_sufficiency_of_gencond k3Model).1.2 hGen
  have hcard2 : ∀ e : k3Model.Edge, 2 ≤ k3Model.edgeCard e := fun e => by
    rw [MatchingModel.edgeCard_eq_card]
    exact (MatchingModel.card_ofSimpleGraph_edges _ _ _ _ e.2).ge
  have hMW := (lplusMaxWeight_isPositiveRecurrent_and_stabilizes k3Model hOnl hcard2).1
  exact ⟨hN, hInc, hOnl, hGen, hOnlStab, hStab, exists_incPair_of_onlcond k3Model hOnl, hMW⟩

/-- Complete `3`-uniform hypergraph `K_4^{(3)}` on `Fin 4` with uniform arrival rates
`(1/4, 1/4, 1/4, 1/4)`. Every hyperedge has cardinality `3` (a proper non-graph hypergraph). -/
noncomputable def k4ThreeUniformModel : MatchingModel (Fin 4) where
  edges := (Finset.univ : Finset (Fin 4)).powersetCard 3
  nonempty_edges e he := by
    have hcard : e.card = 3 := (Finset.mem_powersetCard.1 he).2
    exact Finset.card_pos.1 (by omega)
  arrivalRate := fun _ => (1 : ℝ) / 4
  arrivalRate_pos := fun _ => by norm_num
  arrivalRate_sum := by norm_num

/-- Unconditional non-degenerate `3`-uniform hypergraph witness on `K_4^{(3)}`: every hyperedge
has size `3`, and `(eq:inccond)`, `(eq:onlcond)`, `(eq:gencond)`, `IsOnlineStabilizable`,
`IsStabilizable`, and `L_+`-MaxWeight positive recurrence all hold simultaneously. -/
theorem k4ThreeUniformModel_witness :
    (∀ e : k4ThreeUniformModel.Edge, k4ThreeUniformModel.edgeCard e = 3) ∧
    IncCond k4ThreeUniformModel ∧ OnlCond k4ThreeUniformModel ∧ GenCond k4ThreeUniformModel ∧
    IsOnlineStabilizable k4ThreeUniformModel ∧ IsStabilizable k4ThreeUniformModel ∧
    ∃ hcov : ∀ v : Fin 4, ∃ p : k4ThreeUniformModel.IncPair, p.vertex = v,
      (lplusMaxWeightKernel k4ThreeUniformModel hcov).IsPositiveRecurrent 0 := by
  have hcard3 : ∀ e : k4ThreeUniformModel.Edge, k4ThreeUniformModel.edgeCard e = 3 := fun e => by
    rw [MatchingModel.edgeCard_eq_card]
    exact (Finset.mem_powersetCard.1 e.2).2
  have hsolve : ∀ w : Fin 4 → ℝ,
      let lam : k4ThreeUniformModel.Edge → ℝ := fun e =>
        (∑ v : Fin 4, w v) / 3 - ∑ v ∈ Finset.univ \ e.1, w v
      k4ThreeUniformModel.incidenceMatrix.mulVec lam = w := by
    intro w lam
    funext u
    rw [k4ThreeUniformModel.incidenceMatrix_mulVec]
    -- Every edge containing `u` is `Finset.univ.erase v` for a unique `v ≠ u`.
    let mkEdge : ∀ v : Fin 4, k4ThreeUniformModel.Edge := fun v =>
      ⟨Finset.univ.erase v, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]⟩⟩
    have hbij :
        ∑ e ∈ Finset.univ.filter (fun e : k4ThreeUniformModel.Edge => u ∈ e.1), lam e =
        ∑ v ∈ Finset.univ.erase u, lam (mkEdge v) := by
      symm
      refine Finset.sum_nbij mkEdge ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hv).symm, Finset.mem_univ u⟩⟩
      · intro v₁ _ v₂ _ heq
        have hs : Finset.univ.erase v₁ = Finset.univ.erase v₂ := congrArg Subtype.val heq
        by_contra hne
        have hv₂ : v₂ ∈ Finset.univ.erase v₁ := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
        rw [hs] at hv₂
        exact (Finset.mem_erase.1 hv₂).1 rfl
      · intro e he
        have hcard : (Finset.univ \ e.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
            (Finset.mem_powersetCard.1 e.2).2]
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
        have hv_notin : v ∉ e.1 :=
          (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).2
        have hvu : v ≠ u := fun h => hv_notin (h ▸ (Finset.mem_filter.1 he).2)
        refine ⟨v, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hvu, Finset.mem_univ v⟩), ?_⟩
        apply Subtype.ext
        ext x
        simp only [mkEdge, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hxne
          by_contra hxe
          have hmem : x ∈ Finset.univ \ e.1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxe⟩
          rw [hv, Finset.mem_singleton] at hmem
          exact hxne hmem
        · intro hxe hxv
          exact hv_notin (hxv ▸ hxe)
    rw [hbij]
    have hterm : ∀ v ∈ Finset.univ.erase u, lam (mkEdge v) = (∑ x : Fin 4, w x) / 3 - w v := by
      intro v _
      have hsdiff : Finset.univ \ (mkEdge v).1 = {v} := by
        ext x
        simp [mkEdge]
      simp only [lam, hsdiff, Finset.sum_singleton]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, nsmul_eq_mul]
    have herase := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u)
    norm_num
    linarith
  have hInc : IncCond k4ThreeUniformModel := by
    rw [incCond_iff]
    refine ⟨fun w => ⟨fun e => (∑ v : Fin 4, w v) / 3 - ∑ v ∈ Finset.univ \ e.1, w v, hsolve w⟩,
      fun _ => (1 : ℝ) / 12, fun _ => by norm_num, ?_⟩
    have h1 := hsolve k4ThreeUniformModel.arrivalRate
    have hlam_eq : (fun e : k4ThreeUniformModel.Edge =>
        (∑ v : Fin 4, k4ThreeUniformModel.arrivalRate v) / 3 -
          ∑ v ∈ Finset.univ \ e.1, k4ThreeUniformModel.arrivalRate v) =
        fun _ => (1 : ℝ) / 12 := by
      funext e
      have hcard : (Finset.univ \ e.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          (Finset.mem_powersetCard.1 e.2).2]
      have har : ∀ v : Fin 4, k4ThreeUniformModel.arrivalRate v = 1 / 4 := fun _ => rfl
      simp_rw [har]
      rw [Finset.sum_const, Finset.sum_const, hcard, Finset.card_fin]
      norm_num
    change k4ThreeUniformModel.incidenceMatrix.mulVec (fun e =>
        (∑ v : Fin 4, k4ThreeUniformModel.arrivalRate v) / 3 -
          ∑ v ∈ Finset.univ \ e.1, k4ThreeUniformModel.arrivalRate v) =
      k4ThreeUniformModel.arrivalRate at h1
    rw [hlam_eq] at h1
    exact h1
  have hEq := theorem_equivalence_onlcond_gencond_inccond k4ThreeUniformModel
  have hOnl : OnlCond k4ThreeUniformModel := hEq.2.2.2 hInc
  have hGen : GenCond k4ThreeUniformModel := hEq.1.1 hOnl
  have hOnlStab : IsOnlineStabilizable k4ThreeUniformModel :=
    (theorem_necessity_and_sufficiency_of_onlcond k4ThreeUniformModel).1.2 hOnl
  have hStab : IsStabilizable k4ThreeUniformModel :=
    (theorem_necessity_and_sufficiency_of_gencond k4ThreeUniformModel).1.2 hGen
  have hcard2 : ∀ e : k4ThreeUniformModel.Edge, 2 ≤ k4ThreeUniformModel.edgeCard e := fun e => by
    rw [hcard3 e]; omega
  have hMW := (lplusMaxWeight_isPositiveRecurrent_and_stabilizes k4ThreeUniformModel hOnl hcard2).1
  exact ⟨hcard3, hInc, hOnl, hGen, hOnlStab, hStab,
    exists_incPair_of_onlcond k4ThreeUniformModel hOnl, hMW⟩

/-! ### Compiling counterexamples for two compiled-source discrepancies -/

/-- **Counterexample 1a (literal Definition 4.1, `main.tex:494-503`)**: for EVERY `MatchingModel V`,
no reassignment rate satisfies the literal per-vertex normalization
`∑_{e, e' ∋ v} γ_{v, e, e'} = 1` at the empty support `U = ∅`, because every triple vanishes outside
`U = ∅` while `V` is nonempty. -/
theorem counterexample_literal_reassignment_rate_empty {V : Type u} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) : ¬∃ γ : ReassignTriple M → ℝ, IsLiteralReassignmentRate M ∅ γ := by
  rintro ⟨γ, hγ⟩
  rcases (isLiteralReassignmentRate_iff M ∅ γ).1 hγ with ⟨_, hout, hsum⟩
  obtain ⟨v⟩ := M.nonempty_vertex
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.vertex = v), γ t = 0 :=
    Finset.sum_eq_zero fun t _ => hout t (Finset.notMem_empty _)
  linarith [hsum v]

/-- **Counterexample 1b (literal `(eq:gencond)`, `main.tex:541-548`)**: under literal Definition
4.1, `LiteralGenCond M` is FALSE for EVERY `MatchingModel V` (in particular, `k3Model` is
stabilizable yet fails `LiteralGenCond`). -/
theorem counterexample_literal_gencond {V : Type u} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) : ¬LiteralGenCond M := by
  intro hLit
  obtain ⟨_, γ, _, _, hγ, _⟩ := (literalGenCond_iff M).1 hLit ∅ (isSupport_empty M)
  exact counterexample_literal_reassignment_rate_empty M ⟨γ, hγ⟩

/-- Concrete specialization of `counterexample_literal_gencond`: `k3Model` is stabilizable yet fails
the literal `LiteralGenCond`. -/
theorem k3Model_stabilizable_not_literal_gencond :
    IsStabilizable k3Model ∧ ¬LiteralGenCond k3Model :=
  ⟨k3Model_witness.2.2.2.2.2.1, counterexample_literal_gencond k3Model⟩

/-- Counterexample hypergraph model with singleton hyperedges (`main.tex:133`):
`V = Fin 4`, `E = {{1}, {2}, {3}, {0, 1, 2, 3}}`, and `μ = (1/10, 3/10, 3/10, 3/10)`. -/
noncomputable def singletonCounterexampleModel : MatchingModel (Fin 4) where
  edges := {{1}, {2}, {3}, Finset.univ}
  nonempty_edges e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨1, Finset.mem_singleton_self 1⟩
    · exact ⟨2, Finset.mem_singleton_self 2⟩
    · exact ⟨3, Finset.mem_singleton_self 3⟩
    · exact ⟨0, Finset.mem_univ 0⟩
  arrivalRate := fun v => if v = 0 then (1 : ℝ) / 10 else (3 : ℝ) / 10
  arrivalRate_pos := fun v => by split_ifs <;> norm_num
  arrivalRate_sum := by
    rw [Fin.sum_univ_four]
    norm_num

/-- **Counterexample 2 (`L_+`-MaxWeight with singleton hyperedges, `main.tex:133, 472-480,
598-605`)**: `singletonCounterexampleModel` satisfies `(eq:inccond)`, `(eq:onlcond)`,
`IsOnlineStabilizable`, and `IsStabilizable`, yet its `L_+`-MaxWeight Markov chain is transient at
`0` (hence NOT positive recurrent at `0`), demonstrating sharpness of the `∀ e, 2 ≤ |e|` condition
in `theorem_necessity_and_sufficiency_of_onlcond` and
`theorem_necessity_and_sufficiency_of_gencond`. -/
theorem counterexample_lplusMaxWeight_singleton_edge :
    IncCond singletonCounterexampleModel ∧
    OnlCond singletonCounterexampleModel ∧
    IsOnlineStabilizable singletonCounterexampleModel ∧
    IsStabilizable singletonCounterexampleModel ∧
    ∃ hcov : ∀ v : Fin 4, ∃ p : singletonCounterexampleModel.IncPair, p.vertex = v,
      (lplusMaxWeightKernel singletonCounterexampleModel hcov).IsTransient 0 ∧
      ¬(lplusMaxWeightKernel singletonCounterexampleModel hcov).IsPositiveRecurrent 0 := by
  let M := singletonCounterexampleModel
  let e1 : M.Edge := ⟨{1}, by simp [M, singletonCounterexampleModel]⟩
  let e2 : M.Edge := ⟨{2}, by simp [M, singletonCounterexampleModel]⟩
  let e3 : M.Edge := ⟨{3}, by simp [M, singletonCounterexampleModel]⟩
  let e4 : M.Edge := ⟨Finset.univ, by simp [M, singletonCounterexampleModel]⟩
  have hedge_cases : ∀ e : M.Edge, e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
    intro e
    have he := e.2
    simp only [M, singletonCounterexampleModel, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hfilt0 : Finset.univ.filter (fun e : M.Edge => (0 : Fin 4) ∈ e.1) = {e4} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hedge_cases e with rfl | rfl | rfl | rfl <;> decide
  have hfilt1 : Finset.univ.filter (fun e : M.Edge => (1 : Fin 4) ∈ e.1) = {e1, e4} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases hedge_cases e with rfl | rfl | rfl | rfl <;> decide
  have hfilt2 : Finset.univ.filter (fun e : M.Edge => (2 : Fin 4) ∈ e.1) = {e2, e4} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases hedge_cases e with rfl | rfl | rfl | rfl <;> decide
  have hfilt3 : Finset.univ.filter (fun e : M.Edge => (3 : Fin 4) ∈ e.1) = {e3, e4} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases hedge_cases e with rfl | rfl | rfl | rfl <;> decide
  have h14 : e1 ≠ e4 := by decide
  have h24 : e2 ≠ e4 := by decide
  have h34 : e3 ≠ e4 := by decide
  have hInc : IncCond M := by
    rw [incCond_iff]
    constructor
    · intro w
      let x : M.Edge → ℝ := fun e =>
        if e = e4 then w 0 else if e = e1 then w 1 - w 0 else if e = e2 then w 2 - w 0
        else w 3 - w 0
      refine ⟨x, ?_⟩
      change M.incidenceMatrix.mulVec x = w
      funext v
      rw [M.incidenceMatrix_mulVec]
      have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
      rcases hv4 with rfl | rfl | rfl | rfl
      · rw [hfilt0, Finset.sum_singleton]; dsimp only [x]; rw [ite_eq_left rfl]
      · rw [hfilt1, Finset.sum_pair h14]
        dsimp only [x]; rw [ite_eq_right h14, ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [hfilt2, Finset.sum_pair h24]
        dsimp only [x]
        rw [ite_eq_right h24, ite_eq_right (by decide : e2 ≠ e1), ite_eq_left rfl,
          ite_eq_left rfl]; ring
      · rw [hfilt3, Finset.sum_pair h34]
        dsimp only [x]
        rw [ite_eq_right h34, ite_eq_right (by decide : e3 ≠ e1),
          ite_eq_right (by decide : e3 ≠ e2), ite_eq_left rfl]; ring
    · let lam : M.Edge → ℝ := fun e => if e = e4 then (1 : ℝ) / 10 else (2 : ℝ) / 10
      refine ⟨lam, fun e => by dsimp [lam]; split_ifs <;> norm_num, ?_⟩
      funext v
      rw [M.incidenceMatrix_mulVec]
      have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
      rcases hv4 with rfl | rfl | rfl | rfl
      · rw [hfilt0, Finset.sum_singleton]
        dsimp only [lam]; rw [ite_eq_left rfl]; simp [M, singletonCounterexampleModel]
      · rw [hfilt1, Finset.sum_pair h14]
        dsimp only [lam]; rw [ite_eq_right h14, ite_eq_left rfl]
        simp [M, singletonCounterexampleModel]; norm_num
      · rw [hfilt2, Finset.sum_pair h24]
        dsimp only [lam]; rw [ite_eq_right h24, ite_eq_left rfl]
        simp [M, singletonCounterexampleModel]; norm_num
      · rw [hfilt3, Finset.sum_pair h34]
        dsimp only [lam]; rw [ite_eq_right h34, ite_eq_left rfl]
        simp [M, singletonCounterexampleModel]; norm_num
  have hEq := theorem_equivalence_onlcond_gencond_inccond M
  have hOnl : OnlCond M := hEq.2.2.2 hInc
  have hOnlStab : IsOnlineStabilizable M :=
    (theorem_necessity_and_sufficiency_of_onlcond M).1.2 hOnl
  have hStab : IsStabilizable M := isStabilizable_of_isOnlineStabilizable M hOnlStab
  let hcov := exists_incPair_of_onlcond M hOnl
  let κ := lplusMaxWeightKernel M hcov
  -- Define the `e4`-incidence pairs `pOf v = (v, e4)` and singleton pairs `s1, s2, s3`.
  let pOf : Fin 4 → M.IncPair := fun v => ⟨v, e4, Finset.mem_univ v⟩
  let s1 : M.IncPair := ⟨1, e1, Finset.mem_singleton_self 1⟩
  let s2 : M.IncPair := ⟨2, e2, Finset.mem_singleton_self 2⟩
  let s3 : M.IncPair := ⟨3, e3, Finset.mem_singleton_self 3⟩
  have hcard_e4 : M.edgeCard e4 = 4 := by
    rw [MatchingModel.edgeCard_eq_card]; decide
  have hcard_e1 : M.edgeCard e1 = 1 := by
    rw [MatchingModel.edgeCard_eq_card]; decide
  have hcard_e2 : M.edgeCard e2 = 1 := by
    rw [MatchingModel.edgeCard_eq_card]; decide
  have hcard_e3 : M.edgeCard e3 = 1 := by
    rw [MatchingModel.edgeCard_eq_card]; decide
  have hsingleton_zero : ∀ (c : ReducedState M) (p : M.IncPair), M.edgeCard p.edge = 1 →
      c.count p = 0 ∧ c.edgeSum p.edge = 0 ∧
      lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c = 0 ∧ c.assignStep p = c := by
    intro c p hcard1
    have hzero : c.count p = 0 := by
      obtain ⟨w, hw, hcw⟩ := c.exists_zero p.edge
      have hcard' : p.edge.1.card = 1 := by rw [← MatchingModel.edgeCard_eq_card, hcard1]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard'
      have hwp : w = p.vertex := by
        have h1 : w = a := Finset.mem_singleton.1 (ha ▸ hw)
        have h2 : p.vertex = a := Finset.mem_singleton.1 (ha ▸ p.mem)
        exact h1.trans h2.symm
      have hpeq : (⟨w, p.edge, hw⟩ : M.IncPair) = p := MatchingModel.IncPair.ext hwp rfl
      exact hpeq ▸ hcw
    have hfilt : Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hqe
        have hcard' : p.edge.1.card = 1 := by rw [← MatchingModel.edgeCard_eq_card, hcard1]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard'
        have hqv : q.vertex = p.vertex := by
          have h1 : q.vertex = a := Finset.mem_singleton.1 (ha ▸ hqe ▸ q.mem)
          have h2 : p.vertex = a := Finset.mem_singleton.1 (ha ▸ p.mem)
          exact h1.trans h2.symm
        exact MatchingModel.IncPair.ext hqv hqe
      · rintro rfl; rfl
    have hesum : c.edgeSum p.edge = 0 := by
      rw [ReducedState.edgeSum_eq_sum, hfilt, Finset.sum_singleton, hzero]
    have hdL : lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c = 0 := by
      rw [lyapunovPlusState_assignStep, hcard1, hzero, hesum]
      norm_num
    have hstep : c.assignStep p = c := by
      ext q
      rw [c.assignStep_count p q]
      by_cases hqe : q.edge = p.edge
      · have hqp : q = p := by
          have hmem : q ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = p.edge) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ q, hqe⟩
          rw [hfilt, Finset.mem_singleton] at hmem
          exact hmem
        subst q
        have hflag_le := c.assignMatchFlag_le_one p
        have hflag_eq : c.assignMatchFlag p = 1 := by
          by_contra hne1
          have hf0 : c.assignMatchFlag p = 0 := by omega
          obtain ⟨w, hw, hcw⟩ := (c.assignStep p).exists_zero p.edge
          have hcard' : p.edge.1.card = 1 := by rw [← MatchingModel.edgeCard_eq_card, hcard1]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard'
          have hwp : w = p.vertex := by
            have h1 : w = a := Finset.mem_singleton.1 (ha ▸ hw)
            have h2 : p.vertex = a := Finset.mem_singleton.1 (ha ▸ p.mem)
            exact h1.trans h2.symm
          have hpeq : (⟨w, p.edge, hw⟩ : M.IncPair) = p := MatchingModel.IncPair.ext hwp rfl
          rw [hpeq, c.assignStep_count p p] at hcw
          simp [hzero, hf0] at hcw
        simp [hzero, hflag_eq]
      · simp [hqe, show q ≠ p from fun h => hqe (congrArg MatchingModel.IncPair.edge h)]
    exact ⟨hzero, hesum, hdL, hstep⟩
  -- Closed invariant trapping set `I`: `c(p0) ≥ 1` and `c(pu) < c(p0)` for `u ∈ {1, 2, 3}`.
  let I : Set (ReducedState M) :=
    {c | 1 ≤ c.count (pOf 0) ∧ ∀ u : Fin 4, u ≠ 0 → c.count (pOf u) < c.count (pOf 0)}
  have hpair_cases : ∀ (p : M.IncPair),
      (p.vertex = 0 → p = pOf 0) ∧
      (p.vertex = 1 → p = s1 ∨ p = pOf 1) ∧
      (p.vertex = 2 → p = s2 ∨ p = pOf 2) ∧
      (p.vertex = 3 → p = s3 ∨ p = pOf 3) := by
    intro p
    refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
    · rcases hedge_cases p.edge with he | he | he | he
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact MatchingModel.IncPair.ext hv he
    · rcases hedge_cases p.edge with he | he | he | he
      · exact Or.inl (MatchingModel.IncPair.ext hv he)
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact Or.inr (MatchingModel.IncPair.ext hv he)
    · rcases hedge_cases p.edge with he | he | he | he
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact Or.inl (MatchingModel.IncPair.ext hv he)
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact Or.inr (MatchingModel.IncPair.ext hv he)
    · rcases hedge_cases p.edge with he | he | he | he
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact absurd (hv ▸ he ▸ p.mem) (by decide)
      · exact Or.inl (MatchingModel.IncPair.ext hv he)
      · exact Or.inr (MatchingModel.IncPair.ext hv he)
  have hedgeSum_e4 : ∀ c : ReducedState M,
      c.edgeSum e4 = c.count (pOf 0) + c.count (pOf 1) + c.count (pOf 2) + c.count (pOf 3) := by
    intro c
    rw [ReducedState.edgeSum_eq_sum]
    have hbij :
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e4), c.count p =
        ∑ v : Fin 4, c.count (pOf v) := by
      symm
      refine Finset.sum_nbij pOf (fun v _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => congrArg MatchingModel.IncPair.vertex h)
        (fun p hp => ⟨p.vertex, Finset.mem_coe.2 (Finset.mem_univ _),
          MatchingModel.IncPair.ext rfl (Finset.mem_filter.1 hp).2.symm⟩) (fun _ _ => rfl)
    rw [hbij, Fin.sum_univ_four]
  have hpe : ∀ a : Fin 4, (pOf a).edge = e4 := fun _ => rfl
  -- Show every one-step `L_+`-MaxWeight transition from `c ∈ I` stays inside `I`.
  have hstep_I : ∀ c ∈ I, ∀ v : Fin 4, c.assignStep (lplusMaxWeightPair M hcov c v) ∈ I := by
    intro c hcI v
    rcases hcI with ⟨hk_ge1, hu_lt⟩
    let pstar := lplusMaxWeightPair M hcov c v
    have hpv : pstar.vertex = v := lplusMaxWeightPair_vertex M hcov c v
    by_cases hv0 : v = 0
    · have hp0 : pstar = pOf 0 := (hpair_cases pstar).1 (hpv.trans hv0)
      rw [show lplusMaxWeightPair M hcov c v = pOf 0 from hp0]
      obtain ⟨w, hw, hcw⟩ := c.exists_zero e4
      have hwne0 : w ≠ 0 := by
        intro h0
        have hpeq : (⟨w, e4, hw⟩ : M.IncPair) = pOf 0 := MatchingModel.IncPair.ext h0 rfl
        rw [hpeq] at hcw; omega
      have hflag0 : c.assignMatchFlag (pOf 0) = 0 := by
        have hle := c.assignMatchFlag_le (pOf 0) (pOf w) rfl
        have hne : pOf w ≠ pOf 0 := fun h => hwne0 (congrArg MatchingModel.IncPair.vertex h)
        have hcw' : c.count (pOf w) = 0 := hcw
        simpa [hne, hcw'] using hle
      refine ⟨?_, fun u hu => ?_⟩
      · rw [c.assignStep_count (pOf 0) (pOf 0)]
        simp [hflag0]
      · rw [c.assignStep_count (pOf 0) (pOf u), c.assignStep_count (pOf 0) (pOf 0)]
        have hne : pOf u ≠ pOf 0 := fun h => hu (congrArg MatchingModel.IncPair.vertex h)
        simp [hne, hflag0]
        have := hu_lt u hu; omega
    · -- `v ∈ {1, 2, 3}`: either `pstar` is the singleton pair (leaving `c` unchanged), or `pOf v`.
      have hsingleton_pair : ∃ sv : M.IncPair, sv.vertex = v ∧ M.edgeCard sv.edge = 1 ∧
          (pstar = sv ∨ pstar = pOf v) := by
        have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
        rcases hv4 with rfl | rfl | rfl | rfl
        · exact absurd rfl hv0
        · exact ⟨s1, rfl, hcard_e1, (hpair_cases pstar).2.1 hpv⟩
        · exact ⟨s2, rfl, hcard_e2, (hpair_cases pstar).2.2.1 hpv⟩
        · exact ⟨s3, rfl, hcard_e3, (hpair_cases pstar).2.2.2 hpv⟩
      rcases hsingleton_pair with ⟨sv, hsv_v, hsv_card, hp_or⟩
      rcases hp_or with hps | hpv_eq
      · rw [show lplusMaxWeightPair M hcov c v = sv from hps,
          (hsingleton_zero c sv hsv_card).2.2.2]
        exact ⟨hk_ge1, hu_lt⟩
      · -- `pstar = pOf v`: first rule out `c.count (pOf v) + 1 = c.count (pOf 0)`.
        have hlt2 : c.count (pOf v) + 1 < c.count (pOf 0) := by
          by_contra hnot_lt
          have hveq : c.count (pOf v) + 1 = c.count (pOf 0) := by
            have := hu_lt v hv0; omega
          obtain ⟨w, hw, hcw⟩ := c.exists_zero e4
          have hcw' : c.count (pOf w) = 0 := hcw
          have hwne0 : w ≠ 0 := by
            intro h0; rw [h0] at hcw'; omega
          have hesum_le : c.edgeSum e4 + 2 ≤ 3 * c.count (pOf 0) := by
            rw [hedgeSum_e4]
            have h1 := hu_lt 1 (by decide)
            have h2 := hu_lt 2 (by decide)
            have h3 := hu_lt 3 (by decide)
            have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by fin_cases w <;> simp
            rcases hw4 with rfl | rfl | rfl | rfl
            · exact absurd rfl hwne0
            · omega
            · omega
            · omega
          have hopt := lplusMaxWeightPair_min M hcov c sv
          rw [hsv_v, show lplusMaxWeightPair M hcov c v = pOf v from hpv_eq,
            (hsingleton_zero c sv hsv_card).2.2.1, lyapunovPlusState_assignStep] at hopt
          have hcard4 : (M.edgeCard (pOf v).edge : ℝ) = 4 := by
            change (M.edgeCard e4 : ℝ) = 4; exact_mod_cast hcard_e4
          rw [hcard4] at hopt
          have hveqR : (c.count (pOf v) : ℝ) + 1 = (c.count (pOf 0) : ℝ) := by exact_mod_cast hveq
          have hesumR : (c.edgeSum e4 : ℝ) + 2 ≤ 3 * (c.count (pOf 0) : ℝ) := by
            exact_mod_cast hesum_le
          have hkR : (1 : ℝ) ≤ (c.count (pOf 0) : ℝ) := by exact_mod_cast hk_ge1
          change 4 * (c.count (pOf v) : ℝ) - (c.edgeSum e4 : ℝ) + (4 - 1) / 2 ≤ 0 at hopt
          linarith
        -- Now `c.count (pOf v) + 1 < c.count (pOf 0)` (hence `2 ≤ c.count (pOf 0)`).
        rw [show lplusMaxWeightPair M hcov c v = pOf v from hpv_eq]
        have hf_le1 : c.assignMatchFlag (pOf v) ≤ 1 := c.assignMatchFlag_le_one (pOf v)
        have h0_ne_v : pOf 0 ≠ pOf v := fun h => hv0 (congrArg MatchingModel.IncPair.vertex h).symm
        refine ⟨?_, fun u hu => ?_⟩
        · rw [c.assignStep_count (pOf v) (pOf 0)]
          simp [h0_ne_v, hpe]; omega
        · rw [c.assignStep_count (pOf v) (pOf u), c.assignStep_count (pOf v) (pOf 0)]
          by_cases huv : u = v
          · subst huv
            simp [h0_ne_v, hpe]; omega
          · have hunv : pOf u ≠ pOf v := fun h => huv (congrArg MatchingModel.IncPair.vertex h)
            have hf_le_u := c.assignMatchFlag_le (pOf v) (pOf u) rfl
            simp only [hunv, ↓reduceIte] at hf_le_u
            simp [hunv, h0_ne_v, hpe]
            have := hu_lt u hu; omega
  have hI_closed : κ.IsClosedSet I := by
    rw [Kernel.isClosedSet_def]
    intro c hcI
    have h1 := lintegral_lplusMaxWeightKernel M hcov c
      (Set.indicator Iᶜ (1 : ReducedState M → ℝ≥0∞))
    rw [lintegral_indicator_one .of_discrete] at h1
    change κ c Iᶜ = 0
    rw [h1]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hmem : c.assignStep (lplusMaxWeightPair M hcov c v) ∈ I := hstep_I c hcI v
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem)]
  -- Step 1 from `0` on arrival of `0` enters `I` with positive probability `μ_0 = 1/10 > 0`.
  let c1 : ReducedState M := (0 : ReducedState M).assignStep (pOf 0)
  have hp0_zero : lplusMaxWeightPair M hcov 0 0 = pOf 0 :=
    (hpair_cases (lplusMaxWeightPair M hcov 0 0)).1 (lplusMaxWeightPair_vertex M hcov 0 0)
  have hreach_0_c1 : κ.Reaches 0 c1 := by
    refine Kernel.reaches_of_pos ?_
    have hpos := lplusMaxWeightKernel_step_pos M hcov 0 0
    rwa [hp0_zero] at hpos
  have hc1_I : c1 ∈ I := by
    have hflag0 : (0 : ReducedState M).assignMatchFlag (pOf 0) = 0 := by
      have hle := (0 : ReducedState M).assignMatchFlag_le (pOf 0) (pOf 1) rfl
      have hne : pOf 1 ≠ pOf 0 := fun h => by
        have := congrArg MatchingModel.IncPair.vertex h; exact (by decide : (1 : Fin 4) ≠ 0) this
      simpa [hne, ReducedState.zero_count] using hle
    refine ⟨?_, fun u hu => ?_⟩
    · dsimp [c1]
      rw [(0 : ReducedState M).assignStep_count (pOf 0) (pOf 0)]
      simp [hflag0, ReducedState.zero_count]
    · dsimp [c1]
      rw [(0 : ReducedState M).assignStep_count (pOf 0) (pOf u),
        (0 : ReducedState M).assignStep_count (pOf 0) (pOf 0)]
      have hne : pOf u ≠ pOf 0 := fun h => hu (congrArg MatchingModel.IncPair.vertex h)
      simp [hne, hflag0, ReducedState.zero_count]
  have hnot_rec : ¬κ.IsRecurrent 0 := by
    intro hrec
    have hreach_c1_0 : κ.Reaches c1 0 := hrec.reaches_of_reaches hreach_0_c1
    have h0I : (0 : ReducedState M) ∈ I := hI_closed.mem_of_reaches .of_discrete hc1_I hreach_c1_0
    have h0_ge1 := h0I.1
    rw [ReducedState.zero_count] at h0_ge1
    omega
  have htrans : κ.IsTransient 0 := (Kernel.isTransient_iff).2 hnot_rec
  have hnot_posRec : ¬κ.IsPositiveRecurrent 0 := fun hpos =>
    hnot_rec (Kernel.isRecurrent_of_meanReturnTime_ne_top
      ((Kernel.isPositiveRecurrent_iff κ 0).1 hpos).ne)
  exact ⟨hInc, hOnl, hOnlStab, hStab, hcov, htrans, hnot_posRec⟩

end Papers.arxiv_2607_23778

end
