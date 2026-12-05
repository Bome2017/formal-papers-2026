module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06899.Connectivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spanning-Connectivity Refutations of Lemmas 4.4 and 4.5 (`arXiv:2605.06899`, Section 4)

Constructs an explicit preprocessed spanning-connectivity (`p = 1`, `U₁ = V`, zero Steiner
vertices) complete-graph family `completeConnectivityInstance n hn` (`Kₙ`, `n ≥ 3`,
`m = n(n - 1)/2` edges, unique unit-cost interface per edge, `OPT ≥ 1 ≥ 1/2`, globally optimal LP
solution `x = y = 1/(n - 1)`, `M = 1`), which refutes under standard Lean axioms:

* **Lemma 4.4 (`main.tex:419-422`)**: at iteration `j = 1` (`H₁ = H`),
  `𝔼[|cov(λ_A¹, H₁)|] = p · 𝔼[|E(H₁)|]` where `p = 4 ln m / (n - 1) → 0`, contradicting
  `𝔼[|cov(λ_A^j, H_j)|] ≥ (1 - 1/e) · 𝔼[|E(H_j)|]` (`refute_lemma_expected_coverage_fraction`).
* **Lemma 4.5 (`lem:expected-iterations`, `main.tex:445-448`)**: after `T = alg3Rounds m`
  iterations, `Pr[I > T] ≥ 1 - 2 T p - exp(-p m / 2) → 1`, contradicting `Pr[I > T] = O(1 / m)`
  (`refute_lemma_expected_iterations`).

See `ConnectivityCostCounterexample.lean` for the star-graph counterexample to the literal
`12 ln m · OPT` constant in Lemma 4.6 (`main.tex:457`).

## Main definitions

* `completeConnectivityInstance`, `completeOptX`, `completeOptY`.

## Main results

* `complete_isPreprocessed`, `complete_lp_optimal`.
* `complete_alg3_first_round_expected_coverage`, `refute_lemma_expected_coverage_fraction`:
  exact expectation identity and asymptotic refutation of Lemma 4.4 (`main.tex:419-422`).
* `complete_alg3_uncovered_after_rounds_prob_ge`, `refute_lemma_expected_iterations`:
  quantitative and asymptotic refutations of Lemma 4.5 (`main.tex:445-448`).
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory

section CompleteGraphInstance

/-- Elementary logarithm growth bound: for every `x > 0` and `c > 0`, `Real.log x ≤ x ^ c / c`. -/
private theorem log_le_rpow_div' {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hc]
  linarith

/-- Complete-graph spanning-connectivity instance on `Fin n` (`n ≥ 3`): `G = Kₙ`, one unique
unit-cost interface per edge (`ι = Sym2 (Fin n)`), and a single terminal group `U₁ = V`. -/
def completeConnectivityInstance (n : ℕ) (hn : 3 ≤ n) :
    ConnectivityInstance (Fin n) (Sym2 (Fin n)) Unit where
  graph := ⊤
  connected :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    SimpleGraph.connected_top
  avail v := (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ v ∈ e
  edge_avail u v huv := by
    refine ⟨s(u, v), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, by simp⟩
    · exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, by simp⟩
  cost _ _ := 1
  cost_nonneg _ _ := zero_le_one
  terminals _ := Finset.univ
  terminals_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- Optimal fractional interface solution `x_{e, v} = 1 / (n - 1)` on `Kₙ`. -/
noncomputable def completeOptX (n : ℕ) (_ : Sym2 (Fin n)) (_ : Fin n) : ℝ :=
  1 / ((n - 1 : ℕ) : ℝ)

/-- Optimal fractional edge solution `y_e = 1 / (n - 1)` on `Kₙ`. -/
noncomputable def completeOptY (n : ℕ) (_ : Sym2 (Fin n)) : ℝ :=
  1 / ((n - 1 : ℕ) : ℝ)

/-- For distinct vertices `u ≠ v` in `completeConnectivityInstance`, the shared available
interfaces are the singleton `{s(u, v)}`. -/
private theorem complete_avail_inter {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (completeConnectivityInstance n hn).avail u ∩
      (completeConnectivityInstance n hn).avail v = {s(u, v)} := by
  ext e
  refine Sym2.ind (fun a b ↦ ?_) e
  simp only [completeConnectivityInstance, Finset.mem_inter, Finset.mem_filter,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
    Finset.mem_singleton, Sym2.mem_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨hab, rfl | rfl⟩, ⟨_, h2 | h2⟩⟩
    · exact absurd h2.symm huv
    · exact Or.inl ⟨rfl, h2.symm⟩
    · exact Or.inr ⟨h2.symm, rfl⟩
    · exact absurd h2.symm huv
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨huv, Or.inl rfl⟩, ⟨huv, Or.inr rfl⟩⟩
    · exact ⟨⟨huv.symm, Or.inr rfl⟩, ⟨huv.symm, Or.inl rfl⟩⟩

/-- Each vertex of `completeConnectivityInstance n hn` has exactly `n - 1` available interfaces. -/
private theorem complete_avail_card {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((completeConnectivityInstance n hn).avail v).card = n - 1 := by
  have hbij : (completeConnectivityInstance n hn).avail v =
      (Finset.univ.erase v).image fun u : Fin n ↦ s(v, u) := by
    ext e
    refine Sym2.ind (fun a b ↦ ?_) e
    simp only [completeConnectivityInstance, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Sym2.mem_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab.symm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, hab, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨u, huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨huv.symm, Or.inl rfl⟩
      · exact ⟨huv, Or.inr rfl⟩
  have hinj : Set.InjOn (fun u : Fin n ↦ s(v, u)) (Finset.univ.erase v : Set (Fin n)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp hu₁)).1
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h h1
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

/-- Twice the number of edges of `Kₙ` equals `n * (n - 1)`. -/
theorem complete_twice_edgeFinset_card (n : ℕ)
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] :
    2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v
    rw [SimpleGraph.degree]
    have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext u
      simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n * (n - 1) := by
    simp [hdeg]
  omega

/-- Every cut `S` of `Kₙ` has exactly `S.card * (n - S.card)` crossing edges. -/
private theorem complete_cutEdges_card {n : ℕ} (S : Finset (Fin n))
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] :
    (cutEdges (⊤ : SimpleGraph (Fin n)) S).card = S.card * (n - S.card) := by
  have hbij : cutEdges (⊤ : SimpleGraph (Fin n)) S =
      (S ×ˢ (Finset.univ \ S)).image fun p : Fin n × Fin n ↦ s(p.1, p.2) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rw [mem_cutEdges_mk]
    simp only [SimpleGraph.top_adj, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Prod.exists, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · exact ⟨u, v, ⟨hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, ⟨hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨a, b, ⟨haS, hbS⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨fun h ↦ hbS (h ▸ haS), Or.inl ⟨haS, hbS⟩⟩
      · exact ⟨fun h ↦ hbS (h ▸ haS), Or.inr ⟨haS, hbS⟩⟩
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
      ((S ×ˢ (Finset.univ \ S) : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    have h2 := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (ha ▸ h1.1) (Finset.mem_sdiff.mp h2.2).2
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private theorem completeConnectivityInstance_twice_edgeFinset_card {n : ℕ} (hn : 3 ≤ n)
    [instDec : DecidableRel (completeConnectivityInstance n hn).graph.Adj] :
    2 * (completeConnectivityInstance n hn).graph.edgeFinset.card = n * (n - 1) :=
  @complete_twice_edgeFinset_card n instDec

private theorem completeConnectivityInstance_cutEdges_card {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (Fin n)) [instDec : DecidableRel (completeConnectivityInstance n hn).graph.Adj] :
    (cutEdges (completeConnectivityInstance n hn).graph S).card = S.card * (n - S.card) :=
  @complete_cutEdges_card n S instDec

/-- `completeConnectivityInstance n hn` is preprocessed (`OPT ≥ 1 ≥ 1/2`). -/
theorem complete_isPreprocessed {n : ℕ} (hn : 3 ≤ n) :
    (completeConnectivityInstance n hn).IsPreprocessedConnectivity ∧
      (1 : ℝ) ≤ (completeConnectivityInstance n hn).connectivityOpt := by
  let cinst := completeConnectivityInstance n hn
  have hopt_ge1 : (1 : ℝ) ≤ cinst.connectivityOpt := by
    obtain ⟨act, hconn, hopt⟩ := cinst.exists_optimal_connectingAssignment
    rw [← hopt]
    have hconn_iff := (cinst.isConnectingAssignment_iff act).mp hconn
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ cinst.terminals () := Finset.mem_univ _
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ cinst.terminals () := Finset.mem_univ _
    have hreach : (cinst.activeGraph act).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      (connectsTerminals_iff _ _).mp hconn_iff.2 () _ h0 _ h1
    obtain ⟨p⟩ := hreach
    cases p with
    | @cons _ b _ hab _ =>
        obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj act _ _).mp hab).2
        have hi0 : i ∈ act ⟨0, by omega⟩ := (Finset.mem_inter.mp hi).1
        have hcost : cinst.cost i ⟨0, by omega⟩ ≤ cinst.vertexCost act ⟨0, by omega⟩ :=
          cinst.cost_le_vertexCost act hi0
        have hle := cinst.vertexCost_le_maxCost act ⟨0, by omega⟩
        have hc1 : cinst.cost i ⟨0, by omega⟩ = 1 := rfl
        linarith
  refine ⟨?_, hopt_ge1⟩
  rw [cinst.isPreprocessedConnectivity_iff]
  exact ⟨fun _ _ _ ↦ le_rfl, by linarith⟩

/-- `(completeOptX n, completeOptY n, 1)` is a globally optimal preprocessed LP solution on
`completeConnectivityInstance n hn`. -/
theorem complete_lp_optimal {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (completeConnectivityInstance n hn).graph.Adj] :
    let cinst := completeConnectivityInstance n hn
    ConnectivityLPFeasible cinst (completeOptX n) (completeOptY n) 1 ∧
    (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → 1 ≤ M') := by
  let cinst := completeConnectivityInstance n hn
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  have h1n_le1 : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  have havail_cost : ∀ v : Fin n, cinst.vertexAvailCost v = ((n - 1 : ℕ) : ℝ) := by
    intro v
    rw [cinst.vertexAvailCost_eq_sum]
    calc ∑ i ∈ cinst.avail v, cinst.cost i v
        = ∑ _i ∈ cinst.avail v, (1 : ℝ) := rfl
      _ = ((cinst.avail v).card : ℝ) := by simp
      _ = ((n - 1 : ℕ) : ℝ) := by rw [complete_avail_card hn v]
  have hsum_x : ∀ v : Fin n,
      ∑ i ∈ cinst.avail v, cinst.cost i v * completeOptX n i v = 1 := by
    intro v
    calc ∑ i ∈ cinst.avail v, cinst.cost i v * completeOptX n i v
        = ∑ _i ∈ cinst.avail v, (1 / ((n - 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [cinst, completeConnectivityInstance, completeOptX]
      _ = ((cinst.avail v).card : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          rw [complete_avail_card hn v]
          field_simp [hn1_pos.ne']
  have hfeas : ConnectivityLPFeasible cinst (completeOptX n) (completeOptY n) 1 := by
    refine ⟨fun _ _ _ ↦ ⟨div_nonneg zero_le_one hn1_pos.le, h1n_le1⟩,
      fun _ _ ↦ ⟨div_nonneg zero_le_one hn1_pos.le, h1n_le1⟩,
      fun v ↦ (hsum_x v).le, ?_, ?_, fun v _ ↦ (hsum_x v).ge, ?_⟩
    · intro u v huv
      have hne : u ≠ v := huv
      rw [complete_avail_inter hn hne, Finset.sum_singleton]
      simp [completeOptX, completeOptY]
    · intro v hcheap
      have hlt : cinst.vertexAvailCost v < 1 := (cinst.isCheap_iff v).mp hcheap
      linarith [havail_cost v]
    · intro r S hsep
      rw [isTerminalSeparatingCut_iff] at hsep
      obtain ⟨⟨u, _, huS⟩, ⟨v, _, hvS⟩⟩ := hsep
      have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
      have hkn : S.card ≤ n - 1 := by
        have hlt : S.card < n := by
          have : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ hvS (h ▸ Finset.mem_univ v)
          simpa using Finset.card_lt_card this
        omega
      have hprod_ge : n - 1 ≤ S.card * (n - S.card) := by
        have ha : S.card = (S.card - 1) + 1 := by omega
        have hb : n - S.card = (n - 1 - S.card) + 1 := by omega
        calc n - 1 = (S.card - 1) + (n - 1 - S.card) + 1 := by omega
          _ ≤ (S.card - 1) * (n - 1 - S.card) + (S.card - 1) + (n - 1 - S.card) + 1 := by omega
          _ = ((S.card - 1) + 1) * ((n - 1 - S.card) + 1) := by ring
          _ = S.card * (n - S.card) := by rw [← ha, ← hb]
      calc (1 : ℝ) = ((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) := by
            field_simp [hn1_pos.ne']
        _ ≤ ((S.card * (n - S.card) : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) := by
            gcongr
        _ = ((cutEdges cinst.graph S).card : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) := by
            rw [completeConnectivityInstance_cutEdges_card hn S]
        _ = ∑ e ∈ cutEdges cinst.graph S, completeOptY n e := by
            simp [completeOptY, Finset.sum_const, nsmul_eq_mul]
  refine ⟨hfeas, fun x' y' M' hLP' ↦ ?_⟩
  have hexp0 : cinst.IsExpensive ⟨0, by omega⟩ := by
    rw [cinst.isExpensive_iff, havail_cost]
    linarith
  have h1 := hLP'.expensive_ge_one ⟨0, by omega⟩ hexp0
  have h2 := hLP'.cost_le ⟨0, by omega⟩
  linarith

end CompleteGraphInstance

section Lemma44And45Refutations

/-- **Exact expectation identity on `Kₙ` for iteration `j = 1` (`H₁ = H`)**: whenever
`p = 4 ln m / (n - 1) ≤ 1` and `T ≥ 1`, under the joint probability space `alg3JointMeasure`:
`𝔼[|E(H₁)|] = m · p` and `𝔼[|cov(λ_A¹, H₁)|] = m · p² = p · 𝔼[|E(H₁)|]`. -/
theorem complete_alg3_first_round_expected_coverage {n T : ℕ} (hn : 3 ≤ n) (hT : 1 ≤ T)
    [DecidableRel (completeConnectivityInstance n hn).graph.Adj]
    (hp_le1 : 4 * Real.log ((completeConnectivityInstance n hn).graph.edgeFinset.card : ℝ) /
      ((n - 1 : ℕ) : ℝ) ≤ 1) :
    let cinst := completeConnectivityInstance n hn
    let x := completeOptX n
    let y := completeOptY n
    let m := cinst.graph.edgeFinset.card
    let p := 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)
    let μ := alg3JointMeasure (Fin n) T (Sym2 (Fin n))
    ∀ [∀ ω, DecidableRel (sampledSubgraph cinst.graph y ω).Adj]
      [∀ (ω : Sym2 (Fin n) → ℝ) (ts : Fin T → Sym2 (Fin n) → ℝ),
        DecidableRel (alg3UncoveredSubgraph cinst.toNetworkInstance x y ω ts 0).Adj],
      (∫ ωts, (((sampledSubgraph cinst.graph y ωts.1).edgeFinset.card : ℕ) : ℝ) ∂μ =
        (m : ℝ) * p) ∧
      (∫ ωts,
        ((coveredEdgesIn (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 0)
          (alg3RoundAssignment cinst.toNetworkInstance x (ωts.2 ⟨0, by omega⟩))).card : ℝ) ∂μ =
        (m : ℝ) * p ^ 2) := by
  dsimp only
  intro _ _
  classical
  let cinst := completeConnectivityInstance n hn
  let x := completeOptX n
  let y := completeOptY n
  set m := cinst.graph.edgeFinset.card
  let p := 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)
  let μ := alg3JointMeasure (Fin n) T (Sym2 (Fin n))
  have hm_ge3 : 3 ≤ m := by
    have h2m : 2 * m = n * (n - 1) := completeConnectivityInstance_twice_edgeFinset_card hn
    have hn1 : 2 ≤ n - 1 := by omega
    nlinarith
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hp_nn : 0 ≤ p := by positivity
  have hedge_prob : ∀ e : Sym2 (Fin n), edgeSampleProb m y e = p := fun e ↦ by
    rw [edgeSampleProb_eq]
    have hmul : 4 * Real.log (m : ℝ) * y e = p := by
      simp only [y, completeOptY, p]
      ring
    rw [hmul, min_eq_right hp_le1]
  have hcardH : ∀ ω : Sym2 (Fin n) → ℝ,
      (((sampledSubgraph cinst.graph y ω).edgeFinset.card : ℕ) : ℝ) =
        ∑ e ∈ cinst.graph.edgeFinset, if ω e ≤ p then (1 : ℝ) else 0 := by
    intro ω
    have hfilt : (sampledSubgraph cinst.graph y ω).edgeFinset =
        cinst.graph.edgeFinset.filter fun e ↦ ω e ≤ p := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, sampledSubgraph_adj,
        Finset.mem_filter]
      rw [hedge_prob]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> norm_num
  have hcardCov : ∀ (ω : Sym2 (Fin n) → ℝ) (ts : Fin T → Sym2 (Fin n) → ℝ),
      ((coveredEdgesIn (alg3UncoveredSubgraph cinst.toNetworkInstance x y ω ts 0)
        (alg3RoundAssignment cinst.toNetworkInstance x (ts ⟨0, by omega⟩))).card : ℝ) =
        ∑ e ∈ cinst.graph.edgeFinset,
          if ω e ≤ p ∧ ts ⟨0, by omega⟩ e ≤ p then (1 : ℝ) else 0 := by
    intro ω ts
    have hfilt : coveredEdgesIn (alg3UncoveredSubgraph cinst.toNetworkInstance x y ω ts 0)
        (alg3RoundAssignment cinst.toNetworkInstance x (ts ⟨0, by omega⟩)) =
        cinst.graph.edgeFinset.filter fun e ↦ ω e ≤ p ∧ ts ⟨0, by omega⟩ e ≤ p := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      rw [mem_coveredEdgesIn_mk, alg3UncoveredSubgraph_zero, sampledSubgraph_adj, hedge_prob,
        Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨huv, hω⟩, ⟨i, hi⟩⟩
        have hiu := (mem_alg3RoundAssignment _ _ _ _ _).mp (Finset.mem_inter.mp hi).1
        have hiv := (mem_alg3RoundAssignment _ _ _ _ _).mp (Finset.mem_inter.mp hi).2
        have hi_av : i ∈ cinst.avail u ∩ cinst.avail v := Finset.mem_inter.mpr ⟨hiu.1, hiv.1⟩
        rw [complete_avail_inter hn huv, Finset.mem_singleton] at hi_av
        subst hi_av
        have hth : 4 * Real.log (m : ℝ) * x s(u, v) u = p := by
          simp only [x, completeOptX, p]; ring
        refine ⟨huv, hω, ?_⟩
        have h2 := hiu.2
        change ts ⟨0, by omega⟩ s(u, v) ≤ 4 * Real.log (m : ℝ) * x s(u, v) u at h2
        linarith
      · rintro ⟨huv, hω, hts⟩
        refine ⟨⟨huv, hω⟩, ⟨s(u, v), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩⟩
        · rw [mem_alg3RoundAssignment]
          have hth : 4 * Real.log (m : ℝ) * x s(u, v) u = p := by
            simp only [x, completeOptX, p]; ring
          refine ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, by simp⟩, ?_⟩
          change ts ⟨0, by omega⟩ s(u, v) ≤ 4 * Real.log (m : ℝ) * x s(u, v) u
          linarith
        · rw [mem_alg3RoundAssignment]
          have hth : 4 * Real.log (m : ℝ) * x s(u, v) v = p := by
            simp only [x, completeOptX, p]; ring
          refine ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, by simp⟩, ?_⟩
          change ts ⟨0, by omega⟩ s(u, v) ≤ 4 * Real.log (m : ℝ) * x s(u, v) v
          linarith
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> norm_num
  have hmeas_edge : ∀ e : Sym2 (Fin n),
      MeasurableSet {ω : Sym2 (Fin n) → ℝ | ω e ≤ p} := fun e ↦
    measurableSet_Iic.preimage (measurable_pi_apply e)
  have hmeas_round : ∀ e : Sym2 (Fin n),
      MeasurableSet {ts : Fin T → Sym2 (Fin n) → ℝ | ts ⟨0, by omega⟩ e ≤ p} := fun e ↦
    (hmeas_edge e).preimage (measurable_pi_apply (⟨0, by omega⟩ : Fin T))
  have hprob_edge : ∀ e : Sym2 (Fin n),
      (thresholdMeasure (Sym2 (Fin n))) {ω : Sym2 (Fin n) → ℝ | ω e ≤ p} = ENNReal.ofReal p := by
    intro e
    have h1 : (thresholdMeasure (Sym2 (Fin n))).real {ω : Sym2 (Fin n) → ℝ | ω e ≤ p} = p := by
      have hset : {ω : Sym2 (Fin n) → ℝ | ω e ≤ p} =
          {ω | ∀ a ∈ ({e} : Finset (Sym2 (Fin n))), ω a ≤ p} := by
        ext ω; simp
      rw [hset, thresholdMeasure_real_forall_le _ (fun _ _ ↦ hp_nn), Finset.prod_singleton,
        min_eq_right hp_le1]
    conv_rhs => rw [← h1]
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hprob_round : ∀ e : Sym2 (Fin n),
      (multiRoundMeasure T (Sym2 (Fin n)))
        {ts : Fin T → Sym2 (Fin n) → ℝ | ts ⟨0, by omega⟩ e ≤ p} = ENNReal.ofReal p := by
    intro e
    have hmp : MeasurePreserving (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦ ts ⟨0, by omega⟩)
        (multiRoundMeasure T (Sym2 (Fin n))) (thresholdMeasure (Sym2 (Fin n))) := by
      rw [multiRoundMeasure_eq_pi]
      exact measurePreserving_eval (fun _ : Fin T ↦ thresholdMeasure (Sym2 (Fin n))) ⟨0, by omega⟩
    have hpre : {ts : Fin T → Sym2 (Fin n) → ℝ | ts ⟨0, by omega⟩ e ≤ p} =
        (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦ ts ⟨0, by omega⟩) ⁻¹'
          {t : Sym2 (Fin n) → ℝ | t e ≤ p} := rfl
    rw [hpre, hmp.measure_preimage (hmeas_edge e).nullMeasurableSet, hprob_edge e]
  have hint_ind : ∀ {S : Set ((Sym2 (Fin n) → ℝ) × (Fin T → Sym2 (Fin n) → ℝ))},
      MeasurableSet S →
      Integrable (S.indicator (fun _ ↦ (1 : ℝ))) μ ∧
      ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂μ = μ.real S := by
    intro S hS
    refine ⟨(integrable_const (1 : ℝ)).indicator hS, ?_⟩
    rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · change ∫ ωts, (((sampledSubgraph cinst.graph y ωts.1).edgeFinset.card : ℕ) : ℝ) ∂μ = (m : ℝ) * p
    have hfn : (fun ωts : (Sym2 (Fin n) → ℝ) × (Fin T → Sym2 (Fin n) → ℝ) ↦
        (((sampledSubgraph cinst.graph y ωts.1).edgeFinset.card : ℕ) : ℝ)) =
        fun ωts ↦ ∑ e ∈ cinst.graph.edgeFinset,
          ({ω | ω e ≤ p} ×ˢ (Set.univ : Set (Fin T → Sym2 (Fin n) → ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) ωts := by
      funext ωts
      rw [hcardH ωts.1]
      refine Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator]
    rw [hfn, integral_finsetSum _ fun e _ ↦ (hint_ind ((hmeas_edge e).prod MeasurableSet.univ)).1]
    calc ∑ e ∈ cinst.graph.edgeFinset,
          ∫ ωts, ({ω | ω e ≤ p} ×ˢ (Set.univ : Set (Fin T → Sym2 (Fin n) → ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) ωts ∂μ
        = ∑ e ∈ cinst.graph.edgeFinset, μ.real ({ω | ω e ≤ p} ×ˢ Set.univ) :=
          Finset.sum_congr rfl fun e _ ↦ (hint_ind ((hmeas_edge e).prod MeasurableSet.univ)).2
      _ = ∑ _e ∈ cinst.graph.edgeFinset, p := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp only [μ]
          rw [measureReal_def, alg3JointMeasure_eq_prod, Measure.prod_prod, hprob_edge e,
            measure_univ, mul_one, ENNReal.toReal_ofReal hp_nn]
      _ = (m : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
  · change ∫ ωts,
        ((coveredEdgesIn (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 0)
          (alg3RoundAssignment cinst.toNetworkInstance x (ωts.2 ⟨0, by omega⟩))).card : ℝ) ∂μ =
      (m : ℝ) * p ^ 2
    have hfn : (fun ωts : (Sym2 (Fin n) → ℝ) × (Fin T → Sym2 (Fin n) → ℝ) ↦
        ((coveredEdgesIn (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 0)
          (alg3RoundAssignment cinst.toNetworkInstance x (ωts.2 ⟨0, by omega⟩))).card : ℝ)) =
        fun ωts ↦ ∑ e ∈ cinst.graph.edgeFinset,
          ({ω | ω e ≤ p} ×ˢ {ts | ts ⟨0, by omega⟩ e ≤ p}).indicator
            (fun _ ↦ (1 : ℝ)) ωts := by
      funext ωts
      rw [hcardCov ωts.1 ωts.2]
      refine Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator]
    rw [hfn, integral_finsetSum _ fun e _ ↦ (hint_ind ((hmeas_edge e).prod (hmeas_round e))).1]
    calc ∑ e ∈ cinst.graph.edgeFinset,
          ∫ ωts, ({ω | ω e ≤ p} ×ˢ {ts | ts ⟨0, by omega⟩ e ≤ p}).indicator
            (fun _ ↦ (1 : ℝ)) ωts ∂μ
        = ∑ e ∈ cinst.graph.edgeFinset,
            μ.real ({ω | ω e ≤ p} ×ˢ {ts | ts ⟨0, by omega⟩ e ≤ p}) :=
          Finset.sum_congr rfl fun e _ ↦ (hint_ind ((hmeas_edge e).prod (hmeas_round e))).2
      _ = ∑ _e ∈ cinst.graph.edgeFinset, p ^ 2 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp only [μ]
          rw [measureReal_def, alg3JointMeasure_eq_prod, Measure.prod_prod, hprob_edge e,
            hprob_round e, ← ENNReal.ofReal_mul hp_nn,
            ENNReal.toReal_ofReal (mul_nonneg hp_nn hp_nn), pow_two]
      _ = (m : ℝ) * p ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Quantitative refutation of Lemma 4.5 (`lem:expected-iterations`, `main.tex:445-448`)** on
spanning complete-graph instances `Kₙ`: whenever `p = 4 ln m / (n - 1) ≤ 1`, after any `T : ℕ`
iterations of Algorithm `alg:3`, `Pr[I > T] ≥ 1 - 2 T p - exp(-p m / 2)`. -/
theorem complete_alg3_uncovered_after_rounds_prob_ge {n : ℕ} (hn : 3 ≤ n) (T : ℕ)
    [DecidableRel (completeConnectivityInstance n hn).graph.Adj]
    (hp_le1 : 4 * Real.log ((completeConnectivityInstance n hn).graph.edgeFinset.card : ℝ) /
      ((n - 1 : ℕ) : ℝ) ≤ 1) :
    let cinst := completeConnectivityInstance n hn
    let x := completeOptX n
    let y := completeOptY n
    let m := cinst.graph.edgeFinset.card
    let p := 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)
    let μ := alg3JointMeasure (Fin n) T (Sym2 (Fin n))
    1 - 2 * (T : ℝ) * p - Real.exp (-p * (m : ℝ) / 2) ≤
      μ.real {ωts | ∃ u v,
        (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 T).Adj u v} := by
  classical
  let cinst := completeConnectivityInstance n hn
  let x := completeOptX n
  let y := completeOptY n
  set m := cinst.graph.edgeFinset.card
  let p := 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)
  let ν := multiRoundMeasure T (Sym2 (Fin n))
  let μ := alg3JointMeasure (Fin n) T (Sym2 (Fin n))
  have hm_ge3 : 3 ≤ m := by
    have h2m : 2 * m = n * (n - 1) := completeConnectivityInstance_twice_edgeFinset_card hn
    have hn1 : 2 ≤ n - 1 := by omega
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hp_nn : 0 ≤ p := by positivity
  have hedge_prob : ∀ e : Sym2 (Fin n), edgeSampleProb m y e = p := fun e ↦ by
    rw [edgeSampleProb_eq]
    have hmul : 4 * Real.log (m : ℝ) * y e = p := by simp only [y, completeOptY, p]; ring
    rw [hmul, min_eq_right hp_le1]
  let AllCovered : Set ((Sym2 (Fin n) → ℝ) × (Fin T → Sym2 (Fin n) → ℝ)) :=
    {ωts | ∀ u v, ¬(alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 T).Adj u v}
  have hall_iff : ∀ ω ts, (ω, ts) ∈ AllCovered ↔
      ∀ e ∈ cinst.graph.edgeFinset, (∀ j : Fin T, p < ts j e) → p < ω e := by
    intro ω ts
    simp only [AllCovered, Set.mem_ofPred_eq, alg3UncoveredSubgraph_adj,
      alg3PrefixAssignment_eq_alg3Assignment, sampledSubgraph_adj]
    constructor
    · intro h e he hall
      refine Sym2.ind (fun u v huv ↦ ?_) e he hall
      intro hall'
      have hadj : cinst.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
      by_contra hle
      push Not at hle
      refine h u v ⟨⟨hadj, by rw [hedge_prob]; exact hle⟩, ?_⟩
      rintro ⟨i, hi⟩
      have hiu := (mem_alg3Assignment _ _ _ _ _).mp (Finset.mem_inter.mp hi).1
      have hiv := (mem_alg3Assignment _ _ _ _ _).mp (Finset.mem_inter.mp hi).2
      obtain ⟨j, hj⟩ := hiu
      obtain ⟨j', hj'⟩ := hiv
      have hi_av : i ∈ cinst.avail u ∩ cinst.avail v :=
        Finset.mem_inter.mpr ⟨((mem_alg3RoundAssignment _ _ _ _ _).mp hj).1,
          ((mem_alg3RoundAssignment _ _ _ _ _).mp hj').1⟩
      rw [complete_avail_inter hn hadj, Finset.mem_singleton] at hi_av
      subst hi_av
      have hth : 4 * Real.log (m : ℝ) * x s(u, v) u = p := by simp only [x, completeOptX, p]; ring
      have hts_le : ts j s(u, v) ≤ p := by
        have h2 := ((mem_alg3RoundAssignment _ _ _ _ _).mp hj).2
        change ts j s(u, v) ≤ 4 * Real.log (m : ℝ) * x s(u, v) u at h2
        linarith
      exact absurd hts_le (not_le.mpr (hall' j))
    · intro h u v ⟨⟨hadj, hω⟩, hne⟩
      have he : s(u, v) ∈ cinst.graph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [hedge_prob] at hω
      have hnotall : ¬∀ j : Fin T, p < ts j s(u, v) := fun hall ↦
        absurd hω (not_le.mpr (h s(u, v) he hall))
      push Not at hnotall
      obtain ⟨j, hj⟩ := hnotall
      refine hne ⟨s(u, v), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [mem_alg3Assignment]
        refine ⟨j, (mem_alg3RoundAssignment _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp⟩
        · have hth : 4 * Real.log (m : ℝ) * x s(u, v) u = p := by
            simp only [x, completeOptX, p]; ring
          change ts j s(u, v) ≤ 4 * Real.log (m : ℝ) * x s(u, v) u
          linarith
      · rw [mem_alg3Assignment]
        refine ⟨j, (mem_alg3RoundAssignment _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp⟩
        · have hth : 4 * Real.log (m : ℝ) * x s(u, v) v = p := by
            simp only [x, completeOptX, p]; ring
          change ts j s(u, v) ≤ 4 * Real.log (m : ℝ) * x s(u, v) v
          linarith
  have hall_meas : MeasurableSet AllCovered := by
    have heq : AllCovered = ⋂ e ∈ cinst.graph.edgeFinset,
        ((⋃ j ∈ (Finset.univ : Finset (Fin T)),
            {ωts : (Sym2 (Fin n) → ℝ) × (Fin T → Sym2 (Fin n) → ℝ) | ωts.2 j e ≤ p}) ∪
          {ωts | p < ωts.1 e}) := by
      ext ⟨ω, ts⟩
      rw [hall_iff]
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Finset.mem_univ,
        Set.mem_ofPred_eq]
      refine forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
      by_cases h : ∀ j : Fin T, p < ts j e
      · simp [h, not_le.mpr]
      · push Not at h
        simp [h]
    rw [heq]
    refine MeasurableSet.biInter cinst.graph.edgeFinset.countable_toSet fun e _ ↦
      MeasurableSet.union ?_ ?_
    · refine MeasurableSet.biUnion Finset.univ.countable_toSet fun j _ ↦ ?_
      have h1 : MeasurableSet {t : Sym2 (Fin n) → ℝ | t e ≤ p} :=
        measurableSet_Iic.preimage (measurable_pi_apply e)
      have h2 : MeasurableSet {ts : Fin T → Sym2 (Fin n) → ℝ | ts j e ≤ p} :=
        h1.preimage (measurable_pi_apply j)
      exact h2.preimage measurable_snd
    · exact (measurableSet_Ioi.preimage (measurable_pi_apply e)).preimage measurable_fst
  let covCount (ts : Fin T → Sym2 (Fin n) → ℝ) : ℝ :=
    ∑ e ∈ cinst.graph.edgeFinset, if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0
  let BadTS : Set (Fin T → Sym2 (Fin n) → ℝ) := {ts | (m : ℝ) / 2 ≤ covCount ts}
  have hcov_meas_e : ∀ e : Sym2 (Fin n),
      MeasurableSet {ts : Fin T → Sym2 (Fin n) → ℝ | ∃ j : Fin T, ts j e ≤ p} := fun e ↦ by
    have h : {ts : Fin T → Sym2 (Fin n) → ℝ | ∃ j : Fin T, ts j e ≤ p} =
        ⋃ j ∈ (Finset.univ : Finset (Fin T)), {ts | ts j e ≤ p} := by ext ts; simp
    rw [h]
    refine MeasurableSet.biUnion Finset.univ.countable_toSet fun j _ ↦ ?_
    have h1 : MeasurableSet {t : Sym2 (Fin n) → ℝ | t e ≤ p} :=
      measurableSet_Iic.preimage (measurable_pi_apply e)
    exact h1.preimage (measurable_pi_apply j)
  have hcov_int_e : ∀ e : Sym2 (Fin n),
      Integrable (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦
        if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) ν := fun e ↦ by
    have hfun : (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦
        if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) =
        {ts | ∃ j : Fin T, ts j e ≤ p}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ts; simp [Set.indicator]
    rw [hfun]
    exact (integrable_const (1 : ℝ)).indicator (hcov_meas_e e)
  have hcov_int : Integrable covCount ν := by
    have hsum : ∀ s : Finset (Sym2 (Fin n)),
        Integrable (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦
          ∑ e ∈ s, if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) ν := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have hfn : (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦
              ∑ e ∈ insert a s, if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) =
              fun ts ↦ (if ∃ j : Fin T, ts j a ≤ p then (1 : ℝ) else 0) +
                ∑ e ∈ s, if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0 := by
            funext ts; rw [Finset.sum_insert ha]
          rw [hfn]
          exact (hcov_int_e a).add ih
    exact hsum cinst.graph.edgeFinset
  have hcov_exp : ∫ ts, covCount ts ∂ν ≤ (m : ℝ) * (T : ℝ) * p := by
    rw [integral_finsetSum _ fun e _ ↦ by
      have hfun : (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦
          if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) =
          {ts | ∃ j : Fin T, ts j e ≤ p}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext ts; simp [Set.indicator]
      rw [hfun]
      exact (integrable_const (1 : ℝ)).indicator (hcov_meas_e e)]
    have hterm : ∀ e : Sym2 (Fin n),
        ∫ ts, (if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) ∂ν ≤ (T : ℝ) * p := by
      intro e
      have hfun : (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦
          if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) =
          {ts | ∃ j : Fin T, ts j e ≤ p}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext ts; simp [Set.indicator]
      rw [hfun, integral_indicator_const (1 : ℝ) (hcov_meas_e e), smul_eq_mul, mul_one]
      have hunion : {ts : Fin T → Sym2 (Fin n) → ℝ | ∃ j : Fin T, ts j e ≤ p} =
          ⋃ j ∈ (Finset.univ : Finset (Fin T)), {ts | ts j e ≤ p} := by ext ts; simp
      rw [hunion]
      calc ν.real (⋃ j ∈ (Finset.univ : Finset (Fin T)), {ts | ts j e ≤ p})
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin T)), ν.real {ts | ts j e ≤ p} :=
            measureReal_biUnion_finset_le _ _
        _ = ∑ _j ∈ (Finset.univ : Finset (Fin T)), p := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmp : MeasurePreserving (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦ ts j)
                ν (thresholdMeasure (Sym2 (Fin n))) := by
              rw [show ν = Measure.pi fun _ : Fin T ↦ thresholdMeasure (Sym2 (Fin n)) from
                multiRoundMeasure_eq_pi T _]
              exact measurePreserving_eval (fun _ : Fin T ↦ thresholdMeasure (Sym2 (Fin n))) j
            have hme : MeasurableSet {t : Sym2 (Fin n) → ℝ | t e ≤ p} :=
              measurableSet_Iic.preimage (measurable_pi_apply e)
            have hset : {t : Sym2 (Fin n) → ℝ | t e ≤ p} =
                {t | ∀ a ∈ ({e} : Finset (Sym2 (Fin n))), t a ≤ p} := by ext t; simp
            rw [measureReal_def,
              show {ts : Fin T → Sym2 (Fin n) → ℝ | ts j e ≤ p} =
                (fun ts : Fin T → Sym2 (Fin n) → ℝ ↦ ts j) ⁻¹' {t | t e ≤ p} from rfl,
              hmp.measure_preimage hme.nullMeasurableSet, ← measureReal_def, hset,
              thresholdMeasure_real_forall_le _ (fun _ _ ↦ hp_nn), Finset.prod_singleton,
              min_eq_right hp_le1]
        _ = (T : ℝ) * p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ e ∈ cinst.graph.edgeFinset,
          ∫ ts, (if ∃ j : Fin T, ts j e ≤ p then (1 : ℝ) else 0) ∂ν
        ≤ ∑ _e ∈ cinst.graph.edgeFinset, ((T : ℝ) * p) := Finset.sum_le_sum fun e _ ↦ hterm e
      _ = (m : ℝ) * (T : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hBad_prob : ν.real BadTS ≤ 2 * (T : ℝ) * p := by
    have hnn : ∀ ts, 0 ≤ covCount ts := fun ts ↦
      Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num
    have hmarkov := markov_inequality hnn hcov_int (by positivity : 0 < (m : ℝ) / 2)
    calc ν.real BadTS ≤ (∫ ts, covCount ts ∂ν) / ((m : ℝ) / 2) := hmarkov
      _ ≤ ((m : ℝ) * (T : ℝ) * p) / ((m : ℝ) / 2) :=
          div_le_div_of_nonneg_right hcov_exp (by positivity)
      _ = 2 * (T : ℝ) * p := by field_simp [hm_pos.ne']
  have hBad_meas : MeasurableSet BadTS := by
    have hm_fn : Measurable covCount :=
      Finset.measurable_sum _ fun e _ ↦ measurable_const.ite (hcov_meas_e e) measurable_const
    exact measurableSet_Ici.preimage hm_fn
  have hslice_le : ∀ ts : Fin T → Sym2 (Fin n) → ℝ,
      (thresholdMeasure (Sym2 (Fin n))) ((fun ω ↦ (ω, ts)) ⁻¹' AllCovered) ≤
        if ts ∈ BadTS then 1 else ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2)) := by
    intro ts
    split_ifs with hbad
    · exact prob_le_one
    · have hlt : covCount ts < (m : ℝ) / 2 := not_le.mp hbad
      let U : Finset (Sym2 (Fin n)) :=
        cinst.graph.edgeFinset.filter fun e ↦ ∀ j : Fin T, p < ts j e
      have hUc_card : ((cinst.graph.edgeFinset.filter fun e ↦ ∃ j : Fin T, ts j e ≤ p).card : ℝ) =
          covCount ts := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> norm_num
      have hsum_card : U.card +
          (cinst.graph.edgeFinset.filter fun e ↦ ∃ j : Fin T, ts j e ≤ p).card = m := by
        have hdisj : Disjoint U
            (cinst.graph.edgeFinset.filter fun e ↦ ∃ j : Fin T, ts j e ≤ p) := by
          rw [Finset.disjoint_left]
          intro e heU heC
          have h1 := (Finset.mem_filter.mp heU).2
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp heC).2
          exact not_lt.mpr hj (h1 j)
        have hunion : U ∪ (cinst.graph.edgeFinset.filter fun e ↦ ∃ j : Fin T, ts j e ≤ p) =
            cinst.graph.edgeFinset := by
          ext e
          simp only [U, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro he
            by_cases h : ∀ j : Fin T, p < ts j e
            · exact Or.inl ⟨he, h⟩
            · push Not at h; exact Or.inr ⟨he, h⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hU_ge : (m : ℝ) / 2 ≤ (U.card : ℝ) := by
        have hcast : (U.card : ℝ) + covCount ts = (m : ℝ) := by
          rw [← hUc_card]; exact_mod_cast hsum_card
        linarith
      have hslice_eq : ((fun ω ↦ (ω, ts)) ⁻¹' AllCovered) =
          {ω : Sym2 (Fin n) → ℝ | ∀ e ∈ U, p < ω e} := by
        ext ω
        simp only [Set.mem_preimage, hall_iff, Set.mem_ofPred_eq, U, Finset.mem_filter, and_imp]
      rw [hslice_eq]
      have hreal : (thresholdMeasure (Sym2 (Fin n))).real {ω | ∀ e ∈ U, p < ω e} ≤
          Real.exp (-p * (m : ℝ) / 2) := by
        calc (thresholdMeasure (Sym2 (Fin n))).real {ω | ∀ e ∈ U, p < ω e}
            ≤ Real.exp (-∑ _e ∈ U, p) :=
              thresholdMeasure_real_forall_gt_le_exp U (fun _ _ ↦ hp_nn)
          _ = Real.exp (-((U.card : ℝ) * p)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.exp (-p * (m : ℝ) / 2) := by
              refine Real.exp_le_exp.mpr ?_
              have : (m : ℝ) / 2 * p ≤ (U.card : ℝ) * p :=
                mul_le_mul_of_nonneg_right hU_ge hp_nn
              linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
  have hall_le : μ.real AllCovered ≤ 2 * (T : ℝ) * p + Real.exp (-p * (m : ℝ) / 2) := by
    have hprod_le : μ AllCovered ≤ ν BadTS + ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2)) := by
      change (alg3JointMeasure (Fin n) T (Sym2 (Fin n))) AllCovered ≤ _
      rw [alg3JointMeasure_eq_prod, Measure.prod_apply_symm hall_meas]
      calc ∫⁻ ts, (thresholdMeasure (Sym2 (Fin n))) ((fun ω ↦ (ω, ts)) ⁻¹' AllCovered) ∂ν
          ≤ ∫⁻ ts, (if ts ∈ BadTS then (1 : ENNReal)
              else ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2))) ∂ν :=
            lintegral_mono hslice_le
        _ ≤ ∫⁻ ts, (BadTS.indicator (fun _ ↦ (1 : ENNReal)) ts +
              ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2))) ∂ν := by
            refine lintegral_mono fun ts ↦ ?_
            by_cases h : ts ∈ BadTS <;> simp [h]
        _ = (∫⁻ ts, BadTS.indicator (fun _ ↦ (1 : ENNReal)) ts ∂ν) +
              ∫⁻ _ts, ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2)) ∂ν :=
            lintegral_add_right _ measurable_const
        _ = ν BadTS + ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2)) := by
            rw [lintegral_indicator hBad_meas, setLIntegral_const, one_mul, lintegral_const,
              measure_univ, mul_one]
    have htoReal : μ.real AllCovered ≤ ν.real BadTS + Real.exp (-p * (m : ℝ) / 2) := by
      rw [measureReal_def, measureReal_def]
      calc (μ AllCovered).toReal
          ≤ (ν BadTS + ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2))).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
              hprod_le
        _ = (ν BadTS).toReal + (ENNReal.ofReal (Real.exp (-p * (m : ℝ) / 2))).toReal :=
            ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top
        _ = (ν BadTS).toReal + Real.exp (-p * (m : ℝ) / 2) := by
            rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    linarith
  have hcompl : {ωts : (Sym2 (Fin n) → ℝ) × (Fin T → Sym2 (Fin n) → ℝ) |
        ∃ u v, (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 T).Adj u v} =
      AllCoveredᶜ := by
    ext ωts
    simp [AllCovered]
  dsimp only
  change 1 - 2 * (T : ℝ) * p - Real.exp (-p * (m : ℝ) / 2) ≤
    μ.real {ωts | ∃ u v,
      (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 T).Adj u v}
  rw [hcompl, probReal_compl_eq_one_sub hall_meas]
  linarith

/-- **Asymptotic refutation of Lemma 4.4 (`main.tex:419-422`)**: for every `ε > 0` and minimum
edge count `m₀`, there exists a preprocessed spanning-connectivity (`p = 1`, `U₁ = V`) instance
with `m ≥ m₀` edges and a globally optimal LP solution `(x, y, 1)` such that at iteration `j = 1`
(`H₁ = H`), `0 < 𝔼[|E(H₁)|]` and `𝔼[|cov(λ_A¹, H₁)|] ≤ ε · 𝔼[|E(H₁)|]` (in particular, taking
`ε = 1/2 < 1 - 1/e` refutes `𝔼[|cov(λ_A^j, H_j)|] ≥ (1 - 1/e) · 𝔼[|E(H_j)|]`). -/
theorem refute_lemma_expected_coverage_fraction (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      let cinst := completeConnectivityInstance n hn
      cinst.IsPreprocessedConnectivity ∧
      (∃ r₀ : Unit, cinst.terminals r₀ = Finset.univ) ∧
      (∀ [DecidableRel cinst.graph.Adj],
        let T := alg3Rounds cinst.graph.edgeFinset.card
        let μ := alg3JointMeasure (Fin n) T (Sym2 (Fin n))
        m₀ ≤ cinst.graph.edgeFinset.card ∧
        1 ≤ T ∧
        ConnectivityLPFeasible cinst (completeOptX n) (completeOptY n) 1 ∧
        (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → 1 ≤ M') ∧
        ∀ [∀ ω, DecidableRel (sampledSubgraph cinst.graph (completeOptY n) ω).Adj]
          [∀ (ω : Sym2 (Fin n) → ℝ) (ts : Fin T → Sym2 (Fin n) → ℝ), DecidableRel
            (alg3UncoveredSubgraph cinst.toNetworkInstance (completeOptX n)
              (completeOptY n) ω ts 0).Adj],
          0 < ∫ ωts,
            (((sampledSubgraph cinst.graph (completeOptY n) ωts.1).edgeFinset.card : ℕ) : ℝ) ∂μ ∧
          ∀ (hT : 1 ≤ T),
            ∫ ωts,
              ((coveredEdgesIn
                (alg3UncoveredSubgraph cinst.toNetworkInstance (completeOptX n) (completeOptY n)
                  ωts.1 ωts.2 0)
                (alg3RoundAssignment cinst.toNetworkInstance (completeOptX n)
                  (ωts.2 ⟨0, by omega⟩))).card : ℝ) ∂μ ≤
              ε * ∫ ωts,
                (((sampledSubgraph cinst.graph (completeOptY n) ωts.1).edgeFinset.card : ℕ) : ℝ)
                  ∂μ) := by
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (max (m₀ : ℝ) 10) ((64 / δ) ^ (2 : ℕ)))
  have hn10 : 10 ≤ n := by
    have : (10 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_right (m₀ : ℝ) 10).trans (le_max_left _ _)) hn_gt
    exact_mod_cast this.le
  have hn3 : 3 ≤ n := by omega
  have hnm0 : m₀ ≤ n := by
    have : (m₀ : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_left (m₀ : ℝ) 10).trans (le_max_left _ _)) hn_gt
    exact_mod_cast this.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge : 64 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hgt : (64 / δ) ^ (2 : ℕ) ≤ (n : ℝ) := ((le_max_right _ _).trans_lt hn_gt).le
    have h1 := Real.rpow_le_rpow (by positivity) hgt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  refine ⟨n, hn3, (complete_isPreprocessed hn3).1, ⟨(), rfl⟩, ?_⟩
  intro _
  let cinst := completeConnectivityInstance n hn3
  set m := cinst.graph.edgeFinset.card
  have h2m : 2 * m = n * (n - 1) := completeConnectivityInstance_twice_edgeFinset_card hn3
  have hn1_ge9 : 9 ≤ n - 1 := by omega
  have hn1_le : n - 1 ≤ n := Nat.sub_le n 1
  have hm_ge_m0 : m₀ ≤ m := by nlinarith
  have hm_ge3 : 3 ≤ m := by nlinarith
  have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    have hnat : m ≤ n * n := by nlinarith
    have : (m : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [pow_two] using this
  have hlogm_le : Real.log (m : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le_n2
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_le_rpow_div' hn_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hp_le_δ : 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ δ := by
    have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      linarith
    have hsqrt_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hn_rpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hdiv : 64 / (n : ℝ) ^ ((1 : ℝ) / 2) ≤ δ := by
      rw [div_le_iff₀ hsqrt_pos]
      have := (div_le_iff₀ hδ_pos).mp hsqrt_ge
      linarith
    calc 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)
        ≤ (4 * (8 * (n : ℝ) ^ ((1 : ℝ) / 4))) / ((n : ℝ) / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hn1_ge
      _ = 64 * (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) := by ring
      _ ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) := by gcongr
      _ = 64 * (n : ℝ) ^ ((1 : ℝ) / 2) /
            ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← hn_split]
      _ = 64 / (n : ℝ) ^ ((1 : ℝ) / 2) := by field_simp [hsqrt_pos.ne']
      _ ≤ δ := hdiv
  have hp_le1 : 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 := hp_le_δ.trans (min_le_left _ _)
  have hp_le_ε : 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ ε := hp_le_δ.trans (min_le_right _ _)
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hT_ge1 : 1 ≤ alg3Rounds m := by
    rw [alg3Rounds_eq]
    have hden_pos : 0 < 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hpos : 0 < 2 * Real.log (m : ℝ) / (1 - Real.exp (-1)) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hopt := complete_lp_optimal hn3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hp_pos : 0 < 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    positivity
  refine ⟨hm_ge_m0, hT_ge1, hopt.1, hopt.2, ?_⟩
  intro _ _
  have hexp := complete_alg3_first_round_expected_coverage hn3 hT_ge1 hp_le1
  refine ⟨?_, ?_⟩
  · rw [hexp.1]; positivity
  · intro _
    rw [hexp.1, hexp.2]
    have h1 : (m : ℝ) * (4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ 2 =
        (4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          ((m : ℝ) * (4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hp_le_ε (by positivity)

/-- **Asymptotic refutation of Lemma 4.5 (`lem:expected-iterations`, `main.tex:445-448`)**: for
every `ε > 0` and minimum edge count `m₀`, there exists a preprocessed spanning-connectivity
(`p = 1`, `U₁ = V`) instance with `m ≥ m₀` edges and a globally optimal LP solution `(x, y, 1)`
such that after `T = alg3Rounds m` iterations of Algorithm `alg:3`, `Pr[I > T] ≥ 1 - ε`
(contradicting `Pr[I > T] = O(1 / m)`). -/
theorem refute_lemma_expected_iterations (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      let cinst := completeConnectivityInstance n hn
      cinst.IsPreprocessedConnectivity ∧
      (∃ r₀ : Unit, cinst.terminals r₀ = Finset.univ) ∧
      (∀ [DecidableRel cinst.graph.Adj],
        let T := alg3Rounds cinst.graph.edgeFinset.card
        let μ := alg3JointMeasure (Fin n) T (Sym2 (Fin n))
        m₀ ≤ cinst.graph.edgeFinset.card ∧
        ConnectivityLPFeasible cinst (completeOptX n) (completeOptY n) 1 ∧
        (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → 1 ≤ M') ∧
        1 - ε ≤ μ.real {ωts | ∃ u v,
          (alg3UncoveredSubgraph cinst.toNetworkInstance (completeOptX n) (completeOptY n)
            ωts.1 ωts.2 T).Adj u v}) := by
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (max (m₀ : ℝ) 10) ((10240 / δ) ^ (2 : ℕ)))
  have hn10 : 10 ≤ n := by
    have : (10 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_right (m₀ : ℝ) 10).trans (le_max_left _ _)) hn_gt
    exact_mod_cast this.le
  have hn3 : 3 ≤ n := by omega
  have hnm0 : m₀ ≤ n := by
    have : (m₀ : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_left (m₀ : ℝ) 10).trans (le_max_left _ _)) hn_gt
    exact_mod_cast this.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge : 10240 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hgt : (10240 / δ) ^ (2 : ℕ) ≤ (n : ℝ) := ((le_max_right _ _).trans_lt hn_gt).le
    have h1 := Real.rpow_le_rpow (by positivity) hgt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  refine ⟨n, hn3, (complete_isPreprocessed hn3).1, ⟨(), rfl⟩, ?_⟩
  intro _
  let cinst := completeConnectivityInstance n hn3
  set m := cinst.graph.edgeFinset.card
  let p := 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ)
  have h2m : 2 * m = n * (n - 1) := completeConnectivityInstance_twice_edgeFinset_card hn3
  have hn1_ge9 : 9 ≤ n - 1 := by omega
  have hn1_le : n - 1 ≤ n := Nat.sub_le n 1
  have hm_ge_m0 : m₀ ≤ m := by nlinarith
  have hm_ge10 : 10 ≤ m := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    have hnat : m ≤ n * n := by nlinarith
    have : (m : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [pow_two] using this
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
    rw [Real.le_log_iff_exp_le hm_pos]
    linarith
  have hlogm_le : Real.log (m : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log hm_pos hm_le_n2
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_le_rpow_div' hn_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hT_le : (alg3Rounds m : ℝ) ≤ 5 * Real.log (m : ℝ) := by
    rw [alg3Rounds_eq]
    have hden_gt : (1 : ℝ) / 2 < 1 - Real.exp (-1) := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      linarith
    have hfrac_le : 2 * Real.log (m : ℝ) / (1 - Real.exp (-1)) ≤ 4 * Real.log (m : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hceil_lt := Nat.ceil_lt_add_one (a := 2 * Real.log (m : ℝ) / (1 - Real.exp (-1)))
      (div_nonneg (by linarith) (by linarith))
    linarith
  have hsqrt_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hp_le : p ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) := by
    have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      linarith
    calc p = 4 * Real.log (m : ℝ) / ((n - 1 : ℕ) : ℝ) := rfl
      _ ≤ (4 * (8 * (n : ℝ) ^ ((1 : ℝ) / 4))) / ((n : ℝ) / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hn1_ge
      _ = 64 * (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) := by ring
  have h2Tp_le : 2 * (alg3Rounds m : ℝ) * p ≤ δ / 2 := by
    have hT_rpow : (alg3Rounds m : ℝ) ≤ 40 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
    have hprod_rpow : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) =
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hdiv : 5120 / (n : ℝ) ^ ((1 : ℝ) / 2) ≤ δ / 2 := by
      rw [div_le_iff₀ hsqrt_pos]
      have := (div_le_iff₀ hδ_pos).mp hsqrt_ge
      linarith
    have hp_nn : 0 ≤ p := by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      positivity
    calc 2 * (alg3Rounds m : ℝ) * p
        ≤ 2 * (40 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (64 * (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) := by
          have h1 : 2 * (alg3Rounds m : ℝ) * p ≤ 2 * (40 * (n : ℝ) ^ ((1 : ℝ) / 4)) * p := by
            gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hp_le (by positivity))
      _ = 5120 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) / (n : ℝ) := by ring
      _ = 5120 * (n : ℝ) ^ ((1 : ℝ) / 2) /
            ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hprod_rpow, ← hn_split]
      _ = 5120 / (n : ℝ) ^ ((1 : ℝ) / 2) := by field_simp [hsqrt_pos.ne']
      _ ≤ δ / 2 := hdiv
  have hp_le1 : p ≤ 1 := by
    have hT_ge1 : (1 : ℝ) ≤ (alg3Rounds m : ℝ) := by
      rw [alg3Rounds_eq]
      have hden_pos : 0 < 1 - Real.exp (-1) := by
        have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      have hpos : 0 < 2 * Real.log (m : ℝ) / (1 - Real.exp (-1)) := by positivity
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hp_nn : 0 ≤ p := by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      positivity
    have hδ1 : δ ≤ 1 := min_le_left _ _
    nlinarith
  have hexp_le : Real.exp (-p * (m : ℝ) / 2) ≤ δ / 2 := by
    have hpm_eq : p * (m : ℝ) / 2 = (n : ℝ) * Real.log (m : ℝ) := by
      have hm_real : (m : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
        have hcast : 2 * (m : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
        linarith
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
      simp only [p, hm_real]
      field_simp [hn1_ne]
      ring
    have hn_ge_inv : 2 / δ ≤ (n : ℝ) := by
      have h1 : (10240 / δ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hsqrt_ge
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left h2 hsqrt_pos.le
          _ = (n : ℝ) := hn_split.symm
      have : 2 / δ ≤ 10240 / δ := div_le_div_of_nonneg_right (by norm_num) hδ_pos.le
      linarith
    have hexp_bound : Real.exp (-((n : ℝ) * Real.log (m : ℝ))) ≤ 1 / (n : ℝ) := by
      calc Real.exp (-((n : ℝ) * Real.log (m : ℝ)))
          ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp (n : ℝ))⁻¹ := Real.exp_neg _
        _ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos (by linarith [Real.add_one_le_exp (n : ℝ)])
        _ = 1 / (n : ℝ) := (one_div _).symm
    have hinv_le : 1 / (n : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hn_pos]
      have := (div_le_iff₀ hδ_pos).mp hn_ge_inv
      linarith
    have hneg : -p * (m : ℝ) / 2 = -((n : ℝ) * Real.log (m : ℝ)) := by linarith
    rw [hneg]
    exact hexp_bound.trans hinv_le
  have hcore := complete_alg3_uncovered_after_rounds_prob_ge hn3 (alg3Rounds m) hp_le1
  have hopt := complete_lp_optimal hn3
  have hδε : δ ≤ ε := min_le_right _ _
  refine ⟨hm_ge_m0, hopt.1, hopt.2, ?_⟩
  linarith

/-- **Direct disproof of Lemma 4.4 (`main.tex:419-422`)**: the universal inequality
`𝔼[|cov(λ_A¹, H₁)|] ≥ (1 - 1/e) · 𝔼[|E(H₁)|]` fails even on preprocessed spanning-connectivity
(`p = 1`, `U₁ = V`) instances with globally optimal LP solutions. -/
theorem not_lemma_expected_coverage_fraction :
    ¬ (∀ (V ι τ : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
      (cinst : ConnectivityInstance V ι τ) [DecidableRel cinst.graph.Adj],
      cinst.IsPreprocessedConnectivity →
      (∃ r₀ : τ, cinst.terminals r₀ = Finset.univ) →
      ∀ x y M, ConnectivityLPFeasible cinst x y M →
        (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → M ≤ M') →
        let T := alg3Rounds cinst.graph.edgeFinset.card
        let μ := alg3JointMeasure V T ι
        ∀ (hT : 1 ≤ T)
          [∀ ω, DecidableRel (sampledSubgraph cinst.graph y ω).Adj]
          [∀ (ω : Sym2 V → ℝ) (ts : Fin T → ι → ℝ), DecidableRel
            (alg3UncoveredSubgraph cinst.toNetworkInstance x y ω ts 0).Adj],
          (1 - Real.exp (-1)) *
            ∫ ωts, (((sampledSubgraph cinst.graph y ωts.1).edgeFinset.card : ℕ) : ℝ) ∂μ ≤
            ∫ ωts,
              ((coveredEdgesIn
                (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 0)
                (alg3RoundAssignment cinst.toNetworkInstance x
                  (ωts.2 ⟨0, by omega⟩))).card : ℝ) ∂μ) := by
  classical
  intro hall
  have hden_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨n, hn, hpre, hspan, hspec⟩ :=
    refute_lemma_expected_coverage_fraction ((1 - Real.exp (-1)) / 2) (by linarith) 1
  obtain ⟨_, hT, hLP, hopt, hexp⟩ := hspec
  obtain ⟨hpos, hle⟩ := hexp
  have hge := hall (Fin n) (Sym2 (Fin n)) Unit (completeConnectivityInstance n hn) hpre hspan
    (completeOptX n) (completeOptY n) 1 hLP hopt hT
  have hle' := hle hT
  nlinarith

/-- **Direct disproof of Lemma 4.5 (`lem:expected-iterations`, `main.tex:445-448`)**: there is no
constant `C > 0` such that `Pr[I > T] ≤ C / m` holds for all sufficiently large preprocessed
spanning-connectivity (`p = 1`, `U₁ = V`) instances and globally optimal LP solutions. -/
theorem not_lemma_expected_iterations :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ,
      ∀ (V ι τ : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
        (cinst : ConnectivityInstance V ι τ) [DecidableRel cinst.graph.Adj],
        cinst.IsPreprocessedConnectivity →
        (∃ r₀ : τ, cinst.terminals r₀ = Finset.univ) →
        m₀ ≤ cinst.graph.edgeFinset.card →
        ∀ x y M, ConnectivityLPFeasible cinst x y M →
          (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → M ≤ M') →
          let T := alg3Rounds cinst.graph.edgeFinset.card
          let μ := alg3JointMeasure V T ι
          μ.real {ωts | ∃ u v,
            (alg3UncoveredSubgraph cinst.toNetworkInstance x y ωts.1 ωts.2 T).Adj u v} ≤
            C / (cinst.graph.edgeFinset.card : ℝ)) := by
  classical
  rintro ⟨C, hC, m₀, hall⟩
  let M₀ : ℕ := max m₀ (Nat.ceil (4 * C) + 1)
  obtain ⟨n, hn, hpre, hspan, hspec⟩ :=
    refute_lemma_expected_iterations (1 / 2) (by norm_num) M₀
  obtain ⟨hmM0, hLP, hopt, hge⟩ := hspec
  have hm0 : m₀ ≤ (completeConnectivityInstance n hn).graph.edgeFinset.card :=
    (le_max_left _ _).trans hmM0
  have hle := hall (Fin n) (Sym2 (Fin n)) Unit (completeConnectivityInstance n hn) hpre hspan
    hm0 (completeOptX n) (completeOptY n) 1 hLP hopt
  have hm_ge : (4 * C : ℝ) < ((completeConnectivityInstance n hn).graph.edgeFinset.card : ℝ) := by
    have h1 : Nat.ceil (4 * C) + 1 ≤ (completeConnectivityInstance n hn).graph.edgeFinset.card :=
      (le_max_right _ _).trans hmM0
    have h2 : (4 * C : ℝ) ≤ (Nat.ceil (4 * C) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (4 * C) + 1 : ℕ) : ℝ) ≤
        ((completeConnectivityInstance n hn).graph.edgeFinset.card : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hm_pos : (0 : ℝ) < ((completeConnectivityInstance n hn).graph.edgeFinset.card : ℝ) := by
    linarith
  have hdiv_lt : C / ((completeConnectivityInstance n hn).graph.edgeFinset.card : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hm_pos]
    linarith
  linarith

end Lemma44And45Refutations

end Papers.arxiv_2605_06899
