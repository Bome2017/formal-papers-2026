module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.RandLowerBoundTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised `k`-Round Lower Bound: Transcript Independence, Posterior Mass & Query Prefix

Formalizes Sections 3.2–3.4 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `k-round-lb-updated.tex:190-443`):

- Certified YES/NO pairs and transcript events `transcriptEvent` (`def:transcript-events`).
- `DetDemandAlg.roundHist_eq_iff` and `condPMF_pi_rectangle` (Lemma `lem:transcript-independence`).
- `lem_posterior_mass` (Lemma `lem:posterior-mass`).
- `lem_edge_probability` (Lemma `lem:edge-probability`).
- `lem_query_prefix` (Lemma `lem:query-prefix`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Probability.PMF

/-! ### Sections 3.2–3.4: Transcript Events, Residual Sets, Posterior & Prefix Bounds -/

/-- The certified YES pair (at most one) of a single demand query `(q, ans)`. -/
def queryYesPairs {n : ℕ} (q : DemandQuery n) (ans : Option (Fin n)) : Finset (Fin n × Fin n) :=
  match ans with
  | some v => {(q.u, v)}
  | none => ∅

/-- The certified NO pairs of a single demand query `(q, ans)`: all `(q.u, w)` strictly preceding
the returned neighbour `v` in `q.perm`, or all `{q.u} × R` if `ans = none`. -/
def queryNoPairs {n : ℕ} (q : DemandQuery n) (ans : Option (Fin n)) : Finset (Fin n × Fin n) :=
  match ans with
  | some v => (Finset.univ.filter fun w : Fin n ↦ q.perm.symm w < q.perm.symm v).image (q.u, ·)
  | none => Finset.univ.image (q.u, ·)

/-- Union of certified YES pairs across a history `H` of answered queries. -/
def histYesPairs {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) : Finset (Fin n × Fin n) :=
  H.foldr (fun qa acc ↦ queryYesPairs qa.1 qa.2 ∪ acc) ∅

/-- Union of certified NO pairs across a history `H` of answered queries. -/
def histNoPairs {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) : Finset (Fin n × Fin n) :=
  H.foldr (fun qa acc ↦ queryNoPairs qa.1 qa.2 ∪ acc) ∅

/-- Left endpoints of certified YES pairs incident on right vertex `v` in history `H`. -/
def histYesRows {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ (u, v) ∈ histYesPairs H

/-- Left endpoints of certified NO pairs incident on right vertex `v` in history `H`. -/
def histNoRows {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ (u, v) ∈ histNoPairs H

/-- **Definition `def:transcript-events`** (`k-round-lb-updated.tex:256`), single-column event
`E_τ(v)`: all YES rows of `v` in `H` are edges and all NO rows of `v` in `H` are non-edges. -/
def colTranscriptEvent {n k : ℕ} (H : List (DemandQuery n × Option (Fin n))) (v : Fin n) :
    Set (ColumnState n k) :=
  {c | (∀ u ∈ histYesRows H v, c.2 u = true) ∧ (∀ u ∈ histNoRows H v, c.2 u = false)}

/-- **Definition `def:transcript-events`**, full transcript event `E_τ = ⋂_{v ∈ R} E_τ(v)`. -/
def transcriptEvent {n k : ℕ} (H : List (DemandQuery n × Option (Fin n))) :
    Set (LayeredConfig n k) :=
  {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v}

/-- Characterization of a single demand query's answer via `queryYesPairs` and `queryNoPairs`. -/
theorem dem_eq_iff_yes_no {n : ℕ} (G : BipartiteGraph n) (q : DemandQuery n)
    (ans : Option (Fin n)) :
    dem G q = ans ↔
      (∀ e ∈ queryYesPairs q ans, G e = true) ∧ (∀ e ∈ queryNoPairs q ans, G e = false) := by
  cases ans with
  | none =>
    simp only [queryYesPairs, queryNoPairs, Finset.notMem_empty, false_implies, implies_true,
      true_and, Finset.mem_image, Finset.mem_univ, forall_exists_index]
    rw [dem_eq_none_iff]
    constructor
    · rintro h e x rfl; exact h x
    · intro h x; exact h (q.u, x) x rfl
  | some v =>
    simp only [queryYesPairs, queryNoPairs, Finset.mem_singleton, forall_eq, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact dem_eq_some_iff

/-- Extract the answered query history through round `r` (a `List` of `r` round-lists) of a
deterministic `k`-round `q`-query algorithm on graph `G`. -/
def DetDemandAlg.roundHist {n k q : ℕ} {β : Type*} :
    ∀ (r : ℕ), r ≤ k → DetDemandAlg n β k q → BipartiteGraph n →
      List (List (DemandQuery n × Option (Fin n)))
  | 0, _, _, _ => []
  | r + 1, hr, DetDemandAlg.step qs _ next, G =>
    let ans : Fin qs.length → Option (Fin n) := fun i ↦ dem G (qs[i.1]'i.isLt)
    let roundPairs : List (DemandQuery n × Option (Fin n)) :=
      (List.finRange qs.length).map fun i ↦ (qs[i.1]'i.isLt, ans i)
    roundPairs :: (next ans).roundHist r (Nat.le_of_succ_le_succ hr) G

/-- Extract the query list asked in round `r + 1` (`r < k`) of a deterministic `k`-round algorithm
on graph `G`. -/
def DetDemandAlg.roundQueries {n k q : ℕ} {β : Type*} :
    ∀ (r : ℕ), r < k → DetDemandAlg n β k q → BipartiteGraph n → List (DemandQuery n)
  | 0, _, DetDemandAlg.step qs _ _, _ => qs
  | r + 1, hr, DetDemandAlg.step qs _ next, G =>
    (next fun i ↦ dem G (qs[i.1]'i.isLt)).roundQueries r (Nat.lt_of_succ_lt_succ hr) G

/-- Every round asks at most `q` queries. -/
theorem DetDemandAlg.roundQueries_length_le {n k q : ℕ} {β : Type*} :
    ∀ (r : ℕ) (hr : r < k) (alg : DetDemandAlg n β k q) (G : BipartiteGraph n),
      (alg.roundQueries r hr G).length ≤ q
  | 0, _, DetDemandAlg.step _ hlen _, _ => hlen
  | r + 1, hr, DetDemandAlg.step _ _ next, G =>
    (next _).roundQueries_length_le r (Nat.lt_of_succ_lt_succ hr) G

/-- **Lemma `lem:transcript-independence`** (deterministic characterization):
For any deterministic algorithm `alg`, round `r ≤ k`, and reference graph `G₀`, a graph `G`
produces the exact same `r`-round transcript `τ = alg.roundHist r hr G₀` if and only if `G`
satisfies all YES and NO constraints of `τ.flatten`. Moreover, whenever `alg.roundHist r hr G = τ`,
`G` elicits the exact same round-`r+1` queries (when `r < k`) and the exact same final output
(when `r = k`). -/
theorem DetDemandAlg.roundHist_eq_iff {n k q : ℕ} {β : Type*} :
    ∀ (r : ℕ) (hr : r ≤ k) (alg : DetDemandAlg n β k q) (G₀ G : BipartiteGraph n),
      (alg.roundHist r hr G = alg.roundHist r hr G₀ ↔
        (∀ e ∈ histYesPairs (alg.roundHist r hr G₀).flatten, G e = true) ∧
        (∀ e ∈ histNoPairs (alg.roundHist r hr G₀).flatten, G e = false)) ∧
      (alg.roundHist r hr G = alg.roundHist r hr G₀ →
        ∀ (hrlt : r < k), alg.roundQueries r hrlt G = alg.roundQueries r hrlt G₀) ∧
      (r = k → alg.roundHist r hr G = alg.roundHist r hr G₀ → alg.eval G = alg.eval G₀)
  | 0, _, alg, G₀, G => by
    cases alg with
    | done out =>
      refine ⟨?_, fun _ hrlt ↦ (Nat.not_lt_zero 0 hrlt).elim, fun _ _ ↦ by
        rw [DetDemandAlg.eval_done, DetDemandAlg.eval_done]⟩
      simp [DetDemandAlg.roundHist, histYesPairs, histNoPairs]
    | step qs _ _ =>
      refine ⟨?_, fun _ _ ↦ rfl, fun h _ ↦ by omega⟩
      simp [DetDemandAlg.roundHist, histYesPairs, histNoPairs]
  | r + 1, hr, DetDemandAlg.step qs hlen next, G₀, G => by
    set ans₀ : Fin qs.length → Option (Fin n) := fun i ↦ dem G₀ (qs[i.1]'i.isLt)
    set ans : Fin qs.length → Option (Fin n) := fun i ↦ dem G (qs[i.1]'i.isLt)
    set rp₀ := (List.finRange qs.length).map fun i ↦ (qs[i.1]'i.isLt, ans₀ i)
    set rp := (List.finRange qs.length).map fun i ↦ (qs[i.1]'i.isLt, ans i)
    have hfold_append : ∀ (l₁ l₂ : List (DemandQuery n × Option (Fin n))),
        histYesPairs (l₁ ++ l₂) = histYesPairs l₁ ∪ histYesPairs l₂ ∧
        histNoPairs (l₁ ++ l₂) = histNoPairs l₁ ∪ histNoPairs l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [histYesPairs, histNoPairs]
      | cons a l₁ ih =>
        simp only [List.cons_append, histYesPairs, histNoPairs, List.foldr_cons] at ih ⊢
        exact ⟨by rw [ih.1, Finset.union_assoc], by rw [ih.2, Finset.union_assoc]⟩
    have hmem_rp₀ : ∀ e,
        (e ∈ histYesPairs rp₀ ↔ ∃ i : Fin qs.length, e ∈ queryYesPairs (qs[i.1]'i.isLt) (ans₀ i)) ∧
        (e ∈ histNoPairs rp₀ ↔
          ∃ i : Fin qs.length, e ∈ queryNoPairs (qs[i.1]'i.isLt) (ans₀ i)) := by
      have hgen : ∀ (l : List (DemandQuery n × Option (Fin n))) (e : Fin n × Fin n),
          (e ∈ histYesPairs l ↔ ∃ qa ∈ l, e ∈ queryYesPairs qa.1 qa.2) ∧
          (e ∈ histNoPairs l ↔ ∃ qa ∈ l, e ∈ queryNoPairs qa.1 qa.2) := by
        intro l e
        induction l with
        | nil => simp [histYesPairs, histNoPairs]
        | cons a l ih =>
          have hy : histYesPairs (a :: l) = queryYesPairs a.1 a.2 ∪ histYesPairs l := rfl
          have hn' : histNoPairs (a :: l) = queryNoPairs a.1 a.2 ∪ histNoPairs l := rfl
          rw [hy, hn']
          simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
          exact ⟨by rw [ih.1], by rw [ih.2]⟩
      intro e
      have h := hgen rp₀ e
      simp only [rp₀, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and] at h
      exact h
    have hans_eq : ans = ans₀ ↔
        (∀ e ∈ histYesPairs rp₀, G e = true) ∧ (∀ e ∈ histNoPairs rp₀, G e = false) := by
      constructor
      · intro h
        refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
        · obtain ⟨i, hi⟩ := (hmem_rp₀ e).1.mp he
          have hi_eq : dem G (qs[i.1]'i.isLt) = ans₀ i := congrFun h i
          exact ((dem_eq_iff_yes_no G _ _).mp hi_eq).1 e hi
        · obtain ⟨i, hi⟩ := (hmem_rp₀ e).2.mp he
          have hi_eq : dem G (qs[i.1]'i.isLt) = ans₀ i := congrFun h i
          exact ((dem_eq_iff_yes_no G _ _).mp hi_eq).2 e hi
      · rintro ⟨hy, hn⟩
        funext i
        exact (dem_eq_iff_yes_no G (qs[i.1]'i.isLt) (ans₀ i)).mpr
          ⟨fun e he ↦ hy e ((hmem_rp₀ e).1.mpr ⟨i, he⟩),
           fun e he ↦ hn e ((hmem_rp₀ e).2.mpr ⟨i, he⟩)⟩
    have hrp_eq : rp = rp₀ ↔ ans = ans₀ := by
      constructor
      · intro h
        funext i
        have hi := congrArg (fun l ↦ l[i.1]?) h
        have hlen1 : i.1 < rp.length := by simp [rp]
        have hlen2 : i.1 < rp₀.length := by simp [rp₀]
        rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hi
        simp only [rp, rp₀, List.getElem_map, List.getElem_finRange, Option.some.injEq,
          Prod.mk.injEq] at hi
        exact hi.2
      · intro h; simp [rp, rp₀, h]
    have hih := (next ans₀).roundHist_eq_iff r (Nat.le_of_succ_le_succ hr) G₀ G
    have hflat : ((DetDemandAlg.step qs hlen next).roundHist (r + 1) hr G₀).flatten =
        rp₀ ++ ((next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G₀).flatten := by
      simp only [DetDemandAlg.roundHist, List.flatten_cons]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hflat, (hfold_append _ _).1, (hfold_append _ _).2]
      simp only [DetDemandAlg.roundHist, List.cons.injEq]
      constructor
      · rintro ⟨hrp, htail⟩
        have ha : ans = ans₀ := hrp_eq.mp hrp
        have htail' : (next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G =
            (next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G₀ := by
          simpa [ans, ans₀, ha] using htail
        have h1 := hans_eq.mp ha
        have h2 := hih.1.mp htail'
        refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
        · rcases Finset.mem_union.mp he with h | h
          · exact h1.1 e h
          · exact h2.1 e h
        · rcases Finset.mem_union.mp he with h | h
          · exact h1.2 e h
          · exact h2.2 e h
      · rintro ⟨hy, hn⟩
        have ha : ans = ans₀ := hans_eq.mpr
          ⟨fun e he ↦ hy e (Finset.mem_union_left _ he),
           fun e he ↦ hn e (Finset.mem_union_left _ he)⟩
        refine ⟨hrp_eq.mpr ha, ?_⟩
        have htail' := hih.1.mpr
          ⟨fun e he ↦ hy e (Finset.mem_union_right _ he),
           fun e he ↦ hn e (Finset.mem_union_right _ he)⟩
        simpa [ans, ans₀, ha] using htail'
    · intro hhist hrlt
      simp only [DetDemandAlg.roundHist, List.cons.injEq] at hhist
      have ha : ans = ans₀ := hrp_eq.mp hhist.1
      simp only [DetDemandAlg.roundQueries]
      have htail : (next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G =
          (next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G₀ := by
        simpa [ans, ans₀, ha] using hhist.2
      rw [show (fun i : Fin qs.length ↦ dem G (qs[i.1]'i.isLt)) = ans₀ from ha]
      exact hih.2.1 htail (Nat.lt_of_succ_lt_succ hrlt)
    · intro hrk hhist
      simp only [DetDemandAlg.roundHist, List.cons.injEq] at hhist
      have ha : ans = ans₀ := hrp_eq.mp hhist.1
      rw [DetDemandAlg.eval_step, DetDemandAlg.eval_step]
      simp only [Fin.getElem_fin]
      have htail : (next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G =
          (next ans₀).roundHist r (Nat.le_of_succ_le_succ hr) G₀ := by
        simpa [ans, ans₀, ha] using hhist.2
      rw [show (fun i : Fin qs.length ↦ dem G (qs[i.1]'i.isLt)) = ans₀ from ha]
      exact hih.2.2 (by omega) htail

/-- Equivalence between `G ∈ transcriptEvent H` and the pairwise YES/NO constraints. -/
theorem mem_transcriptEvent_iff {n k : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (ω : LayeredConfig n k) :
    ω ∈ transcriptEvent H ↔
      (∀ e ∈ histYesPairs H, ω.graph e = true) ∧ (∀ e ∈ histNoPairs H, ω.graph e = false) := by
  simp only [transcriptEvent, colTranscriptEvent, Set.mem_ofPred_eq, histYesRows, histNoRows,
    Finset.mem_filter, Finset.mem_univ, true_and, LayeredConfig.graph_apply]
  constructor
  · intro h
    exact ⟨fun e he ↦ (h e.2).1 e.1 he, fun e he ↦ (h e.2).2 e.1 he⟩
  · rintro ⟨hy, hn⟩ v
    exact ⟨fun u hu ↦ hy (u, v) hu, fun u hu ↦ hn (u, v) hu⟩

/-- **Lemma `lem:posterior-mass`** (`k-round-lb-updated.tex:311`):
If `2 ^ k ≤ n` (so `n^{1/k} ≥ 2`), `v` has no certified YES pairs in `H`, and
`|NO(v, H)| ≤ n^{r/k}` (or `r = 0` and `|NO(v, H)| = 0`), then for every `i ≥ r`,
`Pr[c.1 = i | colTranscriptEvent H v] ≥ (1 / 4) * layerProb k α i`. -/
theorem lem_posterior_mass {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (_hrk : r ≤ k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n))) (v : Fin n)
    (hnoYes : histYesRows H v = ∅)
    (hnoCard : (histNoRows H v).card ≤ if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊)
    (hpos : 0 < pmfProb (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
      (colTranscriptEvent H v))
    (i : Fin (k + 1)) (hir : r ≤ i.1) :
    (1 / 4 : ℝ) * layerProb k α i ≤
      pmfProb (condPMF (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
        (colTranscriptEvent H v) hpos) {c | c.1 = i} := by
  classical
  have hn1 : 1 ≤ n := by omega
  set colD := columnDist (n := n) (k := k) hn1 α hα0 hkα
  rw [pmfProb_condPMF]
  have hjoint : pmfProb colD ({c | c.1 = i} ∩ colTranscriptEvent H v) =
      layerProb k α i * (1 - layerEdgeProb n k i) ^ (histNoRows H v).card := by
    rw [pmfProb_eq_sum, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · have hterm : ∀ col : Fin n → Bool,
          (if (i, col) ∈ ({c : ColumnState n k | c.1 = i} ∩ colTranscriptEvent H v) then
            (colD (i, col)).toReal else 0) =
          layerProb k α i * ((colEdgesPMF hn1 i col).toReal *
            ∏ u : Fin n,
              if u ∈ histNoRows H v then (if col u = false then (1 : ℝ) else 0) else 1) := by
        intro col
        have hmem_iff : (i, col) ∈ ({c : ColumnState n k | c.1 = i} ∩ colTranscriptEvent H v) ↔
            ∀ u ∈ histNoRows H v, col u = false := by
          simp [colTranscriptEvent, hnoYes]
        by_cases h : ∀ u ∈ histNoRows H v, col u = false
        · have hm : (i, col) ∈ ({c : ColumnState n k | c.1 = i} ∩ colTranscriptEvent H v) :=
            hmem_iff.mpr h
          simp only [hm, ↓reduceIte, colD, columnDist_toReal]
          have hprod1 : (∏ u : Fin n, if u ∈ histNoRows H v then
              (if col u = false then (1 : ℝ) else 0) else 1) = 1 :=
            Finset.prod_eq_one fun u _ ↦ by
              by_cases hu : u ∈ histNoRows H v
              · simp [hu, h u hu]
              · simp [hu]
          rw [hprod1, mul_one]
        · have hm : (i, col) ∉ ({c : ColumnState n k | c.1 = i} ∩ colTranscriptEvent H v) :=
            fun hm' ↦ h (hmem_iff.mp hm')
          simp only [hm, ↓reduceIte]
          push Not at h
          rcases h with ⟨u₀, hu₀, hcu₀⟩
          have hprod0 : (∏ u : Fin n, if u ∈ histNoRows H v then
              (if col u = false then (1 : ℝ) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀, hcu₀])
          rw [hprod0, mul_zero, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← pmfExpect_eq_sum, colEdgesPMF_eq]
      rw [pmfExpect_pi_prod
        (fun _ : Fin n ↦ bernoulliPMF (layerEdgeProb n k i) (layerEdgeProb_mem_Icc hn1 i).1
          (layerEdgeProb_mem_Icc hn1 i).2)
        (fun u b ↦ if u ∈ histNoRows H v then (if b = false then (1 : ℝ) else 0) else 1)]
      have hfac : ∀ u : Fin n,
          pmfExpect (bernoulliPMF (layerEdgeProb n k i) (layerEdgeProb_mem_Icc hn1 i).1
              (layerEdgeProb_mem_Icc hn1 i).2)
            (fun b ↦ if u ∈ histNoRows H v then (if b = false then (1 : ℝ) else 0) else 1) =
          if u ∈ histNoRows H v then 1 - layerEdgeProb n k i else 1 := fun u ↦ by
        split_ifs with hu
        · rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal]; simp
        · rw [pmfExpect_const]
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hfilt : (Finset.univ.filter fun u : Fin n ↦ u ∈ histNoRows H v) = histNoRows H v := by
        ext u; simp
      rw [hfilt, Finset.prod_const]
    · intro j _ hj
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      have hm : (j, col) ∉ ({c : ColumnState n k | c.1 = i} ∩ colTranscriptEvent H v) :=
        fun h ↦ hj h.1
      simp [hm]
    · simp
  rw [hjoint]
  have hpow_ge : (1 / 4 : ℝ) ≤ (1 - layerEdgeProb n k i) ^ (histNoRows H v).card := by
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, Nat.le_zero] at hnoCard
      rw [hnoCard, pow_zero]; norm_num
    · simp only [hr0, ↓reduceIte] at hnoCard
      set x : ℝ := (n : ℝ) ^ ((r : ℝ) / (k : ℝ))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hx_ge2 : (2 : ℝ) ≤ x := by
        have h2k_r : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2k
        have h1 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          have hpow := Real.rpow_le_rpow (by positivity) h2k_r (by positivity : 0 ≤ (1 : ℝ) / k)
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)] at hpow
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one] at hpow
          exact hpow
        have h2 : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ x := by
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
          exact div_le_div_of_nonneg_right hr1 (by positivity)
        exact h1.trans h2
      have hpi_le : layerEdgeProb n k i ≤ 1 / x := by
        rw [layerEdgeProb_eq, one_div]
        refine inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) ?_
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hir) (by positivity)
      have hcard_le : ((histNoRows H v).card : ℝ) ≤ x :=
        (Nat.cast_le.mpr hnoCard).trans (Nat.floor_le (by positivity))
      have hbase_nn : 0 ≤ 1 - 1 / x := by
        have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx_ge2
        linarith
      have hbase_le1 : 1 - 1 / x ≤ 1 := by
        have hinv : 0 ≤ 1 / x := by positivity
        linarith
      calc
        (1 / 4 : ℝ) ≤ (1 - 1 / x) ^ x := one_fourth_le_one_sub_inv_rpow hx_ge2
        _ ≤ (1 - 1 / x) ^ ((histNoRows H v).card : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by
                have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx_ge2
                linarith) hbase_le1 hcard_le
        _ = (1 - 1 / x) ^ (histNoRows H v).card := Real.rpow_natCast _ _
        _ ≤ (1 - layerEdgeProb n k i) ^ (histNoRows H v).card :=
              pow_le_pow_left₀ hbase_nn (by linarith) _
  have hden_le1 : pmfProb colD (colTranscriptEvent H v) ≤ 1 := pmfProb_le_one _ _
  have hlp_nn : 0 ≤ layerProb k α i := by
    rw [layerProb_eq]; split_ifs <;> linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Single-column conditional edge probability given layer `i`: for an uncertified row `u`,
`Pr[c.1 = i ∧ c.2 u = true | colTranscriptEvent H v]` equals `p_i` times the layer posterior. -/
theorem condPMF_col_layer_edge {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (hkα : (k : ℝ) * α ≤ 1) (H : List (DemandQuery n × Option (Fin n))) (v u : Fin n)
    (huYes : u ∉ histYesRows H v) (huNo : u ∉ histNoRows H v)
    (hpos : 0 < pmfProb (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v))
    (i : Fin (k + 1)) :
    pmfProb (condPMF (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v) hpos)
      {c | c.1 = i ∧ c.2 u = true} =
    layerEdgeProb n k i *
      pmfProb (condPMF (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v) hpos)
        {c | c.1 = i} := by
  classical
  set colD := columnDist (n := n) (k := k) hn α hα0 hkα
  rw [pmfProb_condPMF, pmfProb_condPMF, ← mul_div_assoc]
  congr 1
  have hcalc : ∀ (reqU : Bool),
      pmfProb colD ({c | c.1 = i ∧ (reqU = true → c.2 u = true)} ∩ colTranscriptEvent H v) =
      layerProb k α i *
        ∏ w : Fin n,
          if w = u ∧ reqU = true then layerEdgeProb n k i
          else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
          else if w ∈ histYesRows H v then layerEdgeProb n k i
          else if w ∈ histNoRows H v then 1 - layerEdgeProb n k i
          else 1 := by
    intro reqU
    rw [pmfProb_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · have hterm : ∀ col : Fin n → Bool,
          (if (i, col) ∈ ({c : ColumnState n k | c.1 = i ∧ (reqU = true → c.2 u = true)} ∩
              colTranscriptEvent H v) then (colD (i, col)).toReal else 0) =
          layerProb k α i * ((colEdgesPMF hn i col).toReal *
            ∏ w : Fin n,
              if w = u ∧ reqU = true then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
              else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
              else 1) := by
        intro col
        have hmem_iff : (i, col) ∈ ({c : ColumnState n k | c.1 = i ∧ (reqU = true → c.2 u = true)} ∩
            colTranscriptEvent H v) ↔
            (reqU = true → col u = true) ∧ (∀ w ∈ histYesRows H v, col w = true) ∧
              (∀ w ∈ histNoRows H v, col w = false) := by
          simp [colTranscriptEvent]
        by_cases h : (reqU = true → col u = true) ∧ (∀ w ∈ histYesRows H v, col w = true) ∧
            (∀ w ∈ histNoRows H v, col w = false)
        · have hm := hmem_iff.mpr h
          simp only [hm, ↓reduceIte, colD, columnDist_toReal]
          have hp1 : (∏ w : Fin n,
              if w = u ∧ reqU = true then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
              else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
              else 1) = 1 := by
            refine Finset.prod_eq_one fun w _ ↦ ?_
            by_cases h1 : w = u ∧ reqU = true
            · rcases h1 with ⟨rfl, hreq⟩
              simp [hreq, h.1 hreq]
            · simp only [h1, ↓reduceIte]
              by_cases h2 : w ∈ histYesRows H v ∧ w ∈ histNoRows H v
              · exfalso
                have ht := h.2.1 w h2.1
                have hf := h.2.2 w h2.2
                rw [ht] at hf; cases hf
              · simp only [h2, ↓reduceIte]
                by_cases h3 : w ∈ histYesRows H v
                · simp [h3, h.2.1 w h3]
                · simp only [h3, ↓reduceIte]
                  by_cases h4 : w ∈ histNoRows H v
                  · simp [h4, h.2.2 w h4]
                  · simp [h4]
          rw [hp1, mul_one]
        · have hm : (i, col) ∉ ({c : ColumnState n k | c.1 = i ∧ (reqU = true → c.2 u = true)} ∩
              colTranscriptEvent H v) := fun hm' ↦ h (hmem_iff.mp hm')
          simp only [hm, ↓reduceIte]
          have hp0 : (∏ w : Fin n,
              if w = u ∧ reqU = true then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
              else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
              else 1) = 0 := by
            by_cases h1 : reqU = true → col u = true
            · by_cases h2 : ∀ w ∈ histYesRows H v, col w = true
              · have h3 : ¬ ∀ w ∈ histNoRows H v, col w = false := fun h3 ↦ h ⟨h1, h2, h3⟩
                push Not at h3
                rcases h3 with ⟨w₀, hw₀, hcw₀⟩
                refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
                have hne : ¬ (w₀ = u ∧ reqU = true) := fun ha ↦ huNo (ha.1 ▸ hw₀)
                simp only [hne, ↓reduceIte]
                by_cases hb : w₀ ∈ histYesRows H v ∧ w₀ ∈ histNoRows H v
                · simp [hb]
                · have hny : w₀ ∉ histYesRows H v := fun hy ↦ hb ⟨hy, hw₀⟩
                  simp [hny, hw₀, hcw₀]
              · push Not at h2
                rcases h2 with ⟨w₀, hw₀, hcw₀⟩
                refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
                have hne : ¬ (w₀ = u ∧ reqU = true) := fun ha ↦ huYes (ha.1 ▸ hw₀)
                simp only [hne, ↓reduceIte]
                by_cases hb : w₀ ∈ histYesRows H v ∧ w₀ ∈ histNoRows H v
                · simp [hb]
                · simp [hw₀, hcw₀]
            · push Not at h1
              refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
              simp [h1.1, h1.2]
          rw [hp0, mul_zero, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← pmfExpect_eq_sum, colEdgesPMF_eq]
      rw [pmfExpect_pi_prod
        (fun _ : Fin n ↦ bernoulliPMF (layerEdgeProb n k i) (layerEdgeProb_mem_Icc hn i).1
          (layerEdgeProb_mem_Icc hn i).2)
        (fun w b ↦
          if w = u ∧ reqU = true then (if b = true then (1 : ℝ) else 0)
          else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
          else if w ∈ histYesRows H v then (if b = true then (1 : ℝ) else 0)
          else if w ∈ histNoRows H v then (if b = false then (1 : ℝ) else 0)
          else 1)]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      split_ifs
      · rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal]; simp
      · rw [pmfExpect_const]
      · rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal]; simp
      · rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal]; simp
      · rw [pmfExpect_const]
    · intro j _ hj
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      have hm : (j, col) ∉ ({c : ColumnState n k | c.1 = i ∧ (reqU = true → c.2 u = true)} ∩
          colTranscriptEvent H v) := fun h' ↦ hj h'.1.1
      simp [hm]
    · simp
  have htrue := hcalc true
  have hfalse := hcalc false
  have hsetT : {c : ColumnState n k | c.1 = i ∧ (true = true → c.2 u = true)} =
      {c : ColumnState n k | c.1 = i ∧ c.2 u = true} := by ext c; simp
  have hsetF : {c : ColumnState n k | c.1 = i ∧ (false = true → c.2 u = true)} =
      {c : ColumnState n k | c.1 = i} := by ext c; simp
  rw [hsetT] at htrue; rw [hsetF] at hfalse
  rw [htrue, hfalse, ← mul_assoc, mul_comm (layerEdgeProb n k i), mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  simp only [↓reduceIte, Bool.false_eq_true, and_false, huYes, huNo, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  have hne : w ≠ u := (Finset.mem_erase.mp hw).1
  simp [hne]

/-- **Lemma `lem:edge-probability`** (`k-round-lb-updated.tex:345`):
For `r < k` and any uncertified pair `(u, v)` with `v ∈ R_r` (no YES pairs and at most `n^{r/k}` NO
pairs), `Pr[(u, v) ∈ E | colTranscriptEvent H v] ≥ (1 / 4) * n^{-r/k} * α`. -/
theorem lem_edge_probability {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n))) (v u : Fin n)
    (hnoYes : histYesRows H v = ∅)
    (hnoCard : (histNoRows H v).card ≤ if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊)
    (huNo : u ∉ histNoRows H v)
    (hpos : 0 < pmfProb (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
      (colTranscriptEvent H v)) :
    (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α ≤
      pmfProb (condPMF (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
        (colTranscriptEvent H v) hpos) {c | c.2 u = true} := by
  have huYes : u ∉ histYesRows H v := by simp [hnoYes]
  set rIdx : Fin (k + 1) := ⟨r, by omega⟩
  have hmono : pmfProb (condPMF (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
      (colTranscriptEvent H v) hpos) {c | c.1 = rIdx ∧ c.2 u = true} ≤
      pmfProb (condPMF (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
        (colTranscriptEvent H v) hpos) {c | c.2 u = true} :=
    pmfProb_mono _ (fun _ h ↦ h.2)
  refine le_trans ?_ hmono
  rw [condPMF_col_layer_edge (by omega) α hα0 hkα H v u huYes huNo hpos rIdx]
  have hpost := lem_posterior_mass hn hk h2k (le_of_lt hrk) α hα0 hkα H v hnoYes hnoCard hpos
    rIdx le_rfl
  have hlp : layerProb k α rIdx = α := by rw [layerProb_eq]; simp [rIdx, hrk]
  rw [hlp] at hpost
  have hp_nn : 0 ≤ layerEdgeProb n k rIdx := (layerEdgeProb_mem_Icc (by omega) rIdx).1
  calc
    (1 / 4 : ℝ) * layerEdgeProb n k rIdx * α
        = layerEdgeProb n k rIdx * ((1 / 4 : ℝ) * α) := by ring
    _ ≤ layerEdgeProb n k rIdx *
          pmfProb (condPMF (columnDist (n := n) (k := k) (by omega) α hα0 hkα)
            (colTranscriptEvent H v) hpos) {c : ColumnState n k | c.1 = rIdx} :=
        mul_le_mul_of_nonneg_left hpost hp_nn

/-- **Lemma `lem:query-prefix`** (`k-round-lb-updated.tex:376`, general prefix length `t`):
For a demand query `q = (u, σ)` and residual set `R_r` (every `v ∈ R_r` has no YES pairs and
`≤ n^{r/k}` NO pairs in `H`), let `L_q` be the list of right vertices `v ∈ R_r` with
`u ∉ histNoRows H v` ordered by `σ`, and let `F_q = (L_q.take t).map (u, ·)` be the first `t`
previously uncertified pairs into `R_r`. -/
def queryUncertList {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) (Rr : Finset (Fin n))
    (q : DemandQuery n) : List (Fin n) :=
  ((List.finRange n).map q.perm).filter fun v ↦
    v ∈ Rr ∧ v ∉ (Finset.univ.filter fun w ↦ q.u ∈ histNoRows H w)

/-- Candidate prefix `F_q` of length at most `t` for query `q`. -/
def queryPrefixPairs {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) (Rr : Finset (Fin n))
    (t : ℕ) (q : DemandQuery n) : Finset (Fin n × Fin n) :=
  ((queryUncertList H Rr q).take t).toFinset.image (q.u, ·)

/-- Cardinality of `queryPrefixPairs` is at most `t`. -/
theorem card_queryPrefixPairs_le {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (t : ℕ) (q : DemandQuery n) :
    (queryPrefixPairs H Rr t q).card ≤ t := by
  refine Finset.card_image_le.trans ?_
  exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

/-- Every pair in `queryPrefixPairs H Rr t q` has right endpoint in `Rr` and is uncertified in `H`
(assuming `Rr` vertices have no YES pairs). -/
theorem mem_queryPrefixPairs_spec {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (t : ℕ) (q : DemandQuery n) {e : Fin n × Fin n}
    (he : e ∈ queryPrefixPairs H Rr t q) :
    e.1 = q.u ∧ e.2 ∈ Rr ∧ e.1 ∉ histNoRows H e.2 := by
  rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
  have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hv)
  simp only [queryUncertList, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  exact ⟨rfl, hmem.2.1, hmem.2.2⟩

/-- Deterministic prefix inclusion: if a graph `G` has some edge among the first `t` vertices of
`queryUncertList H Rr q` (or `queryUncertList` has length `< t`), then every pair in
`(queryYesPairs q (dem G q) ∪ queryNoPairs q (dem G q))` with right endpoint `v ∈ Rr` and
`q.u ∉ histNoRows H v` belongs to `queryPrefixPairs H Rr t q`. -/
theorem query_new_pairs_subset_prefix {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (t : ℕ) (q : DemandQuery n) (G : BipartiteGraph n)
    (hgood : (queryUncertList H Rr q).length < t ∨
      ∃ v ∈ (queryUncertList H Rr q).take t, G (q.u, v) = true)
    {e : Fin n × Fin n}
    (he : e ∈ queryYesPairs q (dem G q) ∪ queryNoPairs q (dem G q))
    (hvR : e.2 ∈ Rr) (hno : e.1 ∉ histNoRows H e.2) :
    e ∈ queryPrefixPairs H Rr t q := by
  have he1 : e.1 = q.u := by
    rcases Finset.mem_union.mp he with hy | hn
    · cases hdem : dem G q with
      | none => rw [hdem] at hy; simp only [queryYesPairs, Finset.notMem_empty] at hy
      | some w =>
        rw [hdem] at hy
        simp only [queryYesPairs, Finset.mem_singleton] at hy
        exact congrArg Prod.fst hy
    · cases hdem : dem G q with
      | none =>
        rw [hdem] at hn; simp only [queryNoPairs, Finset.mem_image] at hn
        rcases hn with ⟨w, _, hw⟩; exact (congrArg Prod.fst hw).symm
      | some w =>
        rw [hdem] at hn; simp only [queryNoPairs, Finset.mem_image] at hn
        rcases hn with ⟨x, _, hx⟩; exact (congrArg Prod.fst hx).symm
  have hmemL : e.2 ∈ queryUncertList H Rr q := by
    simp only [queryUncertList, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    exact ⟨⟨q.perm.symm e.2, Equiv.apply_symm_apply _ _⟩, hvR, by rwa [← he1]⟩
  rcases hgood with hlt | ⟨v₀, hv₀_take, hv₀_edge⟩
  · have htake : (queryUncertList H Rr q).take t = queryUncertList H Rr q :=
      List.take_of_length_le hlt.le
    refine Finset.mem_image.mpr ⟨e.2, ?_, Prod.ext he1.symm rfl⟩
    rw [htake, List.mem_toFinset]; exact hmemL
  · have hord_le : q.perm.symm e.2 ≤ q.perm.symm v₀ := by
      cases hdem : dem G q with
      | none =>
        exfalso
        have hf := (dem_eq_none_iff (G := G) (q := q)).mp hdem v₀
        rw [hf] at hv₀_edge; exact Bool.noConfusion hv₀_edge
      | some w =>
        have hw_spec := (dem_eq_some_iff (G := G) (q := q) (v := w)).mp hdem
        have hw_le_v₀ : q.perm.symm w ≤ q.perm.symm v₀ := by
          by_contra hgt
          push Not at hgt
          have hf := hw_spec.2 v₀ hgt
          rw [hf] at hv₀_edge; exact Bool.noConfusion hv₀_edge
        have he_le_w : q.perm.symm e.2 ≤ q.perm.symm w := by
          rw [hdem] at he
          rcases Finset.mem_union.mp he with hy | hn
          · simp only [queryYesPairs, Finset.mem_singleton] at hy
            have : e.2 = w := congrArg Prod.snd hy
            rw [this]
          · simp only [queryNoPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and] at hn
            rcases hn with ⟨x, hx, hxe⟩
            have : e.2 = x := (congrArg Prod.snd hxe).symm
            rw [this]; exact le_of_lt hx
        exact le_trans he_le_w hw_le_v₀
    have hpw : (queryUncertList H Rr q).Pairwise (fun a b ↦ q.perm.symm a < q.perm.symm b) := by
      unfold queryUncertList
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map]
      have hfin : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
      exact hfin.imp fun h ↦ by simpa using h
    obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := List.mem_iff_getElem.mp hv₀_take
    have hidx₀_t : idx₀ < t := by
      have := List.length_take_le t (queryUncertList H Rr q)
      omega
    have hidx₀_L : idx₀ < (queryUncertList H Rr q).length := by
      have := List.length_take_le' t (queryUncertList H Rr q)
      omega
    have hget₀ : (queryUncertList H Rr q)[idx₀]'hidx₀_L = v₀ := by
      simpa [List.getElem_take] using hidx₀_eq
    obtain ⟨idx₁, hidx₁_L, hget₁⟩ := List.mem_iff_getElem.mp hmemL
    have hidx₁_le : idx₁ ≤ idx₀ := by
      by_contra hgt
      push Not at hgt
      have hlt_ord := List.pairwise_iff_getElem.mp hpw idx₀ idx₁ hidx₀_L hidx₁_L hgt
      rw [hget₀, hget₁] at hlt_ord
      exact not_lt_of_ge hord_le hlt_ord
    have hmem_take : e.2 ∈ (queryUncertList H Rr q).take t := by
      rw [List.mem_iff_getElem]
      exact ⟨idx₁, by rw [List.length_take]; omega, by rw [List.getElem_take, hget₁]⟩
    exact Finset.mem_image.mpr ⟨e.2, List.mem_toFinset.mpr hmem_take, Prod.ext he1.symm rfl⟩

/-- **Lemma `lem:query-prefix`** (`k-round-lb-updated.tex:376`), probabilistic bound:
Conditional on `transcriptEvent H`, the probability that all first `t` vertices of
`queryUncertList H Rr q` are non-edges of `q.u` (and `t ≤ length`) is at most
`(1 - (1/4) n^{-r/k} α)^t ≤ exp(-(1/4) t n^{-r/k} α)`. -/
theorem lem_query_prefix {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n))) (Rr : Finset (Fin n))
    (hRr : ∀ v ∈ Rr, histYesRows H v = ∅ ∧
      (histNoRows H v).card ≤ if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊)
    (hpos : 0 < pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
      (transcriptEvent H))
    (t : ℕ) (q : DemandQuery n) :
    pmfProb (condPMF (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
        (transcriptEvent H) hpos)
      {ω | t ≤ (queryUncertList H Rr q).length ∧
        ∀ v ∈ (queryUncertList H Rr q).take t, ω.graph (q.u, v) = false} ≤
      (1 - (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α) ^ t := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hrk1 : r < k + 1 := by omega
  by_cases ht : t ≤ (queryUncertList H Rr q).length
  · set S : Finset (Fin n) := ((queryUncertList H Rr q).take t).toFinset
    have hnodup : (queryUncertList H Rr q).Nodup := by
      unfold queryUncertList
      refine List.Nodup.filter _ ?_
      exact (List.nodup_finRange n).map q.perm.injective
    have hScard : S.card = t := by
      rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take, min_eq_left ht]
    have hrect_set : {ω : LayeredConfig n k | t ≤ (queryUncertList H Rr q).length ∧
          ∀ v ∈ (queryUncertList H Rr q).take t, ω.graph (q.u, v) = false} =
        {ω | ∀ v : Fin n, ω v ∈ {c : ColumnState n k | v ∈ S → c.2 q.u = false}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ht, true_and, S, List.mem_toFinset, LayeredConfig.graph_apply]
    have hpos_pi : 0 < pmfProb (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0 hkα)
        {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} := by
      simpa only [layeredConfigDist_eq, transcriptEvent] using hpos
    have hpos_v : ∀ v : Fin n,
        0 < pmfProb (columnDist (n := n) (k := k) hn1 α hα0 hkα) (colTranscriptEvent H v) := by
      intro v
      by_contra hle
      have h0 : pmfProb (columnDist (n := n) (k := k) hn1 α hα0 hkα) (colTranscriptEvent H v) = 0 :=
        le_antisymm (not_lt.mp hle) (pmfProb_nonneg _ _)
      have hprod0 : pmfProb (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0 hkα)
          {ω | ∀ w : Fin n, ω w ∈ colTranscriptEvent H w} = 0 := by
        rw [pmfProb_pi_rectangle]
        exact Finset.prod_eq_zero (Finset.mem_univ v) h0
      linarith
    have hcond_eq : condPMF (layeredConfigDist (n := n) (k := k) hn1 α hα0 hkα)
        (transcriptEvent H) hpos =
        condPMF (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0 hkα)
          {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} hpos_pi := by
      congr 1
      exact layeredConfigDist_eq hn1 α hα0 hkα
    rw [hrect_set, hcond_eq, condPMF_pi_rectangle, pmfProb_pi_rectangle]
    have hother : ∀ v : Fin n, v ∉ S →
        pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v))
          {c : ColumnState n k | v ∈ S → c.2 q.u = false} = 1 := by
      intro v hv
      rw [pmfProb_eq_expect]
      have hconst : (fun c : ColumnState n k ↦
          if v ∈ S → c.2 q.u = false then (1 : ℝ) else 0) = fun _ ↦ 1 :=
        funext fun c ↦ by simp [hv]
      simp only [Set.mem_ofPred_eq]
      rw [hconst, pmfExpect_const]
    have hprod_S : (∏ v : Fin n,
        pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v))
          {c : ColumnState n k | v ∈ S → c.2 q.u = false}) =
        ∏ v ∈ S, pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v)) {c : ColumnState n k | c.2 q.u = false} := by
      rw [← Finset.prod_subset (Finset.subset_univ S) (fun v _ hv ↦ hother v hv)]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      congr 1; ext c; simp [hv]
    rw [hprod_S]
    have heach : ∀ v ∈ S,
        pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v)) {c : ColumnState n k | c.2 q.u = false} ≤
        1 - (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, hrk1⟩ * α := by
      intro v hv
      have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hv)
      simp only [queryUncertList, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      have hcompl : {c : ColumnState n k | c.2 q.u = false} =
          {c : ColumnState n k | c.2 q.u = true}ᶜ := by ext c; simp
      rw [hcompl, pmfProb_compl]
      have hlb := lem_edge_probability hn hk h2k hrk α hα0 hkα H v q.u
        (hRr v hmem.2.1).1 (hRr v hmem.2.1).2 hmem.2.2 (hpos_v v)
      linarith
    calc
      ∏ v ∈ S, pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v)) {c : ColumnState n k | c.2 q.u = false}
          ≤ ∏ _v ∈ S, (1 - (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, hrk1⟩ * α) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ pmfProb_nonneg _ _) heach
      _ = (1 - (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, hrk1⟩ * α) ^ t := by
            rw [Finset.prod_const, hScard]
  · have hemp : {ω : LayeredConfig n k | t ≤ (queryUncertList H Rr q).length ∧
        ∀ v ∈ (queryUncertList H Rr q).take t, ω.graph (q.u, v) = false} = ∅ := by
      ext ω; simp [ht]
    rw [hemp]
    have h0 : pmfProb (condPMF (layeredConfigDist (n := n) (k := k) hn1 α hα0 hkα)
        (transcriptEvent H) hpos) ∅ = 0 := pmfProb_empty _
    rw [h0]
    have hbase_nn : 0 ≤ 1 - (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, hrk1⟩ * α := by
      have hp1 := (layerEdgeProb_mem_Icc hn1 ⟨r, hrk1⟩).2
      have hp0 := (layerEdgeProb_mem_Icc hn1 ⟨r, hrk1⟩).1
      have hα1 : α ≤ 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      nlinarith
    exact pow_nonneg hbase_nn t

/-- Equation lemma for `queryYesPairs` on `none`. -/
@[simp] theorem queryYesPairs_none {n : ℕ} (q : DemandQuery n) :
    queryYesPairs q none = ∅ := by rfl

/-- Equation lemma for `queryYesPairs` on `some v`. -/
@[simp] theorem queryYesPairs_some {n : ℕ} (q : DemandQuery n) (v : Fin n) :
    queryYesPairs q (some v) = {(q.u, v)} := by rfl

/-- Equation lemma for `queryNoPairs` on `none`. -/
@[simp] theorem queryNoPairs_none {n : ℕ} (q : DemandQuery n) :
    queryNoPairs q none = Finset.univ.image (q.u, ·) := by rfl

/-- Equation lemma for `queryNoPairs` on `some v`. -/
@[simp] theorem queryNoPairs_some {n : ℕ} (q : DemandQuery n) (v : Fin n) :
    queryNoPairs q (some v) =
      (Finset.univ.filter fun w : Fin n ↦ q.perm.symm w < q.perm.symm v).image (q.u, ·) := by rfl

/-- Equation lemma for `histYesPairs` on `[]`. -/
@[simp] theorem histYesPairs_nil {n : ℕ} :
    histYesPairs (n := n) [] = ∅ := by rfl

/-- Equation lemma for `histNoPairs` on `[]`. -/
@[simp] theorem histNoPairs_nil {n : ℕ} :
    histNoPairs (n := n) [] = ∅ := by rfl

/-- Equation lemma for `histYesPairs` on `qa :: H`. -/
@[simp] theorem histYesPairs_cons {n : ℕ} (qa : DemandQuery n × Option (Fin n))
    (H : List (DemandQuery n × Option (Fin n))) :
    histYesPairs (qa :: H) = queryYesPairs qa.1 qa.2 ∪ histYesPairs H := by rfl

/-- Equation lemma for `histNoPairs` on `qa :: H`. -/
@[simp] theorem histNoPairs_cons {n : ℕ} (qa : DemandQuery n × Option (Fin n))
    (H : List (DemandQuery n × Option (Fin n))) :
    histNoPairs (qa :: H) = queryNoPairs qa.1 qa.2 ∪ histNoPairs H := by rfl

/-- Membership in `histYesRows`. -/
@[simp] theorem mem_histYesRows_iff {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (v u : Fin n) : u ∈ histYesRows H v ↔ (u, v) ∈ histYesPairs H := by
  simp [histYesRows]

/-- Membership in `histNoRows`. -/
@[simp] theorem mem_histNoRows_iff {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (v u : Fin n) : u ∈ histNoRows H v ↔ (u, v) ∈ histNoPairs H := by
  simp [histNoRows]

/-- Membership in `colTranscriptEvent`. -/
theorem mem_colTranscriptEvent_iff {n k : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (v : Fin n) (c : ColumnState n k) :
    c ∈ colTranscriptEvent H v ↔
      (∀ u ∈ histYesRows H v, c.2 u = true) ∧ (∀ u ∈ histNoRows H v, c.2 u = false) := by rfl

/-- Rectangle characterization of `transcriptEvent`. -/
theorem transcriptEvent_eq_rectangle {n k : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (ω : LayeredConfig n k) :
    ω ∈ transcriptEvent H ↔ ∀ v : Fin n, ω v ∈ colTranscriptEvent H v := by rfl

/-- Equation lemma for `DetDemandAlg.roundHist` at `0`. -/
@[simp] theorem DetDemandAlg.roundHist_zero {n k q : ℕ} {β : Type*}
    (alg : DetDemandAlg n β k q) (G : BipartiteGraph n) :
    alg.roundHist 0 (Nat.zero_le k) G = [] := by rfl

/-- Equation lemma for `DetDemandAlg.roundHist` at `r + 1`. -/
theorem DetDemandAlg.roundHist_succ {n k q r : ℕ} {β : Type*} (hr : r + 1 ≤ k + 1)
    (qs : List (DemandQuery n)) (hlen : qs.length ≤ q)
    (next : (Fin qs.length → Option (Fin n)) → DetDemandAlg n β k q) (G : BipartiteGraph n) :
    (DetDemandAlg.step qs hlen next).roundHist (r + 1) hr G =
      ((List.finRange qs.length).map fun i ↦ (qs[i.1]'i.isLt, dem G (qs[i.1]'i.isLt))) ::
        (next fun i ↦ dem G (qs[i.1]'i.isLt)).roundHist r (Nat.le_of_succ_le_succ hr) G := by rfl

/-- Equation lemma for `DetDemandAlg.roundQueries` at `0`. -/
@[simp] theorem DetDemandAlg.roundQueries_zero {n k q : ℕ} {β : Type*} (hr : 0 < k + 1)
    (qs : List (DemandQuery n)) (hlen : qs.length ≤ q)
    (next : (Fin qs.length → Option (Fin n)) → DetDemandAlg n β k q) (G : BipartiteGraph n) :
    (DetDemandAlg.step qs hlen next).roundQueries 0 hr G = qs := by rfl

/-- Equation lemma for `DetDemandAlg.roundQueries` at `r + 1`. -/
theorem DetDemandAlg.roundQueries_succ {n k q r : ℕ} {β : Type*} (hr : r + 1 < k + 1)
    (qs : List (DemandQuery n)) (hlen : qs.length ≤ q)
    (next : (Fin qs.length → Option (Fin n)) → DetDemandAlg n β k q) (G : BipartiteGraph n) :
    (DetDemandAlg.step qs hlen next).roundQueries (r + 1) hr G =
      (next fun i ↦ dem G (qs[i.1]'i.isLt)).roundQueries r (Nat.lt_of_succ_lt_succ hr) G := by rfl

/-- Equation lemma for `queryUncertList`. -/
theorem queryUncertList_eq {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (q : DemandQuery n) :
    queryUncertList H Rr q =
      ((List.finRange n).map q.perm).filter fun v ↦
        v ∈ Rr ∧ v ∉ (Finset.univ.filter fun w ↦ q.u ∈ histNoRows H w) := by rfl

/-- Equation lemma for `queryPrefixPairs`. -/
theorem queryPrefixPairs_eq {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (t : ℕ) (q : DemandQuery n) :
    queryPrefixPairs H Rr t q =
      ((queryUncertList H Rr q).take t).toFinset.image (q.u, ·) := by rfl

end Papers.arxiv_2610_18777
