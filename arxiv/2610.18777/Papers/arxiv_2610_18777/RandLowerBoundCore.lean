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

public import Papers.arxiv_2610_18777.RandLowerBoundBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised `k`-Round Demand-Query Lower Bounds

Core lemmas for Sections 3.4–3.5 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `k-round-lb-updated.tex:414-1025`):

- Residual sets `residualSet`, `noRemovedSet`, `yesRemovedSet`, and `uncertOutputEdges`, together
  with the deterministic charge bound `validMatchingSize_le_charge` (`eq:final-charge`).
- Conditional MGF tail bound `condPMF_sparse_set_tail` for uncertified sparse pairs.
- `lem_new_pairs` (`lem:new-pairs`), `lem_negative_removals` (`lem:negative-removals`),
  `lem_sparse_removals` (`lem:sparse-removals`), and `lem_guessed_edges` (`lem:guessed-edges`).
- `thm_k_round_lb` (`thm:k-round-lb`, with general failure exponent `c > 0`).
- `lem_query_expectation` (`lem:query-expectation`),
  `thm_random_lb_expectation` (`thm:random-lb-expectation`), and
  `cor_random_lb_consequences` (`cor:random-lb-consequences`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF

/-! ### Residual Sets and the Deterministic Charge Bound -/

/-- The non-edge threshold after round `r`: `0` if `r = 0`, and `⌊n^{r/k}⌋₊` if `r ≥ 1`. -/
noncomputable def residualNoCap (n k r : ℕ) : ℕ :=
  if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊

/-- **Definition `def:residual-sets`**: the residual set `R_r(H)` of right vertices having no
certified YES pairs and at most `residualNoCap n k r` certified NO pairs in history `H`. -/
noncomputable def residualSet (n k r : ℕ) (H : List (DemandQuery n × Option (Fin n))) :
    Finset (Fin n) :=
  Finset.univ.filter fun v ↦
    histYesRows H v = ∅ ∧ (histNoRows H v).card ≤ residualNoCap n k r

/-- Membership characterization for `residualSet`. -/
theorem mem_residualSet_iff {n k r : ℕ} {H : List (DemandQuery n × Option (Fin n))} {v : Fin n} :
    v ∈ residualSet n k r H ↔
      histYesRows H v = ∅ ∧
      (histNoRows H v).card ≤ if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊ := by
  classical
  unfold residualSet residualNoCap
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- After 0 rounds (empty history), every right vertex belongs to `R_0`. -/
theorem residualSet_zero_nil (n k : ℕ) : residualSet n k 0 [] = Finset.univ := by
  ext v
  simp only [residualSet, residualNoCap, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.le_zero, Finset.card_eq_zero, iff_true]
  exact ⟨Finset.eq_empty_of_forall_notMem fun u hu ↦ by
      rw [mem_histYesRows_iff, histYesPairs_nil] at hu; exact Finset.notMem_empty _ hu,
    Finset.eq_empty_of_forall_notMem fun u hu ↦ by
      rw [mem_histNoRows_iff, histNoPairs_nil] at hu; exact Finset.notMem_empty _ hu⟩

/-- The set `NO_r` of right vertices leaving `R_r` in round `r + 1` solely by exceeding the
non-edge threshold `residualNoCap n k (r + 1)`. -/
noncomputable def noRemovedSet {n k q : ℕ} {β : Type*}
    (alg : DetDemandAlg n β k q) (r : ℕ) (hr : r < k) (G : BipartiteGraph n) : Finset (Fin n) :=
  let Hr := (alg.roundHist r (le_of_lt hr) G).flatten
  let Hr1 := (alg.roundHist (r + 1) hr G).flatten
  (residualSet n k r Hr).filter fun v ↦
    histYesRows Hr1 v = ∅ ∧ residualNoCap n k (r + 1) < (histNoRows Hr1 v).card

/-- The set `YES_r` of right vertices leaving `R_r` in round `r + 1` via a certified edge. -/
noncomputable def yesRemovedSet {n k q : ℕ} {β : Type*}
    (alg : DetDemandAlg n β k q) (r : ℕ) (hr : r < k) (G : BipartiteGraph n) : Finset (Fin n) :=
  let Hr := (alg.roundHist r (le_of_lt hr) G).flatten
  let Hr1 := (alg.roundHist (r + 1) hr G).flatten
  (residualSet n k r Hr).filter fun v ↦ (histYesRows Hr1 v).Nonempty

/-- Uncertified true output edges of a deterministic matching algorithm. -/
def uncertOutputEdges {n k q : ℕ}
    (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q) (G : BipartiteGraph n) :
    Finset (Fin n × Fin n) :=
  let Hk := (alg.roundHist k le_rfl G).flatten
  (alg.eval G).filter fun e ↦ G e = true ∧ e ∉ histYesPairs Hk ∧ e ∉ histNoPairs Hk

/-- Membership characterization for `noRemovedSet`. -/
theorem mem_noRemovedSet_iff {n k q : ℕ} {β : Type*}
    (alg : DetDemandAlg n β k q) (r : ℕ) (hr : r < k) (G : BipartiteGraph n) (v : Fin n) :
    v ∈ noRemovedSet alg r hr G ↔
      v ∈ residualSet n k r (alg.roundHist r (le_of_lt hr) G).flatten ∧
      histYesRows (alg.roundHist (r + 1) hr G).flatten v = ∅ ∧
      residualNoCap n k (r + 1) < (histNoRows (alg.roundHist (r + 1) hr G).flatten v).card := by
  classical
  unfold noRemovedSet
  simp only [Finset.mem_filter]

/-- Membership characterization for `yesRemovedSet`. -/
theorem mem_yesRemovedSet_iff {n k q : ℕ} {β : Type*}
    (alg : DetDemandAlg n β k q) (r : ℕ) (hr : r < k) (G : BipartiteGraph n) (v : Fin n) :
    v ∈ yesRemovedSet alg r hr G ↔
      v ∈ residualSet n k r (alg.roundHist r (le_of_lt hr) G).flatten ∧
      (histYesRows (alg.roundHist (r + 1) hr G).flatten v).Nonempty := by
  classical
  unfold yesRemovedSet
  simp only [Finset.mem_filter]

/-- Membership characterization for `uncertOutputEdges`. -/
theorem mem_uncertOutputEdges_iff {n k q : ℕ}
    (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q) (G : BipartiteGraph n)
    (e : Fin n × Fin n) :
    e ∈ uncertOutputEdges alg G ↔
      e ∈ alg.eval G ∧ G e = true ∧
      e ∉ histYesPairs (alg.roundHist k le_rfl G).flatten ∧
      e ∉ histNoPairs (alg.roundHist k le_rfl G).flatten := by
  classical
  unfold uncertOutputEdges
  simp only [Finset.mem_filter]

/-- Helper: `histYesPairs` and `histNoPairs` of an appended list. -/
theorem histPairs_append {n : ℕ} (l₁ l₂ : List (DemandQuery n × Option (Fin n))) :
    histYesPairs (l₁ ++ l₂) = histYesPairs l₁ ∪ histYesPairs l₂ ∧
    histNoPairs (l₁ ++ l₂) = histNoPairs l₁ ∪ histNoPairs l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, histYesPairs_cons, histNoPairs_cons, ih.1, ih.2,
      Finset.union_assoc, and_self]

/-- Helper: membership in `histYesPairs` / `histNoPairs`. -/
theorem mem_histPairs_iff {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) (e : Fin n × Fin n) :
    (e ∈ histYesPairs H ↔ ∃ qa ∈ H, e ∈ queryYesPairs qa.1 qa.2) ∧
    (e ∈ histNoPairs H ↔ ∃ qa ∈ H, e ∈ queryNoPairs qa.1 qa.2) := by
  induction H with
  | nil => simp
  | cons a l ih =>
    simp only [histYesPairs_cons, histNoPairs_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp, ih.1, ih.2, and_self]

/-- The `r + 1`-round flattened history extends the `r`-round flattened history by the answered
round-`r + 1` queries. -/
theorem roundHist_flatten_succ {n k q : ℕ} {β : Type*} :
    ∀ (r : ℕ) (hr : r < k) (alg : DetDemandAlg n β k q) (G : BipartiteGraph n),
      (alg.roundHist (r + 1) hr G).flatten =
        (alg.roundHist r (le_of_lt hr) G).flatten ++
          (alg.roundQueries r hr G).map (fun q ↦ (q, dem G q))
  | 0, hr, DetDemandAlg.step qs hlen next, G => by
    rw [DetDemandAlg.roundHist_succ, DetDemandAlg.roundHist_zero, DetDemandAlg.roundQueries_zero]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp
  | r + 1, hr, DetDemandAlg.step qs hlen next, G => by
    rw [DetDemandAlg.roundHist_succ, DetDemandAlg.roundHist_succ, DetDemandAlg.roundQueries_succ]
    simp only [List.flatten_cons, List.append_assoc]
    congr 1
    exact roundHist_flatten_succ r (Nat.lt_of_succ_lt_succ hr) _ G

/-- Every pair in `histYesPairs` of an actual run is a true edge; every pair in `histNoPairs` is a
non-edge. -/
theorem histPairs_sound {n k q : ℕ} {β : Type*} (alg : DetDemandAlg n β k q)
    (r : ℕ) (hr : r ≤ k) (G : BipartiteGraph n) :
    (∀ e ∈ histYesPairs (alg.roundHist r hr G).flatten, G e = true) ∧
    (∀ e ∈ histNoPairs (alg.roundHist r hr G).flatten, G e = false) :=
  ((alg.roundHist_eq_iff r hr G G).1).mp rfl

/-- **Equation `eq:final-charge`** (`k-round-lb-updated.tex:644`):
For any deterministic `k`-round matching algorithm and any layered configuration `ω`,
`validMatchingSize ω.graph (alg.eval ω.graph)` is at most
`|D| + ∑_{r<k} |NO_r| + ∑_{r<k} |YES_r ∩ T_k| + |U_sparse|`. -/
theorem validMatchingSize_le_charge {n k q : ℕ}
    (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q) (ω : LayeredConfig n k) :
    validMatchingSize ω.graph (alg.eval ω.graph) ≤
      ω.denseSet.card +
      (∑ r : Fin k, (noRemovedSet alg r.1 r.isLt ω.graph).card) +
      (∑ r : Fin k, ((yesRemovedSet alg r.1 r.isLt ω.graph) ∩ ω.sparseSet).card) +
      ((uncertOutputEdges alg ω.graph).filter fun e ↦ e.2 ∈ ω.sparseSet).card := by
  classical
  set G := ω.graph
  set M := alg.eval G
  by_cases hM : IsMatching G M
  · rw [validMatchingSize_eq_card hM]
    set Hk := (alg.roundHist k le_rfl G).flatten
    set Usp := (uncertOutputEdges alg G).filter fun e ↦ e.2 ∈ ω.sparseSet
    set Rbad : Finset (Fin n) :=
      ω.denseSet ∪
      (Finset.univ.biUnion fun r : Fin k ↦ noRemovedSet alg r.1 r.isLt G) ∪
      (Finset.univ.biUnion fun r : Fin k ↦ yesRemovedSet alg r.1 r.isLt G ∩ ω.sparseSet)
    have hsplit : M.card ≤ (M.filter fun e ↦ e.2 ∈ Rbad).card + Usp.card := by
      have hsub : M ⊆ (M.filter fun e ↦ e.2 ∈ Rbad) ∪ Usp := by
        intro e heM
        rw [Finset.mem_union]
        by_cases hD : e.2 ∈ ω.denseSet
        · exact Or.inl (Finset.mem_filter.mpr ⟨heM, Finset.mem_union_left _
            (Finset.mem_union_left _ hD)⟩)
        · have hTk : e.2 ∈ ω.sparseSet := by
            rw [LayeredConfig.sparseSet_eq, Finset.mem_filter]
            rw [LayeredConfig.denseSet_eq, Finset.mem_filter] at hD
            have hnotlt : ¬ (ω e.2).1.1 < k := fun h ↦ hD ⟨Finset.mem_univ _, h⟩
            have hlt := (ω e.2).1.isLt
            refine ⟨Finset.mem_univ _, by omega⟩
          by_cases hYes : e ∈ histYesPairs Hk
          · left
            refine Finset.mem_filter.mpr ⟨heM, ?_⟩
            -- `e.2` is in `R_0 = univ` and NOT in `R_k` (since `e.1 ∈ histYesRows Hk e.2`).
            have hnotRk : e.2 ∉ residualSet n k k Hk := by
              intro hmem
              have hempty := (Finset.mem_filter.mp hmem).2.1
              have hrow : e.1 ∈ histYesRows Hk e.2 :=
                (mem_histYesRows_iff Hk e.2 e.1).mpr hYes
              rw [hempty] at hrow; exact Finset.notMem_empty _ hrow
            -- Find the first `r < k` where `e.2 ∉ R_{r+1}`.
            have hex : ∃ r : Fin k,
                e.2 ∈ residualSet n k r.1 (alg.roundHist r.1 (le_of_lt r.isLt) G).flatten ∧
                e.2 ∉ residualSet n k (r.1 + 1) (alg.roundHist (r.1 + 1) r.isLt G).flatten := by
              by_contra hnone
              push Not at hnone
              have hall : ∀ (r : ℕ) (hr : r ≤ k),
                  e.2 ∈ residualSet n k r (alg.roundHist r hr G).flatten := by
                intro r
                induction r with
                | zero =>
                  intro hr
                  have hnil : (alg.roundHist 0 hr G).flatten = [] := by
                    rw [DetDemandAlg.roundHist_zero]; rfl
                  rw [hnil, residualSet_zero_nil]
                  exact Finset.mem_univ _
                | succ r ih =>
                  intro hr
                  exact hnone ⟨r, hr⟩ (ih (le_of_lt hr))
              exact hnotRk (hall k le_rfl)
            obtain ⟨r, hr_in, hr_out⟩ := hex
            set Hr1 := (alg.roundHist (r.1 + 1) r.isLt G).flatten
            by_cases hY1 : (histYesRows Hr1 e.2).Nonempty
            · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)
              exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr_in, hY1⟩, hTk⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩))
              have hYempty : histYesRows Hr1 e.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY1
              have hNgt : residualNoCap n k (r.1 + 1) < (histNoRows Hr1 e.2).card := by
                by_contra hle
                push Not at hle
                exact hr_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYempty, hle⟩)
              exact Finset.mem_filter.mpr ⟨hr_in, hYempty, hNgt⟩
          · right
            have hGe : G e = true := hM.1 e heM
            have hNo : e ∉ histNoPairs Hk := by
              intro hno
              have hf := (histPairs_sound alg k le_rfl G).2 e hno
              rw [hGe] at hf; exact Bool.noConfusion hf
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heM, hGe, hYes, hNo⟩, hTk⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hRbad_le : (M.filter fun e ↦ e.2 ∈ Rbad).card ≤ Rbad.card := by
      have hinj : Set.InjOn Prod.snd (M.filter fun e ↦ e.2 ∈ Rbad : Set (Fin n × Fin n)) := by
        intro e₁ h₁ e₂ h₂ heq
        have h1M := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
        have h2M := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
        exact Prod.ext (hM.2.2 e₁.1 e₂.1 e₁.2 h1M (heq ▸ h2M)) heq
      have hmaps : Set.MapsTo Prod.snd (M.filter fun e ↦ e.2 ∈ Rbad : Set (Fin n × Fin n)) Rbad :=
        fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      exact Finset.card_le_card_of_injOn Prod.snd hmaps hinj
    have hcard_Rbad : Rbad.card ≤
        ω.denseSet.card +
        (∑ r : Fin k, (noRemovedSet alg r.1 r.isLt G).card) +
        (∑ r : Fin k, (yesRemovedSet alg r.1 r.isLt G ∩ ω.sparseSet).card) := by
      have h1 := Finset.card_union_le
        (ω.denseSet ∪ Finset.univ.biUnion fun r : Fin k ↦ noRemovedSet alg r.1 r.isLt G)
        (Finset.univ.biUnion fun r : Fin k ↦ yesRemovedSet alg r.1 r.isLt G ∩ ω.sparseSet)
      have h2 := Finset.card_union_le ω.denseSet
        (Finset.univ.biUnion fun r : Fin k ↦ noRemovedSet alg r.1 r.isLt G)
      have h3 := Finset.card_biUnion_le (s := Finset.univ)
        (t := fun r : Fin k ↦ noRemovedSet alg r.1 r.isLt G)
      have h4 := Finset.card_biUnion_le (s := Finset.univ)
        (t := fun r : Fin k ↦ yesRemovedSet alg r.1 r.isLt G ∩ ω.sparseSet)
      dsimp only [Rbad]
      omega
    omega
  · rw [validMatchingSize_eq_zero hM]
    exact Nat.zero_le _

/-! ### Conditional MGF Bound for Uncertified Sparse Pairs -/

/-- Single-column MGF bound for a set `U` of uncertified rows at right vertex `v`:
`E[2^{1_{c.1 = last k} * |{u ∈ U | c.2 u = true}|} | colTranscriptEvent H v] ≤ exp(|U| / n)`. -/
theorem condPMF_col_sparse_mgf {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n))) (v : Fin n)
    (U : Finset (Fin n)) (hUYes : ∀ u ∈ U, u ∉ histYesRows H v)
    (hUNo : ∀ u ∈ U, u ∉ histNoRows H v)
    (hpos : 0 < pmfProb (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v)) :
    pmfExpect (condPMF (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v) hpos)
      (fun c : ColumnState n k ↦
        (2 : ℝ) ^ (if c.1 = Fin.last k then (U.filter fun u ↦ c.2 u = true).card else 0)) ≤
      Real.exp ((U.card : ℝ) / (n : ℝ)) := by
  classical
  set colD := columnDist (n := n) (k := k) hn α hα0 hkα
  set condD := condPMF colD (colTranscriptEvent H v) hpos
  set E := colTranscriptEvent H v
  -- Express `E[2^{...} | E]` as `(1 - q) + q * (1 + 1/n)^{|U|}` where `q = Pr[c.1 = last k | E]`.
  set q := pmfProb condD {c : ColumnState n k | c.1 = Fin.last k}
  have hq_nn : 0 ≤ q := pmfProb_nonneg _ _
  have hq_le1 : q ≤ 1 := pmfProb_le_one _ _
  have hnum : pmfExpect condD
      (fun c : ColumnState n k ↦
        if c.1 = Fin.last k then (2 : ℝ) ^ (U.filter fun u ↦ c.2 u = true).card else 0) =
      q * (1 + (n : ℝ)⁻¹) ^ U.card := by
    -- Compute directly via `condPMF_toReal` and `pmfExpect_pi_prod` on `colEdgesPMF`.
    set denom := pmfProb colD E
    have hdenom_pos : 0 < denom := hpos
    have hq_eq : q = pmfProb colD ({c : ColumnState n k | c.1 = Fin.last k} ∩ E) / denom :=
      pmfProb_condPMF colD E _ hpos
    rw [hq_eq, div_mul_eq_mul_div, pmfExpect_eq_sum]
    have hrew : (∑ c : ColumnState n k,
        (condD c).toReal *
          (if c.1 = Fin.last k then (2 : ℝ) ^ (U.filter fun u ↦ c.2 u = true).card else 0)) =
        (∑ col : Fin n → Bool,
          if (Fin.last k, col) ∈ E then
            (colD (Fin.last k, col)).toReal * (2 : ℝ) ^ (U.filter fun u ↦ col u = true).card
          else 0) / denom := by
      rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last k)]
      · refine Finset.sum_congr rfl fun col _ ↦ ?_
        by_cases hE : (Fin.last k, col) ∈ E
        · simp only [↓reduceIte, hE]
          have hE' : (Fin.last k, col) ∈ colTranscriptEvent H v := hE
          dsimp only [condD]
          rw [condPMF_toReal]
          simp only [hE', ↓reduceIte]
          dsimp only [denom, E]
          ring
        · simp only [hE, ↓reduceIte, zero_div]
          have hE' : (Fin.last k, col) ∉ colTranscriptEvent H v := hE
          dsimp only [condD]
          rw [condPMF_toReal]
          simp only [hE', ↓reduceIte, zero_mul]
      · intro j _ hj
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        simp [hj]
      · simp
    rw [hrew]
    congr 1
    -- Both sides equal `layerProb k α (Fin.last k) * ∏ w : Fin n, ...`.
    have hcalc : ∀ (b : ℝ),
        (∑ col : Fin n → Bool,
          if (Fin.last k, col) ∈ E then
            (colD (Fin.last k, col)).toReal * b ^ (U.filter fun u ↦ col u = true).card
          else 0) =
        layerProb k α (Fin.last k) *
          ∏ w : Fin n,
            if w ∈ U then 1 + (b - 1) * (n : ℝ)⁻¹
            else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
            else if w ∈ histYesRows H v then (n : ℝ)⁻¹
            else if w ∈ histNoRows H v then 1 - (n : ℝ)⁻¹
            else 1 := by
      intro b
      have hterm : ∀ col : Fin n → Bool,
          (if (Fin.last k, col) ∈ E then
            (colD (Fin.last k, col)).toReal * b ^ (U.filter fun u ↦ col u = true).card
          else 0) =
          layerProb k α (Fin.last k) * ((colEdgesPMF hn (Fin.last k) col).toReal *
            ∏ w : Fin n,
              if w ∈ U then (if col w = true then b else 1)
              else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
              else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
              else 1) := by
        intro col
        have hmem_iff : (Fin.last k, col) ∈ E ↔
            (∀ w ∈ histYesRows H v, col w = true) ∧ (∀ w ∈ histNoRows H v, col w = false) :=
          mem_colTranscriptEvent_iff H v (Fin.last k, col)
        by_cases h : (∀ w ∈ histYesRows H v, col w = true) ∧
            (∀ w ∈ histNoRows H v, col w = false)
        · have hm := hmem_iff.mpr h
          simp only [hm, ↓reduceIte, colD, columnDist_toReal]
          have hprod : (∏ w : Fin n,
              if w ∈ U then (if col w = true then b else 1)
              else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
              else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
              else 1) = b ^ (U.filter fun u ↦ col u = true).card := by
            have h1 : ∀ w : Fin n,
                (if w ∈ U then (if col w = true then b else 1)
                 else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
                 else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
                 else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
                 else 1) =
                if w ∈ U then (if col w = true then b else 1) else 1 := fun w ↦ by
              by_cases hwU : w ∈ U
              · simp [hwU]
              · simp only [hwU, ↓reduceIte]
                by_cases h2 : w ∈ histYesRows H v ∧ w ∈ histNoRows H v
                · exfalso
                  have ht := h.1 w h2.1
                  have hf := h.2 w h2.2
                  rw [ht] at hf; cases hf
                · simp only [h2, ↓reduceIte]
                  by_cases h3 : w ∈ histYesRows H v
                  · simp [h3, h.1 w h3]
                  · simp only [h3, ↓reduceIte]
                    by_cases h4 : w ∈ histNoRows H v
                    · simp [h4, h.2 w h4]
                    · simp [h4]
            simp_rw [h1]
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
            have hfilt : (Finset.univ.filter fun w : Fin n ↦ w ∈ U) = U := by ext w; simp
            rw [hfilt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          rw [hprod]; ring
        · have hm : (Fin.last k, col) ∉ E := fun hm' ↦ h (hmem_iff.mp hm')
          simp only [hm, ↓reduceIte]
          have hprod0 : (∏ w : Fin n,
              if w ∈ U then (if col w = true then b else 1)
              else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
              else if w ∈ histYesRows H v then (if col w = true then (1 : ℝ) else 0)
              else if w ∈ histNoRows H v then (if col w = false then (1 : ℝ) else 0)
              else 1) = 0 := by
            by_cases h1 : ∀ w ∈ histYesRows H v, col w = true
            · have h2 : ¬ ∀ w ∈ histNoRows H v, col w = false := fun h2 ↦ h ⟨h1, h2⟩
              push Not at h2
              rcases h2 with ⟨w₀, hw₀, hcw₀⟩
              refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
              have hnotU : w₀ ∉ U := fun hu ↦ hUNo w₀ hu hw₀
              simp only [hnotU, ↓reduceIte]
              by_cases hb : w₀ ∈ histYesRows H v ∧ w₀ ∈ histNoRows H v
              · simp [hb]
              · have hny : w₀ ∉ histYesRows H v := fun hy ↦ hb ⟨hy, hw₀⟩
                simp [hny, hw₀, hcw₀]
            · push Not at h1
              rcases h1 with ⟨w₀, hw₀, hcw₀⟩
              refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
              have hnotU : w₀ ∉ U := fun hu ↦ hUYes w₀ hu hw₀
              simp only [hnotU, ↓reduceIte]
              by_cases hb : w₀ ∈ histYesRows H v ∧ w₀ ∈ histNoRows H v
              · simp [hb]
              · simp [hw₀, hcw₀]
          rw [hprod0, mul_zero, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← pmfExpect_eq_sum, colEdgesPMF_eq]
      rw [pmfExpect_pi_prod
        (fun _ : Fin n ↦ bernoulliPMF (layerEdgeProb n k (Fin.last k))
          (layerEdgeProb_mem_Icc hn (Fin.last k)).1 (layerEdgeProb_mem_Icc hn (Fin.last k)).2)
        (fun w x ↦
          if w ∈ U then (if x = true then b else 1)
          else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
          else if w ∈ histYesRows H v then (if x = true then (1 : ℝ) else 0)
          else if w ∈ histNoRows H v then (if x = false then (1 : ℝ) else 0)
          else 1)]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hplast : layerEdgeProb n k (Fin.last k) = (n : ℝ)⁻¹ := layerEdgeProb_last hk
      by_cases hwU : w ∈ U
      · simp only [hwU, ↓reduceIte]
        rw [pmfExpect_eq_sum, Fintype.sum_bool]
        simp only [bernoulliPMF_toReal, hplast, ↓reduceIte, Bool.false_eq_true, mul_one]
        ring
      · simp only [hwU, ↓reduceIte]
        by_cases h2 : w ∈ histYesRows H v ∧ w ∈ histNoRows H v
        · simp only [h2, ↓reduceIte]
          exact pmfExpect_const _ 0
        · simp only [h2, ↓reduceIte]
          by_cases h3 : w ∈ histYesRows H v
          · simp only [h3, ↓reduceIte]
            rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal,
              hplast]
            simp
          · simp only [h3, ↓reduceIte]
            by_cases h4 : w ∈ histNoRows H v
            · simp only [h4, ↓reduceIte]
              rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal,
                hplast]
              simp
            · simp only [h4, ↓reduceIte]
              exact pmfExpect_const _ 1
    have h2 := hcalc 2
    have h1 := hcalc 1
    have hprob_eq : pmfProb colD ({c : ColumnState n k | c.1 = Fin.last k} ∩ E) =
        ∑ col : Fin n → Bool,
          if (Fin.last k, col) ∈ E then
            (colD (Fin.last k, col)).toReal * (1 : ℝ) ^ (U.filter fun u ↦ col u = true).card
          else 0 := by
      rw [pmfProb_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last k)]
      · refine Finset.sum_congr rfl fun col _ ↦ ?_
        by_cases hE : (Fin.last k, col) ∈ E
        · have hm : (Fin.last k, col) ∈ ({c : ColumnState n k | c.1 = Fin.last k} ∩ E) :=
            ⟨rfl, hE⟩
          simp [hE, hm]
        · have hm : (Fin.last k, col) ∉ ({c : ColumnState n k | c.1 = Fin.last k} ∩ E) :=
            fun h' ↦ hE h'.2
          simp [hE, hm]
      · intro j _ hj
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hm : (j, col) ∉ ({c : ColumnState n k | c.1 = Fin.last k} ∩ E) :=
          fun h' ↦ hj h'.1
        simp [hm]
      · simp
    rw [h2, hprob_eq, h1, mul_assoc]
    congr 1
    -- Factor out `w ∈ U` from both products!
    have hprod_split : ∀ (f : Fin n → ℝ),
        (∏ w : Fin n, f w) = (∏ w ∈ U, f w) * (∏ w ∈ Uᶜ, f w) := fun f ↦
      (Finset.prod_mul_prod_compl U f).symm
    rw [hprod_split, hprod_split]
    have hU2 : (∏ w ∈ U,
        if w ∈ U then 1 + ((2 : ℝ) - 1) * (n : ℝ)⁻¹
        else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
        else if w ∈ histYesRows H v then (n : ℝ)⁻¹
        else if w ∈ histNoRows H v then 1 - (n : ℝ)⁻¹
        else 1) = (1 + (n : ℝ)⁻¹) ^ U.card := by
      have : ∀ w ∈ U, (if w ∈ U then 1 + ((2 : ℝ) - 1) * (n : ℝ)⁻¹
          else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
          else if w ∈ histYesRows H v then (n : ℝ)⁻¹
          else if w ∈ histNoRows H v then 1 - (n : ℝ)⁻¹
          else 1) = 1 + (n : ℝ)⁻¹ := fun w hw ↦ by
        simp only [hw, ↓reduceIte]; ring
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hU1 : (∏ w ∈ U,
        if w ∈ U then 1 + ((1 : ℝ) - 1) * (n : ℝ)⁻¹
        else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
        else if w ∈ histYesRows H v then (n : ℝ)⁻¹
        else if w ∈ histNoRows H v then 1 - (n : ℝ)⁻¹
        else 1) = 1 := by
      refine Finset.prod_eq_one fun w hw ↦ by simp [hw]
    have hcomp_eq : (∏ w ∈ Uᶜ,
        if w ∈ U then 1 + ((2 : ℝ) - 1) * (n : ℝ)⁻¹
        else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
        else if w ∈ histYesRows H v then (n : ℝ)⁻¹
        else if w ∈ histNoRows H v then 1 - (n : ℝ)⁻¹
        else 1) =
        ∏ w ∈ Uᶜ,
        if w ∈ U then 1 + ((1 : ℝ) - 1) * (n : ℝ)⁻¹
        else if w ∈ histYesRows H v ∧ w ∈ histNoRows H v then 0
        else if w ∈ histYesRows H v then (n : ℝ)⁻¹
        else if w ∈ histNoRows H v then 1 - (n : ℝ)⁻¹
        else 1 := by
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hnotU : w ∉ U := Finset.mem_compl.mp hw
      simp [hnotU]
    rw [hU2, hU1, one_mul, hcomp_eq, mul_comm]
  -- Split `2^{if c.1 = last k then ... else 0}` into the `c.1 = last k` and `c.1 ≠ last k` parts.
  have hsplit : (fun c : ColumnState n k ↦
      (2 : ℝ) ^ (if c.1 = Fin.last k then (U.filter fun u ↦ c.2 u = true).card else 0)) =
      fun c ↦ (if c.1 = Fin.last k then (2 : ℝ) ^ (U.filter fun u ↦ c.2 u = true).card else 0) +
        (if c.1 ≠ Fin.last k then (1 : ℝ) else 0) := by
    funext c; by_cases h : c.1 = Fin.last k <;> simp [h]
  rw [hsplit, pmfExpect_add, hnum]
  have hcompl : pmfExpect condD
      (fun c : ColumnState n k ↦ if c.1 ≠ Fin.last k then (1 : ℝ) else 0) = 1 - q := by
    have hset : {c : ColumnState n k | c.1 ≠ Fin.last k} =
        {c : ColumnState n k | c.1 = Fin.last k}ᶜ := by ext c; simp
    have : pmfProb condD {c : ColumnState n k | c.1 ≠ Fin.last k} = 1 - q := by
      rw [hset, pmfProb_compl]
    rw [pmfProb_eq_expect] at this
    exact this
  rw [hcompl]
  have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (1 + (n : ℝ)⁻¹) ^ U.card :=
    one_le_pow₀ (by linarith)
  have hpow_le_exp : (1 + (n : ℝ)⁻¹) ^ U.card ≤ Real.exp ((U.card : ℝ) / (n : ℝ)) := by
    have h1 : 1 + (n : ℝ)⁻¹ ≤ Real.exp ((n : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp ((n : ℝ)⁻¹)]
    calc
      (1 + (n : ℝ)⁻¹) ^ U.card ≤ (Real.exp ((n : ℝ)⁻¹)) ^ U.card :=
            pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp ((U.card : ℝ) * (n : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((U.card : ℝ) / (n : ℝ)) := by rw [div_eq_mul_inv]
  nlinarith

/-- **Conditional sparse-edge tail bound** (used by both `lem:sparse-removals` and
`lem:guessed-edges`): for any fixed set `F` of uncertified pairs given transcript `H`, the number
`Z(ω)` of true edges in `F` with right endpoint in `T_k` satisfies
`Pr[Z > 2 |F| / n + s | transcriptEvent H] ≤ exp(-(log 2) * s)` for every `s ≥ 0`. -/
theorem condPMF_sparse_set_tail {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n)))
    (F : Finset (Fin n × Fin n))
    (hFYes : ∀ e ∈ F, e.1 ∉ histYesRows H e.2)
    (hFNo : ∀ e ∈ F, e.1 ∉ histNoRows H e.2)
    (hpos : 0 < pmfProb (layeredConfigDist (n := n) (k := k) hn α hα0 hkα) (transcriptEvent H))
    (s : ℝ) :
    pmfProb (condPMF (layeredConfigDist (n := n) (k := k) hn α hα0 hkα) (transcriptEvent H) hpos)
      {ω | 2 * (F.card : ℝ) / (n : ℝ) + s <
        ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} ≤
      Real.exp (-Real.log 2 * s) := by
  classical
  let Fv : Fin n → Finset (Fin n) := fun v ↦ Finset.univ.filter fun u ↦ (u, v) ∈ F
  have hsum_Fv : ∑ v : Fin n, (Fv v).card = F.card := by
    have hbij : F.card = ∑ v : Fin n, (F.filter fun e ↦ e.2 = v).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (fun e _ ↦ Finset.mem_univ e.2)]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_eq_sum_ones]
    rw [hbij]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Finset.card_bij (fun u _ ↦ (u, v)) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
    · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heF, rfl⟩
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF⟩, rfl⟩
  have hZ_eq : ∀ ω : LayeredConfig n k,
      (F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card =
      ∑ v : Fin n, if (ω v).1 = Fin.last k then ((Fv v).filter fun u ↦ (ω v).2 u = true).card
        else 0 := by
    intro ω
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (fun e _ ↦ Finset.mem_univ e.2)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    by_cases hv : (ω v).1 = Fin.last k
    · simp only [hv, ↓reduceIte]
      refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he1, rfl⟩
        rcases Finset.mem_filter.mp he1 with ⟨heF, _, hGe⟩
        rw [LayeredConfig.graph_apply] at hGe
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF⟩, hGe⟩
      · intro e₁ h₁ e₂ h₂ hfst
        have hsnd1 := (Finset.mem_filter.mp h₁).2
        have hsnd2 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext hfst (hsnd1.trans hsnd2.symm)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huFv, huE⟩
        have huF := (Finset.mem_filter.mp huFv).2
        have hsp : v ∈ ω.sparseSet := by
          rw [LayeredConfig.sparseSet_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, congrArg Fin.val hv⟩
        have huE' : ω.graph (u, v) = true := by
          rw [LayeredConfig.graph_apply]; exact huE
        exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨huF, hsp, huE'⟩, rfl⟩, rfl⟩
    · simp only [hv, ↓reduceIte, Finset.card_eq_zero]
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, hsp, _⟩ rfl
      rw [LayeredConfig.sparseSet_eq, Finset.mem_filter] at hsp
      exact hv (Fin.ext hsp.2)
  -- Bound the MGF `E[2^{Z(ω)} | transcriptEvent H] ≤ exp(|F| / n)`.
  have hrectH : {ω : LayeredConfig n k | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} =
      transcriptEvent H := by
    ext ω; exact (transcriptEvent_eq_rectangle H ω).symm
  have hpos_pi : 0 < pmfProb (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn α hα0 hkα)
      {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} := by
    rw [hrectH, ← layeredConfigDist_eq hn α hα0 hkα]; exact hpos
  have hpos_v : ∀ v : Fin n,
      0 < pmfProb (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v) := fun v ↦ by
    have hp := hpos_pi
    rw [pmfProb_pi_rectangle] at hp
    by_contra hle
    have h0 : pmfProb (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H v) = 0 :=
      le_antisymm (not_lt.mp hle) (pmfProb_nonneg _ _)
    have : (∏ w : Fin n,
        pmfProb (columnDist (n := n) (k := k) hn α hα0 hkα) (colTranscriptEvent H w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) h0
    linarith
  have hcond_eq : condPMF (layeredConfigDist (n := n) (k := k) hn α hα0 hkα)
      (transcriptEvent H) hpos =
      condPMF (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn α hα0 hkα)
        {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} hpos_pi := by
    congr 1
    · exact layeredConfigDist_eq hn α hα0 hkα
    · exact hrectH.symm
  have hmgf : pmfExpect (condPMF (layeredConfigDist (n := n) (k := k) hn α hα0 hkα)
      (transcriptEvent H) hpos)
      (fun ω ↦ (2 : ℝ) ^ (F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card) ≤
      Real.exp ((F.card : ℝ) / (n : ℝ)) := by
    have hprod_fn : (fun ω : LayeredConfig n k ↦
        (2 : ℝ) ^ (F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card) =
        fun ω ↦ ∏ v : Fin n,
          (2 : ℝ) ^ (if (ω v).1 = Fin.last k then
            ((Fv v).filter fun u ↦ (ω v).2 u = true).card else 0) := by
      funext ω; rw [hZ_eq ω, Finset.prod_pow_eq_pow_sum]
    rw [hprod_fn, hcond_eq, condPMF_pi_rectangle]
    rw [pmfExpect_pi_prod
      (fun v : Fin n ↦ condPMF (columnDist (n := n) (k := k) hn α hα0 hkα)
        (colTranscriptEvent H v) (hpos_v v))
      (fun v c ↦ (2 : ℝ) ^ (if c.1 = Fin.last k then
        ((Fv v).filter fun u ↦ c.2 u = true).card else 0))]
    have hfac : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        pmfExpect (condPMF (columnDist (n := n) (k := k) hn α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v))
          (fun c : ColumnState n k ↦ (2 : ℝ) ^ (if c.1 = Fin.last k then
            ((Fv v).filter fun u ↦ c.2 u = true).card else 0)) ≤
        Real.exp (((Fv v).card : ℝ) / (n : ℝ)) := fun v _ ↦
      condPMF_col_sparse_mgf hn hk α hα0 hkα H v (Fv v)
        (fun u hu ↦ hFYes (u, v) (Finset.mem_filter.mp hu).2)
        (fun u hu ↦ hFNo (u, v) (Finset.mem_filter.mp hu).2) (hpos_v v)
    have hnn : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ pmfExpect (condPMF (columnDist (n := n) (k := k) hn α hα0 hkα)
          (colTranscriptEvent H v) (hpos_v v))
          (fun c : ColumnState n k ↦ (2 : ℝ) ^ (if c.1 = Fin.last k then
            ((Fv v).filter fun u ↦ c.2 u = true).card else 0)) := fun v _ ↦
      pmfExpect_nonneg _ (fun _ ↦ by positivity)
    calc
      ∏ v : Fin n, pmfExpect _ _ ≤ ∏ v : Fin n, Real.exp (((Fv v).card : ℝ) / (n : ℝ)) :=
            Finset.prod_le_prod₀ hnn hfac
      _ = Real.exp (∑ v : Fin n, ((Fv v).card : ℝ) / (n : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp ((F.card : ℝ) / (n : ℝ)) := by
            rw [← Finset.sum_div]; congr 2; exact_mod_cast hsum_Fv
  -- Apply Markov's inequality on `2 ^ Z(ω)`.
  set T : ℝ := Real.exp (Real.log 2 * (2 * (F.card : ℝ) / (n : ℝ) + s))
  have hT_pos : 0 < T := Real.exp_pos _
  have hmarkov : T * pmfProb (condPMF (layeredConfigDist (n := n) (k := k) hn α hα0 hkα)
      (transcriptEvent H) hpos)
      {ω | 2 * (F.card : ℝ) / (n : ℝ) + s <
        ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} ≤
      Real.exp ((F.card : ℝ) / (n : ℝ)) := by
    refine le_trans ?_ hmgf
    rw [pmfProb_eq_expect, ← pmfExpect_smul]
    refine pmfExpect_mono _ fun ω ↦ ?_
    split_ifs with hgt
    · rw [mul_one]
      have hpow_eq : (2 : ℝ) ^ (F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card =
          Real.exp (Real.log 2 *
            ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hgt)
        (Real.log_nonneg (by norm_num)))
    · rw [mul_zero]; positivity
  have h1 : pmfProb (condPMF (layeredConfigDist (n := n) (k := k) hn α hα0 hkα)
      (transcriptEvent H) hpos)
      {ω | 2 * (F.card : ℝ) / (n : ℝ) + s <
        ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} ≤
      Real.exp ((F.card : ℝ) / (n : ℝ)) / T :=
    (le_div_iff₀' hT_pos).mpr hmarkov
  refine h1.trans ?_
  dsimp only [T]
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hlog2 := five_eighths_le_log_two
  have hFn_nn : 0 ≤ (F.card : ℝ) / (n : ℝ) := by positivity
  have hexp_ring : Real.log 2 * (2 * (F.card : ℝ) / (n : ℝ) + s) =
      2 * Real.log 2 * ((F.card : ℝ) / (n : ℝ)) + Real.log 2 * s := by ring
  nlinarith

/-! ### High-Probability Round Lemmas (`lem:new-pairs`, `lem:negative-removals`,
`lem:sparse-removals`, `lem:guessed-edges`) -/

/-- Candidate prefix union `F_r = ⋃_{q ∈ Q_{r+1}} F_q` for round `r + 1`, determined solely by
the query list `Q` and the `r`-round history `H`. -/
def roundPrefixUnion {n : ℕ} (H : List (DemandQuery n × Option (Fin n))) (Rr : Finset (Fin n))
    (t : ℕ) (Q : List (DemandQuery n)) : Finset (Fin n × Fin n) :=
  Q.foldr (fun q acc ↦ queryPrefixPairs H Rr t q ∪ acc) ∅

/-- Cardinality of `roundPrefixUnion` is at most `Q.length * t`. -/
theorem card_roundPrefixUnion_le {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (t : ℕ) (Q : List (DemandQuery n)) :
    (roundPrefixUnion H Rr t Q).card ≤ Q.length * t := by
  induction Q with
  | nil => simp [roundPrefixUnion]
  | cons q Q ih =>
    have hcons : roundPrefixUnion H Rr t (q :: Q) =
        queryPrefixPairs H Rr t q ∪ roundPrefixUnion H Rr t Q := rfl
    rw [hcons, List.length_cons, Nat.succ_mul]
    have h1 := Finset.card_union_le (queryPrefixPairs H Rr t q) (roundPrefixUnion H Rr t Q)
    have h2 := card_queryPrefixPairs_le H Rr t q
    omega

/-- Membership in `roundPrefixUnion`. -/
theorem mem_roundPrefixUnion_iff {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (t : ℕ) (Q : List (DemandQuery n)) (e : Fin n × Fin n) :
    e ∈ roundPrefixUnion H Rr t Q ↔ ∃ q ∈ Q, e ∈ queryPrefixPairs H Rr t q := by
  induction Q with
  | nil => simp [roundPrefixUnion]
  | cons q Q ih =>
    have hcons : roundPrefixUnion H Rr t (q :: Q) =
        queryPrefixPairs H Rr t q ∪ roundPrefixUnion H Rr t Q := rfl
    rw [hcons, Finset.mem_union, ih]
    simp

/-- **Lemma `lem:new-pairs`** (`k-round-lb-updated.tex:414`, general prefix `t`):
Conditional on any positive-probability `r`-round transcript `H` with round-`r + 1` query list `Q`,
the probability that some query `q ∈ Q` fails its prefix condition (all first `t` uncertified pairs
into `R_r` are non-edges) is at most `Q.length * exp(-(1/4) t n^{-r/k} α)`.
On the complementary good event, every newly certified pair `(u, v)` in round `r + 1` with `v ∈ R_r`
lies in `roundPrefixUnion H R_r t Q`, which has size at most `Q.length * t`. -/
theorem lem_new_pairs {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n))) (Q : List (DemandQuery n))
    (hpos : 0 < pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
      (transcriptEvent H))
    (t : ℕ) :
    let Rr := residualSet n k r H
    let bad := {ω : LayeredConfig n k | ∃ q ∈ Q,
      t ≤ (queryUncertList H Rr q).length ∧
      ∀ v ∈ (queryUncertList H Rr q).take t, ω.graph (q.u, v) = false}
    pmfProb (condPMF (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
        (transcriptEvent H) hpos) bad ≤
      (Q.length : ℝ) * Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) ∧
    (∀ ω : LayeredConfig n k, ω ∉ bad →
      ∀ q ∈ Q, ∀ e ∈ queryYesPairs q (dem ω.graph q) ∪ queryNoPairs q (dem ω.graph q),
        e.2 ∈ Rr → e.1 ∉ histNoRows H e.2 → e ∈ roundPrefixUnion H Rr t Q) := by
  classical
  set Rr := residualSet n k r H
  set condD := condPMF (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
    (transcriptEvent H) hpos
  have hRr : ∀ v ∈ Rr, histYesRows H v = ∅ ∧
      (histNoRows H v).card ≤ if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊ :=
    fun v hv ↦ (Finset.mem_filter.mp hv).2
  constructor
  · have hsub : {ω : LayeredConfig n k | ∃ q ∈ Q,
        t ≤ (queryUncertList H Rr q).length ∧
        ∀ v ∈ (queryUncertList H Rr q).take t, ω.graph (q.u, v) = false} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin Q.length)),
          {ω : LayeredConfig n k | t ≤ (queryUncertList H Rr (Q[i.1]'i.isLt)).length ∧
            ∀ v ∈ (queryUncertList H Rr (Q[i.1]'i.isLt)).take t,
              ω.graph ((Q[i.1]'i.isLt).u, v) = false} := by
      rintro ω ⟨q, hq, hlen, hall⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      exact Set.mem_biUnion (x := (⟨idx, hidx⟩ : Fin Q.length)) (Finset.mem_univ _) ⟨hlen, hall⟩
    refine (pmfProb_mono condD hsub).trans ((pmfProb_biUnion_le condD _ _).trans ?_)
    have hn1 : 1 ≤ n := by omega
    have heach : ∀ i : Fin Q.length,
        pmfProb condD {ω : LayeredConfig n k | t ≤ (queryUncertList H Rr (Q[i.1]'i.isLt)).length ∧
          ∀ v ∈ (queryUncertList H Rr (Q[i.1]'i.isLt)).take t,
            ω.graph ((Q[i.1]'i.isLt).u, v) = false} ≤
        Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) := by
      intro i
      refine (lem_query_prefix hn hk h2k hrk α hα0 hkα H Rr hRr hpos t _).trans ?_
      set p := (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α
      have hp1 : p ≤ 1 := by
        have hle1 := (layerEdgeProb_mem_Icc (n := n) (k := k) hn1 ⟨r, by omega⟩).2
        have hnn := (layerEdgeProb_mem_Icc (n := n) (k := k) hn1 ⟨r, by omega⟩).1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hα1 : α ≤ 1 := by nlinarith
        dsimp only [p]
        nlinarith
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      calc
        (1 - p) ^ t ≤ (Real.exp (-p)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
        _ = Real.exp ((t : ℝ) * (-p)) := (Real.exp_nat_mul (-p) t).symm
        _ = Real.exp (-((t : ℝ) * p)) := by congr 1; ring
    calc
      ∑ i : Fin Q.length, pmfProb condD _
          ≤ ∑ _i : Fin Q.length,
              Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) :=
            Finset.sum_le_sum fun i _ ↦ heach i
      _ = (Q.length : ℝ) *
            Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) := by
            simp
  · intro ω hnotbad q hq e he hvR hno
    have hgood : (queryUncertList H Rr q).length < t ∨
        ∃ v ∈ (queryUncertList H Rr q).take t, ω.graph (q.u, v) = true := by
      by_contra hneg
      push Not at hneg
      refine hnotbad ⟨q, hq, hneg.1, fun v hv ↦ ?_⟩
      cases hb : ω.graph (q.u, v)
      · rfl
      · exact absurd hb (hneg.2 v hv)
    exact (mem_roundPrefixUnion_iff H Rr t Q e).mpr
      ⟨q, hq, query_new_pairs_subset_prefix H Rr t q ω.graph hgood he hvR hno⟩

/-- Helper: when `2 ^ k ≤ n` and `r < k`, the jump in non-edge threshold from round `r` to `r + 1`
is at least `(1 / 2) * n^{(r + 1)/k}` (specifically, for any `v ∈ NO_r`, `v` acquires at least
`(1 / 2) * n^{(r + 1)/k}` new certified non-edges in round `r + 1`). -/
theorem noRemoved_new_no_ge {n k q r : ℕ} {β : Type*}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (alg : DetDemandAlg n β k q) (G : BipartiteGraph n) {v : Fin n}
    (hv : v ∈ noRemovedSet alg r hrk G) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
      (((histNoRows (alg.roundHist (r + 1) hrk G).flatten v) \
        histNoRows (alg.roundHist r (le_of_lt hrk) G).flatten v).card : ℝ) := by
  set Hr := (alg.roundHist r (le_of_lt hrk) G).flatten
  set Hr1 := (alg.roundHist (r + 1) hrk G).flatten
  have hsub_no : histNoRows Hr v ⊆ histNoRows Hr1 v := by
    intro u hu
    rw [mem_histNoRows_iff] at hu ⊢
    dsimp only [Hr, Hr1] at hu ⊢
    rw [roundHist_flatten_succ r hrk alg G, (histPairs_append _ _).2]
    exact Finset.mem_union_left _ hu
  have hv_mem := Finset.mem_filter.mp hv
  have hv_Rr := (Finset.mem_filter.mp hv_mem.1).2
  have hle_r : (histNoRows Hr v).card ≤ residualNoCap n k r := hv_Rr.2
  have hgt_r1 : residualNoCap n k (r + 1) < (histNoRows Hr1 v).card := hv_mem.2.2
  have hdiff_nat : residualNoCap n k (r + 1) + 1 - residualNoCap n k r ≤
      (histNoRows Hr1 v \ histNoRows Hr v).card := by
    rw [Finset.card_sdiff_of_subset hsub_no]
    omega
  have hdiff_r : ((residualNoCap n k (r + 1) + 1 : ℕ) : ℝ) - (residualNoCap n k r : ℝ) ≤
      ((histNoRows Hr1 v \ histNoRows Hr v).card : ℝ) := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle_cap : residualNoCap n k r ≤ residualNoCap n k (r + 1) + 1 := by
      have : residualNoCap n k r ≤ residualNoCap n k (r + 1) := by
        by_cases hr0 : r = 0
        · simp [residualNoCap, hr0]
        · simp only [residualNoCap, hr0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1_r ?_)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (by positivity)
      omega
    have hcast : ((residualNoCap n k (r + 1) + 1 - residualNoCap n k r : ℕ) : ℝ) ≤
        ((histNoRows Hr1 v \ histNoRows Hr v).card : ℝ) := by exact_mod_cast hdiff_nat
    rwa [Nat.cast_sub hle_cap] at hcast
  refine le_trans ?_ hdiff_r
  by_cases hr0 : r = 0
  · subst hr0
    have hgt_pow : (n : ℝ) ^ (((0 + 1 : ℕ) : ℝ) / (k : ℝ)) <
        ((residualNoCap n k (0 + 1) + 1 : ℕ) : ℝ) := by
      simp only [residualNoCap, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hcap0 : residualNoCap n k 0 = 0 := rfl
    rw [hcap0, Nat.cast_zero, sub_zero]
    have hpos : (0 : ℝ) < (n : ℝ) ^ (((0 + 1 : ℕ) : ℝ) / (k : ℝ)) := by positivity
    linarith
  · have hgt_pow : (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) <
        ((residualNoCap n k (r + 1) + 1 : ℕ) : ℝ) := by
      simp only [residualNoCap, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hle_rpow : (residualNoCap n k r : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) / (k : ℝ)) := by
      simp only [residualNoCap, hr0, ↓reduceIte]
      exact Nat.floor_le (by positivity)
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have h2k_r : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2k
      have hpow := Real.rpow_le_rpow (by positivity) h2k_r (by positivity : 0 ≤ (1 : ℝ) / k)
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)] at hpow
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      rwa [this, Real.rpow_one] at hpow
    have hmul_pow : (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) =
        (n : ℝ) ^ ((r : ℝ) / (k : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      congr 1; push_cast; ring
    have hnr_nn : 0 ≤ (n : ℝ) ^ ((r : ℝ) / (k : ℝ)) := by positivity
    nlinarith

private lemma pmfProb_nonempty_of_pos {Ω : Type*} [Finite Ω] {p : PMF Ω} {E : Set Ω}
    (hpos : 0 < pmfProb p E) : E.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, pmfProb_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Lemma `lem:negative-removals`** (`k-round-lb-updated.tex:452`, general prefix `t`):
For any deterministic algorithm `alg` and round `r < k`,
`Pr[|NO_r| > 2 q t / n^{(r+1)/k}] ≤ q * exp(-(1/4) t n^{-r/k} α)`. -/
theorem lem_negative_removals {n k q r : ℕ} {β : Type*}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (alg : DetDemandAlg n β k q) (t : ℕ) :
    pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
      {ω | 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) <
        ((noRemovedSet alg r hrk ω.graph).card : ℝ)} ≤
      (q : ℝ) * Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set μ := layeredConfigDist (n := n) (k := k) hn1 α hα0 hkα
  refine pmfProb_le_of_cond_le μ (fun ω ↦ alg.roundHist r (le_of_lt hrk) ω.graph) _ fun τ hpos ↦ ?_
  -- Pick a witness `ω₀` in the positive-probability fibre `{ω | roundHist r ω.graph = τ}`.
  obtain ⟨ω₀, hω₀⟩ := pmfProb_nonempty_of_pos hpos
  have hω₀' : alg.roundHist r (le_of_lt hrk) ω₀.graph = τ := hω₀
  set H := τ.flatten
  set Q := alg.roundQueries r hrk ω₀.graph
  have hfibre : {ω : LayeredConfig n k | alg.roundHist r (le_of_lt hrk) ω.graph = τ} =
      transcriptEvent H := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_transcriptEvent_iff, H]
    rw [← hω₀']
    exact (alg.roundHist_eq_iff r (le_of_lt hrk) ω₀.graph ω.graph).1
  have hposH : 0 < pmfProb μ (transcriptEvent H) := hfibre ▸ hpos
  have hcond_eq : condPMF μ {ω | alg.roundHist r (le_of_lt hrk) ω.graph = τ} hpos =
      condPMF μ (transcriptEvent H) hposH := by congr 1
  rw [hcond_eq]
  have hnp := lem_new_pairs hn hk h2k hrk α hα0 hkα H Q hposH t
  set Rr := residualSet n k r H
  set bad := {ω : LayeredConfig n k | ∃ q' ∈ Q,
    t ≤ (queryUncertList H Rr q').length ∧
    ∀ v ∈ (queryUncertList H Rr q').take t, ω.graph (q'.u, v) = false}
  -- Show on `transcriptEvent H \ bad`, `|NO_r| ≤ 2 q t / n^{(r+1)/k}`.
  have hsub : {ω : LayeredConfig n k |
      2 * (q : ℝ) * (t : ℝ) / (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) <
        ((noRemovedSet alg r hrk ω.graph).card : ℝ)} ∩ transcriptEvent H ⊆ bad := by
    rintro ω ⟨hgt, hmemH⟩
    by_contra hnotbad
    have hhist_eq : alg.roundHist r (le_of_lt hrk) ω.graph = τ := by
      have : ω ∈ {ω' : LayeredConfig n k | alg.roundHist r (le_of_lt hrk) ω'.graph = τ} :=
        hfibre.symm ▸ hmemH
      exact this
    have hQ_eq : alg.roundQueries r hrk ω.graph = Q :=
      (alg.roundHist_eq_iff r (le_of_lt hrk) ω₀.graph ω.graph).2.1 (hhist_eq.trans hω₀'.symm) hrk
    set F := roundPrefixUnion H Rr t Q
    -- Every new NO pair `(u, v)` with `v ∈ NO_r` lies in `F`.
    have hnew_sub : (noRemovedSet alg r hrk ω.graph).biUnion
        (fun v ↦ (histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \
          histNoRows H v).image (·, v)) ⊆ F := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨v, hvNO, hev⟩
      rcases Finset.mem_image.mp hev with ⟨u, huDiff, rfl⟩
      rcases Finset.mem_sdiff.mp huDiff with ⟨hu1, hu0⟩
      have hvR : v ∈ Rr := by
        have := (Finset.mem_filter.mp hvNO).1
        rwa [hhist_eq] at this
      have hnot0 : (u, v) ∉ histNoPairs H := fun h ↦
        hu0 ((mem_histNoRows_iff H v u).mpr h)
      have hin1 : (u, v) ∈ histNoPairs (alg.roundHist (r + 1) hrk ω.graph).flatten :=
        (mem_histNoRows_iff _ v u).mp hu1
      rw [roundHist_flatten_succ r hrk alg ω.graph, hhist_eq, hQ_eq, (histPairs_append _ _).2,
        Finset.mem_union] at hin1
      rcases hin1 with h0 | hnew
      · exact absurd h0 hnot0
      · obtain ⟨qa, hqa_mem, hqa_no⟩ := (mem_histPairs_iff _ _).2.mp hnew
        rcases List.mem_map.mp hqa_mem with ⟨q', hq'Q, rfl⟩
        exact hnp.2 ω hnotbad q' hq'Q (u, v) (Finset.mem_union_right _ hqa_no) hvR hu0
    have hcard_disj : ∑ v ∈ noRemovedSet alg r hrk ω.graph,
        (histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \ histNoRows H v).card ≤
        F.card := by
      have hbi : ((noRemovedSet alg r hrk ω.graph).biUnion
          (fun v ↦ (histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \
            histNoRows H v).image (·, v))).card =
          ∑ v ∈ noRemovedSet alg r hrk ω.graph,
            ((histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \
              histNoRows H v).image (·, v)).card := by
        refine Finset.card_biUnion fun v₁ _ v₂ _ hne ↦ ?_
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨_, _, h2⟩
        exact hne (congrArg Prod.snd h2).symm
      calc
        ∑ v ∈ noRemovedSet alg r hrk ω.graph,
            (histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \ histNoRows H v).card
            = ∑ v ∈ noRemovedSet alg r hrk ω.graph,
                ((histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \
                  histNoRows H v).image (·, v)).card := by
              refine Finset.sum_congr rfl fun v _ ↦
                (Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h)).symm
        _ = ((noRemovedSet alg r hrk ω.graph).biUnion _).card := hbi.symm
        _ ≤ F.card := Finset.card_le_card hnew_sub
    have hF_le : (F.card : ℝ) ≤ (q : ℝ) * (t : ℝ) := by
      have h1 : F.card ≤ Q.length * t := card_roundPrefixUnion_le H Rr t Q
      have h2 : Q.length ≤ q := alg.roundQueries_length_le r hrk ω₀.graph
      have h3 : F.card ≤ q * t := h1.trans (Nat.mul_le_mul_right t h2)
      exact_mod_cast h3
    have hsum_lb : ((noRemovedSet alg r hrk ω.graph).card : ℝ) *
        ((1 / 2 : ℝ) * (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ))) ≤ (F.card : ℝ) := by
      calc
        ((noRemovedSet alg r hrk ω.graph).card : ℝ) *
            ((1 / 2 : ℝ) * (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)))
            = ∑ _v ∈ noRemovedSet alg r hrk ω.graph,
                ((1 / 2 : ℝ) * (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ noRemovedSet alg r hrk ω.graph,
              (((histNoRows (alg.roundHist (r + 1) hrk ω.graph).flatten v \
                histNoRows H v).card : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have := noRemoved_new_no_ge hn hk h2k hrk alg ω.graph hv
              rwa [hhist_eq] at this
        _ ≤ (F.card : ℝ) := by exact_mod_cast hcard_disj
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by positivity
    have hle_bound : ((noRemovedSet alg r hrk ω.graph).card : ℝ) ≤
        2 * (q : ℝ) * (t : ℝ) / (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [le_div_iff₀ hpow_pos]
      nlinarith
    change 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) < _ at hgt
    linarith
  -- Transfer via `pmfProb_condPMF`.
  have hprob_sub : pmfProb (condPMF μ (transcriptEvent H) hposH)
      {ω | 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (k : ℝ)) <
        ((noRemovedSet alg r hrk ω.graph).card : ℝ)} ≤
      pmfProb (condPMF μ (transcriptEvent H) hposH) bad := by
    rw [pmfProb_condPMF, pmfProb_condPMF]
    refine div_le_div_of_nonneg_right (pmfProb_mono μ ?_) hposH.le
    intro ω hω
    exact ⟨hsub hω, hω.2⟩
  refine hprob_sub.trans (hnp.1.trans ?_)
  have hQle : (Q.length : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast alg.roundQueries_length_le r hrk ω₀.graph
  exact mul_le_mul_of_nonneg_right hQle (Real.exp_pos _).le

/-- **Lemma `lem:sparse-removals`** (`k-round-lb-updated.tex:499`, general prefix `t` & slack `s`):
For any deterministic algorithm `alg` and round `r < k`,
`Pr[|YES_r ∩ T_k| > 2 q t / n + s] ≤ q * exp(-(1/4) t n^{-r/k} α) + exp(-(log 2) * s)`. -/
theorem lem_sparse_removals {n k q r : ℕ} {β : Type*}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (alg : DetDemandAlg n β k q) (t : ℕ) (s : ℝ) :
    pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 hkα)
      {ω | 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) + s <
        (((yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet).card : ℝ)} ≤
      (q : ℝ) * Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) +
      Real.exp (-Real.log 2 * s) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set μ := layeredConfigDist (n := n) (k := k) hn1 α hα0 hkα
  refine pmfProb_le_of_cond_le μ (fun ω ↦ alg.roundHist r (le_of_lt hrk) ω.graph) _ fun τ hpos ↦ ?_
  obtain ⟨ω₀, hω₀⟩ := pmfProb_nonempty_of_pos hpos
  have hω₀' : alg.roundHist r (le_of_lt hrk) ω₀.graph = τ := hω₀
  set H := τ.flatten
  set Q := alg.roundQueries r hrk ω₀.graph
  have hfibre : {ω : LayeredConfig n k | alg.roundHist r (le_of_lt hrk) ω.graph = τ} =
      transcriptEvent H := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_transcriptEvent_iff, H]
    rw [← hω₀']
    exact (alg.roundHist_eq_iff r (le_of_lt hrk) ω₀.graph ω.graph).1
  have hposH : 0 < pmfProb μ (transcriptEvent H) := hfibre ▸ hpos
  have hcond_eq : condPMF μ {ω | alg.roundHist r (le_of_lt hrk) ω.graph = τ} hpos =
      condPMF μ (transcriptEvent H) hposH := by congr 1
  rw [hcond_eq]
  set Rr := residualSet n k r H
  set F := roundPrefixUnion H Rr t Q
  set bad := {ω : LayeredConfig n k | ∃ q' ∈ Q,
    t ≤ (queryUncertList H Rr q').length ∧
    ∀ v ∈ (queryUncertList H Rr q').take t, ω.graph (q'.u, v) = false}
  have hnp := lem_new_pairs hn hk h2k hrk α hα0 hkα H Q hposH t
  -- Every pair in `F` is uncertified in `H`.
  have hFYes : ∀ e ∈ F, e.1 ∉ histYesRows H e.2 := by
    intro e he
    obtain ⟨q', _, hq'⟩ := (mem_roundPrefixUnion_iff H Rr t Q e).mp he
    have hmem := mem_queryPrefixPairs_spec H Rr t q' hq'
    have hY0 := (Finset.mem_filter.mp hmem.2.1).2.1
    rw [hY0]; exact Finset.notMem_empty _
  have hFNo : ∀ e ∈ F, e.1 ∉ histNoRows H e.2 := by
    intro e he
    obtain ⟨q', _, hq'⟩ := (mem_roundPrefixUnion_iff H Rr t Q e).mp he
    exact (mem_queryPrefixPairs_spec H Rr t q' hq').2.2
  have hF_le : (F.card : ℝ) ≤ (q : ℝ) * (t : ℝ) := by
    have h1 : F.card ≤ Q.length * t := card_roundPrefixUnion_le H Rr t Q
    have h2 : Q.length ≤ q := alg.roundQueries_length_le r hrk ω₀.graph
    exact_mod_cast h1.trans (Nat.mul_le_mul_right t h2)
  -- On `transcriptEvent H \ bad`, `|YES_r ∩ T_k| ≤ Z_r(F)`.
  have hsub : {ω : LayeredConfig n k | 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) + s <
        (((yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet).card : ℝ)} ∩ transcriptEvent H ⊆
      bad ∪ {ω : LayeredConfig n k | 2 * (F.card : ℝ) / (n : ℝ) + s <
        ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} := by
    rintro ω ⟨hgt, hmemH⟩
    by_cases hbad : ω ∈ bad
    · exact Or.inl hbad
    · right
      have hhist_eq : alg.roundHist r (le_of_lt hrk) ω.graph = τ := by
        have : ω ∈ {ω' : LayeredConfig n k | alg.roundHist r (le_of_lt hrk) ω'.graph = τ} :=
          hfibre.symm ▸ hmemH
        exact this
      have hQ_eq : alg.roundQueries r hrk ω.graph = Q :=
        (alg.roundHist_eq_iff r (le_of_lt hrk) ω₀.graph ω.graph).2.1 (hhist_eq.trans hω₀'.symm) hrk
      -- Inject `YES_r ∩ T_k` into `F.filter (fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true)`.
      have hcard_le : ((yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet).card ≤
          (F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card := by
        have hex_edge : ∀ v ∈ (yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet,
            ∃ u : Fin n, (u, v) ∈ F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true := by
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvY, hvSp⟩
          rcases Finset.mem_filter.mp hvY with ⟨hvRr, hvNe⟩
          rw [hhist_eq] at hvRr
          obtain ⟨u, huY1⟩ := hvNe
          have huY1' : (u, v) ∈ histYesPairs (alg.roundHist (r + 1) hrk ω.graph).flatten :=
            (mem_histYesRows_iff _ v u).mp huY1
          have hGe : ω.graph (u, v) = true := (histPairs_sound alg (r + 1) hrk ω.graph).1 _ huY1'
          have huNotY0 : (u, v) ∉ histYesPairs H := by
            intro h0
            have hY0 := (Finset.mem_filter.mp hvRr).2.1
            have : u ∈ histYesRows H v := (mem_histYesRows_iff H v u).mpr h0
            rw [hY0] at this; exact Finset.notMem_empty _ this
          have huNotN0 : u ∉ histNoRows H v := by
            intro hno
            have hnoP : (u, v) ∈ histNoPairs H := (mem_histNoRows_iff H v u).mp hno
            have hf := ((mem_transcriptEvent_iff H ω).mp hmemH).2 _ hnoP
            rw [hGe] at hf; exact Bool.noConfusion hf
          rw [roundHist_flatten_succ r hrk alg ω.graph, hhist_eq, hQ_eq, (histPairs_append _ _).1,
            Finset.mem_union] at huY1'
          rcases huY1' with h0 | hnew
          · exact absurd h0 huNotY0
          · obtain ⟨qa, hqa_mem, hqa_yes⟩ := (mem_histPairs_iff _ _).1.mp hnew
            rcases List.mem_map.mp hqa_mem with ⟨q', hq'Q, rfl⟩
            have hinF := hnp.2 ω hbad q' hq'Q (u, v)
              (Finset.mem_union_left _ hqa_yes) hvRr huNotN0
            exact ⟨u, Finset.mem_filter.mpr ⟨hinF, hvSp, hGe⟩⟩
        let f : Fin n → Fin n × Fin n := fun v ↦
          if hv : v ∈ (yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet then
            ((hex_edge v hv).choose, v)
          else (v, v)
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro v hv
          rw [Finset.mem_coe] at hv
          simp only [Finset.mem_coe, f, hv, ↓reduceDIte]
          exact (hex_edge v hv).choose_spec
        · intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_coe] at hv₁ hv₂
          simp only [f, hv₁, hv₂, ↓reduceDIte] at heq
          exact congrArg Prod.snd heq
      have hcard_r : (((yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet).card : ℝ) ≤
          ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ) := by
        exact_mod_cast hcard_le
      have hFdiv : 2 * (F.card : ℝ) / (n : ℝ) ≤ 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right (by linarith) (by positivity)
      change 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) + s < _ at hgt
      change 2 * (F.card : ℝ) / (n : ℝ) + s < _
      linarith
  have hprob_sub : pmfProb (condPMF μ (transcriptEvent H) hposH)
      {ω | 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) + s <
        (((yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet).card : ℝ)} ≤
      pmfProb (condPMF μ (transcriptEvent H) hposH) bad +
      pmfProb (condPMF μ (transcriptEvent H) hposH)
        {ω | 2 * (F.card : ℝ) / (n : ℝ) + s <
          ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} := by
    have h1 : pmfProb (condPMF μ (transcriptEvent H) hposH)
        {ω | 2 * (q : ℝ) * (t : ℝ) / (n : ℝ) + s <
          (((yesRemovedSet alg r hrk ω.graph) ∩ ω.sparseSet).card : ℝ)} ≤
        pmfProb (condPMF μ (transcriptEvent H) hposH)
          (bad ∪ {ω | 2 * (F.card : ℝ) / (n : ℝ) + s <
            ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)}) := by
      rw [pmfProb_condPMF, pmfProb_condPMF]
      refine div_le_div_of_nonneg_right (pmfProb_mono μ fun ω hω ↦ ⟨hsub hω, hω.2⟩) hposH.le
    exact h1.trans (pmfProb_union_le _ _ _)
  have hQle : (Q.length : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast alg.roundQueries_length_le r hrk ω₀.graph
  have h1 : pmfProb (condPMF μ (transcriptEvent H) hposH) bad ≤
      (q : ℝ) * Real.exp (-((t : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α))) :=
    hnp.1.trans (mul_le_mul_of_nonneg_right hQle (Real.exp_pos _).le)
  have h2 := condPMF_sparse_set_tail hn1 hk α hα0 hkα H F hFYes hFNo hposH s
  linarith

/-- **Lemma `lem:guessed-edges`** (`k-round-lb-updated.tex:604`):
For any deterministic `k`-round matching algorithm `alg` and any `s ≥ 0`,
`Pr[IsMatching ω.graph (alg.eval ω.graph) ∧ |U_sparse| > 2 + s] ≤ exp(-(log 2) * s)`. -/
theorem lem_guessed_edges {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q) (s : ℝ) :
    pmfProb (layeredConfigDist (n := n) (k := k) hn α hα0 hkα)
      {ω | IsMatching ω.graph (alg.eval ω.graph) ∧
        2 + s < (((uncertOutputEdges alg ω.graph).filter fun e ↦ e.2 ∈ ω.sparseSet).card : ℝ)} ≤
      Real.exp (-Real.log 2 * s) := by
  classical
  set μ := layeredConfigDist (n := n) (k := k) hn α hα0 hkα
  refine pmfProb_le_of_cond_le μ (fun ω ↦ alg.roundHist k le_rfl ω.graph) _ fun τ hpos ↦ ?_
  obtain ⟨ω₀, hω₀⟩ := pmfProb_nonempty_of_pos hpos
  have hω₀' : alg.roundHist k le_rfl ω₀.graph = τ := hω₀
  set H := τ.flatten
  set M₀ := alg.eval ω₀.graph
  have hfibre : {ω : LayeredConfig n k | alg.roundHist k le_rfl ω.graph = τ} =
      transcriptEvent H := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_transcriptEvent_iff, H]
    rw [← hω₀']
    exact (alg.roundHist_eq_iff k le_rfl ω₀.graph ω.graph).1
  have hposH : 0 < pmfProb μ (transcriptEvent H) := hfibre ▸ hpos
  have hcond_eq : condPMF μ {ω | alg.roundHist k le_rfl ω.graph = τ} hpos =
      condPMF μ (transcriptEvent H) hposH := by congr 1
  rw [hcond_eq]
  -- If `M₀` has cardinality `> n`, no graph with `eval G = M₀` can satisfy `IsMatching G M₀`.
  by_cases hMcard : M₀.card ≤ n
  · set F : Finset (Fin n × Fin n) := M₀.filter fun e ↦ e ∉ histYesPairs H ∧ e ∉ histNoPairs H
    have hFYes : ∀ e ∈ F, e.1 ∉ histYesRows H e.2 := fun e he hrow ↦
      (Finset.mem_filter.mp he).2.1 ((mem_histYesRows_iff H e.2 e.1).mp hrow)
    have hFNo : ∀ e ∈ F, e.1 ∉ histNoRows H e.2 := fun e he hrow ↦
      (Finset.mem_filter.mp he).2.2 ((mem_histNoRows_iff H e.2 e.1).mp hrow)
    have hFle : (F.card : ℝ) / (n : ℝ) ≤ 1 := by
      have h1 : F.card ≤ n := (Finset.card_filter_le _ _).trans hMcard
      exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast h1)
    have hsub : {ω : LayeredConfig n k | IsMatching ω.graph (alg.eval ω.graph) ∧
          2 + s < (((uncertOutputEdges alg ω.graph).filter fun e ↦ e.2 ∈ ω.sparseSet).card : ℝ)} ∩
        transcriptEvent H ⊆
        {ω : LayeredConfig n k | 2 * (F.card : ℝ) / (n : ℝ) + s <
          ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} := by
      rintro ω ⟨⟨_, hgt⟩, hmemH⟩
      have hhist_eq : alg.roundHist k le_rfl ω.graph = τ := by
        have : ω ∈ {ω' : LayeredConfig n k | alg.roundHist k le_rfl ω'.graph = τ} :=
          hfibre.symm ▸ hmemH
        exact this
      have hM_eq : alg.eval ω.graph = M₀ :=
        (alg.roundHist_eq_iff k le_rfl ω₀.graph ω.graph).2.2 rfl (hhist_eq.trans hω₀'.symm)
      have hset_eq : ((uncertOutputEdges alg ω.graph).filter fun e ↦ e.2 ∈ ω.sparseSet) =
          F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true := by
        ext e
        simp only [uncertOutputEdges, F, Finset.mem_filter, hhist_eq, hM_eq, H]
        tauto
      rw [hset_eq] at hgt
      change 2 * (F.card : ℝ) / (n : ℝ) + s < _
      have : 2 * (F.card : ℝ) / (n : ℝ) ≤ 2 := by rw [mul_div_assoc]; linarith
      linarith
    have hprob_le : pmfProb (condPMF μ (transcriptEvent H) hposH)
        {ω | IsMatching ω.graph (alg.eval ω.graph) ∧
          2 + s < (((uncertOutputEdges alg ω.graph).filter fun e ↦ e.2 ∈ ω.sparseSet).card : ℝ)} ≤
        pmfProb (condPMF μ (transcriptEvent H) hposH)
          {ω | 2 * (F.card : ℝ) / (n : ℝ) + s <
            ((F.filter fun e ↦ e.2 ∈ ω.sparseSet ∧ ω.graph e = true).card : ℝ)} := by
      rw [pmfProb_condPMF, pmfProb_condPMF]
      exact div_le_div_of_nonneg_right (pmfProb_mono μ fun ω hω ↦ ⟨hsub hω, hω.2⟩) hposH.le
    exact hprob_le.trans (condPMF_sparse_set_tail hn hk α hα0 hkα H F hFYes hFNo hposH s)
  · -- Event is impossible on `transcriptEvent H` since any matching has `≤ n` edges.
    have hemp : {ω : LayeredConfig n k | IsMatching ω.graph (alg.eval ω.graph) ∧
        2 + s < (((uncertOutputEdges alg ω.graph).filter fun e ↦ e.2 ∈ ω.sparseSet).card : ℝ)} ∩
        transcriptEvent H = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨hM, _⟩ hmemH
      have hhist_eq : alg.roundHist k le_rfl ω.graph = τ := by
        have : ω ∈ {ω' : LayeredConfig n k | alg.roundHist k le_rfl ω'.graph = τ} :=
          hfibre.symm ▸ hmemH
        exact this
      have hM_eq : alg.eval ω.graph = M₀ :=
        (alg.roundHist_eq_iff k le_rfl ω₀.graph ω.graph).2.2 rfl (hhist_eq.trans hω₀'.symm)
      rw [hM_eq] at hM
      have hle : M₀.card ≤ n := by
        have himg : (M₀.image Prod.fst).card = M₀.card :=
          Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
            Prod.ext heq (hM.2.1 e₁.1 e₁.2 e₂.2 h₁ (heq ▸ h₂))
        rw [← himg]; exact (Finset.card_le_univ _).trans (by simp)
      exact hMcard hle
    rw [pmfProb_condPMF, hemp, pmfProb_empty, zero_div]
    exact (Real.exp_pos _).le


end Papers.arxiv_2610_18777
