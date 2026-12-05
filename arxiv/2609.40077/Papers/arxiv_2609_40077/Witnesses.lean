module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.Complexity
public import Papers.arxiv_2609_40077.PlaneStability
public import Papers.arxiv_2609_40077.Sharpness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity and Source Example Witnesses

Concrete witnesses (`n = 4, 8`) for `arXiv:2609.40077v1` under standard Lean axioms.

## Source correspondence

Covers `\label{def:affine}`, and `\label{thm:epoch}` (`shiftedPAForecast` through
`geoUpdate_and_minimax_eight_witness`).

## Formalization Notes: None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Shifted preferential attachment (`d + δ_t` with `δ_t > -1`) -/

private lemma shiftedPA_denom_pos {t : ℕ} (ht2 : 2 ≤ t) {δt : ℝ} (hδ : -1 < δt) :
    0 < 2 * ((t : ℝ) - 1) + (t : ℝ) * δt := by
  nlinarith [show (2 : ℝ) ≤ t by exact_mod_cast ht2]

/-- Shifted preferential attachment forecast (`d + δ_t` for `δ_t > -1`). -/
noncomputable def shiftedPAForecast (n : ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ t, 2 ≤ t → t < n → -1 < δ t) : AffineForecast n where
  a t := δ t / (2 * ((t : ℝ) - 1) + (t : ℝ) * δ t)
  β t := 1 / (2 * ((t : ℝ) - 1) + (t : ℝ) * δ t)
  β_nonneg t ht2 htn := div_nonneg zero_le_one (shiftedPA_denom_pos ht2 (hδ t ht2 htn)).le
  norm_eq t ht2 htn := by
    have hden := (shiftedPA_denom_pos ht2 (hδ t ht2 htn)).ne'; field_simp; ring
  prob_nonneg t d ht2 htn hd1 _ := by
    have hden := shiftedPA_denom_pos ht2 (hδ t ht2 htn)
    rw [one_div_mul_eq_div, ← add_div]
    exact div_nonneg (by linarith [hδ t ht2 htn, (Nat.one_le_cast (α := ℝ)).mpr hd1]) hden.le
  prob_le_one t d ht2 htn _ hdt := by
    have hden := shiftedPA_denom_pos ht2 (hδ t ht2 htn)
    have hdt' : (d : ℝ) + 1 ≤ t := by exact_mod_cast hdt
    have ht : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    rw [one_div_mul_eq_div, ← add_div, div_le_one hden]
    nlinarith [mul_nonneg (show 0 ≤ (t : ℝ) - 1 by linarith)
      (show 0 ≤ 1 + δ t by linarith [hδ t ht2 htn])]

/-- Intercept formula for `shiftedPAForecast`. -/
@[simp] theorem shiftedPAForecast_a (n : ℕ) (δ : ℕ → ℝ) (hδ : ∀ t, 2 ≤ t → t < n → -1 < δ t)
    (t : ℕ) : (shiftedPAForecast n δ hδ).a t = δ t / (2 * ((t : ℝ) - 1) + (t : ℝ) * δ t) := by
  unfold shiftedPAForecast; rfl
/-- Degree-slope formula for `shiftedPAForecast`. -/
@[simp] theorem shiftedPAForecast_β (n : ℕ) (δ : ℕ → ℝ) (hδ : ∀ t, 2 ≤ t → t < n → -1 < δ t)
    (t : ℕ) : (shiftedPAForecast n δ hδ).β t = 1 / (2 * ((t : ℝ) - 1) + (t : ℝ) * δ t) := by
  unfold shiftedPAForecast; rfl
/-- Attachment kernel formula for `shiftedPAForecast`. -/
theorem shiftedPAForecast_kernel (n : ℕ) (δ : ℕ → ℝ) (hδ : ∀ t, 2 ≤ t → t < n → -1 < δ t)
    (t d : ℕ) : (shiftedPAForecast n δ hδ).kernel t d =
      (δ t + (d : ℝ)) / (2 * ((t : ℝ) - 1) + (t : ℝ) * δ t) := by
  rw [AffineForecast.kernel_def, shiftedPAForecast_a, shiftedPAForecast_β]; ring

/-- Non-uniform shifted preferential attachment witness on `n = 8` with shift `δ = -1 / 2`. -/
noncomputable def shiftedPANegHalf8 : AffineForecast 8 :=
  shiftedPAForecast 8 (fun _ ↦ (-1 : ℝ) / 2) (fun _ _ _ ↦ by norm_num)

/-- Under `shiftedPANegHalf8`, `a_3 = -1 / 5 < 0`, `β_3 = 2 / 5 > 0`, and kernel increases. -/
theorem shiftedPANegHalf8_nonuniform :
    shiftedPANegHalf8.a 3 = -1 / 5 ∧ shiftedPANegHalf8.a 3 < 0 ∧
      shiftedPANegHalf8.β 3 = 2 / 5 ∧ 0 < shiftedPANegHalf8.β 3 ∧
      shiftedPANegHalf8.kernel 3 1 < shiftedPANegHalf8.kernel 3 2 := by
  unfold shiftedPANegHalf8
  simp only [shiftedPAForecast_a, shiftedPAForecast_β, shiftedPAForecast_kernel]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Every deterministic affine forecast incurs zero online regret under its own `GrowthLaw`. -/
theorem onlineRegret_self (n : ℕ) (Q : AffineForecast n) :
    onlineRegret n Q.toGrowthLaw Q = 0 := by
  rw [onlineRegret_def]
  by_cases hn2 : 2 ≤ n
  · rw [optOn_toGrowthLaw_eq_bellmanInitValue Q hn2,
      expectedMatchingCard_thresholdPolicy_eq_bellmanInitValue Q hn2, sub_self]
  · have hnlt := lt_of_not_ge hn2; rw [optOn_eq_optInitValue', optInitValue_of_lt _ hnlt,
      expectedMatchingCard_of_lt _ _ hnlt, sub_self]

private lemma one_le_optOn {n : ℕ} (hn2 : 2 ≤ n) (P : GrowthLaw) : 1 ≤ optOn P n := by
  rw [optOn_eq_optInitValue hn2, optInitValue_def P hn2]
  exact le_trans (by linarith [optContValue_nonneg P n le_rfl initHistory ∅]) (le_max_left _ _)

/-- Positive oracle optimum and zero matched-model regret under `shiftedPANegHalf8`. -/
theorem shiftedPANegHalf8_witness :
    0 < optOn shiftedPANegHalf8.toGrowthLaw 8 ∧
      cumTVError 8 shiftedPANegHalf8.toGrowthLaw shiftedPANegHalf8.toGrowthLaw = 0 ∧
      onlineRegret 8 shiftedPANegHalf8.toGrowthLaw shiftedPANegHalf8 = 0 :=
  ⟨lt_of_lt_of_le zero_lt_one (one_le_optOn (by decide) _),
    cumTVError_self 8 _, onlineRegret_self 8 shiftedPANegHalf8⟩

/-! ### 2. Canonical graph, matching, and randomized policy witnesses at `n = 4` -/

/-- Concrete four-vertex path history `1 - 0 - 2 - 3` (`deg = (2, 1, 2, 1)`, `leafCount = 2`). -/
def witnessHistory4 : TreeHistory 4 := extendHistory (extendHistory initHistory 0) 2

/-- Deterministic greedy online matching policy corresponding to `greedyPolicy`. -/
def greedyDetPolicy : DetOnlinePolicy where seedDec := true; acceptDec _ _ _ _ := true

/-- Seed decision of `greedyDetPolicy`. -/
@[simp] theorem greedyDetPolicy_seedDec : greedyDetPolicy.seedDec = true := by
  unfold greedyDetPolicy; rfl
/-- Acceptance decision of `greedyDetPolicy`. -/
@[simp] theorem greedyDetPolicy_acceptDec (t : ℕ) (h : TreeHistory t) (U : Finset (Fin t))
    (v : Fin t) : greedyDetPolicy.acceptDec t h U v = true := by unfold greedyDetPolicy; rfl
/-- Behavioral probabilities of `greedyDetPolicy.toOnlinePolicy` match `greedyPolicy`. -/
theorem greedyDetPolicy_toOnlinePolicy_eq (t : ℕ) (h : TreeHistory t) (U : Finset (Fin t))
    (v : Fin t) : greedyDetPolicy.toOnlinePolicy.seedProb = greedyPolicy.seedProb ∧
      greedyDetPolicy.toOnlinePolicy.acceptProb t h U v = greedyPolicy.acceptProb t h U v := by
  simp [DetOnlinePolicy.toOnlinePolicy_seedProb, DetOnlinePolicy.toOnlinePolicy_acceptProb]

private lemma matchCard_greedyDetPolicy_witnessHistory4 :
    matchCard greedyDetPolicy witnessHistory4 = 2 := by
  let h3 : TreeHistory 3 := extendHistory initHistory 0
  have hu3 : unmatchedVerts greedyDetPolicy h3 = rejectUnmatched (∅ : Finset (Fin 2)) := by
    dsimp [h3]; rw [unmatchedVerts_extendHistory greedyDetPolicy (by decide : 2 ≤ 2)]; simp
  have hm3 : matchCard greedyDetPolicy h3 = 1 := by
    dsimp [h3]; rw [matchCard_extendHistory greedyDetPolicy (by decide : 2 ≤ 2)]; simp
  change matchCard greedyDetPolicy (extendHistory h3 2) = 2
  rw [matchCard_extendHistory greedyDetPolicy (by decide : 2 ≤ 3), hm3]
  simp [show (2 : Fin 3) ∈ unmatchedVerts greedyDetPolicy h3 by
    rw [hu3, rejectUnmatched_def]; simp]

/-- Joint tree, leaf, degree, and matching witness on `witnessHistory4` with `greedyDetPolicy`. -/
theorem witnessHistory4_tree_and_matching :
    (treeGraph witnessHistory4).IsTree ∧
      (∀ v : Fin 4, (treeGraph witnessHistory4).degree v = deg witnessHistory4 v) ∧
      leafCount witnessHistory4 = 2 ∧
      (Finset.univ.filter (fun v : Fin 4 ↦ (treeGraph witnessHistory4).degree v = 1)).card = 2 ∧
      (matchingSubgraph greedyDetPolicy witnessHistory4).IsMatching ∧
      (matchingSubgraph greedyDetPolicy witnessHistory4).edgeSet.ncard = 2 ∧
      (matchingSubgraph greedyDetPolicy witnessHistory4).spanningCoe.edgeFinset.card = 2 ∧
      matchCard greedyDetPolicy witnessHistory4 = 2 ∧
      matchCard greedyDetPolicy witnessHistory4 ≤ 4 / 2 := by
  let h3 : TreeHistory 3 := extendHistory initHistory 0
  have hl3 : leafCount h3 = 2 := by
    have h := leafCount_extendHistory_add (by decide : 2 ≤ 2) initHistory 0
    rw [deg_initHistory 0, leafCount_init] at h; simpa [h3] using h
  have hleaf : leafCount witnessHistory4 = 2 := by
    have h4 := leafCount_extendHistory_add (by decide : 2 ≤ 3) h3 2
    rw [show deg h3 2 = deg (extendHistory initHistory 0) (Fin.last 2) from rfl,
      deg_extendHistory_last (by decide : 2 ≤ 2) initHistory 0, hl3] at h4
    unfold witnessHistory4; simpa [h3] using h4
  have hm2 := matchCard_greedyDetPolicy_witnessHistory4
  have hedge : (matchingSubgraph greedyDetPolicy witnessHistory4).edgeSet.ncard = 2 :=
    (ncard_edgeSet_matchingSubgraph greedyDetPolicy (by decide) witnessHistory4).trans hm2
  have hfin :
      (matchingSubgraph greedyDetPolicy witnessHistory4).spanningCoe.edgeFinset.card = 2 :=
    (card_edgeFinset_spanningCoe_matchingSubgraph greedyDetPolicy
      (by decide) witnessHistory4).trans hm2
  exact ⟨isTree_treeGraph (by decide) witnessHistory4,
    fun v ↦ treeGraph_degree_eq_deg (by decide) witnessHistory4 v, hleaf,
    (card_filter_treeGraph_degree_eq_one (by decide) witnessHistory4).trans hleaf,
    matchingSubgraph_isMatching greedyDetPolicy (by decide) witnessHistory4, hedge, hfin, hm2,
    matchCard_le_div_two greedyDetPolicy (by decide) witnessHistory4⟩

/-- Joint sharpness and unit-cube `coinMeasure 4` witness at `ε = 1 / 12` on four-vertex trees. -/
theorem sharpPlusLaw_rand_witness :
    let P := sharpPlusLaw (1 / 12) (by norm_num) (by norm_num)
    randExpectedMatchingCard P (coinMeasure 4)
        ((thresholdPolicy uniformForecast4).toRandPolicy 4) 4 = 5 / 4 ∧
      optOn P 4 = 17 / 12 ∧ 0 < optOn P 4 ∧
      cumTVError 4 P uniformForecast4.toGrowthLaw = 1 / 12 ∧
      0 < cumTVError 4 P uniformForecast4.toGrowthLaw ∧
      onlineRegret 4 P uniformForecast4 = 1 / 6 ∧ 0 < onlineRegret 4 P uniformForecast4 := by
  dsimp only
  refine ⟨?_, optOn_sharpPlusLaw_one_twelfth, by linarith [optOn_sharpPlusLaw_one_twelfth],
    cumTVError_sharpPlusLaw_one_twelfth, by linarith [cumTVError_sharpPlusLaw_one_twelfth],
    onlineRegret_sharpPlusLaw_one_twelfth, by linarith [onlineRegret_sharpPlusLaw_one_twelfth]⟩
  rw [randExpectedMatchingCard_toRandPolicy, expectedMatchingCard_sharpPlusLaw_one_twelfth]

/-- Zero-regret witness for the matched mixture model `mixtureForecast 4 (1 / 2)`. -/
theorem mixtureForecast_four_zero_regret :
    let Q := mixtureForecast 4 (1 / 2) (by norm_num) (by norm_num)
    0 < optOn Q.toGrowthLaw 4 ∧
      cumTVError 4 Q.toGrowthLaw Q.toGrowthLaw = 0 ∧ onlineRegret 4 Q.toGrowthLaw Q = 0 :=
  ⟨lt_of_lt_of_le zero_lt_one (one_le_optOn (by decide) _),
    cumTVError_self 4 _, onlineRegret_self 4 _⟩

/-! ### 3. Plane-oriented tree witness at `n = 4` -/

/-- Concrete four-vertex plane tree history (`planeWeight = (3, 1, 2, 1)`, sum `7`). -/
def witnessPlaneHistory4 : PlaneTreeHistory 4 :=
  extendPlaneHistory (extendPlaneHistory (extendPlaneHistory initPlaneHistory 0) 0) 2

/-- Deterministic greedy online matching policy in the rooted plane-oriented convention. -/
def planeGreedyDetPolicy : PlaneDetOnlinePolicy where acceptDec _ _ _ _ := true

/-- Acceptance decision of `planeGreedyDetPolicy`. -/
@[simp] theorem planeGreedyDetPolicy_acceptDec (t : ℕ) (h : PlaneTreeHistory t)
    (U : Finset (Fin t)) (v : Fin t) : planeGreedyDetPolicy.acceptDec t h U v = true := by
  unfold planeGreedyDetPolicy; rfl

private lemma planeWeight_h2 : planeWeight (extendPlaneHistory initPlaneHistory 0) 0 = 2 ∧
    planeWeight (extendPlaneHistory initPlaneHistory 0) 1 = 1 :=
  ⟨by change planeWeight (extendPlaneHistory initPlaneHistory 0) (0 : Fin 1).castSucc = 2
      rw [planeWeight_extendPlaneHistory_castSucc (by decide : 1 ≤ 1),
        planeWeight_initPlaneHistory]; simp,
   by change planeWeight (extendPlaneHistory initPlaneHistory 0) (Fin.last 1) = 1
      rw [planeWeight_extendPlaneHistory_last (by decide : 1 ≤ 1)]⟩

private lemma planeMatchCard_witnessPlaneHistory4 :
    planeMatchCard planeGreedyDetPolicy witnessPlaneHistory4 = 2 := by
  let h2 := extendPlaneHistory initPlaneHistory 0; let h3 := extendPlaneHistory h2 0
  have hu2 : planeUnmatchedVerts planeGreedyDetPolicy h2 = ∅ := by
    rw [planeUnmatchedVerts_extendPlaneHistory _ (by decide : 1 ≤ 1), planeUnmatchedVerts_one]
    simp [acceptUnmatched_def]
  have hm2 : planeMatchCard planeGreedyDetPolicy h2 = 1 := by
    rw [planeMatchCard_extendPlaneHistory _ (by decide : 1 ≤ 1), planeUnmatchedVerts_one,
      planeMatchCard_one]; simp
  have hu3 : planeUnmatchedVerts planeGreedyDetPolicy h3 = rejectUnmatched (∅ : Finset _) := by
    rw [planeUnmatchedVerts_extendPlaneHistory _ (by decide : 1 ≤ 2), hu2]; simp
  have hm3 : planeMatchCard planeGreedyDetPolicy h3 = 1 := by
    rw [planeMatchCard_extendPlaneHistory _ (by decide : 1 ≤ 2), hu2, hm2]; simp
  change planeMatchCard planeGreedyDetPolicy (extendPlaneHistory h3 2) = 2
  rw [planeMatchCard_extendPlaneHistory _ (by decide : 1 ≤ 3), hm3]
  simp [show (2 : Fin 3) ∈ planeUnmatchedVerts planeGreedyDetPolicy h3 by
    rw [hu3, rejectUnmatched_def]; simp]

/-- Joint plane-tree, plane-weight sum, degree, and matching witness on `witnessPlaneHistory4`. -/
theorem witnessPlaneHistory4_tree_and_matching :
    (planeTreeGraph witnessPlaneHistory4).IsTree ∧
      (∀ v : Fin 4, (planeTreeGraph witnessPlaneHistory4).degree v =
        childCount witnessPlaneHistory4 v + if v = 0 then 0 else 1) ∧
      planeWeight witnessPlaneHistory4 0 = 3 ∧ planeWeight witnessPlaneHistory4 2 = 2 ∧
      ∑ v : Fin 4, planeWeight witnessPlaneHistory4 v = 7 ∧
      (planeMatchingSubgraph planeGreedyDetPolicy witnessPlaneHistory4).IsMatching ∧
      (planeMatchingSubgraph planeGreedyDetPolicy witnessPlaneHistory4).edgeSet.ncard = 2 ∧
      planeMatchCard planeGreedyDetPolicy witnessPlaneHistory4 = 2 := by
  let h2 := extendPlaneHistory initPlaneHistory 0; let h3 := extendPlaneHistory h2 0
  have hw0 : planeWeight witnessPlaneHistory4 0 = 3 := by
    change planeWeight (extendPlaneHistory h3 2) (0 : Fin 3).castSucc = 3
    rw [planeWeight_extendPlaneHistory_castSucc (by decide : 1 ≤ 3)]
    change planeWeight (extendPlaneHistory h2 0) (0 : Fin 2).castSucc + _ = 3
    rw [planeWeight_extendPlaneHistory_castSucc (by decide : 1 ≤ 2), planeWeight_h2.1]; simp
  have hw2 : planeWeight witnessPlaneHistory4 2 = 2 := by
    change planeWeight (extendPlaneHistory h3 2) (2 : Fin 3).castSucc = 2
    rw [planeWeight_extendPlaneHistory_castSucc (by decide : 1 ≤ 3)]
    change planeWeight (extendPlaneHistory h2 0) (Fin.last 2) + _ = 2
    rw [planeWeight_extendPlaneHistory_last (by decide : 1 ≤ 2)]; simp
  have hedge :
      (planeMatchingSubgraph planeGreedyDetPolicy witnessPlaneHistory4).edgeSet.ncard = 2 :=
    (ncard_edgeSet_planeMatchingSubgraph planeGreedyDetPolicy (by decide)
      witnessPlaneHistory4).trans planeMatchCard_witnessPlaneHistory4
  exact ⟨isTree_planeTreeGraph (by decide) witnessPlaneHistory4,
    fun v ↦ planeTreeGraph_degree_eq witnessPlaneHistory4 v, hw0, hw2,
    by simpa using sum_planeWeight (by decide : 1 ≤ 4) witnessPlaneHistory4,
    planeMatchingSubgraph_isMatching planeGreedyDetPolicy (by decide) witnessPlaneHistory4,
    hedge, planeMatchCard_witnessPlaneHistory4⟩

/-- Pure preferential attachment forecast (`q_t(w) = w / (2t - 1)`) in the plane convention. -/
noncomputable def planePAForecast (n : ℕ) : PlaneAffineForecast n where
  a _ := 0
  β t := 1 / (2 * (t : ℝ) - 1)
  β_nonneg t ht1 _ := div_nonneg zero_le_one (by linarith [Nat.one_le_cast (α := ℝ).mpr ht1])
  norm_eq t ht1 _ := by
    have ht := Nat.one_le_cast (α := ℝ).mpr ht1
    rw [mul_zero, zero_add, mul_one_div_cancel (by linarith)]
  prob_nonneg t w ht1 _ _ _ := by
    rw [zero_add, one_div_mul_eq_div]
    exact div_nonneg (Nat.cast_nonneg w) (by linarith [Nat.one_le_cast (α := ℝ).mpr ht1])
  prob_le_one t w ht1 _ _ hwt := by
    have ht := Nat.one_le_cast (α := ℝ).mpr ht1; have hw : (w : ℝ) ≤ t := by exact_mod_cast hwt
    rw [zero_add, one_div_mul_eq_div, div_le_one (by linarith)]; linarith

/-- Intercept formula for `planePAForecast`. -/
@[simp] theorem planePAForecast_a (n t : ℕ) : (planePAForecast n).a t = 0 := by
  unfold planePAForecast; rfl
/-- Weight-slope formula for `planePAForecast`. -/
@[simp] theorem planePAForecast_β (n t : ℕ) :
    (planePAForecast n).β t = 1 / (2 * (t : ℝ) - 1) := by unfold planePAForecast; rfl
/-- Kernel formula for `planePAForecast`. -/
theorem planePAForecast_kernel (n t w : ℕ) :
    (planePAForecast n).kernel t w = (w : ℝ) / (2 * (t : ℝ) - 1) := by
  rw [PlaneAffineForecast.kernel_def, planePAForecast_a, planePAForecast_β]; ring

/-- Uniform plane-oriented attachment forecast (`a_t = 1 / t`, `β_t = 0`). -/
noncomputable def planeUniformWitness (n : ℕ) : PlaneAffineForecast n where
  a t := 1 / (t : ℝ)
  β _ := 0
  β_nonneg _ _ _ := le_rfl
  norm_eq t ht1 _ := by
    rw [mul_one_div_cancel (by exact_mod_cast (by omega : t ≠ 0)), mul_zero, add_zero]
  prob_nonneg _ _ _ _ _ _ := by positivity
  prob_le_one t _ ht1 _ _ _ := by
    rw [zero_mul, add_zero]; exact div_le_one_of_le₀ (Nat.one_le_cast.mpr ht1) (by positivity)

/-- Intercept formula for `planeUniformWitness`. -/
@[simp] theorem planeUniformWitness_a (n t : ℕ) :
    (planeUniformWitness n).a t = 1 / (t : ℝ) := by unfold planeUniformWitness; rfl
/-- Weight-slope formula for `planeUniformWitness`. -/
@[simp] theorem planeUniformWitness_β (n t : ℕ) : (planeUniformWitness n).β t = 0 := by
  unfold planeUniformWitness; rfl
/-- Kernel formula for `planeUniformWitness`. -/
theorem planeUniformWitness_kernel (n t w : ℕ) :
    (planeUniformWitness n).kernel t w = 1 / (t : ℝ) := by
  rw [PlaneAffineForecast.kernel_def, planeUniformWitness_a, planeUniformWitness_β]; ring

/-- Every `PlaneAffineForecast` incurs zero regret under its own `PlaneGrowthLaw`. -/
theorem planeOnlineRegret_self (n : ℕ) (Q : PlaneAffineForecast n) :
    planeOnlineRegret n Q.toPlaneGrowthLaw Q = 0 := by
  rw [planeOnlineRegret_def, planeOptOn_toPlaneGrowthLaw_eq_planeBellmanInitValue,
    planeExpectedMatchingCard_planeThresholdPolicy_eq_planeBellmanInitValue, sub_self]

/-- Joint plane-oriented stability witness at `n = 4` (`0 < planeCumTVError`,
`2 * planeCumTVError` regret bounds for `planeUniformWitness 4` and `planeUniformForecast 4`). -/
theorem planeStability_four_witness :
    let P := (planePAForecast 4).toPlaneGrowthLaw
    let Qu := planeUniformWitness 4
    let Qp := planeUniformForecast 4
    0 < planeCumTVError 4 P Qu.toPlaneGrowthLaw ∧
      planeOnlineRegret 4 P Qu ≤ 2 * planeCumTVError 4 P Qu.toPlaneGrowthLaw ∧
      planeOnlineRegret 4 P Qp ≤ 2 * planeCumTVError 4 P Qp.toPlaneGrowthLaw ∧
      planeOnlineRegret 4 Qp.toPlaneGrowthLaw Qp = 0 := by
  let P := (planePAForecast 4).toPlaneGrowthLaw; let Qu := (planeUniformWitness 4).toPlaneGrowthLaw
  let h2 : PlaneTreeHistory 2 := extendPlaneHistory initPlaneHistory 0
  have hp1 := PlaneAffineForecast.toPlaneGrowthLaw_parentProb (planePAForecast 4)
    (by decide : 1 ≤ 2) (by decide : 2 < 4) h2
  have hp2 := PlaneAffineForecast.toPlaneGrowthLaw_parentProb (planeUniformWitness 4)
    (by decide : 1 ≤ 2) (by decide : 2 < 4) h2
  have htv2 : ProbabilityTheory.finTvDist (P.parentProb 2 h2) (Qu.parentProb 2 h2) = 1 / 6 := by
    rw [ProbabilityTheory.finTvDist_apply, Fin.sum_univ_two]; dsimp only [P, Qu]
    rw [hp1 0, hp1 1, hp2 0, hp2 1]; dsimp only [h2]
    rw [planeWeight_h2.1, planeWeight_h2.2, planePAForecast_kernel, planePAForecast_kernel,
      planeUniformWitness_kernel, planeUniformWitness_kernel]; norm_num
  have hhist2 : P.histProb h2 = 1 := by
    rw [PlaneGrowthLaw.histProb_extendPlaneHistory (by decide : 1 ≤ 1),
      PlaneGrowthLaw.histProb_init, PlaneAffineForecast.toPlaneGrowthLaw_parentProb
        (planePAForecast 4) le_rfl (by decide : 1 < 4),
      planeWeight_initPlaneHistory, planePAForecast_kernel]; norm_num
  have hcum : (1 / 6 : ℝ) ≤ planeCumTVError 4 P Qu := by
    rw [planeCumTVError_def]
    refine le_trans ?_ (Finset.single_le_sum (f := fun t ↦ P.expect (fun h ↦
        ProbabilityTheory.finTvDist (P.parentProb t h) (Qu.parentProb t h)))
      (fun t _ ↦ P.expect_nonneg fun _ ↦ ProbabilityTheory.finTvDist_nonneg _ _)
      (Finset.mem_Ico.mpr ⟨(by decide : 1 ≤ 2), (by decide : 2 < 4)⟩))
    rw [PlaneGrowthLaw.expect_def]
    have hs := Finset.single_le_sum (f := fun h : PlaneTreeHistory 2 ↦ P.histProb h *
        ProbabilityTheory.finTvDist (P.parentProb 2 h) (Qu.parentProb 2 h))
      (fun h _ ↦ mul_nonneg (P.histProb_nonneg h) (ProbabilityTheory.finTvDist_nonneg _ _))
      (Finset.mem_univ h2)
    rwa [hhist2, htv2, one_mul] at hs
  exact ⟨by linarith, planeOnlineRegret_le_two_mul_planeCumTVError P _,
    planeOnlineRegret_le_two_mul_planeCumTVError P (planeUniformForecast 4),
    planeOnlineRegret_self 4 (planeUniformForecast 4)⟩

/-! ### 4. Rational DP, bisection, pilot-commit, and geometric-epoch witnesses (`n = 8`) -/

private lemma clog_two_eight : Nat.clog 2 8 = 3 :=
  le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide))
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide : 2 ^ 2 < 8))
private lemma bisectSteps_one_eighth : bisectSteps (1 / 8) = 3 := by
  rw [bisectSteps_def, ite_eq_right_iff.mpr (by norm_num),
    show ⌈(1 / (1 / 8 : ℚ) : ℚ)⌉₊ = 8 by norm_num, clog_two_eight]
private lemma estErrorBound_four_one_eighth : estErrorBound 4 (1 / 8) = 1 := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [estErrorBound_def]; exact min_eq_left (by norm_num; nlinarith)

/-- Exact rational DP, cast consistency, streaming equivalence, ops (`216`), and storage (`≤ 24`)
for `mixtureForecastRat 8 (1 / 2)` at `n = 8`. -/
theorem bellmanTwoRowDP_eight_witness :
    let Qr := mixtureForecastRat 8 (1 / 2)
    let Q := mixtureForecast 8 (1 / 2) (by norm_num) (by norm_num)
    let res := bellmanTwoRowDP Qr
    let seedDec := decide (2 * res.curRow.getD 0 0 ≤ 1)
    let τ := fun s ↦ res.thresholds.getD (s - 2) 0
    Qr.CastsTo Q ∧ ((res.curRow.getD 0 0 : ℝ) = bellmanB Q 2 1 ∧ (res.cVal : ℝ) = bellmanC Q 2 ∧
      (res.cVal : ℝ) + max 1 (2 * (res.curRow.getD 0 0 : ℝ)) = bellmanInitValue Q) ∧
      (∀ {s : ℕ}, 2 ≤ s → s < 8 →
        ∃ hlt : s - 2 < res.thresholds.length, res.thresholds[s - 2]'hlt = acceptThreshold Q s) ∧
      ((thresholdDetPolicy seedDec τ).toOnlinePolicy.seedProb = (thresholdPolicy Q).seedProb ∧
        ∀ {s : ℕ}, 2 ≤ s → s < 8 → ∀ (h : TreeHistory s) (U : Finset (Fin s)) (v : Fin s),
          (thresholdDetPolicy seedDec τ).toOnlinePolicy.acceptProb s h U v =
            (thresholdPolicy Q).acceptProb s h U v) ∧
      res.ops = 216 ∧ 0 < res.ops ∧
      dpResultStorage res ≤ bellmanDPStorage 8 ∧ bellmanDPStorage 8 ≤ 24 := by
  let Qr := mixtureForecastRat 8 (1 / 2)
  let Q := mixtureForecast 8 (1 / 2) (by norm_num) (by norm_num)
  have hCast : Qr.CastsTo Q := by
    have h0 := mixtureForecastRat_castsTo 8 (1 / 2) (by norm_num) (by norm_num)
    rw [AffineForecastRat.castsTo_def] at h0 ⊢
    refine ⟨fun t ht2 ht8 ↦ ?_, fun t ht2 ht8 ↦ ?_⟩
    · rw [h0.1 t ht2 ht8, mixtureForecast_a, mixtureForecast_a]; norm_num
    · rw [h0.2 t ht2 ht8, mixtureForecast_β, mixtureForecast_β]; norm_num
  have hstr := bellmanTwoRowDP_streaming_equiv (by decide : 2 ≤ 8) hCast
  have hops : (bellmanTwoRowDP Qr).ops = 216 := by
    rw [bellmanTwoRowDP_ops, bellmanTwoRowDPOps_def]; decide
  exact ⟨hCast, bellmanTwoRowDP_init_correct (by decide : 2 ≤ 8) hCast,
    fun hs2 hs8 ↦ bellmanTwoRowDP_threshold_eq hCast hs2 hs8, ⟨hstr.1, hstr.2.1⟩, hops,
    by rw [hops]; decide, (bellmanTwoRowDP_storage_bounds Qr).2.2.2,
    by simpa using bellmanDPStorage_le 8⟩

/-- Witness for `bisectLeafEstimator 4 2 (1 / 8)`, `bisectOps 4 (1 / 8)`, and `estErrorBound`. -/
theorem bisectLeafEstimator_four_witness :
    let L : ℚ := (leafCount witnessHistory4 : ℚ)
    0 ≤ bisectLeafEstimator 4 L (1 / 8) ∧ bisectLeafEstimator 4 L (1 / 8) ≤ 1 ∧
      |(bisectLeafEstimator 4 L (1 / 8) : ℝ) - clippedLeafEstimator 4 (L : ℝ)| ≤ 1 / 8 ∧
      bisectOps 4 (1 / 8) = 69 ∧ 0 < bisectOps 4 (1 / 8) ∧
      estErrorBound 4 (1 / 8) = 1 ∧ 0 < estErrorBound 4 (1 / 8) := by
  have hops : bisectOps 4 (1 / 8) = 69 := by
    rw [bisectOps_def, bisectSteps_one_eighth, leafMeanOps_eq]
  have habs := abs_bisectLeafEstimator_sub_clippedLeafEstimator_le le_rfl
    (leafCount witnessHistory4 : ℚ) (η := 1 / 8) (by norm_num)
  exact ⟨bisectLeafEstimator_nonneg 4 _ _, bisectLeafEstimator_le_one 4 _ _, by simpa using habs,
    hops, by rw [hops]; decide, estErrorBound_four_one_eighth,
    by rw [estErrorBound_four_one_eighth]; norm_num⟩

/-- Exact balanced pilot horizon evaluation `pilotSize 8 = 4`. -/
theorem pilotSize_eight : pilotSize 8 = 4 := by
  have hrc := rpow_one_div_three_sq_and_cube 8
  set r : ℝ := ((8 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hdiff : (r - 2) * (r ^ 2 + 2 * r + 4) = 0 := by
    linarith [show r ^ 3 = 8 by simpa [r] using hrc.2,
      show (r - 2) * (r ^ 2 + 2 * r + 4) = r ^ 3 - 8 by ring]
  have hr2 : r = 2 := by rcases mul_eq_zero.mp hdiff with h | h <;> nlinarith
  rw [pilotSize_eq_max (by decide : 4 ≤ 8), ← hrc.1, hr2]; norm_num

/-- Pilot-and-commit witness at `n = 8` (`pilotSize 8 = 4`, tolerance `1 / 8`). -/
theorem pilotCommit_eight_witness (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    pilotCommitRegretBound 8 (pilotSize 8) (1 / 8) = 6 ∧
      0 < pilotCommitRegretBound 8 (pilotSize 8) (1 / 8) ∧
      pilotCommitTotalOps 8 (pilotSize 8) (1 / 8) = 305 ∧
      0 < pilotCommitTotalOps 8 (pilotSize 8) (1 / 8) ∧ pilotCommitStorage 8 ≤ 40 ∧
      optOn (mixtureLaw θ hθ0 hθ1) 8 - expectedMatchingCard (mixtureLaw θ hθ0 hθ1)
        (bisectPilotCommitPolicy 8 (pilotSize 8) (1 / 8)) 8 ≤
          pilotCommitRegretBound 8 (pilotSize 8) (1 / 8) ∧
      worstCaseMixtureRegret 8 (bisectPilotCommitPolicy 8 (pilotSize 8) (1 / (8 : ℚ))) ≤
        19 * (8 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hregb : pilotCommitRegretBound 8 (pilotSize 8) (1 / 8) = 6 := by
    rw [pilotSize_eight, pilotCommitRegretBound_def, estErrorBound_four_one_eighth]; norm_num
  have hops : pilotCommitTotalOps 8 (pilotSize 8) (1 / 8) = 305 := by
    rw [pilotSize_eight, pilotCommitTotalOps_def, bisectOps_def, bisectSteps_one_eighth,
      leafMeanOps_eq, bellmanTwoRowDPOps_def, arrivalOps_def]; decide
  have hsingle := optOn_sub_expectedMatchingCard_bisectPilotCommitPolicy_le
    (by rw [pilotSize_eight]) (pilotSize_le 8) θ hθ0 hθ1 (by norm_num : (0 : ℚ) < 1 / 8)
  rw [show ((1 / 8 : ℚ) : ℝ) = 1 / 8 by norm_num, ← estErrorBound_def,
    ← pilotCommitRegretBound_def] at hsingle
  exact ⟨hregb, by linarith, hops, by rw [hops]; decide, by simpa using pilotCommitStorage_le 8,
    hsingle, worstCaseMixtureRegret_bisectPilotCommitPolicy_pilotSize_le (by decide : 4 ≤ 8)⟩

/-- Geometric-epoch learning and minimax oracle regret witness at `n = 8` (`4 ≤ 8`). -/
theorem geoUpdate_and_minimax_eight_witness (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    3 ≤ geoRegretBound 8 ∧ 0 < geoRegretBound 8 ∧
      geoUpdateTotalOps 8 = 317 ∧ 0 < geoUpdateTotalOps 8 ∧ geoUpdateStorage 8 ≤ 40 ∧
      optOn (mixtureLaw θ hθ0 hθ1) 8 -
          expectedMatchingCard (mixtureLaw θ hθ0 hθ1) (bisectGeoUpdatePolicy 8) 8 ≤
        geoRegretBound 8 ∧
      worstCaseMixtureRegret 8 (bisectGeoUpdatePolicy 8) ≤ geoRegretBound 8 ∧
      0 ≤ minimaxOracleRegret 8 ∧ minimaxOracleRegret 8 ≤ geoRegretBound 8 ∧
      minimaxOracleRegret 8 ≤ 547 * Real.sqrt (8 : ℝ) * (Real.log (8 : ℝ)) ^ 2 := by
  have hgeo3 : 3 ≤ geoRegretBound 8 := by
    rw [geoRegretBound_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun t ht ↦ ?_)
    have ht4 : 4 ≤ t := (Finset.mem_Ico.mp ht).1
    have h1 := epochErrorBound_nonneg (four_le_lastEpoch ht4) 8
    have h2 := sensitivityFactor_nonneg (by omega : 2 ≤ t + 1) (n := 8)
    have h3 : 0 ≤ 4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ) :=
      add_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (harmonic_real_nonneg _))
    positivity
  have hops : geoUpdateTotalOps 8 = 317 := by
    rw [geoUpdateTotalOps_def, epochEstOps_def, epochList_def, clog_two_eight]
    simp only [Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, zero_add, Nat.reducePow, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    rw [bisectOps_def, show (1 / ((8 : ℕ) : ℚ)) = 1 / 8 by norm_num, bisectSteps_one_eighth,
      leafMeanOps_eq, bellmanTwoRowDPOps_def, arrivalOps_def]; decide
  have hn4 : 4 ≤ 8 := by decide
  exact ⟨hgeo3, by linarith, hops, by rw [hops]; decide, by simpa using geoUpdateStorage_le 8,
    optOn_sub_expectedMatchingCard_bisectGeoUpdatePolicy_le hn4 θ hθ0 hθ1,
    worstCaseMixtureRegret_bisectGeoUpdatePolicy_le hn4, minimaxOracleRegret_nonneg 8,
    minimaxOracleRegret_le_geoRegretBound hn4, minimaxOracleRegret_le_mul_sqrt_mul_sq_log hn4⟩

end Papers.arxiv_2609_40077

end
