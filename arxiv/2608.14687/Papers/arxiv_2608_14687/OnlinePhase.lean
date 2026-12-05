module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Pawel Pralat,
   "Triangle-Saturated Graphs in the Semi-Random Graph Process", arXiv:2608.14687,
   https://arxiv.org/abs/2608.14687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14687.Process
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Phase Schedules and Unpresented Vertex Subsets for Online Strategies

This module develops the two-phase round schedules and random unpresented vertex sets underlying the
online lower bound for triangle-saturation in the semi-random graph process (`arXiv:2608.14687`),
proved under standard Lean axioms:

1. **Two-phase schedules and random vertex subsets**: for
   `onPhaseOneRounds n = ⌊n * (log n - 3 * log (log n))⌋₊` and
   `onLowerRounds n = ⌊n * (log n - log (log n) - 3 * log (log (log n)))⌋₊`, we define the Phase-1
   unpresented set `I = phaseOneUnpresented u`, the per-vertex bad cross-pair degree `c(a) =
   phaseOneBadCrossCount σ u a`, the filtered Phase-1 subset `I' = phaseOneGoodUnpresented σ u`, and
   the surviving Phase-2 subset `J' = phaseTwoGoodUnpresented σ u = J ∩ I'`.
2. **Phase-1 bad cross-pair and filtering bounds**: we prove that with probability tending to `1`
   uniformly over all strategies, the total number of edge and closed cross-pairs between `I` and
   `Iᶜ` at time `T₁` is `O(n * (log n)²)` (`claim_phaseOne_edge_add_closed_uniform_whp`,
   `claim_phaseOne_edge_add_closed_whp`), and deduce by averaging that `#I' = (1 + o(1)) * #I`
   with high probability (`claim_phaseOneGoodUnpresented_card_whp`).
3. **Phase-2 conditional survival of `J'`**: using causal non-anticipativity (`IsOnlineStrategy σ`)
   and the two-phase product splitting of `semiRandomMeasure`, we bound `#(J \ I')` in expectation
   conditioned on Phase 1 and establish `σ`-uniform high-probability concentration of `#J'` around
   both `#J` (`phaseTwoGoodUnpresented_card_approx_unpresented_whp`) and `log n * (log (log n))³`
   (`phaseTwoGoodUnpresented_uniform_bound`, `phaseTwoGoodUnpresented_card_whp`).

## Main declarations

* `Papers.arxiv_2608_14687.onPhaseOneRounds`, `Papers.arxiv_2608_14687.onPhaseOneRounds_def`,
  `Papers.arxiv_2608_14687.onLowerRounds`, `Papers.arxiv_2608_14687.onLowerRounds_def`,
  `Papers.arxiv_2608_14687.onPhaseOneRounds_le_onLowerRounds`:
  two-phase round schedules `T₁` and `T` and eventual monotonicity `T₁ ≤ T`.
* `Papers.arxiv_2608_14687.phaseOneUnpresented`,
  `Papers.arxiv_2608_14687.phaseOneBadCrossCount`,
  `Papers.arxiv_2608_14687.phaseOneGoodUnpresented`,
  `Papers.arxiv_2608_14687.phaseTwoGoodUnpresented`,
  `Papers.arxiv_2608_14687.sum_phaseOneBadCrossCount_eq`:
  random vertex sets `I`, `I'`, `J'`, per-vertex bad cross-pair count `c(a)`, and exact sum
  decomposition.
* `Papers.arxiv_2608_14687.claim_phaseOne_edge_add_closed_uniform_whp`,
  `Papers.arxiv_2608_14687.claim_phaseOne_edge_add_closed_whp`,
  `Papers.arxiv_2608_14687.claim_phaseOneGoodUnpresented_card_whp`:
  Phase-1 cross-pair bound (`O(n (log n)²)`) and `#I' = (1 + o(1)) #I`.
* `Papers.arxiv_2608_14687.phaseTwoGoodUnpresented_uniform_bound`,
  `Papers.arxiv_2608_14687.phaseTwoGoodUnpresented_card_whp`,
  `Papers.arxiv_2608_14687.phaseTwoGoodUnpresented_card_approx_unpresented_whp`:
  `σ`-uniform Phase-2 concentration of `#J'` around `log n * (log (log n))³` and `#J`.

## Source correspondence

Corresponds to `arXiv:2608.14687` (`main.tex`):

* Section 2 (line 256) and Section 4 (lines 401–494): floor round schedules `T₁` and `T`, random
  subsets `I`, `I'`, `J`, `J'`,  (`claim_phaseOne_edge_add_closed_whp`),
   (`claim_phaseOneGoodUnpresented_card_whp`), and Phase-2 survival
  concentration of `J'` (lines 468–493).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_14687

open Finset Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal Topology

/-! ### Two-Phase Schedules and Random Vertex Sets -/

section TwoPhaseDefs

/-- Phase-1 round count `T₁ = ⌊n * (log n - 3 * log (log n))⌋₊`. -/
noncomputable def onPhaseOneRounds (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)))⌋₊

theorem onPhaseOneRounds_def (n : ℕ) :
    onPhaseOneRounds n = ⌊(n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)))⌋₊ := by
  rfl

/-- Phase-2 round count `T = ⌊n * (log n - log (log n) - 3 * log (log (log n)))⌋₊`. -/
noncomputable def onLowerRounds (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
    3 * Real.log (Real.log (Real.log (n : ℝ))))⌋₊

theorem onLowerRounds_def (n : ℕ) :
    onLowerRounds n =
      ⌊(n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ))))⌋₊ := by
  rfl

/-- Phase-1 unpresented vertices `I = {v : M_{T₁}(v) = 0}` along trajectory `u`. -/
noncomputable def phaseOneUnpresented {n : ℕ} (u : Fin (onLowerRounds n) → Fin n) :
    Finset (Fin n) :=
  unpresentedSetPrefix u (onPhaseOneRounds n)

theorem phaseOneUnpresented_def {n : ℕ} (u : Fin (onLowerRounds n) → Fin n) :
    phaseOneUnpresented u = unpresentedSetPrefix u (onPhaseOneRounds n) := by
  rfl

/-- Bad cross-pair degree `c(a)` at time `T₁`: number of vertices `b ∈ Iᶜ` such that `ab` is an
edge or closed pair in `G_{T₁}`. -/
noncomputable def phaseOneBadCrossCount {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) (a : Fin n) : ℕ :=
  #((phaseOneUnpresented u)ᶜ.filter (fun b ↦
    (processGraphPrefix σ u (onPhaseOneRounds n)).Adj a b ∨
      IsClosedPair (processGraphPrefix σ u (onPhaseOneRounds n)) a b))

theorem phaseOneBadCrossCount_def {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) (a : Fin n) :
    phaseOneBadCrossCount σ u a =
      #((phaseOneUnpresented u)ᶜ.filter (fun b ↦
        (processGraphPrefix σ u (onPhaseOneRounds n)).Adj a b ∨
          IsClosedPair (processGraphPrefix σ u (onPhaseOneRounds n)) a b)) := by
  rfl

/-- Filtered Phase-1 unpresented set `I' = {a ∈ I : c(a) ≤ n / log (log n)}`. -/
noncomputable def phaseOneGoodUnpresented {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) : Finset (Fin n) :=
  (phaseOneUnpresented u).filter
    (fun a ↦ (phaseOneBadCrossCount σ u a : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)))

theorem phaseOneGoodUnpresented_def {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) :
    phaseOneGoodUnpresented σ u =
      (phaseOneUnpresented u).filter
        (fun a ↦ (phaseOneBadCrossCount σ u a : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  rfl

@[simp, grind =]
theorem mem_phaseOneGoodUnpresented_iff {n : ℕ} {σ : OfflineStrategy n (onLowerRounds n)}
    {u : Fin (onLowerRounds n) → Fin n} {a : Fin n} :
    a ∈ phaseOneGoodUnpresented σ u ↔
      a ∈ phaseOneUnpresented u ∧
        (phaseOneBadCrossCount σ u a : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  rw [phaseOneGoodUnpresented_def, Finset.mem_filter]

/-- Surviving good unpresented vertices `J' = J ∩ I'` after all `T` rounds. -/
noncomputable def phaseTwoGoodUnpresented {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) : Finset (Fin n) :=
  unpresentedSet u ∩ phaseOneGoodUnpresented σ u

theorem phaseTwoGoodUnpresented_def {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) :
    phaseTwoGoodUnpresented σ u = unpresentedSet u ∩ phaseOneGoodUnpresented σ u := by
  rfl

@[simp, grind =]
theorem mem_phaseTwoGoodUnpresented_iff {n : ℕ} {σ : OfflineStrategy n (onLowerRounds n)}
    {u : Fin (onLowerRounds n) → Fin n} {a : Fin n} :
    a ∈ phaseTwoGoodUnpresented σ u ↔
      a ∈ unpresentedSet u ∧ a ∈ phaseOneGoodUnpresented σ u := by
  rw [phaseTwoGoodUnpresented_def, Finset.mem_inter]

/-- `I'` is a subset of `I`. -/
theorem phaseOneGoodUnpresented_subset {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) :
    phaseOneGoodUnpresented σ u ⊆ phaseOneUnpresented u := by
  rw [phaseOneGoodUnpresented_def]
  exact filter_subset _ _

/-- `J'` is a subset of the full-horizon unpresented set `J = unpresentedSet u`. -/
theorem phaseTwoGoodUnpresented_subset_unpresentedSet {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) :
    phaseTwoGoodUnpresented σ u ⊆ unpresentedSet u := by
  rw [phaseTwoGoodUnpresented_def]
  exact inter_subset_left

/-- `J'` is a subset of `I'`. -/
theorem phaseTwoGoodUnpresented_subset_phaseOneGoodUnpresented {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) :
    phaseTwoGoodUnpresented σ u ⊆ phaseOneGoodUnpresented σ u := by
  rw [phaseTwoGoodUnpresented_def]
  exact inter_subset_right

/-- `J'` is a subset of `I`. -/
theorem phaseTwoGoodUnpresented_subset_phaseOneUnpresented {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) :
    phaseTwoGoodUnpresented σ u ⊆ phaseOneUnpresented u :=
  (phaseTwoGoodUnpresented_subset_phaseOneGoodUnpresented σ u).trans
    (phaseOneGoodUnpresented_subset σ u)

/-- Summing `phaseOneBadCrossCount σ u a` over `a ∈ I` equals the total number of edge cross-pairs
plus closed cross-pairs between `I` and `Iᶜ` in `G_{T₁}`. -/
theorem sum_phaseOneBadCrossCount_eq {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) :
    ∑ a ∈ phaseOneUnpresented u, phaseOneBadCrossCount σ u a =
      #(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) (phaseOneUnpresented u)) +
        #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
          (phaseOneUnpresented u)) := by
  set G := processGraphPrefix σ u (onPhaseOneRounds n)
  set I := phaseOneUnpresented u
  have hsum_card : ∑ a ∈ I, phaseOneBadCrossCount σ u a =
      #((I ×ˢ Iᶜ).filter (fun p ↦ G.Adj p.1 p.2 ∨ IsClosedPair G p.1 p.2)) := by
    have hsplit : (I ×ˢ Iᶜ).filter (fun p ↦ G.Adj p.1 p.2 ∨ IsClosedPair G p.1 p.2) =
        I.biUnion (fun a ↦ (Iᶜ.filter (fun b ↦ G.Adj a b ∨ IsClosedPair G a b)).image
          (fun b ↦ (a, b))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, ⟨hb, h⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', h⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨⟨ha', hb'⟩, h⟩
    have hdisj : Set.PairwiseDisjoint (I : Set (Fin n))
        (fun a ↦ (Iᶜ.filter (fun b ↦ G.Adj a b ∨ IsClosedPair G a b)).image
          (fun b ↦ (a, b))) := by
      intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr fun p h₁ h₂ ↦ ?_
      obtain ⟨b₁, _, heq₁⟩ := mem_image.mp h₁
      obtain ⟨b₂, _, heq₂⟩ := mem_image.mp h₂
      exact hne (((Prod.ext_iff.mp heq₁).1).trans (Prod.ext_iff.mp heq₂).1.symm)
    rw [hsplit, card_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2, phaseOneBadCrossCount_def]
  have hfilter_union :
      (I ×ˢ Iᶜ).filter (fun p ↦ G.Adj p.1 p.2 ∨ IsClosedPair G p.1 p.2) =
        edgeCrossPairs G I ∪ closedCrossPairs G I := by
    ext p
    simp only [mem_filter, mem_union, mem_edgeCrossPairs_iff, mem_closedCrossPairs_iff,
      mem_product]
    tauto
  rw [hsum_card, hfilter_union, card_edgeCrossPairs_union_closedCrossPairs]

end TwoPhaseDefs

/-! ### Iterated Logarithm Asymptotics and Two-Phase Schedule Scales -/

section ScheduleAsymptotics

private lemma tendsto_log_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_log_log_log_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))))
      Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat_atTop

private lemma tendsto_log_log_div_log_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_nat_atTop).tendsto_div_nhds_zero

private lemma tendsto_log_log_log_div_log_log_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_log_nat_atTop).tendsto_div_nhds_zero

/-- Sub-threshold divergence `onPhaseOneRounds n / n - log n → -∞`. -/
theorem onPhaseOneRounds_div_sub_log_tendsto_atBot :
    Filter.Tendsto (fun n ↦ (onPhaseOneRounds n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ -(3 * Real.log (Real.log (n : ℝ))))
      Filter.atTop Filter.atBot := by
    have hpos : Filter.Tendsto (fun n : ℕ ↦ 3 * Real.log (Real.log (n : ℝ)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_log_log_nat_atTop
    simpa only [Function.comp_def] using Filter.tendsto_neg_atTop_atBot.comp hpos
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with
      n hn hlog _hll hrat
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hll_lt : 3 * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hlogpos).mp hrat; linarith
  have hfl : (onPhaseOneRounds n : ℝ) ≤
      (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) := by
    rw [onPhaseOneRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
  have hdiv : (onPhaseOneRounds n : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) := by
    rw [div_le_iff₀ hnpos]; linarith
  linarith

/-- Sub-threshold divergence `onLowerRounds n / n - log n → -∞`. -/
theorem onLowerRounds_div_sub_log_tendsto_atBot :
    Filter.Tendsto (fun n ↦ (onLowerRounds n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ -Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp tendsto_log_log_nat_atTop
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_log_nat_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    tendsto_log_log_log_div_log_log_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn hlog hll hlll hrat1 hrat2
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hrat1' : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 4 := by
    have := (div_lt_iff₀ hlogpos).mp hrat1; linarith
  have hrat2' : 3 * Real.log (Real.log (Real.log (n : ℝ))) < Real.log (Real.log (n : ℝ)) / 2 := by
    have := (div_lt_iff₀ hllpos).mp hrat2; linarith
  have hfl : (onLowerRounds n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ)))) := by
    rw [onLowerRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
  have hdiv : (onLowerRounds n : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ))) := by
    rw [div_le_iff₀ hnpos]; linarith
  linarith

/-- Leading-order asymptotic ratio `onPhaseOneRounds n / (n * log n) → 1`. -/
theorem onPhaseOneRounds_div_n_log_tendsto_one :
    Filter.Tendsto (fun n ↦ (onPhaseOneRounds n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ 1 - 3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        1 / ((n : ℝ) * Real.log (n : ℝ))) Filter.atTop (nhds 1) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ 3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_log_log_div_log_zero
    have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_nat_atTop
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hmul).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hn hlog
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hdenpos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hnpos hlogpos
    have hlt : (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) - 1 <
        (onPhaseOneRounds n : ℝ) := by
      rw [onPhaseOneRounds_def]
      linarith [Nat.lt_floor_add_one
        ((n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))))]
    have hdiv := div_le_div_of_nonneg_right hlt.le hdenpos.le
    have halg : ((n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) - 1) /
        ((n : ℝ) * Real.log (n : ℝ)) =
        1 - 3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
          1 / ((n : ℝ) * Real.log (n : ℝ)) := by field_simp [hnpos.ne', hlogpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with
        n hn hlog hll hrat
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hdenpos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hnpos hlogpos
    have hll_lt : 3 * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
      have := (div_lt_iff₀ hlogpos).mp hrat; linarith
    have hfl : (onPhaseOneRounds n : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) := by
      rw [onPhaseOneRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
    have hdiv := div_le_div_of_nonneg_right hfl hdenpos.le
    have halg : (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) /
        ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
      rw [div_le_one hdenpos]; nlinarith
    exact hdiv.trans halg

/-- Leading-order asymptotic ratio `onLowerRounds n / (n * log n) → 1`. -/
theorem onLowerRounds_div_n_log_tendsto_one :
    Filter.Tendsto (fun n ↦ (onLowerRounds n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
      3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)) -
      1 / ((n : ℝ) * Real.log (n : ℝ))) Filter.atTop (nhds 1) := by
    have hrat3 : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto
          (fun n : ℕ ↦ (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_log_log_log_div_log_log_zero.mul tendsto_log_log_div_log_zero
      refine hmul.congr' ?_
      filter_upwards [tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
        n hll
      have hllne : Real.log (Real.log (n : ℝ)) ≠ 0 := by linarith
      field_simp [hllne]
    have hmul3 : Filter.Tendsto
        (fun n : ℕ ↦ 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul hrat3
    have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_nat_atTop
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
    simpa using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log_zero).sub hmul3).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hn hlog
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hdenpos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hnpos hlogpos
    have hlt : (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1 < (onLowerRounds n : ℝ) := by
      rw [onLowerRounds_def]
      linarith [Nat.lt_floor_add_one ((n : ℝ) * (Real.log (n : ℝ) -
        Real.log (Real.log (n : ℝ)) - 3 * Real.log (Real.log (Real.log (n : ℝ)))))]
    have hdiv := div_le_div_of_nonneg_right hlt.le hdenpos.le
    have halg : ((n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
          3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1) / ((n : ℝ) * Real.log (n : ℝ)) =
        1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
          3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)) -
          1 / ((n : ℝ) * Real.log (n : ℝ)) := by field_simp [hnpos.ne', hlogpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_log_nat_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      tendsto_log_log_log_div_log_log_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn hlog hll hlll hrat1 hrat2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hdenpos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hnpos hlogpos
    have hrat1' : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 4 := by
      have := (div_lt_iff₀ hlogpos).mp hrat1; linarith
    have hrat2' : 3 * Real.log (Real.log (Real.log (n : ℝ))) <
        Real.log (Real.log (n : ℝ)) / 2 := by
      have := (div_lt_iff₀ hllpos).mp hrat2; linarith
    have hfl : (onLowerRounds n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))) := by
      rw [onLowerRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
    have hdiv := div_le_div_of_nonneg_right hfl hdenpos.le
    have halg : (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))) / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
      rw [div_le_one hdenpos]; nlinarith
    exact hdiv.trans halg

/-- Eventually `onPhaseOneRounds n ≤ onLowerRounds n`. -/
theorem onPhaseOneRounds_le_onLowerRounds :
    ∀ᶠ n : ℕ in Filter.atTop, onPhaseOneRounds n ≤ onLowerRounds n := by
  filter_upwards [tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_log_div_log_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hll hrat
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hrat' : Real.log (Real.log (Real.log (n : ℝ))) < Real.log (Real.log (n : ℝ)) / 2 := by
    have := (div_lt_iff₀ hllpos).mp hrat; linarith
  rw [onPhaseOneRounds_def, onLowerRounds_def]
  refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  linarith

/-- Eventually `onLowerRounds n ≤ n * log n` and
`onLowerRounds n - onPhaseOneRounds n ≤ 2 * n * log (log n)`. -/
theorem onLowerRounds_upper_and_phase_diff :
    ∀ᶠ n : ℕ in Filter.atTop,
      (onLowerRounds n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) ∧
        (onLowerRounds n : ℝ) - (onPhaseOneRounds n : ℝ) ≤
          2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
    tendsto_log_log_log_div_log_log_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn hlog hll hlll hrat1 hrat2
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hrat1' : 3 * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hlogpos).mp hrat1; linarith
  have hrat2' : 3 * Real.log (Real.log (Real.log (n : ℝ))) <
      Real.log (Real.log (n : ℝ)) / 2 := by
    have := (div_lt_iff₀ hllpos).mp hrat2; linarith
  have hfl1 : (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) - 1 <
      (onPhaseOneRounds n : ℝ) := by
    rw [onPhaseOneRounds_def]
    linarith [Nat.lt_floor_add_one
      ((n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))))]
  have hfl2 : (onLowerRounds n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ)))) := by
    rw [onLowerRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
  refine ⟨?_, ?_⟩ <;> nlinarith

private lemma exp_one_div_le_two {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (1 / (n : ℝ)) ≤ 2 := by
  have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
  have hsq := Real.exp_one_lt_d9
  have hhalf : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  exact (Real.exp_le_exp.mpr h1n).trans (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])

private lemma exp_neg_onPhaseOneRounds_div_eq :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ^ 3 / 2 ≤ (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)) ∧
        (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)) ≤ 2 * Real.log (n : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with
      n hn hlog _hll hrat
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hll_lt : 3 * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hlogpos).mp hrat; linarith
  have hfl_le : (onPhaseOneRounds n : ℝ) ≤
      (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) := by
    rw [onPhaseOneRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
  have hfl_lt : (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) - 1 <
      (onPhaseOneRounds n : ℝ) := by
    rw [onPhaseOneRounds_def]
    linarith [Nat.lt_floor_add_one
      ((n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))))]
  have hexact : (n : ℝ) * Real.exp (-(Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)))) =
      Real.log (n : ℝ) ^ 3 := by
    have hsplit : -(Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) =
        -Real.log (n : ℝ) + (Real.log (Real.log (n : ℝ)) +
          Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ))) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hnpos,
      Real.exp_log hlogpos]
    field_simp [hnpos.ne']
  have hdiv_le : (onPhaseOneRounds n : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) := by rw [div_le_iff₀ hnpos]; linarith
  have hdiv_ge : Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - 1 / (n : ℝ) ≤
      (onPhaseOneRounds n : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have hcalc : (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - 1 / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) - 1 := by
      field_simp [hnpos.ne']
    linarith
  have hlow_exp : Real.log (n : ℝ) ^ 3 ≤
      (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)) := by
    calc Real.log (n : ℝ) ^ 3
        = (n : ℝ) * Real.exp (-(Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)))) :=
          hexact.symm
      _ ≤ (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) hnpos.le
  have hup_exp : (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)) ≤
      Real.exp (1 / (n : ℝ)) * Real.log (n : ℝ) ^ 3 := by
    calc (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ))
        ≤ (n : ℝ) * Real.exp (1 / (n : ℝ) +
            -(Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) hnpos.le
      _ = Real.exp (1 / (n : ℝ)) * Real.log (n : ℝ) ^ 3 := by
        rw [Real.exp_add, ← hexact]; ring
  refine ⟨by linarith [pow_pos hlogpos 3], ?_⟩
  exact hup_exp.trans
    (mul_le_mul_of_nonneg_right (exp_one_div_le_two (by omega)) (pow_nonneg hlogpos.le 3))

private lemma exp_neg_onLowerRounds_div_tendsto_one :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))) /
        (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3))
      Filter.atTop (nhds 1) := by
  have hup_lim : Filter.Tendsto (fun n : ℕ ↦ Real.exp (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hinv
  have hexact_fn : ∀ {n : ℕ}, 0 < (n : ℝ) → 0 < Real.log (n : ℝ) →
      0 < Real.log (Real.log (n : ℝ)) →
        (n : ℝ) * Real.exp (-(Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
          3 * Real.log (Real.log (Real.log (n : ℝ))))) =
        Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3 := by
    intro n hnpos hlogpos hllpos
    have hsplit : -(Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))) =
        -Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) +
          (Real.log (Real.log (Real.log (n : ℝ))) +
            Real.log (Real.log (Real.log (n : ℝ))) +
            Real.log (Real.log (Real.log (n : ℝ)))) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg,
      Real.exp_log hnpos, Real.exp_log hlogpos, Real.exp_log hllpos]
    field_simp [hnpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_log_nat_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      tendsto_log_log_log_div_log_log_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn hlog hll hlll hrat1 hrat2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hrat1' : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 4 := by
      have := (div_lt_iff₀ hlogpos).mp hrat1; linarith
    have hrat2' : 3 * Real.log (Real.log (Real.log (n : ℝ))) <
        Real.log (Real.log (n : ℝ)) / 2 := by
      have := (div_lt_iff₀ hllpos).mp hrat2; linarith
    have hfl_le : (onLowerRounds n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) -
        Real.log (Real.log (n : ℝ)) - 3 * Real.log (Real.log (Real.log (n : ℝ)))) := by
      rw [onLowerRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
    have hdiv_le : (onLowerRounds n : ℝ) / (n : ℝ) ≤
        Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
          3 * Real.log (Real.log (Real.log (n : ℝ))) := by rw [div_le_iff₀ hnpos]; linarith
    rw [one_le_div (mul_pos hlogpos (pow_pos hllpos 3))]
    calc Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3
        = (n : ℝ) * Real.exp (-(Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
            3 * Real.log (Real.log (Real.log (n : ℝ))))) :=
          (hexact_fn hnpos hlogpos hllpos).symm
      _ ≤ (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) hnpos.le
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hn hlog hll
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hfl_lt : (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1 < (onLowerRounds n : ℝ) := by
      rw [onLowerRounds_def]
      linarith [Nat.lt_floor_add_one ((n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))))]
    have hdiv_ge : Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ))) - 1 / (n : ℝ) ≤
        (onLowerRounds n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]
      have hcalc : (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
          3 * Real.log (Real.log (Real.log (n : ℝ))) - 1 / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
            3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1 := by
        field_simp [hnpos.ne']
      linarith
    rw [div_le_iff₀ (mul_pos hlogpos (pow_pos hllpos 3))]
    calc (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))
        ≤ (n : ℝ) * Real.exp (1 / (n : ℝ) + -(Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
            3 * Real.log (Real.log (Real.log (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) hnpos.le
      _ = Real.exp (1 / (n : ℝ)) * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3) := by
        rw [Real.exp_add, ← hexact_fn hnpos hlogpos hllpos]; ring

private lemma exp_neg_sub_phaseOne_div_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - 1 / (n : ℝ)) ^ (onLowerRounds n - onPhaseOneRounds n) ≤
        2 * Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), onPhaseOneRounds_le_onLowerRounds,
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with
      n hn hm hlog hll hrat
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hnpos).mpr (by exact_mod_cast (by omega : 1 ≤ n)))
  have hpow_le : (1 - 1 / (n : ℝ)) ^ (onLowerRounds n - onPhaseOneRounds n) ≤
      Real.exp (-((onLowerRounds n - onPhaseOneRounds n : ℕ) : ℝ) / (n : ℝ)) := by
    calc (1 - 1 / (n : ℝ)) ^ (onLowerRounds n - onPhaseOneRounds n)
        ≤ (Real.exp (-(1 / (n : ℝ)))) ^ (onLowerRounds n - onPhaseOneRounds n) :=
          pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) _
      _ = Real.exp (-((onLowerRounds n - onPhaseOneRounds n : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hll_lt : 3 * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hlogpos).mp hrat; linarith
  have hfl1 : (onPhaseOneRounds n : ℝ) ≤
      (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) := by
    rw [onPhaseOneRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
  have hfl2 : (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1 < (onLowerRounds n : ℝ) := by
    rw [onLowerRounds_def]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ)))))]
  have hdiff_ge : (n : ℝ) * (2 * Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1 ≤
      ((onLowerRounds n - onPhaseOneRounds n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm]; linarith
  have hdiv_ge : 2 * Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ))) - 1 / (n : ℝ) ≤
      ((onLowerRounds n - onPhaseOneRounds n : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have hcalc : (2 * Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ))) - 1 / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * (2 * Real.log (Real.log (n : ℝ)) -
          3 * Real.log (Real.log (Real.log (n : ℝ)))) - 1 := by field_simp [hnpos.ne']
    linarith
  have hexp_eval : Real.exp (-(2 * Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ))))) =
      Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2 := by
    have hsplit : -(2 * Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ)))) =
        (-Real.log (Real.log (n : ℝ)) + -Real.log (Real.log (n : ℝ))) +
          (Real.log (Real.log (Real.log (n : ℝ))) +
            Real.log (Real.log (Real.log (n : ℝ))) +
            Real.log (Real.log (Real.log (n : ℝ)))) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg,
      Real.exp_log hlogpos, Real.exp_log hllpos]
    field_simp [hlogpos.ne']
  calc (1 - 1 / (n : ℝ)) ^ (onLowerRounds n - onPhaseOneRounds n)
      ≤ Real.exp (-((onLowerRounds n - onPhaseOneRounds n : ℕ) : ℝ) / (n : ℝ)) := hpow_le
    _ ≤ Real.exp (1 / (n : ℝ) + -(2 * Real.log (Real.log (n : ℝ)) -
        3 * Real.log (Real.log (Real.log (n : ℝ))))) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ = Real.exp (1 / (n : ℝ)) * (Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2) := by
      rw [Real.exp_add, hexp_eval]
    _ ≤ 2 * (Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (exp_one_div_le_two (by omega))
        (div_nonneg (pow_nonneg hllpos.le 3) (sq_nonneg _))
    _ = 2 * Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2 := by ring

end ScheduleAsymptotics

/-! ### Phase-1 Bad Cross-Pairs, Averaging, and Phase-2 Survival -/

section PhaseConcentration

private lemma local_markov_le {n m : ℕ} [NeZero n] {f : (Fin m → Fin n) → ℝ}
    (hf : ∀ u, 0 ≤ f u) {a : ℝ} (ha : 0 < a) :
    (semiRandomMeasure n m).real {u | a ≤ f u} ≤ (∫ u, f u ∂(semiRandomMeasure n m)) / a := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) m
  rw [semiRandomMeasure_real_apply, integral_semiRandomMeasure, div_div, mul_comm ((n : ℝ) ^ m) a,
    ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ ha).mpr ?_) hnpos.le
  calc (#(Finset.univ.filter (fun u ↦ a ≤ f u)) : ℝ) * a
      = ∑ _u ∈ Finset.univ.filter (fun u ↦ a ≤ f u), a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u ↦ a ≤ f u), f u :=
      sum_le_sum fun u hu ↦ (mem_filter.mp hu).2
    _ ≤ ∑ u : Fin m → Fin n, f u := sum_le_univ_sum_of_nonneg fun u ↦ hf u

private lemma prob_restrictPrefix_eq {n : ℕ} [NeZero n]
    (hm : onPhaseOneRounds n ≤ onLowerRounds n)
    (E₁ : Set (Fin (onPhaseOneRounds n) → Fin n)) :
    (semiRandomMeasure n (onLowerRounds n)).real {u | restrictPrefix hm u ∈ E₁} =
      (semiRandomMeasure n (onPhaseOneRounds n)).real E₁ := by
  classical
  have hmeas : ∀ {k : ℕ} (S : Set (Fin k → Fin n)) [DecidablePred (· ∈ S)],
      (semiRandomMeasure n k).real S =
        ∫ u, (if u ∈ S then (1 : ℝ) else 0) ∂(semiRandomMeasure n k) := by
    intro k S _; rw [semiRandomMeasure_real_apply, integral_semiRandomMeasure, sum_boole]
  rw [hmeas, hmeas, integral_semiRandomMeasure_split hm]
  refine integral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
  dsimp only
  have hconst : (fun u₂ : Fin (onLowerRounds n - onPhaseOneRounds n) → Fin n ↦
      if splitTrajEquiv hm (u₁, u₂) ∈ {u | restrictPrefix hm u ∈ E₁} then (1 : ℝ) else 0) =
      fun _ ↦ if u₁ ∈ E₁ then (1 : ℝ) else 0 := by
    ext u₂; simp only [Set.mem_ofPred_eq, restrictPrefix_splitTrajEquiv]
  rw [hconst, integral_const, probReal_univ, one_smul]

private lemma phaseOneUnpresented_eq_unpresentedSet_restrictPrefix {n : ℕ}
    (hm : onPhaseOneRounds n ≤ onLowerRounds n) (u : Fin (onLowerRounds n) → Fin n) :
    phaseOneUnpresented u = unpresentedSet (restrictPrefix hm u) := by
  rw [phaseOneUnpresented_def, unpresentedSetPrefix_eq_unpresentedSet_restrictPrefix u hm]

private lemma phaseOneBadCrossCount_eq_restrictPrefix {n : ℕ}
    (hm : onPhaseOneRounds n ≤ onLowerRounds n) {σ : OfflineStrategy n (onLowerRounds n)}
    (hσ : IsOnlineStrategy σ) (u : Fin (onLowerRounds n) → Fin n) (a : Fin n) :
    phaseOneBadCrossCount σ u a =
      #((unpresentedSet (restrictPrefix hm u))ᶜ.filter (fun b ↦
        (processGraph (restrictOnlineStrategy hm σ) (restrictPrefix hm u)).Adj a b ∨
          IsClosedPair (processGraph (restrictOnlineStrategy hm σ) (restrictPrefix hm u))
            a b)) := by
  classical
  have hG := processGraphPrefix_eq_processGraph_restrictOnlineStrategy hm hσ u
  rw [phaseOneBadCrossCount_def, phaseOneUnpresented_eq_unpresentedSet_restrictPrefix hm u]
  congr 1; ext b
  simp only [Finset.mem_filter, hG]

private noncomputable def prefixBadSet {n : ℕ} (hm : onPhaseOneRounds n ≤ onLowerRounds n)
    (σ : OfflineStrategy n (onLowerRounds n)) (u₁ : Fin (onPhaseOneRounds n) → Fin n) :
    Finset (Fin n) :=
  let G₁ := processGraph (restrictOnlineStrategy hm σ) u₁
  let I₁ := unpresentedSet u₁
  let c₁ : Fin n → ℕ := fun a ↦ #(I₁ᶜ.filter (fun b ↦ G₁.Adj a b ∨ IsClosedPair G₁ a b))
  let B₁ := I₁.filter (fun a ↦ (n : ℝ) / Real.log (Real.log (n : ℝ)) < (c₁ a : ℝ))
  if (#B₁ : ℝ) ≤ 7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) then B₁ else ∅

private lemma prefixBadSet_subset_unpresentedSet {n : ℕ}
    (hm : onPhaseOneRounds n ≤ onLowerRounds n) (σ : OfflineStrategy n (onLowerRounds n))
    (u₁ : Fin (onPhaseOneRounds n) → Fin n) :
    prefixBadSet hm σ u₁ ⊆ unpresentedSet u₁ := by
  dsimp only [prefixBadSet]; split_ifs
  · exact filter_subset _ _
  · exact empty_subset _

private lemma card_prefixBadSet_le {n : ℕ} (hm : onPhaseOneRounds n ≤ onLowerRounds n)
    (σ : OfflineStrategy n (onLowerRounds n)) (u₁ : Fin (onPhaseOneRounds n) → Fin n)
    (hll : 0 ≤ Real.log (Real.log (n : ℝ))) :
    (#(prefixBadSet hm σ u₁) : ℝ) ≤ 7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) := by
  dsimp only [prefixBadSet]; split_ifs with h
  · exact h
  · simp only [card_empty, Nat.cast_zero]; positivity

private lemma phaseOneSdiff_eq_prefixBadSet {n : ℕ}
    (hm : onPhaseOneRounds n ≤ onLowerRounds n) {σ : OfflineStrategy n (onLowerRounds n)}
    (hσ : IsOnlineStrategy σ) (u : Fin (onLowerRounds n) → Fin n)
    (hsmall : (#(phaseOneUnpresented u \ phaseOneGoodUnpresented σ u) : ℝ) ≤
      7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ))) :
    phaseOneUnpresented u \ phaseOneGoodUnpresented σ u =
      prefixBadSet hm σ (restrictPrefix hm u) := by
  classical
  have hB_eq :
      phaseOneUnpresented u \ phaseOneGoodUnpresented σ u =
        (unpresentedSet (restrictPrefix hm u)).filter (fun a ↦
          (n : ℝ) / Real.log (Real.log (n : ℝ)) <
            (#((unpresentedSet (restrictPrefix hm u))ᶜ.filter (fun b ↦
              (processGraph (restrictOnlineStrategy hm σ)
                (restrictPrefix hm u)).Adj a b ∨
              IsClosedPair (processGraph (restrictOnlineStrategy hm σ)
                (restrictPrefix hm u)) a b)) : ℝ)) := by
    ext a
    rw [Finset.mem_sdiff, mem_phaseOneGoodUnpresented_iff, not_and, not_le,
      Finset.mem_filter, phaseOneUnpresented_eq_unpresentedSet_restrictPrefix hm u,
      ← phaseOneBadCrossCount_eq_restrictPrefix hm hσ u a]
    exact ⟨fun ⟨ha, hlt⟩ ↦ ⟨ha, hlt ha⟩, fun ⟨ha, hlt⟩ ↦ ⟨ha, fun _ ↦ hlt⟩⟩
  dsimp only [prefixBadSet]
  split_ifs with h
  · exact hB_eq
  · exact (h (hB_eq ▸ hsmall)).elim

private lemma phaseOne_badCross_le_of_maxPres {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n)
    (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hon_le : (onPhaseOneRounds n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ))
    (hmax : ∀ i : Fin n,
      (presentationCountPrefix u (onPhaseOneRounds n) i : ℝ) ≤ 3 * Real.log (n : ℝ)) :
    (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) (phaseOneUnpresented u)) +
        #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
          (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
  have hedge : (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
      (phaseOneUnpresented u)) : ℝ) ≤ (onPhaseOneRounds n : ℝ) := by
    exact_mod_cast (card_edgeCrossPairs_le_card_edgeFinset _ _).trans
      ((card_edgeFinset_processGraphPrefix_le σ u (onPhaseOneRounds n)).trans (min_le_left _ _))
  have hclosed : (#(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
      (phaseOneUnpresented u)) : ℝ) ≤
      (3 * Real.log (n : ℝ)) * (2 * (onPhaseOneRounds n : ℝ)) :=
    card_closedCrossPairs_processGraphPrefix_le_real σ u (onPhaseOneRounds n) Subset.rfl
      (by positivity) fun w _ ↦ hmax w
  have h1_le_log : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    calc (n : ℝ) * Real.log (n : ℝ) = (n : ℝ) * (Real.log (n : ℝ) * 1) := by ring
      _ ≤ (n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ge1 hlog_nn) (Nat.cast_nonneg n)
      _ = (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  have h2 : (3 * Real.log (n : ℝ)) * (2 * (onPhaseOneRounds n : ℝ)) ≤
      6 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    calc (3 * Real.log (n : ℝ)) * (2 * (onPhaseOneRounds n : ℝ))
        ≤ (3 * Real.log (n : ℝ)) * (2 * ((n : ℝ) * Real.log (n : ℝ))) := by gcongr
      _ = 6 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  linarith

/-- Uniform high-probability Phase-1 cross-pair bound: with probability tending to `1`,
*simultaneously for every strategy* `σ`, the number of cross-pairs between `I` and `Iᶜ` that are
edges or closed in `G_{T₁}` is at most `7 * n * (log n)²`. -/
theorem claim_phaseOne_edge_add_closed_uniform_whp :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | ∀ σ : OfflineStrategy n (onLowerRounds n),
          (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
                (phaseOneUnpresented u)) +
              #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
                (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2})
      Filter.atTop (nhds 1) := by
  let p₁ : ℕ → ℝ := fun n ↦
    (semiRandomMeasure n (onPhaseOneRounds n)).real
      {u₁ | ∀ i : Fin n, (presentationCount u₁ i : ℝ) ≤ 3 * Real.log (n : ℝ)}
  have hp₁ : Filter.Tendsto p₁ Filter.atTop (nhds 1) :=
    coupon_collector_max_presentation_whp onPhaseOneRounds onPhaseOneRounds_div_n_log_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ), onPhaseOneRounds_le_onLowerRounds,
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with
        n hn hm hlog _hll hrat
    let _ : NeZero n := ⟨by omega⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hll_lt : 3 * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
      have := (div_lt_iff₀ hlogpos).mp hrat; linarith
    have hon_le : (onPhaseOneRounds n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hfl : (onPhaseOneRounds n : ℝ) ≤
          (n : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) := by
        rw [onPhaseOneRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
      exact hfl.trans (mul_le_mul_of_nonneg_left (by linarith) hnpos.le)
    have hpre := prob_restrictPrefix_eq hm
      {u₁ | ∀ i : Fin n, (presentationCount u₁ i : ℝ) ≤ 3 * Real.log (n : ℝ)}
    change _ = p₁ n at hpre
    rw [← hpre]
    refine measureReal_mono fun u hu σ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu
    refine phaseOne_badCross_le_of_maxPres σ u (by linarith) hon_le fun i ↦ ?_
    rw [presentationCountPrefix_eq_presentationCount_restrictPrefix u hm i]
    exact hu i
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Phase-1 bad cross-pair bound (`O(n * (log n)²)`): for any strategy family `σ`, with high
probability the number of cross-pairs between `I` and `Iᶜ` that are edges or closed in `G_{T₁}` is
at most `7 * n * (log n)²`. -/
theorem claim_phaseOne_edge_add_closed_whp (σ : ∀ n, OfflineStrategy n (onLowerRounds n)) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | (#(edgeCrossPairs (processGraphPrefix (σ n) u (onPhaseOneRounds n))
              (phaseOneUnpresented u)) +
            #(closedCrossPairs (processGraphPrefix (σ n) u (onPhaseOneRounds n))
              (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    claim_phaseOne_edge_add_closed_uniform_whp tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact measureReal_mono fun _ hu ↦ hu (σ n)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma phaseOneSdiff_card_bound_of_events {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n)
    (hllpos : 0 < Real.log (Real.log (n : ℝ)))
    (hcross : (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
        (phaseOneUnpresented u)) +
      #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
        (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2) :
    (#(phaseOneUnpresented u \ phaseOneGoodUnpresented σ u) : ℝ) ≤
      7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0; simp at hllpos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let I := phaseOneUnpresented u
  let I' := phaseOneGoodUnpresented σ u
  have hsum_ge :
      (#(I \ I') : ℝ) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        ∑ a ∈ I \ I', (phaseOneBadCrossCount σ u a : ℝ) := by
    calc (#(I \ I') : ℝ) * ((n : ℝ) / Real.log (Real.log (n : ℝ)))
        = ∑ _a ∈ I \ I', ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ I \ I', (phaseOneBadCrossCount σ u a : ℝ) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        dsimp only [I, I'] at ha
        rw [Finset.mem_sdiff, mem_phaseOneGoodUnpresented_iff] at ha
        exact le_of_lt (not_le.mp fun hle ↦ ha.2 ⟨ha.1, hle⟩)
  have hsum_le :
      ∑ a ∈ I \ I', (phaseOneBadCrossCount σ u a : ℝ) ≤
        ∑ a ∈ I, (phaseOneBadCrossCount σ u a : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum_eq :
      ∑ a ∈ I, (phaseOneBadCrossCount σ u a : ℝ) =
        (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) I) +
          #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) I) : ℝ) := by
    exact_mod_cast sum_phaseOneBadCrossCount_eq σ u
  have hmul : (#(I \ I') : ℝ) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      7 * (n : ℝ) * Real.log (n : ℝ) ^ 2 :=
    hsum_ge.trans (hsum_le.trans (hsum_eq.symm ▸ hcross))
  have hdiv := (le_div_iff₀ (div_pos hnpos hllpos)).mpr hmul
  have halg : 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2 / ((n : ℝ) / Real.log (Real.log (n : ℝ))) =
      7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) := by
    field_simp [hnpos.ne', hllpos.ne']
  exact hdiv.trans_eq halg

/-- High-probability Phase-1 cardinality bounds on `I = phaseOneUnpresented u`:
`(log n)³ / 4 ≤ #I ≤ 3 * (log n)³`. -/
theorem phaseOneUnpresented_card_bounds_whp :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | Real.log (n : ℝ) ^ 3 / 4 ≤ (#(phaseOneUnpresented u) : ℝ) ∧
          (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3})
      Filter.atTop (nhds 1) := by
  let pI : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onPhaseOneRounds n)).real
    {u₁ | |(unpresentedCount u₁ : ℝ) - (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ))| ≤
      (1 / 2 : ℝ) * ((n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)))}
  have hpI : Filter.Tendsto pI Filter.atTop (nhds 1) :=
    coupon_collector_unpresented_whp onPhaseOneRounds onPhaseOneRounds_div_sub_log_tendsto_atBot
      (1 / 2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpI tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ), onPhaseOneRounds_le_onLowerRounds,
      exp_neg_onPhaseOneRounds_div_eq] with n hn hm ⟨hlow, hup⟩
    let _ : NeZero n := ⟨by omega⟩
    have hpre := prob_restrictPrefix_eq hm
      {u₁ | |(unpresentedCount u₁ : ℝ) -
            (n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ))| ≤
          (1 / 2 : ℝ) * ((n : ℝ) * Real.exp (-(onPhaseOneRounds n : ℝ) / (n : ℝ)))}
    change _ = pI n at hpre
    rw [← hpre]
    refine measureReal_mono fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [phaseOneUnpresented_eq_unpresentedSet_restrictPrefix hm u, ← unpresentedCount_def]
    obtain ⟨hle1, hle2⟩ := abs_sub_le_iff.mp hu
    constructor <;> linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma prob_inter_compl_le {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    [IsProbabilityMeasure μ] (A B : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    1 - ((1 - μ.real A) + (1 - μ.real B)) ≤ μ.real (A ∩ B) := by
  have hbound : μ.real (Aᶜ ∪ Bᶜ) ≤ μ.real Aᶜ + μ.real Bᶜ := measureReal_union_le Aᶜ Bᶜ
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hB, ← Set.compl_inter A B,
    probReal_compl_eq_one_sub (hA.inter hB)] at hbound
  linarith

private lemma prob_inter4_compl_le {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    [IsProbabilityMeasure μ] (A₁ A₂ A₃ A₄ : Set α)
    (h1 : MeasurableSet A₁) (h2 : MeasurableSet A₂)
    (h3 : MeasurableSet A₃) (h4 : MeasurableSet A₄) :
    1 - ((1 - μ.real A₁) + (1 - μ.real A₂) + (1 - μ.real A₃) + (1 - μ.real A₄)) ≤
      μ.real (A₁ ∩ A₂ ∩ A₃ ∩ A₄) := by
  have h12 := prob_inter_compl_le μ A₁ A₂ h1 h2
  have h123 := prob_inter_compl_le μ (A₁ ∩ A₂) A₃ (h1.inter h2) h3
  have h1234 := prob_inter_compl_le μ (A₁ ∩ A₂ ∩ A₃) A₄ ((h1.inter h2).inter h3) h4
  linarith

/-- Filtered Phase-1 unpresented concentration (`#I' = (1 + o(1)) * #I`): for any family of
strategies `σ` and any `ε > 0`, with high probability
`|(#I' : ℝ) - (#I : ℝ)| ≤ ε * (#I : ℝ)`. -/
theorem claim_phaseOneGoodUnpresented_card_whp (σ : ∀ n, OfflineStrategy n (onLowerRounds n))
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | |(#(phaseOneGoodUnpresented (σ n) u) : ℝ) - (#(phaseOneUnpresented u) : ℝ)| ≤
          ε * (#(phaseOneUnpresented u) : ℝ)})
      Filter.atTop (nhds 1) := by
  let p₁ : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
    {u | ∀ τ : OfflineStrategy n (onLowerRounds n),
      (#(edgeCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
            (phaseOneUnpresented u)) +
          #(closedCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
            (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2}
  let pI : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
    {u | Real.log (n : ℝ) ^ 3 / 4 ≤ (#(phaseOneUnpresented u) : ℝ) ∧
      (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3}
  have hp₁_lim : Filter.Tendsto p₁ Filter.atTop (nhds 1) :=
    claim_phaseOne_edge_add_closed_uniform_whp
  have hpI_lim : Filter.Tendsto pI Filter.atTop (nhds 1) :=
    phaseOneUnpresented_card_bounds_whp
  have hlow_lim : Filter.Tendsto (fun n ↦ 1 - ((1 - p₁ n) + (1 - pI n)))
      Filter.atTop (nhds 1) := by
    have hsub1 : Filter.Tendsto (fun n ↦ 1 - p₁ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp₁_lim
    have hsub2 : Filter.Tendsto (fun n ↦ 1 - pI n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpI_lim
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsub1.add hsub2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_div_log_zero.eventually
        (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 28)))] with n _hn hlog hll hrat
    let _ : NeZero n := ⟨by omega⟩
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    let A : Set (Fin (onLowerRounds n) → Fin n) :=
      {u | ∀ τ : OfflineStrategy n (onLowerRounds n),
        (#(edgeCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
              (phaseOneUnpresented u)) +
            #(closedCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
              (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2}
    let B : Set (Fin (onLowerRounds n) → Fin n) :=
      {u | Real.log (n : ℝ) ^ 3 / 4 ≤ (#(phaseOneUnpresented u) : ℝ) ∧
        (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3}
    have hAB : A ∩ B ⊆ {u | |(#(phaseOneGoodUnpresented (σ n) u) : ℝ) -
        (#(phaseOneUnpresented u) : ℝ)| ≤ ε * (#(phaseOneUnpresented u) : ℝ)} := by
      rintro u ⟨huA, huB⟩
      simp only [Set.mem_ofPred_eq] at huA huB ⊢
      have hsdiff := phaseOneSdiff_card_bound_of_events (σ n) u hllpos (huA (σ n))
      have hsub := phaseOneGoodUnpresented_subset (σ n) u
      have hcard_le : #(phaseOneGoodUnpresented (σ n) u) ≤ #(phaseOneUnpresented u) :=
        card_le_card hsub
      have hdiff_eq : |(#(phaseOneGoodUnpresented (σ n) u) : ℝ) -
          (#(phaseOneUnpresented u) : ℝ)| =
          (#(phaseOneUnpresented u \ phaseOneGoodUnpresented (σ n) u) : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hcard_le, abs_sub_comm, abs_of_nonneg]
        linarith [show (#(phaseOneGoodUnpresented (σ n) u) : ℝ) ≤ (#(phaseOneUnpresented u) : ℝ)
          from Nat.cast_le.mpr hcard_le]
      rw [hdiff_eq]
      have hll_le : 7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) ≤
          ε * (Real.log (n : ℝ) ^ 3 / 4) := by
        have := (div_lt_iff₀ hlogpos).mp hrat
        nlinarith [sq_nonneg (Real.log (n : ℝ))]
      exact hsdiff.trans (hll_le.trans (mul_le_mul_of_nonneg_left huB.1 hε.le))
    have hprob_inter := prob_inter_compl_le (semiRandomMeasure n (onLowerRounds n)) A B
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    exact hprob_inter.trans (measureReal_mono hAB)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `σ`-uniform Phase-2 survival concentration of `J' = phaseTwoGoodUnpresented σ u`: for every
`ε > 0`, there exists a sequence `p₂ → 1` independent of `σ` such that eventually, for *every*
online strategy `σ`, with probability at least `p₂ n` simultaneously `#J'` concentrates within
relative error `ε` of `log n * (log (log n))³` and `#J`, while `#I ≤ 3 * (log n)³`. -/
theorem phaseTwoGoodUnpresented_uniform_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ p₂ : ℕ → ℝ, Filter.Tendsto p₂ Filter.atTop (nhds 1) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ σ : OfflineStrategy n (onLowerRounds n),
        IsOnlineStrategy σ →
          p₂ n ≤ (semiRandomMeasure n (onLowerRounds n)).real
            {u | |(#(phaseTwoGoodUnpresented σ u) : ℝ) -
                  Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3| ≤
                ε * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3) ∧
              |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| ≤
                ε * (unpresentedCount u : ℝ) ∧
              (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3} := by
  let δ := min (ε / 4) (1 / 4)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  let p₁ : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
    {u | ∀ τ : OfflineStrategy n (onLowerRounds n),
      (#(edgeCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
            (phaseOneUnpresented u)) +
          #(closedCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
            (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2}
  have hp₁_lim : Filter.Tendsto p₁ Filter.atTop (nhds 1) :=
    claim_phaseOne_edge_add_closed_uniform_whp
  let pJ : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
    {u | |(unpresentedCount u : ℝ) - (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))| ≤
      δ * ((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)))}
  have hpJ_lim : Filter.Tendsto pJ Filter.atTop (nhds 1) :=
    coupon_collector_unpresented_whp onLowerRounds onLowerRounds_div_sub_log_tendsto_atBot δ hδpos
  let pI : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
    {u | Real.log (n : ℝ) ^ 3 / 4 ≤ (#(phaseOneUnpresented u) : ℝ) ∧
      (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3}
  have hpI_lim : Filter.Tendsto pI Filter.atTop (nhds 1) :=
    phaseOneUnpresented_card_bounds_whp
  let err : ℕ → ℝ := fun n ↦ 14 * Real.log (Real.log (n : ℝ)) / (δ * Real.log (n : ℝ))
  have herr_lim : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ (14 / δ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        Filter.atTop (nhds ((14 / δ) * 0)) :=
      (tendsto_const_nhds (x := 14 / δ)).mul tendsto_log_log_div_log_zero
    simpa [err, mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  let p₂ : ℕ → ℝ := fun n ↦ 1 - ((1 - p₁ n) + (1 - pJ n) + (1 - pI n) + err n)
  have hp₂_lim : Filter.Tendsto p₂ Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n ↦ 1 - p₁ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp₁_lim
    have h2 : Filter.Tendsto (fun n ↦ 1 - pJ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpJ_lim
    have h3 : Filter.Tendsto (fun n ↦ 1 - pI n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpI_lim
    simpa [p₂] using (tendsto_const_nhds (x := (1 : ℝ))).sub (((h1.add h2).add h3).add herr_lim)
  refine ⟨p₂, hp₂_lim, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), onPhaseOneRounds_le_onLowerRounds,
    exp_neg_onLowerRounds_div_tendsto_one.eventually (Metric.closedBall_mem_nhds 1 hδpos),
    exp_neg_sub_phaseOne_div_le,
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with
      n _hm₁ hm hJrat hsurv hlog hll σ hσ
  let _ : NeZero n := ⟨by omega⟩
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  let M_T : ℝ := Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3
  have hMT_pos : 0 < M_T := mul_pos hlogpos (pow_pos hllpos 3)
  let A₁ : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | ∀ τ : OfflineStrategy n (onLowerRounds n),
      (#(edgeCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
            (phaseOneUnpresented u)) +
          #(closedCrossPairs (processGraphPrefix τ u (onPhaseOneRounds n))
            (phaseOneUnpresented u)) : ℝ) ≤ 7 * (n : ℝ) * Real.log (n : ℝ) ^ 2}
  let A_J : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | |(unpresentedCount u : ℝ) - (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))| ≤
      δ * ((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)))}
  let A_I : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | Real.log (n : ℝ) ^ 3 / 4 ≤ (#(phaseOneUnpresented u) : ℝ) ∧
      (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3}
  let Bset := prefixBadSet hm σ
  let A_surv : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | (#(unpresentedSet u ∩ Bset (restrictPrefix hm u)) : ℝ) < δ * M_T}
  have hsurv_markov : 1 - err n ≤ (semiRandomMeasure n (onLowerRounds n)).real A_surv := by
    have hcompl : A_surv =
        {u | δ * M_T ≤ (#(unpresentedSet u ∩ Bset (restrictPrefix hm u)) : ℝ)}ᶜ := by
      ext u; simp [A_surv, not_le]
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have hm_le := local_markov_le (n := n) (m := onLowerRounds n)
      (f := fun u ↦ (#(unpresentedSet u ∩ Bset (restrictPrefix hm u)) : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) (mul_pos hδpos hMT_pos)
    rw [expect_card_unpresentedSet_inter_prefix hm Bset
      (fun u₁ ↦ prefixBadSet_subset_unpresentedSet hm σ u₁)] at hm_le
    have hB_int : ∫ u₁, (#(Bset u₁) : ℝ) ∂(semiRandomMeasure n (onPhaseOneRounds n)) ≤
        7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) := by
      calc ∫ u₁, (#(Bset u₁) : ℝ) ∂(semiRandomMeasure n (onPhaseOneRounds n))
          ≤ ∫ _u₁, (7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)))
            ∂(semiRandomMeasure n (onPhaseOneRounds n)) :=
          integral_mono Integrable.of_finite Integrable.of_finite
            (fun u₁ ↦ card_prefixBadSet_le hm σ u₁ hllpos.le)
        _ = 7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) := by
          rw [integral_const, probReal_univ, one_smul]
    have hnum_le :
        (1 - 1 / (n : ℝ)) ^ (onLowerRounds n - onPhaseOneRounds n) *
            ∫ u₁, (#(Bset u₁) : ℝ) ∂(semiRandomMeasure n (onPhaseOneRounds n)) ≤
          (2 * Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2) *
            (7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul hsurv hB_int (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hllpos.le 3)) (sq_nonneg _))
    have hratio_le :
        ((1 - 1 / (n : ℝ)) ^ (onLowerRounds n - onPhaseOneRounds n) *
            ∫ u₁, (#(Bset u₁) : ℝ) ∂(semiRandomMeasure n (onPhaseOneRounds n))) / (δ * M_T) ≤
          err n := by
      have hdiv := div_le_div_of_nonneg_right hnum_le (mul_pos hδpos hMT_pos).le
      have halg : (2 * Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ) ^ 2) *
            (7 * Real.log (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ))) / (δ * M_T) = err n := by
        dsimp [M_T, err]; field_simp [hlogpos.ne', hllpos.ne', hδpos.ne']; ring
      exact hdiv.trans_eq halg
    linarith [hm_le.trans hratio_le]
  have hM_approx : |(n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) - M_T| ≤ δ * M_T := by
    change |((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))) / M_T - 1| ≤ δ at hJrat
    have hdiv_eq : ((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))) / M_T - 1 =
        ((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) - M_T) / M_T := by
      field_simp [hMT_pos.ne']
    rwa [hdiv_eq, abs_div, abs_of_pos hMT_pos, div_le_iff₀ hMT_pos] at hJrat
  have hsub_ev : A₁ ∩ A_J ∩ A_I ∩ A_surv ⊆
      {u | |(#(phaseTwoGoodUnpresented σ u) : ℝ) - M_T| ≤ ε * M_T ∧
        |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| ≤
          ε * (unpresentedCount u : ℝ) ∧
        (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3} := by
    rintro u ⟨⟨⟨hu1, huJ⟩, huI⟩, huS⟩
    simp only [Set.mem_ofPred_eq, A₁, A_J, A_I, A_surv] at hu1 huJ huI huS ⊢
    have hB_eq : phaseOneUnpresented u \ phaseOneGoodUnpresented σ u =
        Bset (restrictPrefix hm u) :=
      phaseOneSdiff_eq_prefixBadSet hm hσ u
        (phaseOneSdiff_card_bound_of_events σ u hllpos (hu1 σ))
    have hJ_sdiff_eq :
        unpresentedSet u \ phaseTwoGoodUnpresented σ u =
          unpresentedSet u ∩ Bset (restrictPrefix hm u) := by
      rw [phaseTwoGoodUnpresented_def, ← hB_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      refine ⟨fun ⟨hxJ, hxnot⟩ ↦ ⟨hxJ, ?_, fun hxI' ↦ hxnot ⟨hxJ, hxI'⟩⟩,
        fun ⟨hxJ, _, hxnotI'⟩ ↦ ⟨hxJ, fun h ↦ hxnotI' h.2⟩⟩
      rw [phaseOneUnpresented_def]
      exact unpresentedSetPrefix_anti u hm (by simpa only [unpresentedSetPrefix_self] using hxJ)
    have hJ'_sub := phaseTwoGoodUnpresented_subset_unpresentedSet σ u
    have hJ_diff : |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| ≤ δ * M_T := by
      have hcard_le := card_le_card hJ'_sub
      have hcast : (#(unpresentedSet u) : ℝ) - (#(phaseTwoGoodUnpresented σ u) : ℝ) =
          (#(unpresentedSet u \ phaseTwoGoodUnpresented σ u) : ℝ) := by
        rw [Finset.card_sdiff_of_subset hJ'_sub, Nat.cast_sub hcard_le]
      rw [unpresentedCount_def, abs_sub_comm, abs_of_nonneg (by
        linarith [show (#(phaseTwoGoodUnpresented σ u) : ℝ) ≤ (#(unpresentedSet u) : ℝ) from
          Nat.cast_le.mpr hcard_le]), hcast, hJ_sdiff_eq]
      exact huS.le
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
    have hM_le : (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) ≤ (1 + δ) * M_T := by
      linarith [(abs_sub_le_iff.mp hM_approx).1]
    have hM_ge : (1 - δ) * M_T ≤ (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) := by
      linarith [(abs_sub_le_iff.mp hM_approx).2]
    have hJ_bound :
        |(unpresentedCount u : ℝ) - (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))| ≤
          δ * ((1 + δ) * M_T) :=
      huJ.trans (mul_le_mul_of_nonneg_left hM_le hδpos.le)
    have hJ_ge : (1 / 2 : ℝ) * M_T ≤ (unpresentedCount u : ℝ) := by
      have hlo := (abs_sub_le_iff.mp huJ).2
      nlinarith
    have htri :
        |(#(phaseTwoGoodUnpresented σ u) : ℝ) - M_T| ≤
          |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| +
            (|(unpresentedCount u : ℝ) - (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ))| +
              |(n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) - M_T|) := by
      have h1 := abs_add_le
          ((#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ))
          ((unpresentedCount u : ℝ) - M_T)
      have h2 := abs_add_le
          ((unpresentedCount u : ℝ) - (n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)))
          ((n : ℝ) * Real.exp (-(onLowerRounds n : ℝ) / (n : ℝ)) - M_T)
      simp only [sub_add_sub_cancel] at h1 h2
      linarith
    have hfinal : |(#(phaseTwoGoodUnpresented σ u) : ℝ) - M_T| ≤ ε * M_T := by
      calc |(#(phaseTwoGoodUnpresented σ u) : ℝ) - M_T|
          ≤ δ * M_T + (δ * ((1 + δ) * M_T) + δ * M_T) := by linarith
        _ ≤ ε * M_T := by nlinarith
    have hJ_rel : |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| ≤
        ε * (unpresentedCount u : ℝ) := by
      calc |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)|
          ≤ δ * M_T := hJ_diff
        _ ≤ (ε / 2) * M_T := by nlinarith
        _ ≤ ε * (unpresentedCount u : ℝ) := by nlinarith
    exact ⟨hfinal, hJ_rel, huI.2⟩
  have hprob4 := prob_inter4_compl_le (semiRandomMeasure n (onLowerRounds n)) A₁ A_J A_I A_surv
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  have hfin := hprob4.trans (measureReal_mono hsub_ev)
  have hp1_eq : p₁ n = (semiRandomMeasure n (onLowerRounds n)).real A₁ := rfl
  have hpJ_eq : pJ n = (semiRandomMeasure n (onLowerRounds n)).real A_J := rfl
  have hpI_eq : pI n = (semiRandomMeasure n (onLowerRounds n)).real A_I := rfl
  change p₂ n ≤ (semiRandomMeasure n (onLowerRounds n)).real
    {u | |(#(phaseTwoGoodUnpresented σ u) : ℝ) - M_T| ≤ ε * M_T ∧
      |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| ≤
        ε * (unpresentedCount u : ℝ) ∧
      (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3}
  linarith [hfin, hp1_eq, hpJ_eq, hpI_eq, hsurv_markov]

/-- Phase-2 survival relative to `#J` (`#J' = (1 + o(1)) * #J`): for any family of online
strategies `σ` and any `ε > 0`, with high probability
`|(#J' : ℝ) - (unpresentedCount u : ℝ)| ≤ ε * (unpresentedCount u : ℝ)`. -/
theorem phaseTwoGoodUnpresented_card_approx_unpresented_whp
    (σ : ∀ n, OfflineStrategy n (onLowerRounds n)) (hσ : ∀ n, IsOnlineStrategy (σ n))
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | |(#(phaseTwoGoodUnpresented (σ n) u) : ℝ) - (unpresentedCount u : ℝ)| ≤
          ε * (unpresentedCount u : ℝ)})
      Filter.atTop (nhds 1) := by
  obtain ⟨p₂, hp₂_lim, hp₂_ev⟩ := phaseTwoGoodUnpresented_uniform_bound ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp₂_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hp₂_ev] with n hn h
    let _ : NeZero n := ⟨by omega⟩
    exact (h (σ n) (hσ n)).trans (measureReal_mono fun _ hu ↦ hu.2.1)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Phase-2 survival scale (`#J' = (1 + o(1)) * log n * (log (log n))³`): for any family of online
strategies `σ` and any `ε > 0`, with high probability `#J'` concentrates within relative error `ε`
of `log n * (log (log n))³`. -/
theorem phaseTwoGoodUnpresented_card_whp
    (σ : ∀ n, OfflineStrategy n (onLowerRounds n)) (hσ : ∀ n, IsOnlineStrategy (σ n))
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | |(#(phaseTwoGoodUnpresented (σ n) u) : ℝ) -
              Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3| ≤
            ε * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3)})
      Filter.atTop (nhds 1) := by
  obtain ⟨p₂, hp₂_lim, hp₂_ev⟩ := phaseTwoGoodUnpresented_uniform_bound ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp₂_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hp₂_ev] with n hn h
    let _ : NeZero n := ⟨by omega⟩
    exact (h (σ n) (hσ n)).trans (measureReal_mono fun _ hu ↦ hu.1)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end PhaseConcentration

end Papers.arxiv_2608_14687
