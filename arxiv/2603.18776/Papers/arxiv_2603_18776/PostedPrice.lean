module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Nicholas Brendle, Joel T.
   Johnson, David Starobinski, "Physics-grounded Mechanism Design for Spectrum Sharing between
   Passive and Active Users", arXiv:2603.18776, https://arxiv.org/abs/2603.18776v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubmodularCover
public import Papers.arxiv_2603_18776.SubmodularUtility

import Mathlib.Tactic.Linarith

/-!
# Greedy Posted-Price Procurement Protocol (`arXiv:2603.18776v1`, Section V-C)

Formalization of Section V-C (*Phase III: Greedy Posted-Price Algorithm*, Eq. (17) and the
repaired Wolsey logarithmic approximation bounds) of Jiguang Yu, Nicholas Brendle, Joel T.
Johnson, and David Starobinski, *"Physics-grounded Mechanism Design for Spectrum Sharing between
Passive and Active Users"* (`arXiv:2603.18776v1`), proved under standard Lean axioms.

## Repaired Multi-Product Submodular Cover Formulation

In Section V-B and Section V-C of `arXiv:2603.18776v1`, the discrete procurement problem is
reduced to covering the scalar target
`Γ = ∑ k, λ_k (Var[ŷ_k](∅) - ε_k^2)` under the untruncated weighted variance reduction
`F(S) = ∑ k, λ_k (Var[ŷ_k](∅) - Var[ŷ_k](S))`, and the greedy approximation theorem states
`C(S_greedy) ≤ (1 + ln(max_x Δ_F(x | ∅) / Δ_min)) C(S^*)`. Three statement discrepancies arise in
that unadjusted formulation (with concrete counterexamples proved in
`PostedPriceCounterexamples.lean`):

1. **Multi-product feasibility equivalence (`K ≥ 2`)**: when there are multiple geophysical
   products `k : K`, the single scalar inequality `Γ ≤ F(S)` only bounds the `λ`-weighted sum of
   product variances and does not enforce `Var[ŷ_k](S) ≤ ε_k^2` for each product `k` separately.
   Defining the per-product target-truncated utility
   `F̃(S) = ∑ k, λ_k min(Var[ŷ_k](∅) - Var[ŷ_k](S), Var[ŷ_k](∅) - ε_k^2)` preserves the
   polymatroid rank property (`IsPolymatroidFn`) and restores the exact equivalence
   `F̃(S) = Γ ↔ Γ ≤ F̃(S) ↔ sys.IsFeasibleAlloc S` whenever `∀ k, 0 < λ_k`
   (`RadiometerSystem.truncatedUtility_eq_target_iff_isFeasibleAlloc`).
2. **Target truncation before greedy selection**: running greedy selection on the untruncated
   utility `F` instead of `F̃` can select an expensive tile whose excess variance reduction above
   `Γ` is wasted, violating Wolsey's logarithmic bound even for `K = 1`.
3. **Optimal cover cardinality inside the logarithm**: Wolsey's bound gives
   `C(S_greedy) ≤ (1 + ln(Γ / Δ_min)) C(S^*)`. By subadditivity of `F̃`, `Γ ≤ |S^*| · Δ_max`
   where `Δ_max = max_x F̃({x})`. When `Γ ≤ Δ_max` (for instance, when a singleton allocation is
   feasible), `ln(Γ / Δ_min) ≤ ln(Δ_max / Δ_min)` recovers the single-tile ratio bound; in
   general (`|S^*| ≥ 2`), the factor `|S^*|` inside `ln(|S^*| · Δ_max / Δ_min)` cannot be omitted.

## Main declarations

1. **Phase III — Per-product target-truncated utility and Wolsey approximation bounds**:
   - `RadiometerSystem.truncatedUtility`, `RadiometerSystem.targetUtility`,
     `RadiometerSystem.truncatedUtility_isPolymatroidFn`,
     `RadiometerSystem.truncatedUtility_eq_target_iff_isFeasibleAlloc`,
     `RadiometerSystem.target_le_truncatedUtility_iff_isFeasibleAlloc`.
   - `RadiometerSystem.greedyPostedPriceList`, `RadiometerSystem.greedyPostedPriceSet`,
     `RadiometerSystem.isGreedyCoverRun_greedyPostedPriceList`,
     `RadiometerSystem.isFeasibleAlloc_greedyPostedPriceSet`,
     `RadiometerSystem.univ_nonempty_of_mem_feasibleAllocs`,
     `RadiometerSystem.greedyRun_index_nonempty`.
   - `RadiometerSystem.greedyPostedPrice_cost_le`,
     `RadiometerSystem.greedyPostedPriceSet_cost_le`,
     `RadiometerSystem.greedyPostedPrice_cost_le_of_le_maxInit`,
     `RadiometerSystem.greedyPostedPrice_cost_le_of_singleton_feasible`,
     `RadiometerSystem.greedyPostedPrice_cost_le_card_mul_maxInit`,
     `RadiometerSystem.greedyPostedPriceSet_cost_le_card_mul_maxInit`.
2. **AMSR-2 benchmark verification**:
   - `Papers.arxiv_2603_18776.amsr2_targetUtility_pos`,
     `Papers.arxiv_2603_18776.amsr2_greedyPostedPriceSet_feasible`,
     `Papers.arxiv_2603_18776.amsr2_greedyPostedPriceSet_cost_le`.

## Source correspondence

Corresponds to Section V-C (`\label{sec:posted-price}`, `\eqref{eq:greedy-ratio}`, and Theorem V.1)
of `techreport.tex` (`arXiv:2603.18776v1`).

## Formalization Notes

In `arXiv:2603.18776v1`, Section V-B (target `Γ`) and Section V-C (Theorem V.1 greedy approximation
bound) omit per-product target truncation and the optimal cover cardinality `|S^*|` inside the
logarithmic factor; see `PostedPriceCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

namespace RadiometerSystem

/-! ### 1. Phase III: Per-Product Target-Truncated Utility and Greedy Posted-Price Protocol -/

section PhaseIII

variable {J K Ω : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]

/-- Per-product target-truncated discrete utility
`F̃(S) = ∑ k, λ_k min(Var[ŷ_k](∅) - Var[ŷ_k](S), Var[ŷ_k](∅) - ε_k^2)`, reducing simultaneous
multi-product mission accuracy constraints to a single polymatroid cover threshold. -/
noncomputable def truncatedUtility (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (S : Finset Ω) : ℝ :=
  Optimization.sumTruncateSetFn Finset.univ lam
    (fun k A ↦ sys.retrievalVar ∅ k - sys.retrievalVar A k)
    (fun k ↦ sys.retrievalVar ∅ k - sys.maxRmse k ^ 2) S

/-- Definitional unfolding of `truncatedUtility`. -/
theorem truncatedUtility_def (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (S : Finset Ω) :
    sys.truncatedUtility lam S =
      Optimization.sumTruncateSetFn Finset.univ lam
        (fun k A ↦ sys.retrievalVar ∅ k - sys.retrievalVar A k)
        (fun k ↦ sys.retrievalVar ∅ k - sys.maxRmse k ^ 2) S :=
  rfl

/-- Target utility threshold `Γ = ∑ k, λ_k (Var[ŷ_k](∅) - ε_k^2)` corresponding to satisfying
every product's accuracy requirement `Var[ŷ_k](S) ≤ ε_k^2`. -/
noncomputable def targetUtility (sys : RadiometerSystem J K Ω) (lam : K → ℝ) : ℝ :=
  ∑ k : K, lam k * (sys.retrievalVar ∅ k - sys.maxRmse k ^ 2)

/-- Definitional unfolding of `targetUtility`. -/
theorem targetUtility_def (sys : RadiometerSystem J K Ω) (lam : K → ℝ) :
    sys.targetUtility lam = ∑ k : K, lam k * (sys.retrievalVar ∅ k - sys.maxRmse k ^ 2) :=
  rfl

private lemma isPolymatroidFn_productReduction (sys : RadiometerSystem J K Ω) (k : K) :
    IsPolymatroidFn (fun A : Finset Ω ↦ sys.retrievalVar ∅ k - sys.retrievalVar A k) := by
  have hsingle : (fun A : Finset Ω ↦ sys.retrievalVar ∅ k - sys.retrievalVar A k) =
      sys.discreteUtility (Pi.single k (1 : ℝ)) := by
    ext A
    simp [discreteUtility_def, Pi.single_apply]
  rw [hsingle]
  refine sys.discreteUtility_isPolymatroidFn fun k' ↦ ?_
  by_cases hk' : k' = k
  · subst hk'; simp
  · simp [hk']

/-- Under non-negative weights `∀ k, 0 ≤ lam k` and baseline error bounds
`∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k`, `sys.truncatedUtility lam` is a polymatroid rank
function (`IsPolymatroidFn`). -/
theorem truncatedUtility_isPolymatroidFn (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k) :
    IsPolymatroidFn (sys.truncatedUtility lam) := by
  have hfun : sys.truncatedUtility lam =
      Optimization.sumTruncateSetFn Finset.univ lam
        (fun k A ↦ sys.retrievalVar ∅ k - sys.retrievalVar A k)
        (fun k ↦ sys.retrievalVar ∅ k - sys.maxRmse k ^ 2) :=
    funext (sys.truncatedUtility_def lam)
  rw [hfun]
  refine Optimization.isPolymatroidFn_sumTruncateSetFn Finset.univ lam _ _ fun k _ ↦ ?_
  exact ⟨hlam k, sys.isPolymatroidFn_productReduction k, sub_nonneg.mpr (hbase k)⟩

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, `sys.truncatedUtility lam S` is bounded above by
`sys.targetUtility lam`. -/
theorem truncatedUtility_le_targetUtility (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (S : Finset Ω) :
    sys.truncatedUtility lam S ≤ sys.targetUtility lam := by
  rw [truncatedUtility_def, targetUtility_def]
  exact Optimization.sumTruncateSetFn_le Finset.univ lam _ _ (fun k _ ↦ hlam k) S

/-- Truncating `sys.truncatedUtility lam` again at `sys.targetUtility lam` is a no-op whenever
`∀ k, 0 ≤ lam k`. -/
@[simp]
theorem truncateSetFn_truncatedUtility_eq (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    Optimization.truncateSetFn (sys.truncatedUtility lam) (sys.targetUtility lam) =
      sys.truncatedUtility lam := by
  ext S
  exact Optimization.truncateSetFn_eq_self_of_le (sys.truncatedUtility_le_targetUtility hlam S)

/-- Under strictly positive multipliers `∀ k, 0 < lam k`, `sys.truncatedUtility lam S` attains
`sys.targetUtility lam` if and only if `S` is a feasible allocation (`sys.IsFeasibleAlloc S`). -/
theorem truncatedUtility_eq_target_iff_isFeasibleAlloc (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k) (S : Finset Ω) :
    sys.truncatedUtility lam S = sys.targetUtility lam ↔ sys.IsFeasibleAlloc S := by
  rw [truncatedUtility_def, targetUtility_def,
    Optimization.sumTruncateSetFn_eq_iff Finset.univ lam _ _ (fun k _ ↦ hlam k) S,
    isFeasibleAlloc_def]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    linarith
  · have hk := h k
    linarith

/-- Under strictly positive multipliers `∀ k, 0 < lam k`, covering the target utility
`sys.targetUtility lam ≤ sys.truncatedUtility lam S` is equivalent to `sys.IsFeasibleAlloc S`. -/
theorem target_le_truncatedUtility_iff_isFeasibleAlloc (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k) (S : Finset Ω) :
    sys.targetUtility lam ≤ sys.truncatedUtility lam S ↔ sys.IsFeasibleAlloc S := by
  rw [← sys.truncatedUtility_eq_target_iff_isFeasibleAlloc hlam S]
  exact ⟨fun h ↦ le_antisymm (sys.truncatedUtility_le_targetUtility (fun k ↦ (hlam k).le) S) h,
    fun h ↦ h.ge⟩

/-- Constructive greedy posted-price procurement trajectory selecting unselected tiles maximizing
the truncated-utility-to-price ratio `marginalReturn (sys.truncatedUtility lam) y S / price y`
until `sys.targetUtility lam ≤ sys.truncatedUtility lam S`. -/
noncomputable def greedyPostedPriceList (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (price : Ω → ℝ) : List Ω :=
  Optimization.greedyCoverList (sys.truncatedUtility lam) price (sys.targetUtility lam)

/-- Definitional unfolding of `greedyPostedPriceList`. -/
theorem greedyPostedPriceList_def (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (price : Ω → ℝ) :
    sys.greedyPostedPriceList lam price =
      Optimization.greedyCoverList (sys.truncatedUtility lam) price (sys.targetUtility lam) :=
  rfl

/-- Constructive greedy posted-price procurement set
`(sys.greedyPostedPriceList lam price).toFinset`. -/
noncomputable def greedyPostedPriceSet (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (price : Ω → ℝ) : Finset Ω :=
  Optimization.greedyCoverSet (sys.truncatedUtility lam) price (sys.targetUtility lam)

/-- Definitional unfolding of `greedyPostedPriceSet`. -/
theorem greedyPostedPriceSet_def (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (price : Ω → ℝ) :
    sys.greedyPostedPriceSet lam price = (sys.greedyPostedPriceList lam price).toFinset :=
  rfl

/-- Whenever `∀ k, 0 < lam k` and `Finset.univ` is feasible, `sys.greedyPostedPriceList lam price`
is a valid greedy cover run for `(sys.truncatedUtility lam, price, sys.targetUtility lam)`. -/
theorem isGreedyCoverRun_greedyPostedPriceList (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k) (price : Ω → ℝ)
    (huniv : sys.IsFeasibleAlloc Finset.univ) :
    Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam)
      (sys.greedyPostedPriceList lam price) := by
  rw [greedyPostedPriceList_def]
  exact Optimization.isGreedyCoverRun_greedyCoverList
    ((sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam Finset.univ).mpr huniv)

/-- Whenever `∀ k, 0 < lam k` and `Finset.univ` is feasible, `sys.greedyPostedPriceSet lam price`
satisfies all mission accuracy constraints (`sys.IsFeasibleAlloc`). -/
theorem isFeasibleAlloc_greedyPostedPriceSet (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k) (price : Ω → ℝ)
    (huniv : sys.IsFeasibleAlloc Finset.univ) :
    sys.IsFeasibleAlloc (sys.greedyPostedPriceSet lam price) := by
  rw [← sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam, greedyPostedPriceSet_def,
    greedyPostedPriceList_def, ← Optimization.greedyCoverSet_def]
  exact Optimization.cover_le_greedyCoverSet
    ((sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam Finset.univ).mpr huniv)

private lemma isGreedyCoverRun_truncate_truncatedUtility (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    {price : Ω → ℝ} {xs : List Ω}
    (hrun : Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam) xs) :
    Optimization.IsGreedyCoverRun
      (Optimization.truncateSetFn (sys.truncatedUtility lam) (sys.targetUtility lam))
      price (sys.targetUtility lam) xs := by
  simpa only [sys.truncateSetFn_truncatedUtility_eq (fun k ↦ (hlam k).le)] using hrun

private lemma inf'_marginalReturn_truncate_truncatedUtility (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k) (xs : List Ω)
    (hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty) :
    Finset.univ.inf' hlen
        (fun k : Fin xs.length ↦
          marginalReturn (Optimization.truncateSetFn (sys.truncatedUtility lam)
            (sys.targetUtility lam)) xs[k] (Optimization.greedyPrefix xs k)) =
      Finset.univ.inf' hlen
        (fun k : Fin xs.length ↦
          marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)) := by
  congr 1
  ext k
  rw [sys.truncateSetFn_truncatedUtility_eq (fun k ↦ (hlam k).le)]

private lemma sup'_singleton_truncate_truncatedUtility (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (huniv : (Finset.univ : Finset Ω).Nonempty) :
    Finset.univ.sup' huniv
        (fun x : Ω ↦ Optimization.truncateSetFn
          (sys.truncatedUtility lam) (sys.targetUtility lam) {x}) =
      Finset.univ.sup' huniv (fun x : Ω ↦ sys.truncatedUtility lam {x}) := by
  congr 1
  ext x
  rw [sys.truncateSetFn_truncatedUtility_eq (fun k ↦ (hlam k).le)]

/-- Whenever some allocation `S_opt` is feasible under strictly positive weights `∀ k, 0 < lam k`
and `0 < sys.targetUtility lam`, the tile ground set `Ω` is nonempty. -/
theorem univ_nonempty_of_mem_feasibleAllocs (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs) :
    (Finset.univ : Finset Ω).Nonempty :=
  Optimization.univ_nonempty_of_le_of_map_empty
    (sys.truncatedUtility_isPolymatroidFn (fun k ↦ (hlam k).le) hbase).map_empty hΓ
    ((sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam S_opt).mpr
      ((sys.mem_feasibleAllocs_iff S_opt).mp hopt))

/-- Any greedy cover run `xs` of `sys.truncatedUtility lam` under strictly positive weights
`∀ k, 0 < lam k`, baseline error bounds `∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k`, and
`0 < sys.targetUtility lam` has nonempty step index set `Fin xs.length`. -/
theorem greedyRun_index_nonempty (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} {xs : List Ω}
    (hrun : Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam) xs) :
    (Finset.univ : Finset (Fin xs.length)).Nonempty :=
  ⟨⟨0, Optimization.length_pos_of_isGreedyCoverRun
    (sys.truncatedUtility_isPolymatroidFn (fun k ↦ (hlam k).le) hbase).map_empty
    hΓ hrun⟩, Finset.mem_univ _⟩

/-- **Repaired Greedy Posted-Price Approximation Bound (`Γ / Δ_min` form)**: for strictly
positive dual weights `∀ k, 0 < lam k`, non-trivial initial error targets
`∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k` with `0 < sys.targetUtility lam`, positive posted
prices `∀ x, 0 < price x`, any greedy cover run `xs` of `sys.truncatedUtility lam`, and any
feasible allocation `S_opt ∈ sys.feasibleAllocs`,
`∑ x ∈ xs.toFinset, price x ≤`
`(1 + Real.log (sys.targetUtility lam / Δ_min)) * ∑ x ∈ S_opt, price x`. -/
theorem greedyPostedPrice_cost_le (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} (hp : ∀ x, 0 < price x)
    {xs : List Ω}
    (hrun : Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam) xs)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs) :
    let Δ_min := Finset.univ.inf' (sys.greedyRun_index_nonempty hlam hbase hΓ hrun) fun k ↦
      marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)
    ∑ x ∈ xs.toFinset, price x ≤
      (1 + Real.log (sys.targetUtility lam / Δ_min)) * ∑ x ∈ S_opt, price x := by
  intro Δ_min
  set hlen := sys.greedyRun_index_nonempty hlam hbase hΓ hrun
  have hf := sys.truncatedUtility_isPolymatroidFn (fun k ↦ (hlam k).le) hbase
  have hopt_le := (sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam S_opt).mpr
    ((sys.mem_feasibleAllocs_iff S_opt).mp hopt)
  have hrun' := sys.isGreedyCoverRun_truncate_truncatedUtility hlam hrun
  have hbound := Optimization.wolsey_greedy_cover_cost_le hf hp hΓ hrun' hopt_le
  change ∑ x ∈ xs.toFinset, price x ≤
    (1 + Real.log (sys.targetUtility lam / Finset.univ.inf' hlen _)) * ∑ x ∈ S_opt, price x
    at hbound
  rwa [sys.inf'_marginalReturn_truncate_truncatedUtility hlam xs hlen] at hbound

/-- Constructive specialization of `greedyPostedPrice_cost_le` to `sys.greedyPostedPriceSet`. -/
theorem greedyPostedPriceSet_cost_le (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} (hp : ∀ x, 0 < price x)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs) :
    let xs := sys.greedyPostedPriceList lam price
    let hrun := sys.isGreedyCoverRun_greedyPostedPriceList hlam price
      (((sys.mem_feasibleAllocs_iff S_opt).mp hopt).mono (Finset.subset_univ S_opt))
    let Δ_min := Finset.univ.inf' (sys.greedyRun_index_nonempty hlam hbase hΓ hrun) fun k ↦
      marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)
    ∑ x ∈ sys.greedyPostedPriceSet lam price, price x ≤
      (1 + Real.log (sys.targetUtility lam / Δ_min)) * ∑ x ∈ S_opt, price x :=
  sys.greedyPostedPrice_cost_le hlam hbase hΓ hp
    (sys.isGreedyCoverRun_greedyPostedPriceList hlam price
      (((sys.mem_feasibleAllocs_iff S_opt).mp hopt).mono (Finset.subset_univ S_opt))) hopt

/-- **Repaired Greedy Posted-Price Approximation Bound (`Δ_max / Δ_min` form when `Γ ≤ Δ_max`)**:
when `sys.targetUtility lam ≤ Δ_max` where `Δ_max = max_{x} sys.truncatedUtility lam {x}`, the
greedy cost satisfies
`∑ x ∈ xs.toFinset, price x ≤ (1 + Real.log (Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x`. -/
theorem greedyPostedPrice_cost_le_of_le_maxInit (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} (hp : ∀ x, 0 < price x)
    {xs : List Ω}
    (hrun : Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam) xs)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs)
    (hΓ_le : sys.targetUtility lam ≤
      Finset.univ.sup' (sys.univ_nonempty_of_mem_feasibleAllocs hlam hbase hΓ hopt)
        (fun x : Ω ↦ sys.truncatedUtility lam {x})) :
    let Δ_min := Finset.univ.inf' (sys.greedyRun_index_nonempty hlam hbase hΓ hrun) fun k ↦
      marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)
    let Δ_max := Finset.univ.sup' (sys.univ_nonempty_of_mem_feasibleAllocs hlam hbase hΓ hopt)
      fun x ↦ sys.truncatedUtility lam {x}
    ∑ x ∈ xs.toFinset, price x ≤
      (1 + Real.log (Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x := by
  intro Δ_min Δ_max
  set hlen := sys.greedyRun_index_nonempty hlam hbase hΓ hrun
  set huniv := sys.univ_nonempty_of_mem_feasibleAllocs hlam hbase hΓ hopt
  have hf := sys.truncatedUtility_isPolymatroidFn (fun k ↦ (hlam k).le) hbase
  have hopt_le := (sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam S_opt).mpr
    ((sys.mem_feasibleAllocs_iff S_opt).mp hopt)
  have hrun' := sys.isGreedyCoverRun_truncate_truncatedUtility hlam hrun
  have hΓ_le' : sys.targetUtility lam ≤
      Finset.univ.sup' huniv
        (fun x : Ω ↦ Optimization.truncateSetFn
          (sys.truncatedUtility lam) (sys.targetUtility lam) {x}) := by
    rw [sys.sup'_singleton_truncate_truncatedUtility hlam huniv]
    exact hΓ_le
  have hbound := Optimization.wolsey_greedy_cover_cost_le_of_le_maxInit
    hf hp hΓ hrun' hopt_le hΓ_le'
  change ∑ x ∈ xs.toFinset, price x ≤
    (1 + Real.log (Finset.univ.sup' huniv _ / Finset.univ.inf' hlen _)) * ∑ x ∈ S_opt, price x
    at hbound
  rwa [sys.inf'_marginalReturn_truncate_truncatedUtility hlam xs hlen,
    sys.sup'_singleton_truncate_truncatedUtility hlam huniv] at hbound

/-- When some singleton tile allocation `{x₀}` is feasible (`{x₀} ∈ sys.feasibleAllocs`), the
single-tile logarithmic bound `1 + Real.log (Δ_max / Δ_min)` holds for any feasible `S_opt`. -/
theorem greedyPostedPrice_cost_le_of_singleton_feasible (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} (hp : ∀ x, 0 < price x)
    {xs : List Ω}
    (hrun : Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam) xs)
    {x₀ : Ω} (hx₀ : ({x₀} : Finset Ω) ∈ sys.feasibleAllocs)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs) :
    let Δ_min := Finset.univ.inf' (sys.greedyRun_index_nonempty hlam hbase hΓ hrun) fun k ↦
      marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)
    let Δ_max := Finset.univ.sup' (⟨x₀, Finset.mem_univ x₀⟩ : (Finset.univ : Finset Ω).Nonempty)
      fun x ↦ sys.truncatedUtility lam {x}
    ∑ x ∈ xs.toFinset, price x ≤
      (1 + Real.log (Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x := by
  intro Δ_min Δ_max
  have hx₀_le : sys.targetUtility lam ≤ sys.truncatedUtility lam {x₀} :=
    (sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam {x₀}).mpr
      ((sys.mem_feasibleAllocs_iff {x₀}).mp hx₀)
  have hΓ_le : sys.targetUtility lam ≤ Δ_max :=
    hx₀_le.trans (Finset.le_sup' (fun x : Ω ↦ sys.truncatedUtility lam {x}) (Finset.mem_univ x₀))
  exact sys.greedyPostedPrice_cost_le_of_le_maxInit hlam hbase hΓ hp hrun hopt hΓ_le

/-- **General Repaired Greedy Posted-Price Approximation Bound
(`S_opt.card * Δ_max / Δ_min` form)**:
for any feasible optimal allocation `S_opt ∈ sys.feasibleAllocs`,
`∑ x ∈ xs.toFinset, price x ≤`
`(1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x`,
where `Δ_max = max_{x} sys.truncatedUtility lam {x}` and `Δ_min` is the minimum step gain. -/
theorem greedyPostedPrice_cost_le_card_mul_maxInit (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} (hp : ∀ x, 0 < price x)
    {xs : List Ω}
    (hrun : Optimization.IsGreedyCoverRun
      (sys.truncatedUtility lam) price (sys.targetUtility lam) xs)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs) :
    let Δ_min := Finset.univ.inf' (sys.greedyRun_index_nonempty hlam hbase hΓ hrun) fun k ↦
      marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)
    let Δ_max := Finset.univ.sup' (sys.univ_nonempty_of_mem_feasibleAllocs hlam hbase hΓ hopt)
      fun x ↦ sys.truncatedUtility lam {x}
    ∑ x ∈ xs.toFinset, price x ≤
      (1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x := by
  intro Δ_min Δ_max
  set hlen := sys.greedyRun_index_nonempty hlam hbase hΓ hrun
  set huniv := sys.univ_nonempty_of_mem_feasibleAllocs hlam hbase hΓ hopt
  have hf := sys.truncatedUtility_isPolymatroidFn (fun k ↦ (hlam k).le) hbase
  have hopt_le := (sys.target_le_truncatedUtility_iff_isFeasibleAlloc hlam S_opt).mpr
    ((sys.mem_feasibleAllocs_iff S_opt).mp hopt)
  have hrun' := sys.isGreedyCoverRun_truncate_truncatedUtility hlam hrun
  have hbound := Optimization.wolsey_greedy_cover_cost_le_card_mul_maxInit
    hf hp hΓ hrun' hopt_le
  change ∑ x ∈ xs.toFinset, price x ≤
    (1 + Real.log ((S_opt.card : ℝ) * Finset.univ.sup' huniv _ / Finset.univ.inf' hlen _)) *
      ∑ x ∈ S_opt, price x
    at hbound
  rwa [sys.inf'_marginalReturn_truncate_truncatedUtility hlam xs hlen,
    sys.sup'_singleton_truncate_truncatedUtility hlam huniv] at hbound

/-- Constructive specialization of `greedyPostedPrice_cost_le_card_mul_maxInit` to
`sys.greedyPostedPriceSet`. -/
theorem greedyPostedPriceSet_cost_le_card_mul_maxInit (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k)
    (hΓ : 0 < sys.targetUtility lam)
    {price : Ω → ℝ} (hp : ∀ x, 0 < price x)
    {S_opt : Finset Ω} (hopt : S_opt ∈ sys.feasibleAllocs) :
    let xs := sys.greedyPostedPriceList lam price
    let hrun := sys.isGreedyCoverRun_greedyPostedPriceList hlam price
      (((sys.mem_feasibleAllocs_iff S_opt).mp hopt).mono (Finset.subset_univ S_opt))
    let Δ_min := Finset.univ.inf' (sys.greedyRun_index_nonempty hlam hbase hΓ hrun) fun k ↦
      marginalReturn (sys.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k)
    let Δ_max := Finset.univ.sup' (sys.univ_nonempty_of_mem_feasibleAllocs hlam hbase hΓ hopt)
      fun x ↦ sys.truncatedUtility lam {x}
    ∑ x ∈ sys.greedyPostedPriceSet lam price, price x ≤
      (1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x :=
  sys.greedyPostedPrice_cost_le_card_mul_maxInit hlam hbase hΓ hp
    (sys.isGreedyCoverRun_greedyPostedPriceList hlam price
      (((sys.mem_feasibleAllocs_iff S_opt).mp hopt).mono (Finset.subset_univ S_opt))) hopt

end PhaseIII

end RadiometerSystem

/-! ### 2. AMSR-2 Benchmark Verification -/

section Benchmark

/-- Under `amsr2System` and unit dual weight `lam := fun _ ↦ 1`, the target utility is strictly
positive (`0 < amsr2System.targetUtility (fun _ ↦ 1)`). -/
theorem amsr2_targetUtility_pos :
    0 < amsr2System.targetUtility (fun _ : Fin 1 ↦ 1) := by
  have hnot := amsr2System_not_isFeasibleAlloc_empty
  rw [RadiometerSystem.isFeasibleAlloc_def, Fin.forall_fin_one] at hnot
  push Not at hnot
  rw [RadiometerSystem.targetUtility_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul]
  exact sub_pos.mpr hnot

/-- Under `amsr2System` and `lam := fun _ ↦ 1`, `amsr2System.greedyPostedPriceSet lam price`
satisfies the IWV mission accuracy constraint for every posted-price schedule `price`. -/
theorem amsr2_greedyPostedPriceSet_feasible (price : Fin 3 × Fin 100 → ℝ) :
    amsr2System.IsFeasibleAlloc
      (amsr2System.greedyPostedPriceSet (fun _ : Fin 1 ↦ 1) price) :=
  amsr2System.isFeasibleAlloc_greedyPostedPriceSet
    (fun _ ↦ zero_lt_one) price amsr2System_isFeasibleAlloc_univ

/-- Under `amsr2System` with `lam := fun _ ↦ 1` and any positive posted prices `price > 0`,
`amsr2System.greedyPostedPriceSet lam price` satisfies the repaired Wolsey logarithmic cost bound
against every feasible allocation `S_opt ∈ amsr2System.feasibleAllocs`. -/
theorem amsr2_greedyPostedPriceSet_cost_le {price : Fin 3 × Fin 100 → ℝ}
    (hp : ∀ x, 0 < price x) {S_opt : Finset (Fin 3 × Fin 100)}
    (hopt : S_opt ∈ amsr2System.feasibleAllocs) :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let xs := amsr2System.greedyPostedPriceList lam price
    let hbase : ∀ k, amsr2System.maxRmse k ^ 2 ≤ amsr2System.retrievalVar ∅ k := by
      refine Fin.forall_fin_one.mpr ?_
      have hpos := amsr2_targetUtility_pos
      rw [RadiometerSystem.targetUtility_def] at hpos
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, one_mul] at hpos
      exact le_of_lt (sub_pos.mp hpos)
    let hrun := amsr2System.isGreedyCoverRun_greedyPostedPriceList (fun _ ↦ zero_lt_one) price
      amsr2System_isFeasibleAlloc_univ
    let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
      ⟨⟨0, Optimization.length_pos_of_isGreedyCoverRun
        (amsr2System.truncatedUtility_isPolymatroidFn (fun _ ↦ zero_le_one) hbase).map_empty
        amsr2_targetUtility_pos hrun⟩, Finset.mem_univ _⟩
    let huniv : (Finset.univ : Finset (Fin 3 × Fin 100)).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    let Δ_min := Finset.univ.inf' hlen
      (fun k : Fin xs.length ↦
        marginalReturn (amsr2System.truncatedUtility lam) xs[k] (Optimization.greedyPrefix xs k))
    let Δ_max := Finset.univ.sup' huniv (fun x ↦ amsr2System.truncatedUtility lam {x})
    ∑ x ∈ amsr2System.greedyPostedPriceSet lam price, price x ≤
      (1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x := by
  intro lam xs hbase hrun hlen huniv Δ_min Δ_max
  exact amsr2System.greedyPostedPriceSet_cost_le_card_mul_maxInit
    (fun _ ↦ zero_lt_one) hbase amsr2_targetUtility_pos hp hopt

end Benchmark

end Papers.arxiv_2603_18776
