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

public import Papers.arxiv_2603_18776.PostedPrice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Posted-Price Target-Truncation and Approximation Counterexamples (`arXiv:2603.18776v1`)

Concrete finite `RadiometerSystem` counterexamples certifying the three statement discrepancies in
Section V-B and Section V-C of Jiguang Yu, Nicholas Brendle, Joel T. Johnson, and David Starobinski,
*"Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users"*
(`arXiv:2603.18776v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_18776.exists_multiProduct_scalarTarget_not_isFeasibleAlloc`: on a
  2-channel, 2-product, 2-tile `RadiometerSystem` satisfying all standing assumptions, covering the
  untruncated scalar threshold `Γ ≤ F(S)` fails to enforce per-product `IsFeasibleAlloc`.
- `Papers.arxiv_2603_18776.exists_untruncatedGreedy_violates_wolseyBound`: even for `K = Fin 1`,
  running greedy ratio selection on the untruncated utility `F` instead of `truncatedUtility`
  selects an overshooting tile whose cost strictly exceeds `(1 + ln(Δ_max / Δ_min)) C(S^*)` against
  the global minimum-cost feasible allocation `S^*`, whereas `greedyPostedPriceSet` selects `S^*`.
- `Papers.arxiv_2603_18776.exists_greedyPostedPrice_violates_unscaledSingletonBound`: even on the
  per-product target-truncated utility `truncatedUtility`, omitting the optimal cover cardinality
  `|S^*|` inside `1 + ln(|S^*| · Δ_max / Δ_min)` fails against the global minimum-cost feasible
  allocation `S^*` when `|S^*| = 2`.

## Source correspondence

Corresponds to the formalization repairs for Section V-B (target threshold `Γ`) and Section V-C
(Theorem V.1 greedy approximation bound) of `techreport.tex`
(`arXiv:2603.18776v1`).

## Formalization Notes

Documents and certifies Items 1–3 of `README.md#formalization-notes` for `arXiv:2603.18776v1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

section DiscrepancyCounterexamples

private lemma isGreedyCoverRun_step_eq {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {p : E → ℝ} {Γ : ℝ} {xs : List E}
    (hrun : Optimization.IsGreedyCoverRun f p Γ xs) {k : ℕ} (hk : k < xs.length)
    {x₀ : E} (hx₀ : x₀ ∉ Optimization.greedyPrefix xs k)
    (huniq : ∀ y, y ∉ Optimization.greedyPrefix xs k → y ≠ x₀ →
      marginalReturn f y (Optimization.greedyPrefix xs k) / p y <
        marginalReturn f x₀ (Optimization.greedyPrefix xs k) / p x₀) :
    xs[k] = x₀ := by
  by_contra hne
  exact absurd ((hrun.step hk).ratio_le hx₀)
    (not_le.mpr (huniq xs[k] (hrun.step hk).notMem hne))

private lemma isGreedyCoverRun_length_gt_of_lt {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {p : E → ℝ} {Γ : ℝ} {xs : List E}
    (hrun : Optimization.IsGreedyCoverRun f p Γ xs) {k : ℕ} (hk : k ≤ xs.length)
    (hlt : f (Optimization.greedyPrefix xs k) < Γ) :
    k < xs.length := by
  rcases eq_or_lt_of_le hk with rfl | hlt_len
  · have hpref : Optimization.greedyPrefix xs xs.length = xs.toFinset :=
      Optimization.greedyPrefix_length xs
    rw [hpref] at hlt
    exact absurd hrun.cover_le (not_le.mpr hlt)
  · exact hlt_len

private lemma isGreedyCoverRun_length_le_of_le {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {p : E → ℝ} {Γ : ℝ} {xs : List E}
    (hrun : Optimization.IsGreedyCoverRun f p Γ xs) {k : ℕ}
    (hle : Γ ≤ f (Optimization.greedyPrefix xs k)) :
    xs.length ≤ k := by
  by_contra! hgt
  exact absurd (hrun.prefix_lt hgt) (not_lt.mpr hle)

private lemma filter_eq_ite_singleton {α : Type*} [DecidableEq α] (S : Finset α) (j : α) :
    S.filter (fun x ↦ x = j) = if j ∈ S then {j} else ∅ := by
  ext x
  simp only [Finset.mem_filter]
  split_ifs with hj
  · simp only [Finset.mem_singleton]
    exact ⟨fun ⟨_, hxj⟩ ↦ hxj, fun hxj ↦ ⟨hxj ▸ hj, hxj⟩⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro hx rfl
    exact hj hx

/-- On a non-degenerate 2-channel, 2-product, 2-tile `RadiometerSystem` where `Finset.univ` is
mission-feasible and every product initially exceeds its error threshold
(`maxRmse k ^ 2 < retrievalVar ∅ k`), covering the aggregated scalar target
`sys.targetUtility lam ≤ sys.discreteUtility lam S` does not imply `sys.IsFeasibleAlloc S`:
surplus variance reduction on product `0` masks a violation of `Var[ŷ_1](S) ≤ ε_1^2`. -/
theorem exists_multiProduct_scalarTarget_not_isFeasibleAlloc :
    ∃ (sys : RadiometerSystem (Fin 2) (Fin 2) (Fin 2)) (lam : Fin 2 → ℝ) (S : Finset (Fin 2)),
      (∀ k, 0 < lam k) ∧
      (∀ k, sys.maxRmse k ^ 2 < sys.retrievalVar ∅ k) ∧
      sys.IsFeasibleAlloc Finset.univ ∧
      sys.targetUtility lam ≤ sys.discreteUtility lam S ∧
      ¬ sys.IsFeasibleAlloc S := by
  let sys : RadiometerSystem (Fin 2) (Fin 2) (Fin 2) :=
    { tau := 1, tau_pos := zero_lt_one, baseBW := fun _ ↦ 1, baseBW_pos := fun _ ↦ zero_lt_one
      noiseConst := ![12, 5], noiseConst_nonneg := fun j ↦ by fin_cases j <;> norm_num
      tileChannel := fun x ↦ x, tileDuration := fun _ ↦ 1
      tileDuration_nonneg := fun _ ↦ zero_le_one, tileDuration_le_tau := fun _ ↦ le_rfl
      tileBandwidth := fun _ ↦ 3, tileBandwidth_nonneg := fun _ ↦ by norm_num
      dutyCycle := fun _ ↦ 1, dutyCycle_nonneg := fun _ ↦ zero_le_one
      dutyCycle_le_one := fun _ ↦ le_rfl, rfiPenalty := fun _ ↦ 0
      rfiPenalty_nonneg := fun _ ↦ le_rfl, sensitivity := ![![1, 0], ![0, 1]]
      maxRmse := fun _ ↦ 2, maxRmse_nonneg := fun _ ↦ by norm_num }
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  have hbw : ∀ (S : Finset (Fin 2)) (j : Fin 2),
      sys.effectiveBandwidth S j = 1 + if j ∈ S then 3 else 0 := fun S j ↦ by
    rw [RadiometerSystem.effectiveBandwidth_def]
    simp only [sys, filter_eq_ite_singleton]
    split_ifs <;> simp [RadiometerSystem.tileSpectralVolume_def]
  have hv0 : ∀ S : Finset (Fin 2),
      sys.retrievalVar S 0 = 12 / (1 + if (0 : Fin 2) ∈ S then 3 else 0) := fun S ↦ by
    simp [RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
      RadiometerSystem.thermalNoiseVar_def, Fin.sum_univ_two, hbw, sys]
  have hv1 : ∀ S : Finset (Fin 2),
      sys.retrievalVar S 1 = 5 / (1 + if (1 : Fin 2) ∈ S then 3 else 0) := fun S ↦ by
    simp [RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
      RadiometerSystem.thermalNoiseVar_def, Fin.sum_univ_two, hbw, sys]
  refine ⟨sys, lam, {0}, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hv0]; simp [sys]; norm_num
    · rw [hv1]; simp [sys]; norm_num
  · rw [RadiometerSystem.isFeasibleAlloc_def, Fin.forall_fin_two]
    constructor
    · rw [hv0]; simp [sys]; norm_num
    · rw [hv1]; simp [sys]; norm_num
  · rw [RadiometerSystem.targetUtility_def, RadiometerSystem.discreteUtility_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hv0 ∅, hv1 ∅, hv0 {0}, hv1 {0}]
    simp [lam, sys]; norm_num
  · rw [RadiometerSystem.isFeasibleAlloc_def]; push Not
    refine ⟨1, ?_⟩
    rw [hv1 {0}]; simp [sys]; norm_num

/-- Even for a single geophysical product (`K = Fin 1`), running greedy selection on the
untruncated utility `sys.discreteUtility lam` instead of `sys.truncatedUtility lam` selects a
high-cost tile that overshoots `sys.targetUtility lam` and violates the single-tile ratio
logarithmic bound against the global minimum-cost feasible allocation `S_opt = {1}`, whereas
`sys.greedyPostedPriceSet` selects `S_opt`. -/
theorem exists_untruncatedGreedy_violates_wolseyBound :
    ∃ (sys : RadiometerSystem (Fin 2) (Fin 1) (Fin 2)) (lam : Fin 1 → ℝ) (price : Fin 2 → ℝ)
      (S_opt : Finset (Fin 2)),
      (∀ k, 0 < lam k) ∧
      (∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k) ∧
      0 < sys.targetUtility lam ∧
      (∀ x, 0 < price x) ∧
      S_opt ∈ sys.feasibleAllocs ∧
      (∀ S ∈ sys.feasibleAllocs, ∑ x ∈ S_opt, price x ≤ ∑ x ∈ S, price x) ∧
      Optimization.IsGreedyCoverRun
        (sys.discreteUtility lam) price (sys.targetUtility lam) [0] ∧
      (let huniv : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
       let hlen : (Finset.univ : Finset (Fin ([0] : List (Fin 2)).length)).Nonempty :=
         ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
       let Δ_max := Finset.univ.sup' huniv
         (fun x : Fin 2 ↦ marginalReturn (sys.discreteUtility lam) x ∅)
       let Δ_min := Finset.univ.inf' hlen
         (fun k : Fin ([0] : List (Fin 2)).length ↦
           marginalReturn (sys.discreteUtility lam) ([0] : List (Fin 2))[k]
             (Optimization.greedyPrefix [0] k))
       (1 + Real.log (Δ_max / Δ_min)) * (∑ x ∈ S_opt, price x) <
         ∑ x ∈ ([0] : List (Fin 2)).toFinset, price x) ∧
      sys.greedyPostedPriceSet lam price = S_opt := by
  let sys : RadiometerSystem (Fin 2) (Fin 1) (Fin 2) :=
    { tau := 1, tau_pos := zero_lt_one, baseBW := fun _ ↦ 1, baseBW_pos := fun _ ↦ zero_lt_one
      noiseConst := ![20, 4], noiseConst_nonneg := fun j ↦ by fin_cases j <;> norm_num
      tileChannel := fun x ↦ x, tileDuration := fun _ ↦ 1
      tileDuration_nonneg := fun _ ↦ zero_le_one, tileDuration_le_tau := fun _ ↦ le_rfl
      tileBandwidth := fun _ ↦ 1, tileBandwidth_nonneg := fun _ ↦ zero_le_one
      dutyCycle := fun _ ↦ 1, dutyCycle_nonneg := fun _ ↦ zero_le_one
      dutyCycle_le_one := fun _ ↦ le_rfl, rfiPenalty := ![3, 0]
      rfiPenalty_nonneg := fun j ↦ by fin_cases j <;> norm_num
      sensitivity := fun _ _ ↦ 1, maxRmse := fun _ ↦ 5, maxRmse_nonneg := fun _ ↦ by norm_num }
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let price : Fin 2 → ℝ := ![4, 1]
  have hp : ∀ x, 0 < price x := fun x ↦ by fin_cases x <;> norm_num [price]
  have hbw : ∀ (S : Finset (Fin 2)) (j : Fin 2),
      sys.effectiveBandwidth S j = 1 + if j ∈ S then 1 else 0 := fun S j ↦ by
    rw [RadiometerSystem.effectiveBandwidth_def]
    simp only [sys, filter_eq_ite_singleton]
    split_ifs <;> simp [RadiometerSystem.tileSpectralVolume_def]
  have hv_eval : ∀ S : Finset (Fin 2),
      sys.retrievalVar S 0 =
        20 / (1 + if (0 : Fin 2) ∈ S then 1 else 0) +
          4 / (1 + if (1 : Fin 2) ∈ S then 1 else 0) + 3 := fun S ↦ by
    simp [RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
      RadiometerSystem.thermalNoiseVar_def, Fin.sum_univ_two, hbw, sys]
    ring
  have hv0 : sys.retrievalVar ∅ 0 = 27 := by rw [hv_eval]; norm_num
  have hv_tile0 : sys.retrievalVar {0} 0 = 17 := by rw [hv_eval]; norm_num
  have hv_tile1 : sys.retrievalVar {1} 0 = 25 := by rw [hv_eval]; norm_num
  have htarget : sys.targetUtility lam = 2 := by
    rw [RadiometerSystem.targetUtility_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hv0]
    simp [lam, sys]; norm_num
  have hF_eval : ∀ S : Finset (Fin 2), sys.discreteUtility lam S = 27 - sys.retrievalVar S 0 :=
    fun S ↦ by
      rw [RadiometerSystem.discreteUtility_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        hv0, lam, one_mul]
  have hF0 : sys.discreteUtility lam {0} = 10 := by rw [hF_eval, hv_tile0]; norm_num
  have hF1 : sys.discreteUtility lam {1} = 2 := by rw [hF_eval, hv_tile1]; norm_num
  have htrunc_eval : ∀ S : Finset (Fin 2),
      sys.truncatedUtility lam S = min (27 - sys.retrievalVar S 0) 2 := fun S ↦ by
    rw [RadiometerSystem.truncatedUtility_def, Optimization.sumTruncateSetFn_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hv0, lam, one_mul, sys]
    norm_num
  have htrunc0 : sys.truncatedUtility lam ∅ = 0 := by rw [htrunc_eval, hv0]; norm_num
  have htrunc_tile0 : sys.truncatedUtility lam {0} = 2 := by rw [htrunc_eval, hv_tile0]; norm_num
  have htrunc_tile1 : sys.truncatedUtility lam {1} = 2 := by rw [htrunc_eval, hv_tile1]; norm_num
  have hopt1 : ({1} : Finset (Fin 2)) ∈ sys.feasibleAllocs := by
    rw [RadiometerSystem.mem_feasibleAllocs_iff, RadiometerSystem.isFeasibleAlloc_def]
    refine Fin.forall_fin_one.mpr ?_; rw [hv_tile1]; simp [sys]; norm_num
  have hmin_cost : ∀ S ∈ sys.feasibleAllocs, ∑ x ∈ ({1} : Finset (Fin 2)), price x ≤
      ∑ x ∈ S, price x := by
    intro S hS
    rw [RadiometerSystem.mem_feasibleAllocs_iff, RadiometerSystem.isFeasibleAlloc_def] at hS
    have hS0 := hS 0
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [hv0] at hS0; simp [sys] at hS0; norm_num at hS0
    obtain ⟨x, hx⟩ := hne
    have h1_le : (1 : ℝ) ≤ price x := by fin_cases x <;> norm_num [price]
    have hx_le : price x ≤ ∑ y ∈ S, price y :=
      Finset.single_le_sum (fun y _ ↦ (hp y).le) hx
    simp only [Finset.sum_singleton, price, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  refine ⟨sys, lam, price, {1}, fun _ ↦ zero_lt_one, ?_, ?_, hp, hopt1, hmin_cost, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_one.mpr ?_; rw [hv0]; simp [sys]; norm_num
  · linarith
  · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      simp [Optimization.greedyPrefix_def, hF_eval, hv0, htarget]
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      refine ⟨by simp, fun y _ ↦ ?_⟩
      fin_cases y
      · exact le_rfl
      · simp [marginalReturn_def, hF_eval, hv_eval, price]; norm_num
    · rw [htarget, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, hF0]; norm_num
  · dsimp only
    set huniv : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    set hlen : (Finset.univ : Finset (Fin ([0] : List (Fin 2)).length)).Nonempty :=
      ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
    have hsup : Finset.univ.sup' huniv
        (fun x : Fin 2 ↦ marginalReturn (sys.discreteUtility lam) x ∅) = 10 := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro x _
        fin_cases x
        · simp [marginalReturn_def, hF0]
        · simp only [Fin.mk_one, Fin.isValue, marginalReturn_def, insert_empty_eq,
            RadiometerSystem.discreteUtility_empty, sub_zero, hF1]
          norm_num
      · have hmr0 : marginalReturn (sys.discreteUtility lam) 0 ∅ = 10 := by
          simp [marginalReturn_def, hF0]
        exact hmr0.symm.trans_le
          (Finset.le_sup' (fun x : Fin 2 ↦ marginalReturn (sys.discreteUtility lam) x ∅)
            (Finset.mem_univ 0))
    have hinf : Finset.univ.inf' hlen
        (fun k : Fin ([0] : List (Fin 2)).length ↦
          marginalReturn (sys.discreteUtility lam) ([0] : List (Fin 2))[k]
            (Optimization.greedyPrefix [0] k)) = 10 := by
      refine le_antisymm ?_ ?_
      · refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, by simp⟩)).trans_eq ?_
        simp [Optimization.greedyPrefix_zero, marginalReturn_def, hF0]
      · rw [Finset.le_inf'_iff]
        rintro ⟨k, hk⟩ _
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        simp [Optimization.greedyPrefix_zero, marginalReturn_def, hF0]
    rw [hsup, hinf]
    norm_num [price]
  · set xs := sys.greedyPostedPriceList lam price
    have huniv : sys.IsFeasibleAlloc Finset.univ :=
      ((sys.mem_feasibleAllocs_iff {1}).mp hopt1).mono (Finset.subset_univ {1})
    have hrun : Optimization.IsGreedyCoverRun
        (sys.truncatedUtility lam) price (sys.targetUtility lam) xs :=
      sys.isGreedyCoverRun_greedyPostedPriceList (fun _ ↦ zero_lt_one) price huniv
    have hlen_pos : 0 < xs.length :=
      isGreedyCoverRun_length_gt_of_lt hrun (Nat.zero_le _) (by simp [htarget, htrunc0])
    have hx0 : xs[0] = 1 := by
      refine isGreedyCoverRun_step_eq hrun hlen_pos (by simp) fun y _ hy ↦ ?_
      simp only [Optimization.greedyPrefix_zero]
      fin_cases y
      · simp [marginalReturn_def, htrunc0, htrunc_tile0, htrunc_tile1, price]; norm_num
      · exact absurd rfl hy
    have hpref1 : Optimization.greedyPrefix xs 1 = {1} := by
      rw [Optimization.greedyPrefix_succ xs hlen_pos, Optimization.greedyPrefix_zero, hx0,
        insert_empty_eq]
    have hlen_le : xs.length ≤ 1 :=
      isGreedyCoverRun_length_le_of_le hrun (by rw [hpref1, htarget, htrunc_tile1])
    have hlen_eq : xs.length = 1 := Nat.le_antisymm hlen_le hlen_pos
    have hxs : xs = [1] := List.ext_getElem (by simpa using hlen_eq) fun i hi _ ↦ by
      obtain rfl : i = 0 := by omega
      exact hx0
    rw [RadiometerSystem.greedyPostedPriceSet_def]
    change xs.toFinset = {1}
    rw [hxs]
    simp

/-- Even when running greedy selection on the properly per-product target-truncated utility
`sys.truncatedUtility lam`, omitting `S_opt.card` from the logarithmic factor
`1 + Real.log (Δ_max / Δ_min)` fails against the global minimum-cost feasible allocation
`S_opt = {1, 2}` (`|S_opt| = 2`): on this 4-channel, 2-product system, `Δ_max = 3` and `Δ_min = 3`
so `1 + Real.log (Δ_max / Δ_min) = 1`, yet the constructive greedy set `{0, 3}` costs `1` while the
minimum-cost feasible set `S_opt = {1, 2}` costs `9 / 10`. -/
theorem exists_greedyPostedPrice_violates_unscaledSingletonBound :
    ∃ (sys : RadiometerSystem (Fin 4) (Fin 2) (Fin 4)) (lam : Fin 2 → ℝ) (price : Fin 4 → ℝ)
      (S_opt : Finset (Fin 4)) (Δ_min Δ_max : ℝ),
      (∀ k, 0 < lam k) ∧
      (∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k) ∧
      0 < sys.targetUtility lam ∧
      (∀ x, 0 < price x) ∧
      S_opt ∈ sys.feasibleAllocs ∧
      (∀ S ∈ sys.feasibleAllocs, ∑ x ∈ S_opt, price x ≤ ∑ x ∈ S, price x) ∧
      sys.greedyPostedPriceList lam price = [0, 3] ∧
      (∀ k (hk : k < ([0, 3] : List (Fin 4)).length),
        marginalReturn (sys.truncatedUtility lam) ([0, 3] : List (Fin 4))[k]
          (Optimization.greedyPrefix [0, 3] k) = Δ_min) ∧
      (∀ x : Fin 4, sys.truncatedUtility lam {x} = Δ_max) ∧
      0 < Δ_min ∧
      (1 + Real.log (Δ_max / Δ_min)) * (∑ x ∈ S_opt, price x) <
        ∑ x ∈ sys.greedyPostedPriceSet lam price, price x ∧
      ∑ x ∈ sys.greedyPostedPriceSet lam price, price x ≤
        (1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, price x := by
  let sys : RadiometerSystem (Fin 4) (Fin 2) (Fin 4) :=
    { tau := 1, tau_pos := zero_lt_one, baseBW := fun _ ↦ 1, baseBW_pos := fun _ ↦ zero_lt_one
      noiseConst := ![3, 6, 6, 3], noiseConst_nonneg := fun j ↦ by fin_cases j <;> norm_num
      tileChannel := fun x ↦ x, tileDuration := fun _ ↦ 1
      tileDuration_nonneg := fun _ ↦ zero_le_one, tileDuration_le_tau := fun _ ↦ le_rfl
      tileBandwidth := fun _ ↦ 1, tileBandwidth_nonneg := fun _ ↦ zero_le_one
      dutyCycle := fun _ ↦ 1, dutyCycle_nonneg := fun _ ↦ zero_le_one
      dutyCycle_le_one := fun _ ↦ le_rfl, rfiPenalty := fun _ ↦ 0
      rfiPenalty_nonneg := fun _ ↦ le_rfl
      sensitivity := ![![1, 1, 0, 1], ![1, 0, 1, 1]]
      maxRmse := fun _ ↦ 3, maxRmse_nonneg := fun _ ↦ by norm_num }
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  let price : Fin 4 → ℝ := ![2 / 5, 9 / 20, 9 / 20, 3 / 5]
  have hp : ∀ x, 0 < price x := fun x ↦ by fin_cases x <;> norm_num [price]
  have hbw : ∀ (S : Finset (Fin 4)) (j : Fin 4),
      sys.effectiveBandwidth S j = 1 + if j ∈ S then 1 else 0 := fun S j ↦ by
    rw [RadiometerSystem.effectiveBandwidth_def]
    simp only [sys, filter_eq_ite_singleton]
    split_ifs <;> simp [RadiometerSystem.tileSpectralVolume_def]
  have hv0_eval : ∀ S : Finset (Fin 4),
      sys.retrievalVar S 0 =
        3 / (1 + if (0 : Fin 4) ∈ S then 1 else 0) +
          6 / (1 + if (1 : Fin 4) ∈ S then 1 else 0) +
          3 / (1 + if (3 : Fin 4) ∈ S then 1 else 0) := fun S ↦ by
    simp [RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
      RadiometerSystem.thermalNoiseVar_def, Fin.sum_univ_four, hbw, sys]
  have hv1_eval : ∀ S : Finset (Fin 4),
      sys.retrievalVar S 1 =
        3 / (1 + if (0 : Fin 4) ∈ S then 1 else 0) +
          6 / (1 + if (2 : Fin 4) ∈ S then 1 else 0) +
          3 / (1 + if (3 : Fin 4) ∈ S then 1 else 0) := fun S ↦ by
    simp [RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
      RadiometerSystem.thermalNoiseVar_def, Fin.sum_univ_four, hbw, sys]
  have hvar_empty : ∀ k : Fin 2, sys.retrievalVar ∅ k = 12 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hv0_eval]; norm_num
    · rw [hv1_eval]; norm_num
  have htarget : sys.targetUtility lam = 6 := by
    rw [RadiometerSystem.targetUtility_def, Fin.sum_univ_two, hvar_empty 0, hvar_empty 1]
    simp [lam, sys]; norm_num
  have htrunc_eval : ∀ S : Finset (Fin 4),
      sys.truncatedUtility lam S =
        min (12 - sys.retrievalVar S 0) 3 + min (12 - sys.retrievalVar S 1) 3 := fun S ↦ by
    rw [RadiometerSystem.truncatedUtility_def, Optimization.sumTruncateSetFn_apply,
      Fin.sum_univ_two, hvar_empty 0, hvar_empty 1]
    simp [lam, sys]; norm_num
  have htrunc_empty : sys.truncatedUtility lam ∅ = 0 := by
    rw [htrunc_eval, hv0_eval, hv1_eval]; norm_num
  have htrunc_singleton : ∀ x : Fin 4, sys.truncatedUtility lam {x} = 3 := fun x ↦ by
    fin_cases x <;> rw [htrunc_eval, hv0_eval, hv1_eval] <;> norm_num
  have htrunc_01 : sys.truncatedUtility lam {0, 1} = 9 / 2 := by
    rw [htrunc_eval, hv0_eval, hv1_eval]; norm_num
  have htrunc_02 : sys.truncatedUtility lam {0, 2} = 9 / 2 := by
    rw [htrunc_eval, hv0_eval, hv1_eval]; norm_num
  have htrunc_03 : sys.truncatedUtility lam {0, 3} = 6 := by
    rw [htrunc_eval, hv0_eval, hv1_eval]; norm_num
  have hopt : ({1, 2} : Finset (Fin 4)) ∈ sys.feasibleAllocs := by
    rw [RadiometerSystem.mem_feasibleAllocs_iff, RadiometerSystem.isFeasibleAlloc_def,
      Fin.forall_fin_two]
    constructor
    · rw [hv0_eval]; simp [sys]; norm_num
    · rw [hv1_eval]; simp [sys]; norm_num
  have hcost_opt : ∑ x ∈ ({1, 2} : Finset (Fin 4)), price x = 9 / 10 := by
    rw [Finset.sum_pair (by decide)]; norm_num [price]
  have hcost_03 : ∑ x ∈ ({0, 3} : Finset (Fin 4)), price x = 1 := by
    rw [Finset.sum_pair (by decide)]; norm_num [price]
  have hmin_cost : ∀ S ∈ sys.feasibleAllocs, ∑ x ∈ ({1, 2} : Finset (Fin 4)), price x ≤
      ∑ x ∈ S, price x := by
    intro S hS
    rw [RadiometerSystem.mem_feasibleAllocs_iff, RadiometerSystem.isFeasibleAlloc_def,
      Fin.forall_fin_two] at hS
    rcases hS with ⟨hS0, hS1⟩
    rw [hv0_eval] at hS0; rw [hv1_eval] at hS1
    by_cases h1 : (1 : Fin 4) ∈ S
    · by_cases h2 : (2 : Fin 4) ∈ S
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ ↦ (hp x).le
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have h03 : ({0, 3} : Finset (Fin 4)) ⊆ S := by
          have h0 : (0 : Fin 4) ∈ S := by
            by_contra h0; by_cases h3 : (3 : Fin 4) ∈ S <;> simp [h0, h2, h3, sys] at hS1 <;>
              norm_num at hS1
          have h3 : (3 : Fin 4) ∈ S := by
            by_contra h3; simp [h0, h2, h3, sys] at hS1; norm_num at hS1
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg h03 fun x _ _ ↦ (hp x).le
        linarith
    · have h03 : ({0, 3} : Finset (Fin 4)) ⊆ S := by
        have h0 : (0 : Fin 4) ∈ S := by
          by_contra h0; by_cases h3 : (3 : Fin 4) ∈ S <;> simp [h0, h1, h3, sys] at hS0 <;>
            norm_num at hS0
        have h3 : (3 : Fin 4) ∈ S := by
          by_contra h3; simp [h0, h1, h3, sys] at hS0; norm_num at hS0
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg h03 fun x _ _ ↦ (hp x).le
      linarith
  have hlist : sys.greedyPostedPriceList lam price = [0, 3] := by
    set xs := sys.greedyPostedPriceList lam price
    have huniv : sys.IsFeasibleAlloc Finset.univ :=
      ((sys.mem_feasibleAllocs_iff {1, 2}).mp hopt).mono (Finset.subset_univ {1, 2})
    have hrun : Optimization.IsGreedyCoverRun
        (sys.truncatedUtility lam) price (sys.targetUtility lam) xs :=
      sys.isGreedyCoverRun_greedyPostedPriceList (fun _ ↦ zero_lt_one) price huniv
    have hlen0 : 0 < xs.length :=
      isGreedyCoverRun_length_gt_of_lt hrun (Nat.zero_le _) (by simp [htarget, htrunc_empty])
    have hx0 : xs[0] = 0 := by
      refine isGreedyCoverRun_step_eq hrun hlen0 (by simp) fun y _ hy ↦ ?_
      simp only [Optimization.greedyPrefix_zero]
      fin_cases y
      · exact absurd rfl hy
      · simp [marginalReturn_def, htrunc_empty, htrunc_singleton _, price]; norm_num
      · simp [marginalReturn_def, htrunc_empty, htrunc_singleton _, price]; norm_num
      · simp [marginalReturn_def, htrunc_empty, htrunc_singleton _, price]; norm_num
    have hpref1 : Optimization.greedyPrefix xs 1 = {0} := by
      rw [Optimization.greedyPrefix_succ xs hlen0, Optimization.greedyPrefix_zero, hx0,
        insert_empty_eq]
    have hlen1 : 1 < xs.length := isGreedyCoverRun_length_gt_of_lt hrun hlen0
      (by rw [hpref1, htarget, htrunc_singleton 0]; norm_num)
    have h03_eq : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = {0, 3} := by decide
    have hx1 : xs[1] = 3 := by
      refine isGreedyCoverRun_step_eq hrun hlen1 (by rw [hpref1]; decide)
        fun y hy_notMem hy_ne ↦ ?_
      rw [hpref1] at hy_notMem ⊢
      fin_cases y
      · exact absurd (by decide) hy_notMem
      · have h01 : insert ((fun i : Fin 4 ↦ i) ⟨1, by decide⟩) ({0} : Finset (Fin 4)) = {0, 1} :=
          by decide
        simp only [marginalReturn_def, h01, h03_eq, htrunc_01, htrunc_03, htrunc_singleton 0]
        norm_num [price]
      · have h02 : insert ((fun i : Fin 4 ↦ i) ⟨2, by decide⟩) ({0} : Finset (Fin 4)) = {0, 2} :=
          by decide
        simp only [marginalReturn_def, h02, h03_eq, htrunc_02, htrunc_03, htrunc_singleton 0]
        norm_num [price]
      · exact absurd rfl hy_ne
    have hpref2 : Optimization.greedyPrefix xs 2 = {0, 3} := by
      rw [Optimization.greedyPrefix_succ xs hlen1, hpref1, hx1]
      decide
    have hlen_le : xs.length ≤ 2 :=
      isGreedyCoverRun_length_le_of_le hrun (by rw [hpref2, htarget, htrunc_03])
    have hlen_eq : xs.length = 2 := Nat.le_antisymm hlen_le hlen1
    exact List.ext_getElem (by simpa using hlen_eq) fun i hi _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hx0
      · exact hx1
  have hbase : ∀ k, sys.maxRmse k ^ 2 ≤ sys.retrievalVar ∅ k := fun k ↦ by
    rw [hvar_empty k]; simp [sys]; norm_num
  have hmr : ∀ k (hk : k < ([0, 3] : List (Fin 4)).length),
      marginalReturn (sys.truncatedUtility lam) ([0, 3] : List (Fin 4))[k]
        (Optimization.greedyPrefix [0, 3] k) = 3 := fun k hk ↦ by
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [Optimization.greedyPrefix_def, marginalReturn_def, htrunc_empty, htrunc_singleton 0]
    · have h03 : ({0, 3} : Finset (Fin 4)) = insert 3 {0} := by decide
      simp [Optimization.greedyPrefix_def, marginalReturn_def, ← h03, htrunc_03, htrunc_singleton 0]
      norm_num
  have hcost_greedy : ∑ x ∈ sys.greedyPostedPriceSet lam price, price x = 1 := by
    rw [RadiometerSystem.greedyPostedPriceSet_def, hlist]
    have hset : ([0, 3] : List (Fin 4)).toFinset = {0, 3} := by decide
    rw [hset, hcost_03]
  refine ⟨sys, lam, price, {1, 2}, 3, 3, fun _ ↦ zero_lt_one, hbase,
    by linarith, hp, hopt, hmin_cost, hlist, hmr, htrunc_singleton, by norm_num, ?_, ?_⟩
  · rw [div_self (by norm_num), Real.log_one, add_zero, one_mul, hcost_opt, hcost_greedy]
    norm_num
  · have hbound := sys.greedyPostedPriceSet_cost_le_card_mul_maxInit
      (fun _ ↦ zero_lt_one) hbase (by linarith) hp hopt
    dsimp only at hbound
    have hlen_ne :
        (Finset.univ : Finset (Fin (sys.greedyPostedPriceList lam price).length)).Nonempty :=
      ⟨⟨0, by rw [hlist]; simp⟩, Finset.mem_univ _⟩
    have hΔmin_eq :
        Finset.univ.inf' hlen_ne
          (fun k : Fin (sys.greedyPostedPriceList lam price).length ↦
            marginalReturn (sys.truncatedUtility lam)
              (sys.greedyPostedPriceList lam price)[k]
              (Optimization.greedyPrefix (sys.greedyPostedPriceList lam price) k)) = 3 := by
      refine le_antisymm ?_ ?_
      · refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, by rw [hlist]; simp⟩)).trans_eq ?_
        simp only [hlist]; exact hmr 0 (by simp)
      · rw [Finset.le_inf'_iff]
        intro k _
        rcases k with ⟨k, hk⟩
        have hk' : k < ([0, 3] : List (Fin 4)).length := by simpa [hlist] using hk
        simp only [hlist]; exact (hmr k hk').ge
    have hΔmax_eq :
        Finset.univ.sup'
          (Optimization.univ_nonempty_of_le_of_map_empty
            (sys.truncatedUtility_isPolymatroidFn (fun _ ↦ zero_le_one) hbase).map_empty
            (by linarith)
            ((sys.target_le_truncatedUtility_iff_isFeasibleAlloc
              (fun _ ↦ zero_lt_one) {1, 2}).mpr
              ((sys.mem_feasibleAllocs_iff {1, 2}).mp hopt)))
          (fun x : Fin 4 ↦ sys.truncatedUtility lam {x}) = 3 := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro x _; exact (htrunc_singleton x).le
      · exact (htrunc_singleton 0).symm.trans_le
          (Finset.le_sup' (fun x : Fin 4 ↦ sys.truncatedUtility lam {x}) (Finset.mem_univ 0))
    change ∑ x ∈ sys.greedyPostedPriceSet lam price, price x ≤ _ at hbound
    rw [hΔmin_eq, hΔmax_eq] at hbound
    exact hbound

end DiscrepancyCounterexamples

end Papers.arxiv_2603_18776
