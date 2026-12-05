module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_12187.Convergence

import Mathlib.Data.Nat.Nth

/-!
# `P`-Like Properties of Partition Regular Functions

This module develops characterizations of the `P`-like properties `P⁺`, `P⁻`, and `P^|` for
partition regular functions, both combinatorially and via limit and cluster points in metric
spaces under standard Lean axioms:

1. **Equivalence `P⁺ ↔ P^| ∧ P⁻`**
   (`Papers.arxiv_2601_12187.PartitionRegularFun.isPPlus_iff_isPBar_and_isPMinus`): a partition
   regular function satisfies `P⁺` if and only if it satisfies both `P^|` and `P⁻`.
2. **Compact cluster-point and isolated-point helpers**: any `ℐ_ρ`-positive subset mapped into a
   compact set yields a `ρ`-cluster point in that compact set
   (`Papers.arxiv_2601_12187.PartitionRegularFun.exists_clusterPoint_mem_of_isCompact`), and
   isolated points of a set correspond to singleton neighborhood intersections
   (`Papers.arxiv_2601_12187.isolated_mem_iff_nhds_inter_eq_singleton`).
3. **Metric-space characterizations of `P⁺`, `P^|`, and `P⁻`**: in any metric space admitting an
   accumulation point, `P⁺` holds iff `Λ_x(ρ) = Γ_x(ρ)` for every `x`, `P^|` holds iff `Λ_x(ρ)`
   is closed for every `x`, and (under local compactness) `P⁻` holds iff every isolated point of
   `Γ_x(ρ)` lies in `Λ_x(ρ)` for every `x`.

## Main declarations

- `Papers.arxiv_2601_12187.PartitionRegularFun.IsPPlus.isPBar`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.IsPPlus.isPMinus`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.isPPlus_of_isPBar_of_isPMinus`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.isPPlus_iff_isPBar_and_isPMinus`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.not_isPBar_of_isPMinus_of_not_isPPlus`
- `Papers.arxiv_2601_12187.PartitionRegularFun.exists_clusterPoint_mem_of_isCompact`,
  `Papers.arxiv_2601_12187.isolated_mem_iff_nhds_inter_eq_singleton`
- `Papers.arxiv_2601_12187.PartitionRegularFun.limitPoints_eq_clusterPoints_of_isPPlus`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.isPPlus_iff_forall_limitPoints_eq_clusterPoints`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.exists_limitPoints_ne_clusterPoints_of_not_isPPlus`
- `Papers.arxiv_2601_12187.PartitionRegularFun.isClosed_limitPoints_of_isPBar`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.isPBar_iff_forall_isClosed_limitPoints`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.exists_not_isClosed_limitPoints_of_not_isPBar`
- `Papers.arxiv_2601_12187.PartitionRegularFun.isolated_clusterPoints_mem_limitPoints_of_isPMinus`
- `PartitionRegularFun.isPMinus_iff_forall_isolated_clusterPoints_mem_limitPoints`
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Combinatorial equivalence of `P`-like properties -/

namespace PartitionRegularFun

section PLikeBasic

variable {Ω Ψ : Type*} {ρ : PartitionRegularFun Ω Ψ}

/-- Any partition regular function satisfying `P⁺` also satisfies `P^|`. -/
theorem IsPPlus.isPBar (h : ρ.IsPPlus) : ρ.IsPBar := by
  rw [isPBar_iff]
  intro A hA hpos _
  exact (isPPlus_iff.mp h) hA hpos

/-- Any partition regular function satisfying `P⁺` also satisfies `P⁻`. -/
theorem IsPPlus.isPMinus (h : ρ.IsPPlus) : ρ.IsPMinus := by
  rw [isPMinus_iff]
  intro A hA hpos _
  exact (isPPlus_iff.mp h) hA hpos

/-- If a partition regular function satisfies both `P^|` and `P⁻`, then it satisfies `P⁺`. -/
theorem isPPlus_of_isPBar_of_isPMinus (hBar : ρ.IsPBar) (hMin : ρ.IsPMinus) : ρ.IsPPlus := by
  rw [isPPlus_iff]
  intro A hA hpos
  let T' : Set ℕ := {n : ℕ | A n \ A (n + 1) ∉ ρ.generatedIdeal}
  rcases T'.finite_or_infinite with hfin | hinf
  · obtain ⟨k, hk⟩ := hfin.bddAbove
    let B : ℕ → Set Ψ := fun n ↦ A (k + 1 + n)
    have hB_anti : Antitone B := fun m n hmn ↦ hA (by omega)
    have hB_pos : ∀ n, B n ∉ ρ.generatedIdeal := fun n ↦ hpos (k + 1 + n)
    have hB_diff : ∀ n, B n \ B (n + 1) ∈ ρ.generatedIdeal := by
      intro n
      by_contra hnot
      have hmem : k + 1 + n ∈ T' := by simpa [T', B, Nat.add_assoc] using hnot
      have hle : k + 1 + n ≤ k := hk hmem
      omega
    obtain ⟨F, hF⟩ := (isPMinus_iff.mp hMin) hB_anti hB_pos hB_diff
    exact ⟨F, fun n ↦ (hF n).mono (hA (by omega))⟩
  · let t : ℕ → ℕ := Nat.nth (· ∈ T')
    have ht_mono : StrictMono t := Nat.nth_strictMono hinf
    have ht_mem : ∀ n, t n ∈ T' := Nat.nth_mem_of_infinite hinf
    let C : ℕ → Set Ψ := fun n ↦ A (t n)
    have hC_anti : Antitone C := fun m n hmn ↦ hA (ht_mono.monotone hmn)
    have hC_pos : ∀ n, C n ∉ ρ.generatedIdeal := fun n ↦ hpos (t n)
    have hC_diff : ∀ n, C n \ C (n + 1) ∉ ρ.generatedIdeal := by
      intro n hmem
      have hsub : A (t n) \ A (t n + 1) ⊆ C n \ C (n + 1) :=
        Set.sdiff_subset_sdiff_right (hA (ht_mono (Nat.lt_succ_self n)))
      exact ht_mem n (ρ.generatedIdeal.subset_mem hsub hmem)
    obtain ⟨F, hF⟩ := (isPBar_iff.mp hBar) hC_anti hC_pos hC_diff
    exact ⟨F, fun n ↦ (hF n).mono (hA (ht_mono.id_le n))⟩

/-- A partition regular function satisfies `P⁺` if and only if it satisfies both `P^|` and `P⁻`.
-/
theorem isPPlus_iff_isPBar_and_isPMinus (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPPlus ↔ ρ.IsPBar ∧ ρ.IsPMinus :=
  ⟨fun h ↦ ⟨h.isPBar, h.isPMinus⟩, fun ⟨hBar, hMin⟩ ↦ isPPlus_of_isPBar_of_isPMinus hBar hMin⟩

/-- If a partition regular function satisfies `P⁻` but not `P⁺`, then it does not satisfy `P^|`.
-/
theorem not_isPBar_of_isPMinus_of_not_isPPlus (hMin : ρ.IsPMinus) (hNotPlus : ¬ ρ.IsPPlus) :
    ¬ ρ.IsPBar :=
  fun hBar ↦ hNotPlus (isPPlus_of_isPBar_of_isPMinus hBar hMin)

end PLikeBasic

/-! ### Compact cluster-point and isolated-point helpers -/

section Helpers

/-- If a set `S ∉ ℐ_ρ` is mapped by `x : Ψ → X` into a compact set `Z ⊆ X`, then `x` has a
`ρ`-cluster point in `Z`. -/
theorem exists_clusterPoint_mem_of_isCompact {Ω Ψ X : Type*} [TopologicalSpace X]
    {ρ : PartitionRegularFun Ω Ψ} {x : Ψ → X} {Z : Set X} (hZ : IsCompact Z) {S : Set Ψ}
    (hS : S ∉ ρ.generatedIdeal) (hxS : ∀ s ∈ S, x s ∈ Z) :
    ∃ p ∈ Z, p ∈ ρ.clusterPoints x := by
  classical
  by_contra hnone
  push Not at hnone
  have hcov : ∀ p ∈ Z, ∃ U ∈ 𝓝 p, {s : Ψ | x s ∈ U} ∈ ρ.generatedIdeal := by
    intro p hpZ
    have hnp := hnone p hpZ
    rw [mem_clusterPoints_iff_notMem_generatedIdeal] at hnp
    push Not at hnp
    exact hnp
  choose U hU_nhds hU_ideal using hcov
  obtain ⟨t, hsub⟩ := hZ.elim_nhds_subcover' U hU_nhds
  have hS_sub : S ⊆ ⋃ p ∈ t, {s : Ψ | x s ∈ U p.1 p.2} := by
    intro s hs
    obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.mp (hsub (hxS s hs))
    exact Set.mem_iUnion₂.mpr ⟨p, hpt, hxp⟩
  have hUnion : (⋃ p ∈ t, {s : Ψ | x s ∈ U p.1 p.2}) ∈ ρ.generatedIdeal :=
    ρ.generatedIdeal.biUnion_finset_mem t fun p _ ↦ hU_ideal p.1 p.2
  exact hS (ρ.generatedIdeal.subset_mem hS_sub hUnion)

end Helpers

end PartitionRegularFun

/-- Characterization of an isolated point `p ∈ S` in any topological space via neighborhood
intersections equal to `{p}`. -/
lemma isolated_mem_iff_nhds_inter_eq_singleton {X : Type*} [TopologicalSpace X] {S : Set X}
    {p : X} :
    (p ∈ S ∧ ¬ AccPt p (Filter.principal S)) ↔ (p ∈ S ∧ ∃ U ∈ 𝓝 p, U ∩ S = {p}) := by
  rw [accPt_principal_iff_nhdsWithin, Filter.not_neBot, ← notMem_closure_iff_nhdsWithin_eq_bot,
    mem_closure_iff_nhds]
  refine and_congr_right fun hp ↦ ?_
  push Not
  constructor
  · rintro ⟨U, hU, hdisj⟩
    refine ⟨U, hU, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyU, hyS⟩ ↦ by_contra fun hne ↦ ?_, fun hy ↦ hy ▸ ⟨mem_of_mem_nhds hU, hp⟩⟩
    have hy_empty : y ∈ U ∩ (S \ {p}) := ⟨hyU, hyS, hne⟩
    rw [hdisj] at hy_empty
    exact hy_empty
  · rintro ⟨U, hU, hUS⟩
    refine ⟨U, hU, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hyU hyS hne
    have hyU' : y ∈ U ∩ S := ⟨hyU, hyS⟩
    rw [hUS] at hyU'
    exact hne hyU'

/-! ### Metric-space helpers for accumulation points and piecewise sequences -/

section MetricHelpers

private noncomputable def accPtStep {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) (r : ℝ) (hr : 0 < r) :
    {z : X // 0 < dist z p ∧ dist z p < r} :=
  have h : ∃ z ∈ Metric.ball p r ∩ Set.univ, z ≠ p :=
    accPt_iff_nhds.mp hp (Metric.ball p r) (Metric.ball_mem_nhds p hr)
  let z := Classical.choose h
  have hz : z ∈ Metric.ball p r ∩ Set.univ ∧ z ≠ p := Classical.choose_spec h
  ⟨z, dist_pos.mpr hz.2, Metric.mem_ball.mp hz.1.1⟩

private noncomputable def accPtSubseq {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) : ℕ → {z : X // 0 < dist z p}
  | 0 => let w := accPtStep hp 1 zero_lt_one; ⟨w.1, w.2.1⟩
  | n + 1 =>
    let prev := accPtSubseq hp n
    let w := accPtStep hp (dist prev.1 p / 2) (half_pos prev.2)
    ⟨w.1, w.2.1⟩

private noncomputable def accPtSeq {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) (n : ℕ) : X :=
  (accPtSubseq hp n).1

private lemma accPtSeq_pos {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) (n : ℕ) : 0 < dist (accPtSeq hp n) p :=
  (accPtSubseq hp n).2

private lemma accPtSeq_dist_succ_lt_half {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) (n : ℕ) :
    dist (accPtSeq hp (n + 1)) p < dist (accPtSeq hp n) p / 2 :=
  (accPtStep hp (dist (accPtSeq hp n) p / 2) (half_pos (accPtSeq_pos hp n))).2.2

private lemma accPtSeq_strictAnti {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) :
    StrictAnti (fun n ↦ dist (accPtSeq hp n) p) :=
  strictAnti_nat_of_succ_lt fun n ↦
    (accPtSeq_dist_succ_lt_half hp n).trans (half_lt_self (accPtSeq_pos hp n))

private lemma tendsto_zero_of_succ_lt_half {f : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, f (n + 1) < f n / 2) : Filter.Tendsto f Filter.atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, f n ≤ (2 : ℝ)⁻¹ ^ n * f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        f (n + 1) ≤ f n / 2 := (hstep n).le
        _ = (2 : ℝ)⁻¹ * f n := by ring
        _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ n * f 0) := by gcongr
        _ = (2 : ℝ)⁻¹ ^ (n + 1) * f 0 := by rw [pow_succ']; ring
  have hbound : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * f 0) Filter.atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).mul_const (f 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound hnonneg hle

private lemma accPtSeq_dist_tendsto {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) :
    Filter.Tendsto (fun n ↦ dist (accPtSeq hp n) p) Filter.atTop (𝓝 0) :=
  tendsto_zero_of_succ_lt_half (fun _ ↦ dist_nonneg) (accPtSeq_dist_succ_lt_half hp)

private lemma accPtSeq_tendsto {X : Type*} [MetricSpace X] {p : X}
    (hp : AccPt p (Filter.principal Set.univ)) :
    Filter.Tendsto (accPtSeq hp) Filter.atTop (𝓝 p) :=
  tendsto_iff_dist_tendsto_zero.mpr (accPtSeq_dist_tendsto hp)

private lemma piecewiseMetricSeq_exists_not_mem_succ {Ψ : Type*} {A : ℕ → Set Ψ} {s : Ψ}
    (hs0 : s ∈ A 0) (hall : ¬ ∀ n, s ∈ A n) : ∃ n, s ∉ A (n + 1) := by
  by_contra! h
  exact hall fun n ↦ match n with
    | 0 => hs0
    | k + 1 => h k

private noncomputable def piecewiseMetricSeq {Ψ X : Type*} (A : ℕ → Set Ψ) (y : ℕ → X)
    (p : X) (s : Ψ) : X := by
  classical
  exact if hs0 : s ∈ A 0 then
    if h : ∀ n, s ∈ A n then p
    else y (Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 h))
  else y 0

private lemma piecewiseMetricSeq_find_mem_sdiff {Ψ : Type*} {A : ℕ → Set Ψ} {s : Ψ}
    (hs0 : s ∈ A 0) (hall : ¬ ∀ n, s ∈ A n) [DecidablePred fun n ↦ s ∉ A (n + 1)] :
    s ∈ A (Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall)) \
      A (Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) + 1) := by
  refine ⟨?_, Nat.find_spec (piecewiseMetricSeq_exists_not_mem_succ hs0 hall)⟩
  cases hm : Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) with
  | zero => exact hs0
  | succ k =>
    have hlt : k < Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) := by omega
    exact not_not.mp (Nat.find_min (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) hlt)

private lemma piecewiseMetricSeq_mem_range {Ψ X : Type*} (A : ℕ → Set Ψ) (y : ℕ → X)
    (p : X) (s : Ψ) : piecewiseMetricSeq A y p s ∈ insert p (Set.range y) := by
  classical
  unfold piecewiseMetricSeq
  split_ifs
  · exact Set.mem_insert p (Set.range y)
  · exact Set.mem_insert_of_mem p ⟨_, rfl⟩
  · exact Set.mem_insert_of_mem p ⟨0, rfl⟩

private lemma piecewiseMetricSeq_of_mem_sdiff {Ψ X : Type*} {A : ℕ → Set Ψ} (hA : Antitone A)
    (y : ℕ → X) (p : X) {n : ℕ} {s : Ψ} (hs : s ∈ A n \ A (n + 1)) :
    piecewiseMetricSeq A y p s = y n := by
  classical
  unfold piecewiseMetricSeq
  split_ifs with hs0 hall
  · exact absurd (hall (n + 1)) hs.2
  · congr 1
    apply le_antisymm
    · by_contra! hgt
      exact Nat.find_min (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) hgt hs.2
    · by_contra! hlt
      exact Nat.find_spec (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) (hA hlt hs.1)
  · exact absurd (hA (Nat.zero_le n) hs.1) hs0

private lemma piecewiseMetricSeq_mem_closedBall {Ψ X : Type*} [MetricSpace X] {A : ℕ → Set Ψ}
    (hA : Antitone A) {y : ℕ → X} {p : X} (hanti : Antitone (fun n ↦ dist (y n) p))
    {n : ℕ} {s : Ψ} (hs : s ∈ A n) :
    piecewiseMetricSeq A y p s ∈ Metric.closedBall p (dist (y n) p) := by
  classical
  unfold piecewiseMetricSeq
  split_ifs with hs0 hall
  · simp [Metric.mem_closedBall]
  · simp only [Metric.mem_closedBall]
    have hle : n ≤ Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) := by
      by_contra! hgt
      exact (Nat.find_spec (piecewiseMetricSeq_exists_not_mem_succ hs0 hall)) (hA hgt hs)
    exact hanti hle
  · exact absurd (hA (Nat.zero_le n) hs) hs0

private lemma mem_of_piecewiseMetricSeq_mem_ball {Ψ X : Type*} [MetricSpace X] {A : ℕ → Set Ψ}
    (hA : Antitone A) {y : ℕ → X} {p : X} (hanti : Antitone (fun n ↦ dist (y n) p))
    {n : ℕ} {s : Ψ} (hs : piecewiseMetricSeq A y p s ∈ Metric.ball p (dist (y n) p)) :
    s ∈ A n := by
  classical
  by_contra hnot
  have hball : dist (piecewiseMetricSeq A y p s) p < dist (y n) p := Metric.mem_ball.mp hs
  unfold piecewiseMetricSeq at hball
  split_ifs at hball with hs0 hall
  · exact hnot (hall n)
  · have hsm := (piecewiseMetricSeq_find_mem_sdiff hs0 hall).1
    have hmn : Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) < n := by
      by_contra! hle
      exact hnot (hA hle hsm)
    exact absurd hball (not_lt_of_ge (hanti hmn.le))
  · exact absurd hball (not_lt_of_ge (hanti (Nat.zero_le n)))

private lemma clusterPoint_piecewiseMetricSeq {Ω Ψ X : Type*} [MetricSpace X]
    {ρ : PartitionRegularFun Ω Ψ} {A : ℕ → Set Ψ} (hA : Antitone A)
    (hpos : ∀ n, A n ∉ ρ.generatedIdeal) {y : ℕ → X} {p : X}
    (hanti : Antitone (fun n ↦ dist (y n) p))
    (htend : Filter.Tendsto (fun n ↦ dist (y n) p) Filter.atTop (𝓝 0)) :
    p ∈ ρ.clusterPoints (piecewiseMetricSeq A y p) := by
  rw [PartitionRegularFun.mem_clusterPoints_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hdist : dist (y n) p < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist (y n) p)] using hn n le_rfl
  obtain ⟨F, hF⟩ := PartitionRegularFun.notMem_generatedIdeal_iff.mp (hpos n)
  refine ⟨F, fun s hs ↦ hball (Metric.mem_ball.mpr ?_)⟩
  exact (Metric.mem_closedBall.mp
    (piecewiseMetricSeq_mem_closedBall hA hanti (hF hs))).trans_lt hdist

private lemma notMem_limitPoints_piecewiseMetricSeq {Ω Ψ X : Type*} [MetricSpace X]
    {ρ : PartitionRegularFun Ω Ψ} {A : ℕ → Set Ψ} (hA : Antitone A)
    (hno : ∀ F : ρ.domain, ∃ n, ¬ ρ.SubsetsMod F (A n)) {y : ℕ → X} {p : X}
    (hpos : ∀ n, 0 < dist (y n) p) (hanti : Antitone (fun n ↦ dist (y n) p)) :
    p ∉ ρ.limitPoints (piecewiseMetricSeq A y p) := by
  rw [PartitionRegularFun.mem_limitPoints_iff]
  rintro ⟨F, hF⟩
  obtain ⟨n, hn⟩ := hno F
  obtain ⟨K, hK⟩ := (PartitionRegularFun.tendstoSubseq_iff.mp hF)
    (Metric.ball p (dist (y n) p)) (Metric.ball_mem_nhds p (hpos n))
  exact hn (PartitionRegularFun.subsetsMod_iff.mpr
    ⟨K, fun s hs ↦ mem_of_piecewiseMetricSeq_mem_ball hA hanti (hK s hs)⟩)

private noncomputable def seqSubseqIndex {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X)
    (hne : ∀ n, u n ≠ p) (hlim : Filter.Tendsto u Filter.atTop (𝓝 p)) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let r : ℝ := dist (u (seqSubseqIndex u p hne hlim n)) p / 2
    have hr : 0 < r := half_pos (dist_pos.mpr (hne _))
    Classical.choose (Metric.tendsto_atTop.mp hlim r hr)

private lemma seqSubseqIndex_dist_succ {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X)
    (hne : ∀ n, u n ≠ p) (hlim : Filter.Tendsto u Filter.atTop (𝓝 p)) (n : ℕ) :
    dist (u (seqSubseqIndex u p hne hlim (n + 1))) p <
      dist (u (seqSubseqIndex u p hne hlim n)) p / 2 := by
  let r : ℝ := dist (u (seqSubseqIndex u p hne hlim n)) p / 2
  have hr : 0 < r := half_pos (dist_pos.mpr (hne _))
  have hspec := Classical.choose_spec (Metric.tendsto_atTop.mp hlim r hr)
  exact hspec _ le_rfl

end MetricHelpers

/-! ### Metric-space characterizations of `P⁺`, `P^|`, and `P⁻` -/

namespace PartitionRegularFun

section MetricCharacterizations

variable {Ω Ψ X : Type*} [MetricSpace X]

/-- If `ρ` satisfies `P⁺`, then `Λ_x(ρ) = Γ_x(ρ)` for every `x : Ψ → X` in a metric space. -/
theorem limitPoints_eq_clusterPoints_of_isPPlus {ρ : PartitionRegularFun Ω Ψ} (hP : ρ.IsPPlus)
    (x : Ψ → X) : ρ.limitPoints x = ρ.clusterPoints x := by
  refine Set.Subset.antisymm (ρ.limitPoints_subset_clusterPoints x) fun p hp ↦ ?_
  let A : ℕ → Set Ψ := fun n ↦ {s : Ψ | x s ∈ Metric.ball p ((2 : ℝ)⁻¹ ^ n)}
  have hA : Antitone A := fun m n hmn s hs ↦ Metric.ball_subset_ball
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) hs
  have hpos : ∀ n, A n ∉ ρ.generatedIdeal := fun n ↦
    (mem_clusterPoints_iff_notMem_generatedIdeal.mp hp) _ (Metric.ball_mem_nhds p (by positivity))
  obtain ⟨F, hF⟩ := (isPPlus_iff.mp hP) hA hpos
  rw [mem_limitPoints_iff]
  refine ⟨F, tendstoSubseq_iff.mpr fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨K, hK⟩ := subsetsMod_iff.mp (hF n)
  exact ⟨K, fun s hs ↦ hball (Metric.ball_subset_ball hn.le (hK hs))⟩

/-- In any metric space with an accumulation point, `ρ` satisfies `P⁺` if and only if
`Λ_x(ρ) = Γ_x(ρ)` for every `x : Ψ → X`. -/
theorem isPPlus_iff_forall_limitPoints_eq_clusterPoints
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPPlus ↔ ∀ x : Ψ → X, ρ.limitPoints x = ρ.clusterPoints x := by
  refine ⟨fun hP x ↦ ρ.limitPoints_eq_clusterPoints_of_isPPlus hP x, fun h ↦ ?_⟩
  by_contra hnot
  rw [isPPlus_iff] at hnot
  push Not at hnot
  obtain ⟨A, hA, hpos, hno⟩ := hnot
  obtain ⟨p, hp⟩ := hX
  let y := accPtSeq hp
  let x := piecewiseMetricSeq A y p
  have hcl : p ∈ ρ.clusterPoints x :=
    clusterPoint_piecewiseMetricSeq hA hpos (accPtSeq_strictAnti hp).antitone
      (accPtSeq_dist_tendsto hp)
  have hnlim : p ∉ ρ.limitPoints x :=
    notMem_limitPoints_piecewiseMetricSeq hA hno (accPtSeq_pos hp)
      (accPtSeq_strictAnti hp).antitone
  exact hnlim (h x ▸ hcl)

/-- If `ρ` satisfies `¬ ρ.IsPPlus`, then in any metric space with an accumulation point there exists
`x : Ψ → X` with `Λ_x(ρ) ≠ Γ_x(ρ)`. -/
theorem exists_limitPoints_ne_clusterPoints_of_not_isPPlus
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) {ρ : PartitionRegularFun Ω Ψ}
    (hP : ¬ ρ.IsPPlus) : ∃ x : Ψ → X, ρ.limitPoints x ≠ ρ.clusterPoints x := by
  rw [isPPlus_iff_forall_limitPoints_eq_clusterPoints hX] at hP
  push Not at hP
  exact hP

/-- If `ρ` satisfies `P^|`, then `Λ_x(ρ)` is closed in any metric space for every `x : Ψ → X`. -/
theorem isClosed_limitPoints_of_isPBar {ρ : PartitionRegularFun Ω Ψ} (hP : ρ.IsPBar)
    (x : Ψ → X) : IsClosed (ρ.limitPoints x) := by
  refine IsSeqClosed.isClosed fun u p hu hlim ↦ ?_
  by_cases heq : ∃ n, u n = p
  · obtain ⟨n, rfl⟩ := heq
    exact hu n
  push Not at heq
  let k := seqSubseqIndex u p heq hlim
  let r : ℕ → ℝ := fun n ↦ dist (u (k n)) p
  have hr_pos : ∀ n, 0 < r n := fun n ↦ dist_pos.mpr (heq (k n))
  have hr_succ : ∀ n, r (n + 1) < r n / 2 := seqSubseqIndex_dist_succ u p heq hlim
  have hr_lt : ∀ n, r (n + 1) < r n := fun n ↦ (hr_succ n).trans (half_lt_self (hr_pos n))
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) :=
    tendsto_zero_of_succ_lt_half (fun _ ↦ dist_nonneg) hr_succ
  let δ : ℕ → ℝ := fun n ↦ match n with
    | 0 => 2 * r 0
    | m + 1 => (r m + r (m + 1)) / 2
  have hδ_between : ∀ n, δ (n + 1) < r n ∧ r n < δ n := by
    intro n
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change (r 0 + r 1) / 2 < r 0
        linarith [hr_lt 0]
      · change r 0 < 2 * r 0
        linarith [hr_pos 0]
    | succ m =>
      refine ⟨?_, ?_⟩
      · change (r (m + 1) + r (m + 2)) / 2 < r (m + 1)
        linarith [hr_lt (m + 1)]
      · change r (m + 1) < (r m + r (m + 1)) / 2
        linarith [hr_lt m]
  have hδ_anti : StrictAnti δ := strictAnti_nat_of_succ_lt fun n ↦
    (hδ_between n).1.trans (hδ_between n).2
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ (hr_pos n).trans (hδ_between n).2
  have hδ_tend : Filter.Tendsto δ Filter.atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_tend
      (fun n ↦ (hδ_pos (n + 1)).le) (fun n ↦ (hδ_between n).1.le)
  let A : ℕ → Set Ψ := fun n ↦ {s : Ψ | x s ∈ Metric.ball p (δ n)}
  have hA_anti : Antitone A := fun m n hmn s hs ↦
    Metric.ball_subset_ball (hδ_anti.antitone hmn) hs
  have hA_diff : ∀ n, A n \ A (n + 1) ∉ ρ.generatedIdeal := by
    intro n
    let U : Set X := Metric.ball p (δ n) \ Metric.closedBall p (δ (n + 1))
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have huk_mem : u (k n) ∈ U := ⟨Metric.mem_ball.mpr (hδ_between n).2,
      fun hle ↦ not_lt_of_ge (Metric.mem_closedBall.mp hle) (hδ_between n).1⟩
    obtain ⟨F_n, hF_n⟩ := mem_limitPoints_iff.mp (hu (k n))
    obtain ⟨K, hK⟩ := (tendstoSubseq_iff.mp hF_n) U (hU_open.mem_nhds huk_mem)
    refine notMem_generatedIdeal_iff.mpr ⟨ρ.sdiffSub F_n K, fun s hs ↦ ?_⟩
    have hxs := hK s hs
    exact ⟨hxs.1, fun hmem ↦ hxs.2 (Metric.ball_subset_closedBall hmem)⟩
  have hA_pos : ∀ n, A n ∉ ρ.generatedIdeal := fun n hmem ↦
    hA_diff n (ρ.generatedIdeal.subset_mem Set.sdiff_subset hmem)
  obtain ⟨F, hF⟩ := (isPBar_iff.mp hP) hA_anti hA_pos hA_diff
  rw [mem_limitPoints_iff]
  refine ⟨F, tendstoSubseq_iff.mpr fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hδ_tend ε hε
  have hδn : δ n < ε := by
    simpa [Real.dist_eq, abs_of_pos (hδ_pos n)] using hn n le_rfl
  obtain ⟨K, hK⟩ := subsetsMod_iff.mp (hF n)
  exact ⟨K, fun s hs ↦ hball (Metric.ball_subset_ball hδn.le (hK hs))⟩

/-- In any metric space with an accumulation point, `ρ` satisfies `P^|` if and only if `Λ_x(ρ)` is
closed for every `x : Ψ → X`. -/
theorem isPBar_iff_forall_isClosed_limitPoints
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPBar ↔ ∀ x : Ψ → X, IsClosed (ρ.limitPoints x) := by
  refine ⟨fun hP x ↦ ρ.isClosed_limitPoints_of_isPBar hP x, fun h ↦ ?_⟩
  by_contra hnot
  rw [isPBar_iff] at hnot
  push Not at hnot
  obtain ⟨A, hA, _, hdiff, hno⟩ := hnot
  obtain ⟨p, hp⟩ := hX
  let y := accPtSeq hp
  let x := piecewiseMetricSeq A y p
  have hy_mem : ∀ n, y n ∈ ρ.limitPoints x := by
    intro n
    obtain ⟨F_n, hF_n⟩ := notMem_generatedIdeal_iff.mp (hdiff n)
    rw [mem_limitPoints_iff]
    refine ⟨F_n, tendstoSubseq_iff.mpr fun U hU ↦ ⟨∅, fun s hs ↦ ?_⟩⟩
    rw [sdiffSub_empty] at hs
    change piecewiseMetricSeq A y p s ∈ U
    rw [piecewiseMetricSeq_of_mem_sdiff hA y p (hF_n hs)]
    exact mem_of_mem_nhds hU
  have hp_mem : p ∈ ρ.limitPoints x :=
    (h x).mem_of_tendsto (accPtSeq_tendsto hp) (Filter.Eventually.of_forall hy_mem)
  exact notMem_limitPoints_piecewiseMetricSeq hA hno (accPtSeq_pos hp)
    (accPtSeq_strictAnti hp).antitone hp_mem

/-- If `ρ` satisfies `¬ ρ.IsPBar`, then in any metric space with an accumulation point there exists
`x : Ψ → X` such that `Λ_x(ρ)` is not closed. -/
theorem exists_not_isClosed_limitPoints_of_not_isPBar
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) {ρ : PartitionRegularFun Ω Ψ}
    (hP : ¬ ρ.IsPBar) : ∃ x : Ψ → X, ¬ IsClosed (ρ.limitPoints x) := by
  rw [isPBar_iff_forall_isClosed_limitPoints hX] at hP
  push Not at hP
  exact hP

/-- If `ρ` satisfies `P⁻`, then in any locally compact metric space every isolated point of
`Γ_x(ρ)` belongs to `Λ_x(ρ)`. -/
theorem isolated_clusterPoints_mem_limitPoints_of_isPMinus [LocallyCompactSpace X]
    {ρ : PartitionRegularFun Ω Ψ} (hP : ρ.IsPMinus) (x : Ψ → X) {p : X}
    (hp : p ∈ ρ.clusterPoints x) (hiso : ¬ AccPt p (Filter.principal (ρ.clusterPoints x))) :
    p ∈ ρ.limitPoints x := by
  obtain ⟨U, hU_nhds, hU_inter⟩ :=
    (isolated_mem_iff_nhds_inter_eq_singleton.mp ⟨hp, hiso⟩).2
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ),
      IsCompact (Metric.closedBall p r) ∧ Metric.closedBall p r ⊆ U :=
    (Metric.eventually_isCompact_closedBall p).and (eventually_closedBall_subset hU_nhds)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n₀, hn₀_compact, hn₀_sub⟩ := (htend.eventually hev).exists
  let A : ℕ → Set Ψ := fun n ↦ {s : Ψ | x s ∈ Metric.closedBall p ((2 : ℝ)⁻¹ ^ (n₀ + n))}
  have hA_anti : Antitone A := fun m n hmn s hs ↦
    Metric.closedBall_subset_closedBall
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_left hmn n₀)) hs
  have hA_pos : ∀ n, A n ∉ ρ.generatedIdeal := fun n ↦
    (mem_clusterPoints_iff_notMem_generatedIdeal.mp hp) _
      (Metric.closedBall_mem_nhds p (by positivity))
  have hA_diff : ∀ n, A n \ A (n + 1) ∈ ρ.generatedIdeal := by
    intro n
    by_contra hdiff
    let Z : Set X :=
      Metric.closedBall p ((2 : ℝ)⁻¹ ^ (n₀ + n)) \ Metric.ball p ((2 : ℝ)⁻¹ ^ (n₀ + n + 1))
    have hZ_closed : IsClosed Z := Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
    have hZ_sub : Z ⊆ Metric.closedBall p ((2 : ℝ)⁻¹ ^ n₀) :=
      Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n₀ n)))
    have hZ_compact : IsCompact Z := hn₀_compact.of_isClosed_subset hZ_closed hZ_sub
    have hxS : ∀ s ∈ A n \ A (n + 1), x s ∈ Z := fun s hs ↦
      ⟨hs.1, fun hball ↦ hs.2 (Metric.ball_subset_closedBall hball)⟩
    obtain ⟨p', hp'Z, hp'cl⟩ := exists_clusterPoint_mem_of_isCompact hZ_compact hdiff hxS
    have hp'_ne : p' ≠ p := fun heq ↦
      hp'Z.2 (heq ▸ Metric.mem_ball_self (by positivity))
    have hp'_mem : p' ∈ U ∩ ρ.clusterPoints x := ⟨hn₀_sub (hZ_sub hp'Z), hp'cl⟩
    rw [hU_inter, Set.mem_singleton_iff] at hp'_mem
    exact hp'_ne hp'_mem
  obtain ⟨F, hF⟩ := (isPMinus_iff.mp hP) hA_anti hA_pos hA_diff
  rw [mem_limitPoints_iff]
  refine ⟨F, tendstoSubseq_iff.mpr fun V hV ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hm' : (2 : ℝ)⁻¹ ^ (n₀ + m) < ε :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m n₀)).trans_lt hm
  obtain ⟨K, hK⟩ := subsetsMod_iff.mp (hF m)
  exact ⟨K, fun s hs ↦ hball (Metric.closedBall_subset_ball hm' (hK hs))⟩

/-- In any locally compact metric space with an accumulation point, `ρ` satisfies `P⁻` if and only
if every isolated point of `Γ_x(ρ)` belongs to `Λ_x(ρ)` for every `x : Ψ → X`. -/
theorem isPMinus_iff_forall_isolated_clusterPoints_mem_limitPoints [LocallyCompactSpace X]
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPMinus ↔
      ∀ (x : Ψ → X) (p : X),
        p ∈ ρ.clusterPoints x → ¬ AccPt p (Filter.principal (ρ.clusterPoints x)) →
          p ∈ ρ.limitPoints x := by
  refine ⟨fun hP x p hp hiso ↦ ρ.isolated_clusterPoints_mem_limitPoints_of_isPMinus hP x hp hiso,
    fun h ↦ ?_⟩
  by_contra hnot
  rw [isPMinus_iff] at hnot
  push Not at hnot
  obtain ⟨A, hA, hpos, hdiff, hno⟩ := hnot
  obtain ⟨p, hp⟩ := hX
  let y := accPtSeq hp
  let x := piecewiseMetricSeq A y p
  have hcl_sub : ρ.clusterPoints x ⊆ insert p (Set.range y) := by
    have hclosed : IsClosed (insert p (Set.range y)) :=
      (accPtSeq_tendsto hp).isCompact_insert_range.isClosed
    intro z hz
    by_contra hz_not
    obtain ⟨F, hF⟩ := (mem_clusterPoints_iff.mp hz) (insert p (Set.range y))ᶜ
      (hclosed.isOpen_compl.mem_nhds hz_not)
    obtain ⟨s₀, hs₀⟩ := (ρ.toFun F).nonempty
    exact (hF hs₀) (piecewiseMetricSeq_mem_range A y p s₀)
  have hyn_not_cl : ∀ n : ℕ, 1 ≤ n → y n ∉ ρ.clusterPoints x := by
    intro n hn hycl
    let δ : ℝ :=
      min (dist (y (n - 1)) p - dist (y n) p) (dist (y n) p - dist (y (n + 1)) p)
    have hanti_y := accPtSeq_strictAnti hp
    have hδ_pos : 0 < δ := lt_min
      (sub_pos.mpr (hanti_y (Nat.sub_lt hn Nat.zero_lt_one)))
      (sub_pos.mpr (hanti_y (Nat.lt_succ_self n)))
    have hp_not : p ∉ Metric.ball (y n) δ := by
      rw [Metric.mem_ball, dist_comm, not_lt]
      have hmin : δ ≤ dist (y n) p - dist (y (n + 1)) p := min_le_right _ _
      linarith [accPtSeq_pos hp (n + 1)]
    have hyk_not : ∀ k : ℕ, k ≠ n → y k ∉ Metric.ball (y n) δ := by
      intro k hne hball
      rw [Metric.mem_ball] at hball
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk_le : k ≤ n - 1 := Nat.le_pred_of_lt hlt
        have h1 : δ ≤ dist (y (n - 1)) p - dist (y n) p := min_le_left _ _
        have h2 : dist (y (n - 1)) p ≤ dist (y k) p := hanti_y.antitone hk_le
        have h3 : dist (y k) p ≤ dist (y k) (y n) + dist (y n) p := dist_triangle _ _ _
        linarith
      · have hk_ge : n + 1 ≤ k := hgt
        have h1 : δ ≤ dist (y n) p - dist (y (n + 1)) p := min_le_right _ _
        have h2 : dist (y k) p ≤ dist (y (n + 1)) p := hanti_y.antitone hk_ge
        have h3 : dist (y n) p ≤ dist (y n) (y k) + dist (y k) p := dist_triangle _ _ _
        rw [dist_comm (y k) (y n)] at hball
        linarith
    have hpre_sub : {s : Ψ | x s ∈ Metric.ball (y n) δ} ⊆ A n \ A (n + 1) := by
      intro s hs
      classical
      change piecewiseMetricSeq A y p s ∈ Metric.ball (y n) δ at hs
      unfold piecewiseMetricSeq at hs
      split_ifs at hs with hs0 hall
      · exact absurd hs hp_not
      · have hsm := piecewiseMetricSeq_find_mem_sdiff hs0 hall
        have hmn : Nat.find (piecewiseMetricSeq_exists_not_mem_succ hs0 hall) = n := by
          by_contra hne
          exact hyk_not _ hne hs
        exact hmn ▸ hsm
      · exact absurd hs (hyk_not 0 (by omega))
    have hpre_ideal : {s : Ψ | x s ∈ Metric.ball (y n) δ} ∈ ρ.generatedIdeal :=
      ρ.generatedIdeal.subset_mem hpre_sub (hdiff n)
    exact (mem_clusterPoints_iff_notMem_generatedIdeal.mp hycl)
      (Metric.ball (y n) δ) (Metric.ball_mem_nhds (y n) hδ_pos) hpre_ideal
  have hp_cl : p ∈ ρ.clusterPoints x :=
    clusterPoint_piecewiseMetricSeq hA hpos (accPtSeq_strictAnti hp).antitone
      (accPtSeq_dist_tendsto hp)
  have hiso : ¬ AccPt p (Filter.principal (ρ.clusterPoints x)) := by
    rw [accPt_iff_nhds]
    push Not
    refine ⟨Metric.ball p (dist (y 0) p), Metric.ball_mem_nhds p (accPtSeq_pos hp 0), ?_⟩
    rintro z ⟨hz_ball, hz_cl⟩
    rcases hcl_sub hz_cl with rfl | ⟨n, rfl⟩
    · rfl
    · cases n with
      | zero =>
        rw [Metric.mem_ball] at hz_ball
        exact absurd hz_ball (lt_irrefl _)
      | succ k => exact absurd hz_cl (hyn_not_cl (k + 1) (Nat.succ_pos k))
  have hnlim : p ∉ ρ.limitPoints x :=
    notMem_limitPoints_piecewiseMetricSeq hA hno (accPtSeq_pos hp)
      (accPtSeq_strictAnti hp).antitone
  exact hnlim (h x p hp_cl hiso)

end MetricCharacterizations

end PartitionRegularFun

end Papers.arxiv_2601_12187
