module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2607_14048.CommunityThreshold
public import Papers.arxiv_2607_14048.SISEquilibrium

/-!
# Community-Level SIS Dynamics, Threshold Regimes, and Remark 2 Propagation

This module formalizes Section 4 (`\label{sec4}`, lines 386–532) of Hoang Phi Dung and
Nguyen Hong Phuc, *An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`), building on
`Papers.arxiv_2607_14048.CommunityThreshold` and `Papers.arxiv_2607_14048.SISEquilibrium`:

1. **Community structural and spectral metrics (Section 4.2, lines 398–405)**:
   lower bound `2 ≤ communityCard C` on nontrivial communities and nonnegativity of the spectral
   gap `communityThresholdGap G C = τ_g - τ ≥ 0`.
2. **Community aggregate infection quantity and dynamic regimes (Section 4.3, lines 470–531)**:
   - Nonnegativity, cardinality upper bound, zero-locus characterization, and `ℓ¹` norm identity
     `Q_g(p) = ∑_{i ∈ C_g} |p_i| = ‖WithLp.toLp 1 (p|_{C_g})‖`.
   - **Case 1 (`β / δ < τ`, in particular `β / δ = 0.95 τ`, lines 481–504)**: automatic derivation
     of `0 < β < δ ≤ 1`, exponential decay `Q_g(t) ≤ M r^t`, and convergence `Q_g(t) → 0`.
   - **Case 2 (`β / δ = (τ_min + τ_max) / 2`, lines 505–528)**: strict sandwiching
     `τ ≤ τ_min < β / δ < τ_max`, automatic derivation of `0 < β < δ ≤ 1`, and convergence
     `Q_g(t) → Q_g(p*) > 0` for `0 < δ < 1` from any nonzero seed.
   - **Remark 2 (lines 529–531)**: inter-community boundary-edge existence on connected networks
     and finite-time simultaneous positivity of `Q_g(t)` across all communities.

## Main declarations

- **Community metrics (Section 4.2)**: `communityCard_ge_two_of_nontrivial`,
  `communityThresholdGap_nonneg`.
- **Aggregate infection & `ℓ¹` equivalence (Section 4.3)**: `aggregateInfectionQuantity_nonneg`,
  `aggregateInfectionQuantity_le_card`, `aggregateInfectionQuantity_eq_zero_iff`,
  `aggregateInfectionQuantity_eq_sum_abs`, `aggregateInfectionQuantity_eq_norm_L1`.
- **Case 1 & Case 2 regimes (Section 4.3)**:
  `aggregateInfectionQuantity_le_exp_of_lt_globalEpidemicThreshold`,
  `tendsto_aggregateInfectionQuantity_zero_of_lt_globalEpidemicThreshold`,
  `case1_rate_bounds`, `tendsto_aggregateInfectionQuantity_zero_case1`,
  `midpointThresholdRegime_bounds`,
  `tendsto_aggregateInfectionQuantity_pos_of_gt_globalEpidemicThreshold`,
  `tendsto_aggregateInfectionQuantity_pos_case2`.
- **Remark 2 boundary propagation**: `exists_adj_boundary_of_connected`,
  `exists_community_boundary_adj`, `exists_time_aggregateInfectionQuantity_pos`,
  `exists_time_forall_aggregateInfectionQuantity_pos`.

## Source correspondence

Corresponds to `Dung-Phuc-Eidt2026.tex` (`\label{sec4}`,
lines 386–532):
- Section 4.2 (lines 398–405): `communityCard_ge_two_of_nontrivial`,
  `communityThresholdGap_nonneg` (with `communityRank_*` in `CommunityThreshold.lean`).
- Section 4.3 `Q_g(t)` formula (lines 470–477): `aggregateInfectionQuantity_*`,
  `aggregateInfectionQuantity_eq_norm_L1`.
- Section 4.3 Case 1 (lines 481–504): `case1_rate_bounds`,
  `aggregateInfectionQuantity_le_exp_of_lt_globalEpidemicThreshold`,
  `tendsto_aggregateInfectionQuantity_zero_of_lt_globalEpidemicThreshold`,
  `tendsto_aggregateInfectionQuantity_zero_case1`.
- Section 4.3 Case 2 (lines 505–528): `midpointThresholdRegime_bounds`,
  `tendsto_aggregateInfectionQuantity_pos_of_gt_globalEpidemicThreshold`,
  `tendsto_aggregateInfectionQuantity_pos_case2`.
- Section 4.3 Remark 2 (lines 529–531): `exists_adj_boundary_of_connected`,
  `exists_community_boundary_adj`, `exists_time_aggregateInfectionQuantity_pos`,
  `exists_time_forall_aggregateInfectionQuantity_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter
open scoped Matrix

/-! ### 1. Community Structural and Spectral Metrics (Section 4.2) -/

section CommunityMetrics

/-- Any nontrivial community `C` has cardinality at least `2`. -/
theorem communityCard_ge_two_of_nontrivial {V : Type*} (C : Set V) [Fintype C] [Nontrivial C] :
    2 ≤ communityCard C := by
  rw [communityCard_def]
  exact Fintype.one_lt_card

/-- Nonnegativity of the community threshold gap `τ_g - τ ≥ 0` on any nontrivial connected
community `C`. -/
theorem communityThresholdGap_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    [Nontrivial C] (hC : (G.induce C).Connected) :
    0 ≤ communityThresholdGap G C := by
  rw [communityThresholdGap_def, sub_nonneg]
  exact Connected.localEpidemicThreshold_ge_globalEpidemicThreshold G C hC

end CommunityMetrics

/-! ### 2. Aggregate Infection Quantity and Dynamic Regimes (Section 4.3) -/

section AggregateDynamics

/-- Nonnegativity of `aggregateInfectionQuantity C p` when `p` is entrywise nonnegative. -/
theorem aggregateInfectionQuantity_nonneg {V : Type*} (C : Set V) [Fintype C] {p : V → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    0 ≤ aggregateInfectionQuantity C p := by
  rw [aggregateInfectionQuantity_def]
  exact Finset.sum_nonneg fun i _ ↦ hp i.1

/-- Upper bound `Q_g ≤ |C_g|` when `p_i ≤ 1` for all `i`. -/
theorem aggregateInfectionQuantity_le_card {V : Type*} (C : Set V) [Fintype C] {p : V → ℝ}
    (hp : ∀ i, p i ≤ 1) :
    aggregateInfectionQuantity C p ≤ (communityCard C : ℝ) := by
  rw [aggregateInfectionQuantity_def, communityCard_def]
  calc
    ∑ i : C, p i.1 ≤ ∑ _ : C, (1 : ℝ) := Finset.sum_le_sum fun (i : C) _ ↦ hp i.1
    _ = (Fintype.card C : ℝ) := by simp

/-- When `p` is entrywise nonnegative, `Q_g = 0` if and only if `p_i = 0` for all `i ∈ C`. -/
theorem aggregateInfectionQuantity_eq_zero_iff {V : Type*} (C : Set V) [Fintype C]
    {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) :
    aggregateInfectionQuantity C p = 0 ↔ ∀ i : C, p i.1 = 0 := by
  rw [aggregateInfectionQuantity_def]
  simpa using Finset.sum_eq_zero_iff_of_nonneg
    (s := (Finset.univ : Finset C)) fun (i : C) _ ↦ hp i.1

/-- For entrywise nonnegative `p`, `aggregateInfectionQuantity C p = ∑ i : C, |p i.1|`. -/
theorem aggregateInfectionQuantity_eq_sum_abs {V : Type*} (C : Set V) [Fintype C] {p : V → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    aggregateInfectionQuantity C p = ∑ i : C, |p i.1| := by
  rw [aggregateInfectionQuantity_def]
  exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hp i.1)).symm

/-- Exact equivalence with the `ℓ¹` norm on `PiLp 1 (fun _ : C ↦ ℝ)`:
`Q_g(p) = ‖WithLp.toLp 1 (fun i : C ↦ p i.1)‖`. -/
theorem aggregateInfectionQuantity_eq_norm_L1 {V : Type*} (C : Set V) [Fintype C] {p : V → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    aggregateInfectionQuantity C p = ‖WithLp.toLp 1 (fun i : C ↦ p i.1)‖ := by
  rw [aggregateInfectionQuantity_eq_sum_abs C hp, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- Exponential upper bound for community aggregate infection below threshold: on any connected
graph `G` on a nontrivial vertex type, when `β / δ < τ`, `Q_g(t) ≤ M * r^t` with `M > 0` and
`r ∈ [0, 1)` for every initial state in `[0, 1]^V`. -/
theorem aggregateInfectionQuantity_le_exp_of_lt_globalEpidemicThreshold
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G)
    (C : Set V) [Fintype C] :
    ∃ M > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ (p₀ : V → ℝ), (∀ j, p₀ j ∈ Set.Icc 0 1) →
        ∀ t : ℕ, aggregateInfectionQuantity C (sisTrajectory G β δ p₀ t) ≤ M * r ^ t := by
  obtain ⟨K, _, r, ⟨hr₀, hr₁⟩, hdecay⟩ :=
    (diesOutExponentially_iff G β δ).mp
      (Connected.diesOutExponentially_of_lt_globalEpidemicThreshold hG hβ₀ hβ₁ hδ₀ hδ₁ hlt)
  refine ⟨max 1 ((Fintype.card C : ℝ) * K), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    r, ⟨hr₀, hr₁⟩, fun p₀ hp₀ t ↦ ?_⟩
  rw [aggregateInfectionQuantity_def]
  have hsum :
      ∑ i : C, sisTrajectory G β δ p₀ t i.1 ≤ (Fintype.card C : ℝ) * K * r ^ t := by
    calc
      ∑ i : C, sisTrajectory G β δ p₀ t i.1 ≤ ∑ _ : C, K * r ^ t :=
        Finset.sum_le_sum fun i _ ↦ hdecay p₀ hp₀ t i.1
      _ = (Fintype.card C : ℝ) * K * r ^ t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr₀ t))

/-- Asymptotic community extinction below threshold: whenever `β / δ < τ` on a connected graph
`G` on a nontrivial vertex type, `Q_g(t) → 0` as `t → ∞` for every community `C`. -/
theorem tendsto_aggregateInfectionQuantity_zero_of_lt_globalEpidemicThreshold
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G)
    (C : Set V) [Fintype C] {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) :
    Tendsto (fun t ↦ aggregateInfectionQuantity C (sisTrajectory G β δ p₀ t))
      atTop (nhds 0) := by
  obtain ⟨M, _, r, ⟨hr₀, hr₁⟩, hdecay⟩ :=
    aggregateInfectionQuantity_le_exp_of_lt_globalEpidemicThreshold
      hG hβ₀ hβ₁ hδ₀ hδ₁ hlt C
  have hgeom : Tendsto (fun t : ℕ ↦ M * r ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun t ↦ aggregateInfectionQuantity_nonneg C fun j ↦
      (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀.le hδ₁ hp₀ t j).1)
    (fun t ↦ hdecay p₀ hp₀ t)

/-- Automatic parameter admissibility at `β / δ = 0.95 τ`: `0 < δ ≤ 1` and
`β / δ = 0.95 τ` automatically force `0 < β < δ ≤ 1` and `β / δ < τ`. -/
theorem case1_rate_bounds {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrate : effectiveSpreadingRate β δ = (95 / 100 : ℝ) * globalEpidemicThreshold G) :
    0 < β ∧ β < δ ∧ β < 1 ∧ effectiveSpreadingRate β δ < globalEpidemicThreshold G := by
  have hτ₀ : 0 < globalEpidemicThreshold G := Connected.globalEpidemicThreshold_pos hG
  have hτ₁ : globalEpidemicThreshold G ≤ 1 := Connected.globalEpidemicThreshold_le_one hG
  have hdiv : β / δ = (95 / 100 : ℝ) * globalEpidemicThreshold G := by
    simpa [effectiveSpreadingRate_def] using hrate
  have hβ_eq : β = ((95 / 100 : ℝ) * globalEpidemicThreshold G) * δ :=
    (div_eq_iff hδ₀.ne').mp hdiv
  have hrate_pos : 0 < (95 / 100 : ℝ) * globalEpidemicThreshold G := mul_pos (by norm_num) hτ₀
  have hrate_lt1 : (95 / 100 : ℝ) * globalEpidemicThreshold G < 1 := by linarith
  have hβ_pos : 0 < β := hβ_eq ▸ mul_pos hrate_pos hδ₀
  have hβ_lt_δ : β < δ := by
    calc
      β = ((95 / 100 : ℝ) * globalEpidemicThreshold G) * δ := hβ_eq
      _ < 1 * δ := mul_lt_mul_of_pos_right hrate_lt1 hδ₀
      _ = δ := one_mul δ
  exact ⟨hβ_pos, hβ_lt_δ, hβ_lt_δ.trans_le hδ₁, by linarith⟩

/-- Sub-threshold extinction at `β / δ = 0.95 τ`: whenever `0 < δ ≤ 1` and `β / δ = 0.95 τ`,
we automatically have `0 < β < 1` and `Q_g(t) → 0` as `t → ∞` in every community `C`. -/
theorem tendsto_aggregateInfectionQuantity_zero_case1
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrate : effectiveSpreadingRate β δ = (95 / 100 : ℝ) * globalEpidemicThreshold G)
    (C : Set V) [Fintype C] {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) :
    Tendsto (fun t ↦ aggregateInfectionQuantity C (sisTrajectory G β δ p₀ t))
      atTop (nhds 0) := by
  obtain ⟨hβ₀, _, hβ₁, hlt⟩ := case1_rate_bounds hG hδ₀ hδ₁ hrate
  exact tendsto_aggregateInfectionQuantity_zero_of_lt_globalEpidemicThreshold
    hG hβ₀.le hβ₁.le hδ₀ hδ₁ hlt C hp₀

/-- Midpoint threshold regime bounds: when `τ_min < τ_max`, `0 < δ ≤ 1`, and
`β / δ = (τ_min + τ_max) / 2`, we have `τ ≤ τ_min < β / δ < τ_max` together with automatic
parameter admissibility `0 < β < δ ≤ 1`. -/
theorem midpointThresholdRegime_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K : ℕ} (hK : 0 < K) (C : Fin K → Set V) [∀ g, Fintype (C g)]
    [∀ g, DecidableRel (G.induce (C g)).Adj] (hpart : IsCommunityPartition G C) {β δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsep : sortedEpidemicThresholdSet G C ⟨0, hK⟩ <
      sortedEpidemicThresholdSet G C ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (hrate : effectiveSpreadingRate β δ =
      (sortedEpidemicThresholdSet G C ⟨0, hK⟩ +
        sortedEpidemicThresholdSet G C ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) / 2) :
    globalEpidemicThreshold G ≤ sortedEpidemicThresholdSet G C ⟨0, hK⟩ ∧
      sortedEpidemicThresholdSet G C ⟨0, hK⟩ < effectiveSpreadingRate β δ ∧
      effectiveSpreadingRate β δ <
        sortedEpidemicThresholdSet G C ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ∧
      0 < β ∧ β < δ ∧ β < 1 := by
  have hmin_pos : 0 < sortedEpidemicThresholdSet G C ⟨0, hK⟩ :=
    sortedEpidemicThresholdSet_pos G hpart ⟨0, hK⟩
  have hmax_le : sortedEpidemicThresholdSet G C ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ 1 := by
    rw [sortedEpidemicThresholdSet_def, epidemicThresholdTuple_def]
    let idx := Tuple.sort (epidemicThresholdTuple G C) ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    have := hpart.nontrivial idx
    exact localEpidemicThreshold_le_one G (C idx) (hpart.connected idx)
  have hrate_pos : 0 < effectiveSpreadingRate β δ := by linarith
  have hrate_lt1 : effectiveSpreadingRate β δ < 1 := by linarith
  have hdiv : β / δ = effectiveSpreadingRate β δ := by rw [effectiveSpreadingRate_def]
  have hβ_eq : β = effectiveSpreadingRate β δ * δ := (div_eq_iff hδ₀.ne').mp hdiv
  have hβ_pos : 0 < β := hβ_eq ▸ mul_pos hrate_pos hδ₀
  have hβ_lt_δ : β < δ := by
    calc
      β = effectiveSpreadingRate β δ * δ := hβ_eq
      _ < 1 * δ := mul_lt_mul_of_pos_right hrate_lt1 hδ₀
      _ = δ := one_mul δ
  exact ⟨globalEpidemicThreshold_le_sortedEpidemicThresholdSet G hpart ⟨0, hK⟩,
    by linarith, by linarith, hβ_pos, hβ_lt_δ, hβ_lt_δ.trans_le hδ₁⟩

/-- Super-threshold community convergence: when `0 < β ≤ 1`, `0 < δ < 1`, and `τ < β / δ` on a
connected nontrivial graph, starting from any `p₀ ∈ [0, 1]^V` with at least one infected seed,
every nonempty community's aggregate infection satisfies `Q_g(t) → Q_g(p*) > 0` as `t → ∞`. -/
theorem tendsto_aggregateInfectionQuantity_pos_of_gt_globalEpidemicThreshold
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ)
    (C : Set V) [Fintype C] [Nonempty C] {p₀ : V → ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < p₀ s) :
    0 < aggregateInfectionQuantity C (sisEndemicEquilibrium G β δ) ∧
      Tendsto (fun t ↦ aggregateInfectionQuantity C (sisTrajectory G β δ p₀ t))
        atTop (nhds (aggregateInfectionQuantity C (sisEndemicEquilibrium G β δ))) := by
  have hpStar_Ioc := sisEndemicEquilibrium_mem_Ioc hG hβ₀.le hβ₁ hδ₀ hδ₁.le hgt
  refine ⟨?_, ?_⟩
  · obtain ⟨c⟩ := ‹Nonempty C›
    rw [aggregateInfectionQuantity_def]
    have hc_pos : 0 < sisEndemicEquilibrium G β δ c.1 := (hpStar_Ioc c.1).1
    have hnn : ∀ i ∈ (Finset.univ : Finset C), 0 ≤ sisEndemicEquilibrium G β δ i.1 := fun i _ ↦
      (hpStar_Ioc i.1).1.le
    exact hc_pos.trans_le (Finset.single_le_sum hnn (Finset.mem_univ c))
  · have htraj :=
      Connected.tendsto_sisTrajectory_endemicEquilibrium hG hβ₀ hβ₁ hδ₀ hδ₁ hgt hp₀ hseed
    have hcont : Continuous (fun p : V → ℝ ↦ aggregateInfectionQuantity C p) := by
      have hfn : (fun p : V → ℝ ↦ aggregateInfectionQuantity C p) =
          fun p ↦ ∑ i : C, p i.1 := funext (aggregateInfectionQuantity_def C)
      rw [hfn]
      classical
      have hsum_cont : ∀ s : Finset C, Continuous (fun p : V → ℝ ↦ ∑ i ∈ s, p i.1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (continuous_apply i.1).add ih
      exact hsum_cont Finset.univ
    exact hcont.continuousAt.tendsto.comp htraj

/-- Midpoint regime positive endemic convergence: when `0 < δ < 1`, `τ_min < τ_max`, and
`β / δ = (τ_min + τ_max) / 2`, every community `C g` satisfies `Q_g(t) → Q_g(p*) > 0` from any
nonzero initial seed `p₀ ∈ [0, 1]^V`. -/
theorem tendsto_aggregateInfectionQuantity_pos_case2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {K : ℕ} (hK : 0 < K) (C : Fin K → Set V) [∀ g, Fintype (C g)]
    [∀ g, DecidableRel (G.induce (C g)).Adj] (hpart : IsCommunityPartition G C)
    {β δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hsep : sortedEpidemicThresholdSet G C ⟨0, hK⟩ <
      sortedEpidemicThresholdSet G C ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (hrate : effectiveSpreadingRate β δ =
      (sortedEpidemicThresholdSet G C ⟨0, hK⟩ +
        sortedEpidemicThresholdSet G C ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) / 2)
    (g : Fin K) {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < p₀ s) :
    0 < aggregateInfectionQuantity (C g) (sisEndemicEquilibrium G β δ) ∧
      Tendsto (fun t ↦ aggregateInfectionQuantity (C g) (sisTrajectory G β δ p₀ t))
        atTop (nhds (aggregateInfectionQuantity (C g) (sisEndemicEquilibrium G β δ))) := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := hpart.nontrivial_vertex
  have : Nonempty (C g) := (hpart.nontrivial g).to_nonempty
  obtain ⟨hτ_le, hmin_lt, _, hβ₀, _, hβ₁⟩ :=
    midpointThresholdRegime_bounds G hK C hpart hδ₀ hδ₁.le hsep hrate
  exact tendsto_aggregateInfectionQuantity_pos_of_gt_globalEpidemicThreshold hG
    hβ₀ hβ₁.le hδ₀ hδ₁ (hτ_le.trans_lt hmin_lt) (C g) hp₀ hseed

/-- Inter-community boundary-edge existence: on any connected graph `G`, every nonempty proper
subset `S` admits an edge `G.Adj u v` with `u ∈ S` and `v ∉ S`. -/
theorem exists_adj_boundary_of_connected {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    {S : Set V} (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  obtain ⟨u₀, hu₀⟩ := hs
  obtain ⟨v₀, hv₀⟩ := hc
  obtain ⟨w⟩ := hG u₀ v₀
  suffices h : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∉ S → ∃ u ∈ S, ∃ v ∉ S, G.Adj u v from
    h w hu₀ hv₀
  intro x y walk
  induction walk with
  | nil =>
    intro hx hy
    exact absurd hx hy
  | @cons x z y hxz _ ih =>
    intro hx hy
    by_cases hz : z ∈ S
    · exact ih hz hy
    · exact ⟨x, hx, z, hz, hxz⟩

/-- In any connected community partition with `K ≥ 2` communities, every community `C g` has at
least one boundary edge leaving `C g`. -/
theorem exists_community_boundary_adj {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    {K : ℕ} (hK : 2 ≤ K) {C : Fin K → Set V} (hC : IsCommunityPartition G C) (g : Fin K) :
    ∃ u ∈ C g, ∃ v ∉ C g, G.Adj u v := by
  let h : Fin K := if g.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : g ≠ h := by
    intro heq
    have hval : g.val = h.val := congrArg Fin.val heq
    by_cases hg0 : g.val = 0
    · simp [h, hg0] at hval
    · simp [h, hg0] at hval
  obtain ⟨u⟩ := (hC.nontrivial g).to_nonempty
  obtain ⟨v⟩ := (hC.nontrivial h).to_nonempty
  have hv_not : v.1 ∉ C g := (Set.disjoint_left.mp (hC.pairwise_disjoint hne.symm)) v.2
  exact exists_adj_boundary_of_connected G hG ⟨u.1, u.2⟩ ⟨v.1, hv_not⟩

/-- On any connected graph `G`, if some seed vertex `s` has `0 < p₀ s` and community `C` is
nonempty, then there exists a time step `t : ℕ` at which
`0 < aggregateInfectionQuantity C (sisTrajectory G β δ p₀ t)`. -/
theorem exists_time_aggregateInfectionQuantity_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < p₀ s)
    (C : Set V) [Fintype C] [Nonempty C] :
    ∃ t : ℕ, 0 < aggregateInfectionQuantity C (sisTrajectory G β δ p₀ t) := by
  obtain ⟨s, hs⟩ := hseed
  obtain ⟨c⟩ := ‹Nonempty C›
  refine ⟨G.dist s c.1, ?_⟩
  rw [aggregateInfectionQuantity_def]
  have hpos_c : 0 < sisTrajectory G β δ p₀ (G.dist s c.1) c.1 :=
    sisTrajectory_pos_at_dist G hβ₀ hβ₁ hδ₀ hδ₁ hp₀ hs (hG s c.1)
  have hnonneg : ∀ i ∈ (Finset.univ : Finset C),
      0 ≤ sisTrajectory G β δ p₀ (G.dist s c.1) i.1 := fun i _ ↦
    (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀ hδ₁ hp₀ (G.dist s c.1) i.1).1
  exact hpos_c.trans_le (Finset.single_le_sum hnonneg (Finset.mem_univ c))

/-- Simultaneous all-community positivity: for any connected community partition and any nonzero
initial seed `p₀ ∈ [0, 1]^V`, when `0 < β ≤ 1` and `0 ≤ δ < 1`, there exists `T : ℕ` such that
for every `t ≥ T` and every community `g`, `0 < Q_g(t)`. -/
theorem exists_time_forall_aggregateInfectionQuantity_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (hseed : ∃ s, 0 < p₀ s)
    {K : ℕ} (C : Fin K → Set V) [∀ g, Fintype (C g)] (hC : IsCommunityPartition G C) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ g : Fin K,
      0 < aggregateInfectionQuantity (C g) (sisTrajectory G β δ p₀ t) := by
  obtain ⟨T, hT⟩ := sisTrajectory_pos_of_connected G hG hβ₀ hβ₁ hδ₀ hδ₁ hp₀ hseed
  refine ⟨T, fun t ht g ↦ ?_⟩
  obtain ⟨c⟩ := (hC.nontrivial g).to_nonempty
  rw [aggregateInfectionQuantity_def]
  have hpos_c : 0 < sisTrajectory G β δ p₀ t c.1 := hT t ht c.1
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (C g)),
      0 ≤ sisTrajectory G β δ p₀ t i.1 := fun i _ ↦
    (sisTrajectory_mem_Icc G hβ₀.le hβ₁ hδ₀ hδ₁.le hp₀ t i.1).1
  exact hpos_c.trans_le (Finset.single_le_sum hnonneg (Finset.mem_univ c))

end AggregateDynamics

end Papers.arxiv_2607_14048
