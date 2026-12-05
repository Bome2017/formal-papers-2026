module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Search and Rescue on the Plane", arXiv:2608.12039,
   https://arxiv.org/abs/2608.12039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12039.Model
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Canonical Structure of Optimal Planar Search-and-Rescue Algorithms

This module establishes the structural reduction of Section 2.2 (`thm:algorithm_form`) of
*Search and Rescue on the Plane* (`arXiv:2608.12039`) and computes the exact delivery times of the
algorithm family `A_s` (`alg:as`).

## Main definitions

* `OnlineAlgorithm.blindSearch`: the unique blind unit-speed search trajectory extracted from an
  arbitrary causal online algorithm `A : OnlineAlgorithm θ r`.

## Main results

* `deliveryTime_algAs_le_of_le`, `deliveryTime_algAs_le_of_gt`: universal delivery-time upper bounds
  for `algAs s hs θ`.
* `deliveryTime_algAs_of_le`, `deliveryTime_algAs_of_gt`: exact delivery times of `algAs s hs θ` for
  all `θ ∈ (0, π)`.
* `competitiveRatio_algAs_zero_pi`: exact competitive ratio `1` of `A_0` at `θ = π`.
* `exists_algAs_le_competitiveRatio`: every online algorithm `A : OnlineAlgorithm θ 1` is dominated
  by some `algAs s hs θ` (`s ≥ 0`), establishing the core domination step of Theorem
  `thm:algorithm_form`.
-/

public section

namespace Papers.arxiv_2608_12039

open scoped ENNReal

section BlindSearch

/-- The canonical blind unit-speed search trajectory of an online algorithm `A`:
at time `t ≥ 0`, evaluate `A.traj` at a distance strictly beyond the reachable ball
`B(P_{θ,r}, t)`. -/
public noncomputable def OnlineAlgorithm.blindSearch {θ r : ℝ} (A : OnlineAlgorithm θ r)
    (t : ℝ) : Plane :=
  A.traj (|r| + max t 0 + 1) (by positivity) t

private theorem OnlineAlgorithm.not_hit_beyond {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {D : ℝ} (hD : 0 < D) {t : ℝ} (hfar : |r| + t < D) :
    ∀ s ∈ Set.Ico 0 t, A.traj D hD s ≠ xPoint D := by
  intro s hs hEq
  have hlip := A.dist_traj_le hD le_rfl hs.1
  rw [A.start_eq D hD, hEq, zero_sub, abs_neg, abs_of_nonneg hs.1] at hlip
  have htri : ‖xPoint D‖ ≤ ‖startPoint θ r‖ + dist (startPoint θ r) (xPoint D) := by
    calc ‖xPoint D‖ = dist (xPoint D) 0 := (dist_zero_right _).symm
      _ ≤ dist (xPoint D) (startPoint θ r) + dist (startPoint θ r) 0 := dist_triangle _ _ _
      _ = ‖startPoint θ r‖ + dist (startPoint θ r) (xPoint D) := by
          rw [dist_comm, dist_zero_right, add_comm]
  rw [norm_xPoint, abs_of_pos hD, norm_startPoint] at htri
  linarith [hs.2]

/-- `A.blindSearch 0 = startPoint θ r`. -/
@[simp] public theorem OnlineAlgorithm.blindSearch_zero {θ r : ℝ} (A : OnlineAlgorithm θ r) :
    A.blindSearch 0 = startPoint θ r := by
  simp [OnlineAlgorithm.blindSearch, A.start_eq]

/-- For any `d > 0` and `t ≥ 0`, if `A.traj d hd` has not encountered `(d, 0)` on `[0, t)`, then
`A.traj d hd t = A.blindSearch t`. -/
public theorem OnlineAlgorithm.traj_eq_blindSearch {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (hnh : ∀ s ∈ Set.Ico 0 t, A.traj d hd s ≠ xPoint d) :
    A.traj d hd t = A.blindSearch t := by
  refine A.causal d hd (|r| + max t 0 + 1) (by positivity) t ht hnh ?_
  exact A.not_hit_beyond (by positivity) (by linarith [le_max_left t 0])

/-- The blind search trajectory `A.blindSearch` is `1`-Lipschitz on `[0, ∞)`. -/
public theorem OnlineAlgorithm.lipschitzOnWith_blindSearch {θ r : ℝ} (A : OnlineAlgorithm θ r) :
    LipschitzOnWith 1 A.blindSearch (Set.Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  set D : ℝ := |r| + max t₁ t₂ + 1
  have hD : 0 < D := by
    have : 0 ≤ max t₁ t₂ := le_trans ht₁ (le_max_left t₁ t₂)
    positivity
  have h1 : A.traj D hD t₁ = A.blindSearch t₁ :=
    A.traj_eq_blindSearch hD ht₁
      (A.not_hit_beyond hD (by linarith [le_max_left t₁ t₂]))
  have h2 : A.traj D hD t₂ = A.blindSearch t₂ :=
    A.traj_eq_blindSearch hD ht₂
      (A.not_hit_beyond hD (by linarith [le_max_right t₁ t₂]))
  rw [← h1, ← h2]
  simpa [Real.dist_eq] using A.dist_traj_le hD ht₁ ht₂

/-- Conversely, if `A.blindSearch` does not hit `(d, 0)` on `[0, t)`, then `A.traj d hd t` agrees
with `A.blindSearch t`. -/
public theorem OnlineAlgorithm.traj_eq_blindSearch_of_blind_not_hit {θ r : ℝ}
    (A : OnlineAlgorithm θ r) {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (hnh : ∀ s ∈ Set.Ico 0 t, A.blindSearch s ≠ xPoint d) :
    A.traj d hd t = A.blindSearch t := by
  refine A.traj_eq_blindSearch hd ht ?_
  by_contra h
  push Not at h
  rcases h with ⟨s₁, hs₁, hhit⟩
  have hspec := firstHitTime_spec (A.lipschitz d hd).continuousOn ⟨s₁, hs₁.1, hhit⟩
  set s₀ := firstHitTime (A.traj d hd) d
  have hs₀_le : s₀ ≤ s₁ := firstHitTime_le hs₁.1 hhit
  have hs₀_lt : s₀ < t := lt_of_le_of_lt hs₀_le hs₁.2
  have hEq : A.traj d hd s₀ = A.blindSearch s₀ :=
    A.traj_eq_blindSearch hd hspec.1 hspec.2.2
  exact hnh s₀ ⟨hspec.1, hs₀_lt⟩ (hEq.symm.trans hspec.2.1)

/-- If `A.traj d hd` visits `(d, 0)` at time `t₁ ≥ 0`, then `A.blindSearch` visits `(d, 0)` at some
time `s ∈ [0, t₁]`. -/
public theorem OnlineAlgorithm.exists_blindSearch_hit_le {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hfind : A.traj d hd t₁ = xPoint d) :
    ∃ s ∈ Set.Icc 0 t₁, A.blindSearch s = xPoint d := by
  by_cases h : ∀ s ∈ Set.Ico 0 t₁, A.blindSearch s ≠ xPoint d
  · refine ⟨t₁, ⟨ht₁, le_rfl⟩, ?_⟩
    rw [← A.traj_eq_blindSearch_of_blind_not_hit hd ht₁ h, hfind]
  · push Not at h
    rcases h with ⟨s, hs, hEq⟩
    exact ⟨s, ⟨hs.1, le_of_lt hs.2⟩, hEq⟩

end BlindSearch

section AlgAsDelivery

/-- Universal upper bound on `deliveryTime (algAs s hs θ) d hd` for `0 < d ≤ s`. -/
public theorem deliveryTime_algAs_le_of_le {s d : ℝ} (hs : 0 ≤ s) (θ : ℝ) (hd : 0 < d)
    (hds : d ≤ s) :
    deliveryTime (algAs s hs θ) d hd ≤ ENNReal.ofReal (rho θ s + s) := by
  rw [deliveryTime_algAs_eq]
  apply ENNReal.ofReal_le_ofReal
  have ht_nonneg : 0 ≤ rho θ s + (s - d) := by linarith [rho_nonneg θ s]
  have hhit : gammaAs s θ (rho θ s + (s - d)) = xPoint d := by
    rw [gammaAs_of_mem_return (by linarith) (by linarith)]
    congr 1
    ring
  have hle : firstHitTime (gammaAs s θ) d ≤ rho θ s + (s - d) :=
    firstHitTime_le ht_nonneg hhit
  linarith

/-- Universal upper bound on `deliveryTime (algAs s hs θ) d hd` for any `d > 0`. -/
public theorem deliveryTime_algAs_le_of_gt {s d : ℝ} (hs : 0 ≤ s) (θ : ℝ) (hd : 0 < d) :
    deliveryTime (algAs s hs θ) d hd ≤ ENNReal.ofReal (rho θ s + s + 2 * d) := by
  rw [deliveryTime_algAs_eq]
  apply ENNReal.ofReal_le_ofReal
  have ht_nonneg : 0 ≤ rho θ s + s + d := by linarith [rho_nonneg θ s]
  have hhit : gammaAs s θ (rho θ s + s + d) = xPoint d := by
    rw [gammaAs_of_ge_return hs (by linarith)]
    congr 1
    ring
  have hle : firstHitTime (gammaAs s θ) d ≤ rho θ s + s + d :=
    firstHitTime_le ht_nonneg hhit
  linarith

private theorem gammaAs_ne_xPoint_of_lt_rho {s θ t d : ℝ} (hsin : 0 < Real.sin θ)
    (ht0 : 0 ≤ t) (ht : t < rho θ s) :
    gammaAs s θ t ≠ xPoint d := by
  intro hEq
  have h1 : gammaAs s θ t 1 = 0 := by
    rw [hEq, xPoint_apply_one]
  linarith [gammaAs_apply_one_pos hsin ht0 ht]

/-- Exact delivery time of `algAs s hs θ` when `θ ∈ (0, π)` and `0 < d ≤ s`
(`main.tex`, proof of Lemma `lem:case_d_leq_s`). -/
public theorem deliveryTime_algAs_of_le {s d θ : ℝ} (hs : 0 ≤ s) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hd : 0 < d) (hds : d ≤ s) :
    deliveryTime (algAs s hs θ) d hd = ENNReal.ofReal (rho θ s + s) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  apply le_antisymm (deliveryTime_algAs_le_of_le hs θ hd hds)
  rw [deliveryTime_algAs_eq]
  apply ENNReal.ofReal_le_ofReal
  have hspec := firstHitTime_spec (lipschitzOnWith_gammaAs hs θ).continuousOn
    (gammaAs_visits hs θ d hd)
  set t₁ := firstHitTime (gammaAs s θ) d
  have ht₁_ge : rho θ s + (s - d) ≤ t₁ := by
    by_contra hlt
    push Not at hlt
    have hge_rho : rho θ s ≤ t₁ := by
      by_contra hlt_rho
      push Not at hlt_rho
      exact gammaAs_ne_xPoint_of_lt_rho hsin hspec.1 hlt_rho hspec.2.1
    have hval := gammaAs_of_mem_return hge_rho (by linarith)
    have hEq0 : s - (t₁ - rho θ s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
    linarith
  linarith

/-- Exact delivery time of `algAs s hs θ` when `θ ∈ (0, π)` and `s < d`
(`main.tex`, Equation `eq:cr_d_gt_s`). -/
public theorem deliveryTime_algAs_of_gt {s d θ : ℝ} (hs : 0 ≤ s) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hd : 0 < d) (hsd : s < d) :
    deliveryTime (algAs s hs θ) d hd = ENNReal.ofReal (rho θ s + s + 2 * d) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  apply le_antisymm (deliveryTime_algAs_le_of_gt hs θ hd)
  rw [deliveryTime_algAs_eq]
  apply ENNReal.ofReal_le_ofReal
  have hspec := firstHitTime_spec (lipschitzOnWith_gammaAs hs θ).continuousOn
    (gammaAs_visits hs θ d hd)
  set t₁ := firstHitTime (gammaAs s θ) d
  have ht₁_ge : rho θ s + s + d ≤ t₁ := by
    by_contra hlt
    push Not at hlt
    have hge_rho : rho θ s ≤ t₁ := by
      by_contra hlt_rho
      push Not at hlt_rho
      exact gammaAs_ne_xPoint_of_lt_rho hsin hspec.1 hlt_rho hspec.2.1
    by_cases hle_rs : t₁ ≤ rho θ s + s
    · have hval := gammaAs_of_mem_return hge_rho hle_rs
      have hEq0 : s - (t₁ - rho θ s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
      linarith
    · push Not at hle_rs
      have hval := gammaAs_of_ge_return hs (le_of_lt hle_rs)
      have hEq0 : t₁ - (rho θ s + s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
      linarith
  linarith

/-- At `θ = π`, Algorithm `A_0` achieves competitive ratio `1` (hence is optimal). -/
public theorem competitiveRatio_algAs_zero_pi :
    competitiveRatio (algAs 0 le_rfl Real.pi) = 1 := by
  apply le_antisymm
  · rw [competitiveRatio_le_iff]
    intro d hd
    have hle := deliveryTime_algAs_le_of_gt (s := 0) le_rfl Real.pi hd
    have hoff : offlineTime d Real.pi 1 = 1 + 2 * d := by
      rw [offlineTime_one, unitOfflineTime_eq, rho_angle_pi (le_of_lt hd)]
      ring
    rw [rho_zero, add_zero] at hle
    rw [hoff]
    have hne0 : ENNReal.ofReal (1 + 2 * d) ≠ 0 := by
      simpa [ENNReal.ofReal_eq_zero] using (by linarith : (0 : ℝ) < 1 + 2 * d)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact hle
  · exact one_le_competitiveRatio one_pos _

end AlgAsDelivery

section Domination

private theorem exists_blindSearch_zero_of_cr_lt_top {θ : ℝ} {A : OnlineAlgorithm θ 1}
    (hfin : competitiveRatio A < ⊤) :
    ∃ t ≥ 0, A.blindSearch t = 0 := by
  set C : ℝ := (competitiveRatio A).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hC_eq : ENNReal.ofReal C = competitiveRatio A := ENNReal.ofReal_toReal (ne_of_lt hfin)
  have hseq : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) (3 * C + 1),
      A.blindSearch t = xPoint (1 / ((n : ℝ) + 1)) := by
    intro n
    set d : ℝ := 1 / ((n : ℝ) + 1)
    have hd : 0 < d := by positivity
    have hd1 : d ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hoff_pos : 0 < offlineTime d θ 1 := offlineTime_pos hd one_pos θ
    have hoff_le : offlineTime d θ 1 ≤ 3 := by
      rw [offlineTime_one, unitOfflineTime_eq]
      linarith [rho_le_one_add θ (le_of_lt hd)]
    have hcr_d : deliveryTime A d hd / ENNReal.ofReal (offlineTime d θ 1) ≤
        ENNReal.ofReal C := by
      rw [hC_eq]
      exact ratio_le_competitiveRatio A hd
    have hne0 : ENNReal.ofReal (offlineTime d θ 1) ≠ 0 := by
      simpa [ENNReal.ofReal_eq_zero] using hoff_pos
    rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)] at hcr_d
    have hdeliv_lt : deliveryTime A d hd < ENNReal.ofReal (3 * C + 1) := by
      calc deliveryTime A d hd
          ≤ ENNReal.ofReal C * ENNReal.ofReal (offlineTime d θ 1) := hcr_d
        _ = ENNReal.ofReal (C * offlineTime d θ 1) :=
            (ENNReal.ofReal_mul hC_nonneg).symm
        _ ≤ ENNReal.ofReal (3 * C) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
        _ < ENNReal.ofReal (3 * C + 1) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rcases exists_delivery_witness_of_lt A hd hdeliv_lt with
      ⟨t₁, t₂, ht₁, ht₁₂, hfind, _, ht_lt⟩
    have ht₂_lt : t₂ < 3 * C + 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp ht_lt
    rcases A.exists_blindSearch_hit_le hd ht₁ hfind with ⟨s, hs, hhit⟩
    exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hhit⟩
  choose u hu_mem hu_eq using hseq
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (3 * C + 1)) := isCompact_Icc
  rcases hcomp.tendsto_subseq hu_mem with ⟨t₀, ht₀_mem, φ, hφ_mono, hφ_tend⟩
  have hcont : ContinuousOn A.blindSearch (Set.Ici 0) :=
    A.lipschitzOnWith_blindSearch.continuousOn
  have hγ_tend : Filter.Tendsto (fun k ↦ A.blindSearch (u (φ k))) Filter.atTop
      (nhds (A.blindSearch t₀)) := by
    have hca : ContinuousWithinAt A.blindSearch (Set.Ici 0) t₀ := hcont t₀ ht₀_mem.1
    refine hca.tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
      (Filter.Eventually.of_forall fun k ↦ (hu_mem (φ k)).1)
  have hx_tend : Filter.Tendsto (fun k ↦ xPoint (1 / ((φ k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have hinv_tend : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_add_const_right _ 1 ?_
        exact tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      exact tendsto_const_nhds.div_atTop hnat
    have hcomp_t : Filter.Tendsto (xPoint ∘ fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1))
        Filter.atTop (nhds (xPoint 0)) := (continuous_xPoint.tendsto 0).comp hinv_tend
    simpa [Function.comp_def, xPoint_zero] using hcomp_t
  have hfun_eq : (fun k ↦ A.blindSearch (u (φ k))) =
      (fun k ↦ xPoint (1 / ((φ k : ℝ) + 1))) := funext fun k ↦ hu_eq (φ k)
  rw [hfun_eq] at hγ_tend
  exact ⟨t₀, ht₀_mem.1, tendsto_nhds_unique hγ_tend hx_tend⟩

/-- **Core domination theorem (Theorem 2.2 / `thm:algorithm_form` reduction)**:
For every angle `θ : ℝ` and every online algorithm `A : OnlineAlgorithm θ 1`, there exists a
checkpoint `s ≥ 0` such that Algorithm `A_s` has competitive ratio at most that of `A`. -/
public theorem exists_algAs_le_competitiveRatio (θ : ℝ) (A : OnlineAlgorithm θ 1) :
    ∃ (s : ℝ) (hs : 0 ≤ s), competitiveRatio (algAs s hs θ) ≤ competitiveRatio A := by
  by_cases htop : competitiveRatio A = ⊤
  · exact ⟨0, le_rfl, by rw [htop]; exact le_top⟩
  have hfin : competitiveRatio A < ⊤ := lt_top_iff_ne_top.mpr htop
  set C : ℝ := (competitiveRatio A).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hC_eq : ENNReal.ofReal C = competitiveRatio A := ENNReal.ofReal_toReal htop
  have hvis0 : ∃ t ≥ 0, A.blindSearch t = xPoint 0 := by
    simpa [xPoint_zero] using exists_blindSearch_zero_of_cr_lt_top hfin
  have hcont : ContinuousOn A.blindSearch (Set.Ici 0) :=
    A.lipschitzOnWith_blindSearch.continuousOn
  have htO_spec := firstHitTime_spec hcont hvis0
  set tO : ℝ := firstHitTime A.blindSearch 0
  have htO_nonneg : 0 ≤ tO := htO_spec.1
  have htO_zero : A.blindSearch tO = 0 := by simpa [xPoint_zero] using htO_spec.2.1
  -- Set `E` of nonnegative `x`-axis points visited by `A.blindSearch` on `[0, tO]`
  set E : Set ℝ := {x : ℝ | 0 ≤ x ∧ ∃ t ∈ Set.Icc 0 tO, A.blindSearch t = xPoint x}
  have hE_ne : E.Nonempty := ⟨0, le_rfl, tO, ⟨htO_nonneg, le_rfl⟩, htO_spec.2.1⟩
  have hE_bdd : BddAbove E := by
    refine ⟨1 + tO, ?_⟩
    rintro x ⟨hx0, t, ht, hEq⟩
    have hlip := A.lipschitzOnWith_blindSearch.dist_le_mul 0 le_rfl t ht.1
    rw [A.blindSearch_zero, hEq, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg ht.1] at hlip
    have htri : ‖xPoint x‖ ≤ ‖startPoint θ 1‖ + dist (startPoint θ 1) (xPoint x) := by
      calc ‖xPoint x‖ = dist (xPoint x) 0 := (dist_zero_right _).symm
        _ ≤ dist (xPoint x) (startPoint θ 1) + dist (startPoint θ 1) 0 := dist_triangle _ _ _
        _ = ‖startPoint θ 1‖ + dist (startPoint θ 1) (xPoint x) := by
            rw [dist_comm, dist_zero_right, add_comm]
    rw [norm_xPoint, abs_of_nonneg hx0, norm_startPoint, abs_of_pos one_pos] at htri
    linarith [ht.2]
  have hE_closed : IsClosed E := by
    have hcomp_img : IsCompact (A.blindSearch '' Set.Icc 0 tO) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono fun t ht ↦ ht.1)
    have hEqSet : E = Set.Ici 0 ∩ xPoint ⁻¹' (A.blindSearch '' Set.Icc 0 tO) := by
      ext x
      simp [E, eq_comm]
    rw [hEqSet]
    exact isClosed_Ici.inter (hcomp_img.isClosed.preimage continuous_xPoint)
  set smax : ℝ := sSup E
  have hsmax_mem : smax ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
  have hsmax_nonneg : 0 ≤ smax := hsmax_mem.1
  rcases hsmax_mem.2 with ⟨tmax, htmax_mem, htmax_eq⟩
  -- Lower bound `tO ≥ rho θ smax + smax`
  have hrho_le_tmax : rho θ smax ≤ tmax := by
    have hlip := A.lipschitzOnWith_blindSearch.dist_le_mul 0 le_rfl tmax htmax_mem.1
    rw [A.blindSearch_zero, htmax_eq, dist_startPoint_one_xPoint, NNReal.coe_one, one_mul,
      Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg htmax_mem.1] at hlip
    exact hlip
  have hsmax_le_diff : smax ≤ tO - tmax := by
    have hlip := A.lipschitzOnWith_blindSearch.dist_le_mul tmax htmax_mem.1 tO htO_nonneg
    rw [htmax_eq, htO_zero, dist_xPoint_zero, abs_of_nonneg hsmax_nonneg, NNReal.coe_one,
      one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htmax_mem.2), neg_sub] at hlip
    exact hlip
  have htO_ge : rho θ smax + smax ≤ tO := by linarith
  -- Now prove `competitiveRatio (algAs smax hsmax_nonneg θ) ≤ competitiveRatio A`
  refine ⟨smax, hsmax_nonneg, ?_⟩
  rw [competitiveRatio_le_iff]
  intro d hd
  by_cases hds : d ≤ smax
  · -- Case `0 < d ≤ smax` (hence `0 < smax`, so `tmax < tO`)
    have hsmax_pos : 0 < smax := lt_of_lt_of_le hd hds
    have htmax_lt : tmax < tO := by
      refine lt_of_le_of_ne htmax_mem.2 fun hEq ↦ ?_
      have h0 : xPoint smax = xPoint 0 := by
        rw [← htmax_eq, hEq, htO_zero, xPoint_zero]
      have : smax = 0 := xPoint_injective h0
      linarith
    have hzero_not_mem : (0 : Plane) ∉ A.blindSearch '' Set.Icc 0 tmax := by
      rintro ⟨t, ht, hEq⟩
      have hne := htO_spec.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 htmax_lt⟩
      exact hne (by simpa [xPoint_zero] using hEq)
    have hcomp_img : IsCompact (A.blindSearch '' Set.Icc 0 tmax) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono fun t ht ↦ ht.1)
    have hopen : IsOpen (A.blindSearch '' Set.Icc 0 tmax)ᶜ :=
      hcomp_img.isClosed.isOpen_compl
    rcases Metric.isOpen_iff.mp hopen 0 hzero_not_mem with ⟨δ, hδ_pos, hball⟩
    -- For every `d' ∈ (0, min δ smax)`, `rho θ smax + smax ≤ C * unitOfflineTime d' θ`
    have hbound_small : ∀ d' : ℝ, 0 < d' → d' < min δ smax →
        rho θ smax + smax ≤ C * unitOfflineTime d' θ := by
      intro d' hd'_pos hd'_lt
      have hd'_δ : d' < δ := lt_of_lt_of_le hd'_lt (min_le_left _ _)
      have hd'_smax : d' < smax := lt_of_lt_of_le hd'_lt (min_le_right _ _)
      have hnot_on_tmax : ∀ t ∈ Set.Icc 0 tmax, A.blindSearch t ≠ xPoint d' := by
        intro t ht hEq
        have hmem_ball : xPoint d' ∈ Metric.ball (0 : Plane) δ := by
          rw [Metric.mem_ball, dist_xPoint_zero, abs_of_pos hd'_pos]
          exact hd'_δ
        have hnot_in := hball hmem_ball
        exact hnot_in ⟨t, ht, hEq⟩
      have hdeliv_ge : ENNReal.ofReal (rho θ smax + smax) ≤ deliveryTime A d' hd'_pos := by
        refine le_deliveryTime_of_forall A hd'_pos fun t₁ t₂ ht₁ ht₁₂ hfind hdeliv ↦ ?_
        apply ENNReal.ofReal_le_ofReal
        rcases A.exists_blindSearch_hit_le hd'_pos ht₁ hfind with ⟨s, hs, hhit⟩
        have htmax_lt_s : tmax < s := by
          by_contra hle
          push Not at hle
          exact hnot_on_tmax s ⟨hs.1, hle⟩ hhit
        have htmax_lt_t₁ : tmax < t₁ := lt_of_lt_of_le htmax_lt_s hs.2
        have htraj_tmax : A.traj d' hd'_pos tmax = xPoint smax := by
          rw [A.traj_eq_blindSearch_of_blind_not_hit hd'_pos htmax_mem.1
            (fun u hu ↦ hnot_on_tmax u ⟨hu.1, le_of_lt hu.2⟩), htmax_eq]
        have hseg1 : smax - d' ≤ t₁ - tmax := by
          have hlip := A.dist_traj_le hd'_pos htmax_mem.1 ht₁
          rw [htraj_tmax, hfind, dist_xPoint, abs_of_pos (sub_pos.mpr hd'_smax),
            abs_of_nonpos (sub_nonpos.mpr (le_of_lt htmax_lt_t₁)), neg_sub] at hlip
          exact hlip
        have hseg2 : d' ≤ t₂ - t₁ := by
          have hlip := A.dist_traj_le hd'_pos ht₁ (le_trans ht₁ ht₁₂)
          rw [hfind, hdeliv, dist_xPoint_zero, abs_of_pos hd'_pos,
            abs_of_nonpos (sub_nonpos.mpr ht₁₂), neg_sub] at hlip
          exact hlip
        linarith
      have hcr_d' : deliveryTime A d' hd'_pos / ENNReal.ofReal (offlineTime d' θ 1) ≤
          ENNReal.ofReal C := by
        rw [hC_eq]
        exact ratio_le_competitiveRatio A hd'_pos
      have hoff_pos : 0 < unitOfflineTime d' θ := unitOfflineTime_pos hd'_pos θ
      rw [offlineTime_one] at hcr_d'
      have hne0 : ENNReal.ofReal (unitOfflineTime d' θ) ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hoff_pos
      rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)] at hcr_d'
      have hle_enn : ENNReal.ofReal (rho θ smax + smax) ≤
          ENNReal.ofReal (C * unitOfflineTime d' θ) := by
        rw [ENNReal.ofReal_mul hC_nonneg]
        exact le_trans hdeliv_ge hcr_d'
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nonneg (le_of_lt hoff_pos))).mp hle_enn
    -- Take the limit as `d' → 0⁺` to obtain `rho θ smax + smax ≤ C`
    have halpha_le_C : rho θ smax + smax ≤ C := by
      have hm_pos : 0 < min δ smax := lt_min hδ_pos hsmax_pos
      have hu_tend : Filter.Tendsto
          (fun n : ℕ ↦ C * unitOfflineTime (min δ smax / ((n : ℝ) + 2)) θ)
          Filter.atTop (nhds (C * 1)) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ min δ smax / ((n : ℝ) + 2))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have hcont_u : Continuous (fun q : ℝ ↦ unitOfflineTime q θ) :=
          continuous_unitOfflineTime θ
        have hu := (hcont_u.tendsto 0).comp h0
        rw [unitOfflineTime_zero] at hu
        exact tendsto_const_nhds.mul hu
      have hge_ev : ∀ n : ℕ,
          rho θ smax + smax ≤ C * unitOfflineTime (min δ smax / ((n : ℝ) + 2)) θ := by
        intro n
        have hd'_pos : 0 < min δ smax / ((n : ℝ) + 2) := by positivity
        have hd'_lt : min δ smax / ((n : ℝ) + 2) < min δ smax := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        exact hbound_small _ hd'_pos hd'_lt
      have hlim := ge_of_tendsto hu_tend (Filter.Eventually.of_forall hge_ev)
      linarith
    -- Conclude for `0 < d ≤ smax`
    have hdeliv_as := deliveryTime_algAs_le_of_le hsmax_nonneg θ hd hds
    have hunit_ge : 1 ≤ offlineTime d θ 1 := by
      rw [offlineTime_one, unitOfflineTime_eq]
      exact one_le_rho_add θ (le_of_lt hd)
    have hoff_pos : 0 < offlineTime d θ 1 := lt_of_lt_of_le one_pos hunit_ge
    have hne0 : ENNReal.ofReal (offlineTime d θ 1) ≠ 0 := by
      simpa [ENNReal.ofReal_eq_zero] using hoff_pos
    rw [← hC_eq, ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)]
    calc deliveryTime (algAs smax hsmax_nonneg θ) d hd
        ≤ ENNReal.ofReal (rho θ smax + smax) := hdeliv_as
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal halpha_le_C
      _ = ENNReal.ofReal C * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (offlineTime d θ 1) := by
          gcongr
          simpa using ENNReal.ofReal_le_ofReal hunit_ge
  · -- Case `smax < d`
    push Not at hds
    have hnot_on_tO : ∀ t ∈ Set.Icc 0 tO, A.blindSearch t ≠ xPoint d := by
      intro t ht hEq
      have hd_mem : d ∈ E := ⟨le_of_lt hd, t, ht, hEq⟩
      have hd_le : d ≤ smax := le_csSup hE_bdd hd_mem
      linarith
    have hdeliv_ge : ENNReal.ofReal (rho θ smax + smax + 2 * d) ≤ deliveryTime A d hd := by
      refine le_deliveryTime_of_forall A hd fun t₁ t₂ ht₁ ht₁₂ hfind hdeliv ↦ ?_
      apply ENNReal.ofReal_le_ofReal
      rcases A.exists_blindSearch_hit_le hd ht₁ hfind with ⟨s, hs, hhit⟩
      have htO_lt_s : tO < s := by
        by_contra hle
        push Not at hle
        exact hnot_on_tO s ⟨hs.1, hle⟩ hhit
      have htO_lt_t₁ : tO < t₁ := lt_of_lt_of_le htO_lt_s hs.2
      have htraj_tO : A.traj d hd tO = 0 := by
        rw [A.traj_eq_blindSearch_of_blind_not_hit hd htO_nonneg
          (fun u hu ↦ hnot_on_tO u ⟨hu.1, le_of_lt hu.2⟩), htO_zero]
      have hseg1 : d ≤ t₁ - tO := by
        have hlip := A.dist_traj_le hd htO_nonneg ht₁
        rw [htraj_tO, hfind, dist_comm, dist_xPoint_zero, abs_of_pos hd,
          abs_of_nonpos (sub_nonpos.mpr (le_of_lt htO_lt_t₁)), neg_sub] at hlip
        exact hlip
      have hseg2 : d ≤ t₂ - t₁ := by
        have hlip := A.dist_traj_le hd ht₁ (le_trans ht₁ ht₁₂)
        rw [hfind, hdeliv, dist_xPoint_zero, abs_of_pos hd,
          abs_of_nonpos (sub_nonpos.mpr ht₁₂), neg_sub] at hlip
        exact hlip
      linarith
    have hdeliv_as := deliveryTime_algAs_le_of_gt hsmax_nonneg θ hd
    calc deliveryTime (algAs smax hsmax_nonneg θ) d hd / ENNReal.ofReal (offlineTime d θ 1)
        ≤ deliveryTime A d hd / ENNReal.ofReal (offlineTime d θ 1) := by
          gcongr
          exact le_trans hdeliv_as hdeliv_ge
      _ ≤ competitiveRatio A := ratio_le_competitiveRatio A hd

end Domination

end Papers.arxiv_2608_12039
