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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_14687.Process
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adaptive Star Strategy, Infinite-Horizon Stopping Times, and Harmonic Expectations (Remark 2)

This module formalizes Remark 2 of `arXiv:2608.14687` (`main.tex:384–394`) under standard Lean
axioms:

1. **Adaptive online star strategy and finite-horizon dominance**: we define
   `adaptiveOnStarStrategy` via `onlineStrategyOfStep`, prove
   `isOnlineStrategy_adaptiveOnStarStrategy`, show `processGraph (constStarStrategy m r) u ≤
   processGraph (adaptiveOnStarStrategy m r) u ≤ SimpleGraph.starGraph r`, and deduce equality
   with `starGraph r` whenever all non-center vertices are presented.
2. **Infinite-horizon product measure and completion stopping times**: we construct the countably
   infinite i.i.d. uniform presentation measure `infiniteSemiRandomMeasure n` on `ℕ → Fin n`, prove
   that its finite-prefix projections `infPrefixProj m` push forward to `semiRandomMeasure n m`,
   define the infinite-horizon completion times `staticStarStoppingTime` and
   `adaptiveStarStoppingTime` (in `ℕ∞`), and establish pointwise dominance
   `adaptiveStarStoppingTime r u ≤ staticStarStoppingTime r u`.
3. **Exact expected completion times and Euler–Mascheroni asymptotics**: via Markov-chain
   recurrences on the covered-leaf count `#(G.neighborFinset r)` and tail-sum integration, we prove
   that both stopping times are almost surely finite, integrable, and satisfy
   `𝔼[staticStarStoppingTime] = ∑ i ∈ Ico 1 n, n / i = n * H_n - 1 = n log n + γ n + O(1)` and
   `𝔼[adaptiveStarStoppingTime] = ∑ i ∈ Ico 1 n, n / (i + 1) = n * H_n - n`,
   differing asymptotically by `(1 - γ) n` vs `γ n` with exact linear improvement `n - 1`.

## Main declarations

* `Papers.arxiv_2608_14687.adaptiveOnStarStrategy`,
  `Papers.arxiv_2608_14687.isOnlineStrategy_adaptiveOnStarStrategy`,
  `Papers.arxiv_2608_14687.processGraph_adaptiveOnStarStrategy_le_starGraph`,
  `Papers.arxiv_2608_14687.processGraph_constStarStrategy_le_adaptiveOnStarStrategy`,
  `Papers.arxiv_2608_14687.processGraph_adaptiveOnStarStrategy_eq_starGraph`.
* `Papers.arxiv_2608_14687.singlePresentationMeasure`,
  `Papers.arxiv_2608_14687.infiniteSemiRandomMeasure`,
  `Papers.arxiv_2608_14687.infPrefixProj`,
  `Papers.arxiv_2608_14687.map_infPrefixProj_infiniteSemiRandomMeasure`,
  `Papers.arxiv_2608_14687.staticStarStoppingTime`,
  `Papers.arxiv_2608_14687.adaptiveStarStoppingTime`,
  `Papers.arxiv_2608_14687.adaptiveStarStoppingTime_le_staticStarStoppingTime`.
* `Papers.arxiv_2608_14687.expect_staticStarStoppingTime`,
  `Papers.arxiv_2608_14687.expect_adaptiveStarStoppingTime`,
  `Papers.arxiv_2608_14687.sum_div_Ico_eq_mul_harmonic_sub`,
  `Papers.arxiv_2608_14687.sum_div_add_one_Ico_eq_mul_harmonic_sub`,
  `Papers.arxiv_2608_14687.isBigO_static_star_expect_sub`,
  `Papers.arxiv_2608_14687.isBigO_adaptive_star_expect_sub`,
  `Papers.arxiv_2608_14687.isBigO_expect_staticStarStoppingTime_sub`,
  `Papers.arxiv_2608_14687.isBigO_expect_adaptiveStarStoppingTime_sub`,
  `Papers.arxiv_2608_14687.expect_staticStarStoppingTime_sub_adaptive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_14687

open Finset Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal Topology

section OnlineStarRemark

/-- Adaptive online star strategy: connects every presented vertex `x ≠ r` to center `r`, and when
`r` itself is presented, connects `r` to the smallest vertex in `Fin n` not yet adjacent to `r` in
the current multigraph history (or `r` once all non-center vertices are covered). -/
def adaptiveOnStarStrategy {n : ℕ} (m : ℕ) (r : Fin n) : OfflineStrategy n m :=
  onlineStrategyOfStep fun _ H x ↦
    if x = r then
      let missing := Finset.univ.filter (fun y : Fin n ↦ y ≠ r ∧ s(r, y) ∉ H)
      if hne : missing.Nonempty then missing.min' hne else r
    else r

/-- `adaptiveOnStarStrategy m r` is an online strategy. -/
theorem isOnlineStrategy_adaptiveOnStarStrategy {n : ℕ} (m : ℕ) (r : Fin n) :
    IsOnlineStrategy (adaptiveOnStarStrategy m r) :=
  isOnlineStrategy_onlineStrategyOfStep _

/-- Every edge added by `adaptiveOnStarStrategy m r` is incident to `r`, so its underlying simple
graph is always a subgraph of `SimpleGraph.starGraph r`. -/
theorem processGraph_adaptiveOnStarStrategy_le_starGraph {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) :
    processGraph (adaptiveOnStarStrategy m r) u ≤ SimpleGraph.starGraph r := by
  intro x y hadj
  obtain ⟨hne, t, hor⟩ := processGraph_adj_iff.mp hadj
  rw [SimpleGraph.starGraph_adj]
  refine ⟨hne, ?_⟩
  have hstep : adaptiveOnStarStrategy m r u t =
      if u t = r then
        let missing := Finset.univ.filter
          (fun z : Fin n ↦ z ≠ r ∧ s(r, z) ∉ multigraphEdges (adaptiveOnStarStrategy m r u) u t.val)
        if hne : missing.Nonempty then missing.min' hne else r
      else r := onlineStrategyOfStep_eq _ u t
  by_cases hut : u t = r
  · rcases hor with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact .inl hut
    · exact .inr hut
  · rw [ite_eq_right hut] at hstep
    rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact .inr hstep
    · exact .inl hstep

/-- Every edge added by `constStarStrategy m r` is also added by `adaptiveOnStarStrategy m r`,
since non-center presentations `u_t ≠ r` connect `u_t` to `r` in both strategies. -/
theorem processGraph_constStarStrategy_le_adaptiveOnStarStrategy {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) :
    processGraph (constStarStrategy m r) u ≤ processGraph (adaptiveOnStarStrategy m r) u := by
  intro x y hadj
  obtain ⟨hne, t, hor⟩ := processGraph_adj_iff.mp hadj
  rw [constStarStrategy_def] at hor
  have hut : u t ≠ r := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
  have hstep : adaptiveOnStarStrategy m r u t = r := by
    rw [adaptiveOnStarStrategy, onlineStrategyOfStep_eq]
    exact ite_eq_right hut
  refine processGraph_adj_iff.mpr ⟨hne, t, ?_⟩
  rw [hstep]
  exact hor

/-- Whenever every vertex `i ≠ r` is presented at least once in `u`, `adaptiveOnStarStrategy m r`
produces the exact star graph `SimpleGraph.starGraph r`. -/
theorem processGraph_adaptiveOnStarStrategy_eq_starGraph {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) (hu : ∀ i : Fin n, i ≠ r → i ∉ unpresentedSet u) :
    processGraph (adaptiveOnStarStrategy m r) u = SimpleGraph.starGraph r :=
  le_antisymm (processGraph_adaptiveOnStarStrategy_le_starGraph r u)
    ((processGraph_constStarStrategy_eq_starGraph r u hu).symm.trans_le
      (processGraph_constStarStrategy_le_adaptiveOnStarStrategy r u))

/-- Exact harmonic-number identity for the static star expected waiting time:
`∑ i ∈ Ico 1 n, n / i = n * H_n - 1` for `1 ≤ n`. -/
theorem sum_div_Ico_eq_mul_harmonic_sub {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ)) = (n : ℝ) * (harmonic n : ℝ) - 1 := by
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hharm : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rfl
  have hshift : (∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) =
      (∑ i ∈ Finset.Ico 1 n, ((i : ℝ))⁻¹) + ((n : ℝ))⁻¹ := by
    have hr : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hr, Finset.sum_range_succ]
    have hsub : (∑ x ∈ Finset.range (n - 1), ((x : ℝ) + 1)⁻¹) =
        ∑ i ∈ Finset.Ico 1 n, ((i : ℝ))⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast; ring
    rw [hsub]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hr.symm
    rw [hcast]
  calc
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ))
        = (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, ((i : ℝ))⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ = (n : ℝ) * ((harmonic n : ℝ) - ((n : ℝ))⁻¹) := by rw [hharm, hshift]; ring
    _ = (n : ℝ) * (harmonic n : ℝ) - 1 := by rw [mul_sub, mul_inv_cancel₀ hnpos]

/-- Exact harmonic-number identity for the adaptive star expected waiting time:
`∑ i ∈ Ico 1 n, n / (i + 1) = n * H_n - n` for `1 ≤ n`. -/
theorem sum_div_add_one_Ico_eq_mul_harmonic_sub {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1)) = (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) := by
  have hharm : (harmonic n : ℝ) = 1 + ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rw [Finset.sum_range_eq_add_Ico _ hn]; simp
  calc
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1))
        = (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) + 1)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ = (n : ℝ) * ((harmonic n : ℝ) - 1) := by rw [hharm]; ring
    _ = (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) := by ring

private lemma harmonic_sub_log_sub_eulerMascheroni_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ≤ 1 / (n : ℝ) := by
  have hmono : Monotone (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k : ℝ) + 1)) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1)⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
        field_simp [hk1.ne']; ring
      rwa [hsub] at h
    rw [Real.log_div hk2.ne' hk1.ne'] at hlog
    rw [harmonic_succ]
    push_cast
    have hlog2 : Real.log ((k : ℝ) + 1 + 1) = Real.log ((k : ℝ) + 2) := by congr 1; ring
    linarith
  have hanti : Antitone (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤ -(((k : ℝ) + 2)⁻¹) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
      have hsub : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(((k : ℝ) + 2)⁻¹) := by
        field_simp [hk2.ne']; ring
      rwa [hsub] at h
    rw [Real.log_div hk1.ne' hk2.ne'] at hlog
    rw [harmonic_succ (k + 1)]
    push_cast
    have h1 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [h1]
    linarith
  have hlo_lim : Filter.Tendsto (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k : ℝ) + 1))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log_add_one
  have hhi_lim : Filter.Tendsto
      (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
  have hle_gamma : (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) ≤ Real.eulerMascheroniConstant :=
    hmono.ge_of_tendsto hlo_lim n
  have hgamma_le : Real.eulerMascheroniConstant ≤ (harmonic n : ℝ) - Real.log (n : ℝ) := by
    have h := hanti.le_of_tendsto hhi_lim (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_diff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1pos.ne' hnpos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
    have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hnpos.ne']; ring
    rwa [hsub] at h
  exact ⟨by linarith, by linarith⟩

/-- Euler–Mascheroni asymptotic expansion for the static star expected waiting time:
`(∑_{i=1}^{n-1} n / i) - (n * log n + γ * n) = O(1)` as `n → ∞`. -/
theorem isBigO_static_star_expect_sub :
    (fun n : ℕ ↦
      (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ)) -
        ((n : ℝ) * Real.log (n : ℝ) + Real.eulerMascheroniConstant * (n : ℝ))) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨hlo, hhi⟩ := harmonic_sub_log_sub_eulerMascheroni_bounds hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_lo : 0 ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) := mul_nonneg hnpos.le hlo
  have hmul_hi : (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) ≤ 1 := by
    calc (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant)
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hhi hnpos.le
      _ = 1 := mul_one_div_cancel hnpos.ne'
  rw [sum_div_Ico_eq_mul_harmonic_sub hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
    abs_le]
  constructor <;> linarith

/-- Euler–Mascheroni asymptotic expansion for the adaptive star expected waiting time:
`(∑_{i=1}^{n-1} n / (i + 1)) - (n * log n - (1 - γ) * n) = O(1)` as `n → ∞`. -/
theorem isBigO_adaptive_star_expect_sub :
    (fun n : ℕ ↦
      (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1)) -
        ((n : ℝ) * Real.log (n : ℝ) -
          (1 - Real.eulerMascheroniConstant) * (n : ℝ))) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨hlo, hhi⟩ := harmonic_sub_log_sub_eulerMascheroni_bounds hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_lo : 0 ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) := mul_nonneg hnpos.le hlo
  have hmul_hi : (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) ≤ 1 := by
    calc (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant)
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hhi hnpos.le
      _ = 1 := mul_one_div_cancel hnpos.ne'
  rw [sum_div_add_one_Ico_eq_mul_harmonic_sub hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
    one_mul, abs_le]
  constructor <;> linarith

/-! ### Infinite-Horizon Measure, Stopping Times, and Expected Completion Times -/

/-- Single-round uniform presentation probability measure on `Fin n`. -/
noncomputable def singlePresentationMeasure (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin n))

theorem singlePresentationMeasure_def (n : ℕ) :
    singlePresentationMeasure n = Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by
  rfl

theorem isProbabilityMeasure_singlePresentationMeasure (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (singlePresentationMeasure n) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [singlePresentationMeasure_def]
  infer_instance

/-- Infinite-horizon semi-random presentation probability measure on sequences `ℕ → Fin n`:
the countably infinite i.i.d. product of `singlePresentationMeasure n`. -/
noncomputable def infiniteSemiRandomMeasure (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi (fun _ : ℕ ↦ singlePresentationMeasure n)

theorem infiniteSemiRandomMeasure_def (n : ℕ) :
    infiniteSemiRandomMeasure n =
      Measure.infinitePi (fun _ : ℕ ↦ singlePresentationMeasure n) := by
  rfl

theorem isProbabilityMeasure_infiniteSemiRandomMeasure (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (infiniteSemiRandomMeasure n) := by
  let _ := isProbabilityMeasure_singlePresentationMeasure n
  rw [infiniteSemiRandomMeasure_def]
  infer_instance

/-- Prefix projection from infinite trajectories `ℕ → Fin n` to `m`-round trajectories
`Fin m → Fin n`. -/
def infPrefixProj {n : ℕ} (m : ℕ) (u : ℕ → Fin n) : Fin m → Fin n :=
  fun t ↦ u t.val

theorem infPrefixProj_def {n : ℕ} (m : ℕ) (u : ℕ → Fin n) :
    infPrefixProj m u = fun t : Fin m ↦ u t.val := by
  rfl

theorem measurable_infPrefixProj {n : ℕ} (m : ℕ) :
    Measurable (infPrefixProj (n := n) m) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.val

/-- Pushing `infiniteSemiRandomMeasure n` forward along the `m`-round prefix projection
`infPrefixProj m` recovers the finite-horizon uniform measure `semiRandomMeasure n m`. -/
theorem map_infPrefixProj_infiniteSemiRandomMeasure (n m : ℕ) [NeZero n] :
    (infiniteSemiRandomMeasure n).map (infPrefixProj m) = semiRandomMeasure n m := by
  classical
  let _ := isProbabilityMeasure_singlePresentationMeasure n
  ext s _
  have hsing : ∀ v : Fin m → Fin n,
      (infiniteSemiRandomMeasure n).map (infPrefixProj m) {v} = semiRandomMeasure n m {v} := by
    intro v
    rw [Measure.map_apply (measurable_infPrefixProj m) (measurableSet_singleton v),
      infiniteSemiRandomMeasure_def, semiRandomMeasure_singleton]
    have hpre : infPrefixProj (n := n) m ⁻¹' {v} =
        Set.pi (Finset.range m) (fun t ↦ if ht : t < m then {v ⟨t, ht⟩} else Set.univ) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range]
      refine ⟨fun hu t ht ↦ ?_, fun hu ↦ funext fun t ↦ ?_⟩
      · have hval : u t = v ⟨t, ht⟩ := by simpa [infPrefixProj_def] using congrFun hu ⟨t, ht⟩
        simp [ht, hval]
      · simpa [t.isLt, infPrefixProj_def] using hu t.val t.isLt
    rw [hpre, Measure.infinitePi_pi _ (fun t _ ↦ by split_ifs <;> simp)]
    have hprod : (∏ t ∈ Finset.range m,
        singlePresentationMeasure n (if ht : t < m then {v ⟨t, ht⟩} else Set.univ)) =
        ∏ _t ∈ Finset.range m, ((n : ℝ≥0∞)⁻¹) := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hlt : t < m := Finset.mem_range.mp ht
      simp only [hlt, ↓reduceDIte, singlePresentationMeasure_def, Measure.uniformOfFinset_apply]
      simp [Finset.filter_eq', Fintype.card_fin]
    rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
  have hs_eq :
      s = ⋃ v ∈ (Finset.univ.filter (· ∈ s) : Finset (Fin m → Fin n)), ({v} : Set _) := by
    ext v; simp
  rw [hs_eq,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun v _ ↦ hsing v

private lemma restrictOnlineStrategy_onlineStrategyOfStep_const {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (step : Multiset (Sym2 (Fin n)) → Fin n → Fin n) :
    restrictOnlineStrategy hm (onlineStrategyOfStep (fun _ ↦ step)) =
      onlineStrategyOfStep (fun _ ↦ step) := by
  funext u₁ t
  suffices ∀ k : ℕ, ∀ s : Fin m₁, s.val = k →
      restrictOnlineStrategy hm (onlineStrategyOfStep (fun _ ↦ step)) u₁ s =
        onlineStrategyOfStep (fun _ ↦ step) u₁ s from
    this t.val t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs
    rw [restrictOnlineStrategy_def]
    dsimp only
    rw [onlineStrategyOfStep_eq, onlineStrategyOfStep_eq]
    let u_ext : Fin m → Fin n := fun q ↦ if hq : q.val < m₁ then u₁ ⟨q.val, hq⟩ else u₁ s
    have hpre : restrictPrefix hm u_ext = u₁ := by ext q; simp [u_ext, q.isLt]
    have hflt : Finset.univ.filter (fun q : Fin m ↦ q.val < s.val) =
        (Finset.univ.filter (fun q : Fin m₁ ↦ q.val < s.val)).map
          ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hq ↦ ⟨⟨q.val, hq.trans s.isLt⟩, hq, rfl⟩, fun ⟨r, hr, hreq⟩ ↦ hreq ▸ hr⟩
    have hhist :
        multigraphEdges (onlineStrategyOfStep (fun _ ↦ step) u_ext) u_ext s.val =
          multigraphEdges (onlineStrategyOfStep (fun _ ↦ step) u₁) u₁ s.val := by
      rw [multigraphEdges_def, multigraphEdges_def, hflt, Finset.map_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun q hq ↦ ?_
      have hqlt : q.val < s.val := (Finset.mem_filter.mp (Finset.mem_def.mpr hq)).2
      have h1 : u_ext (Fin.castLE hm q) = u₁ q := by simp [u_ext, q.isLt]
      have h2 : onlineStrategyOfStep (fun _ ↦ step) u_ext (Fin.castLE hm q) =
          onlineStrategyOfStep (fun _ ↦ step) u₁ q := by
        have hres := (restrictOnlineStrategy_apply_restrictPrefix hm
          (isOnlineStrategy_onlineStrategyOfStep (fun _ ↦ step)) u_ext q).symm
        rw [hpre] at hres
        exact hres.trans (ih q.val (hs ▸ hqlt) q rfl)
      simp [Function.comp_apply, h1, h2]
    have hu_eq : (if hs' : (⟨s.val, s.isLt.trans_le hm⟩ : Fin m).val < m₁ then
        u₁ ⟨(⟨s.val, s.isLt.trans_le hm⟩ : Fin m).val, hs'⟩ else u₁ s) = u₁ s := by
      simp [s.isLt]
    rw [hhist, hu_eq]

private lemma restrictOnlineStrategy_adaptiveOnStarStrategy {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (r : Fin n) :
    restrictOnlineStrategy hm (adaptiveOnStarStrategy m r) = adaptiveOnStarStrategy m₁ r :=
  restrictOnlineStrategy_onlineStrategyOfStep_const hm _

private lemma processGraph_constStarStrategy_le_starGraph {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) :
    processGraph (constStarStrategy m r) u ≤ SimpleGraph.starGraph r :=
  (processGraph_constStarStrategy_le_adaptiveOnStarStrategy r u).trans
    (processGraph_adaptiveOnStarStrategy_le_starGraph r u)

private lemma isTriangleSaturated_iff_card_neighborFinset_of_le_starGraph {n : ℕ}
    {r : Fin n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hle : G ≤ SimpleGraph.starGraph r) :
    IsTriangleSaturated G ↔ #(G.neighborFinset r) = n - 1 := by
  have hsub : G.neighborFinset r ⊆ Finset.univ.erase r := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hadj := hle hx
    rw [SimpleGraph.starGraph_adj] at hadj
    exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ x⟩
  have hcard_erase : #(Finset.univ.erase r) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  constructor
  · intro hsat
    have heq : G = SimpleGraph.starGraph r :=
      (isTriangleSaturated_iff_maximal.mp hsat).eq_of_le
        (SimpleGraph.cliqueFree_starGraph_three r) hle
    have hstar : (SimpleGraph.starGraph r).neighborFinset r = Finset.univ.erase r := by
      ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, ne_comm]
    have hnf : G.neighborFinset r = (SimpleGraph.starGraph r).neighborFinset r := by
      ext x; simp [SimpleGraph.mem_neighborFinset, heq]
    rw [hnf, hstar, hcard_erase]
  · intro hcard
    have hneigh : G.neighborFinset r = Finset.univ.erase r :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_erase])
    have heq : G = SimpleGraph.starGraph r := by
      refine le_antisymm hle fun x y hxy ↦ ?_
      rw [SimpleGraph.starGraph_adj] at hxy
      rcases hxy with ⟨hne, hxr | hyr⟩
      · rw [hxr]
        exact (SimpleGraph.mem_neighborFinset _ r y).mp
          (hneigh ▸ Finset.mem_erase.mpr ⟨(hxr ▸ hne).symm, Finset.mem_univ y⟩)
      · rw [hyr]
        exact ((SimpleGraph.mem_neighborFinset _ r x).mp
          (hneigh ▸ Finset.mem_erase.mpr ⟨hyr ▸ hne, Finset.mem_univ x⟩)).symm
    rw [heq]
    exact isTriangleSaturated_starGraph r

private lemma processGraph_constStarStrategy_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (r : Fin n) (u : ℕ → Fin n) :
    processGraph (constStarStrategy m₁ r) (infPrefixProj m₁ u) ≤
      processGraph (constStarStrategy m₂ r) (infPrefixProj m₂ u) := by
  intro x y hxy
  rw [processGraph_adj_iff] at hxy ⊢
  obtain ⟨hne, t, hor⟩ := hxy
  refine ⟨hne, ⟨t.val, t.isLt.trans_le hm⟩, ?_⟩
  simpa [infPrefixProj_def, constStarStrategy_def] using hor

private lemma processGraph_adaptiveOnStarStrategy_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (r : Fin n) (u : ℕ → Fin n) :
    processGraph (adaptiveOnStarStrategy m₁ r) (infPrefixProj m₁ u) ≤
      processGraph (adaptiveOnStarStrategy m₂ r) (infPrefixProj m₂ u) := by
  have hpre : restrictPrefix hm (infPrefixProj m₂ u) = infPrefixProj m₁ u := by
    ext i; simp [restrictPrefix_apply, infPrefixProj_def]
  rw [← hpre, ← restrictOnlineStrategy_adaptiveOnStarStrategy hm r,
    ← processGraphPrefix_eq_processGraph_restrictOnlineStrategy hm
      (isOnlineStrategy_adaptiveOnStarStrategy m₂ r)]
  intro x y hxy
  rw [processGraphPrefix_adj_iff] at hxy
  rw [processGraph_adj_iff]
  exact ⟨hxy.1, hxy.2.imp fun _ ht ↦ ht.2⟩

/-- Infinite-horizon completion time (in `ℕ∞`, taking `⊤` if never saturated) of the static online
star strategy `constStarStrategy _ r`. -/
noncomputable def staticStarStoppingTime {n : ℕ} (r : Fin n) (u : ℕ → Fin n) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧
    IsTriangleSaturated (processGraph (constStarStrategy k r) (infPrefixProj k u))}

/-- Infinite-horizon completion time (in `ℕ∞`, taking `⊤` if never saturated) of the adaptive
online star strategy `adaptiveOnStarStrategy _ r`. -/
noncomputable def adaptiveStarStoppingTime {n : ℕ} (r : Fin n) (u : ℕ → Fin n) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧
    IsTriangleSaturated (processGraph (adaptiveOnStarStrategy k r) (infPrefixProj k u))}

/-- Pointwise dominance: the adaptive star strategy always finishes no later than the static star
strategy. -/
theorem adaptiveStarStoppingTime_le_staticStarStoppingTime {n : ℕ} (r : Fin n) (u : ℕ → Fin n) :
    adaptiveStarStoppingTime r u ≤ staticStarStoppingTime r u := by
  refine sInf_le_sInf ?_
  rintro _ ⟨k, rfl, hsat⟩
  refine ⟨k, rfl, ?_⟩
  have heq : processGraph (constStarStrategy k r) (infPrefixProj k u) = SimpleGraph.starGraph r :=
    (isTriangleSaturated_iff_maximal.mp hsat).eq_of_le
      (SimpleGraph.cliqueFree_starGraph_three r) (processGraph_constStarStrategy_le_starGraph r _)
  have heq2 : processGraph (adaptiveOnStarStrategy k r) (infPrefixProj k u) =
      SimpleGraph.starGraph r :=
    le_antisymm (processGraph_adaptiveOnStarStrategy_le_starGraph r _)
      (heq ▸ processGraph_constStarStrategy_le_adaptiveOnStarStrategy r _)
  rw [heq2]
  exact isTriangleSaturated_starGraph r

theorem lt_staticStarStoppingTime_iff {n : ℕ} (r : Fin n) (u : ℕ → Fin n) (m : ℕ) :
    (m : ℕ∞) < staticStarStoppingTime r u ↔
      ¬ IsTriangleSaturated (processGraph (constStarStrategy m r) (infPrefixProj m u)) := by
  constructor
  · intro hlt hsat
    exact hlt.not_ge (sInf_le ⟨m, rfl, hsat⟩)
  · intro hnsat
    refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (le_sInf ?_)
    rintro _ ⟨k, rfl, hsat⟩
    by_contra hlt
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (by exact_mod_cast not_le.mp hlt)
    have hle1 : processGraph (constStarStrategy k r) (infPrefixProj k u) ≤
        processGraph (constStarStrategy m r) (infPrefixProj m u) :=
      processGraph_constStarStrategy_mono hkm r u
    have hle2 : processGraph (constStarStrategy m r) (infPrefixProj m u) ≤
        SimpleGraph.starGraph r :=
      processGraph_constStarStrategy_le_starGraph r _
    have heq1 : processGraph (constStarStrategy k r) (infPrefixProj k u) =
        SimpleGraph.starGraph r :=
      (isTriangleSaturated_iff_maximal.mp hsat).eq_of_le
        (SimpleGraph.cliqueFree_starGraph_three r) (hle1.trans hle2)
    have heq2 : processGraph (constStarStrategy m r) (infPrefixProj m u) =
        SimpleGraph.starGraph r :=
      le_antisymm hle2 (heq1 ▸ hle1)
    exact hnsat (heq2 ▸ isTriangleSaturated_starGraph r)

theorem lt_adaptiveStarStoppingTime_iff {n : ℕ} (r : Fin n) (u : ℕ → Fin n) (m : ℕ) :
    (m : ℕ∞) < adaptiveStarStoppingTime r u ↔
      ¬ IsTriangleSaturated (processGraph (adaptiveOnStarStrategy m r) (infPrefixProj m u)) := by
  constructor
  · intro hlt hsat
    exact hlt.not_ge (sInf_le ⟨m, rfl, hsat⟩)
  · intro hnsat
    refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (le_sInf ?_)
    rintro _ ⟨k, rfl, hsat⟩
    by_contra hlt
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (by exact_mod_cast not_le.mp hlt)
    have hle1 : processGraph (adaptiveOnStarStrategy k r) (infPrefixProj k u) ≤
        processGraph (adaptiveOnStarStrategy m r) (infPrefixProj m u) :=
      processGraph_adaptiveOnStarStrategy_mono hkm r u
    have hle2 : processGraph (adaptiveOnStarStrategy m r) (infPrefixProj m u) ≤
        SimpleGraph.starGraph r :=
      processGraph_adaptiveOnStarStrategy_le_starGraph r _
    have heq1 : processGraph (adaptiveOnStarStrategy k r) (infPrefixProj k u) =
        SimpleGraph.starGraph r :=
      (isTriangleSaturated_iff_maximal.mp hsat).eq_of_le
        (SimpleGraph.cliqueFree_starGraph_three r) (hle1.trans hle2)
    have heq2 : processGraph (adaptiveOnStarStrategy m r) (infPrefixProj m u) =
        SimpleGraph.starGraph r :=
      le_antisymm hle2 (heq1 ▸ hle1)
    exact hnsat (heq2 ▸ isTriangleSaturated_starGraph r)

private lemma card_neighborFinset_constStar_split {n m : ℕ} (r : Fin n)
    (u₁ : Fin m → Fin n) (u₂ : Fin ((m + 1) - m) → Fin n) :
    #((processGraph (constStarStrategy (m + 1) r)
        (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))).neighborFinset r) =
      if u₂ ⟨0, by omega⟩ ≠ r ∧
          u₂ ⟨0, by omega⟩ ∉ (processGraph (constStarStrategy m r) u₁).neighborFinset r
      then #((processGraph (constStarStrategy m r) u₁).neighborFinset r) + 1
      else #((processGraph (constStarStrategy m r) u₁).neighborFinset r) := by
  classical
  let S₁ := (processGraph (constStarStrategy m r) u₁).neighborFinset r
  let S₂ := (processGraph (constStarStrategy (m + 1) r)
    (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))).neighborFinset r
  let x₀ : Fin n := u₂ ⟨0, by omega⟩
  have hS₂ : ∀ y : Fin n, y ∈ S₂ ↔ y ∈ S₁ ∨ (y ≠ r ∧ y = x₀) := by
    intro y
    dsimp only [S₁, S₂]
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      processGraph_adj_iff, processGraph_adj_iff]
    simp only [constStarStrategy_def]
    constructor
    · rintro ⟨hry, t, ht⟩
      have hyr : y ≠ r := hry.symm
      by_cases htm : t.val < m
      · left
        refine ⟨hry, ⟨t.val, htm⟩, ?_⟩
        rwa [splitTrajEquiv_apply_of_lt (Nat.le_succ m) u₁ u₂ htm] at ht
      · right
        have htge : m ≤ t.val := le_of_not_gt htm
        have hteq : t.val = m := by have := t.isLt; omega
        rw [splitTrajEquiv_apply_of_ge (Nat.le_succ m) u₁ u₂ htge] at ht
        have h0 : (⟨t.val - m, by omega⟩ : Fin ((m + 1) - m)) = ⟨0, by omega⟩ :=
          Fin.ext (by omega)
        rw [h0] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hyr, (hyr h2).elim⟩
        · exact ⟨hyr, h2⟩
    · rintro (⟨hry, t, ht⟩ | ⟨hyr, rfl⟩)
      · refine ⟨hry, ⟨t.val, t.isLt.trans (Nat.lt_succ_self m)⟩, ?_⟩
        rwa [splitTrajEquiv_apply_of_lt (Nat.le_succ m) u₁ u₂ t.isLt]
      · refine ⟨hyr.symm, Fin.last m, ?_⟩
        right
        refine ⟨trivial, ?_⟩
        have hge_last : m ≤ (Fin.last m).val := by simp
        rw [splitTrajEquiv_apply_of_ge (Nat.le_succ m) u₁ u₂ hge_last]
        simp [x₀]
  by_cases hcond : x₀ ≠ r ∧ x₀ ∉ S₁
  · change #S₂ = if x₀ ≠ r ∧ x₀ ∉ S₁ then #S₁ + 1 else #S₁
    simp only [eq_true hcond, ↓reduceIte]
    have heq : S₂ = insert x₀ S₁ := by
      ext y; rw [hS₂, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim Or.inr fun ⟨_, hy⟩ ↦ Or.inl hy,
        fun h ↦ h.elim (fun hy ↦ Or.inr ⟨hy ▸ hcond.1, hy⟩) Or.inl⟩
    rw [heq, Finset.card_insert_of_notMem hcond.2]
  · change #S₂ = if x₀ ≠ r ∧ x₀ ∉ S₁ then #S₁ + 1 else #S₁
    simp only [eq_false hcond, ↓reduceIte]
    have heq : S₂ = S₁ := by
      ext y; rw [hS₂]
      exact ⟨fun h ↦ h.elim id fun ⟨hyr, hy⟩ ↦ by_contra fun hy1 ↦ hcond ⟨hy ▸ hyr, hy ▸ hy1⟩,
        Or.inl⟩
    rw [heq]

private lemma card_neighborFinset_adaptiveStar_split {n m : ℕ} (r : Fin n)
    (u₁ : Fin m → Fin n) (u₂ : Fin ((m + 1) - m) → Fin n) :
    #((processGraph (adaptiveOnStarStrategy (m + 1) r)
        (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))).neighborFinset r) =
      if #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) < n - 1 ∧
          (u₂ ⟨0, by omega⟩ = r ∨
            u₂ ⟨0, by omega⟩ ∉ (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r)
      then #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) + 1
      else #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) := by
  classical
  let u := splitTrajEquiv (Nat.le_succ m) (u₁, u₂)
  let σ := adaptiveOnStarStrategy (m + 1) r
  let G₁ := processGraph (adaptiveOnStarStrategy m r) u₁
  let S₁ := G₁.neighborFinset r
  let S₂ := (processGraph σ u).neighborFinset r
  let x₀ : Fin n := u₂ ⟨0, by omega⟩
  have hpref : processGraphPrefix σ u m = G₁ := by
    rw [processGraphPrefix_eq_processGraph_restrictOnlineStrategy (Nat.le_succ m)
      (isOnlineStrategy_adaptiveOnStarStrategy (m + 1) r) u,
      restrictPrefix_splitTrajEquiv, restrictOnlineStrategy_adaptiveOnStarStrategy]
  have hsplit : processGraph σ u =
      G₁ ⊔ SimpleGraph.edge (u (Fin.last m)) (σ u (Fin.last m)) := by
    ext x y
    rw [SimpleGraph.sup_adj, ← hpref, processGraph_adj_iff, processGraphPrefix_adj_iff,
      SimpleGraph.edge_adj]
    constructor
    · rintro ⟨hne, t, hor⟩
      by_cases htm : t.val < m
      · left; exact ⟨hne, t, htm, hor⟩
      · right
        have htl : t = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := t.isLt; omega)
        subst htl
        exact ⟨hor, hne⟩
    · rintro (⟨hne, t, _, hor⟩ | ⟨hor, hne⟩)
      · exact ⟨hne, t, hor⟩
      · exact ⟨hne, Fin.last m, hor⟩
  have hu_last : u (Fin.last m) = x₀ := by
    have hge_last : m ≤ (Fin.last m).val := by simp
    dsimp only [u]
    rw [splitTrajEquiv_apply_of_ge (Nat.le_succ m) u₁ u₂ hge_last]
    simp [x₀]
  have hstep : σ u (Fin.last m) =
      if x₀ = r then
        let missing := Finset.univ.filter
          (fun y : Fin n ↦ y ≠ r ∧ s(r, y) ∉ multigraphEdges (σ u) u m)
        if hne : missing.Nonempty then missing.min' hne else r
      else r := by
    have he := onlineStrategyOfStep_eq
      (fun (_ : Fin (m + 1)) H x ↦
        if x = r then
          let missing := Finset.univ.filter (fun y : Fin n ↦ y ≠ r ∧ s(r, y) ∉ H)
          if hne : missing.Nonempty then missing.min' hne else r
        else r) u (Fin.last m)
    simpa [σ, adaptiveOnStarStrategy, hu_last] using he
  have hmiss : Finset.univ.filter (fun y : Fin n ↦ y ≠ r ∧ s(r, y) ∉ multigraphEdges (σ u) u m) =
      (Finset.univ.erase r) \ S₁ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase,
      S₁, SimpleGraph.mem_neighborFinset, ← hpref,
      processGraphPrefix_eq_fromEdgeSet_multigraphEdges, SimpleGraph.fromEdgeSet_adj,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hnot⟩
      exact ⟨⟨hy, trivial⟩, fun ⟨hmem, _⟩ ↦ hnot hmem⟩
    · rintro ⟨⟨hy, _⟩, hnot⟩
      exact ⟨hy, fun hmem ↦ hnot ⟨hmem, hy.symm⟩⟩
  have hS₁_sub : S₁ ⊆ Finset.univ.erase r := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have hadj := processGraph_adaptiveOnStarStrategy_le_starGraph r u₁ hy
    rw [SimpleGraph.starGraph_adj] at hadj
    exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ y⟩
  have hcard_erase : #(Finset.univ.erase r) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  have hS₁_lt_iff : #S₁ < n - 1 ↔ ((Finset.univ.erase r) \ S₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    constructor
    · intro hlt hsub
      have := Finset.card_le_card hsub
      omega
    · intro hnot
      by_contra hge
      have heq : S₁ = Finset.univ.erase r :=
        Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
      exact hnot (heq ▸ Subset.rfl)
  change #S₂ = if #S₁ < n - 1 ∧ (x₀ = r ∨ x₀ ∉ S₁) then #S₁ + 1 else #S₁
  by_cases hlt : #S₁ < n - 1
  · have hne : ((Finset.univ.erase r) \ S₁).Nonempty := hS₁_lt_iff.mp hlt
    by_cases hxr : x₀ = r
    · have hcond : #S₁ < n - 1 ∧ (x₀ = r ∨ x₀ ∉ S₁) := ⟨hlt, .inl hxr⟩
      simp only [eq_true hcond, ↓reduceIte]
      let missing := Finset.univ.filter
        (fun y : Fin n ↦ y ≠ r ∧ s(r, y) ∉ multigraphEdges (σ u) u m)
      have hne' : missing.Nonempty := by dsimp only [missing]; exact hmiss ▸ hne
      have hstep_eq : σ u (Fin.last m) = missing.min' hne' := by
        rw [hstep]
        simp only [hxr, ↓reduceIte]
        split_ifs with hne2
        · rfl
        · exact (hne2 hne').elim
      have hmin_mem : missing.min' hne' ∈ (Finset.univ.erase r) \ S₁ :=
        hmiss ▸ Finset.min'_mem missing hne'
      have hmin_ne : missing.min' hne' ≠ r :=
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmin_mem).1).1
      have hmin_notin : missing.min' hne' ∉ S₁ := (Finset.mem_sdiff.mp hmin_mem).2
      have heq : S₂ = insert (missing.min' hne') S₁ := by
        ext y
        simp only [S₂, SimpleGraph.mem_neighborFinset, hsplit, SimpleGraph.sup_adj,
          SimpleGraph.edge_adj, hu_last, hxr, hstep_eq, Finset.mem_insert, S₁]
        constructor
        · rintro (hy | ⟨hor, hry⟩)
          · exact .inr hy
          · rcases hor with ⟨_, hy⟩ | ⟨_, h2⟩
            · exact .inl hy
            · exact (hry h2.symm).elim
        · rintro (rfl | hy)
          · exact .inr ⟨.inl ⟨trivial, rfl⟩, hmin_ne.symm⟩
          · exact .inl hy
      rw [heq, Finset.card_insert_of_notMem hmin_notin]
    · have hS₂_eq : S₂ = insert x₀ S₁ := by
        ext y
        simp only [S₂, SimpleGraph.mem_neighborFinset, hsplit, SimpleGraph.sup_adj,
          SimpleGraph.edge_adj, hu_last, hstep, hxr, ↓reduceIte, Finset.mem_insert, S₁]
        constructor
        · rintro (hy | ⟨hor, hry⟩)
          · exact .inr hy
          · rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hxr h1.symm).elim
            · exact .inl h2
        · rintro (rfl | hy)
          · exact .inr ⟨.inr ⟨trivial, rfl⟩, Ne.symm hxr⟩
          · exact .inl hy
      rw [hS₂_eq]
      by_cases hmem : x₀ ∈ S₁
      · have hcond : ¬ (#S₁ < n - 1 ∧ (x₀ = r ∨ x₀ ∉ S₁)) := by tauto
        simp only [eq_false hcond, ↓reduceIte, Finset.insert_eq_of_mem hmem]
      · have hcond : #S₁ < n - 1 ∧ (x₀ = r ∨ x₀ ∉ S₁) := ⟨hlt, .inr hmem⟩
        simp only [eq_true hcond, ↓reduceIte, Finset.card_insert_of_notMem hmem]
  · have hcond : ¬ (#S₁ < n - 1 ∧ (x₀ = r ∨ x₀ ∉ S₁)) := fun h ↦ hlt h.1
    simp only [eq_false hcond, ↓reduceIte]
    have hS₁_eq : S₁ = Finset.univ.erase r := by
      have := Finset.card_le_card hS₁_sub
      exact Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
    have hmiss_empty : ¬ ((Finset.univ.erase r) \ S₁).Nonempty := by
      rw [hS₁_eq, Finset.sdiff_self]; exact Finset.not_nonempty_empty
    have heq : S₂ = S₁ := by
      ext y
      simp only [S₂, SimpleGraph.mem_neighborFinset, hsplit, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, hu_last, S₁]
      refine ⟨?_, Or.inl⟩
      rintro (hy | ⟨hor, hry⟩)
      · exact hy
      · by_cases hxr : x₀ = r
        · have hne' : ¬ (Finset.univ.filter
              (fun z : Fin n ↦ z ≠ r ∧ s(r, z) ∉ multigraphEdges (σ u) u m)).Nonempty :=
            hmiss ▸ hmiss_empty
          have hstep_eq : σ u (Fin.last m) = r := by
            rw [hstep]
            simp only [hxr, ↓reduceIte]
            split_ifs
            rfl
          rw [hxr, hstep_eq] at hor
          rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (hry h2.symm).elim
        · have hstep_eq : σ u (Fin.last m) = r := by
            rw [hstep]; simp only [hxr, ↓reduceIte]
          rw [hstep_eq] at hor
          rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hxr h1.symm).elim
          · have hy_mem : y ∈ S₁ :=
              hS₁_eq ▸ Finset.mem_erase.mpr ⟨h2 ▸ hry.symm, Finset.mem_univ y⟩
            exact (SimpleGraph.mem_neighborFinset _ r y).mp hy_mem
    rw [heq]

private lemma tsum_markov_chain_eq {K : ℕ} (P : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hnonneg : ∀ m k, 0 ≤ P m k)
    (h00 : P 0 0 = 1) (h0pos : ∀ k, 0 < k → P 0 k = 0)
    (hq : ∀ k < K, 0 < q k ∧ q k ≤ 1)
    (hrec0 : ∀ m, P (m + 1) 0 = (1 - q 0) * P m 0)
    (hrec : ∀ m k, 1 ≤ k → k < K →
      P (m + 1) k = q (k - 1) * P m (k - 1) + (1 - q k) * P m k) :
    (∀ k < K, Summable (fun m ↦ P m k) ∧ ∑' m : ℕ, P m k = (q k)⁻¹) ∧
    (Summable (fun m ↦ ∑ k ∈ Finset.range K, P m k) ∧
      ∑' m : ℕ, (∑ k ∈ Finset.range K, P m k) = ∑ k ∈ Finset.range K, (q k)⁻¹) := by
  have hstep : ∀ k < K, Summable (fun m ↦ P m k) ∧ ∑' m : ℕ, P m k = (q k)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨hq0, hq1⟩ := hq 0 hk
      have hpow : ∀ m, P m 0 = (1 - q 0) ^ m := by
        intro m
        induction m with
        | zero => simp [h00]
        | succ m ih => rw [hrec0, ih, pow_succ']
      simp_rw [hpow]
      have hsum : Summable (fun m : ℕ ↦ (1 - q 0) ^ m) :=
        summable_geometric_of_lt_one (by linarith) (by linarith)
      have htsum : ∑' m : ℕ, (1 - q 0) ^ m = (q 0)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by linarith) (by linarith)]
        ring_nf
      exact ⟨hsum, htsum⟩
    | succ k ih =>
      intro hk
      obtain ⟨hsum_k, htsum_k⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨hqk, _⟩ := hq k (Nat.lt_of_succ_lt hk)
      obtain ⟨hqk1, hqk1_le⟩ := hq (k + 1) hk
      have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, P m (k + 1) ≤ (q (k + 1))⁻¹ := by
        intro N
        have hS : ∑ m ∈ Finset.range (N + 1), P m (k + 1) =
            q k * (∑ m ∈ Finset.range N, P m k) +
              (1 - q (k + 1)) * (∑ m ∈ Finset.range N, P m (k + 1)) := by
          rw [Finset.sum_range_succ', h0pos (k + 1) (Nat.succ_pos k), add_zero]
          have hcongr : ∑ m ∈ Finset.range N, P (m + 1) (k + 1) =
              ∑ m ∈ Finset.range N, (q k * P m k + (1 - q (k + 1)) * P m (k + 1)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simpa using hrec m (k + 1) (Nat.le_add_left 1 k) hk
          rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hmono : ∑ m ∈ Finset.range N, P m (k + 1) ≤
            ∑ m ∈ Finset.range (N + 1), P m (k + 1) := by
          rw [Finset.sum_range_succ]
          linarith [hnonneg N (k + 1)]
        have hle_sum : ∑ m ∈ Finset.range N, P m k ≤ (q k)⁻¹ := by
          rw [← htsum_k]
          exact hsum_k.sum_le_tsum (Finset.range N) (fun m _ ↦ hnonneg m k)
        have hmul : q (k + 1) * (∑ m ∈ Finset.range N, P m (k + 1)) ≤ 1 := by
          calc q (k + 1) * (∑ m ∈ Finset.range N, P m (k + 1))
              = (∑ m ∈ Finset.range N, P m (k + 1)) -
                  (1 - q (k + 1)) * (∑ m ∈ Finset.range N, P m (k + 1)) := by ring
            _ ≤ (∑ m ∈ Finset.range (N + 1), P m (k + 1)) -
                  (1 - q (k + 1)) * (∑ m ∈ Finset.range N, P m (k + 1)) := by linarith
            _ = q k * (∑ m ∈ Finset.range N, P m k) := by linarith
            _ ≤ q k * (q k)⁻¹ := mul_le_mul_of_nonneg_left hle_sum hqk.le
            _ = 1 := mul_inv_cancel₀ hqk.ne'
        rw [← one_div, le_div_iff₀ hqk1]
        linarith
      have hsum_k1 : Summable (fun m ↦ P m (k + 1)) :=
        summable_of_sum_range_le (fun m ↦ hnonneg m (k + 1)) hpart
      have htsum_eq : ∑' m : ℕ, P m (k + 1) =
          q k * (∑' m : ℕ, P m k) + (1 - q (k + 1)) * (∑' m : ℕ, P m (k + 1)) := by
        calc ∑' m : ℕ, P m (k + 1)
            = P 0 (k + 1) + ∑' m : ℕ, P (m + 1) (k + 1) := hsum_k1.tsum_eq_zero_add
          _ = ∑' m : ℕ, (q k * P m k + (1 - q (k + 1)) * P m (k + 1)) := by
              rw [h0pos (k + 1) (Nat.succ_pos k), zero_add]
              congr 1; ext m; simpa using hrec m (k + 1) (Nat.le_add_left 1 k) hk
          _ = ∑' m : ℕ, (q k * P m k) + ∑' m : ℕ, ((1 - q (k + 1)) * P m (k + 1)) :=
              (hsum_k.mul_left _).tsum_add (hsum_k1.mul_left _)
          _ = q k * (∑' m : ℕ, P m k) + (1 - q (k + 1)) * (∑' m : ℕ, P m (k + 1)) := by
              rw [tsum_mul_left, tsum_mul_left]
      rw [htsum_k, mul_inv_cancel₀ hqk.ne'] at htsum_eq
      have h1 : q (k + 1) * (∑' m : ℕ, P m (k + 1)) = 1 := by linarith
      exact ⟨hsum_k1, eq_inv_of_mul_eq_one_right h1⟩
  refine ⟨hstep, ?_⟩
  have hsum_range : Summable (fun m ↦ ∑ k ∈ Finset.range K, P m k) :=
    summable_sum fun k hk ↦ (hstep k (Finset.mem_range.mp hk)).1
  have htsum_range : ∀ M ≤ K,
      ∑' m : ℕ, (∑ k ∈ Finset.range M, P m k) = ∑ k ∈ Finset.range M, (q k)⁻¹ := by
    intro M hM
    induction M with
    | zero => simp
    | succ M' ih =>
      have hsum1 : Summable (fun m ↦ ∑ k ∈ Finset.range M', P m k) :=
        summable_sum fun k hk ↦
          (hstep k ((Finset.mem_range.mp hk).trans_le (Nat.le_of_succ_le hM))).1
      have hsum2 : Summable (fun m ↦ P m M') := (hstep M' hM).1
      simp_rw [Finset.sum_range_succ]
      rw [hsum1.tsum_add hsum2, ih (Nat.le_of_succ_le hM), (hstep M' hM).2]
  exact ⟨hsum_range, htsum_range K le_rfl⟩

private lemma stoppingTime_expect_eq_tsum {n : ℕ} [NeZero n]
    (τ : (ℕ → Fin n) → ℕ∞) (E : ∀ m : ℕ, Set (Fin m → Fin n))
    (hτ : ∀ (m : ℕ) (u : ℕ → Fin n), ((m : ℕ∞) < τ u) ↔ infPrefixProj m u ∈ E m)
    {S : ℝ} (hS : HasSum (fun m : ℕ ↦ (semiRandomMeasure n m).real (E m)) S) :
    (∀ᵐ u ∂(infiniteSemiRandomMeasure n), τ u ≠ ⊤) ∧
      Integrable (fun u ↦ ((τ u).toNat : ℝ)) (infiniteSemiRandomMeasure n) ∧
      ∫ u, ((τ u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) = S := by
  classical
  let μ := infiniteSemiRandomMeasure n
  let _ := isProbabilityMeasure_infiniteSemiRandomMeasure n
  have hmeas_set : ∀ m : ℕ, MeasurableSet {u : ℕ → Fin n | (m : ℕ∞) < τ u} := by
    intro m
    have heq : {u : ℕ → Fin n | (m : ℕ∞) < τ u} = infPrefixProj m ⁻¹' (E m) := by
      ext u; exact hτ m u
    rw [heq]
    exact (MeasurableSet.of_discrete).preimage (measurable_infPrefixProj m)
  let f : ℕ → (ℕ → Fin n) → ℝ≥0∞ := fun m u ↦ if (m : ℕ∞) < τ u then 1 else 0
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦
    Measurable.ite (hmeas_set m) measurable_const measurable_const
  have hsum_val : ∀ u : ℕ → Fin n, (∑' m : ℕ, f m u) = (τ u : ℝ≥0∞) := by
    intro u
    cases hx : τ u with
    | top =>
      have hf1 : ∀ m : ℕ, f m u = 1 := fun m ↦ by simp [f, hx]
      simp_rw [hf1, ENNReal.tsum_one]
      simp
    | coe k =>
      have hsupp : ∀ m : ℕ, m ∉ Finset.range k → f m u = 0 := by
        intro m hm
        simp only [Finset.mem_range, not_lt] at hm
        simp [f, hx, hm]
      rw [tsum_eq_sum hsupp]
      have h1 : ∀ m ∈ Finset.range k, f m u = (1 : ℝ≥0∞) := by
        intro m hm
        simp only [Finset.mem_range] at hm
        simp [f, hx, hm]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      simp
  have hmeas_coe : Measurable (fun u ↦ (τ u : ℝ≥0∞)) := by
    have ht : (fun u ↦ (τ u : ℝ≥0∞)) = fun u ↦ ⨆ N : ℕ, ∑ m ∈ Finset.range N, f m u := by
      ext u
      rw [← hsum_val u, ENNReal.tsum_eq_iSup_nat]
    rw [ht]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun m _ ↦ hf_meas m
  have hprob_eq : ∀ m : ℕ,
      μ {u | (m : ℕ∞) < τ u} = ENNReal.ofReal ((semiRandomMeasure n m).real (E m)) := by
    intro m
    have heq : {u : ℕ → Fin n | (m : ℕ∞) < τ u} = infPrefixProj m ⁻¹' (E m) := by
      ext u; exact hτ m u
    rw [heq, ← Measure.map_apply (measurable_infPrefixProj m) MeasurableSet.of_discrete,
      map_infPrefixProj_infiniteSemiRandomMeasure]
    let _ := isProbabilityMeasure_semiRandomMeasure n m
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlint : ∫⁻ u, (τ u : ℝ≥0∞) ∂μ = ENNReal.ofReal S := by
    calc ∫⁻ u, (τ u : ℝ≥0∞) ∂μ
        = ∫⁻ u, (∑' m : ℕ, f m u) ∂μ := by congr 1; ext u; exact (hsum_val u).symm
      _ = ∑' m : ℕ, ∫⁻ u, f m u ∂μ := lintegral_tsum fun m ↦ (hf_meas m).aemeasurable
      _ = ∑' m : ℕ, μ {u | (m : ℕ∞) < τ u} := by
          congr 1; ext m
          have hfeq : f m = {u | (m : ℕ∞) < τ u}.indicator (fun _ ↦ 1) := by
            ext u; simp [f, Set.indicator_apply]
          rw [hfeq, lintegral_indicator (hmeas_set m), setLIntegral_one]
      _ = ∑' m : ℕ, ENNReal.ofReal ((semiRandomMeasure n m).real (E m)) := by
          congr 1; ext m; exact hprob_eq m
      _ = ENNReal.ofReal (∑' m : ℕ, (semiRandomMeasure n m).real (E m)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ measureReal_nonneg) hS.summable).symm
      _ = ENNReal.ofReal S := by rw [hS.tsum_eq]
  have hne_top : ∫⁻ u, (τ u : ℝ≥0∞) ∂μ ≠ ⊤ := hlint ▸ ENNReal.ofReal_ne_top
  have hae_top : ∀ᵐ u ∂μ, (τ u : ℝ≥0∞) < ⊤ := ae_lt_top hmeas_coe hne_top
  have hae_ne : ∀ᵐ u ∂μ, τ u ≠ ⊤ := by
    filter_upwards [hae_top] with u hu htop
    simp [htop] at hu
  have htoReal_eq : ∀ u, ((τ u).toNat : ℝ) = (τ u : ℝ≥0∞).toReal := by
    intro u; cases hx : τ u <;> simp
  have hint : Integrable (fun u ↦ ((τ u).toNat : ℝ)) μ := by
    simp_rw [htoReal_eq]
    exact integrable_toReal_of_lintegral_ne_top hmeas_coe.aemeasurable hne_top
  have heval : ∫ u, ((τ u).toNat : ℝ) ∂μ = S := by
    simp_rw [htoReal_eq]
    rw [integral_toReal hmeas_coe.aemeasurable hae_top, hlint, ENNReal.toReal_ofReal]
    exact hS.tsum_eq ▸ tsum_nonneg (fun m ↦ measureReal_nonneg)
  exact ⟨hae_ne, hint, heval⟩

private lemma real_eq_integral_ite {n m : ℕ} [NeZero n] (P : (Fin m → Fin n) → Prop)
    [DecidablePred P] :
    (semiRandomMeasure n m).real {u | P u} =
      ∫ u, (if P u then (1 : ℝ) else 0) ∂(semiRandomMeasure n m) := by
  rw [semiRandomMeasure_real_apply, integral_semiRandomMeasure, Finset.sum_boole]
  simp

private lemma integral_semiRandomMeasure_sub_succ {n k : ℕ} [NeZero n] (hk : k = 1)
    (i : Fin k) (g : Fin n → ℝ) :
    ∫ u₂ : Fin k → Fin n, g (u₂ i) ∂(semiRandomMeasure n k) =
      (∑ x : Fin n, g x) / (n : ℝ) := by
  subst hk
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  rw [integral_semiRandomMeasure]
  let e : (Fin 1 → Fin n) ≃ Fin n :=
    { toFun := fun u ↦ u 0
      invFun := fun x _ ↦ x
      left_inv := fun u ↦ funext fun j ↦ congrArg u (Fin.fin_one_eq_zero j).symm
      right_inv := fun _ ↦ rfl }
  have hsum : (∑ u : Fin 1 → Fin n, g (u 0)) = ∑ x : Fin n, g x :=
    e.sum_comp g
  rw [hsum]
  simp

private lemma sum_static_rec {n : ℕ} [NeZero n] (r : Fin n) :
    HasSum (fun m : ℕ ↦ (semiRandomMeasure n m).real
        {u : Fin m → Fin n | ¬ IsTriangleSaturated (processGraph (constStarStrategy m r) u)})
      (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
  let S_static : ∀ m : ℕ, (Fin m → Fin n) → Finset (Fin n) :=
    fun m u ↦ (processGraph (constStarStrategy m r) u).neighborFinset r
  let pS : ℕ → ℕ → ℝ := fun m k ↦ (semiRandomMeasure n m).real {u | #(S_static m u) = k}
  let qS : ℕ → ℝ := fun k ↦ ((n - 1 - k : ℕ) : ℝ) / (n : ℝ)
  have hS_sub : ∀ m u, S_static m u ⊆ Finset.univ.erase r := by
    intro m u x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hadj := processGraph_constStarStrategy_le_starGraph r u hx
    rw [SimpleGraph.starGraph_adj] at hadj
    exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ x⟩
  have hS_le : ∀ m u, #(S_static m u) ≤ n - 1 := fun m u ↦ by
    have := Finset.card_le_card (hS_sub m u)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin] at this
  have hprob_sum : ∀ m : ℕ,
      (semiRandomMeasure n m).real
          {u : Fin m → Fin n | ¬ IsTriangleSaturated (processGraph (constStarStrategy m r) u)} =
        ∑ k ∈ Finset.range (n - 1), pS m k := by
    intro m
    have heq : {u : Fin m → Fin n |
        ¬ IsTriangleSaturated (processGraph (constStarStrategy m r) u)} =
        ⋃ k ∈ Finset.range (n - 1), {u : Fin m → Fin n | #(S_static m u) = k} := by
      ext u
      dsimp only [S_static]
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
        isTriangleSaturated_iff_card_neighborFinset_of_le_starGraph
          (processGraph_constStarStrategy_le_starGraph r u)]
      have hle := hS_le m u
      dsimp only [S_static] at hle
      exact ⟨fun hne ↦ ⟨#((processGraph (constStarStrategy m r) u).neighborFinset r),
          by omega, rfl⟩,
        fun ⟨k, hk, hkeq⟩ ↦ by omega⟩
    rw [heq, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦
          Set.disjoint_left.mpr fun u (ha : #(S_static m u) = a) (hb : #(S_static m u) = b) ↦
            hab (ha.symm.trans hb))
        (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  simp_rw [hprob_sum]
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp [hasSum_zero]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h00 : pS 0 0 = 1 := by
    have huniv : {u : Fin 0 → Fin n | #(S_static 0 u) = 0} = Set.univ := by
      ext u; simp [S_static]
    dsimp only [pS]
    rw [huniv]
    let _ := isProbabilityMeasure_semiRandomMeasure n 0
    exact probReal_univ
  have h0pos : ∀ k, 0 < k → pS 0 k = 0 := fun k hk ↦ by
    have hemp : {u : Fin 0 → Fin n | #(S_static 0 u) = k} = ∅ := by
      ext u; simp [S_static]; omega
    dsimp only [pS]; rw [hemp]; simp
  have hq : ∀ k < n - 1, 0 < qS k ∧ qS k ≤ 1 := fun k hk ↦ by
    refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) hnpos, (div_le_one hnpos).mpr ?_⟩
    exact_mod_cast (by omega : n - 1 - k ≤ n)
  have hrec0 : ∀ m, pS (m + 1) 0 = (1 - qS 0) * pS m 0 := fun m ↦ by
    dsimp only [pS]
    rw [real_eq_integral_ite, integral_semiRandomMeasure_split (Nat.le_succ m)]
    have hinner : ∀ u₁ : Fin m → Fin n,
        (∫ u₂, (if #(S_static (m + 1) (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))) = 0
            then (1 : ℝ) else 0) ∂(semiRandomMeasure n ((m + 1) - m))) =
          (1 - qS 0) * (if #(S_static m u₁) = 0 then (1 : ℝ) else 0) := by
      intro u₁
      have hsub_eq : (fun u₂ : Fin ((m + 1) - m) → Fin n ↦
          if #(S_static (m + 1) (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))) = 0
          then (1 : ℝ) else 0) =
          fun u₂ ↦ (fun x : Fin n ↦ if #(S_static m u₁) = 0 ∧ x = r then (1 : ℝ) else 0)
            (u₂ ⟨0, by omega⟩) := by
        ext u₂
        dsimp only [S_static]
        rw [card_neighborFinset_constStar_split r u₁ u₂]
        by_cases h0 : #((processGraph (constStarStrategy m r) u₁).neighborFinset r) = 0
        · have hS1_emp : (processGraph (constStarStrategy m r) u₁).neighborFinset r = ∅ :=
            Finset.card_eq_zero.mp h0
          by_cases hxr : u₂ ⟨0, by omega⟩ = r
          · rw [h0]
            simp only [hxr, ne_eq, not_true_eq_false, false_and, ↓reduceIte, and_true]
          · rw [h0]
            simp only [hxr, hS1_emp, Finset.notMem_empty, not_false_eq_true, ne_eq,
              and_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        · have hne0 : (if u₂ ⟨0, by omega⟩ ≠ r ∧
                u₂ ⟨0, by omega⟩ ∉ (processGraph (constStarStrategy m r) u₁).neighborFinset r
              then #((processGraph (constStarStrategy m r) u₁).neighborFinset r) + 1
              else #((processGraph (constStarStrategy m r) u₁).neighborFinset r)) ≠ 0 := by
            split_ifs <;> [exact Nat.succ_ne_zero _; exact h0]
          simp only [eq_false h0, eq_false hne0, false_and, ↓reduceIte]
      rw [hsub_eq, integral_semiRandomMeasure_sub_succ (by omega) ⟨0, by omega⟩
        (fun x : Fin n ↦ if #(S_static m u₁) = 0 ∧ x = r then (1 : ℝ) else 0)]
      by_cases h0 : #(S_static m u₁) = 0
      · have h1q : 1 - qS 0 = (1 : ℝ) / (n : ℝ) := by
          simp only [qS, Nat.sub_zero]
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
          rw [hcast]; field_simp [hnpos.ne']; ring
        simp [h0, h1q]
      · simp [h0]
    simp_rw [hinner, integral_const_mul, ← real_eq_integral_ite]
  have hrec : ∀ m k, 1 ≤ k → k < n - 1 →
      pS (m + 1) k = qS (k - 1) * pS m (k - 1) + (1 - qS k) * pS m k := fun m k hk1 hk ↦ by
    dsimp only [pS]
    rw [real_eq_integral_ite, integral_semiRandomMeasure_split (Nat.le_succ m)]
    have hinner : ∀ u₁ : Fin m → Fin n,
        (∫ u₂, (if #(S_static (m + 1) (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))) = k
            then (1 : ℝ) else 0) ∂(semiRandomMeasure n ((m + 1) - m))) =
          qS (k - 1) * (if #(S_static m u₁) = k - 1 then (1 : ℝ) else 0) +
            (1 - qS k) * (if #(S_static m u₁) = k then (1 : ℝ) else 0) := by
      intro u₁
      let A : Finset (Fin n) := (Finset.univ.erase r) \ S_static m u₁
      have hA_card : #A = n - 1 - #(S_static m u₁) := by
        rw [Finset.card_sdiff_of_subset (hS_sub m u₁), Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_fin]
      have hA_mem : ∀ x : Fin n, x ∈ A ↔ x ≠ r ∧ x ∉ S_static m u₁ := fun x ↦ by simp [A]
      have hsub_eq : (fun u₂ : Fin ((m + 1) - m) → Fin n ↦
          if #(S_static (m + 1) (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))) = k
          then (1 : ℝ) else 0) =
          fun u₂ ↦ (fun x : Fin n ↦
            if (#(S_static m u₁) = k - 1 ∧ x ∈ A) ∨ (#(S_static m u₁) = k ∧ x ∉ A)
            then (1 : ℝ) else 0) (u₂ ⟨0, by omega⟩) := by
        ext u₂
        have hx_mem : u₂ ⟨0, by omega⟩ ∈ A ↔
            u₂ ⟨0, by omega⟩ ≠ r ∧ u₂ ⟨0, by omega⟩ ∉ S_static m u₁ := hA_mem _
        dsimp only [S_static] at hx_mem ⊢
        rw [card_neighborFinset_constStar_split r u₁ u₂]
        by_cases hxA : u₂ ⟨0, by omega⟩ ∈ A
        · have hpair : u₂ ⟨0, by omega⟩ ≠ r ∧
              u₂ ⟨0, by omega⟩ ∉ (processGraph (constStarStrategy m r) u₁).neighborFinset r :=
            hx_mem.mp hxA
          simp only [eq_true hxA, eq_true hpair, ↓reduceIte, and_true, not_true_eq_false,
            and_false, or_false]
          by_cases h1 : #((processGraph (constStarStrategy m r) u₁).neighborFinset r) = k - 1
          · simp only [h1, Nat.sub_add_cancel hk1, ↓reduceIte]
          · have h2 : #((processGraph (constStarStrategy m r) u₁).neighborFinset r) + 1 ≠ k := by
              omega
            simp only [h1, h2, ↓reduceIte]
        · have hnpair : ¬ (u₂ ⟨0, by omega⟩ ≠ r ∧
              u₂ ⟨0, by omega⟩ ∉ (processGraph (constStarStrategy m r) u₁).neighborFinset r) :=
            fun h ↦ hxA (hx_mem.mpr h)
          simp only [eq_false hxA, eq_false hnpair, ↓reduceIte, not_false_eq_true, and_true,
            and_false, false_or]
      rw [hsub_eq, integral_semiRandomMeasure_sub_succ (by omega) ⟨0, by omega⟩
        (fun x : Fin n ↦
          if (#(S_static m u₁) = k - 1 ∧ x ∈ A) ∨ (#(S_static m u₁) = k ∧ x ∉ A)
          then (1 : ℝ) else 0)]
      by_cases hk_prev : #(S_static m u₁) = k - 1
      · have hkne : k - 1 ≠ k := by omega
        have hsum_fn : (∑ x : Fin n,
            if (#(S_static m u₁) = k - 1 ∧ x ∈ A) ∨ (#(S_static m u₁) = k ∧ x ∉ A)
            then (1 : ℝ) else 0) = (#A : ℝ) := by
          have hpt : ∀ x : Fin n,
              (if (#(S_static m u₁) = k - 1 ∧ x ∈ A) ∨ (#(S_static m u₁) = k ∧ x ∉ A)
              then (1 : ℝ) else 0) = if x ∈ A then (1 : ℝ) else 0 := fun x ↦ by
            simp [hk_prev, hkne]
          simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_fn, hA_card, hk_prev]; simp [qS, hkne]
      · by_cases hk_curr : #(S_static m u₁) = k
        · have hkne : k ≠ k - 1 := by omega
          have hAc_card : #(Finset.univ \ A) = n - (n - 1 - k) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin,
              hA_card, hk_curr]
          have hsum_fn : (∑ x : Fin n,
              if (#(S_static m u₁) = k - 1 ∧ x ∈ A) ∨ (#(S_static m u₁) = k ∧ x ∉ A)
              then (1 : ℝ) else 0) = ((n - (n - 1 - k) : ℕ) : ℝ) := by
            have hpt : ∀ x : Fin n,
                (if (#(S_static m u₁) = k - 1 ∧ x ∈ A) ∨ (#(S_static m u₁) = k ∧ x ∉ A)
                then (1 : ℝ) else 0) = if x ∈ Finset.univ \ A then (1 : ℝ) else 0 := fun x ↦ by
              simp [hk_curr, hkne]
            simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
              hAc_card]
          have h1q : 1 - qS k = ((n - (n - 1 - k) : ℕ) : ℝ) / (n : ℝ) := by
            simp only [qS]
            have hcast : ((n - (n - 1 - k) : ℕ) : ℝ) = (n : ℝ) - ((n - 1 - k : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            rw [hcast]; field_simp [hnpos.ne']
          rw [hsum_fn, ← h1q]; simp [hk_curr, hkne]
        · simp [hk_prev, hk_curr]
    simp_rw [hinner]
    let _ := isProbabilityMeasure_semiRandomMeasure n m
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_const_mul, integral_const_mul, ← real_eq_integral_ite, ← real_eq_integral_ite]
  obtain ⟨_, hsum_range, htsum_range⟩ :=
    tsum_markov_chain_eq pS qS (fun _ _ ↦ measureReal_nonneg) h00 h0pos hq hrec0 hrec
  have hsum_eq :
      ∑ k ∈ Finset.range (n - 1), (qS k)⁻¹ = ∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ) := by
    rw [← Finset.sum_range_reflect (fun k ↦ (qS k)⁻¹) (n - 1), Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have hidx : n - 1 - (n - 1 - 1 - j) = 1 + j := by omega
    simp only [qS, hidx, inv_div, Nat.cast_add, Nat.cast_one]
  rw [← hsum_eq]; exact htsum_range ▸ hsum_range.hasSum

private lemma sum_adaptive_rec {n : ℕ} [NeZero n] (r : Fin n) :
    HasSum (fun m : ℕ ↦ (semiRandomMeasure n m).real
        {u : Fin m → Fin n |
          ¬ IsTriangleSaturated (processGraph (adaptiveOnStarStrategy m r) u)})
      (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1)) := by
  classical
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
  let S_adapt : ∀ m : ℕ, (Fin m → Fin n) → Finset (Fin n) :=
    fun m u ↦ (processGraph (adaptiveOnStarStrategy m r) u).neighborFinset r
  let pA : ℕ → ℕ → ℝ := fun m k ↦ (semiRandomMeasure n m).real {u | #(S_adapt m u) = k}
  let qA : ℕ → ℝ := fun k ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)
  have hS_sub : ∀ m u, S_adapt m u ⊆ Finset.univ.erase r := by
    intro m u x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hadj := processGraph_adaptiveOnStarStrategy_le_starGraph r u hx
    rw [SimpleGraph.starGraph_adj] at hadj
    exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ x⟩
  have hS_le : ∀ m u, #(S_adapt m u) ≤ n - 1 := fun m u ↦ by
    have := Finset.card_le_card (hS_sub m u)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin] at this
  have hprob_sum : ∀ m : ℕ,
      (semiRandomMeasure n m).real
          {u : Fin m → Fin n |
            ¬ IsTriangleSaturated (processGraph (adaptiveOnStarStrategy m r) u)} =
        ∑ k ∈ Finset.range (n - 1), pA m k := by
    intro m
    have heq : {u : Fin m → Fin n |
        ¬ IsTriangleSaturated (processGraph (adaptiveOnStarStrategy m r) u)} =
        ⋃ k ∈ Finset.range (n - 1), {u : Fin m → Fin n | #(S_adapt m u) = k} := by
      ext u
      dsimp only [S_adapt]
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
        isTriangleSaturated_iff_card_neighborFinset_of_le_starGraph
          (processGraph_adaptiveOnStarStrategy_le_starGraph r u)]
      have hle := hS_le m u
      dsimp only [S_adapt] at hle
      exact ⟨fun hne ↦ ⟨#((processGraph (adaptiveOnStarStrategy m r) u).neighborFinset r),
          by omega, rfl⟩,
        fun ⟨k, hk, hkeq⟩ ↦ by omega⟩
    rw [heq, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦
          Set.disjoint_left.mpr fun u (ha : #(S_adapt m u) = a) (hb : #(S_adapt m u) = b) ↦
            hab (ha.symm.trans hb))
        (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  simp_rw [hprob_sum]
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp [hasSum_zero]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h00 : pA 0 0 = 1 := by
    have huniv : {u : Fin 0 → Fin n | #(S_adapt 0 u) = 0} = Set.univ := by ext u; simp [S_adapt]
    dsimp only [pA]; rw [huniv]
    let _ := isProbabilityMeasure_semiRandomMeasure n 0; exact probReal_univ
  have h0pos : ∀ k, 0 < k → pA 0 k = 0 := fun k hk ↦ by
    have hemp : {u : Fin 0 → Fin n | #(S_adapt 0 u) = k} = ∅ := by ext u; simp [S_adapt]; omega
    dsimp only [pA]; rw [hemp]; simp
  have hq : ∀ k < n - 1, 0 < qA k ∧ qA k ≤ 1 := fun k hk ↦ by
    refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) hnpos, (div_le_one hnpos).mpr ?_⟩
    exact_mod_cast (by omega : n - k ≤ n)
  have hrec0 : ∀ m, pA (m + 1) 0 = (1 - qA 0) * pA m 0 := fun m ↦ by
    have h1q0 : 1 - qA 0 = 0 := by simp [qA, hnpos.ne']
    rw [h1q0, zero_mul]
    have hemp : {u : Fin (m + 1) → Fin n | #(S_adapt (m + 1) u) = 0} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      obtain ⟨⟨u₁, u₂⟩, rfl⟩ := (splitTrajEquiv (Nat.le_succ m)).surjective u
      intro heq
      dsimp only [S_adapt] at heq
      rw [card_neighborFinset_adaptiveStar_split r u₁ u₂] at heq
      split_ifs at heq with hcond
      have hlt :
          #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) < n - 1 := by omega
      have hS1 : (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r = ∅ :=
        Finset.card_eq_zero.mp heq
      exact hcond ⟨hlt, .inr (by simp [hS1])⟩
    dsimp only [pA]; rw [hemp]; simp
  have hrec : ∀ m k, 1 ≤ k → k < n - 1 →
      pA (m + 1) k = qA (k - 1) * pA m (k - 1) + (1 - qA k) * pA m k := fun m k hk1 hk ↦ by
    dsimp only [pA]
    rw [real_eq_integral_ite, integral_semiRandomMeasure_split (Nat.le_succ m)]
    have hinner : ∀ u₁ : Fin m → Fin n,
        (∫ u₂, (if #(S_adapt (m + 1) (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))) = k
            then (1 : ℝ) else 0) ∂(semiRandomMeasure n ((m + 1) - m))) =
          qA (k - 1) * (if #(S_adapt m u₁) = k - 1 then (1 : ℝ) else 0) +
            (1 - qA k) * (if #(S_adapt m u₁) = k then (1 : ℝ) else 0) := by
      intro u₁
      let B : Finset (Fin n) := insert r ((Finset.univ.erase r) \ S_adapt m u₁)
      have hr_not : r ∉ (Finset.univ.erase r) \ S_adapt m u₁ := by simp
      have hB_card : #B = n - #(S_adapt m u₁) := by
        rw [Finset.card_insert_of_notMem hr_not, Finset.card_sdiff_of_subset (hS_sub m u₁),
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
        have hle := hS_le m u₁; omega
      have hB_mem : ∀ x : Fin n, x ∈ B ↔ x = r ∨ x ∉ S_adapt m u₁ := fun x ↦ by simp [B]; tauto
      have hsub_eq : (fun u₂ : Fin ((m + 1) - m) → Fin n ↦
          if #(S_adapt (m + 1) (splitTrajEquiv (Nat.le_succ m) (u₁, u₂))) = k
          then (1 : ℝ) else 0) =
          fun u₂ ↦ (fun x : Fin n ↦
            if (#(S_adapt m u₁) = k - 1 ∧ x ∈ B) ∨ (#(S_adapt m u₁) = k ∧ x ∉ B)
            then (1 : ℝ) else 0) (u₂ ⟨0, by omega⟩) := by
        ext u₂
        have hx_mem : u₂ ⟨0, by omega⟩ ∈ B ↔
            u₂ ⟨0, by omega⟩ = r ∨ u₂ ⟨0, by omega⟩ ∉ S_adapt m u₁ := hB_mem _
        dsimp only [S_adapt] at hx_mem ⊢
        rw [card_neighborFinset_adaptiveStar_split r u₁ u₂]
        by_cases hxB : u₂ ⟨0, by omega⟩ ∈ B
        · have hdisj : u₂ ⟨0, by omega⟩ = r ∨
              u₂ ⟨0, by omega⟩ ∉
                (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r :=
            hx_mem.mp hxB
          simp only [eq_true hxB, and_true, not_true_eq_false, and_false, or_false]
          by_cases hlt_n :
              #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) < n - 1
          · have hcond :
                #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) < n - 1 ∧
                  (u₂ ⟨0, by omega⟩ = r ∨
                    u₂ ⟨0, by omega⟩ ∉
                      (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) :=
              ⟨hlt_n, hdisj⟩
            simp only [eq_true hcond, ↓reduceIte]
            by_cases h1 : #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) = k - 1
            · simp only [h1, Nat.sub_add_cancel hk1, ↓reduceIte]
            · have h2 :
                  #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) + 1 ≠ k := by
                omega
              simp only [h1, h2, ↓reduceIte]
          · have hcond :
                ¬ (#((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) < n - 1 ∧
                  (u₂ ⟨0, by omega⟩ = r ∨
                    u₂ ⟨0, by omega⟩ ∉
                      (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r)) :=
              fun h ↦ hlt_n h.1
            have h1 :
                #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) ≠ k - 1 := by
              omega
            have h2 : #((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) ≠ k := by
              omega
            simp only [eq_false hcond, ↓reduceIte, h1, h2]
        · have hndisj : ¬ (u₂ ⟨0, by omega⟩ = r ∨
              u₂ ⟨0, by omega⟩ ∉
                (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) :=
            fun h ↦ hxB (hx_mem.mpr h)
          have hcond :
              ¬ (#((processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r) < n - 1 ∧
                (u₂ ⟨0, by omega⟩ = r ∨
                  u₂ ⟨0, by omega⟩ ∉
                    (processGraph (adaptiveOnStarStrategy m r) u₁).neighborFinset r)) :=
            fun h ↦ hndisj h.2
          simp only [eq_false hxB, eq_false hcond, ↓reduceIte, not_false_eq_true, and_true,
            and_false, false_or]
      rw [hsub_eq, integral_semiRandomMeasure_sub_succ (by omega) ⟨0, by omega⟩
        (fun x : Fin n ↦
          if (#(S_adapt m u₁) = k - 1 ∧ x ∈ B) ∨ (#(S_adapt m u₁) = k ∧ x ∉ B)
          then (1 : ℝ) else 0)]
      by_cases hk_prev : #(S_adapt m u₁) = k - 1
      · have hkne : k - 1 ≠ k := by omega
        have hsum_fn : (∑ x : Fin n,
            if (#(S_adapt m u₁) = k - 1 ∧ x ∈ B) ∨ (#(S_adapt m u₁) = k ∧ x ∉ B)
            then (1 : ℝ) else 0) = (#B : ℝ) := by
          have hpt : ∀ x : Fin n,
              (if (#(S_adapt m u₁) = k - 1 ∧ x ∈ B) ∨ (#(S_adapt m u₁) = k ∧ x ∉ B)
              then (1 : ℝ) else 0) = if x ∈ B then (1 : ℝ) else 0 := fun x ↦ by
            simp [hk_prev, hkne]
          simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_fn, hB_card, hk_prev]; simp [qA, hkne]
      · by_cases hk_curr : #(S_adapt m u₁) = k
        · have hkne : k ≠ k - 1 := by omega
          have hBc_card : #(Finset.univ \ B) = n - (n - k) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_fin,
              hB_card, hk_curr]
          have hsum_fn : (∑ x : Fin n,
              if (#(S_adapt m u₁) = k - 1 ∧ x ∈ B) ∨ (#(S_adapt m u₁) = k ∧ x ∉ B)
              then (1 : ℝ) else 0) = ((n - (n - k) : ℕ) : ℝ) := by
            have hpt : ∀ x : Fin n,
                (if (#(S_adapt m u₁) = k - 1 ∧ x ∈ B) ∨ (#(S_adapt m u₁) = k ∧ x ∉ B)
                then (1 : ℝ) else 0) = if x ∈ Finset.univ \ B then (1 : ℝ) else 0 := fun x ↦ by
              simp [hk_curr, hkne]
            simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
              hBc_card]
          have h1q : 1 - qA k = ((n - (n - k) : ℕ) : ℝ) / (n : ℝ) := by
            simp only [qA]
            have hcast : ((n - (n - k) : ℕ) : ℝ) = (n : ℝ) - ((n - k : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            rw [hcast]; field_simp [hnpos.ne']
          rw [hsum_fn, ← h1q]; simp [hk_curr, hkne]
        · simp [hk_prev, hk_curr]
    simp_rw [hinner]
    let _ := isProbabilityMeasure_semiRandomMeasure n m
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_const_mul, integral_const_mul, ← real_eq_integral_ite, ← real_eq_integral_ite]
  obtain ⟨_, hsum_range, htsum_range⟩ :=
    tsum_markov_chain_eq pA qA (fun _ _ ↦ measureReal_nonneg) h00 h0pos hq hrec0 hrec
  have hsum_eq :
      ∑ k ∈ Finset.range (n - 1), (qA k)⁻¹ = ∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun k ↦ (qA k)⁻¹) (n - 1), Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have hidx : n - (n - 1 - 1 - j) = 1 + j + 1 := by omega
    simp only [qA, hidx, inv_div, Nat.cast_add, Nat.cast_one]
  rw [← hsum_eq]
  exact htsum_range ▸ hsum_range.hasSum

/-- Almost sure finite termination and exact expected completion time of the static online star
strategy `constStarStrategy _ r` in Remark 2:
`∫ u, (staticStarStoppingTime r u).toNat ∂(infiniteSemiRandomMeasure n) = ∑ i ∈ Ico 1 n, n / i`. -/
theorem expect_staticStarStoppingTime {n : ℕ} [NeZero n] (r : Fin n) :
    (∀ᵐ u ∂(infiniteSemiRandomMeasure n), staticStarStoppingTime r u ≠ ⊤) ∧
      Integrable (fun u ↦ ((staticStarStoppingTime r u).toNat : ℝ))
        (infiniteSemiRandomMeasure n) ∧
      ∫ u, ((staticStarStoppingTime r u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) =
        ∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ) :=
  stoppingTime_expect_eq_tsum (staticStarStoppingTime r)
    (fun m ↦ {u | ¬ IsTriangleSaturated (processGraph (constStarStrategy m r) u)})
    (fun m u ↦ lt_staticStarStoppingTime_iff r u m) (sum_static_rec r)

/-- Almost sure finite termination and exact expected completion time of the adaptive online star
strategy `adaptiveOnStarStrategy _ r` in Remark 2:
`∫ u, (adaptiveStarStoppingTime r u).toNat ∂(infiniteSemiRandomMeasure n) =
∑ i ∈ Ico 1 n, n / (i + 1)`. -/
theorem expect_adaptiveStarStoppingTime {n : ℕ} [NeZero n] (r : Fin n) :
    (∀ᵐ u ∂(infiniteSemiRandomMeasure n), adaptiveStarStoppingTime r u ≠ ⊤) ∧
      Integrable (fun u ↦ ((adaptiveStarStoppingTime r u).toNat : ℝ))
        (infiniteSemiRandomMeasure n) ∧
      ∫ u, ((adaptiveStarStoppingTime r u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) =
        ∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1) :=
  stoppingTime_expect_eq_tsum (adaptiveStarStoppingTime r)
    (fun m ↦ {u | ¬ IsTriangleSaturated (processGraph (adaptiveOnStarStrategy m r) u)})
    (fun m u ↦ lt_adaptiveStarStoppingTime_iff r u m) (sum_adaptive_rec r)

/-- Exact harmonic-number expression for the static star expected completion time (`1 ≤ n`). -/
theorem expect_staticStarStoppingTime_eq_mul_harmonic_sub {n : ℕ} [NeZero n] (r : Fin n) :
    ∫ u, ((staticStarStoppingTime r u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) =
      (n : ℝ) * (harmonic n : ℝ) - 1 := by
  rw [(expect_staticStarStoppingTime r).2.2]
  exact sum_div_Ico_eq_mul_harmonic_sub (Nat.succ_le_of_lt (NeZero.pos n))

/-- Exact harmonic-number expression for the adaptive star expected completion time (`1 ≤ n`). -/
theorem expect_adaptiveStarStoppingTime_eq_mul_harmonic_sub {n : ℕ} [NeZero n] (r : Fin n) :
    ∫ u, ((adaptiveStarStoppingTime r u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) =
      (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) := by
  rw [(expect_adaptiveStarStoppingTime r).2.2]
  exact sum_div_add_one_Ico_eq_mul_harmonic_sub (Nat.succ_le_of_lt (NeZero.pos n))

/-- Euler–Mascheroni asymptotic expansion for the expected completion time of the static online
star strategy (Remark 2, `n log n + γ n + O(1)`). -/
theorem isBigO_expect_staticStarStoppingTime_sub
    (r : ∀ n : ℕ, [NeZero n] → Fin n) :
    (fun n : ℕ ↦
      (if hn : 0 < n then
        let _ : NeZero n := ⟨hn.ne'⟩
        ∫ u, ((staticStarStoppingTime (r n) u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n)
      else 0) - ((n : ℝ) * Real.log (n : ℝ) + Real.eulerMascheroniConstant * (n : ℝ)))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine isBigO_static_star_expect_sub.congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 < n := hn
  let _ : NeZero n := ⟨hpos.ne'⟩
  simp only [hpos, ↓reduceDIte]
  rw [(expect_staticStarStoppingTime (r n)).2.2]

/-- Euler–Mascheroni asymptotic expansion for the expected completion time of the adaptive online
star strategy (Remark 2, `n log n - (1 - γ) n + O(1)`). -/
theorem isBigO_expect_adaptiveStarStoppingTime_sub
    (r : ∀ n : ℕ, [NeZero n] → Fin n) :
    (fun n : ℕ ↦
      (if hn : 0 < n then
        let _ : NeZero n := ⟨hn.ne'⟩
        ∫ u, ((adaptiveStarStoppingTime (r n) u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n)
      else 0) -
        ((n : ℝ) * Real.log (n : ℝ) - (1 - Real.eulerMascheroniConstant) * (n : ℝ)))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine isBigO_adaptive_star_expect_sub.congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 < n := hn
  let _ : NeZero n := ⟨hpos.ne'⟩
  simp only [hpos, ↓reduceDIte]
  rw [(expect_adaptiveStarStoppingTime (r n)).2.2]

/-- Linear improvement of the adaptive star strategy over the static star strategy in Remark 2:
their expected completion times differ by exactly `n - 1`. -/
theorem expect_staticStarStoppingTime_sub_adaptive {n : ℕ} [NeZero n] (r : Fin n) :
    ∫ u, ((staticStarStoppingTime r u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) -
      ∫ u, ((adaptiveStarStoppingTime r u).toNat : ℝ) ∂(infiniteSemiRandomMeasure n) =
      (n : ℝ) - 1 := by
  rw [expect_staticStarStoppingTime_eq_mul_harmonic_sub r,
    expect_adaptiveStarStoppingTime_eq_mul_harmonic_sub r]
  ring

end OnlineStarRemark

end Papers.arxiv_2608_14687
