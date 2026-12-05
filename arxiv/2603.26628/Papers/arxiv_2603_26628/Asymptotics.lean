module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Gidlund, "USAM: A Unified Safety-Age
   metric for Timeliness in Heterogeneous IoT Systems", arXiv:2603.26628 (v1),
   https://arxiv.org/abs/2603.26628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26628.GatewayQueue

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Ultra-Sparse AoS Asymptotics and Infrastructure-Dominated Timeliness

Formalizes the Age of Synchronization $(1 + o(1))$ asymptotics and the Infrastructure-Dominated
Timeliness theorem of Section IV of `arXiv:2603.26628v1` on the multi-class intermittent-gateway
$M/G/1$ queueing system:

1. **Ultra-sparse AoS and freshness asymptotics**: divergence of leading AoS, vanishing of
   $F_0(\rho)$, and $(1 + o(1))$ ratio limits
   $\mathbb{E}[\mathrm{AoS}(\rho)] / \mathrm{AoS}_0(\rho) \to 1$
   (`tendsto_expectedAoS_div_asympExpectedAoS`) and $F(\rho) / F_0(\rho) \to 1$
   (`tendsto_freshnessFactor_div_asympFreshness`).
2. **Reliability component convergence**: $R(\rho) \to \Gamma_{\min} = \min_k \Gamma_k$
   (`tendsto_gatewayReliabilityComp_inf_gamma`) under deterministic slack
   $D_k > V_{\max}(1 - \delta) + C_k$.
3. **Infrastructure-dominated timeliness**: asymptotic ratio $\Psi(\rho) / \Psi_0(\rho) \to 1$
   (`tendsto_systemUsam_div_asympUsam` and linear-traffic corollary
   `tendsto_systemUsam_div_asympUsam_linear`), difference $\Psi(\rho) - \Psi_0(\rho) \to 0$
   (`tendsto_systemUsam_sub_asympUsam`), and $w_1 = 0$ limit
   (`tendsto_systemUsam_of_weight_one_zero`).

## Main declarations

- `Papers.arxiv_2603_26628.tendsto_asympExpectedAoS_atTop`,
  `Papers.arxiv_2603_26628.tendsto_asympFreshness_zero`,
  `Papers.arxiv_2603_26628.tendsto_expectedAoS_div_asympExpectedAoS`,
  `Papers.arxiv_2603_26628.tendsto_freshnessFactor_div_asympFreshness`.
- `Papers.arxiv_2603_26628.tendsto_gatewayReliabilityComp_inf_gamma`,
  `Papers.arxiv_2603_26628.tendsto_systemUsam_div_asympUsam`,
  `Papers.arxiv_2603_26628.tendsto_systemUsam_div_asympUsam_linear`,
  `Papers.arxiv_2603_26628.tendsto_systemUsam_sub_asympUsam`,
  `Papers.arxiv_2603_26628.tendsto_systemUsam_of_weight_one_zero`.

## Source correspondence

- Section IV (Equations (23)–(25) and Infrastructure-Dominated Timeliness theorem) of
  `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace Papers.arxiv_2603_26628

/-! ### 1. Ultra-Sparse AoS and Normalized Freshness Asymptotics -/

section AoSAsymptotics

private lemma tendsto_inv_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ 1 / (ρ * c)) (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro b
  set B : ℝ := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hδ : 0 < 1 / (B * c) := by positivity
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds hδ)] with ρ hρ
  have hmul : ρ * (B * c) < 1 := (lt_div_iff₀ (mul_pos hB hc)).mp hρ.2
  have hle : B ≤ 1 / (ρ * c) := by
    rw [le_div_iff₀ (mul_pos hρ.1 hc)]
    linarith
  exact (le_max_left b 1).trans hle

private lemma tendsto_finset_sup'_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ρ ↦ s.sup' hs fun i ↦ f i ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, |f i ρ| < ε := by
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ h ↦ by simp at h
    | insert a s ha ih =>
      have ha' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), |f a ρ| < ε := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp
          (hf a (Finset.mem_insert_self a s)) ε hε
      have hs' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, |f i ρ| < ε :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      filter_upwards [ha', hs'] with ρ h1 h2 i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact h1
      · exact h2 i his
  filter_upwards [hall] with ρ hρ
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs fun i ↦ f i ρ
  rw [Real.dist_eq, sub_zero, heq]
  exact hρ i₀ hi₀

private lemma tendsto_finset_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (l : ι → ℝ) (hf : ∀ k : ι, Tendsto (f k) (𝓝[>] (0 : ℝ)) (𝓝 (l k))) :
    Tendsto (fun ρ ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ f k ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Finset.univ.inf' Finset.univ_nonempty l)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k : ι, |f k ρ - l k| < ε :=
    Filter.eventually_all.mpr fun k ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hf k) ε hε
  filter_upwards [hall] with ρ hρ
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty l
    have h1 : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k ρ) ≤ f k₀ ρ :=
      Finset.inf'_le (fun k ↦ f k ρ) (Finset.mem_univ k₀)
    have h2 : f k₀ ρ - l k₀ < ε := (abs_lt.mp (hρ k₀)).2
    linarith
  · have hsub : Finset.univ.inf' Finset.univ_nonempty l - ε <
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k ρ) := by
      rw [Finset.lt_inf'_iff Finset.univ_nonempty]
      intro k _
      have h1 : Finset.univ.inf' Finset.univ_nonempty l ≤ l k :=
        Finset.inf'_le l (Finset.mem_univ k)
      have h2 : -ε < f k ρ - l k := (abs_lt.mp (hρ k)).1
      linarith
    linarith

private lemma asympExpectedAoS_pos {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty)
    {lamS : ℝ} (hlamS : 0 < lamS) {mix : ι → ℝ} (hmix : ∀ k ∈ Km, 0 < mix k)
    {μ δ ρ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hρ : 0 < ρ) :
    0 < asympExpectedAoS Km hKm lamS mix μ δ ρ := by
  obtain ⟨k₀, hk₀⟩ := id hKm
  rw [asympExpectedAoS_def]
  have hk_pos : 0 < 1 / linearArrivalRate lamS mix k₀ ρ + 1 / effServiceRate μ δ := by
    rw [linearArrivalRate_def, effServiceRate_def]
    have h1 : 0 < 1 / (ρ * lamS * mix k₀) :=
      one_div_pos.mpr (mul_pos (mul_pos hρ hlamS) (hmix k₀ hk₀))
    have h2 : 0 < 1 / (μ * δ) := one_div_pos.mpr (mul_pos hμ hδ)
    linarith
  exact hk_pos.trans_le (Finset.le_sup'
    (fun k ↦ 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ) hk₀)

/-- Leading-order AoS diverges to `atTop` as $\rho \to 0^+$ when $\mathcal{K}_M \neq \emptyset$,
$\lambda_s > 0$, $\pi_k > 0$ ($k \in \mathcal{K}_M$), $\mu > 0$, and $\delta > 0$. -/
theorem tendsto_asympExpectedAoS_atTop {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty)
    {lamS : ℝ} (hlamS : 0 < lamS) {mix : ι → ℝ} (hmix : ∀ k ∈ Km, 0 < mix k)
    {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    Tendsto (asympExpectedAoS Km hKm lamS mix μ δ) (𝓝[>] (0 : ℝ)) atTop := by
  have _ := effServiceRate_pos hμ hδ
  obtain ⟨k₀, hk₀⟩ := id hKm
  have hdiv : Tendsto (fun ρ : ℝ ↦ 1 / (ρ * (lamS * mix k₀))) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_mul_atTop (mul_pos hlamS (hmix k₀ hk₀))
  have hadd : Tendsto (fun ρ : ℝ ↦ 1 / (ρ * (lamS * mix k₀)) + 1 / effServiceRate μ δ)
      (𝓝[>] (0 : ℝ)) atTop :=
    hdiv.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun ρ ↦ ?_) hadd
  rw [asympExpectedAoS_def]
  have hle := Finset.le_sup'
    (fun k ↦ 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ) hk₀
  rw [linearArrivalRate_def] at hle
  simpa only [mul_assoc] using hle

/-- Leading-order freshness $F_0(\rho)$ converges to $0$ as $\rho \to 0^+$ whenever
$\mathcal{K}_M \neq \emptyset$, $\Delta_{\mathrm{tar}} > 0$, $\lambda_s > 0$, $\pi_k > 0$
($k \in \mathcal{K}_M$), $\mu > 0$, and $\delta > 0$. -/
theorem tendsto_asympFreshness_zero {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty)
    {Δtar lamS : ℝ} (hΔ : 0 < Δtar) (hlamS : 0 < lamS) {mix : ι → ℝ}
    (hmix : ∀ k ∈ Km, 0 < mix k) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    Tendsto (asympFreshness Km hKm Δtar lamS mix μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htop := tendsto_asympExpectedAoS_atTop Km hKm hlamS hmix hμ hδ
  have hdiv0 : Tendsto (fun ρ ↦ Δtar / asympExpectedAoS Km hKm lamS mix μ δ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  refine hdiv0.congr' ?_
  filter_upwards [htop.eventually_ge_atTop Δtar] with ρ hge
  have h1 : 0 < asympExpectedAoS Km hKm lamS mix μ δ ρ := hΔ.trans_le hge
  rw [asympFreshness_def, freshnessFactor_def, min_eq_right ((div_le_one h1).mpr hge)]

private lemma expectedAoS_congr_mon {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty)
    {lam₁ lam₂ : ι → ℝ → ℝ} {ρ : ℝ} (hMon : ∀ k ∈ Km, lam₁ k ρ = lam₂ k ρ)
    (ewq : ι → ℝ → ℝ) (μ δ : ℝ) :
    expectedAoS Km hKm lam₁ ewq μ δ ρ = expectedAoS Km hKm lam₂ ewq μ δ ρ := by
  rw [expectedAoS_def, expectedAoS_def]
  refine Finset.sup'_congr hKm rfl fun k hk ↦ ?_
  rw [hMon k hk]

private lemma gatewayExpectedQueueDelay_nonneg {ι : Type*} [Fintype ι] (Vmax δ : ℝ)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) (lam : ι → ℝ → ℝ) (k : ι) (ρ : ℝ) :
    0 ≤ gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ := by
  rw [gatewayExpectedQueueDelay_def]
  exact integral_nonneg fun ω ↦ by rw [gatewayQueueDelay_def]; exact le_max_left 0 _

/-- **Ultra-sparse Age of Synchronization $(1 + o(1))$ asymptotic**: on the multi-class
intermittent-gateway $M/G/1$ system with $\varrho(\rho) \to 0$ and monitoring arrival rates
$\lambda_k(\rho) = \rho \lambda_s \pi_k$ ($k \in \mathcal{K}_M$),
$\mathbb{E}[\mathrm{AoS}(\rho)] / \mathrm{AoS}_0(\rho) \to 1$ as $\rho \to 0^+$. -/
theorem tendsto_expectedAoS_div_asympExpectedAoS {ι : Type*} [Fintype ι]
    (Km : Finset ι) (hKm : Km.Nonempty) {Vmax μ δ lamS : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ)
    (hδ : 0 < δ) (hlamS : 0 < lamS) {mix : ι → ℝ} (hmix : ∀ k ∈ Km, 0 < mix k)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)] {C : ι → ℝ}
    (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) {lam : ι → ℝ → ℝ}
    (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hMon : ∀ k ∈ Km, ∀ ρ, lam k ρ = linearArrivalRate lamS mix k ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto
      (fun ρ ↦
        expectedAoS Km hKm lam (gatewayExpectedQueueDelay Vmax δ prio μS lam) μ δ ρ /
          asympExpectedAoS Km hKm lamS mix μ δ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let ewq := gatewayExpectedQueueDelay Vmax δ prio μS lam
  have htop := tendsto_asympExpectedAoS_atTop Km hKm hlamS hmix hμ hδ
  have hsup_ewq : Tendsto (fun ρ ↦ Km.sup' hKm fun k ↦ ewq k ρ / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_finset_sup'_zero Km hKm (fun k ρ ↦ ewq k ρ / 2) fun k _ ↦ by
      have hk0 := tendsto_gatewayExpectedQueueDelay_zero hV hμ hδ prio μS hS hlam hUtil k
      simpa using hk0.div_const (2 : ℝ)
  have hhi : Tendsto (fun ρ ↦ 1 + (Km.sup' hKm fun k ↦ ewq k ρ / 2) /
      asympExpectedAoS Km hKm lamS mix μ δ ρ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hmul : Tendsto (fun ρ ↦ (Km.sup' hKm fun k ↦ ewq k ρ / 2) *
        (asympExpectedAoS Km hKm lamS mix μ δ ρ)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (0 * 0)) :=
      hsup_ewq.mul (tendsto_inv_atTop_zero.comp htop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρpos
    have hasym_pos := asympExpectedAoS_pos Km hKm hlamS hmix hμ hδ hρpos
    rw [expectedAoS_congr_mon Km hKm (fun k hk ↦ hMon k hk ρ)]
    have hle : asympExpectedAoS Km hKm lamS mix μ δ ρ ≤
        expectedAoS Km hKm (linearArrivalRate lamS mix) ewq μ δ ρ := by
      rw [asympExpectedAoS_def, expectedAoS_def]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hnn : 0 ≤ ewq k ρ := gatewayExpectedQueueDelay_nonneg Vmax δ prio μS lam k ρ
      have hterm : 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ ≤
          1 / linearArrivalRate lamS mix k ρ + ewq k ρ / 2 + 1 / effServiceRate μ δ := by
        linarith
      exact hterm.trans (Finset.le_sup'
        (fun j ↦ 1 / linearArrivalRate lamS mix j ρ + ewq j ρ / 2 + 1 / effServiceRate μ δ) hk)
    exact (one_le_div hasym_pos).mpr hle
  · filter_upwards [self_mem_nhdsWithin] with ρ hρpos
    have hasym_pos := asympExpectedAoS_pos Km hKm hlamS hmix hμ hδ hρpos
    rw [expectedAoS_congr_mon Km hKm (fun k hk ↦ hMon k hk ρ)]
    have hle : expectedAoS Km hKm (linearArrivalRate lamS mix) ewq μ δ ρ ≤
        asympExpectedAoS Km hKm lamS mix μ δ ρ + Km.sup' hKm fun k ↦ ewq k ρ / 2 := by
      rw [expectedAoS_def]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have h1 : 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ ≤
          asympExpectedAoS Km hKm lamS mix μ δ ρ := by
        rw [asympExpectedAoS_def]
        exact Finset.le_sup'
          (fun j ↦ 1 / linearArrivalRate lamS mix j ρ + 1 / effServiceRate μ δ) hk
      have h2 : ewq k ρ / 2 ≤ Km.sup' hKm fun j ↦ ewq j ρ / 2 :=
        Finset.le_sup' (fun j ↦ ewq j ρ / 2) hk
      linarith
    calc expectedAoS Km hKm (linearArrivalRate lamS mix) ewq μ δ ρ /
          asympExpectedAoS Km hKm lamS mix μ δ ρ
        ≤ (asympExpectedAoS Km hKm lamS mix μ δ ρ + Km.sup' hKm fun k ↦ ewq k ρ / 2) /
            asympExpectedAoS Km hKm lamS mix μ δ ρ :=
          div_le_div_of_nonneg_right hle hasym_pos.le
      _ = 1 + (Km.sup' hKm fun k ↦ ewq k ρ / 2) /
            asympExpectedAoS Km hKm lamS mix μ δ ρ := by
          rw [add_div, div_self hasym_pos.ne']

/-- **Normalized freshness $(1 + o(1))$ asymptotic**: $F(\rho) / F_0(\rho) \to 1$ as
$\rho \to 0^+$. -/
theorem tendsto_freshnessFactor_div_asympFreshness {ι : Type*} [Fintype ι]
    (Km : Finset ι) (hKm : Km.Nonempty) {Δtar Vmax μ δ lamS : ℝ} (hΔ : 0 < Δtar)
    (hV : 0 < Vmax) (hμ : 0 < μ) (hδ : 0 < δ) (hlamS : 0 < lamS) {mix : ι → ℝ}
    (hmix : ∀ k ∈ Km, 0 < mix k) (prio : ι → ℕ) (μS : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μS j)] {C : ι → ℝ}
    (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) {lam : ι → ℝ → ℝ}
    (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hMon : ∀ k ∈ Km, ∀ ρ, lam k ρ = linearArrivalRate lamS mix k ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto
      (fun ρ ↦
        freshnessFactor Δtar
          (expectedAoS Km hKm lam (gatewayExpectedQueueDelay Vmax δ prio μS lam) μ δ ρ) /
          asympFreshness Km hKm Δtar lamS mix μ δ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let ewq := gatewayExpectedQueueDelay Vmax δ prio μS lam
  have hratio := tendsto_expectedAoS_div_asympExpectedAoS Km hKm hV hμ hδ hlamS hmix prio μS hS
    hlam hMon hUtil
  have hinv : Tendsto
      (fun ρ ↦ asympExpectedAoS Km hKm lamS mix μ δ ρ / expectedAoS Km hKm lam ewq μ δ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [inv_div] using hratio.inv₀ one_ne_zero
  have htop_asym := tendsto_asympExpectedAoS_atTop Km hKm hlamS hmix hμ hδ
  have htop_exp : Tendsto (fun ρ ↦ expectedAoS Km hKm lam ewq μ δ ρ) (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop_mono (fun ρ ↦ ?_) htop_asym
    rw [expectedAoS_congr_mon Km hKm (fun k hk ↦ hMon k hk ρ), asympExpectedAoS_def,
      expectedAoS_def]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hnn : 0 ≤ ewq k ρ := gatewayExpectedQueueDelay_nonneg Vmax δ prio μS lam k ρ
    have hterm : 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ ≤
        1 / linearArrivalRate lamS mix k ρ + ewq k ρ / 2 + 1 / effServiceRate μ δ := by linarith
    exact hterm.trans (Finset.le_sup'
      (fun j ↦ 1 / linearArrivalRate lamS mix j ρ + ewq j ρ / 2 + 1 / effServiceRate μ δ) hk)
  refine hinv.congr' ?_
  filter_upwards [htop_asym.eventually_ge_atTop Δtar, htop_exp.eventually_ge_atTop Δtar]
    with ρ ha1 he1
  have ha0 : 0 < asympExpectedAoS Km hKm lamS mix μ δ ρ := hΔ.trans_le ha1
  have he0 : 0 < expectedAoS Km hKm lam ewq μ δ ρ := hΔ.trans_le he1
  rw [asympFreshness_def, freshnessFactor_def, freshnessFactor_def,
    min_eq_right ((div_le_one he0).mpr he1), min_eq_right ((div_le_one ha0).mpr ha1)]
  field_simp [hΔ.ne', ha0.ne', he0.ne']

end AoSAsymptotics

/-! ### 2. Reliability Limit and Infrastructure-Dominated Timeliness -/

section InfrastructureDominatedTimeliness

/-- Under deterministic slack $D_k > V_{\max}(1 - \delta) + C_k$ across all classes and
$\varrho(\rho) \to 0$, $R(\rho) \to \Gamma_{\min} = \min_k \Gamma_k$ as $\rho \to 0^+$. -/
theorem tendsto_gatewayReliabilityComp_inf_gamma {ι : Type*} [Fintype ι] [Nonempty ι]
    {Vmax μ δ : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D Γ : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    {lam : ι → ℝ → ℝ} (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hD : ∀ k, Vmax * (1 - δ) + C k < D k) :
    Tendsto
      (fun ρ ↦ reliabilityComp (gatewayMeasure Vmax δ prio μS lam ρ)
        (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
          (gatewayServiceTime C k)) D Γ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Finset.univ.inf' Finset.univ_nonempty Γ)) := by
  simp_rw [reliabilityComp_def]
  exact tendsto_finset_inf' _ Γ fun k ↦
    tendsto_gatewaySpdp_gamma hV hμ hδ₀ hδ₁ prio μS hS hC hlam hUtil k (hD k)

/-- **Infrastructure-dominated timeliness (asymptotic ratio)**: on the heterogeneous IoT gateway
system with $\varrho(\rho) \to 0$ as $\rho \to 0^+$, bounded service laws $\mu_{S,k}([0, C_k]) = 1$,
deterministic slack $D_k > V_{\max}(1 - \delta) + C_k$, and $\Gamma_k > 0$, the USAM ratio
satisfies $\Psi(\rho) / \Psi_0(\rho) \to 1$ as $\rho \to 0^+$. -/
theorem tendsto_systemUsam_div_asympUsam {ι : Type*} [Fintype ι] [Nonempty ι]
    (Km : Finset ι) (hKm : Km.Nonempty) {Δtar Vmax μ δ lamS : ℝ}
    (hΔ : 0 < Δtar) (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlamS : 0 < lamS) {mix : ι → ℝ} (hmix : ∀ k ∈ Km, 0 < mix k)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D Γ : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    {lam : ι → ℝ → ℝ} (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hMon : ∀ k ∈ Km, ∀ ρ, lam k ρ = linearArrivalRate lamS mix k ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hD : ∀ k, Vmax * (1 - δ) + C k < D k) (hΓ : ∀ k, 0 < Γ k) (sfrtStar w₁ w₂ w₃ : ℝ) :
    Tendsto
      (fun ρ ↦
        systemUsam Δtar
          (expectedAoS Km hKm lam (gatewayExpectedQueueDelay Vmax δ prio μS lam) μ δ ρ)
          (gatewayMeasure Vmax δ prio μS lam ρ)
          (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
            (gatewayServiceTime C k)) D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ /
        asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let ewq := gatewayExpectedQueueDelay Vmax δ prio μS lam
  let T : ι → GatewaySpace ι → ℝ := fun k ↦
    responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k) (gatewayServiceTime C k)
  have hF_ratio := tendsto_freshnessFactor_div_asympFreshness Km hKm hΔ hV hμ hδ₀ hlamS hmix
    prio μS hS hlam hMon hUtil
  have hFw1 : Tendsto
      (fun ρ ↦ (freshnessFactor Δtar (expectedAoS Km hKm lam ewq μ δ ρ) /
        asympFreshness Km hKm Δtar lamS mix μ δ ρ) ^ w₁)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hF_ratio.rpow_const (.inl one_ne_zero)
  have hR_lim := tendsto_gatewayReliabilityComp_inf_gamma (Γ := Γ) hV hμ hδ₀ hδ₁ prio μS hS hC
    hlam hUtil hD
  set Γmin : ℝ := Finset.univ.inf' Finset.univ_nonempty Γ
  have hΓmin : 0 < Γmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hΓ k
  have hRw2 : Tendsto
      (fun ρ ↦ (reliabilityComp (gatewayMeasure Vmax δ prio μS lam ρ) T D Γ / Γmin) ^ w₂)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hdiv := hR_lim.div_const Γmin
    rw [div_self hΓmin.ne'] at hdiv
    simpa using hdiv.rpow_const (.inl one_ne_zero)
  have hprod := hFw1.mul hRw2
  rw [one_mul] at hprod
  have htop_asym := tendsto_asympExpectedAoS_atTop Km hKm hlamS hmix hμ hδ₀
  have hR_pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      0 < reliabilityComp (gatewayMeasure Vmax δ prio μS lam ρ) T D Γ :=
    hR_lim.eventually (eventually_gt_nhds hΓmin)
  refine hprod.congr' ?_
  filter_upwards [htop_asym.eventually_gt_atTop 0, hR_pos] with ρ ha0 hRp
  have he0 : 0 < expectedAoS Km hKm lam ewq μ δ ρ := by
    refine ha0.trans_le ?_
    rw [expectedAoS_congr_mon Km hKm (fun k hk ↦ hMon k hk ρ), asympExpectedAoS_def,
      expectedAoS_def]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hnn : 0 ≤ ewq k ρ := gatewayExpectedQueueDelay_nonneg Vmax δ prio μS lam k ρ
    have hterm : 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ ≤
        1 / linearArrivalRate lamS mix k ρ + ewq k ρ / 2 + 1 / effServiceRate μ δ := by linarith
    exact hterm.trans (Finset.le_sup'
      (fun j ↦ 1 / linearArrivalRate lamS mix j ρ + ewq j ρ / 2 + 1 / effServiceRate μ δ) hk)
  have hF0_pos : 0 < asympFreshness Km hKm Δtar lamS mix μ δ ρ := by
    rw [asympFreshness_def]; exact freshnessFactor_pos hΔ ha0
  have hF_pos : 0 < freshnessFactor Δtar (expectedAoS Km hKm lam ewq μ δ ρ) :=
    freshnessFactor_pos hΔ he0
  have hS_pos : 0 < safetyComp Vmax δ prio C sfrtStar := safetyComp_pos Vmax δ prio C sfrtStar
  have hΓmin_pow : Γmin ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hΓmin w₂).ne'
  dsimp only [ewq, T]
  rw [systemUsam_def, asympUsam_def, usam_def, usam_def,
    show Finset.univ.inf' Finset.univ_nonempty Γ = Γmin from rfl,
    Real.div_rpow hF_pos.le hF0_pos.le, Real.div_rpow hRp.le hΓmin.le]
  field_simp [hF0_pos.ne', hΓmin.ne', hΓmin_pow, hS_pos.ne']
  rfl

/-- Linear-traffic-mix specialization of `tendsto_systemUsam_div_asympUsam` when
$\lambda_k(\rho) = \rho \lambda_s \pi_k$ across all classes with $\sum_k \pi_k = 1$. -/
theorem tendsto_systemUsam_div_asympUsam_linear {ι : Type*} [Fintype ι] [Nonempty ι]
    (Km : Finset ι) (hKm : Km.Nonempty) {Δtar Vmax μ δ lamS : ℝ}
    (hΔ : 0 < Δtar) (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlamS : 0 < lamS) {mix : ι → ℝ} (hmix_nn : ∀ i, 0 ≤ mix i)
    (hmix_sum : ∑ i : ι, mix i = 1) (hmix_pos : ∀ k ∈ Km, 0 < mix k)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D Γ : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    (hD : ∀ k, Vmax * (1 - δ) + C k < D k) (hΓ : ∀ k, 0 < Γ k) (sfrtStar w₁ w₂ w₃ : ℝ) :
    let lam := linearArrivalRate lamS mix
    Tendsto
      (fun ρ ↦
        systemUsam Δtar
          (expectedAoS Km hKm lam (gatewayExpectedQueueDelay Vmax δ prio μS lam) μ δ ρ)
          (gatewayMeasure Vmax δ prio μS lam ρ)
          (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
            (gatewayServiceTime C k)) D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ /
        asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  intro lam
  have hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ i
    dsimp only [lam]
    rw [linearArrivalRate_def]
    exact mul_nonneg (mul_nonneg hρ.le hlamS.le) (hmix_nn i)
  exact tendsto_systemUsam_div_asympUsam Km hKm hΔ hV hμ hδ₀ hδ₁ hlamS hmix_pos prio μS hS
    hC hlam (fun _ _ _ ↦ rfl) (tendsto_utilization_linearArrivalRate_zero lamS mix hmix_sum hμ hδ₀)
    hD hΓ sfrtStar w₁ w₂ w₃

/-- **Infrastructure-dominated timeliness (difference form)**: under deterministic slack
$D_k > V_{\max}(1 - \delta) + C_k$, $\varrho(\rho) \to 0$, and $w_1, w_2 \ge 0$,
$\Psi(\rho) - \Psi_0(\rho) \to 0$ as $\rho \to 0^+$. -/
theorem tendsto_systemUsam_sub_asympUsam {ι : Type*} [Fintype ι] [Nonempty ι]
    (Km : Finset ι) (hKm : Km.Nonempty) {Δtar Vmax μ δ lamS : ℝ}
    (hΔ : 0 < Δtar) (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlamS : 0 < lamS) {mix : ι → ℝ} (hmix : ∀ k ∈ Km, 0 < mix k)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D Γ : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    {lam : ι → ℝ → ℝ} (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hMon : ∀ k ∈ Km, ∀ ρ, lam k ρ = linearArrivalRate lamS mix k ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hD : ∀ k, Vmax * (1 - δ) + C k < D k) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (sfrtStar w₃ : ℝ) :
    Tendsto
      (fun ρ ↦
        systemUsam Δtar
          (expectedAoS Km hKm lam (gatewayExpectedQueueDelay Vmax δ prio μS lam) μ δ ρ)
          (gatewayMeasure Vmax δ prio μS lam ρ)
          (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
            (gatewayServiceTime C k)) D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ -
        asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ewq := gatewayExpectedQueueDelay Vmax δ prio μS lam
  let T : ι → GatewaySpace ι → ℝ := fun k ↦
    responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k) (gatewayServiceTime C k)
  have hR_lim := tendsto_gatewayReliabilityComp_inf_gamma (Γ := Γ) hV hμ hδ₀ hδ₁ prio μS hS hC
    hlam hUtil hD
  set Γmin : ℝ := Finset.univ.inf' Finset.univ_nonempty Γ
  have hRw2 := hR_lim.rpow_const (.inr hw₂)
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
  · have hlim_main : Tendsto
        (fun ρ ↦ systemUsam Δtar (expectedAoS Km hKm lam ewq μ δ ρ)
          (gatewayMeasure Vmax δ prio μS lam ρ) T D Γ Vmax δ prio C sfrtStar 0 w₂ w₃)
        (𝓝[>] (0 : ℝ)) (𝓝 (Γmin ^ w₂ * (safetyComp Vmax δ prio C sfrtStar) ^ w₃)) := by
      simp_rw [systemUsam_def, usam_zero_weight_one]
      exact hRw2.mul_const _
    have hasym_const : ∀ ρ,
        asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar 0 w₂ w₃ ρ =
          Γmin ^ w₂ * (safetyComp Vmax δ prio C sfrtStar) ^ w₃ := fun ρ ↦ by
      rw [asympUsam_def, usam_zero_weight_one,
        show Finset.univ.inf' Finset.univ_nonempty Γ = Γmin from rfl]
    simp_rw [hasym_const]
    simpa using hlim_main.sub_const (Γmin ^ w₂ * (safetyComp Vmax δ prio C sfrtStar) ^ w₃)
  · have hFa0 := tendsto_asympFreshness_zero Km hKm hΔ hlamS hmix hμ hδ₀
    have hF_ratio := tendsto_freshnessFactor_div_asympFreshness Km hKm hΔ hV hμ hδ₀ hlamS hmix
      prio μS hS hlam hMon hUtil
    have htop := tendsto_asympExpectedAoS_atTop Km hKm hlamS hmix hμ hδ₀
    have hF0 : Tendsto (fun ρ ↦ freshnessFactor Δtar (expectedAoS Km hKm lam ewq μ δ ρ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hmul := hF_ratio.mul hFa0
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [htop.eventually_gt_atTop 0] with ρ ha0
      have hpos : 0 < asympFreshness Km hKm Δtar lamS mix μ δ ρ := by
        rw [asympFreshness_def]; exact freshnessFactor_pos hΔ ha0
      exact div_mul_cancel₀ _ hpos.ne'
    have hFw1 := hF0.rpow_const_nhds_zero hw₁_pos
    have hFaw1 := hFa0.rpow_const_nhds_zero hw₁_pos
    have hsys0 : Tendsto
        (fun ρ ↦ systemUsam Δtar (expectedAoS Km hKm lam ewq μ δ ρ)
          (gatewayMeasure Vmax δ prio μS lam ρ) T D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simp_rw [systemUsam_def, usam_def]
      simpa using (hFw1.mul hRw2).mul_const ((safetyComp Vmax δ prio C sfrtStar) ^ w₃)
    have hasym0 : Tendsto (asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hrew : asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃ =
          fun ρ ↦ (asympFreshness Km hKm Δtar lamS mix μ δ ρ) ^ w₁ *
            Γmin ^ w₂ * (safetyComp Vmax δ prio C sfrtStar) ^ w₃ := by
        ext ρ
        rw [asympUsam_def, usam_def,
          show Finset.univ.inf' Finset.univ_nonempty Γ = Γmin from rfl]
      rw [hrew]
      simpa using (hFaw1.mul_const (Γmin ^ w₂)).mul_const
        ((safetyComp Vmax δ prio C sfrtStar) ^ w₃)
    simpa using hsys0.sub hasym0

/-- Specialization for freshness weight $w_1 = 0$: $\Psi(\rho) \to \Gamma_{\min}^{w_2}
\exp(-w_3 \max_k B_k(\delta) / \mathrm{SFRT}^*)$ as $\rho \to 0^+$. -/
theorem tendsto_systemUsam_of_weight_one_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (Km : Finset ι) (hKm : Km.Nonempty) (Δtar : ℝ) {Vmax μ δ : ℝ}
    (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D Γ : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    {lam : ι → ℝ → ℝ} (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hD : ∀ k, Vmax * (1 - δ) + C k < D k) {w₂ : ℝ} (hw₂ : 0 ≤ w₂) (sfrtStar w₃ : ℝ) :
    Tendsto
      (fun ρ ↦
        systemUsam Δtar
          (expectedAoS Km hKm lam (gatewayExpectedQueueDelay Vmax δ prio μS lam) μ δ ρ)
          (gatewayMeasure Vmax δ prio μS lam ρ)
          (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
            (gatewayServiceTime C k)) D Γ Vmax δ prio C sfrtStar 0 w₂ w₃)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Finset.univ.inf' Finset.univ_nonempty Γ) ^ w₂ *
        (safetyComp Vmax δ prio C sfrtStar) ^ w₃)) := by
  have hR_lim := tendsto_gatewayReliabilityComp_inf_gamma (Γ := Γ) hV hμ hδ₀ hδ₁ prio μS hS hC
    hlam hUtil hD
  simp_rw [systemUsam_def, usam_zero_weight_one]
  exact (hR_lim.rpow_const (.inr hw₂)).mul_const _

end InfrastructureDominatedTimeliness

end Papers.arxiv_2603_26628

end
