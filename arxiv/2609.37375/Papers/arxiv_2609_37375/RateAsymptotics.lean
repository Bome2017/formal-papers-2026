module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.ConsistencyRate

/-!
# Marginal Stratum Slow Decay, Harmonic Defect Profiles, and Regular Asymptotics

This module formalizes the asymptotic consequences of the consistency rate in Section 6
(`\label{sec:rate}`, Proposition 6.1, Remark 6.2, and Corollary 6.3) of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `RecordFamily.marginalStratum_tendsto_log_negLogInterference_div_log`,
  `RecordFamily.marginalStratum_eventually_exp_neg_rpow_le_cumulativeFidelity`,
  `BranchStructure.marginalStratum_eventually_exp_neg_rpow_le_norm_dowkerHalliwellRatio`,
  `RecordFamily.marginalStratum_slow_decay`: slow sub-stretched-exponential interference decay in
  the marginal stratum ($\delta = 0$, $\sum_m b_m = \infty$).
* `RecordFamily.harmonicDefect_marginalStratum`,
  `RecordFamily.harmonicDefect_tendsto_negLogInterference_div_log`,
  `RecordFamily.harmonicDefect_tendsto_log_cumulativeFidelity_div_log`,
  `BranchStructure.harmonicDefect_tendsto_log_norm_dowkerHalliwellRatio_div_log`,
  `RecordFamily.harmonicDefect_asymptotics`: logarithmic growth of $S_N$ and polynomial decay
  $|\mathfrak{d}_N| = N^{-a + o(1)}$ for harmonic defect profiles $b_m \sim a / m$ ($a > 0$).
* `RecordFamily.regular_rate_asymptotics_of_eventually_pos`,
  `RecordFamily.regular_rate_asymptotics`,
  `BranchStructure.regular_rate_dowkerHalliwellRatio_asymptotics_of_eventually_pos`,
  `BranchStructure.regular_rate_dowkerHalliwellRatio_asymptotics`,
  `BranchStructure.regular_rate_asymptotics`: full-sequence asymptotics $S_N = N^{\delta + o(1)}$
  and $|\mathfrak{d}_N| = \exp(-N^{\delta + o(1)})$ when $\lim_{N \to \infty} (\log S_N) / \log N$
  exists.

## Source correspondence

* Section 6, Proposition 6.1, Remark 6.2, and Corollary 6.3 (`\label{cor:regular}`, Equation
  `\eqref{eq:regular-decay}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Auxiliary Harmonic-Sum Asymptotic Estimates -/

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_log_natCast (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / Real.log (N : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop

private lemma log_add_one_le_harmonicSum (N : ℕ) :
    Real.log (N + 1 : ℝ) ≤ ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) := by
  have hstep : ∀ m : ℕ, Real.log ((m + 1 : ℕ) + 1 : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
      1 / (m + 1 : ℝ) := by
    intro m
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
    rw [Real.log_div hm2.ne' hm1.ne'] at hlog
    have hsub : ((m + 1 : ℕ) + 1 : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / (m + 1 : ℝ) := by
      rw [div_sub_one hm1.ne']
      push_cast
      ring
    linarith
  have htele : (∑ m ∈ Finset.range N,
      (Real.log ((m + 1 : ℕ) + 1 : ℝ) - Real.log ((m + 1 : ℕ) : ℝ))) =
      Real.log (N + 1 : ℝ) := by
    have h := Finset.sum_range_sub (fun m : ℕ ↦ Real.log (m + 1 : ℝ)) N
    simpa [Nat.cast_add, add_assoc] using h
  rw [← htele]
  exact Finset.sum_le_sum fun m _ ↦ hstep m

private lemma harmonicSum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ))) ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, div_one]
  have hstep : ∀ m : ℕ, 1 / ((m + 1 : ℕ) + 1 : ℝ) ≤
      Real.log ((m + 1 : ℕ) + 1 : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
    rw [Real.log_div hm1.ne' hm2.ne'] at hlog
    have hsub : ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ) - 1 =
        -(1 / ((m + 1 : ℕ) + 1 : ℝ)) := by
      rw [div_sub_one hm2.ne']
      ring
    linarith
  have htele : (∑ m ∈ Finset.range n,
      (Real.log ((m + 1 : ℕ) + 1 : ℝ) - Real.log ((m + 1 : ℕ) : ℝ))) =
      Real.log (n + 1 : ℝ) := by
    have h := Finset.sum_range_sub (fun m : ℕ ↦ Real.log (m + 1 : ℝ)) n
    simpa [Nat.cast_add, add_assoc] using h
  have hsum_le : (∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) + 1 : ℝ))) ≤ Real.log (n + 1 : ℝ) := by
    rw [← htele]
    exact Finset.sum_le_sum fun m _ ↦ hstep m
  push_cast at hsum_le ⊢
  linarith

private lemma tendsto_harmonicSum_div_log :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ))) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hupper : Tendsto (fun N : ℕ ↦ 1 + 1 / Real.log (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_log_natCast 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N + 1 : ℝ) :=
      Real.log_le_log hN_pos (by linarith)
    exact (one_le_div hlog_pos).mpr (hlog_le.trans (log_add_one_le_harmonicSum N))
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have h1 : 1 ≤ N := le_trans (by norm_num) hN
    calc
      (∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ))) / Real.log (N : ℝ)
        ≤ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (harmonicSum_le_one_add_log h1) hlog_pos.le
      _ = 1 + 1 / Real.log (N : ℝ) := by
          rw [add_div, div_self hlog_pos.ne', add_comm]

private lemma tendsto_sum_div_log_of_tendsto_mul_succ {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto (fun m : ℕ ↦ u m * (m + 1 : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range N, u m) / Real.log (N : ℝ))
      atTop (𝓝 a) := by
  let Hsum : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ))
  suffices hdiff : Tendsto
      (fun N : ℕ ↦ ((∑ m ∈ Finset.range N, u m) - a * Hsum N) / Real.log (N : ℝ))
      atTop (𝓝 0) by
    have hmain : Tendsto
        (fun N : ℕ ↦ a * (Hsum N / Real.log (N : ℝ)) +
          ((∑ m ∈ Finset.range N, u m) - a * Hsum N) / Real.log (N : ℝ))
        atTop (𝓝 (a * 1 + 0)) :=
      (tendsto_harmonicSum_div_log.const_mul a).add hdiff
    rw [mul_one, add_zero] at hmain
    refine hmain.congr fun N ↦ ?_
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases Metric.tendsto_atTop.mp hu (ε / 3) hε3 with ⟨M, hM⟩
  let C : ℝ := ∑ m ∈ Finset.range M, |u m - a * (1 / (m + 1 : ℝ))|
  rcases Metric.tendsto_atTop.mp (tendsto_const_div_log_natCast C) (ε / 3) hε3 with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp tendsto_harmonicSum_div_log (1 / 2) (by norm_num) with ⟨N₂, hN₂⟩
  refine ⟨max (max M 2) (max N₁ N₂), fun N hN ↦ ?_⟩
  have hMN : M ≤ N := le_trans (le_max_left M 2) (le_trans (le_max_left _ _) hN)
  have h2N : 2 ≤ N := le_trans (le_max_right M 2) (le_trans (le_max_left _ _) hN)
  have hN₁N : N₁ ≤ N := le_trans (le_max_left N₁ N₂) (le_trans (le_max_right _ _) hN)
  have hN₂N : N₂ ≤ N := le_trans (le_max_right N₁ N₂) (le_trans (le_max_right _ _) hN)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast h2N)
  have htail : ∀ m ∈ Finset.Ico M N,
      |u m - a * (1 / (m + 1 : ℝ))| ≤ (ε / 3) * (1 / (m + 1 : ℝ)) := by
    intro m hm
    have hmM : M ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hdist : |u m * (m + 1 : ℝ) - a| < ε / 3 := by
      simpa [Real.dist_eq] using hM m hmM
    have hmul : u m - a * (1 / (m + 1 : ℝ)) =
        (u m * (m + 1 : ℝ) - a) * (1 / (m + 1 : ℝ)) := by
      field_simp
    rw [hmul, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    exact mul_le_mul_of_nonneg_right hdist.le (one_div_pos.mpr hm_pos).le
  have hsum_abs : |(∑ m ∈ Finset.range N, u m) - a * Hsum N| ≤
      C + (ε / 3) * Hsum N := by
    have hrew : (∑ m ∈ Finset.range N, u m) - a * Hsum N =
        ∑ m ∈ Finset.range N, (u m - a * (1 / (m + 1 : ℝ))) := by
      dsimp [Hsum]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew, ← Finset.sum_range_add_sum_Ico _ hMN]
    have h1 : |∑ m ∈ Finset.range M, (u m - a * (1 / (m + 1 : ℝ)))| ≤ C :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : |∑ m ∈ Finset.Ico M N, (u m - a * (1 / (m + 1 : ℝ)))| ≤
        (ε / 3) * Hsum N := by
      calc
        |∑ m ∈ Finset.Ico M N, (u m - a * (1 / (m + 1 : ℝ)))|
          ≤ ∑ m ∈ Finset.Ico M N, |u m - a * (1 / (m + 1 : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico M N, (ε / 3) * (1 / (m + 1 : ℝ)) :=
            Finset.sum_le_sum htail
        _ = (ε / 3) * ∑ m ∈ Finset.Ico M N, (1 / (m + 1 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (ε / 3) * Hsum N := by
            refine mul_le_mul_of_nonneg_left ?_ hε3.le
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
              (fun m _ _ ↦ by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hC_lt : C / Real.log (N : ℝ) < ε / 3 := by
    have hC_nn : 0 ≤ C / Real.log (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hlog_pos.le
    have hd := hN₁ N hN₁N
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hC_nn] at hd
  have hH_le : Hsum N / Real.log (N : ℝ) ≤ 3 / 2 := by
    have hd := hN₂ N hN₂N
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos]
  calc
    |(∑ m ∈ Finset.range N, u m) - a * Hsum N| / Real.log (N : ℝ)
      ≤ (C + (ε / 3) * Hsum N) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hsum_abs hlog_pos.le
    _ = C / Real.log (N : ℝ) + (ε / 3) * (Hsum N / Real.log (N : ℝ)) := by
        rw [add_div, mul_div_assoc]
    _ < ε / 3 + (ε / 3) * (3 / 2) :=
        add_lt_add_of_lt_of_le hC_lt (mul_le_mul_of_nonneg_left hH_le hε3.le)
    _ < ε := by linarith

/-! ### 2. Marginal Stratum, Harmonic Profiles, and Regular Rate Asymptotics -/

namespace RecordFamily

variable (r : RecordFamily X H)

/-- In the marginal stratum ($\delta = 0$ and $\sum_m b_m = \infty$) with $\inf_m F_m \ge c > 0$,
the negative log-interference satisfies $S_N = N^{o(1)}$, i.e.,
$(\log S_N) / \log N \to 0$ as $N \to \infty$. -/
theorem marginalStratum_tendsto_log_negLogInterference_div_log {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hrate : r.consistencyRate Ω Θ = 0) (hnot : ¬ r.MergerEquiv Ω Θ) :
    Tendsto (fun N : ℕ ↦ Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
  have hS_top : Tendsto (r.negLogInterference Ω Θ) atTop atTop :=
    r.tendsto_negLogInterference_atTop (fun m ↦ hc.trans_le (hF m)) hnot
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev := r.eventually_negLogInterference_le_rpow hc hF hε2
  rw [hrate, zero_add] at hev
  rcases eventually_atTop.mp
      (hev.and ((hS_top.eventually_ge_atTop 1).and (eventually_ge_atTop 2))) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hSle, hS1, hN2⟩
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
  have hlogS_nn : 0 ≤ Real.log (r.negLogInterference Ω Θ N) := Real.log_nonneg hS1
  have hlogS_le : Real.log (r.negLogInterference Ω Θ N) ≤ (ε / 2) * Real.log (N : ℝ) := by
    rw [← Real.log_rpow hN_pos]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hS1) hSle
  have hdiv_nn : 0 ≤ Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ) :=
    div_nonneg hlogS_nn hlog_pos.le
  have hdiv_le : Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ) ≤ ε / 2 :=
    (div_le_iff₀ hlog_pos).mpr hlogS_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]
  linarith

/-- In the marginal stratum ($\delta = 0$) with $\inf_m F_m \ge c > 0$, cumulative fidelity
decays more slowly than every stretched exponential $\exp(-N^\varepsilon)$ for $\varepsilon > 0$. -/
theorem marginalStratum_eventually_exp_neg_rpow_le_cumulativeFidelity {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hrate : r.consistencyRate Ω Θ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-(N : ℝ) ^ ε) ≤ r.cumulativeFidelity Ω Θ N := by
  have hev := r.eventually_negLogInterference_le_rpow hc hF hε
  rw [hrate, zero_add] at hev
  filter_upwards [hev] with N hN
  have hcum_pos : 0 < r.cumulativeFidelity Ω Θ N :=
    r.cumulativeFidelity_pos_of_forall_pos fun m _ ↦ hc.trans_le (hF m)
  rw [r.negLogInterference_def] at hN
  have hle : -(N : ℝ) ^ ε ≤ Real.log (r.cumulativeFidelity Ω Θ N) := by linarith
  calc
    Real.exp (-(N : ℝ) ^ ε) ≤ Real.exp (Real.log (r.cumulativeFidelity Ω Θ N)) :=
      Real.exp_le_exp.mpr hle
    _ = r.cumulativeFidelity Ω Θ N := Real.exp_log hcum_pos

/-- Combined marginal-stratum slow-decay properties: for $\inf_m F_m \ge c > 0$, $\delta = 0$, and
$\sum_m b_m = \infty$, the negative log-interference diverges to $+\infty$ with $S_N = N^{o(1)}$,
and the cumulative fidelity is eventually bounded below by $\exp(-N^\varepsilon)$ for every
$\varepsilon > 0$. -/
theorem marginalStratum_slow_decay {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hrate : r.consistencyRate Ω Θ = 0) (hnot : ¬ r.MergerEquiv Ω Θ) :
    Tendsto (r.negLogInterference Ω Θ) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ))
        atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        Real.exp (-(N : ℝ) ^ ε) ≤ r.cumulativeFidelity Ω Θ N :=
  ⟨r.tendsto_negLogInterference_atTop (fun m ↦ hc.trans_le (hF m)) hnot,
    r.marginalStratum_tendsto_log_negLogInterference_div_log hc hF hrate hnot,
    fun _ hε ↦ r.marginalStratum_eventually_exp_neg_rpow_le_cumulativeFidelity hc hF hrate hε⟩

/-- A pair of histories with harmonic defect profile $b_m \sim a / (m + 1)$ ($a > 0$) belongs to
the marginal stratum: $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$ and
$\boldsymbol{\Omega} \not\sim \boldsymbol{\Theta}$. -/
theorem harmonicDefect_marginalStratum {Ω Θ : History X} {a : ℝ} (ha : 0 < a)
    (hlim : Tendsto (fun m : ℕ ↦ r.stepDefect Ω Θ m * (m + 1 : ℝ)) atTop (𝓝 a)) :
    r.consistencyRate Ω Θ = 0 ∧ ¬ r.MergerEquiv Ω Θ := by
  have hev : ∀ᶠ m : ℕ in atTop,
      (a / 2) * ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ r.stepDefect Ω Θ m ∧
        r.stepDefect Ω Θ m ≤ (2 * a) * ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
    have hdist : ∀ᶠ m : ℕ in atTop, |r.stepDefect Ω Θ m * (m + 1 : ℝ) - a| < a / 2 := by
      have h := (Metric.tendsto_nhds.mp hlim) (a / 2) (half_pos ha)
      simpa [Real.dist_eq] using h
    filter_upwards [hdist] with m hm
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
    rw [Real.rpow_neg_one, hm_cast]
    have h1 : a / 2 ≤ r.stepDefect Ω Θ m * (m + 1 : ℝ) := by linarith [(abs_lt.mp hm).1]
    have h2 : r.stepDefect Ω Θ m * (m + 1 : ℝ) ≤ 2 * a := by linarith [(abs_lt.mp hm).2]
    rw [← hm_cast] at h1 h2 ⊢
    exact ⟨by simpa [div_eq_mul_inv] using (div_le_iff₀ hm_pos).mpr h1,
      by simpa [div_eq_mul_inv] using (le_div_iff₀ hm_pos).mpr h2⟩
  obtain ⟨_, h1, _⟩ := convergenceExponent_rpow_neg (s := 1)
    (r.stepDefect_nonneg Ω Θ) ⟨1, r.stepDefect_le_one Ω Θ⟩
    ⟨a / 2, 2 * a, half_pos ha, by linarith, hev⟩
  obtain ⟨hnotsum, hexp⟩ := h1 rfl
  rw [r.consistencyRate_def, r.mergerEquiv_iff]
  exact ⟨hexp, hnotsum⟩

/-- For a harmonic defect profile $b_m \sim a / (m + 1)$ ($a > 0$) with $\inf_m F_m \ge c > 0$,
the negative log-interference satisfies $S_N \sim a \log N$, i.e.,
$S_N / \log N \to a$ as $N \to \infty$. -/
theorem harmonicDefect_tendsto_negLogInterference_div_log {Ω Θ : History X} {a c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hlim : Tendsto (fun m : ℕ ↦ r.stepDefect Ω Θ m * (m + 1 : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ r.negLogInterference Ω Θ N / Real.log (N : ℝ))
      atTop (𝓝 a) := by
  have hb_zero : Tendsto (r.stepDefect Ω Θ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / (m + 1 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    have hmul := hlim.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr fun m ↦ ?_
    have : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have h1b : Tendsto (fun m : ℕ ↦ 1 - r.stepDefect Ω Θ m) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hb_zero
  have hupper : Tendsto
      (fun m : ℕ ↦ (r.stepDefect Ω Θ m * (m + 1 : ℝ)) / (1 - r.stepDefect Ω Θ m))
      atTop (𝓝 a) := by
    have h := hlim.div h1b one_ne_zero
    rwa [div_one] at h
  have hneglog_lim :
      Tendsto (fun m : ℕ ↦ (-Real.log (r.stepFidelity Ω Θ m)) * (m + 1 : ℝ))
        atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hupper (fun m ↦ ?_) (fun m ↦ ?_)
    · have hpos : 0 < r.stepFidelity Ω Θ m := hc.trans_le (hF m)
      have hsub : 1 - r.stepFidelity Ω Θ m ≤ -Real.log (r.stepFidelity Ω Θ m) :=
        one_sub_le_neg_log hpos
      rw [← r.stepDefect_def] at hsub
      exact mul_le_mul_of_nonneg_right hsub (by positivity)
    · have hpos : 0 < r.stepFidelity Ω Θ m := hc.trans_le (hF m)
      have hb_lt : r.stepDefect Ω Θ m < 1 := by
        rw [r.stepDefect_def]
        linarith
      have hFeq : r.stepFidelity Ω Θ m = 1 - r.stepDefect Ω Θ m := by
        rw [r.stepDefect_def]; ring
      have hle : -Real.log (r.stepFidelity Ω Θ m) ≤
          r.stepDefect Ω Θ m / (1 - r.stepDefect Ω Θ m) := by
        rw [hFeq]
        exact neg_log_one_sub_le_div hb_lt
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))
      rwa [div_mul_eq_mul_div] at hmul
  have hsum := tendsto_sum_div_log_of_tendsto_mul_succ hneglog_lim
  refine hsum.congr fun N ↦ ?_
  rw [r.negLogInterference_eq_sum Ω Θ (fun m _ ↦ hc.trans_le (hF m))]

/-- For a harmonic defect profile $b_m \sim a / (m + 1)$ ($a > 0$) with $\inf_m F_m \ge c > 0$,
the cumulative record fidelity decays polynomially as $N^{-a + o(1)}$, i.e.,
$\log(\prod_{m < N} F_m) / \log N \to -a$ as $N \to \infty$. -/
theorem harmonicDefect_tendsto_log_cumulativeFidelity_div_log {Ω Θ : History X} {a c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hlim : Tendsto (fun m : ℕ ↦ r.stepDefect Ω Θ m * (m + 1 : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ Real.log (r.cumulativeFidelity Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 (-a)) := by
  have hS := (r.harmonicDefect_tendsto_negLogInterference_div_log hc hF hlim).neg
  refine hS.congr fun N ↦ ?_
  rw [r.negLogInterference_def, neg_div, neg_neg]

/-- Combined harmonic-profile asymptotics: if $b_m \sim a / (m + 1)$ with $a > 0$ and
$\inf_m F_m \ge c > 0$, then the pair belongs to the marginal stratum ($\delta = 0$ and
$\boldsymbol{\Omega} \not\sim \boldsymbol{\Theta}$), $S_N / \log N \to a$, and
$\log(\prod_{m < N} F_m) / \log N \to -a$. -/
theorem harmonicDefect_asymptotics {Ω Θ : History X} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hlim : Tendsto (fun m : ℕ ↦ r.stepDefect Ω Θ m * (m + 1 : ℝ)) atTop (𝓝 a)) :
    (r.consistencyRate Ω Θ = 0 ∧ ¬ r.MergerEquiv Ω Θ) ∧
      Tendsto (fun N : ℕ ↦ r.negLogInterference Ω Θ N / Real.log (N : ℝ))
        atTop (𝓝 a) ∧
      Tendsto (fun N : ℕ ↦ Real.log (r.cumulativeFidelity Ω Θ N) / Real.log (N : ℝ))
        atTop (𝓝 (-a)) :=
  ⟨r.harmonicDefect_marginalStratum ha hlim,
    r.harmonicDefect_tendsto_negLogInterference_div_log hc hF hlim,
    r.harmonicDefect_tendsto_log_cumulativeFidelity_div_log hc hF hlim⟩

/-- Regular rate asymptotics when $S_N > 0$ eventually: if $\inf_m F_m \ge c > 0$ and
$\lim_{N \to \infty} (\log S_N) / \log N = L$ exists, then $L = \delta(\boldsymbol{\Omega},
\boldsymbol{\Theta})$ and $N^{\delta - \varepsilon} \le S_N \le N^{\delta + \varepsilon}$
eventually for every $\varepsilon > 0$. -/
theorem regular_rate_asymptotics_of_eventually_pos {Ω Θ : History X} {c L : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hS_pos : ∀ᶠ N : ℕ in atTop, 0 < r.negLogInterference Ω Θ N)
    (hreg : Tendsto (fun N : ℕ ↦ Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 L)) :
    L = r.consistencyRate Ω Θ ∧
      ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (r.consistencyRate Ω Θ - ε) ≤ r.negLogInterference Ω Θ N ∧
          r.negLogInterference Ω Θ N ≤ (N : ℝ) ^ (r.consistencyRate Ω Θ + ε) := by
  have hmono : Monotone (r.negLogInterference Ω Θ) :=
    r.negLogInterference_mono (fun m ↦ hc.trans_le (hF m))
  have hL_eq : L = r.consistencyRate Ω Θ := by
    by_cases hge1 : ∃ N₁ : ℕ, 1 ≤ r.negLogInterference Ω Θ N₁
    · rcases hge1 with ⟨N₁, hN₁⟩
      have hev1 : ∀ᶠ N : ℕ in atTop, 1 ≤ r.negLogInterference Ω Θ N :=
        eventually_atTop.mpr ⟨N₁, fun _ hN ↦ hN₁.trans (hmono hN)⟩
      have hposLog_tendsto :
          Tendsto (fun N : ℕ ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ))
            atTop (𝓝 L) := by
        refine hreg.congr' ?_
        filter_upwards [hev1] with N hS1
        rw [posLog_def, max_eq_right (Real.log_nonneg hS1)]
      rw [r.consistencyRate_eq_limsup_posLog_negLogInterference hc hF,
        hposLog_tendsto.limsup_eq]
    · push Not at hge1
      have hposLog_zero : (fun N : ℕ ↦
          posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)) = fun _ ↦ 0 := by
        ext N
        have hlt1 : r.negLogInterference Ω Θ N < 1 := hge1 N
        have hS_nn : 0 ≤ r.negLogInterference Ω Θ N :=
          (r.accumulatedDefect_nonneg Ω Θ N).trans
            (r.accumulatedDefect_le_negLogInterference Ω Θ fun m _ ↦ hc.trans_le (hF m))
        have hlog_np : Real.log (r.negLogInterference Ω Θ N) ≤ 0 :=
          Real.log_nonpos hS_nn hlt1.le
        rw [posLog_def, max_eq_left hlog_np, zero_div]
      have hrate0 : r.consistencyRate Ω Θ = 0 := by
        rw [r.consistencyRate_eq_limsup_posLog_negLogInterference hc hF, hposLog_zero]
        exact tendsto_const_nhds.limsup_eq
      rcases eventually_atTop.mp hS_pos with ⟨N₀, hN₀⟩
      have hS₀_pos : 0 < r.negLogInterference Ω Θ N₀ := hN₀ N₀ le_rfl
      have htend0 :
          Tendsto (fun N : ℕ ↦ Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ))
            atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (tendsto_const_div_log_natCast (Real.log (r.negLogInterference Ω Θ N₀)))
          tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
          have hlog_pos : 0 < Real.log (N : ℝ) :=
            Real.log_pos (by exact_mod_cast (le_max_right N₀ 2).trans hN)
          have hle := Real.log_le_log hS₀_pos (hmono ((le_max_left N₀ 2).trans hN))
          exact div_le_div_of_nonneg_right hle hlog_pos.le
        · filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
          have hlog_pos : 0 < Real.log (N : ℝ) :=
            Real.log_pos (by exact_mod_cast (le_max_right N₀ 2).trans hN)
          have hp : 0 < r.negLogInterference Ω Θ N := hN₀ N ((le_max_left N₀ 2).trans hN)
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le (hge1 N).le) hlog_pos.le
      rw [hrate0]
      exact tendsto_nhds_unique hreg htend0
  refine ⟨hL_eq, fun ε hε ↦ ?_⟩
  subst hL_eq
  have hdist : ∀ᶠ N : ℕ in atTop,
      |Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ) - r.consistencyRate Ω Θ| < ε := by
    have h := (Metric.tendsto_nhds.mp hreg) ε hε
    simpa [Real.dist_eq] using h
  filter_upwards [hdist, hS_pos, eventually_ge_atTop 2] with N hd hp hN2
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
  obtain ⟨hlow, hhigh⟩ := abs_sub_lt_iff.mp hd
  have hlog_low : Real.log ((N : ℝ) ^ (r.consistencyRate Ω Θ - ε)) ≤
      Real.log (r.negLogInterference Ω Θ N) := by
    rw [Real.log_rpow hN_pos]
    exact ((lt_div_iff₀ hlog_pos).mp (by linarith)).le
  have hlog_high : Real.log (r.negLogInterference Ω Θ N) ≤
      Real.log ((N : ℝ) ^ (r.consistencyRate Ω Θ + ε)) := by
    rw [Real.log_rpow hN_pos]
    exact ((div_lt_iff₀ hlog_pos).mp (by linarith)).le
  exact ⟨(Real.log_le_log_iff (Real.rpow_pos_of_pos hN_pos _) hp).mp hlog_low,
    (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hN_pos _)).mp hlog_high⟩

/-- Regular rate asymptotics for a decohering pair: if $\inf_m F_m \ge c > 0$,
$\boldsymbol{\Omega} \not\sim \boldsymbol{\Theta}$, and
$\lim_{N \to \infty} (\log S_N) / \log N = L$ exists, then
$L = \delta(\boldsymbol{\Omega}, \boldsymbol{\Theta})$, and for every $\varepsilon > 0$ we have
$N^{\delta - \varepsilon} \le S_N \le N^{\delta + \varepsilon}$ eventually. -/
theorem regular_rate_asymptotics {Ω Θ : History X} {c L : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hnot : ¬ r.MergerEquiv Ω Θ)
    (hreg : Tendsto (fun N : ℕ ↦ Real.log (r.negLogInterference Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 L)) :
    L = r.consistencyRate Ω Θ ∧
      ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (r.consistencyRate Ω Θ - ε) ≤ r.negLogInterference Ω Θ N ∧
          r.negLogInterference Ω Θ N ≤ (N : ℝ) ^ (r.consistencyRate Ω Θ + ε) := by
  have hS_top := r.tendsto_negLogInterference_atTop (fun m ↦ hc.trans_le (hF m)) hnot
  exact r.regular_rate_asymptotics_of_eventually_pos hc hF
    (hS_top.eventually_gt_atTop 0) hreg

end RecordFamily

namespace BranchStructure

variable (B : BranchStructure X H)

/-- In the marginal stratum ($\delta = 0$) with $\inf_m F_m \ge c > 0$, the modulus of the
Dowker--Halliwell consistency ratio decays more slowly than every stretched exponential
$\exp(-N^\varepsilon)$ for $\varepsilon > 0$. -/
theorem marginalStratum_eventually_exp_neg_rpow_le_norm_dowkerHalliwellRatio
    {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ B.record.stepFidelity Ω Θ m)
    (hrate : B.record.consistencyRate Ω Θ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-(N : ℝ) ^ ε) ≤ ‖B.dowkerHalliwellRatio Ω Θ N‖ := by
  filter_upwards
    [B.record.marginalStratum_eventually_exp_neg_rpow_le_cumulativeFidelity hc hF hrate hε]
    with N hN
  rwa [B.norm_dowkerHalliwellRatio]

/-- For a harmonic defect profile $b_m \sim a / (m + 1)$ ($a > 0$) with $\inf_m F_m \ge c > 0$,
the modulus of the Dowker--Halliwell consistency ratio satisfies
$|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})| = N^{-a + o(1)}$, i.e.,
$(\log |\mathfrak{d}_N|) / \log N \to -a$ as $N \to \infty$. -/
theorem harmonicDefect_tendsto_log_norm_dowkerHalliwellRatio_div_log
    {Ω Θ : History X} {a c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ B.record.stepFidelity Ω Θ m)
    (hlim : Tendsto (fun m : ℕ ↦ B.record.stepDefect Ω Θ m * (m + 1 : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ Real.log ‖B.dowkerHalliwellRatio Ω Θ N‖ / Real.log (N : ℝ))
      atTop (𝓝 (-a)) := by
  have h := B.record.harmonicDefect_tendsto_log_cumulativeFidelity_div_log hc hF hlim
  refine h.congr fun N ↦ ?_
  rw [B.norm_dowkerHalliwellRatio]

/-- Regular rate stretched-exponential decay of the Dowker--Halliwell ratio when $S_N > 0$
eventually: if $\inf_m F_m \ge c > 0$ and $\lim_{N \to \infty} (\log S_N) / \log N = L$ exists,
then $L = \delta$ and
$\exp(-N^{\delta + \varepsilon}) \le |\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})| \le
\exp(-N^{\delta - \varepsilon})$ eventually for every $\varepsilon > 0$. -/
theorem regular_rate_dowkerHalliwellRatio_asymptotics_of_eventually_pos
    {Ω Θ : History X} {c L : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ B.record.stepFidelity Ω Θ m)
    (hS_pos : ∀ᶠ N : ℕ in atTop, 0 < B.record.negLogInterference Ω Θ N)
    (hreg : Tendsto
      (fun N : ℕ ↦ Real.log (B.record.negLogInterference Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 L)) :
    L = B.record.consistencyRate Ω Θ ∧
      ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        Real.exp (-(N : ℝ) ^ (B.record.consistencyRate Ω Θ + ε)) ≤
            ‖B.dowkerHalliwellRatio Ω Θ N‖ ∧
          ‖B.dowkerHalliwellRatio Ω Θ N‖ ≤
            Real.exp (-(N : ℝ) ^ (B.record.consistencyRate Ω Θ - ε)) := by
  obtain ⟨hL, hS⟩ := B.record.regular_rate_asymptotics_of_eventually_pos hc hF hS_pos hreg
  refine ⟨hL, fun ε hε ↦ ?_⟩
  filter_upwards [hS ε hε] with N ⟨hlow, hhigh⟩
  have hcum_pos : 0 < B.record.cumulativeFidelity Ω Θ N :=
    B.record.cumulativeFidelity_pos_of_forall_pos fun m _ ↦ hc.trans_le (hF m)
  have hnorm_eq : ‖B.dowkerHalliwellRatio Ω Θ N‖ =
      Real.exp (-B.record.negLogInterference Ω Θ N) := by
    rw [B.norm_dowkerHalliwellRatio, B.record.negLogInterference_def, neg_neg,
      Real.exp_log hcum_pos]
  rw [hnorm_eq]
  exact ⟨Real.exp_le_exp.mpr (neg_le_neg hhigh), Real.exp_le_exp.mpr (neg_le_neg hlow)⟩

/-- Regular rate stretched-exponential decay of the Dowker--Halliwell ratio for a decohering pair:
when $\lim_{N \to \infty} (\log S_N) / \log N = L$ exists with $\inf_m F_m \ge c > 0$, we have
$L = \delta$ and
$\exp(-N^{\delta + \varepsilon}) \le |\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})| \le
\exp(-N^{\delta - \varepsilon})$ eventually for every $\varepsilon > 0$. -/
theorem regular_rate_dowkerHalliwellRatio_asymptotics {Ω Θ : History X} {c L : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ B.record.stepFidelity Ω Θ m)
    (hnot : ¬ B.record.MergerEquiv Ω Θ)
    (hreg : Tendsto
      (fun N : ℕ ↦ Real.log (B.record.negLogInterference Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 L)) :
    L = B.record.consistencyRate Ω Θ ∧
      ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        Real.exp (-(N : ℝ) ^ (B.record.consistencyRate Ω Θ + ε)) ≤
            ‖B.dowkerHalliwellRatio Ω Θ N‖ ∧
          ‖B.dowkerHalliwellRatio Ω Θ N‖ ≤
            Real.exp (-(N : ℝ) ^ (B.record.consistencyRate Ω Θ - ε)) := by
  have hS_top := B.record.tendsto_negLogInterference_atTop (fun m ↦ hc.trans_le (hF m)) hnot
  exact B.regular_rate_dowkerHalliwellRatio_asymptotics_of_eventually_pos hc hF
    (hS_top.eventually_gt_atTop 0) hreg

/-- Full regular rate asymptotics combining the polynomial bounds on $S_N$ and the
stretched-exponential bounds on $|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})|$. -/
theorem regular_rate_asymptotics {Ω Θ : History X} {c L : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ B.record.stepFidelity Ω Θ m)
    (hnot : ¬ B.record.MergerEquiv Ω Θ)
    (hreg : Tendsto
      (fun N : ℕ ↦ Real.log (B.record.negLogInterference Ω Θ N) / Real.log (N : ℝ))
      atTop (𝓝 L)) :
    L = B.record.consistencyRate Ω Θ ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (B.record.consistencyRate Ω Θ - ε) ≤ B.record.negLogInterference Ω Θ N ∧
          B.record.negLogInterference Ω Θ N ≤ (N : ℝ) ^ (B.record.consistencyRate Ω Θ + ε)) ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        Real.exp (-(N : ℝ) ^ (B.record.consistencyRate Ω Θ + ε)) ≤
            ‖B.dowkerHalliwellRatio Ω Θ N‖ ∧
          ‖B.dowkerHalliwellRatio Ω Θ N‖ ≤
            Real.exp (-(N : ℝ) ^ (B.record.consistencyRate Ω Θ - ε))) :=
  ⟨(B.record.regular_rate_asymptotics hc hF hnot hreg).1,
    (B.record.regular_rate_asymptotics hc hF hnot hreg).2,
    (B.regular_rate_dowkerHalliwellRatio_asymptotics hc hF hnot hreg).2⟩

end BranchStructure

end Papers.arxiv_2609_37375
