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

public import Papers.arxiv_2609_37375.Bures
public import Papers.arxiv_2609_37375.ConvergenceExponent
public import Papers.arxiv_2609_37375.Ultrametric

/-!
# The Consistency Rate: Negative Log-Interference and Growth Bounds

This module formalizes the negative log-interference $S_N$ and the rate characterization of
consistency in Section 6 (`\label{sec:rate}`, Proposition 6.1 and Remark 6.2) of Andrew
Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of Hilbert
spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `BranchStructure.neg_log_norm_dowkerHalliwellRatio`,
  `RecordFamily.negLogInterference_eq_sum_neg_log`,
  `RecordFamily.accumulatedDefect_le_negLogInterference_and_le_masterKappa`,
  `RecordFamily.negLogInterference_mono`,
  `RecordFamily.tendsto_negLogInterference_atTop`: negative log-interference $S_N$, monotonicity,
  divergence for decohering pairs, and two-sided comparability with the accumulated Bures defect
  $\Sigma_N$.
* `RecordFamily.posLog_negLogInterference_div_log_bdd`,
  `RecordFamily.consistencyRate_eq_limsup_posLog_negLogInterference`,
  `RecordFamily.eventually_negLogInterference_le_rpow`,
  `RecordFamily.frequently_rpow_le_negLogInterference`,
  `RecordFamily.consistencyRate_eq_iff_rpow_bounds`,
  `RecordFamily.consistencyRate_mem_Icc`: polynomial growth characterization of the consistency
  rate $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta})$.

## Source correspondence

* Section 6, Equation `\eqref{eq:SN}`, Proposition 6.1,
  Equation `\eqref{eq:rate}`, and Remark 6.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Auxiliary Limsup and Logarithmic Estimates -/

private lemma posLog_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    posLog x ≤ posLog y := by
  rw [posLog_def, posLog_def]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact max_le_max_left 0 (Real.log_le_log hx_pos hxy)

private lemma posLog_mul_le_add_of_ge_one {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) :
    posLog (K * x) ≤ Real.log K + posLog x := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  rw [posLog_def, posLog_def]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hlogK_nn]
  · refine max_le (add_nonneg hlogK_nn (le_max_left 0 _)) ?_
    rw [Real.log_mul hK_pos.ne' hx_pos.ne']
    exact add_le_add le_rfl (le_max_right 0 (Real.log x))

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_log_natCast (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / Real.log (N : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop

private lemma limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu_bdd : atTop.IsBoundedUnder (· ≤ ·) u)
    (hu_cobdd : atTop.IsCoboundedUnder (· ≤ ·) u)
    (hdiff : Tendsto (fun N : ℕ ↦ v N - u N) atTop (𝓝 0)) :
    limsup v atTop = limsup u atTop := by
  have hev_one : ∀ᶠ N in atTop, |v N - u N| < 1 := by
    have h := (Metric.tendsto_nhds.mp hdiff) 1 zero_lt_one
    simpa [Real.dist_eq] using h
  rcases hu_bdd with ⟨B, hB⟩
  have hB' : ∀ᶠ N in atTop, u N ≤ B := eventually_map.mp hB
  have hu_bdd' : atTop.IsBoundedUnder (· ≤ ·) u := ⟨B, hB⟩
  have hv_bdd : atTop.IsBoundedUnder (· ≤ ·) v := by
    refine ⟨B + 1, eventually_map.mpr ?_⟩
    filter_upwards [hB', hev_one] with N hBN hN
    linarith [(abs_lt.mp hN).2]
  have hv_cobdd : atTop.IsCoboundedUnder (· ≤ ·) v := by
    rcases hu_cobdd with ⟨A, hA⟩
    refine ⟨A - 1, fun a ha ↦ ?_⟩
    have ha' : ∀ᶠ N in atTop, v N ≤ a := eventually_map.mp ha
    have hu_le : A ≤ a + 1 := by
      apply hA
      rw [eventually_map]
      filter_upwards [ha', hev_one] with N hNa hN
      linarith [(abs_lt.mp hN).1]
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hu_lt : ∀ᶠ N in atTop, u N < limsup u atTop + ε / 2 :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε2) hu_bdd'
    have hdiff_lt : ∀ᶠ N in atTop, |v N - u N| < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp hdiff) (ε / 2) hε2
      simpa [Real.dist_eq] using h
    refine limsup_le_of_le hv_cobdd ?_
    filter_upwards [hu_lt, hdiff_lt] with N huN hdN
    linarith [(abs_lt.mp hdN).2]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hv_lt : ∀ᶠ N in atTop, v N < limsup v atTop + ε / 2 :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε2) hv_bdd
    have hdiff_lt : ∀ᶠ N in atTop, |v N - u N| < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp hdiff) (ε / 2) hε2
      simpa [Real.dist_eq] using h
    refine limsup_le_of_le hu_cobdd ?_
    filter_upwards [hv_lt, hdiff_lt] with N hvN hdN
    linarith [(abs_lt.mp hdN).1]

private lemma posLog_partialSum_div_log_bdd {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hbdd : ∀ m, a m ≤ 1) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (∑ m ∈ Finset.range N, a m) / Real.log (N : ℝ)) ∧
    atTop.IsCoboundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (∑ m ∈ Finset.range N, a m) / Real.log (N : ℝ)) := by
  set u : ℕ → ℝ := fun N ↦ posLog (∑ m ∈ Finset.range N, a m) / Real.log (N : ℝ)
  have hlog_pos : ∀ {N : ℕ}, 2 ≤ N → 0 < Real.log (N : ℝ) := fun hN ↦
    Real.log_pos (by exact_mod_cast hN)
  have hu_nonneg : ∀ᶠ N in atTop, 0 ≤ u N :=
    eventually_atTop.mpr ⟨2, fun _ hN ↦ div_nonneg (posLog_nonneg _) (hlog_pos hN).le⟩
  refine ⟨⟨1, ?_⟩, isCoboundedUnder_le_of_eventually_le atTop hu_nonneg⟩
  rw [eventually_map, eventually_atTop]
  refine ⟨2, fun N hN ↦ ?_⟩
  have hsum_le : (∑ m ∈ Finset.range N, a m) ≤ (N : ℝ) :=
    le_trans (Finset.sum_le_sum fun m _ ↦ hbdd m) (by simp)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN
  have hposLog : posLog (∑ m ∈ Finset.range N, a m) ≤ Real.log (N : ℝ) :=
    posLog_le_log_of_le (Finset.sum_nonneg fun m _ ↦ ha m) hsum_le hN_ge_one
  exact (div_le_one (hlog_pos hN)).mpr hposLog

/-! ### 2. Negative Log-Interference and Rate Form of Consistency -/

namespace BranchStructure

variable (B : BranchStructure X H)

/-- The negative logarithm of the modulus of the Dowker--Halliwell consistency ratio equals the
negative log-interference of the underlying record family. -/
theorem neg_log_norm_dowkerHalliwellRatio (Ω Θ : History X) (N : ℕ) :
    -Real.log ‖B.dowkerHalliwellRatio Ω Θ N‖ = B.record.negLogInterference Ω Θ N := by
  rw [B.norm_dowkerHalliwellRatio, B.record.negLogInterference_def]

end BranchStructure

namespace RecordFamily

variable (r : RecordFamily X H)

/-- Additive decomposition of the negative log-interference into per-step negative log-fidelities
when all per-step fidelities up to step $N$ are positive. -/
theorem negLogInterference_eq_sum_neg_log (Ω Θ : History X) {N : ℕ}
    (hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m) :
    r.negLogInterference Ω Θ N =
      ∑ m ∈ Finset.range N, (-Real.log (r.stepFidelity Ω Θ m)) :=
  r.negLogInterference_eq_sum Ω Θ hpos

/-- Two-sided comparability between the accumulated Bures defect $\Sigma_N$ and the negative
log-interference $S_N$ under a uniform per-step fidelity lower bound $F_m \ge c > 0$:
$$\Sigma_N \le S_N \le \kappa(c) \Sigma_N.$$ -/
theorem accumulatedDefect_le_negLogInterference_and_le_masterKappa (Ω Θ : History X) {N : ℕ}
    {c : ℝ} (hc : 0 < c) (hF : ∀ m < N, c ≤ r.stepFidelity Ω Θ m) :
    r.accumulatedDefect Ω Θ N ≤ r.negLogInterference Ω Θ N ∧
      r.negLogInterference Ω Θ N ≤ masterKappa c * r.accumulatedDefect Ω Θ N :=
  r.master_estimate_lower_log Ω Θ hc hF

/-- Monotonicity of the negative log-interference $N \mapsto S_N$ when every per-step fidelity is
strictly positive. -/
theorem negLogInterference_mono {Ω Θ : History X}
    (hpos : ∀ m, 0 < r.stepFidelity Ω Θ m) :
    Monotone (r.negLogInterference Ω Θ) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [r.negLogInterference_eq_sum Ω Θ (fun m _ ↦ hpos m),
    r.negLogInterference_eq_sum Ω Θ (fun m _ ↦ hpos m), Finset.sum_range_succ]
  have hlog : Real.log (r.stepFidelity Ω Θ N) ≤ 0 :=
    Real.log_nonpos (hpos N).le (r.stepFidelity_le_one Ω Θ N)
  linarith

/-- For a decohering pair of histories with positive per-step fidelities, the negative
log-interference diverges to $+\infty$ as $N \to \infty$. -/
theorem tendsto_negLogInterference_atTop {Ω Θ : History X}
    (hpos : ∀ m, 0 < r.stepFidelity Ω Θ m) (hnot : ¬ r.MergerEquiv Ω Θ) :
    Tendsto (r.negLogInterference Ω Θ) atTop atTop := by
  rw [r.mergerEquiv_iff] at hnot
  have hsum_top : Tendsto (r.accumulatedDefect Ω Θ) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (r.stepDefect_nonneg Ω Θ)).mp hnot).congr
      fun N ↦ (r.accumulatedDefect_def Ω Θ N).symm
  refine tendsto_atTop_mono (fun N ↦ ?_) hsum_top
  exact r.accumulatedDefect_le_negLogInterference Ω Θ (fun m _ ↦ hpos m)

private lemma posLog_negLogInterference_div_log_le {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m) {N : ℕ} (hN : 2 ≤ N) :
    posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ) ≤
      posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ) +
        Real.log (max 1 (masterKappa c)) / Real.log (N : ℝ) := by
  let K : ℝ := max 1 (masterKappa c)
  have hK : 1 ≤ K := le_max_left 1 _
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨hlow, hhigh⟩ := r.master_estimate_lower_log Ω Θ (N := N) hc (fun m _ ↦ hF m)
  have hS_nn : 0 ≤ r.negLogInterference Ω Θ N :=
    (r.accumulatedDefect_nonneg Ω Θ N).trans hlow
  have hS_le : r.negLogInterference Ω Θ N ≤ K * r.accumulatedDefect Ω Θ N :=
    hhigh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (r.accumulatedDefect_nonneg Ω Θ N))
  have hposLog_le : posLog (r.negLogInterference Ω Θ N) ≤
      Real.log K + posLog (r.accumulatedDefect Ω Θ N) :=
    (posLog_mono_nonneg hS_nn hS_le).trans
      (posLog_mul_le_add_of_ge_one hK (r.accumulatedDefect_nonneg Ω Θ N))
  have hdiv := div_le_div_of_nonneg_right hposLog_le hlog_pos.le
  rw [add_div, add_comm] at hdiv
  exact hdiv

/-- Under a uniform positive lower bound $F_m \ge c > 0$ on per-step fidelities, the sequence
$(\log^+ S_N) / \log N$ is bounded above and cobounded below along `atTop`. -/
theorem posLog_negLogInterference_div_log_bdd {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)) ∧
    atTop.IsCoboundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)) := by
  let K : ℝ := max 1 (masterKappa c)
  have hK : 1 ≤ K := le_max_left 1 _
  obtain ⟨hu_bdd, _⟩ :=
    posLog_partialSum_div_log_bdd (r.stepDefect_nonneg Ω Θ) (r.stepDefect_le_one Ω Θ)
  rcases hu_bdd with ⟨B, hB⟩
  have hB' : ∀ᶠ N in atTop,
      posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ) ≤ B := by
    simpa [r.accumulatedDefect_def] using eventually_map.mp hB
  have hv_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)) := by
    refine ⟨B + Real.log K / Real.log 2, eventually_map.mpr ?_⟩
    filter_upwards [hB', eventually_ge_atTop 2] with N hBN hN
    have hdiv := r.posLog_negLogInterference_div_log_le hc hF hN
    have hlogK_div : Real.log K / Real.log (N : ℝ) ≤ Real.log K / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.log_nonneg hK) (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    linarith
  have hv_nonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ) :=
    eventually_atTop.mpr ⟨2, fun _ hN ↦
      div_nonneg (posLog_nonneg _) (Real.log_pos (by exact_mod_cast hN)).le⟩
  exact ⟨hv_bdd, isCoboundedUnder_le_of_eventually_le atTop hv_nonneg⟩

/-- Under a uniform positive lower bound $F_m \ge c > 0$ on per-step fidelities, the consistency
rate equals the polynomial growth exponent of the negative log-interference:
$$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
\limsup_{N \to \infty} \frac{\log^+ S_N}{\log N}.$$ -/
theorem consistencyRate_eq_limsup_posLog_negLogInterference {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m) :
    r.consistencyRate Ω Θ =
      limsup (fun N : ℕ ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)) atTop := by
  have hrate : r.consistencyRate Ω Θ =
      limsup (fun N : ℕ ↦ posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ)) atTop := by
    rw [r.consistencyRate_def]
    simpa [r.accumulatedDefect_def] using
      convergenceExponent_eq_limsup_posLog_partialSum
        (r.stepDefect_nonneg Ω Θ) ⟨1, r.stepDefect_le_one Ω Θ⟩
  rw [hrate]
  obtain ⟨hu_bdd, hu_cobdd⟩ :=
    posLog_partialSum_div_log_bdd (r.stepDefect_nonneg Ω Θ) (r.stepDefect_le_one Ω Θ)
  have hu_bdd' : atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ)) := by
    simpa [r.accumulatedDefect_def] using hu_bdd
  have hu_cobdd' : atTop.IsCoboundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ)) := by
    simpa [r.accumulatedDefect_def] using hu_cobdd
  symm
  refine limsup_eq_of_tendsto_sub_zero hu_bdd' hu_cobdd' ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_log_natCast (Real.log (max 1 (masterKappa c)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hlow := (r.master_estimate_lower_log Ω Θ (N := N) hc (fun m _ ↦ hF m)).1
    have hmono := posLog_mono_nonneg (r.accumulatedDefect_nonneg Ω Θ N) hlow
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hmono hlog_pos.le)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    linarith [r.posLog_negLogInterference_div_log_le hc hF hN]

/-- Eventual polynomial upper bound on the negative log-interference: if $\inf_m F_m \ge c > 0$
and $\varepsilon > 0$, then $S_N \le N^{\delta + \varepsilon}$ for all sufficiently large $N$. -/
theorem eventually_negLogInterference_le_rpow {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      r.negLogInterference Ω Θ N ≤ (N : ℝ) ^ (r.consistencyRate Ω Θ + ε) := by
  set v : ℕ → ℝ := fun N ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)
  have hlim : r.consistencyRate Ω Θ = limsup v atTop :=
    r.consistencyRate_eq_limsup_posLog_negLogInterference hc hF
  have hv_bdd : atTop.IsBoundedUnder (· ≤ ·) v :=
    (r.posLog_negLogInterference_div_log_bdd hc hF).1
  have hev_lt : ∀ᶠ N : ℕ in atTop, v N < r.consistencyRate Ω Θ + ε := by
    have hlt : limsup v atTop < r.consistencyRate Ω Θ + ε := by
      rw [← hlim]
      exact lt_add_of_pos_right _ hε
    exact eventually_lt_of_limsup_lt hlt hv_bdd
  filter_upwards [hev_lt, eventually_ge_atTop 2] with N hvN hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  rcases le_or_gt (r.negLogInterference Ω Θ N) 0 with hS_nonpos | hS_pos
  · exact hS_nonpos.trans (Real.rpow_nonneg hN_pos.le _)
  · have hlog_le : Real.log (r.negLogInterference Ω Θ N) ≤
        Real.log ((N : ℝ) ^ (r.consistencyRate Ω Θ + ε)) := by
      rw [Real.log_rpow hN_pos]
      have h1 : Real.log (r.negLogInterference Ω Θ N) ≤ posLog (r.negLogInterference Ω Θ N) :=
        by rw [posLog_def]; exact le_max_right 0 _
      have h2 : posLog (r.negLogInterference Ω Θ N) ≤
          (r.consistencyRate Ω Θ + ε) * Real.log (N : ℝ) :=
        ((div_lt_iff₀ hlog_pos).mp hvN).le
      exact h1.trans h2
    exact (Real.log_le_log_iff hS_pos (Real.rpow_pos_of_pos hN_pos _)).mp hlog_le

/-- Subsequential polynomial lower bound on the negative log-interference for a decohering pair:
if $\inf_m F_m \ge c > 0$, $\sum_m b_m = \infty$, and $\varepsilon > 0$, then
$S_N \ge N^{\delta - \varepsilon}$ infinitely often. -/
theorem frequently_rpow_le_negLogInterference {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hnot : ¬ r.MergerEquiv Ω Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (r.consistencyRate Ω Θ - ε) ≤ r.negLogInterference Ω Θ N := by
  have hS_top : Tendsto (r.negLogInterference Ω Θ) atTop atTop :=
    r.tendsto_negLogInterference_atTop (fun m ↦ hc.trans_le (hF m)) hnot
  by_contra hfreq
  rw [not_frequently] at hfreq
  push Not at hfreq
  set v : ℕ → ℝ := fun N ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)
  have hlim : r.consistencyRate Ω Θ = limsup v atTop :=
    r.consistencyRate_eq_limsup_posLog_negLogInterference hc hF
  have hv_cobdd : atTop.IsCoboundedUnder (· ≤ ·) v :=
    (r.posLog_negLogInterference_div_log_bdd hc hF).2
  have hv_le : ∀ᶠ N : ℕ in atTop, v N ≤ max 0 (r.consistencyRate Ω Θ - ε) := by
    filter_upwards [hfreq, hS_top.eventually_ge_atTop 1, eventually_ge_atTop 2] with N hlt hS1 hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
    have hS_pos : 0 < r.negLogInterference Ω Θ N := lt_of_lt_of_le zero_lt_one hS1
    have hposLog_eq : posLog (r.negLogInterference Ω Θ N) =
        Real.log (r.negLogInterference Ω Θ N) := by
      rw [posLog_def]
      exact max_eq_right (Real.log_nonneg hS1)
    dsimp [v]
    rw [hposLog_eq, div_le_iff₀ hlog_pos]
    have hlog_lt : Real.log (r.negLogInterference Ω Θ N) ≤
        (r.consistencyRate Ω Θ - ε) * Real.log (N : ℝ) := by
      rw [← Real.log_rpow hN_pos]
      exact Real.log_le_log hS_pos hlt.le
    exact hlog_lt.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) hlog_pos.le)
  have hlimsup_le : r.consistencyRate Ω Θ ≤ max 0 (r.consistencyRate Ω Θ - ε) :=
    hlim.trans_le (limsup_le_of_le hv_cobdd hv_le)
  rcases le_max_iff.mp hlimsup_le with h0 | hsub
  · have hrate_zero : r.consistencyRate Ω Θ = 0 :=
      le_antisymm h0 (r.consistencyRate_nonneg Ω Θ)
    have hev_ge_one : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (r.consistencyRate Ω Θ - ε) ≤ r.negLogInterference Ω Θ N := by
      filter_upwards [hS_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hS1 hN1
      have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hrpow_le : (N : ℝ) ^ (r.consistencyRate Ω Θ - ε) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge_one (by linarith)
      exact hrpow_le.trans hS1
    rcases eventually_atTop.mp (hev_ge_one.and hfreq) with ⟨N, hN⟩
    have := hN N le_rfl
    linarith [this.1, this.2]
  · linarith

/-- Equivalence between the consistency rate $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = d$
and the two-sided polynomial growth bounds on $S_N$ for a decohering pair with
$\inf_m F_m \ge c > 0$: $\delta = d$ if and only if for every $\varepsilon > 0$,
$S_N \le N^{d + \varepsilon}$ eventually and $S_N \ge N^{d - \varepsilon}$ infinitely often. -/
theorem consistencyRate_eq_iff_rpow_bounds {Ω Θ : History X} {c d : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hnot : ¬ r.MergerEquiv Ω Θ) :
    r.consistencyRate Ω Θ = d ↔
      ∀ ε : ℝ, 0 < ε →
        (∀ᶠ N : ℕ in atTop, r.negLogInterference Ω Θ N ≤ (N : ℝ) ^ (d + ε)) ∧
          (∃ᶠ N : ℕ in atTop, (N : ℝ) ^ (d - ε) ≤ r.negLogInterference Ω Θ N) := by
  refine ⟨?_, fun hbounds ↦ ?_⟩
  · rintro rfl ε hε
    exact ⟨r.eventually_negLogInterference_le_rpow hc hF hε,
      r.frequently_rpow_le_negLogInterference hc hF hnot hε⟩
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_contra hgt
      push Not at hgt
      set η := (r.consistencyRate Ω Θ - (d + ε)) / 2
      have hη : 0 < η := by dsimp [η]; linarith
      have hev_up := (hbounds ε hε).1
      have hfreq_low := r.frequently_rpow_le_negLogInterference hc hF hnot hη
      have hev_lt : ∀ᶠ N : ℕ in atTop,
          r.negLogInterference Ω Θ N < (N : ℝ) ^ (r.consistencyRate Ω Θ - η) := by
        filter_upwards [hev_up, eventually_ge_atTop 2] with N hN hN2
        have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
        have hexp_lt : d + ε < r.consistencyRate Ω Θ - η := by dsimp [η]; linarith
        exact hN.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN_gt_one hexp_lt)
      exact hfreq_low (hev_lt.mono fun _ h ↦ not_le.mpr h)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_contra hlt
      push Not at hlt
      set η := (d - (r.consistencyRate Ω Θ + ε)) / 2
      have hη : 0 < η := by dsimp [η]; linarith
      have hev_up := r.eventually_negLogInterference_le_rpow hc hF hε
      have hfreq_low := (hbounds η hη).2
      have hev_lt : ∀ᶠ N : ℕ in atTop,
          r.negLogInterference Ω Θ N < (N : ℝ) ^ (d - η) := by
        filter_upwards [hev_up, eventually_ge_atTop 2] with N hN hN2
        have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
        have hexp_lt : r.consistencyRate Ω Θ + ε < d - η := by dsimp [η]; linarith
        exact hN.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN_gt_one hexp_lt)
      exact hfreq_low (hev_lt.mono fun _ h ↦ not_le.mpr h)

/-- The consistency rate always lies in $[0, 1]$. -/
theorem consistencyRate_mem_Icc (Ω Θ : History X) :
    r.consistencyRate Ω Θ ∈ Icc 0 1 :=
  ⟨r.consistencyRate_nonneg Ω Θ, r.consistencyRate_le_one Ω Θ⟩

end RecordFamily

end Papers.arxiv_2609_37375
