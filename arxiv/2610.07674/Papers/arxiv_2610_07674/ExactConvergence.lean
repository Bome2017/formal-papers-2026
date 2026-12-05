module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, Saleh Kemal, John S.
   Baras, Calin Belta, "Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence",
   arXiv:2610.07674 (v1), https://arxiv.org/abs/2610.07674v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07674.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Exact-Prediction Target-Set Convergence

This module formalizes Theorem 1 and its physical-time and intersample-excursion corollaries
from Section 3.3 (`sec:exact-convergence`) of Enwerem, Kemal, Baras, and Belta
(`arXiv:2610.07674v1`).

## Main declarations

- `IsClosedLoopAdmissible.isAlmostSupermartingale`: connects the augmented Lyapunov-plus-budget
  process $W_k = V(s_k) + B_k$ to `MeasureTheory.IsAlmostSupermartingale` with dissipation
  $D_k = c V(s_k)$.
- `IsClosedLoopAdmissible.sum_expectation_le`, `IsClosedLoopAdmissible.summable_expectation_V`,
  `IsClosedLoopAdmissible.tsum_expectation_V_le`: finite-horizon and infinite-series expectation
  bounds $c \sum_{k=0}^{N-1} \mathbb{E} V(s_k) \le \mathbb{E} V(s_0) + B_0$.
- `IsClosedLoopAdmissible.lintegral_tsum_V_le`, `IsClosedLoopAdmissible.ae_summable_V`,
  `IsClosedLoopAdmissible.ae_tendsto_V_zero`, `IsClosedLoopAdmissible.tendsto_expectation_V_zero`,
  `IsClosedLoopAdmissible.ae_tendsto_infDist_zero`: monotone-convergence series bound, almost-sure
  and mean convergence $V(s_k) \to 0$, and almost-sure target-set distance convergence
  $d_{\mathcal{A}}(s_k) \to 0$.
- `entryTime`, `IsClosedLoopAdmissible.ae_entryTime_lt_top`,
  `IsClosedLoopAdmissible.expectation_entryTime_le`: first entry time
  $T_r = \inf\{k \ge 0 : d_{\mathcal{A}}(s_k) \le r\}$, its almost-sure finiteness, and the
  expected neighborhood-entry bound $\mathbb{E} T_r \le (\mathbb{E} V(s_0) + B_0)/(c \alpha_1(r))$.
- `physicalTime`, `IsClosedLoopAdmissible.expectation_physicalEntryTime_le`,
  `IsClosedLoopAdmissible.ae_tendsto_intersample_excursion_zero`: physical entry-time expectation
  bound $\mathbb{E}[t_{T_r}] \le h_+ \mathbb{E}[T_r]$ and continuous-time intersample excursion
  convergence.

## Source correspondence

- `main_arxiv.tex`: `IsClosedLoopAdmissible.isAlmostSupermartingale`.
- `main_arxiv.tex`:
  `IsClosedLoopAdmissible.expectation_W_succ_add_le`, `IsClosedLoopAdmissible.sum_expectation_le`,
  `IsClosedLoopAdmissible.summable_expectation_V`, `IsClosedLoopAdmissible.tsum_expectation_V_le`,
  `IsClosedLoopAdmissible.lintegral_tsum_V_le`, `IsClosedLoopAdmissible.ae_summable_V`,
  `IsClosedLoopAdmissible.ae_tendsto_V_zero`, `IsClosedLoopAdmissible.tendsto_expectation_V_zero`,
  `IsClosedLoopAdmissible.ae_tendsto_infDist_zero`.
- `main_arxiv.tex`: `entryTime`,
  `IsClosedLoopAdmissible.ae_entryTime_lt_top`, `IsClosedLoopAdmissible.expectation_entryTime_le`.
- `main_arxiv.tex`: `physicalTime`,
  `IsClosedLoopAdmissible.expectation_physicalEntryTime_le`,
  `IsClosedLoopAdmissible.ae_tendsto_intersample_excursion_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07674

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

section AlmostSupermartingaleLink

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
  {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}

/-- On every sample path $\omega$, the remaining slack budget $B_k(\omega)$ equals
`slackBudget B₀ (fun j ↦ ε j ω) k`. -/
lemma IsClosedLoopAdmissible.B_eq_slackBudget
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (k : ℕ) (ω : Ω) :
    B k ω = slackBudget B₀ (fun j ↦ ε j ω) k := by
  induction k with
  | zero => rw [h.B_zero, slackBudget_zero]
  | succ k ih => rw [h.B_succ, slackBudget_succ, ih]

/-- On every sample path $\omega$, the consumed slack sequence $(\varepsilon_k(\omega))_{k \ge 0}$
is summable with $\sum_{k=0}^\infty \varepsilon_k(\omega) \le B_0$. -/
lemma IsClosedLoopAdmissible.summable_ε
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (ω : Ω) :
    Summable (fun k ↦ ε k ω) := by
  refine (summable_slack_of_budget h.B₀_nonneg (fun k ↦ h.ε_nonneg k ω) (fun k ↦ ?_)).1
  rw [← h.B_eq_slackBudget k ω]
  exact h.ε_le_B k ω

/-- On every sample path $\omega$, the consumed slack satisfies $\varepsilon_k(\omega) \to 0$ as
$k \to \infty$. -/
lemma IsClosedLoopAdmissible.tendsto_ε_zero
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (ω : Ω) :
    Tendsto (fun k ↦ ε k ω) atTop (nhds 0) :=
  (h.summable_ε ω).tendsto_atTop_zero

/-- For $W_k = V(s_k) + B_k$, closed-loop admissibility makes $(W_k, 0, c V(s_k), 0)$ a
Robbins–Siegmund almost-supermartingale quadruple (`MeasureTheory.IsAlmostSupermartingale`). -/
theorem IsClosedLoopAdmissible.isAlmostSupermartingale [IsFiniteMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    MeasureTheory.IsAlmostSupermartingale
      (fun k ω ↦ V (s k ω) + B k ω) 0 (fun k ω ↦ c * V (s k ω)) 0 ℱ ℙ := by
  rw [MeasureTheory.isAlmostSupermartingale_iff]
  refine ⟨fun k ↦ (h.adapted_V k).add (h.adapted_B k),
    stronglyAdapted_zero ℝ ℱ,
    fun k ↦ (h.adapted_V k).const_mul c,
    stronglyAdapted_zero ℝ ℱ,
    fun k ↦ (h.integrable_V k).add (h.integrable_B k),
    fun k ↦ Eventually.of_forall (h.W_nonneg k),
    fun _ ↦ EventuallyLE.rfl,
    fun k ↦ Eventually.of_forall fun ω ↦ mul_nonneg h.c_pos.le (h.V_nonneg (s k ω)),
    fun _ ↦ EventuallyLE.rfl,
    fun k ↦ ?_⟩
  filter_upwards [h.condExp_W_le k] with ω hω
  simpa only [Pi.zero_apply, add_zero, one_mul] using hω

end AlmostSupermartingaleLink

section ExpectationBounds

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
  {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}

/-- One-step expectation descent inequality:
$\mathbb{E}[W_{k+1}] + c \mathbb{E}[V(s_k)] \le \mathbb{E}[W_k]$ where $W_k = V(s_k) + B_k$. -/
theorem IsClosedLoopAdmissible.expectation_W_succ_add_le [IsFiniteMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (k : ℕ) :
    ∫ ω, (V (s (k + 1) ω) + B (k + 1) ω) ∂ℙ + c * ∫ ω, V (s k ω) ∂ℙ ≤
      ∫ ω, (V (s k ω) + B k ω) ∂ℙ := by
  have hW_int : Integrable (fun ω ↦ V (s k ω) + B k ω) ℙ :=
    (h.integrable_V k).add (h.integrable_B k)
  have hV_int : Integrable (fun ω ↦ V (s k ω)) ℙ := h.integrable_V k
  have hmono :
      ∫ ω, ℙ[fun ω' ↦ V (s (k + 1) ω') + B (k + 1) ω' | ℱ k] ω ∂ℙ ≤
        ∫ ω, (V (s k ω) + B k ω - c * V (s k ω)) ∂ℙ :=
    integral_mono_ae integrable_condExp (hW_int.sub (hV_int.const_mul c)) (h.condExp_W_le k)
  rw [integral_condExp (ℱ.le k), integral_sub hW_int (hV_int.const_mul c),
    integral_const_mul] at hmono
  linarith

/-- Telescoping expectation inequality over $N$ steps:
$\mathbb{E}[W_N] + c \sum_{k=0}^{N-1} \mathbb{E}[V(s_k)] \le \mathbb{E}[W_0]$. -/
lemma IsClosedLoopAdmissible.expectation_W_add_sum_le [IsFiniteMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (N : ℕ) :
    ∫ ω, (V (s N ω) + B N ω) ∂ℙ + c * ∑ k ∈ Finset.range N, ∫ ω, V (s k ω) ∂ℙ ≤
      ∫ ω, (V (s 0 ω) + B 0 ω) ∂ℙ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep := h.expectation_W_succ_add_le N
    linarith

/-- Finite-horizon expectation bound (`eq:bound`): for every $N \ge 0$,
$c \sum_{k=0}^{N-1} \mathbb{E}[V(s_k)] \le \mathbb{E}[V(s_0)] + B_0$. -/
theorem IsClosedLoopAdmissible.sum_expectation_le [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (N : ℕ) :
    c * ∑ k ∈ Finset.range N, ∫ ω, V (s k ω) ∂ℙ ≤ ∫ ω, V (s 0 ω) ∂ℙ + B₀ := by
  have hWN : 0 ≤ ∫ ω, (V (s N ω) + B N ω) ∂ℙ := integral_nonneg (h.W_nonneg N)
  have htel := h.expectation_W_add_sum_le N
  have hW0 : ∫ ω, (V (s 0 ω) + B 0 ω) ∂ℙ = ∫ ω, V (s 0 ω) ∂ℙ + B₀ := by
    have heq : (fun ω ↦ V (s 0 ω) + B 0 ω) = fun ω ↦ V (s 0 ω) + B₀ :=
      funext fun ω ↦ by rw [h.B_zero]
    rw [heq, integral_add (h.integrable_V 0) (integrable_const B₀), integral_const]
    simp
  linarith

/-- The sequence of expected progress values $(\mathbb{E}[V(s_k)])_{k \ge 0}$ is summable. -/
theorem IsClosedLoopAdmissible.summable_expectation_V [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    Summable (fun k ↦ ∫ ω, V (s k ω) ∂ℙ) := by
  refine summable_of_sum_range_le
    (fun k ↦ integral_nonneg fun ω ↦ h.V_nonneg (s k ω))
    (c := (∫ ω, V (s 0 ω) ∂ℙ + B₀) / c) fun N ↦ ?_
  rw [le_div_iff₀' h.c_pos]
  exact h.sum_expectation_le N

/-- The infinite sum of expected progress values satisfies
$\sum_{k=0}^\infty \mathbb{E}[V(s_k)] \le (\mathbb{E}[V(s_0)] + B_0)/c$. -/
theorem IsClosedLoopAdmissible.tsum_expectation_V_le [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    ∑' k, ∫ ω, V (s k ω) ∂ℙ ≤ (∫ ω, V (s 0 ω) ∂ℙ + B₀) / c := by
  refine h.summable_expectation_V.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [le_div_iff₀' h.c_pos]
  exact h.sum_expectation_le N

end ExpectationBounds

section AlmostSureAndMeanConvergence

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
  {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}

/-- Monotone convergence Lebesgue integral bound:
$\int^- \sum_{k=0}^\infty V(s_k)\,d\mathbb{P} \le (\mathbb{E}[V(s_0)] + B_0)/c$. -/
theorem IsClosedLoopAdmissible.lintegral_tsum_V_le [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    ∫⁻ ω, ∑' k, ENNReal.ofReal (V (s k ω)) ∂ℙ ≤
      ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀) / c) := by
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (V (s k ω))) ℙ :=
    fun k ↦ (h.integrable_V k).aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hmeas]
  have heq : (fun k ↦ ∫⁻ ω, ENNReal.ofReal (V (s k ω)) ∂ℙ) =
      fun k ↦ ENNReal.ofReal (∫ ω, V (s k ω) ∂ℙ) :=
    funext fun k ↦ (ofReal_integral_eq_lintegral_ofReal (h.integrable_V k)
      (Eventually.of_forall fun ω ↦ h.V_nonneg (s k ω))).symm
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ integral_nonneg fun ω ↦ h.V_nonneg (s k ω)) h.summable_expectation_V]
  exact ENNReal.ofReal_le_ofReal h.tsum_expectation_V_le

/-- Almost surely, the nonnegative series $\sum_{k=0}^\infty V(s_k(\omega))$ converges. -/
theorem IsClosedLoopAdmissible.ae_summable_V [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    ∀ᵐ ω ∂ℙ, Summable (fun k ↦ V (s k ω)) :=
  MeasureTheory.ae_summable_of_nonneg_of_summable_integral h.integrable_V
    (fun k ↦ Eventually.of_forall fun ω ↦ h.V_nonneg (s k ω)) h.summable_expectation_V

/-- Almost-sure convergence of the progress function: $V(s_k) \to 0$ almost surely (`thm:exact`). -/
theorem IsClosedLoopAdmissible.ae_tendsto_V_zero [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ V (s k ω)) atTop (nhds 0) := by
  filter_upwards [h.ae_summable_V] with ω hω using hω.tendsto_atTop_zero

/-- Mean convergence of the progress function: $\mathbb{E}[V(s_k)] \to 0$ (`thm:exact`). -/
theorem IsClosedLoopAdmissible.tendsto_expectation_V_zero [IsProbabilityMeasure ℙ]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) :
    Tendsto (fun k ↦ ∫ ω, V (s k ω) ∂ℙ) atTop (nhds 0) :=
  h.summable_expectation_V.tendsto_atTop_zero

/-- Almost-sure target-set distance convergence (`thm:exact`): under `IsTargetProgress`,
$d_{\mathcal{A}}(s_k) \to 0$ almost surely. -/
theorem IsClosedLoopAdmissible.ae_tendsto_infDist_zero
    [PseudoMetricSpace S] [MeasurableSpace S] [IsProbabilityMeasure ℙ]
    {A : Set S} {α₁ α₂ : ℝ → ℝ}
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ Metric.infDist (s k ω) A) atTop (nhds 0) := by
  filter_upwards [h.ae_tendsto_V_zero] with ω hω
  have hα₁_tendsto : Tendsto (fun k ↦ α₁ (Metric.infDist (s k ω) A)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
      (fun _ ↦ hA.classKInf_left.isClassK.nonneg Metric.infDist_nonneg)
      (fun k ↦ hA.lower_comparison (s k ω))
  exact tendsto_zero_of_isClassKInf_tendsto_zero hA.classKInf_left
    (fun _ ↦ Metric.infDist_nonneg) hα₁_tendsto

end AlmostSureAndMeanConvergence

section NeighborhoodEntryTime

variable {Ω S : Type*} [PseudoMetricSpace S] {m₀ : MeasurableSpace Ω}

/-- First entry time $T_r = \inf\{k \ge 0 : d_{\mathcal{A}}(s_k) \le r\}$ into the closed
$r$-neighborhood of $\mathcal{A}$, defined via `MeasureTheory.hittingAfter`. -/
@[expose]
noncomputable def entryTime (A : Set S) (r : ℝ) (s : ℕ → Ω → S) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun k ω ↦ Metric.infDist (s k ω) A) (Set.Iic r) 0

lemma entryTime_def (A : Set S) (r : ℝ) (s : ℕ → Ω → S) :
    entryTime A r s =
      MeasureTheory.hittingAfter (fun k ω ↦ Metric.infDist (s k ω) A) (Set.Iic r) 0 :=
  rfl

@[simp]
lemma entryTime_eq_top_iff (A : Set S) (r : ℝ) (s : ℕ → Ω → S) (ω : Ω) :
    entryTime A r s ω = ⊤ ↔ ∀ k, r < Metric.infDist (s k ω) A := by
  simp [entryTime, MeasureTheory.hittingAfter_eq_top_iff]

/-- Strictly before the $r$-neighborhood entry time, $d_{\mathcal{A}}(s_k(\omega)) > r$. -/
lemma lt_infDist_of_lt_entryTime (A : Set S) (r : ℝ) (s : ℕ → Ω → S) {ω : Ω} {k : ℕ}
    (hk : k < (entryTime A r s ω).untopD 0) :
    r < Metric.infDist (s k ω) A := by
  cases hτ : entryTime A r s ω with
  | top => rw [hτ] at hk; simp at hk
  | coe m =>
    rw [hτ] at hk
    simp only [WithTop.untopD_coe] at hk
    have hlt : (k : WithTop ℕ) < entryTime A r s ω := by
      rw [hτ]
      exact WithTop.coe_lt_coe.mpr hk
    have hnotMem := MeasureTheory.notMem_of_lt_hittingAfter hlt (Nat.zero_le k)
    simp only [Set.mem_Iic] at hnotMem
    exact lt_of_not_ge hnotMem

/-- Summing $V(s_k)$ over $k < T_r(\omega)$ yields the lower bound
$T_r(\omega) \alpha_1(r) \le \sum_{k < T_r(\omega)} V(s_k(\omega))$. -/
lemma IsTargetProgress.le_sum_V_of_lt_entryTime [MeasurableSpace S]
    {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (hA : IsTargetProgress A V α₁ α₂) {r : ℝ} (hr : 0 ≤ r) (s : ℕ → Ω → S) (ω : Ω) :
    (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) * α₁ r ≤
      ∑ k ∈ Finset.range ((entryTime A r s ω).untopD 0), V (s k ω) := by
  calc
    (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) * α₁ r =
        ∑ _ ∈ Finset.range ((entryTime A r s ω).untopD 0), α₁ r := by simp
    _ ≤ ∑ k ∈ Finset.range ((entryTime A r s ω).untopD 0), V (s k ω) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact hA.lower_bound_of_lt_infDist hr (lt_infDist_of_lt_entryTime A r s hk)

/-- Measurability of `entryTime A r s` when the state process slices $s_k$ are measurable. -/
lemma measurable_entryTime [MeasurableSpace S] [OpensMeasurableSpace S]
    (A : Set S) (r : ℝ) {s : ℕ → Ω → S} (hs : ∀ k, Measurable (s k)) :
    Measurable (entryTime A r s) := by
  have hle_meas : ∀ n : ℕ, MeasurableSet {ω | entryTime A r s ω ≤ (n : WithTop ℕ)} := by
    intro n
    have heq : {ω | entryTime A r s ω ≤ (n : WithTop ℕ)} =
        ⋃ j ∈ Finset.range (n + 1), {ω | Metric.infDist (s j ω) A ≤ r} := by
      ext ω
      simp only [Set.mem_ofPred_eq, entryTime, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        exists_prop]
      exact MeasureTheory.hittingAfter_bot_le_iff
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
    exact measurableSet_le
      ((Metric.continuous_infDist_pt A).measurable.comp (hs j)) measurable_const
  have hsingle : ∀ x : WithTop ℕ, MeasurableSet (entryTime A r s ⁻¹' {x}) := by
    intro x
    cases x with
    | top =>
      convert MeasurableSet.compl (MeasurableSet.iUnion hle_meas) using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      cases hτ : entryTime A r s ω with
      | top => exact ⟨fun _ _ h ↦ (by cases h), fun _ ↦ rfl⟩
      | coe n => exact ⟨fun h ↦ (by cases h), fun hall ↦ absurd le_rfl (hall n)⟩
    | coe n =>
      cases n with
      | zero =>
        convert hle_meas 0 using 1
        ext ω; simp
      | succ m =>
        convert (hle_meas (m + 1)).diff (hle_meas m) using 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases hτ : entryTime A r s ω with
        | top => exact ⟨fun h ↦ (by cases h), fun ⟨h, _⟩ ↦ (by cases h)⟩
        | coe k =>
          refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
          · cases h
            exact ⟨le_rfl, fun hlt ↦ Nat.not_succ_le_self m (WithTop.coe_le_coe.mp hlt)⟩
          · have hk1 : k ≤ m + 1 := WithTop.coe_le_coe.mp h1
            have hk2 : ¬ k ≤ m := fun hkm ↦ h2 (WithTop.coe_le_coe.mpr hkm)
            have hkeq : k = m + 1 := by omega
            subst hkeq; rfl
  intro E _
  have hE : entryTime A r s ⁻¹' E = ⋃ x ∈ E, entryTime A r s ⁻¹' {x} := by ext ω; simp
  rw [hE]
  exact MeasurableSet.biUnion E.to_countable fun x _ ↦ hsingle x

/-- Measurability of `(entryTime A r s ω).untopD 0` when $s_k$ is measurable for each $k$. -/
lemma measurable_entryTime_untopD [MeasurableSpace S] [OpensMeasurableSpace S]
    (A : Set S) (r : ℝ) {s : ℕ → Ω → S} (hs : ∀ k, Measurable (s k)) :
    Measurable (fun ω ↦ (entryTime A r s ω).untopD 0) :=
  (measurable_of_countable (fun x : WithTop ℕ ↦ x.untopD 0)).comp (measurable_entryTime A r hs)

section EntryTimeBounds

variable [MeasurableSpace S] {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
  {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
  {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}

/-- For every $r > 0$, the neighborhood entry time $T_r$ is almost surely finite. -/
theorem IsClosedLoopAdmissible.ae_entryTime_lt_top
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂ℙ, entryTime A r s ω < ⊤ := by
  filter_upwards [h.ae_tendsto_infDist_zero hA] with ω hω
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω.eventually (Iio_mem_nhds hr))
  have hmem : Metric.infDist (s N ω) A ∈ Set.Iic r := (hN N le_rfl).le
  exact lt_of_le_of_lt (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le N) hmem)
    (WithTop.coe_lt_top N)

/-- Lebesgue integral upper bound for the neighborhood entry time $T_r$. -/
theorem IsClosedLoopAdmissible.lintegral_entryTime_le
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ ≤
      ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀) / (c * α₁ r)) := by
  have hα₁_pos : 0 < α₁ r := hA.classKInf_left.isClassK.pos hr
  have hpt : ∀ ω,
      ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) * ENNReal.ofReal (α₁ r) ≤
        ∑' k, ENNReal.ofReal (V (s k ω)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    calc
      ENNReal.ofReal ((((entryTime A r s ω).untopD 0 : ℕ) : ℝ) * α₁ r) ≤
          ENNReal.ofReal (∑ k ∈ Finset.range ((entryTime A r s ω).untopD 0), V (s k ω)) :=
        ENNReal.ofReal_le_ofReal (hA.le_sum_V_of_lt_entryTime hr.le s ω)
      _ = ∑ k ∈ Finset.range ((entryTime A r s ω).untopD 0), ENNReal.ofReal (V (s k ω)) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h.V_nonneg (s k ω)
      _ ≤ ∑' k, ENNReal.ofReal (V (s k ω)) := sum_le_tsum _
  have hlint_mul :
      (∫⁻ ω, ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ) * ENNReal.ofReal (α₁ r) ≤
        ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀) / c) := by
    rw [← lintegral_mul_const']
    · exact (lintegral_mono hpt).trans h.lintegral_tsum_V_le
    · exact ENNReal.ofReal_ne_top
  have hdiv :
      ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀) / c) / ENNReal.ofReal (α₁ r) =
        ENNReal.ofReal ((∫ ω, V (s 0 ω) ∂ℙ + B₀) / (c * α₁ r)) := by
    rw [← ENNReal.ofReal_div_of_pos hα₁_pos, div_div]
  rw [← hdiv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hα₁_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  exact hlint_mul

/-- Integrability of the neighborhood entry time `(entryTime A r s ω).untopD 0` for $r > 0$. -/
theorem IsClosedLoopAdmissible.integrable_entryTime [OpensMeasurableSpace S]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    (hs : ∀ k, Measurable (s k)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ (((entryTime A r s ω).untopD 0 : ℕ) : ℝ)) ℙ := by
  have hmeas : Measurable (fun ω ↦ (((entryTime A r s ω).untopD 0 : ℕ) : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_entryTime_untopD A r hs)
  have hlt : ∫⁻ ω, ‖(((entryTime A r s ω).untopD 0 : ℕ) : ℝ)‖ₑ ∂ℙ < ⊤ := by
    have heq : (fun ω ↦ ‖(((entryTime A r s ω).untopD 0 : ℕ) : ℝ)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) :=
      funext fun ω ↦ Real.eNorm_eq_ofReal (Nat.cast_nonneg _)
    rw [heq]
    exact lt_of_le_of_lt (h.lintegral_entryTime_le hA hr) ENNReal.ofReal_lt_top
  exact ⟨hmeas.aestronglyMeasurable, hlt⟩

/-- Expected neighborhood-entry time bound (`eq:entry`): for $r > 0$,
$\mathbb{E}[T_r] \le (\mathbb{E}[V(s_0)] + B_0)/(c \alpha_1(r))$. -/
theorem IsClosedLoopAdmissible.expectation_entryTime_le [OpensMeasurableSpace S]
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    (hs : ∀ k, Measurable (s k)) {r : ℝ} (hr : 0 < r) :
    ∫ ω, (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ ≤
      (∫ ω, V (s 0 ω) ∂ℙ + B₀) / (c * α₁ r) := by
  have hint := h.integrable_entryTime hA hs hr
  have hnonneg : 0 ≤ᵐ[ℙ] fun ω ↦ (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) :=
    Eventually.of_forall fun ω ↦ Nat.cast_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg
    (add_nonneg (integral_nonneg fun ω ↦ h.V_nonneg (s 0 ω)) h.B₀_nonneg)
    (mul_nonneg h.c_pos.le (hA.classKInf_left.isClassK.pos hr).le))]
  rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact h.lintegral_entryTime_le hA hr

end EntryTimeBounds

end NeighborhoodEntryTime

section PhysicalTimeAndExcursions

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω}

/-- Elapsed physical time $t_k(\omega) = \sum_{j=0}^{k-1} h_j(\omega)$ at decision $k$. -/
def physicalTime (h : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, h j ω

@[simp]
lemma physicalTime_zero (h : ℕ → Ω → ℝ) (ω : Ω) : physicalTime h 0 ω = 0 := by
  simp [physicalTime]

lemma physicalTime_succ (h : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    physicalTime h (k + 1) ω = physicalTime h k ω + h k ω := by
  simp [physicalTime, Finset.sum_range_succ]

lemma physicalTime_nonneg {h : ℕ → Ω → ℝ} {ω : Ω} (hh : ∀ j, 0 ≤ h j ω) (k : ℕ) :
    0 ≤ physicalTime h k ω :=
  Finset.sum_nonneg fun j _ ↦ hh j

lemma physicalTime_le_mul {h : ℕ → Ω → ℝ} {hmax : ℝ} {ω : Ω} (hh : ∀ j, h j ω ≤ hmax) (k : ℕ) :
    physicalTime h k ω ≤ hmax * (k : ℝ) := by
  calc
    physicalTime h k ω = ∑ j ∈ Finset.range k, h j ω := rfl
    _ ≤ ∑ _ ∈ Finset.range k, hmax := Finset.sum_le_sum fun j _ ↦ hh j
    _ = hmax * (k : ℝ) := by simp [mul_comm]

/-- Measurability of `ω ↦ physicalTime h (τ ω) ω` when each step duration $h_j$ and the discrete
time $\tau : \Omega \to \mathbb{N}$ are measurable. -/
lemma measurable_physicalTime {h : ℕ → Ω → ℝ} (hh : ∀ j, Measurable (h j))
    {τ : Ω → ℕ} (hτ : Measurable τ) :
    Measurable (fun ω ↦ physicalTime h (τ ω) ω) := by
  intro E hE
  have heq : (fun ω ↦ physicalTime h (τ ω) ω) ⁻¹' E =
      ⋃ k : ℕ, {ω | τ ω = k} ∩ {ω | physicalTime h k ω ∈ E} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hk_meas : Measurable (physicalTime h k) :=
    Finset.measurable_fun_sum (Finset.range k) fun j _ ↦ hh j
  exact (hτ (measurableSet_singleton k)).inter (hk_meas hE)

section PhysicalEntryTime

variable [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
  {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
  {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}
  {dur : ℕ → Ω → ℝ} {hmax : ℝ}

/-- Integrability of the physical neighborhood-entry time $t_{T_r}$ under bounded step durations
$0 \le h_j \le h_+$ almost surely. -/
theorem IsClosedLoopAdmissible.integrable_physicalEntryTime
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    (hs : ∀ k, Measurable (s k)) {r : ℝ} (hr : 0 < r)
    (hdur_meas : ∀ j, Measurable (dur j))
    (hdur_bounds : ∀ j, ∀ᵐ ω ∂ℙ, 0 ≤ dur j ω ∧ dur j ω ≤ hmax) :
    Integrable (fun ω ↦ physicalTime dur ((entryTime A r s ω).untopD 0) ω) ℙ := by
  have hmeas := measurable_physicalTime hdur_meas (measurable_entryTime_untopD A r hs)
  have hdom : Integrable (fun ω ↦ hmax * (((entryTime A r s ω).untopD 0 : ℕ) : ℝ)) ℙ :=
    (h.integrable_entryTime hA hs hr).const_mul hmax
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hdur_bounds] with ω hω
  rw [Real.norm_of_nonneg (physicalTime_nonneg (fun j ↦ (hω j).1) _)]
  exact physicalTime_le_mul (fun j ↦ (hω j).2) _

/-- Expected physical neighborhood-entry time bound:
$\mathbb{E}[t_{T_r}] \le h_+ \mathbb{E}[T_r]$. -/
theorem IsClosedLoopAdmissible.expectation_physicalEntryTime_le
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    (hs : ∀ k, Measurable (s k)) {r : ℝ} (hr : 0 < r)
    (hdur_meas : ∀ j, Measurable (dur j))
    (hdur_bounds : ∀ j, ∀ᵐ ω ∂ℙ, 0 ≤ dur j ω ∧ dur j ω ≤ hmax) :
    ∫ ω, physicalTime dur ((entryTime A r s ω).untopD 0) ω ∂ℙ ≤
      hmax * ∫ ω, (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) ∂ℙ := by
  have hint := h.integrable_physicalEntryTime hA hs hr hdur_meas hdur_bounds
  have hdom : Integrable (fun ω ↦ hmax * (((entryTime A r s ω).untopD 0 : ℕ) : ℝ)) ℙ :=
    (h.integrable_entryTime hA hs hr).const_mul hmax
  have hae : (fun ω ↦ physicalTime dur ((entryTime A r s ω).untopD 0) ω) ≤ᵐ[ℙ]
      fun ω ↦ hmax * (((entryTime A r s ω).untopD 0 : ℕ) : ℝ) := by
    filter_upwards [ae_all_iff.mpr hdur_bounds] with ω hω
    exact physicalTime_le_mul (fun j ↦ (hω j).2) _
  exact (integral_mono_ae hint hdom hae).trans (le_of_eq (integral_const_mul hmax _))

/-- Combined physical neighborhood-entry time bound:
$\mathbb{E}[t_{T_r}] \le h_+ (\mathbb{E}[V(s_0)] + B_0)/(c \alpha_1(r))$. -/
theorem IsClosedLoopAdmissible.expectation_physicalEntryTime_le_bound
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (hA : IsTargetProgress A V α₁ α₂)
    (hs : ∀ k, Measurable (s k)) {r : ℝ} (hr : 0 < r)
    (hdur_meas : ∀ j, Measurable (dur j)) (hhmax : 0 ≤ hmax)
    (hdur_bounds : ∀ j, ∀ᵐ ω ∂ℙ, 0 ≤ dur j ω ∧ dur j ω ≤ hmax) :
    ∫ ω, physicalTime dur ((entryTime A r s ω).untopD 0) ω ∂ℙ ≤
      hmax * ((∫ ω, V (s 0 ω) ∂ℙ + B₀) / (c * α₁ r)) :=
  (h.expectation_physicalEntryTime_le hA hs hr hdur_meas hdur_bounds).trans
    (mul_le_mul_of_nonneg_left (h.expectation_entryTime_le hA hs hr) hhmax)

end PhysicalEntryTime

/-- Intersample excursion convergence (`eq:intersample`): if the maximum excursion on each
action interval is bounded by $\chi(V(s_k) + \varepsilon_k)$ with $\chi$ continuous at $0$ and
$\chi(0) = 0$, then the intersample excursions converge to $0$ almost surely. -/
theorem IsClosedLoopAdmissible.ae_tendsto_intersample_excursion_zero
    {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε)
    {excursion : ℕ → Ω → ℝ} {χ : ℝ → ℝ}
    (hex_nonneg : ∀ k ω, 0 ≤ excursion k ω)
    (hex_le : ∀ k ω, excursion k ω ≤ χ (V (s k ω) + ε k ω))
    (hχ_cont : ContinuousAt χ 0) (hχ_zero : χ 0 = 0) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ excursion k ω) atTop (nhds 0) := by
  filter_upwards [h.ae_tendsto_V_zero] with ω hVω
  have hsum_tendsto : Tendsto (fun k ↦ V (s k ω) + ε k ω) atTop (nhds 0) := by
    simpa only [add_zero] using hVω.add (h.tendsto_ε_zero ω)
  have hχ_tendsto : Tendsto (fun k ↦ χ (V (s k ω) + ε k ω)) atTop (nhds 0) := by
    rw [← hχ_zero]
    exact hχ_cont.tendsto.comp hsum_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hχ_tendsto
    (fun k ↦ hex_nonneg k ω) (fun k ↦ hex_le k ω)

end PhysicalTimeAndExcursions

end Papers.arxiv_2610_07674
