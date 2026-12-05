module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Papers.arxiv_2605_11806.EigenvalueDecay
public import Papers.arxiv_2605_11806.OracleSimplifications

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity

/-!
# Statistical Dimension, Tail Regularity, Function Classes, and Upper Rates (`arXiv:2605.11806`)

Formalizes the statistical dimension `d(δ)`, kernel regularity (`IsRegularKernel`, using the
tail sum `∑' k, μ (k + d(δ)) ≤ c d(δ) δ` rather than the literal head-sum erratum noted in
`README.md#formalization-notes`), the RKHS unit ball `rkhsUnitBall`, linear class
`linearFunctionClass`, and adaptive
function class `adaptiveModelClass`, together with the critical-radius upper risk rates and
Remark 7 (`rem_var`, lines 551–582) for polynomial, Sobolev, and exponential eigenvalue decay in
Bing and Wang (`arXiv:2605.11806`).

## Main declarations

* `statDim`, `criticalRadius_ge_statDim_div`, `criticalRadius_ge_div_of_statDim_ge`:
  statistical dimension $d(\delta)$ and its lower bound on $\delta_n$.
* `IsRegularKernel`, `criticalRadius_le_one_add_mul_statDim_div`, `isRegularKernel_polynomial`,
  `isRegularKernel_exponential`: repaired tail-regularity condition, upper bound
  $\delta_n \le (1 + c) d(\delta_n) / n$, and verification for polynomial/exponential spectra.
* `rkhsUnitBall`, `rkhsUnitBallFun`, `linearFunctionClass`, `adaptiveModelClass`: nonparametric,
  linear, and additive-adaptive hypothesis classes.
* `akrr_random_predRisk_adaptiveModelClass_le`, `akrr_random_predRisk_rkhsUnitBall_le`,
  `akrr_random_predRisk_rkhsUnitBall_le_of_statDim_ge`,
  `akrr_random_predRisk_rkhsUnitBall_le_of_mu_zero_ge`, `akrr_random_predRisk_polynomial_rate`,
  `akrr_random_predRisk_sobolev_rate`, `akrr_random_predRisk_exponential_rate`: non-asymptotic
  upper bounds matching `rem_var` and the upper half of `Minimax optimality`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter MeasureTheory ProbabilityTheory RKHS Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Statistical dimension and kernel tail regularity -/

section StatisticalDimensionAndRegularity

/-- Statistical dimension $d(\delta) = \max\{k \ge 0 : \forall j < k,\; \delta \le \mu_j\}$
(`main.tex`, line 553, indexed from `0`). -/
noncomputable def statDim (μ : ℕ → ℝ) (δ : ℝ) : ℕ :=
  sSup {k : ℕ | ∀ j < k, δ ≤ μ j}

theorem statDim_def (μ : ℕ → ℝ) (δ : ℝ) :
    statDim μ δ = sSup {k : ℕ | ∀ j < k, δ ≤ μ j} := rfl

theorem nonempty_statDim_set (μ : ℕ → ℝ) (δ : ℝ) :
    {k : ℕ | ∀ j < k, δ ≤ μ j}.Nonempty :=
  ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

theorem bddAbove_statDim_set_of_exists_lt {μ : ℕ → ℝ} {δ : ℝ} (h : ∃ N, μ N < δ) :
    BddAbove {k : ℕ | ∀ j < k, δ ≤ μ j} := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact (not_le_of_gt hN) (hk N hlt)

theorem bddAbove_statDim_set_of_summable {μ : ℕ → ℝ} (hμ_sum : Summable μ)
    {δ : ℝ} (hδ : 0 < δ) :
    BddAbove {k : ℕ | ∀ j < k, δ ≤ μ j} := by
  have htend : Tendsto μ atTop (𝓝 0) := hμ_sum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 δ hδ |>.exists
  exact bddAbove_statDim_set_of_exists_lt ⟨N, hN⟩

theorem statDim_mem {μ : ℕ → ℝ} (hμ_sum : Summable μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ j < statDim μ δ, δ ≤ μ j :=
  Nat.sSup_mem (nonempty_statDim_set μ δ) (bddAbove_statDim_set_of_summable hμ_sum hδ)

theorem le_statDim_iff {μ : ℕ → ℝ} (hμ_sum : Summable μ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    k ≤ statDim μ δ ↔ ∀ j < k, δ ≤ μ j := by
  refine ⟨fun hle j hj ↦ statDim_mem hμ_sum hδ j (lt_of_lt_of_le hj hle), fun hk ↦ ?_⟩
  exact le_csSup (bddAbove_statDim_set_of_summable hμ_sum hδ) hk

theorem apply_statDim_lt {μ : ℕ → ℝ} (hμ_sum : Summable μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ (statDim μ δ) < δ := by
  by_contra hle
  rw [not_lt] at hle
  have hmem : statDim μ δ + 1 ∈ {k : ℕ | ∀ j < k, δ ≤ μ j} := fun j hj ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact statDim_mem hμ_sum hδ j hj'
    · exact hle
  have hle_sSup : statDim μ δ + 1 ≤ statDim μ δ :=
    le_csSup (bddAbove_statDim_set_of_summable hμ_sum hδ) hmem
  omega

theorem statDim_pos_iff {μ : ℕ → ℝ} (hμ_sum : Summable μ)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < statDim μ δ ↔ δ ≤ μ 0 := by
  rw [Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, le_statDim_iff hμ_sum hδ]
  refine ⟨fun h ↦ h 0 Nat.one_pos, fun h j hj ↦ ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact h

theorem statDim_antitone_right {μ : ℕ → ℝ} (hμ_sum : Summable μ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (h12 : δ₁ ≤ δ₂) :
    statDim μ δ₂ ≤ statDim μ δ₁ := by
  rw [le_statDim_iff hμ_sum hδ₁]
  intro j hj
  exact h12.trans (statDim_mem hμ_sum (lt_of_lt_of_le hδ₁ h12) j hj)

/-- Lower bound on `criticalRadius` via `statDim`: `statDim μ δ_n / n ≤ δ_n`. -/
theorem criticalRadius_ge_statDim_div {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) :
    let δn := criticalRadius hn hμ_nn hμ_sum hμ_pos
    (statDim μ δn : ℝ) / (n : ℝ) ≤ δn := by
  intro δn
  set m : ℕ := statDim μ δn
  have hdn_pos : 0 < δn := criticalRadius_pos hn hμ_nn hμ_sum hμ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_eq : δn ^ 2 = (n : ℝ)⁻¹ * ∑' j : ℕ, min δn (μ j) := by
    rw [← kernelComplexity_sq hμ_nn hdn_pos.le, kernelComplexity_criticalRadius]
  have hm_sum : (m : ℝ) * δn ≤ ∑' j : ℕ, min δn (μ j) := by
    have h1 := (summable_min_eigenvalue hμ_nn hμ_sum hdn_pos.le).sum_le_tsum
      (Finset.range m) fun j _ ↦ le_min hdn_pos.le (hμ_nn j)
    have hmin_eq : ∀ j ∈ Finset.range m, min δn (μ j) = δn := fun j hj ↦
      min_eq_left (statDim_mem hμ_sum hdn_pos j (Finset.mem_range.mp hj))
    rw [Finset.sum_congr rfl hmin_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  have hmul : ((m : ℝ) / (n : ℝ)) * δn ≤ δn * δn := by
    calc ((m : ℝ) / (n : ℝ)) * δn = (n : ℝ)⁻¹ * ((m : ℝ) * δn) := by ring
      _ ≤ (n : ℝ)⁻¹ * ∑' j : ℕ, min δn (μ j) :=
          mul_le_mul_of_nonneg_left hm_sum (inv_nonneg.mpr hn_pos.le)
      _ = δn ^ 2 := hR_eq.symm
      _ = δn * δn := sq δn
  exact le_of_mul_le_mul_right hmul hdn_pos

/-- Remark 7 (`rem_var`, line 567): if `C ≤ statDim μ δ_n`, then `C / n ≤ δ_n`. -/
theorem criticalRadius_ge_div_of_statDim_ge {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) {C : ℝ}
    (hC : C ≤ (statDim μ (criticalRadius hn hμ_nn hμ_sum hμ_pos) : ℝ)) :
    C / (n : ℝ) ≤ criticalRadius hn hμ_nn hμ_sum hμ_pos :=
  (div_le_div_of_nonneg_right hC (Nat.cast_nonneg n)).trans
    (criticalRadius_ge_statDim_div hn hμ_nn hμ_sum hμ_pos)

/-- Repaired tail-regularity condition (Yang, Pilanci, Wainwright 2017; `main.tex` line 553
erroneously wrote the head sum): a kernel spectrum `μ` is `c`-regular at threshold `δ` if its
spectral tail beyond `statDim μ δ` satisfies `∑' k, μ (k + statDim μ δ) ≤ c * statDim μ δ * δ`.
-/
def IsRegularKernel (μ : ℕ → ℝ) (δ c : ℝ) : Prop :=
  0 < c ∧ Summable (fun k : ℕ ↦ μ (k + statDim μ δ)) ∧
    ∑' k : ℕ, μ (k + statDim μ δ) ≤ c * (statDim μ δ : ℝ) * δ

theorem isRegularKernel_def (μ : ℕ → ℝ) (δ c : ℝ) :
    IsRegularKernel μ δ c ↔
      0 < c ∧ Summable (fun k : ℕ ↦ μ (k + statDim μ δ)) ∧
        ∑' k : ℕ, μ (k + statDim μ δ) ≤ c * (statDim μ δ : ℝ) * δ :=
  Iff.rfl

/-- Under `IsRegularKernel μ δ_n c`, the critical radius is bounded above by
`(1 + c) * statDim μ δ_n / n`. -/
theorem criticalRadius_le_one_add_mul_statDim_div {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) {c : ℝ}
    (hreg : IsRegularKernel μ (criticalRadius hn hμ_nn hμ_sum hμ_pos) c) :
    let δn := criticalRadius hn hμ_nn hμ_sum hμ_pos
    δn ≤ (1 + c) * (statDim μ δn : ℝ) / (n : ℝ) := by
  intro δn
  set m : ℕ := statDim μ δn
  have hdn_pos : 0 < δn := criticalRadius_pos hn hμ_nn hμ_sum hμ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmin_sum : Summable (fun j : ℕ ↦ min δn (μ j)) :=
    summable_min_eigenvalue hμ_nn hμ_sum hdn_pos.le
  have hsplit : ∑' j : ℕ, min δn (μ j) =
      (∑ j ∈ Finset.range m, min δn (μ j)) + ∑' k : ℕ, min δn (μ (k + m)) :=
    (hmin_sum.sum_add_tsum_nat_add m).symm
  have hhead : ∑ j ∈ Finset.range m, min δn (μ j) ≤ (m : ℝ) * δn := by
    calc ∑ j ∈ Finset.range m, min δn (μ j) ≤ ∑ _j ∈ Finset.range m, δn :=
          Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = (m : ℝ) * δn := by simp [nsmul_eq_mul]
  have htail : ∑' k : ℕ, min δn (μ (k + m)) ≤ c * (m : ℝ) * δn := by
    have h1 : Summable (fun k : ℕ ↦ min δn (μ (k + m))) :=
      (summable_nat_add_iff m).mpr hmin_sum
    have h2 : ∑' k : ℕ, min δn (μ (k + m)) ≤ ∑' k : ℕ, μ (k + m) :=
      h1.tsum_le_tsum (fun k ↦ min_le_right _ _) hreg.2.1
    exact h2.trans hreg.2.2
  have hR_eq : δn * δn = (n : ℝ)⁻¹ * ∑' j : ℕ, min δn (μ j) := by
    rw [← sq, ← kernelComplexity_sq hμ_nn hdn_pos.le, kernelComplexity_criticalRadius]
  have hmul : δn * δn ≤ ((1 + c) * (m : ℝ) / (n : ℝ)) * δn := by
    calc δn * δn = (n : ℝ)⁻¹ * ∑' j : ℕ, min δn (μ j) := hR_eq
      _ = (n : ℝ)⁻¹ * ((∑ j ∈ Finset.range m, min δn (μ j)) +
            ∑' k : ℕ, min δn (μ (k + m))) := by rw [hsplit]
      _ ≤ (n : ℝ)⁻¹ * ((m : ℝ) * δn + c * (m : ℝ) * δn) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead htail) (inv_nonneg.mpr hn_pos.le)
      _ = ((1 + c) * (m : ℝ) / (n : ℝ)) * δn := by ring
  exact le_of_mul_le_mul_right hmul hdn_pos

private lemma summable_nat_add_one_rpow_neg_local {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-p)) := by
  have h1 : Summable (fun j : ℕ ↦ ((j : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  refine ((summable_nat_add_iff 1 (f := fun j : ℕ ↦ ((j : ℝ) ^ p)⁻¹)).mpr h1).congr fun j ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma sum_tail_rpow_le_integral_local {p : ℝ} (hp : 1 < p) (K : ℕ) (hK : 0 < K) :
    ∑' k : ℕ, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤ ((p - 1)⁻¹) * (K : ℝ) ^ (1 - p) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + K : ℕ) + 1 : ℝ) ^ (-p)) := by
    exact ((summable_nat_add_iff K).mpr (summable_nat_add_one_rpow_neg_local hp)).congr fun k ↦ by
      simp [add_comm, add_assoc]
  have hint_pos : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) MeasureTheory.volume a b := fun {a b} ha hab ↦
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by
      rw [Set.mem_uIcc] at ht
      have ht_pos : 0 < t := by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact ht_pos.ne')).intervalIntegrable
  have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M,
        ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) =
      ∫ t in (K : ℝ)..((M + K : ℕ) : ℝ), t ^ (-p) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals]
      · congr 2; ring
      · exact hint_pos (Nat.cast_pos.mpr hK) (by exact_mod_cast Nat.le_add_left K m)
      · exact hint_pos (Nat.cast_pos.mpr (by omega : 0 < m + K)) (by norm_cast; omega)
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have hs_le : ∑ k ∈ s, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤
      ∑ k ∈ Finset.range N, ((k + K : ℕ) + 1 : ℝ) ^ (-p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity
  refine hs_le.trans ?_
  have hstep : ∀ k : ℕ, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤
      ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) := fun k ↦ by
    have ha : (0 : ℝ) < (k + K : ℕ) := Nat.cast_pos.mpr (by omega)
    have hab : ((k + K : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hmono : ∀ t ∈ Set.Icc ((k + K : ℕ) : ℝ) ((k + K + 1 : ℕ) : ℝ),
        ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤ t ^ (-p) := fun t ht ↦
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha ht.1) (by exact_mod_cast ht.2) (by linarith)
    calc ((k + K : ℕ) + 1 : ℝ) ^ (-p)
        = ((((k + K + 1 : ℕ) : ℝ) - ((k + K : ℕ) : ℝ))) * ((k + K : ℕ) + 1 : ℝ) ^ (-p) := by
            push_cast; ring
      _ = ∫ _ in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), ((k + K : ℕ) + 1 : ℝ) ^ (-p) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) :=
            intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint_pos ha hab) hmono
  have hsum_int : ∑ k ∈ Finset.range N, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤
      ∑ k ∈ Finset.range N, ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  rw [htele N] at hsum_int
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc (K : ℝ) ((N + K : ℕ) : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hNK : (K : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K N
    rw [Set.uIcc_of_le hNK, Set.mem_Icc]
    intro h
    linarith
  rw [integral_rpow (a := (K : ℝ)) (b := ((N + K : ℕ) : ℝ)) (r := -p)
    (Or.inr ⟨by linarith, h0_notMem⟩)] at hsum_int
  have hpow_eq : ∀ t : ℝ, t ^ (-p + 1) = t ^ (1 - p) := fun t ↦ by congr 1; ring
  have hp1 : (-p + 1 : ℝ) = -(p - 1) := by ring
  have hNK_pos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + K)
  have heval_le : (((N + K : ℕ) : ℝ) ^ (-p + 1) - (K : ℝ) ^ (-p + 1)) / (-p + 1) ≤
      (p - 1)⁻¹ * (K : ℝ) ^ (1 - p) := by
    rw [hpow_eq, hpow_eq, hp1, div_neg, ← neg_div, neg_sub, sub_div, inv_mul_eq_div]
    have hnn : 0 ≤ ((N + K : ℕ) : ℝ) ^ (1 - p) / (p - 1) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  exact hsum_int.trans heval_le

/-- Polynomial-decay spectra `c₁ (j + 1)^(-2β) ≤ μ_j ≤ c₂ (j + 1)^(-2β)` (`β > 1/2`) satisfy the
repaired tail-regularity condition `IsRegularKernel` whenever `1 ≤ statDim μ δ`. -/
theorem isRegularKernel_polynomial {β c₁ c₂ δ : ℝ} (hβ : 1 / 2 < β) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) (hδ : 0 < δ) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_bd : ∀ j : ℕ, c₁ * ((j : ℝ) + 1) ^ (-2 * β) ≤ μ j ∧
      μ j ≤ c₂ * ((j : ℝ) + 1) ^ (-2 * β))
    (hm_pos : 1 ≤ statDim μ δ) :
    IsRegularKernel μ δ (c₂ * (2 : ℝ) ^ (2 * β) / (c₁ * (2 * β - 1))) := by
  let p : ℝ := 2 * β
  have hp : 1 < p := by dsimp [p]; linarith
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hc_pos : 0 < c₂ * (2 : ℝ) ^ (2 * β) / (c₁ * (2 * β - 1)) := by
    have : 0 < 2 * β - 1 := by linarith
    positivity
  have hsum_2β : Summable (fun j : ℕ ↦ c₂ * ((j : ℝ) + 1) ^ (-p)) :=
    ((summable_nat_add_one_rpow_neg_local hp).mul_left c₂)
  have hμ_sum : Summable μ := Summable.of_nonneg_of_le hμ_nn (fun j ↦ by
    simpa only [p, neg_mul] using (hμ_bd j).2) hsum_2β
  set m : ℕ := statDim μ δ
  have htail_bd : Summable (fun k : ℕ ↦ c₂ * ((k + m : ℕ) + 1 : ℝ) ^ (-p)) :=
    ((summable_nat_add_iff m).mpr hsum_2β).congr fun k ↦ by simp [add_comm]
  have htail_μ : Summable (fun k : ℕ ↦ μ (k + m)) := (summable_nat_add_iff m).mpr hμ_sum
  refine ⟨hc_pos, htail_μ, ?_⟩
  have hm_lt : μ m < δ := apply_statDim_lt hμ_sum hδ
  have hm1_le : ((m : ℝ) + 1) ≤ 2 * (m : ℝ) := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hm_rpow : (m : ℝ) ^ (-p) ≤ (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (-p) := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h1 : (2 * (m : ℝ)) ^ (-p) ≤ ((m : ℝ) + 1) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm1_le (by linarith)
    rw [Real.mul_rpow zero_le_two hm_posR.le] at h1
    have h2 : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    calc (m : ℝ) ^ (-p) = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p) * (m : ℝ) ^ (-p)) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (-p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hm_rpow_δ : (m : ℝ) ^ (-p) ≤ ((2 : ℝ) ^ p / c₁) * δ := by
    have hbd_m : c₁ * ((m : ℝ) + 1) ^ (-p) ≤ δ := by
      have h1 := (hμ_bd m).1
      simp only [neg_mul] at h1
      exact h1.trans hm_lt.le
    calc (m : ℝ) ^ (-p) ≤ ((2 : ℝ) ^ p / c₁) * (c₁ * ((m : ℝ) + 1) ^ (-p)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc₁.ne']
          exact hm_rpow
      _ ≤ ((2 : ℝ) ^ p / c₁) * δ := mul_le_mul_of_nonneg_left hbd_m (by positivity)
  have htsum1 : ∑' k : ℕ, μ (k + m) ≤ ∑' k : ℕ, c₂ * ((k + m : ℕ) + 1 : ℝ) ^ (-p) :=
    htail_μ.tsum_le_tsum (fun k ↦ by
      simpa only [p, neg_mul, Nat.cast_add] using (hμ_bd (k + m)).2) htail_bd
  rw [tsum_mul_left] at htsum1
  have hm_split : (m : ℝ) ^ (1 - p) = (m : ℝ) * (m : ℝ) ^ (-p) := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    calc (m : ℝ) ^ (1 - p) = (m : ℝ) ^ (1 + -p) := by rw [sub_eq_add_neg]
      _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-p) := Real.rpow_add hm_posR 1 (-p)
      _ = (m : ℝ) * (m : ℝ) ^ (-p) := by rw [Real.rpow_one]
  calc ∑' k : ℕ, μ (k + m)
      ≤ c₂ * ∑' k : ℕ, ((k + m : ℕ) + 1 : ℝ) ^ (-p) := htsum1
    _ ≤ c₂ * ((p - 1)⁻¹ * (m : ℝ) ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left (sum_tail_rpow_le_integral_local hp m hm_pos) hc₂_pos.le
    _ = c₂ * (p - 1)⁻¹ * (m : ℝ) * (m : ℝ) ^ (-p) := by rw [hm_split]; ring
    _ ≤ c₂ * (p - 1)⁻¹ * (m : ℝ) * (((2 : ℝ) ^ p / c₁) * δ) :=
        mul_le_mul_of_nonneg_left hm_rpow_δ (by positivity)
    _ = (c₂ * (2 : ℝ) ^ (2 * β) / (c₁ * (2 * β - 1))) * (m : ℝ) * δ := by
        dsimp only [p]
        have hβ1 : 2 * β - 1 ≠ 0 := by linarith
        field_simp [hc₁.ne', hβ1]

/-- Exponential-decay spectra `c₁ exp(-γ (j + 1)) ≤ μ_j ≤ c₂ exp(-γ (j + 1))` (`γ > 0`) satisfy
`IsRegularKernel` whenever `1 ≤ statDim μ δ`. -/
theorem isRegularKernel_exponential {γ c₁ c₂ δ : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) (hδ : 0 < δ) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_bd : ∀ j : ℕ, c₁ * Real.exp (-γ * ((j : ℝ) + 1)) ≤ μ j ∧
      μ j ≤ c₂ * Real.exp (-γ * ((j : ℝ) + 1)))
    (hm_pos : 1 ≤ statDim μ δ) :
    IsRegularKernel μ δ (c₂ / (c₁ * (1 - Real.exp (-γ)))) := by
  let r : ℝ := Real.exp (-γ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hc_pos : 0 < c₂ / (c₁ * (1 - r)) := by positivity
  have hgeo_eq : ∀ j : ℕ, Real.exp (-γ * ((j : ℝ) + 1)) = r * r ^ j := fun j ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hsum_exp : Summable (fun j : ℕ ↦ c₂ * Real.exp (-γ * ((j : ℝ) + 1))) := by
    simpa only [hgeo_eq] using
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left r).mul_left c₂
  have hμ_sum : Summable μ :=
    Summable.of_nonneg_of_le hμ_nn (fun j ↦ (hμ_bd j).2) hsum_exp
  set m : ℕ := statDim μ δ
  have htail_μ : Summable (fun k : ℕ ↦ μ (k + m)) := (summable_nat_add_iff m).mpr hμ_sum
  have htail_bd : Summable (fun k : ℕ ↦ (c₂ * (r * r ^ m)) * r ^ k) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  refine ⟨hc_pos, htail_μ, ?_⟩
  have hpw : ∀ k : ℕ, μ (k + m) ≤ (c₂ * (r * r ^ m)) * r ^ k := fun k ↦ by
    refine (hμ_bd (k + m)).2.trans_eq ?_
    rw [hgeo_eq (k + m), pow_add, mul_comm (r ^ k) (r ^ m)]
    ring
  have hm_lt : μ m < δ := apply_statDim_lt hμ_sum hδ
  have hrm_le : r * r ^ m ≤ δ / c₁ := by
    have h1 : c₁ * (r * r ^ m) ≤ δ := by
      have h0 := (hμ_bd m).1
      rw [hgeo_eq m] at h0
      exact h0.trans hm_lt.le
    exact (le_div_iff₀ hc₁).mpr (by linarith)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  calc ∑' k : ℕ, μ (k + m)
      ≤ ∑' k : ℕ, (c₂ * (r * r ^ m)) * r ^ k := htail_μ.tsum_le_tsum hpw htail_bd
    _ = (c₂ * (r * r ^ m)) * ∑' k : ℕ, r ^ k := tsum_mul_left
    _ = (c₂ * (r * r ^ m)) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr_pos.le hr_lt]
    _ ≤ (c₂ * (δ / c₁)) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrm_le hc₂_pos.le) (by positivity)
    _ = (c₂ / (c₁ * (1 - r))) * δ := by field_simp [hc₁.ne', h1r_pos.ne']
    _ ≤ (c₂ / (c₁ * (1 - r))) * (m : ℝ) * δ := by
        calc (c₂ / (c₁ * (1 - r))) * δ = ((c₂ / (c₁ * (1 - r))) * 1) * δ := by ring
          _ ≤ ((c₂ / (c₁ * (1 - r))) * (m : ℝ)) * δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmR hc_pos.le) hδ.le

end StatisticalDimensionAndRegularity

/-! ### Function classes: RKHS unit ball, linear class, and adaptive class -/

section FunctionClasses

/-- Unit ball $\mathcal{B}_{\mathcal{H}_K} = \{g \in H : \|g\|_K^2 \le 1\}$ (`main.tex` l. 554).
-/
def rkhsUnitBall (H : Type*) [NormedAddCommGroup H] : Set H :=
  {g : H | ‖g‖ ^ 2 ≤ 1}

theorem mem_rkhsUnitBall_iff {H : Type*} [NormedAddCommGroup H] (g : H) :
    g ∈ rkhsUnitBall H ↔ ‖g‖ ^ 2 ≤ 1 := Iff.rfl

/-- Functions realized by elements of `rkhsUnitBall H`. -/
def rkhsUnitBallFun {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ] : Set (↥𝒳 → ℝ) :=
  {f : ↥𝒳 → ℝ | ∃ g ∈ rkhsUnitBall H, (⇑g : ↥𝒳 → ℝ) = f}

/-- Linear function class `x ↦ ⟪x, α⟫_ℝ` on `𝒳`. -/
def linearFunctionClass {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) : Set (↥𝒳 → ℝ) :=
  {f : ↥𝒳 → ℝ | ∃ α : EuclideanSpace ℝ (Fin d), ∀ x : ↥𝒳,
    f x = ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ}

/-- Adaptive function class $\mathcal{F} = \{f \in L^2(\rho) : \exists \alpha \in \mathbb{R}^d,
g \in \mathcal{B}_{\mathcal{H}_K},\; f = \langle \alpha, \cdot \rangle + g\}$ (`main.tex`
l. 557). -/
def adaptiveModelClass {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ] [MeasurableSpace ↥𝒳]
    (ρ : Measure ↥𝒳) : Set (↥𝒳 → ℝ) :=
  {f : ↥𝒳 → ℝ | MemLp f 2 ρ ∧ ∃ (α : EuclideanSpace ℝ (Fin d)) (g : H),
    g ∈ rkhsUnitBall H ∧ ∀ x : ↥𝒳, f x = ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + g x}

theorem rkhsUnitBallFun_subset_adaptiveModelClass {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (M : HasMercerDecomposition ρ H) :
    rkhsUnitBallFun (𝒳 := 𝒳) H ⊆ adaptiveModelClass H ρ := by
  rintro f ⟨g, hg, rfl⟩
  exact ⟨memLp_rkhs_of_mercer M g, 0, g, hg, fun x ↦ by simp⟩

theorem linearFunctionClass_subset_adaptiveModelClass {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ]
    (h_zero : ∀ x : ↥𝒳, ((0 : H) : ↥𝒳 → ℝ) x = 0)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    linearFunctionClass 𝒳 ⊆ adaptiveModelClass H ρ := by
  rintro f ⟨α, hf⟩
  have hf_mem : MemLp f 2 ρ := (memLp_linear_of_integrable_sq hX2 α).ae_eq (ae_of_all _ fun x ↦
    (hf x).symm)
  exact ⟨hf_mem, α, 0, by simp [rkhsUnitBall], fun x ↦ by rw [hf x, h_zero x, add_zero]⟩

end FunctionClasses

/-! ### Critical-radius upper rates and Remark 7 (`rem_var`) -/

section MinimaxUpperRates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
variable {ρ : Measure ↥𝒳}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

/-- Upper rate on `adaptiveModelClass H ρ` (`main.tex` ll. 559, 565): for every
`f* ∈ adaptiveModelClass H ρ`, choosing `λ = δ_n` gives
`predRisk ≤ (1 + σ^2) δ_n + σ^2 d / n`. -/
theorem akrr_random_predRisk_adaptiveModelClass_le (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : fStar ∈ adaptiveModelClass H ρ) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
      (1 + σ ^ 2) * δn + σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
  intro δn
  obtain ⟨hf_mem, α, g, hg, hdecomp⟩ := hfStar
  have hdn_pos : 0 < δn := criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos
  have hthm3 := akrr_random_predRisk_le H hn M hε hX_dist hX_full hf_mem hX2 hdn_pos
  have hbdd : BddBelow (Set.range fun p : EuclideanSpace ℝ (Fin d) × H ↦
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        δn * ‖p.2‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [predRisk_def]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hdn_pos.le (sq_nonneg _))
  have hzero : predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + g x) fStar = 0 := by
    simp [predRisk_def, hdecomp]
  have hinf_le : (⨅ p : EuclideanSpace ℝ (Fin d) × H,
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        δn * ‖p.2‖ ^ 2) ≤ δn := by
    refine (ciInf_le hbdd (α, g)).trans ?_
    dsimp only
    rw [hzero, zero_add]
    exact mul_le_of_le_one_right hdn_pos.le hg
  have hk : kernelComplexity n M.μ δn = δn :=
    kernelComplexity_criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
  have hvar : kernelComplexity n M.μ δn ^ 2 / δn = δn := by
    rw [hk, sq, mul_div_cancel_right₀ _ hdn_pos.ne']
  rw [hvar] at hthm3
  linarith

/-- Standard KRR upper rate on `rkhsUnitBallFun H` (`main.tex` l. 555): at `λ = δ_n`,
`predRisk ≤ (1 + σ^2) δ_n`. -/
theorem krr_random_predRisk_rkhsUnitBall_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : fStar ∈ rkhsUnitBallFun (𝒳 := 𝒳) H) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let hdn_pos : 0 < δn := criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    predRisk P X
        (fun ω ↦ RKHS.krrEstimator H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) hdn_pos)
        fStar ≤
      (1 + σ ^ 2) * δn := by
  intro δn hdn_pos
  obtain ⟨g, hg, rfl⟩ := hfStar
  have hthm := krr_random_predRisk_le H hn M hε hX_dist (memLp_rkhs_of_mercer M g) hdn_pos
  have hbdd : BddBelow (Set.range fun f : H ↦
      predRisk P X (fun _ ↦ ⇑f) ⇑g + δn * ‖f‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, rfl⟩
    dsimp only
    rw [predRisk_def]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hdn_pos.le (sq_nonneg _))
  have hzero : predRisk P X (fun _ ↦ ⇑g) ⇑g = 0 := by simp [predRisk_def]
  have hinf_le : (⨅ f : H, predRisk P X (fun _ ↦ ⇑f) ⇑g + δn * ‖f‖ ^ 2) ≤ δn := by
    refine (ciInf_le hbdd g).trans ?_
    rw [hzero, zero_add]
    exact mul_le_of_le_one_right hdn_pos.le hg
  have hk : kernelComplexity n M.μ δn = δn :=
    kernelComplexity_criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
  have hvar : kernelComplexity n M.μ δn ^ 2 / δn = δn := by
    rw [hk, sq, mul_div_cancel_right₀ _ hdn_pos.ne']
  rw [hvar] at hthm
  linarith

/-- **Remark 7 (`rem_var`, line 565)**: when `f* ∈ B_{H_K}`, AKRR achieves at most
`(1 + σ^2) δ_n + σ^2 d / n`. -/
theorem akrr_random_predRisk_rkhsUnitBall_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : fStar ∈ rkhsUnitBallFun (𝒳 := 𝒳) H) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
      (1 + σ ^ 2) * δn + σ ^ 2 * ((d : ℝ) / (n : ℝ)) :=
  akrr_random_predRisk_adaptiveModelClass_le H hn M hε hX_dist hX_full hX2
    (rkhsUnitBallFun_subset_adaptiveModelClass H M hfStar)

/-- **Remark 7 (`rem_var`, lines 565–567)**: when `statDim M.μ δ_n ≥ C > 0` (e.g.
`C = 128 * log 2`), `d / n ≤ (d / C) δ_n`, so AKRR on `rkhsUnitBallFun H` satisfies
`predRisk ≤ (1 + σ^2 * (1 + d / C)) * δ_n`. -/
theorem akrr_random_predRisk_rkhsUnitBall_le_of_statDim_ge (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : fStar ∈ rkhsUnitBallFun (𝒳 := 𝒳) H) {C : ℝ} (hC : 0 < C)
    (hdim : C ≤ (statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) : ℝ)) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
      (1 + σ ^ 2 * (1 + (d : ℝ) / C)) * δn := by
  intro δn
  have h1 := akrr_random_predRisk_rkhsUnitBall_le H hn M hε hX_dist hX_full hX2 hfStar
  have hdn := criticalRadius_ge_div_of_statDim_ge hn M.mu_nonneg M.summable_mu M.mu_zero_pos hdim
  have hdn_lin : (d : ℝ) / (n : ℝ) ≤ ((d : ℝ) / C) * δn := by
    calc (d : ℝ) / (n : ℝ) = ((d : ℝ) / C) * (C / (n : ℝ)) := by field_simp [hC.ne']
      _ ≤ ((d : ℝ) / C) * δn := mul_le_mul_of_nonneg_left hdn (by positivity)
  have h2 : σ ^ 2 * ((d : ℝ) / (n : ℝ)) ≤ σ ^ 2 * (((d : ℝ) / C) * δn) :=
    mul_le_mul_of_nonneg_left hdn_lin (sq_nonneg σ)
  linarith

/-- **Remark 7 (`rem_var`, line 567 & `lem_lb_delta_n`)**: when `c' / n ≤ M.μ 0` (`c' > 0`),
`d / n ≤ (d / min c' 1) δ_n`, so AKRR on `rkhsUnitBallFun H` satisfies
`predRisk ≤ (1 + σ^2 * (1 + d / min c' 1)) * δ_n`. -/
theorem akrr_random_predRisk_rkhsUnitBall_le_of_mu_zero_ge (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : fStar ∈ rkhsUnitBallFun (𝒳 := 𝒳) H) {c' : ℝ} (hc' : 0 < c')
    (hμ0 : c' / (n : ℝ) ≤ M.μ 0) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
      (1 + σ ^ 2 * (1 + (d : ℝ) / min c' 1)) * δn := by
  intro δn
  have h1 := akrr_random_predRisk_rkhsUnitBall_le H hn M hε hX_dist hX_full hX2 hfStar
  have hdn := criticalRadius_ge_min_div hn M.mu_nonneg M.summable_mu M.mu_zero_pos hc' hμ0
  have hm_pos : 0 < min c' 1 := lt_min hc' zero_lt_one
  have hdn_lin : (d : ℝ) / (n : ℝ) ≤ ((d : ℝ) / min c' 1) * δn := by
    calc (d : ℝ) / (n : ℝ) = ((d : ℝ) / min c' 1) * (min c' 1 / (n : ℝ)) := by
          field_simp [hm_pos.ne']
      _ ≤ ((d : ℝ) / min c' 1) * δn := mul_le_mul_of_nonneg_left hdn (by positivity)
  have h2 : σ ^ 2 * ((d : ℝ) / (n : ℝ)) ≤ σ ^ 2 * (((d : ℝ) / min c' 1) * δn) :=
    mul_le_mul_of_nonneg_left hdn_lin (sq_nonneg σ)
  linarith

/-- **Remark 7 (`rem_var`, lines 571–576) — Polynomial eigenvalue decay**: when
`c₁ (j + 1)^(-2β) ≤ μ_j ≤ c₂ (j + 1)^(-2β)` with `β > 1 / 2`, there exists `C₂ > 0`
(depending only on `β, c₁, c₂`) such that for every `n ≥ 1` and `f* ∈ adaptiveModelClass H ρ`,
`predRisk at δ_n ≤ (1 + σ^2) C₂ n ^ (-(2β / (2β + 1))) + σ^2 d / n` (and hence
`≤ ((1 + σ^2) C₂ + σ^2 C_d) n ^ (-(2β / (2β + 1)))` when `d ≤ C_d n ^ (1 / (2β + 1))`). -/
theorem akrr_random_predRisk_polynomial_rate {β c₁ c₂ : ℝ} (hβ : 1 / 2 < β) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n d : ℕ} (hn : 0 < n) {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
        [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳} (H : Type*) [NormedAddCommGroup H]
        [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
        (M : HasMercerDecomposition ρ H)
        (_ : ∀ j : ℕ, c₁ * ((j : ℝ) + 1) ^ (-2 * β) ≤ M.μ j ∧
          M.μ j ≤ c₂ * ((j : ℝ) + 1) ^ (-2 * β))
        {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
        (_ : IsCondZeroMeanVarNoise P X ε σ) (_ : ∀ i, Measure.map (X i) P = ρ)
        (_ : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
        (_ : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
        {fStar : ↥𝒳 → ℝ} (_ : fStar ∈ adaptiveModelClass H ρ),
        let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
        predRisk P X
            (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
          (1 + σ ^ 2) * C₂ * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) + σ ^ 2 * ((d : ℝ) / (n : ℝ)) ∧
        ∀ {C_d : ℝ}, (d : ℝ) ≤ C_d * (n : ℝ) ^ (1 / (2 * β + 1)) →
          predRisk P X
              (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
            ((1 + σ ^ 2) * C₂ + σ ^ 2 * C_d) * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := by
  obtain ⟨_, C₂, _, hC₂, hrate⟩ := criticalRadius_polynomial_rate hβ hc₁ hc₂
  refine ⟨C₂, hC₂, fun {Ω} _ {P} _ {n d} hn {𝒳} _ _ {ρ} H _ _ _ _ M hμ_bd X ε σ hε hX_dist
      hX_full hX2 fStar hfStar ↦ ?_⟩
  intro δn
  obtain ⟨_, _, _, hdn_ub⟩ := hrate n hn M.μ M.mu_nonneg hμ_bd
  have hdn_le : δn ≤ C₂ * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := by
    simpa only [δn] using hdn_ub
  have hmain := akrr_random_predRisk_adaptiveModelClass_le H hn M hε hX_dist hX_full hX2 hfStar
  have hrate1 : predRisk P X
      (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
      (1 + σ ^ 2) * C₂ * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) + σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
    have h1 : (1 + σ ^ 2) * δn ≤ (1 + σ ^ 2) * (C₂ * (n : ℝ) ^ (-(2 * β / (2 * β + 1)))) :=
      mul_le_mul_of_nonneg_left hdn_le (by positivity)
    linarith
  refine ⟨hrate1, fun {C_d} hd_bd ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_eq : (n : ℝ) ^ (1 / (2 * β + 1)) / (n : ℝ) = (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1
    have hden : 2 * β + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hd_div : (d : ℝ) / (n : ℝ) ≤ C_d * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := by
    calc (d : ℝ) / (n : ℝ) ≤ C_d * (n : ℝ) ^ (1 / (2 * β + 1)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hd_bd hn_pos.le
      _ = C_d * ((n : ℝ) ^ (1 / (2 * β + 1)) / (n : ℝ)) := by ring
      _ = C_d * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := by rw [hpow_eq]
  have h2 : σ ^ 2 * ((d : ℝ) / (n : ℝ)) ≤ σ ^ 2 * (C_d * (n : ℝ) ^ (-(2 * β / (2 * β + 1)))) :=
    mul_le_mul_of_nonneg_left hd_div (sq_nonneg σ)
  linarith

/-- **Remark 7 (`rem_var`, lines 577–580) — Sobolev RKHS specialization** (`β = s / d`,
`s > d / 2`): gives rate `n ^ (-(2s / (2s + d)))` when `d = O(n ^ (d / (2s + d)))`. -/
theorem akrr_random_predRisk_sobolev_rate {d s : ℕ} (hd : 0 < d) (hs : d < 2 * s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} (hn : 0 < n) {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
        [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳} (H : Type*) [NormedAddCommGroup H]
        [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
        (M : HasMercerDecomposition ρ H)
        (_ : ∀ j : ℕ, c₁ * ((j : ℝ) + 1) ^ (-2 * ((s : ℝ) / (d : ℝ))) ≤ M.μ j ∧
          M.μ j ≤ c₂ * ((j : ℝ) + 1) ^ (-2 * ((s : ℝ) / (d : ℝ))))
        {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
        (_ : IsCondZeroMeanVarNoise P X ε σ) (_ : ∀ i, Measure.map (X i) P = ρ)
        (_ : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
        (_ : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
        {fStar : ↥𝒳 → ℝ} (_ : fStar ∈ adaptiveModelClass H ρ),
        let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
        predRisk P X
            (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
          (1 + σ ^ 2) * C₂ * (n : ℝ) ^ (-((2 * (s : ℝ)) / (2 * (s : ℝ) + (d : ℝ)))) +
            σ ^ 2 * ((d : ℝ) / (n : ℝ)) ∧
        ∀ {C_d : ℝ}, (d : ℝ) ≤ C_d * (n : ℝ) ^ ((d : ℝ) / (2 * (s : ℝ) + (d : ℝ))) →
          predRisk P X
              (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
            ((1 + σ ^ 2) * C₂ + σ ^ 2 * C_d) *
              (n : ℝ) ^ (-((2 * (s : ℝ)) / (2 * (s : ℝ) + (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ : 1 / 2 < (s : ℝ) / (d : ℝ) := by
    rw [div_lt_div_iff₀ zero_lt_two hd_pos]
    exact_mod_cast (by omega : 1 * d < s * 2)
  obtain ⟨C₂, hC₂, hpoly⟩ := akrr_random_predRisk_polynomial_rate hβ hc₁ hc₂
  refine ⟨C₂, hC₂, fun {Ω} _ {P} _ {n} hn {𝒳} _ _ {ρ} H _ _ _ _ M hμ_bd X ε σ hε hX_dist
      hX_full hX2 fStar hfStar ↦ ?_⟩
  intro δn
  have hexp1 : 2 * ((s : ℝ) / (d : ℝ)) / (2 * ((s : ℝ) / (d : ℝ)) + 1) =
      (2 * (s : ℝ)) / (2 * (s : ℝ) + (d : ℝ)) := by
    field_simp [hd_pos.ne']
  have hexp2 : 1 / (2 * ((s : ℝ) / (d : ℝ)) + 1) = (d : ℝ) / (2 * (s : ℝ) + (d : ℝ)) := by
    field_simp [hd_pos.ne']
  obtain ⟨h1, h2⟩ := hpoly hn H M hμ_bd hε hX_dist hX_full hX2 hfStar
  rw [hexp1] at h1 h2
  rw [hexp2] at h2
  exact ⟨h1, h2⟩

/-- **Remark 7 (`rem_var`, line 581) — Exponential eigenvalue decay**: when
`c₁ exp(-γ (j + 1)) ≤ μ_j ≤ c₂ exp(-γ (j + 1))` with `γ > 0`, there exists `C₂ > 0`
(depending only on `γ, c₁, c₂`) such that for every `n ≥ 2` and `f* ∈ adaptiveModelClass H ρ`,
`predRisk at δ_n ≤ (1 + σ^2) C₂ (log n / n) + σ^2 d / n` (and hence
`≤ ((1 + σ^2) C₂ + σ^2 C_d) (log n / n)` when `d ≤ C_d log n`). -/
theorem akrr_random_predRisk_exponential_rate {γ c₁ c₂ : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n d : ℕ} (hn2 : 2 ≤ n) {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
        [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳} (H : Type*) [NormedAddCommGroup H]
        [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
        (M : HasMercerDecomposition ρ H)
        (_ : ∀ j : ℕ, c₁ * Real.exp (-γ * ((j : ℝ) + 1)) ≤ M.μ j ∧
          M.μ j ≤ c₂ * Real.exp (-γ * ((j : ℝ) + 1)))
        {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
        (_ : IsCondZeroMeanVarNoise P X ε σ) (_ : ∀ i, Measure.map (X i) P = ρ)
        (_ : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
        (_ : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
        {fStar : ↥𝒳 → ℝ} (_ : fStar ∈ adaptiveModelClass H ρ),
        let hn : 0 < n := by omega
        let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
        predRisk P X
            (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
          (1 + σ ^ 2) * C₂ * (Real.log (n : ℝ) / (n : ℝ)) + σ ^ 2 * ((d : ℝ) / (n : ℝ)) ∧
        ∀ {C_d : ℝ}, (d : ℝ) ≤ C_d * Real.log (n : ℝ) →
          predRisk P X
              (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
            ((1 + σ ^ 2) * C₂ + σ ^ 2 * C_d) * (Real.log (n : ℝ) / (n : ℝ)) := by
  obtain ⟨_, C₂, _, hC₂, hrate⟩ := criticalRadius_exponential_rate hγ hc₁ hc₂
  refine ⟨C₂, hC₂, fun {Ω} _ {P} _ {n d} hn2 {𝒳} _ _ {ρ} H _ _ _ _ M hμ_bd X ε σ hε hX_dist
      hX_full hX2 fStar hfStar ↦ ?_⟩
  intro hn δn
  obtain ⟨_, _, _, hdn_ub⟩ := hrate n hn2 M.μ M.mu_nonneg hμ_bd
  have hdn_le : δn ≤ C₂ * (Real.log (n : ℝ) / (n : ℝ)) := by
    simpa only [δn] using hdn_ub
  have hmain := akrr_random_predRisk_adaptiveModelClass_le H hn M hε hX_dist hX_full hX2 hfStar
  have hrate1 : predRisk P X
      (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
      (1 + σ ^ 2) * C₂ * (Real.log (n : ℝ) / (n : ℝ)) + σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
    have h1 : (1 + σ ^ 2) * δn ≤ (1 + σ ^ 2) * (C₂ * (Real.log (n : ℝ) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hdn_le (by positivity)
    linarith
  refine ⟨hrate1, fun {C_d} hd_bd ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_div : (d : ℝ) / (n : ℝ) ≤ C_d * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc (d : ℝ) / (n : ℝ) ≤ C_d * Real.log (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hd_bd hn_pos.le
      _ = C_d * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  have h2 : σ ^ 2 * ((d : ℝ) / (n : ℝ)) ≤ σ ^ 2 * (C_d * (Real.log (n : ℝ) / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hd_div (sq_nonneg σ)
  linarith

end MinimaxUpperRates

end Papers.arxiv_2605_11806
