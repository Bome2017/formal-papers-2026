module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.AsymptoticOMProperties
public import Papers.arxiv_2609_21985.KMedoids
public import Papers.arxiv_2609_21985.MixtureBounds
public import Papers.arxiv_2609_21985.ProfileSelection

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Generic Clustering Consistency Infrastructure for Sequence Mixtures

This module provides the shared probabilistic, asymptotic, and finite-sample clustering
consistency infrastructure used in Sections 3 and 4 of Ottavio Khalifa, *"Consistency of Optimal
Matching-based Clustering for Mixtures of Markov Chains"* (`arXiv:2609.21985v1`).

## Main declarations

- `IsGrowthCondition`: growth regime `N_n \to \infty` and `\log N_n / n \to 0` (`ass:growth`).
- `tendsto_sq_mul_exp_neg_of_growth`, `tendsto_sq_mul_exp_profile_of_growth`,
  `tendsto_empty_cluster_bound`, `tendsto_hoeffding_bound`, `tendsto_small_cluster_bound`:
  asymptotic decay bounds under `IsGrowthCondition`.
- `gammaIn`, `gammaOut`, `separationGap`, `IsSeparatedGamma`, `minWeight`: asymptotic within- and
  between-cluster dispersion, separation margin `\eta`, separation assumption (`ass:separation`,
  `ass:mc-separation`), and minimum mixture weight `w_{\min}`.
- `empOMDist`, `uniformDistEvent`, `uniform_omDist_concentration_of_pair_bounds`: empirical
  normalized OM distance matrix `\hat\gamma_n`, uniform concentration event
  `\mathcal{E}_{N,n}(\varepsilon)`, and generic pairwise union-bound transfer to `mixtureMeasure`.
- `hmm_omDist_concentration_explicit`: bounded-difference concentration for `omDistVec / n` on
  independent HMMs with explicit Paulin constant `36 M^2 t_{\mathrm{mix}}(R_1 \otimes R_2)`.
- `generic_bracketed_hac_finite_sample_bound`, `generic_pam_finite_sample_bound`,
  `generic_profile_k_selection_finite_sample_bound`, `generic_asymptotic_clustering_suite`:
  finite-sample and asymptotic consistency templates shared by Markov mixtures (Section 3) and
  multichannel HMM mixtures (Section 4).

## Source correspondence

- `main.tex` (Sections 3–4 and Section 6.2–6.3):
  - `ass:growth`: `IsGrowthCondition`.
  - `ass:separation` and `ass:mc-separation`: `gammaIn`, `gammaOut`, `separationGap`,
    `IsSeparatedGamma`.
  - `lem:uniform` (`\eqref{eq:uniform-centered-bound}`): `uniformDistEvent`,
    `uniform_omDist_concentration_of_pair_bounds`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Growth Condition, Separation Quantities, and Decay Lemmas -/

section GrowthAndSeparation

/-- Growth condition (`ass:growth`): `N_n \to \infty` and `\log N_n / n \to 0` as `n \to \infty`.
-/
def IsGrowthCondition (N_seq : ℕ → ℕ) : Prop :=
  Tendsto N_seq atTop atTop ∧
    Tendsto (fun n : ℕ ↦ Real.log (N_seq n) / (n : ℝ)) atTop (𝓝 0)

lemma isGrowthCondition_def (N_seq : ℕ → ℕ) :
    IsGrowthCondition N_seq ↔
      Tendsto N_seq atTop atTop ∧
        Tendsto (fun n : ℕ ↦ Real.log (N_seq n) / (n : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- Under `IsGrowthCondition`, `N_n^2 \exp(-c n) \to 0` for every `c > 0`. -/
lemma tendsto_sq_mul_exp_neg_of_growth {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (N_seq n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (N_seq n) / (n : ℝ) < c / 4 :=
    hG.2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 4))
  have hN1 : ∀ᶠ n : ℕ in atTop, 1 ≤ N_seq n := hG.1.eventually (eventually_ge_atTop 1)
  have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(c / 2) * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
  refine squeeze_zero_norm' ?_ hexp0
  filter_upwards [hlog, hN1, eventually_ge_atTop 1] with n hln hN hn
  have hN_pos : (0 : ℝ) < N_seq n := Nat.cast_pos.mpr hN
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq_eq : (N_seq n : ℝ) ^ 2 = Real.exp (2 * Real.log (N_seq n)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hN_pos]; norm_cast
  rw [hsq_eq, ← Real.exp_add, Real.exp_le_exp]
  have hln_mul : Real.log (N_seq n) < (c / 4) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln
  linarith

/-- Under `IsGrowthCondition`, for `\varepsilon_n = (\log N_n / n)^{3/8}` and any `c > 0`,
`N_n^2 \exp(-c \varepsilon_n^2 n) \to 0`. -/
lemma tendsto_sq_mul_exp_profile_of_growth {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      (N_seq n : ℝ) ^ 2 *
        Real.exp (-c * ((Real.log (N_seq n) / (n : ℝ)) ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ)))
      atTop (𝓝 0) := by
  have hN3 : ∀ᶠ n : ℕ in atTop, 3 ≤ N_seq n := hG.1.eventually (eventually_ge_atTop 3)
  have hx_small : ∀ᶠ n : ℕ in atTop,
      Real.log (N_seq n) / (n : ℝ) < min 1 ((c / 4) ^ (4 : ℕ)) :=
    hG.2.eventually (gt_mem_nhds (lt_min zero_lt_one (pow_pos (by linarith) 4)))
  have hN_inv : Tendsto (fun n : ℕ ↦ ((N_seq n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hG.1))
  refine squeeze_zero_norm' ?_ hN_inv
  filter_upwards [hN3, hx_small, eventually_ge_atTop 1] with n hN hx hn
  have hN_pos : (0 : ℝ) < N_seq n := Nat.cast_pos.mpr (by omega)
  have hN_ge3 : (3 : ℝ) ≤ N_seq n := by exact_mod_cast hN
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (N_seq n) := Real.log_pos (by linarith)
  set x : ℝ := Real.log (N_seq n) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hlog_pos hn_pos
  have hx_lt_c4 : x < (c / 4) ^ (4 : ℕ) := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_rpow_lt : x ^ ((1 : ℝ) / 4) < c / 4 := by
    have h1 : (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hc4_nn : 0 ≤ c / 4 := by linarith
    by_contra! hge
    have hpow := pow_le_pow_left₀ hc4_nn hge 4
    linarith
  have hsq_rpow : (x ^ ((3 : ℝ) / 8)) ^ 2 = x ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hmul_x : x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hcx : 4 * x ≤ c * x ^ ((3 : ℝ) / 4) := by
    have h1 : 4 * (x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) ≤ 4 * (x ^ ((3 : ℝ) / 4) * (c / 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left hx_rpow_lt.le (Real.rpow_nonneg hx_pos.le _)
    rw [hmul_x] at h1; linarith
  have hcxn : 4 * Real.log (N_seq n) ≤ c * x ^ ((3 : ℝ) / 4) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcx hn_pos.le
    have hxmul : x * (n : ℝ) = Real.log (N_seq n) := div_mul_cancel₀ _ hn_pos.ne'
    linarith [show 4 * x * (n : ℝ) = 4 * Real.log (N_seq n) by rw [mul_assoc, hxmul]]
  rw [Real.norm_of_nonneg (by positivity), hsq_rpow]
  have hsq_eq : (N_seq n : ℝ) ^ 2 = Real.exp (2 * Real.log (N_seq n)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hN_pos]; norm_cast
  rw [hsq_eq, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Under `N_n \to \infty`, `K (1 - w_{\min})^{N_n} \to 0` for `0 < w_{\min} \le 1`. -/
lemma tendsto_empty_cluster_bound {N_seq : ℕ → ℕ} (hN : Tendsto N_seq atTop atTop)
    (K : ℕ) {wMin : ℝ} (hwMin_pos : 0 < wMin) (hwMin_le : wMin ≤ 1) :
    Tendsto (fun n : ℕ ↦ (K : ℝ) * (1 - wMin) ^ (N_seq n)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ (1 - wMin) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa [mul_zero] using (hpow.comp hN).const_mul (K : ℝ)

/-- Under `N_n \to \infty`, `2 K \exp(-2 N_n \delta_0^2) \to 0` for `\delta_0 > 0`. -/
lemma tendsto_hoeffding_bound {N_seq : ℕ → ℕ} (hN : Tendsto N_seq atTop atTop)
    (K : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    Tendsto (fun n : ℕ ↦ 2 * (K : ℝ) * Real.exp (-2 * (N_seq n : ℝ) * δ₀ ^ 2)) atTop (𝓝 0) := by
  have hneg : -(2 * δ₀ ^ 2) < 0 := by nlinarith [sq_pos_of_pos hδ₀]
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * δ₀ ^ 2) * (N_seq n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).const_mul_atTop_of_neg hneg)
  have hrew : (fun n : ℕ ↦ 2 * (K : ℝ) * Real.exp (-2 * (N_seq n : ℝ) * δ₀ ^ 2)) =
      fun n : ℕ ↦ (2 * (K : ℝ)) * Real.exp (-(2 * δ₀ ^ 2) * (N_seq n : ℝ)) := by
    ext n; congr 2; ring
  rw [hrew]
  simpa [mul_zero] using hexp.const_mul (2 * (K : ℝ))

/-- Under `N_n \to \infty`, `K ((1 - w_{\min})^{N_n} + N_n (1 - w_{\min})^{N_n - 1}) \to 0`
for `0 < w_{\min} \le 1`. -/
lemma tendsto_small_cluster_bound {N_seq : ℕ → ℕ} (hN : Tendsto N_seq atTop atTop)
    (K : ℕ) {wMin : ℝ} (hwMin_pos : 0 < wMin) (hwMin_le : wMin ≤ 1) :
    Tendsto (fun n : ℕ ↦
      (K : ℝ) * ((1 - wMin) ^ (N_seq n) + (N_seq n : ℝ) * (1 - wMin) ^ (N_seq n - 1)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 - wMin) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 - wMin) ^ (m - 1)) atTop (𝓝 0) := by
    by_cases hw1 : wMin = 1
    · subst hw1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : m - 1 ≠ 0 := by omega
      simp [sub_self, zero_pow hm1]
    · have hq_pos : 0 < 1 - wMin := by
        have : wMin < 1 := lt_of_le_of_ne hwMin_le hw1; linarith
      have hq_lt1 : 1 - wMin < 1 := by linarith
      set α : ℝ := -Real.log (1 - wMin)
      have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hq_pos hq_lt1)
      have hbd : Tendsto (fun m : ℕ ↦ (2 / (α ^ 2 * (1 - wMin))) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [Real.norm_of_nonneg (by positivity)]
      have hpow_eq : (1 - wMin) ^ (m - 1) = (1 - wMin) ^ m / (1 - wMin) := by
        have hsub : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hsub, pow_succ]
        exact (mul_div_cancel_right₀ _ hq_pos.ne').symm
      have hexp_le : (1 - wMin) ^ m ≤ 2 / (α * (m : ℝ)) ^ 2 := by
        have h1' : (1 - wMin) ^ m = (Real.exp (α * (m : ℝ)))⁻¹ := by
          rw [← Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
          congr 1; dsimp [α]; ring
        have h2' : (α * (m : ℝ)) ^ 2 / 2 ≤ Real.exp (α * (m : ℝ)) := by
          have := Real.sum_le_exp_of_nonneg (mul_nonneg hα_pos.le hm_pos.le) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith [mul_nonneg hα_pos.le hm_pos.le]
        rw [h1', inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      rw [hpow_eq]
      calc (m : ℝ) * ((1 - wMin) ^ m / (1 - wMin))
          ≤ (m : ℝ) * ((2 / (α * (m : ℝ)) ^ 2) / (1 - wMin)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le hq_pos.le) hm_pos.le
        _ = (2 / (α ^ 2 * (1 - wMin))) / (m : ℝ) := by
            field_simp [hm_pos.ne', hα_pos.ne', hq_pos.ne']
  have hsum := ((h1.comp hN).add (h2.comp hN)).const_mul (K : ℝ)
  simpa [add_zero, mul_zero] using hsum

/-- Limit `\sqrt{\log n / n} \to 0` as `n \to \infty`. -/
lemma tendsto_sqrt_log_div_atTop_pub :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h
    exact h1.comp tendsto_natCast_atTop_atTop
  have hcomp : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ fun n : ℕ ↦ Real.log n / (n : ℝ))
      atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hlog
  rw [Real.sqrt_zero] at hcomp; exact hcomp

/-- Maximum within-cluster asymptotic dispersion `\Gamma_{\mathrm{in}} = \max_k \Gamma_{k,k}`
(returning `0` when `K = 0`). -/
noncomputable def gammaIn {K : ℕ} (Γ : Fin K → Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).Nonempty then
    Finset.univ.sup' h (fun k ↦ Γ k k)
  else 0

/-- Minimum between-cluster asymptotic separation
`\Gamma_{\mathrm{out}} = \min_{k \neq k'} \Gamma_{k,k'}` (returning `0` when `K < 2`). -/
noncomputable def gammaOut {K : ℕ} (Γ : Fin K → Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin K)).offDiag.inf' h (fun p ↦ Γ p.1 p.2)
  else 0

/-- Signed separation margin `\eta = \Gamma_{\mathrm{out}} - \Gamma_{\mathrm{in}}`. -/
noncomputable def separationGap {K : ℕ} (Γ : Fin K → Fin K → ℝ) : ℝ :=
  gammaOut Γ - gammaIn Γ

lemma separationGap_def {K : ℕ} (Γ : Fin K → Fin K → ℝ) :
    separationGap Γ = gammaOut Γ - gammaIn Γ := rfl

/-- Separation condition (`ass:separation` / `ass:mc-separation`): `0 < \eta`. -/
def IsSeparatedGamma {K : ℕ} (Γ : Fin K → Fin K → ℝ) : Prop :=
  0 < separationGap Γ

lemma isSeparatedGamma_iff {K : ℕ} (Γ : Fin K → Fin K → ℝ) :
    IsSeparatedGamma Γ ↔ 0 < separationGap Γ := Iff.rfl

lemma le_gammaIn {K : ℕ} (Γ : Fin K → Fin K → ℝ) (k : Fin K) : Γ k k ≤ gammaIn Γ := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  simp only [gammaIn, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin K ↦ Γ j j) (Finset.mem_univ k)

lemma gammaIn_nonneg {K : ℕ} {Γ : Fin K → Fin K → ℝ} (hΓ : ∀ k, 0 ≤ Γ k k) :
    0 ≤ gammaIn Γ := by
  by_cases hne : (Finset.univ : Finset (Fin K)).Nonempty
  · obtain ⟨k, _⟩ := hne; exact (hΓ k).trans (le_gammaIn Γ k)
  · simp [gammaIn, hne]

lemma gammaOut_le {K : ℕ} (Γ : Fin K → Fin K → ℝ) {k k' : Fin K} (hkk' : k ≠ k') :
    gammaOut Γ ≤ Γ k k' := by
  have hmem : (k, k') ∈ (Finset.univ : Finset (Fin K)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ k, Finset.mem_univ k', hkk'⟩
  have hne : (Finset.univ : Finset (Fin K)).offDiag.Nonempty := ⟨(k, k'), hmem⟩
  simp only [gammaOut, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun p : Fin K × Fin K ↦ Γ p.1 p.2) hmem

lemma gammaIn_le_of_forall {K : ℕ} (hK : 1 ≤ K) {Γ : Fin K → Fin K → ℝ} {u : ℝ}
    (hu : ∀ k : Fin K, Γ k k ≤ u) : gammaIn Γ ≤ u := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  simp only [gammaIn, hne, ↓reduceDIte]
  exact Finset.sup'_le hne _ fun k _ ↦ hu k

lemma le_gammaOut_of_forall {K : ℕ} (hK : 2 ≤ K) {Γ : Fin K → Fin K → ℝ} {v : ℝ}
    (hv : ∀ k k' : Fin K, k ≠ k' → v ≤ Γ k k') : v ≤ gammaOut Γ := by
  have hmem : ((⟨0, by omega⟩ : Fin K), (⟨1, by omega⟩ : Fin K)) ∈
      (Finset.univ : Finset (Fin K)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩
  have hne : (Finset.univ : Finset (Fin K)).offDiag.Nonempty := ⟨_, hmem⟩
  simp only [gammaOut, hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ fun p hp ↦ hv p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

/-- Minimum mixture weight `w_{\min} = \min_k w_k` (returning `0` when `K = 0`). -/
noncomputable def minWeight {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).Nonempty then
    Finset.univ.inf' h w
  else 0

lemma minWeight_le {K : ℕ} (w : Fin K → ℝ) (k : Fin K) : minWeight w ≤ w k := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  simp only [minWeight, hne, ↓reduceDIte]
  exact Finset.inf'_le w (Finset.mem_univ k)

lemma minWeight_pos {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    0 < minWeight w := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  simp only [minWeight, hne, ↓reduceDIte]
  exact (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hw k

lemma minWeight_le_half {K : ℕ} (hK : 2 ≤ K) {w : Fin K → ℝ} (hw : IsProbDist w) :
    minWeight w ≤ 1 / 2 := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [minWeight, hne, ↓reduceDIte]
  exact wMin_le_half_of_isProbDist hK hw

/-- Empirical normalized Optimal Matching distance matrix
`\hat\gamma_n(i, j) = \frac{1}{n} d_{\mathrm{OM}}(X_i, X_j)`. -/
noncomputable def empOMDist {Alpha : Type*} {N n : ℕ}
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ)
    (X : Fin N → Fin n → Alpha) (i j : Fin N) : ℝ :=
  omDistVec cSub δ δ (X i) (X j) / (n : ℝ)

lemma empOMDist_def {Alpha : Type*} {N n : ℕ}
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ)
    (X : Fin N → Fin n → Alpha) (i j : Fin N) :
    empOMDist cSub δ X i j = omDistVec cSub δ δ (X i) (X j) / (n : ℝ) := rfl

lemma empOMDist_nonneg {Alpha : Type*} {N n : ℕ} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ) (X : Fin N → Fin n → Alpha) (i j : Fin N) :
    0 ≤ empOMDist cSub δ X i j :=
  div_nonneg (omDissim_nonneg hcost.toIsOMCost _ _) (Nat.cast_nonneg n)

lemma empOMDist_self {Alpha : Type*} {N n : ℕ} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ) (X : Fin N → Fin n → Alpha) (i : Fin N) :
    empOMDist cSub δ X i i = 0 := by
  simp [empOMDist, omDistVec_def, omDissim_self hcost.toIsOMCost]

lemma empOMDist_symm {Alpha : Type*} {N n : ℕ} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ) (X : Fin N → Fin n → Alpha) (i j : Fin N) :
    empOMDist cSub δ X i j = empOMDist cSub δ X j i := by
  simp [empOMDist, omDistVec_def, omDissim_symm hcost]

lemma empOMDist_le_maxSubst {Alpha : Type*} [Fintype Alpha] {N n : ℕ}
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ) (X : Fin N → Fin n → Alpha) (i j : Fin N) :
    empOMDist cSub δ X i j ≤ maxSubst cSub := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empOMDist, maxSubst_nonneg hcost.toIsOMCost]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [empOMDist, div_le_iff₀ hn_pos, omDistVec_def]
    exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn

/-- Uniform distance-matrix concentration event `\mathcal{E}_{N,n}(\varepsilon)`:
`|\hat\gamma_n(i, j) - \Gamma^{(n)}_{Z_i, Z_j}| \le \varepsilon` for all `i < j`. -/
def uniformDistEvent {Alpha : Type*} {N K n : ℕ}
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (Γ_n : Fin K → Fin K → ℝ) (ε : ℝ) :
    Set (Fin N → Fin K × (Fin n → Alpha)) :=
  {ω | ∀ i j : Fin N, i < j →
    |empOMDist cSub δ (fun m ↦ (ω m).2) i j - Γ_n (ω i).1 (ω j).1| ≤ ε}

lemma uniformDistEvent_def {Alpha : Type*} {N K n : ℕ}
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (Γ_n : Fin K → Fin K → ℝ) (ε : ℝ) :
    uniformDistEvent cSub δ Γ_n ε =
      {ω : Fin N → Fin K × (Fin n → Alpha) | ∀ i j : Fin N, i < j →
        |empOMDist cSub δ (fun m ↦ (ω m).2) i j - Γ_n (ω i).1 (ω j).1| ≤ ε} := rfl

/-- Upgrading `uniformDistEvent` (`i < j`) to all `i \neq j` when `\Gamma^{(n)}` is symmetric. -/
lemma abs_empOMDist_sub_le_of_mem_uniformDistEvent {Alpha : Type*} {N K n : ℕ}
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {Γ_n : Fin K → Fin K → ℝ} (hΓ_symm : ∀ k k', Γ_n k k' = Γ_n k' k) {ε : ℝ}
    {ω : Fin N → Fin K × (Fin n → Alpha)} (hω : ω ∈ uniformDistEvent cSub δ Γ_n ε)
    {i j : Fin N} (hij : i ≠ j) :
    |empOMDist cSub δ (fun m ↦ (ω m).2) i j - Γ_n (ω i).1 (ω j).1| ≤ ε := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hω i j hlt
  · rw [empOMDist_symm hcost _ i j, hΓ_symm (ω i).1 (ω j).1]
    exact hω j i hgt

/-- Helper verifying that the pushforward of a probability measure along a measurable map is a
probability measure. -/
lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Helper verifying product-map commutativity `(μ₁.map f₁).prod (μ₂.map f₂) =
(μ₁.prod μ₂).map (Prod.map f₁ f₂)` for probability measures. -/
lemma prod_map_eq_map_prodMap {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (μ₁.map f₁).prod (μ₂.map f₂) = (μ₁.prod μ₂).map (Prod.map f₁ f₂) := by
  have : IsProbabilityMeasure (μ₁.map f₁) := isProbabilityMeasure_map_of_measurable μ₁ hf₁
  have : IsProbabilityMeasure (μ₂.map f₂) := isProbabilityMeasure_map_of_measurable μ₂ hf₂
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hpre : Prod.map f₁ f₂ ⁻¹' (s ×ˢ t) = (f₁ ⁻¹' s) ×ˢ (f₂ ⁻¹' t) := by ext; simp
  rw [Measure.map_apply (hf₁.prodMap hf₂) (hs.prod ht), hpre, Measure.prod_prod,
    Measure.map_apply hf₁ hs, Measure.map_apply hf₂ ht]

/-- Generic uniform concentration bound on `mixtureMeasure` from per-pair exponential tail bounds
on component PMF products. -/
theorem uniform_omDist_concentration_of_pair_bounds
    {Alpha : Type*} [Fintype Alpha] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K n : ℕ} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (w : Fin K → ℝ) (hw : IsProbDist w) (compPMF : Fin K → PMF (Fin n → Alpha))
    (Γ_n : Fin K → Fin K → ℝ) {Cstar ε : ℝ}
    (hpair : ∀ k k' : Fin K,
      ((compPMF k).toMeasure.prod (compPMF k').toMeasure).real
        {p : (Fin n → Alpha) × (Fin n → Alpha) |
          ε < |omDistVec cSub δ δ p.1 p.2 / (n : ℝ) - Γ_n k k'|} ≤
        2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) :
    (mixtureMeasure N w hw compPMF).real (uniformDistEvent cSub δ Γ_n ε)ᶜ ≤
      (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar) := by
  let μ := mixtureMeasure N w hw compPMF
  have : IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hcompl_eq : (uniformDistEvent cSub δ Γ_n ε)ᶜ =
      ⋃ p ∈ pairs, ⋃ k ∈ (Finset.univ : Finset (Fin K)), ⋃ k' ∈ (Finset.univ : Finset (Fin K)),
        {ω : Fin N → Fin K × (Fin n → Alpha) |
          (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
            ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|} := by
    ext ω
    simp only [Set.mem_compl_iff, uniformDistEvent, Set.mem_ofPred_eq, not_forall, not_le,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, pairs]
    constructor
    · rintro ⟨i, j, hij, hgt⟩
      exact ⟨(i, j), hij, (ω i).1, trivial, (ω j).1, trivial, rfl, rfl, hgt⟩
    · rintro ⟨⟨i, j⟩, hij, k, -, k', -, hk, hk', hgt⟩
      exact ⟨i, j, hij, hk.symm ▸ hk'.symm ▸ hgt⟩
  have hper_pair : ∀ p ∈ pairs,
      μ.real (⋃ k ∈ (Finset.univ : Finset (Fin K)), ⋃ k' ∈ (Finset.univ : Finset (Fin K)),
        {ω : Fin N → Fin K × (Fin n → Alpha) |
          (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
            ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|}) ≤
        2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar) := by
    intro p hp
    have hij : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
    have hinner : ∀ k : Fin K,
        μ.real (⋃ k' ∈ (Finset.univ : Finset (Fin K)),
          {ω : Fin N → Fin K × (Fin n → Alpha) |
            (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
              ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|}) ≤
          w k * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) := by
      intro k
      refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
      have hkk' : ∀ k' : Fin K,
          μ.real {ω : Fin N → Fin K × (Fin n → Alpha) |
              (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
                ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|} ≤
            w k * w k' * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) := by
        intro k'
        let E : Set ((Fin n → Alpha) × (Fin n → Alpha)) :=
          {q | ε < |omDistVec cSub δ δ q.1 q.2 / (n : ℝ) - Γ_n k k'|}
        have hprob := prob_pair_given_labels (N := N) w hw compPMF hij k k' E
        have hreal : μ.real {ω | (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
            ((ω p.1).2, (ω p.2).2) ∈ E} =
            (w k * w k') * ((compPMF k).toMeasure.prod (compPMF k').toMeasure).real E := by
          rw [MeasureTheory.measureReal_def, hprob, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (mul_nonneg (hw.nonneg k) (hw.nonneg k'))]; rfl
        change μ.real {ω | (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧ ((ω p.1).2, (ω p.2).2) ∈ E} ≤ _
        rw [hreal]
        exact mul_le_mul_of_nonneg_left (hpair k k') (mul_nonneg (hw.nonneg k) (hw.nonneg k'))
      calc ∑ k' ∈ (Finset.univ : Finset (Fin K)),
            μ.real {ω | (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
              ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|}
        _ ≤ ∑ k' : Fin K, w k * w k' * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) :=
            Finset.sum_le_sum fun k' _ ↦ hkk' k'
        _ = w k * (∑ k' : Fin K, w k') * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
        _ = w k * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) := by rw [hw.sum_eq_one, mul_one]
    calc ∑ k ∈ (Finset.univ : Finset (Fin K)),
          μ.real (⋃ k' ∈ (Finset.univ : Finset (Fin K)),
            {ω | (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
              ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|})
      _ ≤ ∑ k : Fin K, w k * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) :=
          Finset.sum_le_sum fun k _ ↦ hinner k
      _ = (∑ k : Fin K, w k) * (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) :=
          (Finset.sum_mul _ _ _).symm
      _ = 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar) := by rw [hw.sum_eq_one, one_mul]
  have hpairs_card : 2 * pairs.card ≤ N ^ 2 := by
    let pairsGt : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1
    have hdisj : Disjoint pairs pairsGt := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [pairs, pairsGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hcard_eq : pairsGt.card = pairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun p hp ↦ ⟨(p.2, p.1), ?_, by simp⟩)
      · simp only [pairs, pairsGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · simp only [pairs, pairsGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    have hunion : (pairs ∪ pairsGt).card ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hunion
    linarith [show N * N = N ^ 2 by ring]
  rw [hcompl_eq]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ p ∈ pairs,
        μ.real (⋃ k ∈ (Finset.univ : Finset (Fin K)), ⋃ k' ∈ (Finset.univ : Finset (Fin K)),
          {ω | (ω p.1).1 = k ∧ (ω p.2).1 = k' ∧
            ε < |empOMDist cSub δ (fun m ↦ (ω m).2) p.1 p.2 - Γ_n k k'|})
    _ ≤ ∑ _p ∈ pairs, (2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar)) :=
        Finset.sum_le_sum fun p hp ↦ hper_pair p hp
    _ = (2 * (pairs.card : ℝ)) * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpairs_card) (Real.exp_pos _).le

/-- Bounded-difference exponential concentration for `omDistVec / n` on two independent HMMs with
explicit Paulin constant `36 M^2 t_{\mathrm{mix}}(R_1 \otimes R_2)`. -/
theorem hmm_omDist_concentration_explicit
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Fintype Alpha] [Nonempty Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredAperiodicStochastic R₁) (hR₂ : IsIrredAperiodicStochastic R₂)
    {μ₁ : Z₁ → ℝ} {μ₂ : Z₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    let P₁ := hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁
    let P₂ := hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂
    let C := 36 * maxSubst cSub ^ 2 *
      (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ)
    (P₁.prod P₂).real {ω |
      s ≤ |omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
          (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) / (n : ℝ) -
        ∫ ω', omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω'.1 i.1)
          (fun j : Fin n ↦ hmmObs φ₂ ω'.2 j.1) / (n : ℝ) ∂(P₁.prod P₂)|} ≤
      2 * Real.exp (-2 * s ^ 2 * (n : ℝ) / C) := by
  classical
  dsimp only
  let f : (Fin n → Alpha) → (Fin n → Alpha) → ℝ := fun x y ↦ omDistVec cSub δ δ x y / (n : ℝ)
  let c : Fin n → ℝ := fun _ ↦ 2 * maxSubst cSub / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_nn : 0 ≤ maxSubst cSub := maxSubst_nonneg hcost.toIsOMCost
  have hbd : ∀ x x' y y' : Fin n → Alpha, ∀ i : Fin n,
      (∀ j, j ≠ i → x j = x' j ∧ y j = y' j) → |f x y - f x' y'| ≤ c i := by
    intro x x' y y' i hdiff
    dsimp only [f, c]
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hx_card : (Finset.univ.filter (fun j : Fin n ↦ x j ≠ x' j)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({i} : Finset (Fin n))) (fun j hj ↦ ?_)).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_singleton]; by_contra hne; exact hj (hdiff j hne).1
    have hy_card : (Finset.univ.filter (fun j : Fin n ↦ y j ≠ y' j)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({i} : Finset (Fin n))) (fun j hj ↦ ?_)).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_singleton]; by_contra hne; exact hj (hdiff j hne).2
    have h1 := abs_omDistVec_sub_le hcost x x' y y
    have h2 := abs_omDistVec_sub_le hcost x' x' y y'
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero, zero_add] at h1 h2
    have h1' : |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y| ≤ maxSubst cSub :=
      h1.trans (mul_le_of_le_one_right hM_nn (by exact_mod_cast hx_card))
    have h2' : |omDistVec cSub δ δ x' y - omDistVec cSub δ δ x' y'| ≤ maxSubst cSub :=
      h2.trans (mul_le_of_le_one_right hM_nn (by exact_mod_cast hy_card))
    calc |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y'|
        = |(omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y) +
            (omDistVec cSub δ δ x' y - omDistVec cSub δ δ x' y')| := by ring_nf
      _ ≤ |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y| +
            |omDistVec cSub δ δ x' y - omDistVec cSub δ δ x' y'| := abs_add_le _ _
      _ ≤ maxSubst cSub + maxSubst cSub := add_le_add h1' h2'
      _ = 2 * maxSubst cSub := by ring
  have hconc := paulin_hmm_concentration hR₁ hR₂ hμ₁ hμ₂ (ν₁ := ν₁) (ν₂ := ν₂) hφ₁ hφ₂
    (fun _ ↦ by positivity) hbd hs
  have hsum_c : ∑ _i : Fin n, c _i ^ 2 = 4 * maxSubst cSub ^ 2 / (n : ℝ) := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hexp_eq :
      -2 * s ^ 2 /
        (9 * (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ) *
          ∑ i : Fin n, c i ^ 2) =
      -2 * s ^ 2 * (n : ℝ) /
        (36 * maxSubst cSub ^ 2 *
          (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ)) := by
    rw [hsum_c]
    by_cases hC0 : (36 * maxSubst cSub ^ 2 *
        (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ)) = 0
    · have hM0 : maxSubst cSub = 0 := by
        have ht : (1 : ℝ) ≤
            (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ) := by
          have hk := isIrredAperiodicStochastic_kronecker hR₁ hR₂
          have hst := stationaryDist_kronecker hR₁ hR₂
          exact_mod_cast (hst ▸ one_le_tmix hk)
        nlinarith [sq_nonneg (maxSubst cSub)]
      simp [hM0]
    · field_simp [hn_pos.ne', hC0]; ring
  rw [← hexp_eq]; exact hconc

end GrowthAndSeparation

/-! ### 2. Generic Finite-Sample & Asymptotic Clustering Consistency Templates -/

section GenericClusteringConsistency

/-- Generic finite-sample bound for any bracketed HAC linkage on `mixtureMeasure`. -/
theorem generic_bracketed_hac_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K n : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (w : Fin K → ℝ) (hw : IsProbDist w) (compPMF : Fin K → PMF (Fin n → Alpha))
    (Γ Γ_n : Fin K → Fin K → ℝ) (hΓ_nn : ∀ k, 0 ≤ Γ k k)
    (hΓ_symm : ∀ k k', Γ_n k k' = Γ_n k' k)
    {wMin B ε Cstar : ℝ} (hB_nn : 0 ≤ B) (hwMin : ∀ k : Fin K, wMin ≤ w k)
    (hBias_in : ∀ k : Fin K, Γ_n k k ≤ Γ k k + B * Real.sqrt (Real.log n / (n : ℝ)))
    (hBias_out : ∀ k k' : Fin K, k ≠ k' →
      Γ k k' - B * Real.sqrt (Real.log n / (n : ℝ)) ≤ Γ_n k k')
    (hgap : B * Real.sqrt (Real.log n / (n : ℝ)) + ε < separationGap Γ / 2)
    (hε : 0 ≤ ε)
    (hunif : (mixtureMeasure N w hw compPMF).real (uniformDistEvent cSub δ Γ_n ε)ᶜ ≤
      (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar))
    (L : (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hL : ∀ d : Fin N → Fin N → ℝ, IsBracketedLinkage d (L d)) :
    (mixtureMeasure N w hw compPMF).real
        {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) L K ≠
          truePartition (fun m ↦ (ω m).1)} ≤
      (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar) + (K : ℝ) * (1 - wMin) ^ N := by
  let law := mixtureMeasure N w hw compPMF
  have : IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure law := Measure.pi.instIsProbabilityMeasure _
  have hsub : {ω : Fin N → Fin K × (Fin n → Alpha) |
      hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) L K ≠
        truePartition (fun m ↦ (ω m).1)} ⊆
      (uniformDistEvent cSub δ Γ_n ε)ᶜ ∪
        {ω | ∃ k : Fin K, clusterClass (fun m ↦ (ω m).1) k = ∅} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq,
      not_exists] at hnot
    obtain ⟨hE, hne_emp⟩ := hnot
    let Z : Fin N → Fin K := fun m ↦ (ω m).1
    let d : Fin N → Fin N → ℝ := empOMDist cSub δ (fun m ↦ (ω m).2)
    set r_n : ℝ := B * Real.sqrt (Real.log n / (n : ℝ))
    have hr_nn : 0 ≤ r_n := mul_nonneg hB_nn (Real.sqrt_nonneg _)
    have hne : ∀ k : Fin K, (clusterClass Z k).Nonempty := fun k ↦
      Finset.nonempty_iff_ne_empty.mpr (hne_emp k)
    exact hω (by
      rw [hacPartition_def, hacPartitionOfLinkage_def, dite_eq_left ⟨by omega, hKN⟩]
      exact hac_eq_truePartition_of_bounds Z d (L d) (hacSequence (L d))
        (u := gammaIn Γ + r_n + ε) (v := gammaOut Γ - r_n - ε)
        (by omega) hKN hne
        (fun i j hij ↦ by
          rcases eq_or_ne i j with rfl | hne_ij
          · dsimp only [d]; rw [empOMDist_self hcost]; linarith [gammaIn_nonneg hΓ_nn]
          · have habs := abs_empOMDist_sub_le_of_mem_uniformDistEvent hcost hΓ_symm hE hne_ij
            have h1 : d i j - Γ_n (Z i) (Z j) ≤ ε := (abs_sub_le_iff.mp habs).1
            rw [hij] at h1
            linarith [hBias_in (Z j), le_gammaIn Γ (Z j)])
        (fun i j hij ↦ by
          have hne_ij : i ≠ j := fun h ↦ hij (congrArg Z h)
          have habs := abs_empOMDist_sub_le_of_mem_uniformDistEvent hcost hΓ_symm hE hne_ij
          have h2 : Γ_n (Z i) (Z j) - d i j ≤ ε := (abs_sub_le_iff.mp habs).2
          linarith [hBias_out (Z i) (Z j) hij, gammaOut_le Γ hij])
        (by dsimp [separationGap] at hgap; linarith)
        (hL d) (isHACSequence_hacSequence (L d)))
  exact (MeasureTheory.measureReal_mono hsub).trans
    ((MeasureTheory.measureReal_union_le _ _).trans
      (add_le_add hunif (prob_exists_empty_cluster_le w hw compPMF hwMin)))

/-- Generic finite-sample PAM bound on `mixtureMeasure`. -/
theorem generic_pam_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K n : ℕ} (hK : 2 ≤ K)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (w : Fin K → ℝ) (hw : IsProbDist w) (compPMF : Fin K → PMF (Fin n → Alpha))
    (Γ Γ_n : Fin K → Fin K → ℝ) (hΓ_nn : ∀ k, 0 ≤ Γ k k)
    (hΓ_symm : ∀ k k', Γ_n k k' = Γ_n k' k)
    {r δ₀ B Cstar : ℝ} {N₀ : ℕ}
    (hwMin_pos : 0 < minWeight w)
    (hsep : IsSeparatedGamma Γ)
    (hr_pos : 0 < r) (hr_lt : r < minWeight w * separationGap Γ / 16)
    (hδ₀ : δ₀ = minWeight w / 2)
    (hN₀ : N₀ = Nat.ceil (16 * (gammaIn Γ + r) / (minWeight w * separationGap Γ)))
    (hN : max N₀ K ≤ N)
    (hB_nn : 0 ≤ B)
    (hBias_in : ∀ k : Fin K, Γ_n k k ≤ Γ k k + B * Real.sqrt (Real.log n / (n : ℝ)))
    (hBias_out : ∀ k k' : Fin K, k ≠ k' →
      Γ k k' - B * Real.sqrt (Real.log n / (n : ℝ)) ≤ Γ_n k k')
    (hb_lt : B * Real.sqrt (Real.log n / (n : ℝ)) < r)
    (hunif : (mixtureMeasure N w hw compPMF).real
        (uniformDistEvent cSub δ Γ_n (r - B * Real.sqrt (Real.log n / (n : ℝ))))ᶜ ≤
      (N : ℝ) ^ 2 *
        Real.exp (-2 * (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 * (n : ℝ) / Cstar))
    (M₀ : (Fin N → Fin K × (Fin n → Alpha)) → Finset (Fin N))
    (hM₀ : ∀ ω, (M₀ ω).card = K) :
    (mixtureMeasure N w hw compPMF).real
        {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
          (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ ω)) ≠
            truePartition (fun m ↦ (ω m).1)} ≤
      (N : ℝ) ^ 2 *
        Real.exp (-2 * (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 * (n : ℝ) / Cstar) +
        2 * (K : ℝ) * Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) := by
  let law := mixtureMeasure N w hw compPMF
  have : IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure law := Measure.pi.instIsProbabilityMeasure _
  set b_n : ℝ := B * Real.sqrt (Real.log n / (n : ℝ))
  have hb_nn : 0 ≤ b_n := mul_nonneg hB_nn (Real.sqrt_nonneg _)
  have hwMin_half : minWeight w ≤ 1 / 2 := minWeight_le_half hK hw
  have hsub : {ω : Fin N → Fin K × (Fin n → Alpha) |
      pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
        (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ ω)) ≠
          truePartition (fun m ↦ (ω m).1)} ⊆
      (uniformDistEvent cSub δ Γ_n (r - b_n))ᶜ ∪
        {ω | ¬ labelFreqEvent (fun m ↦ (ω m).1) w δ₀} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq] at hnot
    obtain ⟨hE, hW⟩ := hnot
    let Z : Fin N → Fin K := fun m ↦ (ω m).1
    let d : Fin N → Fin N → ℝ := empOMDist cSub δ (fun m ↦ (ω m).2)
    have hΓ_in_bd : ∀ k : Fin K, Γ_n k k ≤ gammaIn Γ + b_n := fun k ↦
      (hBias_in k).trans (by linarith [le_gammaIn Γ k])
    have hΓ_out_bd : ∀ k k' : Fin K, k ≠ k' → gammaOut Γ - b_n ≤ Γ_n k k' := fun k k' hkk' ↦
      (by linarith [gammaOut_le Γ hkk'] : gammaOut Γ - b_n ≤ Γ k k' - b_n).trans
        (hBias_out k k' hkk')
    exact hω (pamPartition_eq_truePartition_of_bounds Z d Γ_n w hK hwMin_pos hwMin_half
      hsep rfl (gammaIn_nonneg hΓ_nn) hr_pos hr_lt hδ₀ hN₀ hN hb_nn hb_lt
      (empOMDist_nonneg hcost _) (empOMDist_self hcost _)
      (fun i j hij ↦ abs_empOMDist_sub_le_of_mem_uniformDistEvent hcost hΓ_symm hE hij)
      hΓ_in_bd hΓ_out_bd (minWeight_le w) hW (isOneSwapLocalOpt_pamMedoids d K (M₀ ω) (hM₀ ω)))
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ K) ((le_max_right N₀ K).trans hN)
  exact (MeasureTheory.measureReal_mono hsub).trans
    ((MeasureTheory.measureReal_union_le _ _).trans
      (add_le_add hunif (prob_labelFreqEvent_compl_le w hw compPMF hN1 (by linarith))))

/-- Generic finite-sample cluster-number selection bound (`thm:K-selection`) on `mixtureMeasure`.
-/
theorem generic_profile_k_selection_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K n : ℕ} (hK : 2 ≤ K) (hN3 : 3 ≤ N)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (w : Fin K → ℝ) (hw : IsProbDist w) (compPMF : Fin K → PMF (Fin n → Alpha))
    (Γ Γ_n : Fin K → Fin K → ℝ) (hΓ_symm : ∀ k k', Γ_n k k' = Γ_n k' k)
    {wMin B Cstar : ℝ} (hwMin : ∀ k : Fin K, wMin ≤ w k)
    (hBias_in : ∀ k : Fin K, Γ_n k k ≤ Γ k k + B * Real.sqrt (Real.log n / (n : ℝ)))
    (hBias_out : ∀ k k' : Fin K, k ≠ k' →
      Γ k k' - B * Real.sqrt (Real.log n / (n : ℝ)) ≤ Γ_n k k')
    (h1 : 2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8) <
      (separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) -
        2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) *
        (Real.log (N : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4))
    (h2 : Real.sqrt (2 * maxSubst cSub * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) <
      separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) -
        2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8))
    (h3 : maxSubst cSub * (Real.log (N : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) <
      separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) -
        2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8))
    (hunif : (mixtureMeasure N w hw compPMF).real
        (uniformDistEvent cSub δ Γ_n ((Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)))ᶜ ≤
      (N : ℝ) ^ 2 *
        Real.exp (-2 * ((Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ) / Cstar)) :
    (mixtureMeasure N w hw compPMF).real
        {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) (Real.log (N : ℝ) / (n : ℝ)) ≠ K} ≤
      (N : ℝ) ^ 2 *
        Real.exp (-2 * ((Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ) / Cstar) +
        (K : ℝ) * ((1 - wMin) ^ N + (N : ℝ) * (1 - wMin) ^ (N - 1)) := by
  let law := mixtureMeasure N w hw compPMF
  have : IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure law := Measure.pi.instIsProbabilityMeasure _
  set x : ℝ := Real.log (N : ℝ) / (n : ℝ)
  set ε : ℝ := x ^ ((3 : ℝ) / 8)
  set r_n : ℝ := B * Real.sqrt (Real.log n / (n : ℝ))
  set β : ℝ := separationGap Γ - 2 * r_n - 2 * ε
  have hx_nn : 0 ≤ x :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg n)
  have hε_nn : 0 ≤ ε := Real.rpow_nonneg hx_nn _
  have hsub : {ω : Fin N → Fin K × (Fin n → Alpha) |
      kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) x ≠ K} ⊆
      (uniformDistEvent cSub δ Γ_n ε)ᶜ ∪
        {ω | ∃ k : Fin K, (clusterClass (fun m ↦ (ω m).1) k).card < 2} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq,
      not_exists, not_lt] at hnot
    obtain ⟨hE, hcard2⟩ := hnot
    let Z : Fin N → Fin K := fun m ↦ (ω m).1
    let d : Fin N → Fin N → ℝ := empOMDist cSub δ (fun m ↦ (ω m).2)
    have hΓ_in_bd : ∀ k : Fin K, Γ_n k k ≤ gammaIn Γ + r_n := fun k ↦
      (hBias_in k).trans (by linarith [le_gammaIn Γ k])
    have hΓ_out_bd : ∀ k k' : Fin K, k ≠ k' → gammaOut Γ - r_n ≤ Γ_n k k' := fun k k' hkk' ↦
      (by linarith [gammaOut_le Γ hkk'] : gammaOut Γ - r_n ≤ Γ k k' - r_n).trans
        (hBias_out k k' hkk')
    have hrec := kHatProfile_eq_of_bounds Z d Γ_n (M := maxSubst cSub) (x := x) (ε := ε)
      (u₀ := gammaIn Γ + r_n) (v₀ := gammaOut Γ - r_n) (β := β) hK hx_nn hε_nn
      (fun i j ↦ ⟨empOMDist_nonneg hcost _ i j, empOMDist_le_maxSubst hcost _ i j⟩)
      (fun i j hij ↦ abs_empOMDist_sub_le_of_mem_uniformDistEvent hcost hΓ_symm hE hij)
      hΓ_in_bd hΓ_out_bd (by dsimp only [β, separationGap]; ring) hcard2
      (by simpa [β, r_n, mul_assoc] using h1)
      (by simpa [β, r_n, mul_assoc] using h2)
      (by simpa [β, r_n, mul_assoc] using h3)
    exact hω hrec.2.2
  exact (MeasureTheory.measureReal_mono hsub).trans
    ((MeasureTheory.measureReal_union_le _ _).trans
      (add_le_add hunif (prob_exists_card_lt_two_le w hw compPMF hwMin)))

/-- Positivity of `maxSubst cSub` follows from `IsSeparatedGamma Γ` whenever `0 \le \Gamma_{k,k}`
and `\Gamma_{k,k'} \le \max c_{\mathrm{sub}}`. -/
lemma maxSubst_pos_of_isSeparatedGamma {Alpha : Type*} [Fintype Alpha] {K : ℕ} (hK : 2 ≤ K)
    {cSub : Alpha → Alpha → ℝ} {Γ : Fin K → Fin K → ℝ} (hsep : IsSeparatedGamma Γ)
    (hΓ_nn : ∀ k, 0 ≤ Γ k k) (hΓ_le : ∀ k k', Γ k k' ≤ maxSubst cSub) :
    0 < maxSubst cSub := by
  have h01 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hout_le : gammaOut Γ ≤ maxSubst cSub := (gammaOut_le Γ h01).trans (hΓ_le _ _)
  have hin_nn : 0 ≤ gammaIn Γ := gammaIn_nonneg hΓ_nn
  dsimp only [IsSeparatedGamma, separationGap] at hsep
  linarith

/-- Generic asymptotic consistency proof for bracketed HAC, PAM, and profile `K`-selection under
`IsGrowthCondition` and `IsSeparatedGamma`, shared between Sections 3 and 4. -/
theorem generic_asymptotic_clustering_suite
    {Alpha : Type*} [Fintype Alpha] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ)
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    (compPMF : (n : ℕ) → Fin K → PMF (Fin n → Alpha))
    (Γ : Fin K → Fin K → ℝ) (hΓ_nn : ∀ k, 0 ≤ Γ k k)
    (hsep : IsSeparatedGamma Γ)
    (Γ_n : (n : ℕ) → Fin K → Fin K → ℝ) (hΓ_symm : ∀ n k k', Γ_n n k k' = Γ_n n k' k)
    {B Cstar : ℝ} (hB_nn : 0 ≤ B) (hCstar_pos : 0 < Cstar)
    (hBias : ∀ {n : ℕ}, 2 ≤ n →
      (∀ k : Fin K, Γ_n n k k ≤ Γ k k + B * Real.sqrt (Real.log n / (n : ℝ))) ∧
      (∀ k k' : Fin K, k ≠ k' →
        Γ k k' - B * Real.sqrt (Real.log n / (n : ℝ)) ≤ Γ_n n k k'))
    (hunif : ∀ {N n : ℕ} {ε : ℝ}, 1 ≤ n → 0 < ε →
      (mixtureMeasure N w hw (compPMF n)).real (uniformDistEvent cSub δ (Γ_n n) ε)ᶜ ≤
        (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / Cstar))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq) :
    (∀ (L : ∀ N, (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ),
      (∀ N d, IsBracketedLinkage d (L N d)) →
      Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) (L (N_seq n)) K =
          truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1)) ∧
    (∀ (M₀ : ∀ n, (Fin (N_seq n) → Fin K × (Fin n → Alpha)) → Finset (Fin (N_seq n))),
      (∀ n, K ≤ N_seq n → ∀ ω, (M₀ n ω).card = K) →
      Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
          (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ n ω)) =
            truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
      {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2))
        (Real.log (N_seq n : ℝ) / (n : ℝ)) = K}) atTop (𝓝 1) := by
  set wMin : ℝ := minWeight w
  have hwMin_pos : 0 < wMin := minWeight_pos (by omega) hw_pos
  have hwMin_le_w : ∀ k : Fin K, wMin ≤ w k := minWeight_le w
  have hwMin_le_half : wMin ≤ 1 / 2 := minWeight_le_half hK hw
  have hwMin_le_one : wMin ≤ 1 := by linarith
  have hη_pos : 0 < separationGap Γ := hsep
  have hBsqrt0 : Tendsto (fun n : ℕ ↦ B * Real.sqrt (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_sqrt_log_div_atTop_pub.const_mul B
  have hcompl_to_one : ∀ (E : ∀ n, Set (Fin (N_seq n) → Fin K × (Fin n → Alpha))),
      Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real (E n)ᶜ) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real (E n)) atTop (𝓝 1) := by
    intro E hE0
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hE0
    rw [sub_zero] at h1
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    have : IsProbabilityMeasure (singleSampleMeasure w hw (compPMF n)) :=
      PMF.toMeasure.isProbabilityMeasure _
    have : IsProbabilityMeasure (mixtureMeasure (N_seq n) w hw (compPMF n)) :=
      Measure.pi.instIsProbabilityMeasure _
    rw [MeasureTheory.probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- (i) Bracketed HAC
    intro L hL
    refine hcompl_to_one _ ?_
    set ε : ℝ := separationGap Γ / 4
    have hε_pos : 0 < ε := by positivity
    have hdecay : Tendsto (fun n : ℕ ↦
        (N_seq n : ℝ) ^ 2 * Real.exp (-(2 * ε ^ 2 / Cstar) * (n : ℝ)) +
          (K : ℝ) * (1 - wMin) ^ (N_seq n)) atTop (𝓝 0) := by
      simpa [add_zero] using
        (tendsto_sq_mul_exp_neg_of_growth hG (c := 2 * ε ^ 2 / Cstar) (by positivity)).add
          (tendsto_empty_cluster_bound hG.1 K hwMin_pos hwMin_le_one)
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop 2, hG.1.eventually (eventually_ge_atTop K),
      hBsqrt0.eventually (gt_mem_nhds hε_pos)] with n hn hNK hb
    rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
    have hbd := generic_bracketed_hac_finite_sample_bound hK hNK hcost w hw (compPMF n) Γ (Γ_n n)
      hΓ_nn (hΓ_symm n) hB_nn hwMin_le_w (hBias hn).1 (hBias hn).2
      (by dsimp only [ε] at hb ⊢; linarith) hε_pos.le (hunif (by omega) hε_pos) (L (N_seq n))
      (hL (N_seq n))
    have hexp : -(2 * ε ^ 2 / Cstar) * (n : ℝ) = -2 * ε ^ 2 * (n : ℝ) / Cstar := by ring
    change (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) (L (N_seq n)) K ≠
          truePartition (fun m ↦ (ω m).1)} ≤ _
    rw [hexp]; exact hbd
  · -- (ii) PAM
    intro M₀ hM₀
    refine hcompl_to_one _ ?_
    set r : ℝ := wMin * separationGap Γ / 32
    set δ₀ : ℝ := wMin / 2
    set N₀ : ℕ := Nat.ceil (16 * (gammaIn Γ + r) / (wMin * separationGap Γ))
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < wMin * separationGap Γ / 16 := by
      dsimp [r]; linarith [mul_pos hwMin_pos hη_pos]
    have hdecay : Tendsto (fun n : ℕ ↦
        (N_seq n : ℝ) ^ 2 * Real.exp (-(2 * (r / 2) ^ 2 / Cstar) * (n : ℝ)) +
          2 * (K : ℝ) * Real.exp (-2 * (N_seq n : ℝ) * δ₀ ^ 2)) atTop (𝓝 0) := by
      simpa [add_zero] using
        (tendsto_sq_mul_exp_neg_of_growth hG (c := 2 * (r / 2) ^ 2 / Cstar) (by positivity)).add
          (tendsto_hoeffding_bound hG.1 K (by positivity : 0 < δ₀))
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop 2, hG.1.eventually (eventually_ge_atTop (max N₀ K)),
      hBsqrt0.eventually (gt_mem_nhds (by positivity : 0 < r / 2))] with n hn hNmax hb
    rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
    have hKN : K ≤ N_seq n := (le_max_right N₀ K).trans hNmax
    have hb_lt_r : B * Real.sqrt (Real.log n / (n : ℝ)) < r := by linarith
    have hbd := generic_pam_finite_sample_bound hK hcost w hw (compPMF n) Γ (Γ_n n) hΓ_nn
      (hΓ_symm n) hwMin_pos hsep hr_pos hr_lt rfl rfl hNmax hB_nn
      (hBias hn).1 (hBias hn).2 hb_lt_r (hunif (by omega) (by linarith)) (M₀ n) (hM₀ n hKN)
    change (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
          (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ n ω)) ≠
            truePartition (fun m ↦ (ω m).1)} ≤ _
    refine hbd.trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq_le : (r / 2) ^ 2 ≤ (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdiv_le : 2 * (r / 2) ^ 2 * (n : ℝ) / Cstar ≤
        2 * (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 * (n : ℝ) / Cstar :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) (Nat.cast_nonneg n)) hCstar_pos.le
    have hrew1 : -(2 * (r / 2) ^ 2 / Cstar) * (n : ℝ) = -(2 * (r / 2) ^ 2 * (n : ℝ) / Cstar) := by
      ring
    have hrew2 : -2 * (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 * (n : ℝ) / Cstar =
        -(2 * (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 * (n : ℝ) / Cstar) := by ring
    linarith
  · -- (iii) Profile K-selection
    refine hcompl_to_one _ ?_
    have hdecay : Tendsto (fun n : ℕ ↦
        (N_seq n : ℝ) ^ 2 *
          Real.exp (-(2 / Cstar) *
            ((Real.log (N_seq n) / (n : ℝ)) ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ)) +
          (K : ℝ) * ((1 - wMin) ^ (N_seq n) + (N_seq n : ℝ) * (1 - wMin) ^ (N_seq n - 1)))
        atTop (𝓝 0) := by
      simpa [add_zero] using
        (tendsto_sq_mul_exp_profile_of_growth hG (c := 2 / Cstar) (by positivity)).add
          (tendsto_small_cluster_bound hG.1 K hwMin_pos hwMin_le_one)
    have hrpow_zero : ∀ p : ℝ, 0 < p →
        Tendsto (fun n : ℕ ↦ (Real.log (N_seq n) / (n : ℝ)) ^ p) atTop (𝓝 0) := fun p hp ↦ by
      have h := ((Real.continuous_rpow_const hp.le).tendsto 0).comp hG.2
      rw [Real.zero_rpow hp.ne'] at h; exact h
    have hcont14 := hrpow_zero ((1 : ℝ) / 4) (by norm_num)
    have hcont38 := hrpow_zero ((3 : ℝ) / 8) (by norm_num)
    have hcont18 := hrpow_zero ((1 : ℝ) / 8) (by norm_num)
    have hcont_sqrt : Tendsto (fun n : ℕ ↦
        Real.sqrt (2 * maxSubst cSub * (Real.log (N_seq n) / (n : ℝ)) ^ ((3 : ℝ) / 8)))
        atTop (𝓝 0) := by
      have hm : Tendsto (fun n : ℕ ↦
          2 * maxSubst cSub * (Real.log (N_seq n) / (n : ℝ)) ^ ((3 : ℝ) / 8)) atTop (𝓝 0) := by
        simpa [mul_zero] using hcont38.const_mul (2 * maxSubst cSub)
      have h := (Real.continuous_sqrt.tendsto 0).comp hm
      rw [Real.sqrt_zero] at h; exact h
    have hM14 : Tendsto (fun n : ℕ ↦
        maxSubst cSub * (Real.log (N_seq n) / (n : ℝ)) ^ ((1 : ℝ) / 4))
        atTop (𝓝 0) := by
      simpa [mul_zero] using hcont14.const_mul (maxSubst cSub)
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop 2, hG.1.eventually (eventually_ge_atTop 3),
      hBsqrt0.eventually (gt_mem_nhds (by positivity : 0 < separationGap Γ / 8)),
      hcont38.eventually (gt_mem_nhds (by positivity : 0 < separationGap Γ / 8)),
      hcont18.eventually (gt_mem_nhds (by positivity : 0 < separationGap Γ / 4)),
      hcont_sqrt.eventually (gt_mem_nhds (by positivity : 0 < separationGap Γ / 2)),
      hM14.eventually (gt_mem_nhds (by positivity : 0 < separationGap Γ / 2))]
      with n hn hN3 hb h38 h18 hsq hMlt
    rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
    set x : ℝ := Real.log (N_seq n : ℝ) / (n : ℝ)
    have hN_ge3 : (3 : ℝ) ≤ N_seq n := by exact_mod_cast hN3
    have hx_pos : 0 < x := div_pos (Real.log_pos (by linarith)) (Nat.cast_pos.mpr (by omega))
    have h1_ineq : 2 * x ^ ((3 : ℝ) / 8) <
        (separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) - 2 * x ^ ((3 : ℝ) / 8)) *
          x ^ ((1 : ℝ) / 4) := by
      have hsplit : x ^ ((3 : ℝ) / 8) = x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx14_pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
      rw [hsplit]
      have hlt : 2 * x ^ ((1 : ℝ) / 8) <
          separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) - 2 * x ^ ((3 : ℝ) / 8) := by
        linarith
      nlinarith
    have h2_ineq : Real.sqrt (2 * maxSubst cSub * x ^ ((3 : ℝ) / 8)) <
        separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) - 2 * x ^ ((3 : ℝ) / 8) := by
      linarith
    have h3_ineq : maxSubst cSub * x ^ ((1 : ℝ) / 4) <
        separationGap Γ - 2 * B * Real.sqrt (Real.log n / (n : ℝ)) - 2 * x ^ ((3 : ℝ) / 8) := by
      linarith
    have hbd := generic_profile_k_selection_finite_sample_bound hK hN3 hcost w hw (compPMF n)
      Γ (Γ_n n) (hΓ_symm n) hwMin_le_w (hBias hn).1 (hBias hn).2 h1_ineq h2_ineq h3_ineq
      (hunif (by omega) (Real.rpow_pos_of_pos hx_pos _))
    have hexp : -(2 / Cstar) * (x ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ) =
        -2 * (x ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ) / Cstar := by ring
    change (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) x ≠ K} ≤ _
    rw [hexp]; exact hbd

end GenericClusteringConsistency

end Papers.arxiv_2609_21985
