module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18054.Setup
public import Papers.arxiv_2609_18054.AnalyticEstimates
public import Papers.arxiv_2609_18054.TargetDynamics
public import Papers.arxiv_2609_18054.Recurrence
public import Papers.arxiv_2609_18054.Exceptions
public import Papers.arxiv_2609_18054.RecordScale
public import Papers.arxiv_2609_18054.PrimeExchange

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Outgoing and Incoming Weights and Post-Cutoff Episode Exclusion

Formalizes Section 8 of `arXiv:2609.18054`: the uniform outgoing weight
lower bound `\alpha_{p, q} - \varepsilon_T(X)` on good sources, the uniform incoming weight upper
bound `\beta_T + \varepsilon'_T(X)` on exchange destinations, and the weighted double-counting
contradiction showing that only finitely many `T`-covered episodes begin after a `¬Sat`-cutoff.

## Main declarations
- Uniform outgoing estimate: `exists_outgoingWeight_ge`.
- Uniform incoming estimate: `exists_incomingWeight_le`.
- Post-cutoff episode exclusion: `finite_startsTCoveredEpisode_gt_of_isNegSatCutoff`.

## Source correspondence
- `06-weighted-counts.tex`:
  - `\label{lem:outgoing}`: `exists_outgoingWeight_ge`.
  - `\label{lem:incoming}`: `exists_incomingWeight_le`.
  - `\label{thm:full-entry}`: `finite_startsTCoveredEpisode_gt_of_isNegSatCutoff`.
  (Note: `\label{lem:weighted-primes}` and `\label{lem:constant-margin}` are formalized in
  `Papers/arxiv_2609_18054/AnalyticEstimates.lean` as `tendsto_weightedPrimeIntervalSum` and
  `betaConst_lt_alphaConst`.)

## Formalization Notes
None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2609_18054

section Helpers

private lemma log_div_le_log_div_of_exp_one_le {Y r : ℝ} (hY : Real.exp 1 ≤ Y) (hYr : Y ≤ r) :
    Real.log r / r ≤ Real.log Y / Y := by
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hY
  have hr_pos : 0 < r := lt_of_lt_of_le hY_pos hYr
  have hlogY : 1 ≤ Real.log Y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hlog_div : Real.log (r / Y) ≤ r / Y - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr_pos hY_pos)
  have hlog_r : Real.log r = Real.log Y + Real.log (r / Y) := by
    rw [← Real.log_mul hY_pos.ne' (div_pos hr_pos hY_pos).ne', mul_div_cancel₀ r hY_pos.ne']
  have h1 : Y * Real.log r ≤ Y * Real.log Y + (r - Y) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_div hY_pos.le
    have heq : Y * (r / Y - 1) = r - Y := by field_simp [hY_pos.ne']
    nlinarith
  have h2 : r - Y ≤ (r - Y) * Real.log Y := le_mul_of_one_le_right (by linarith) hlogY
  have h3 : Real.log r * Y ≤ Real.log Y * r := by linarith
  exact (div_le_div_iff₀ hr_pos hY_pos).mpr h3

private lemma exists_nat_inv_succ_lt {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, 1 / ((N : ℝ) + 1) < r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine ⟨N, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 < r * (N : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hr).mp hN
  nlinarith

private lemma exists_vanishing_error_of_eventually {P : ℝ → ℝ → Prop}
    (hP : ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → P X δ) :
    ∃ ε : ℝ → ℝ, (∀ X, 0 ≤ ε X) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → P X (ε X) := by
  classical
  let bound : ℕ → ℝ := fun k ↦ Classical.choose (hP (1 / ((k : ℝ) + 1)) (by positivity))
  have hbound : ∀ k : ℕ, ∀ X : ℝ, bound k ≤ X → P X (1 / ((k : ℝ) + 1)) := fun k ↦
    Classical.choose_spec (hP (1 / ((k : ℝ) + 1)) (by positivity))
  let Xseq : ℕ → ℝ := Nat.rec (max 1 (bound 0)) (fun k prev ↦ max (prev + 1) (bound (k + 1)))
  have hXseq_step : ∀ k, Xseq k + 1 ≤ Xseq (k + 1) := fun k ↦ le_max_left _ _
  have hXseq_bound : ∀ k, bound k ≤ Xseq k := by
    intro k
    cases k with
    | zero => exact le_max_right _ _
    | succ k => exact le_max_right _ _
  have hXseq_mono : Monotone Xseq := monotone_nat_of_le_succ fun k ↦ by
    have := hXseq_step k; linarith
  have hXseq_grow : ∀ k : ℕ, Xseq 0 + (k : ℝ) ≤ Xseq k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hXseq_step k
      push_cast
      linarith
  have hex : ∀ X : ℝ, ∃ k : ℕ, X < Xseq (k + 1) := by
    intro X
    obtain ⟨k, hk⟩ := exists_nat_gt (X - Xseq 0)
    refine ⟨k, ?_⟩
    have h1 := hXseq_grow (k + 1)
    push_cast at h1
    linarith
  let ε : ℝ → ℝ := fun X ↦ 1 / ((Nat.find (hex X) : ℝ) + 1)
  refine ⟨ε, fun X ↦ ?_, ?_, Xseq 0, fun X hX ↦ ?_⟩
  · dsimp only [ε]
    positivity
  · rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨M, hM⟩ := exists_nat_inv_succ_lt hr
    refine ⟨Xseq (M + 1), fun X hX ↦ ?_⟩
    dsimp only [ε]
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    set k := Nat.find (hex X)
    have hk_ge : M + 1 ≤ k := by
      by_contra hlt
      have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)
      have hX_gt : X < Xseq (k + 1) := Nat.find_spec (hex X)
      have hXseq_le : Xseq (k + 1) ≤ Xseq (M + 1) := hXseq_mono (Nat.succ_le_succ hk_le)
      linarith
    have hk_R : ((M : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hinv_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_of_le_of_lt hinv_le hM
  · dsimp only [ε]
    set k := Nat.find (hex X)
    have hk_le_X : Xseq k ≤ X := by
      by_cases hk0 : k = 0
      · rw [hk0]
        exact hX
      · have hk_eq : k = (k - 1) + 1 := by omega
        have hj_lt : k - 1 < Nat.find (hex X) := by change k - 1 < k; omega
        have hmin : ¬ X < Xseq ((k - 1) + 1) := Nat.find_min (hex X) hj_lt
        rw [← hk_eq] at hmin
        exact not_lt.mp hmin
    exact hbound k X ((hXseq_bound k).trans hk_le_X)

private lemma tendsto_log_cutoffK_div_log_cutoffY :
    Tendsto (fun X : ℝ ↦ Real.log (cutoffK X) / Real.log (cutoffY X)) atTop (𝓝 0) := by
  have hev : ∀ᶠ X : ℝ in atTop,
      Real.log (cutoffK X) / Real.log (cutoffY X) =
        (4 / 3 : ℝ) * (Real.log (cutoffL X) / cutoffL X) := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with X hX
    have hlogX : Real.exp 1 < Real.log X := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    have hL : 1 < cutoffL X := by
      rw [cutoffL_def]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogX
    have hL_ne : cutoffL X ≠ 0 := by linarith
    have hlogX_ne : Real.log X ≠ 0 := by
      have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    rw [cutoffK_def, cutoffY_def, Real.log_pow, Real.log_pow, ← cutoffL_def]
    push_cast
    field_simp [hL_ne]
  have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun X : ℝ ↦ (4 / 3 : ℝ) * (Real.log (cutoffL X) / cutoffL X))
      atTop (𝓝 ((4 / 3 : ℝ) * 0)) :=
    (hlog_div.comp tendsto_cutoffL).const_mul (4 / 3 : ℝ)
  rw [mul_zero] at hcomp
  exact hcomp.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_log_mul_log_cutoffY_div_cutoffY :
    Tendsto (fun X : ℝ ↦ Real.log X * Real.log (cutoffY X) / cutoffY X) atTop (𝓝 0) := by
  have hev_nonneg : ∀ᶠ X : ℝ in atTop,
      0 ≤ Real.log X * Real.log (cutoffY X) / cutoffY X := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with X hX
    have hlogX : Real.exp 1 < Real.log X := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    have hL : 1 < cutoffL X := by
      rw [cutoffL_def]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogX
    have hlogX_pos : 0 < Real.log X := lt_trans (Real.exp_pos 1) hlogX
    have hY_gt1 : 1 < cutoffY X := by
      rw [cutoffY_def]
      have : (1 : ℝ) < Real.log X := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlogX
      exact one_lt_pow₀ this (by norm_num)
    have hY_pos : 0 < cutoffY X := by linarith
    have hlogY : 0 < Real.log (cutoffY X) := Real.log_pos hY_gt1
    positivity
  have hev_le : ∀ᶠ X : ℝ in atTop,
      Real.log X * Real.log (cutoffY X) / cutoffY X ≤ 3 / Real.log X := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with X hX
    have hlogX : Real.exp 1 < Real.log X := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    have hlogX_pos : 0 < Real.log X := lt_trans (Real.exp_pos 1) hlogX
    have hll_le : Real.log (Real.log X) ≤ Real.log X :=
      (Real.log_le_sub_one_of_pos hlogX_pos).trans (by linarith)
    rw [cutoffY_def, Real.log_pow]
    push_cast
    have heq1 : Real.log X * (3 * Real.log (Real.log X)) / (Real.log X) ^ 3 =
        3 * Real.log (Real.log X) / (Real.log X) ^ 2 := by
      field_simp [hlogX_pos.ne']
    have heq2 : 3 / Real.log X = 3 * Real.log X / (Real.log X) ^ 2 := by
      field_simp [hlogX_pos.ne']
    rw [heq1, heq2]
    gcongr
  have h3_div : Tendsto (fun X : ℝ ↦ 3 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3_div hev_nonneg hev_le

private lemma tendsto_cutoffY_div_cutoffK :
    Tendsto (fun X : ℝ ↦ cutoffY X / cutoffK X) atTop atTop := by
  have h_le : ∀ᶠ X : ℝ in atTop, Real.log X / 16 ≤ cutoffY X / cutoffK X := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with X hX
    have hlogX : Real.exp 1 < Real.log X := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    have hu : 1 < Real.log X :=
      lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlogX
    have hu_pos : 0 < Real.log X := by linarith
    have hL_pos : 0 < cutoffL X := by
      rw [cutoffL_def]
      exact Real.log_pos hu
    have hK_pos : 0 < cutoffK X := by
      rw [cutoffK_def]
      exact pow_pos hL_pos 4
    have hsqrt_pos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hu_pos
    have hlog_u : Real.log (Real.log X) ≤ 2 * Real.sqrt (Real.log X) := by
      have h1 : Real.log (Real.sqrt (Real.log X)) ≤ Real.sqrt (Real.log X) :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      rw [Real.log_sqrt hu_pos.le] at h1
      linarith
    have hK_le : cutoffK X ≤ 16 * (Real.log X) ^ 2 := by
      rw [cutoffK_def, cutoffL_def]
      calc (Real.log (Real.log X)) ^ 4
          ≤ (2 * Real.sqrt (Real.log X)) ^ 4 := pow_le_pow_left₀ hL_pos.le hlog_u 4
        _ = 16 * ((Real.sqrt (Real.log X)) ^ 2) ^ 2 := by ring
        _ = 16 * (Real.log X) ^ 2 := by rw [Real.sq_sqrt hu_pos.le]
    rw [div_le_div_iff₀ (by norm_num) hK_pos, cutoffY_def]
    calc Real.log X * cutoffK X
        ≤ Real.log X * (16 * (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left hK_le hu_pos.le
      _ = (Real.log X) ^ 3 * 16 := by ring
  have hlog16 : Tendsto (fun X : ℝ ↦ Real.log X / 16) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  exact tendsto_atTop_mono' atTop h_le hlog16

private lemma tendsto_ewSeq_mul_atTop {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun N : ℕ ↦ (p : ℝ) * (ewSeq N : ℝ)) atTop atTop :=
  Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hp) tendsto_ewSeq_real

private lemma real_div_cutoffL_tendsto_atTop :
    Tendsto (fun X : ℝ ↦ X / cutoffL X) atTop atTop := by
  have h_le : ∀ᶠ X : ℝ in atTop, Real.sqrt X / 2 ≤ X / cutoffL X := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with X hX
    have hlogX : Real.exp 1 < Real.log X := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    have hu : 1 < Real.log X :=
      lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlogX
    have hX_pos : 0 < X := lt_trans (Real.exp_pos _) hX
    have hL_pos : 0 < cutoffL X := by rw [cutoffL_def]; exact Real.log_pos hu
    have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
    have hL_le : cutoffL X ≤ 2 * Real.sqrt X := by
      have h1 : cutoffL X ≤ Real.log X := by
        rw [cutoffL_def]
        exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : Real.log (Real.sqrt X) ≤ Real.sqrt X :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      rw [Real.log_sqrt hX_pos.le] at h2
      linarith
    rw [div_le_div_iff₀ (by norm_num) hL_pos]
    calc Real.sqrt X * cutoffL X
        ≤ Real.sqrt X * (2 * Real.sqrt X) := mul_le_mul_of_nonneg_left hL_le hsqrt_pos.le
      _ = 2 * (Real.sqrt X) ^ 2 := by ring
      _ = X * 2 := by rw [Real.sq_sqrt hX_pos.le]; ring
  have hsqrt2 : Tendsto (fun X : ℝ ↦ Real.sqrt X / 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨(2 * max 0 b) ^ 2, fun X hX ↦ ?_⟩
    have hsqrt := Real.sqrt_le_sqrt hX
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    have : b ≤ max 0 b := le_max_right _ _
    linarith
  exact tendsto_atTop_mono' atTop h_le hsqrt2

end Helpers

section OutgoingEstimate

private lemma single_prime_pair_weight_lb {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q i r t : ℕ} (hpT : p ∈ T) (hqT : q ∈ T)
    {X Y K C_ω η ζ : ℝ}
    (hY_exp : Real.exp 1 ≤ Y) (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y)
    (hi3 : 3 ≤ i) (hgood : IsGoodSource T Y K (ewSeq i))
    (hr : r.Prime) (hrY : Y < (r : ℝ)) (hr_dvd : r ∣ ewSeq i)
    (ht : t = p ∨ t = q)
    (hω_le : (omega (exchangeExclusion T i r) : ℝ) ≤ C_ω * Real.log X)
    (hζ_eq : C_ω * Real.log X * (Real.log Y / Y) ≤ ζ)
    (hps : |(primeCountOpen (3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)))
        ((targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)) : ℝ) -
        (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ) * Real.log (r : ℝ))| ≤
      η * ((targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ) * Real.log (r : ℝ)))) :
    (1 - η) / (4 * (t : ℝ) * (kappa Y (ewSeq i) : ℝ)) - ζ / (kappa Y (ewSeq i) : ℝ) ≤
      (((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
        (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
          3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
          (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
          ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) *
        exchangeEdgeWeight T Y (ewSeq i) r := by
  let c : ℕ := targetPart T (ewSeq i)
  let A : ℝ := 3 * (c : ℝ) * (r : ℝ) / (4 * (t : ℝ))
  let B : ℝ := (c : ℝ) * (r : ℝ) / (t : ℝ)
  have hwt_pos : 0 ≤ exchangeEdgeWeight T Y (ewSeq i) r :=
    exchangeEdgeWeight_nonneg T Y (ewSeq i) r
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (targetPart_pos T (ewSeq i))
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast targetPart_pos T (ewSeq i)
  have ht_pr : t.Prime := ht.elim (fun h ↦ h ▸ hT p hpT) (fun h ↦ h ▸ hT q hqT)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pr.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.one_lt
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt1
  have hk4 : 4 ≤ kappa Y (ewSeq i) := hgood.2.2
  have hk_pos : (0 : ℝ) < (kappa Y (ewSeq i) : ℝ) := by
    exact_mod_cast (by omega : 0 < kappa Y (ewSeq i))
  have hcard_nat := card_primeCountOpen_sub_omega_le_admissible hT hTY hi3 hr hrY hr_dvd (t := t)
  dsimp only at hcard_nat
  have hcard_R : (primeCountOpen A B : ℝ) - (omega (exchangeExclusion T i r) : ℝ) ≤
      (((Finset.Icc 1 ⌊B⌋₊).filter
        (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ A < (ℓ : ℝ) ∧ (ℓ : ℝ) < B ∧
          ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) := by
    by_cases hle : omega (exchangeExclusion T i r) ≤ primeCountOpen A B
    · rw [← Nat.cast_sub hle]
      exact Nat.cast_le.mpr hcard_nat
    · have h0 : 0 ≤ (((Finset.Icc 1 ⌊B⌋₊).filter
          (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ A < (ℓ : ℝ) ∧ (ℓ : ℝ) < B ∧
            ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) := Nat.cast_nonneg _
      have hneg : (primeCountOpen A B : ℝ) - (omega (exchangeExclusion T i r) : ℝ) < 0 := by
        have hlt : primeCountOpen A B < omega (exchangeExclusion T i r) := Nat.lt_of_not_le hle
        have hltR : (primeCountOpen A B : ℝ) < (omega (exchangeExclusion T i r) : ℝ) := by
          exact_mod_cast hlt
        linarith
      linarith
  have hps_lo : (1 - η) * ((c : ℝ) * (r : ℝ) / (4 * (t : ℝ) * Real.log (r : ℝ))) ≤
      (primeCountOpen A B : ℝ) := by
    have h1 := (abs_le.mp hps).1
    linarith
  have hps_wt : (1 - η) / (4 * (t : ℝ) * (kappa Y (ewSeq i) : ℝ)) ≤
      (primeCountOpen A B : ℝ) * exchangeEdgeWeight T Y (ewSeq i) r := by
    have hmul := mul_le_mul_of_nonneg_right hps_lo hwt_pos
    refine le_trans ?_ hmul
    rw [exchangeEdgeWeight_def]
    have heq : (1 - η) * ((c : ℝ) * (r : ℝ) / (4 * (t : ℝ) * Real.log (r : ℝ))) *
          (Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ) * (kappa Y (ewSeq i) : ℝ))) =
        (1 - η) / (4 * (t : ℝ) * (kappa Y (ewSeq i) : ℝ)) := by
      field_simp [hc_pos.ne', hr_pos.ne', ht_pos.ne', hlogr_pos.ne', hk_pos.ne']
    exact le_of_eq heq.symm
  have hel_wt : (omega (exchangeExclusion T i r) : ℝ) * exchangeEdgeWeight T Y (ewSeq i) r ≤
      ζ / (kappa Y (ewSeq i) : ℝ) := by
    have hlog_dec := log_div_le_log_div_of_exp_one_le hY_exp hrY.le
    rw [exchangeEdgeWeight_def]
    have h1 : (omega (exchangeExclusion T i r) : ℝ) *
          (Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ) * (kappa Y (ewSeq i) : ℝ))) ≤
        (C_ω * Real.log X) *
          (Real.log (r : ℝ) / (1 * (r : ℝ) * (kappa Y (ewSeq i) : ℝ))) := by
      have hω_nn : 0 ≤ (omega (exchangeExclusion T i r) : ℝ) := Nat.cast_nonneg _
      have hdiv_le : Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ) * (kappa Y (ewSeq i) : ℝ)) ≤
          Real.log (r : ℝ) / (1 * (r : ℝ) * (kappa Y (ewSeq i) : ℝ)) := by
        gcongr
      calc (omega (exchangeExclusion T i r) : ℝ) *
              (Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ) * (kappa Y (ewSeq i) : ℝ)))
          ≤ (omega (exchangeExclusion T i r) : ℝ) *
              (Real.log (r : ℝ) / (1 * (r : ℝ) * (kappa Y (ewSeq i) : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le hω_nn
        _ ≤ (C_ω * Real.log X) *
              (Real.log (r : ℝ) / (1 * (r : ℝ) * (kappa Y (ewSeq i) : ℝ))) :=
            mul_le_mul_of_nonneg_right hω_le (by positivity)
    have h2 : (C_ω * Real.log X) *
          (Real.log (r : ℝ) / (1 * (r : ℝ) * (kappa Y (ewSeq i) : ℝ))) =
        (C_ω * Real.log X * (Real.log (r : ℝ) / (r : ℝ))) / (kappa Y (ewSeq i) : ℝ) := by
      ring
    have hlogX_nn : 0 ≤ C_ω * Real.log X := by
      have hω_nn : 0 ≤ (omega (exchangeExclusion T i r) : ℝ) := Nat.cast_nonneg _
      exact hω_nn.trans hω_le
    have h3 : (C_ω * Real.log X * (Real.log (r : ℝ) / (r : ℝ))) / (kappa Y (ewSeq i) : ℝ) ≤
        (C_ω * Real.log X * (Real.log Y / Y)) / (kappa Y (ewSeq i) : ℝ) := by
      gcongr
    have h4 : (C_ω * Real.log X * (Real.log Y / Y)) / (kappa Y (ewSeq i) : ℝ) ≤
        ζ / (kappa Y (ewSeq i) : ℝ) := by
      gcongr
    exact h1.trans (h2 ▸ h3.trans h4)
  have hmul_sub := mul_le_mul_of_nonneg_right hcard_R hwt_pos
  rw [sub_mul] at hmul_sub
  linarith

/-- Uniform outgoing estimate: for any `T` containing primes `p < q`, `¬Sat`-cutoff `n₀`, and
post-cutoff episode start `m + 1`, there exists a nonnegative function `ε : ℝ → ℝ` with `ε X → 0`
as `X → ∞` such that for all sufficiently large proper records `N > m`, every good source `i` at
scale `X = p * ewSeq N` has `outgoingWeight T p q m N i ≥ alphaConst p q - ε X`. -/
theorem exists_outgoingWeight_ge {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q n₀ m : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∃ ε : ℝ → ℝ, (∀ X : ℝ, 0 ≤ ε X) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
        ∀ i ∈ goodSourceIndices T p m N,
          alphaConst p q - ε ((p : ℝ) * (ewSeq N : ℝ)) ≤ outgoingWeight T p q m N i := by
  have hcard : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨p, hpT, q, hqT, hpq.ne⟩
  have hp : p.Prime := hT p hpT
  have hq : q.Prime := hT q hqT
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hsum_pq_pos : 0 < (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) := by positivity
  obtain ⟨_, _, C_ω, _, _, hC_M, _, hC_ω, _, _, N_rec, hrec_bd⟩ :=
    exists_record_scale_summary hT hcard hpT hcut hm hstart (ε := (1 / 2 : ℝ)) (by norm_num)
  let P_err : ℝ → ℝ → Prop := fun X δ ↦
    Real.exp 1 ≤ cutoffY X ∧ 1 ≤ cutoffK X ∧
      ∃ η ζ : ℝ, 0 < η ∧ 0 ≤ ζ ∧
        (η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ ≤
          min δ ((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ))) ∧
        (∀ c t r : ℕ, 1 ≤ c → (c : ℝ) ≤ cutoffK X → 2 ≤ t → 2 * t ≤ c →
          r.Prime → cutoffY X < (r : ℝ) →
          |(primeCountOpen (3 * (c : ℝ) * r / (4 * t)) ((c : ℝ) * r / t) : ℝ) -
              (c : ℝ) * r / (4 * t * Real.log r)| ≤
            η * ((c : ℝ) * r / (4 * t * Real.log r))) ∧
        C_ω * Real.log X * (Real.log (cutoffY X) / cutoffY X) ≤ ζ
  have hP_ev : ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → P_err X δ := by
    intro δ hδ
    let δ_top : ℝ := min δ ((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)))
    have hδ_top : 0 < δ_top := lt_min hδ (by positivity)
    let η : ℝ := 2 * δ_top / (1 / (p : ℝ) + 1 / (q : ℝ))
    have hη_pos : 0 < η := by positivity
    let ζ : ℝ := δ_top / 4
    have hζ_pos : 0 < ζ := by positivity
    obtain ⟨Y₀, _, M₀, hM₀_pos, hps_bd⟩ := exists_primeCountOpen_interval_bound hη_pos
    have h1 := (tendsto_cutoffY.eventually (eventually_ge_atTop (max Y₀ (Real.exp 1))))
    have h2 := (tendsto_cutoffK.eventually (eventually_ge_atTop (1 : ℝ)))
    have h3 := (tendsto_log_cutoffK_div_log_cutoffY.eventually (eventually_le_nhds hM₀_pos))
    have h4 := ((tendsto_log_mul_log_cutoffY_div_cutoffY.const_mul C_ω).eventually
      (eventually_le_nhds (by simpa using hζ_pos)))
    rw [eventually_atTop] at h1 h2 h3 h4
    obtain ⟨X₁, hX₁⟩ := h1
    obtain ⟨X₂, hX₂⟩ := h2
    obtain ⟨X₃, hX₃⟩ := h3
    obtain ⟨X₄, hX₄⟩ := h4
    refine ⟨max (max X₁ X₂) (max X₃ X₄), fun X hX ↦ ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have hX4 : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have hY_ge : max Y₀ (Real.exp 1) ≤ cutoffY X := hX₁ X hX1
    have hK_ge : 1 ≤ cutoffK X := hX₂ X hX2
    have hKY_le : Real.log (cutoffK X) / Real.log (cutoffY X) ≤ M₀ := hX₃ X hX3
    have hζ_le : C_ω * Real.log X * (Real.log (cutoffY X) / cutoffY X) ≤ ζ := by
      have h := hX₄ X hX4
      have heq_mul : C_ω * Real.log X * (Real.log (cutoffY X) / cutoffY X) =
          C_ω * (Real.log X * Real.log (cutoffY X) / cutoffY X) := by ring
      linarith
    refine ⟨(le_max_right _ _).trans hY_ge, hK_ge, η, ζ, hη_pos, hζ_pos.le, ?_, ?_, hζ_le⟩
    · have heq : (η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) = δ_top / 2 := by
        dsimp only [η]
        field_simp [hsum_pq_pos.ne']
        ring
      rw [heq]
      dsimp only [ζ]
      linarith
    · intro c t r hc hcK ht h2tc hr hrY
      exact hps_bd (cutoffY X) (cutoffK X) ((le_max_left _ _).trans hY_ge) hK_ge hKY_le
        c t r hc hcK ht h2tc hr hrY
  obtain ⟨ε, hε_nn, hε_lim, X₀, hX₀⟩ := exists_vanishing_error_of_eventually hP_ev
  obtain ⟨N_X, hN_X⟩ :=
    ((tendsto_ewSeq_mul_atTop hp.one_le).eventually (eventually_ge_atTop X₀)).exists_forall_of_atTop
  refine ⟨ε, hε_nn, hε_lim, max N_rec N_X, fun N hNN₀ hmN hrec i hi ↦ ?_⟩
  have hN_rec : N_rec ≤ N := le_trans (le_max_left _ _) hNN₀
  have hN_X_le : N_X ≤ N := le_trans (le_max_right _ _) hNN₀
  set X : ℝ := (p : ℝ) * (ewSeq N : ℝ)
  set Y : ℝ := cutoffY X
  set K : ℝ := cutoffK X
  have hX_ge : X₀ ≤ X := hN_X N hN_X_le
  obtain ⟨hY_exp, _, η, ζ, _, _, hδ_sum, hps, hζ_le⟩ := hX₀ X hX_ge
  obtain ⟨hTY_lt, _, hfull_bds, _, _, _⟩ := hrec_bd N hN_rec hmN hrec
  have hTY : ∀ s ∈ T, (s : ℝ) ≤ Y := fun s hs ↦ (hTY_lt s hs).le
  have hi_mem := mem_goodSourceIndices_iff.mp hi
  have hmi : m < i := hi_mem.1
  have hiN : i ≤ N := hi_mem.2.1
  have hi_full : IsTFull T (ewSeq i) := hi_mem.2.2.1
  have hi_good : IsGoodSource T Y K (ewSeq i) := hi_mem.2.2.2
  have hi3 : 3 ≤ i := three_le_of_isGoodSource hi_good
  have hbd_i := hfull_bds i (Finset.mem_Ioc.mpr ⟨hmi, hiN⟩) hi_full
  let R_f : Finset ℕ := (primeSupport (ewSeq i)).filter
    (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i)
  have hout_eq := outgoingWeight_eq_sum (q := q) hi
  change outgoingWeight T p q m N i =
    ∑ r ∈ R_f, ∑ t ∈ ({p, q} : Finset ℕ),
      (((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
        (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
          3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
          (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
          ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) *
        exchangeEdgeWeight T Y (ewSeq i) r at hout_eq
  rw [hout_eq]
  have h_r_lb : ∀ r ∈ R_f,
      ((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
          ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) / (kappa Y (ewSeq i) : ℝ) ≤
        ∑ t ∈ ({p, q} : Finset ℕ),
          (((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
            (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
              3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
              (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
              ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) *
            exchangeEdgeWeight T Y (ewSeq i) r := by
    intro r hr_mem
    rcases Finset.mem_filter.mp hr_mem with ⟨hr_supp, hrY, _⟩
    rcases mem_primeSupport.mp hr_supp with ⟨hr_pr, hr_dvd, _⟩
    have hd_dvd : exchangeCofactor T (ewSeq i) r ∣ ewSeq i := by
      have hf_eq := ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi3 hr_pr hrY hr_dvd
      conv_rhs => rw [hf_eq]
      exact ⟨targetPart T (ewSeq i) * r, by ring⟩
    have hω_le : (omega (exchangeExclusion T i r) : ℝ) ≤ C_ω * Real.log X := by
      rw [exchangeExclusion_def]
      exact (hbd_i.2.2.2 (exchangeCofactor T (ewSeq i) r) hd_dvd).2
    have hsingle : ∀ t : ℕ, (ht : t = p ∨ t = q) →
        (1 - η) / (4 * (t : ℝ) * (kappa Y (ewSeq i) : ℝ)) - ζ / (kappa Y (ewSeq i) : ℝ) ≤
          (((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
            (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
              3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
              (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
              ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) *
            exchangeEdgeWeight T Y (ewSeq i) r := by
      intro t ht
      have ht_pr : t.Prime := ht.elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
      have hps_t := hps (targetPart T (ewSeq i)) t r (targetPart_pos T (ewSeq i)) hi_good.1
        ht_pr.two_le (two_mul_le_targetPart_of_isTFull hT hpT hqT hpq hi_full ht) hr_pr hrY
      exact single_prime_pair_weight_lb hT hpT hqT hY_exp hTY hi3 hi_good
        hr_pr hrY hr_dvd ht hω_le hζ_le hps_t
    rw [Finset.sum_pair hpq.ne]
    have hp_term := hsingle p (Or.inl rfl)
    have hq_term := hsingle q (Or.inr rfl)
    have heq_sum :
        ((1 - η) / (4 * (p : ℝ) * (kappa Y (ewSeq i) : ℝ)) - ζ / (kappa Y (ewSeq i) : ℝ)) +
          ((1 - η) / (4 * (q : ℝ) * (kappa Y (ewSeq i) : ℝ)) - ζ / (kappa Y (ewSeq i) : ℝ)) =
        ((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
            ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
          (kappa Y (ewSeq i) : ℝ) := by
      ring
    linarith
  have hsum_R :
      (R_f.card : ℝ) *
          (((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
              ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
            (kappa Y (ewSeq i) : ℝ)) ≤
        ∑ r ∈ R_f, ∑ t ∈ ({p, q} : Finset ℕ),
          (((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
            (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
              3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
              (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
              ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) *
            exchangeEdgeWeight T Y (ewSeq i) r := by
    calc (R_f.card : ℝ) * _
        = ∑ _r ∈ R_f,
            (((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
                ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
              (kappa Y (ewSeq i) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ R_f, _ := Finset.sum_le_sum h_r_lb
  have hk4 : 4 ≤ kappa Y (ewSeq i) := hi_good.2.2
  have hk_pos : (0 : ℝ) < (kappa Y (ewSeq i) : ℝ) := by
    exact_mod_cast (by omega : 0 < kappa Y (ewSeq i))
  have hm_ge : (3 / 4 : ℝ) * (kappa Y (ewSeq i) : ℝ) ≤ (R_f.card : ℝ) := by
    have hnat : kappa Y (ewSeq i) - 1 ≤ R_f.card := card_eligibleRemovedPrimes_ge T Y i
    have hR : (kappa Y (ewSeq i) : ℝ) - 1 ≤ (R_f.card : ℝ) := by
      have h1 : ((kappa Y (ewSeq i) - 1 : ℕ) : ℝ) ≤ (R_f.card : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at h1
      simpa using h1
    have hk4_R : (4 : ℝ) ≤ (kappa Y (ewSeq i) : ℝ) := by exact_mod_cast hk4
    linarith
  have hmargin_nn : 0 ≤ (1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
      ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ) := by
    have h := hδ_sum.trans (min_le_right _ _)
    linarith
  have hdiv_nn : 0 ≤ ((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
      ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) / (kappa Y (ewSeq i) : ℝ) :=
    div_nonneg hmargin_nn hk_pos.le
  have hstep_ER :
      alphaConst p q - ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ) ≤
        (R_f.card : ℝ) *
          (((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
              ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
            (kappa Y (ewSeq i) : ℝ)) := by
    have hmul : (3 / 4 : ℝ) * (kappa Y (ewSeq i) : ℝ) *
          (((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
              ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
            (kappa Y (ewSeq i) : ℝ)) ≤
        (R_f.card : ℝ) *
          (((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
              ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
            (kappa Y (ewSeq i) : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_ge hdiv_nn
    have heq : (3 / 4 : ℝ) * (kappa Y (ewSeq i) : ℝ) *
          (((1 / 4 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) -
              ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ)) /
            (kappa Y (ewSeq i) : ℝ)) =
        alphaConst p q - (3 / 4 : ℝ) * ((η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ) := by
      rw [alphaConst_def]
      field_simp [hk_pos.ne']
      ring
    have herr_nn : 0 ≤ (η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ := by positivity
    linarith
  have hε_bd : (η / 4) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2 * ζ ≤ ε X :=
    hδ_sum.trans (min_le_left _ _)
  linarith

end OutgoingEstimate

section IncomingEstimate

private lemma triple_sum_le_beta_add {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q w : ℕ} (hpq : p < q)
    (ht_in : targetPart T w = p ∨ targetPart T w = q)
    {Y K δ : ℝ} (hY0 : 0 ≤ Y) (hK0 : 0 ≤ K) (hδ : 0 ≤ δ)
    (hpi : ∀ a : ℝ, (p : ℝ) * Y / K ≤ a →
      weightedPrimeIntervalSum a ≤ Real.log (4 / 3 : ℝ) + δ)
    (hk_pos : 0 < kappa Y w) :
    (1 / (kappa Y w : ℝ)) *
      ∑ ℓ ∈ (primeSupport w).filter (fun (ℓ : ℕ) ↦ Y < (ℓ : ℝ)),
        ∑ c ∈ (Finset.Icc 1 ⌊K⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T),
          ∑ r ∈ (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
              (fun (r : ℕ) ↦ r.Prime ∧
                (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
                (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))),
            Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ)) ≤
      betaConst T + targetRecipMass T * δ := by
  let L_set : Finset ℕ := (primeSupport w).filter (fun (ℓ : ℕ) ↦ Y < (ℓ : ℝ))
  let C_set : Finset ℕ := (Finset.Icc 1 ⌊K⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)
  have hL_card : (L_set.card : ℝ) = (kappa Y w : ℝ) := by
    rw [kappa_def]
  have hk_pos_R : (0 : ℝ) < (kappa Y w : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp_le_t : p ≤ targetPart T w := by
    rcases ht_in with h | h
    · exact le_of_eq h.symm
    · exact (h ▸ hpq).le
  have hC_sub : ∀ c ∈ C_set, c ∈ fullTargetParts T := fun c hc ↦
    (Finset.mem_filter.mp hc).2
  have h_recip_le : ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ targetRecipMass T :=
    sum_inv_fullTargetParts_le hC_sub hT
  have hlog43_nn : 0 ≤ Real.log (4 / 3 : ℝ) + δ := by
    have : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  have hℓ_bound : ∀ ℓ ∈ L_set,
      ∑ c ∈ C_set,
        ∑ r ∈ (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
            (fun (r : ℕ) ↦ r.Prime ∧
              (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
              (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))),
          Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ)) ≤
        betaConst T + targetRecipMass T * δ := by
    intro ℓ hℓ
    have hℓ_filt := Finset.mem_filter.mp hℓ
    have hℓ_gt_Y : Y < (ℓ : ℝ) := hℓ_filt.2
    have h_c_term : ∀ c ∈ C_set,
        ∑ r ∈ (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
            (fun (r : ℕ) ↦ r.Prime ∧
              (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
              (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))),
          Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ)) ≤
        ((1 : ℝ) / (c : ℝ)) * (Real.log (4 / 3 : ℝ) + δ) := by
      intro c hc
      have hc_filt := Finset.mem_filter.mp hc
      have hc1 : 1 ≤ c := hc_filt.2.1
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
      have hc_le_K : (c : ℝ) ≤ K :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hc_filt.1).2).trans (Nat.floor_le hK0)
      let a : ℝ := (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ)
      have ha_ge : (p : ℝ) * Y / K ≤ a := by
        dsimp only [a]
        have hnum : (p : ℝ) * Y ≤ (targetPart T w : ℝ) * (ℓ : ℝ) :=
          mul_le_mul (by exact_mod_cast hp_le_t) hℓ_gt_Y.le hY0
            (Nat.cast_nonneg (targetPart T w))
        by_cases hK_pos : 0 < K
        · exact div_le_div₀ (by positivity) hnum hc_pos hc_le_K
        · have hK0' : K = 0 := le_antisymm (not_lt.mp hK_pos) hK0
          rw [hK0', div_zero]
          positivity
      have hset_eq :
          (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
              (fun (r : ℕ) ↦ r.Prime ∧
                (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
                (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))) =
          (Finset.Icc 1 ⌈(4 / 3 : ℝ) * a⌉₊).filter
              (fun (r : ℕ) ↦ r.Prime ∧ a < (r : ℝ) ∧ (r : ℝ) < (4 / 3 : ℝ) * a) := by
        have h43a : (4 / 3 : ℝ) * a = 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ)) := by
          dsimp only [a]; ring
        rw [h43a]
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hr1, _⟩, hr_pr, har, hrb⟩
          have hr_ceil : r ≤ ⌈4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌉₊ := by
            by_contra hgt
            have hlt : ⌈4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌉₊ < r :=
              Nat.lt_of_not_le hgt
            have : 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ)) ≤ (r : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
            linarith
          exact ⟨⟨hr1, hr_ceil⟩, hr_pr, har, hrb⟩
        · rintro ⟨⟨hr1, _⟩, hr_pr, har, hrb⟩
          exact ⟨⟨hr1, Nat.le_floor hrb.le⟩, hr_pr, har, hrb⟩
      have hsum_eq :
          ∑ r ∈ (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
              (fun (r : ℕ) ↦ r.Prime ∧
                (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
                (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))),
            Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ)) =
          ((1 : ℝ) / (c : ℝ)) * weightedPrimeIntervalSum a := by
        rw [hset_eq, weightedPrimeIntervalSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (hpi a ha_ge) (by positivity)
    calc ∑ c ∈ C_set, _
        ≤ ∑ c ∈ C_set, ((1 : ℝ) / (c : ℝ)) * (Real.log (4 / 3 : ℝ) + δ) :=
          Finset.sum_le_sum h_c_term
      _ = (∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) * (Real.log (4 / 3 : ℝ) + δ) :=
          (Finset.sum_mul C_set (fun c ↦ (1 : ℝ) / (c : ℝ)) _).symm
      _ ≤ targetRecipMass T * (Real.log (4 / 3 : ℝ) + δ) :=
          mul_le_mul_of_nonneg_right h_recip_le hlog43_nn
      _ = betaConst T + targetRecipMass T * δ := by
          rw [betaConst_def]; ring
  calc (1 / (kappa Y w : ℝ)) * ∑ ℓ ∈ L_set, _
      ≤ (1 / (kappa Y w : ℝ)) * ∑ _ℓ ∈ L_set, (betaConst T + targetRecipMass T * δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hℓ_bound) (by positivity)
    _ = (1 / (kappa Y w : ℝ)) * ((L_set.card : ℝ) * (betaConst T + targetRecipMass T * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = betaConst T + targetRecipMass T * δ := by
        rw [hL_card]
        field_simp [hk_pos_R.ne']

/-- Uniform incoming estimate: for any `T` containing primes `p < q`, `¬Sat`-cutoff `n₀`, and
post-cutoff episode start `m + 1`, there exists a nonnegative function `ε' : ℝ → ℝ` with
`ε' X → 0` as `X → ∞` such that for all sufficiently large proper records `N > m`, every value `w`
satisfies `incomingWeight T p q m N w ≤ betaConst T + ε' X` (in particular, every proper value
receiving an edge in `exchangeEdges T p q m N`). -/
theorem exists_incomingWeight_le {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q n₀ m : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∃ ε' : ℝ → ℝ, (∀ X : ℝ, 0 ≤ ε' X) ∧ Tendsto ε' atTop (𝓝 0) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
        ∀ w : ℕ, incomingWeight T p q m N w ≤ betaConst T + ε' ((p : ℝ) * (ewSeq N : ℝ)) := by
  have hcard : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨p, hpT, q, hqT, hpq.ne⟩
  have hp : p.Prime := hT p hpT
  have hSigma_pos : 0 < targetRecipMass T := by
    rw [targetRecipMass_def]
    refine Finset.prod_pos fun t ht ↦ ?_
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hT t ht).two_le
    have : 0 < (t : ℝ) - 1 := by linarith
    positivity
  have hbeta_pos : 0 < betaConst T := by
    rw [betaConst_def]
    exact mul_pos hSigma_pos (Real.log_pos (by norm_num))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, N_rec, hrec_bd⟩ :=
    exists_record_scale_summary hT hcard hpT hcut hm hstart (ε := (1 / 2 : ℝ)) (by norm_num)
  let P_in : ℝ → ℝ → Prop := fun X δ ↦
    0 ≤ cutoffY X ∧ 0 ≤ cutoffK X ∧
      ∀ a : ℝ, (p : ℝ) * cutoffY X / cutoffK X ≤ a →
        weightedPrimeIntervalSum a ≤ Real.log (4 / 3 : ℝ) + δ / targetRecipMass T
  have hP_ev : ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → P_in X δ := by
    intro δ hδ
    have hδ_div : 0 < δ / targetRecipMass T := div_pos hδ hSigma_pos
    have hlim := Metric.tendsto_atTop.mp tendsto_weightedPrimeIntervalSum
      (δ / targetRecipMass T) hδ_div
    obtain ⟨A₀, hA₀⟩ := hlim
    have hY0 := tendsto_cutoffY.eventually (eventually_ge_atTop (0 : ℝ))
    have hK0 := tendsto_cutoffK.eventually (eventually_ge_atTop (0 : ℝ))
    have hYK := (tendsto_cutoffY_div_cutoffK.const_mul_atTop (Nat.cast_pos.mpr hp.pos)).eventually
      (eventually_ge_atTop A₀)
    rw [eventually_atTop] at hY0 hK0 hYK
    obtain ⟨X₁, hX₁⟩ := hY0
    obtain ⟨X₂, hX₂⟩ := hK0
    obtain ⟨X₃, hX₃⟩ := hYK
    refine ⟨max X₁ (max X₂ X₃), fun X hX ↦ ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    refine ⟨hX₁ X hX1, hX₂ X hX2, fun a ha ↦ ?_⟩
    have hA₀_le : A₀ ≤ (p : ℝ) * cutoffY X / cutoffK X := by
      rw [mul_div_assoc]
      exact hX₃ X hX3
    have hdist := hA₀ a (hA₀_le.trans ha)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  obtain ⟨ε', hε'_nn, hε'_lim, X₀, hX₀⟩ := exists_vanishing_error_of_eventually hP_ev
  obtain ⟨N_X, hN_X⟩ :=
    ((tendsto_ewSeq_mul_atTop hp.one_le).eventually (eventually_ge_atTop X₀)).exists_forall_of_atTop
  refine ⟨ε', hε'_nn, hε'_lim, max N_rec N_X, fun N hN hmN hrec w ↦ ?_⟩
  have hN_rec : N_rec ≤ N := le_trans (le_max_left _ _) hN
  have hN_X_le : N_X ≤ N := le_trans (le_max_right _ _) hN
  set X : ℝ := (p : ℝ) * (ewSeq N : ℝ)
  set Y : ℝ := cutoffY X
  set K : ℝ := cutoffK X
  have hX_ge : X₀ ≤ X := hN_X N hN_X_le
  obtain ⟨hY0, hK0, hpi⟩ := hX₀ X hX_ge
  obtain ⟨hTY_lt, _, _, _, _, _⟩ := hrec_bd N hN_rec hmN hrec
  have hTY : ∀ s ∈ T, (s : ℝ) ≤ Y := fun s hs ↦ (hTY_lt s hs).le
  set S_in := (exchangeEdges T p q m N).filter (fun e ↦ edgeDest T e = w)
  rcases S_in.eq_empty_or_nonempty with h_empty | h_ne
  · rw [incomingWeight_def]
    change ∑ e ∈ S_in, exchangeEdgeWeight T Y (ewSeq e.1) e.2.1 ≤ betaConst T + ε' X
    rw [h_empty, Finset.sum_empty]
    exact add_nonneg hbeta_pos.le (hε'_nn X)
  · obtain ⟨e₀, he₀⟩ := h_ne
    have he₀_filt := Finset.mem_filter.mp he₀
    rcases e₀ with ⟨i₀, r₀, t₀, ℓ₀⟩
    obtain ⟨hi₀_mem, hadm₀⟩ := (mem_exchangeEdges_iff T p q m N i₀ r₀ t₀ ℓ₀).mp he₀_filt.1
    have hmi₀ : m < i₀ := (mem_goodSourceIndices_iff.mp hi₀_mem).1
    have hres₀ := exchange_admissible_of_episode hT hpT hqT hpq hTY hcut hm hstart hmi₀ hadm₀
    have hdest₀ : exchangeDest t₀ (exchangeCofactor T (ewSeq i₀) r₀) ℓ₀ = w := by
      simpa [edgeDest_def] using he₀_filt.2
    have ht_eq : targetPart T w = t₀ := by rw [← hdest₀]; exact hres₀.1
    have ht_in : targetPart T w = p ∨ targetPart T w = q := by
      rw [ht_eq]
      exact (isAdmissibleExchange_def T p q Y K i₀ r₀ t₀ ℓ₀).mp hadm₀ |>.2.2.2.2.2.2.2.1
    have hk_w : 4 ≤ kappa Y w := by
      have hk_eq : kappa Y w = kappa Y (ewSeq i₀) := by
        rw [← hdest₀]; exact hres₀.2.2.2.2.2.2
      rw [hk_eq]
      exact (isAdmissibleExchange_def T p q Y K i₀ r₀ t₀ ℓ₀).mp hadm₀ |>.2.2.1.2.2
    have h_triple := incomingWeight_le_triple_sum hT hpT hqT hpq hTY hcut hm hstart w
    have h_bd := triple_sum_le_beta_add hT hpq ht_in hY0 hK0
      (div_nonneg (hε'_nn X) hSigma_pos.le) hpi (by omega : 0 < kappa Y w)
    have heq_mass : targetRecipMass T * (ε' X / targetRecipMass T) = ε' X := by
      field_simp [hSigma_pos.ne']
    rw [heq_mass] at h_bd
    exact h_triple.trans h_bd

end IncomingEstimate

section EpisodeExclusion

/-- Episode exclusion after a `¬Sat`-cutoff: for a finite set `T` of at least two primes and any
`¬Sat`-cutoff `n₀` for `T`, only finitely many `T`-covered episodes begin after `n₀`. -/
theorem finite_startsTCoveredEpisode_gt_of_isNegSatCutoff {T : Finset ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hcard : 2 ≤ T.card) {n₀ : ℕ} (hcut : IsNegSatCutoff T n₀) :
    {s : ℕ | n₀ < s ∧ StartsTCoveredEpisode T s}.Finite := by
  by_contra hinf
  change {s : ℕ | n₀ < s ∧ StartsTCoveredEpisode T s}.Infinite at hinf
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b, hbT, hba⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) a
  obtain ⟨p, q, hpT, hqT, hpq⟩ : ∃ p q, p ∈ T ∧ q ∈ T ∧ p < q := by
    rcases lt_or_gt_of_ne hba with hlt | hgt
    · exact ⟨b, a, hbT, haT, hlt⟩
    · exact ⟨a, b, haT, hbT, hgt⟩
  have hp : p.Prime := hT p hpT
  obtain ⟨s₀, hs₀_gt, hs₀_start⟩ := hinf.nonempty
  have hs₀2 : 2 ≤ s₀ := hs₀_start.1
  let m : ℕ := s₀ - 1
  have hm : n₀ < m + 1 := by omega
  have hstart : StartsTCoveredEpisode T (m + 1) := by
    simpa [m, Nat.sub_add_cancel (by omega : 1 ≤ s₀)] using hs₀_start
  have hmargin : betaConst T < alphaConst p q := betaConst_lt_alphaConst hT hpT hqT hpq
  have hSigma_pos : 0 < targetRecipMass T := by
    rw [targetRecipMass_def]
    refine Finset.prod_pos fun t ht ↦ ?_
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hT t ht).two_le
    have : 0 < (t : ℝ) - 1 := by linarith
    positivity
  have hbeta_pos : 0 < betaConst T := by
    rw [betaConst_def]
    exact mul_pos hSigma_pos (Real.log_pos (by norm_num))
  let Δ : ℝ := alphaConst p q - betaConst T
  have hΔ_pos : 0 < Δ := sub_pos.mpr hmargin
  let M : ℝ := alphaConst p q + 2
  have hM_pos : 0 < M := by
    have : 0 < alphaConst p q := lt_trans hbeta_pos hmargin
    linarith
  let δ : ℝ := min (1 / 2 : ℝ) (Δ / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_alpha : δ < alphaConst p q := by
    have h1 : δ ≤ Δ / (2 * M) := min_le_right _ _
    have h2 : Δ < alphaConst p q := by dsimp only [Δ]; linarith
    have h3 : (2 : ℝ) ≤ M := by
      have : 0 < alphaConst p q := lt_trans hbeta_pos hmargin
      dsimp only [M]; linarith
    have h4 : Δ / (2 * M) ≤ Δ / 4 := div_le_div_of_nonneg_left hΔ_pos.le (by norm_num) (by linarith)
    linarith
  let c_gap : ℝ := (Δ / 2) / (betaConst T + δ)
  have hc_gap_pos : 0 < c_gap := by positivity
  have hgap_mul : (1 + c_gap) * (betaConst T + δ) ≤ (alphaConst p q - δ) * (1 - δ) := by
    have hlhs : (1 + c_gap) * (betaConst T + δ) = betaConst T + δ + Δ / 2 := by
      dsimp only [c_gap]
      have hne : betaConst T + δ ≠ 0 := by linarith
      field_simp
    have hδM : δ * M ≤ Δ / 2 := by
      have h1 : δ ≤ Δ / (2 * M) := min_le_right _ _
      have h2 : δ * (2 * M) ≤ Δ := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hδM_eq : δ * M = δ * alphaConst p q + 2 * δ := by dsimp only [M]; ring
    have hδ_sq : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith [hlhs]
  obtain ⟨_, _, _, c_F, _, _, _, _, hc_F_pos, _, N_rec, hrec_bd⟩ :=
    exists_record_scale_summary hT hcard hpT hcut hm hstart (ε := δ) hδ_pos
  obtain ⟨ε, hε_nn, hε_lim, N_out, hout_bd⟩ :=
    exists_outgoingWeight_ge hT hpT hqT hpq hcut hm hstart
  obtain ⟨ε', hε'_nn, hε'_lim, N_in, hin_bd⟩ :=
    exists_incomingWeight_le hT hpT hqT hpq hcut hm hstart
  have hX_out := (hε_lim.comp (tendsto_ewSeq_mul_atTop hp.one_le)).eventually
    (eventually_le_nhds (by simpa using hδ_pos))
  have hX_in := (hε'_lim.comp (tendsto_ewSeq_mul_atTop hp.one_le)).eventually
    (eventually_le_nhds (by simpa using hδ_pos))
  have hX_pop :=
    ((real_div_cutoffL_tendsto_atTop.comp (tendsto_ewSeq_mul_atTop hp.one_le)).const_mul_atTop
      hc_F_pos).eventually (eventually_gt_atTop ((properCount T m : ℝ) / c_gap))
  rw [eventually_atTop] at hX_out hX_in hX_pop
  obtain ⟨N₁, hN₁⟩ := hX_out
  obtain ⟨N₂, hN₂⟩ := hX_in
  obtain ⟨N₃, hN₃⟩ := hX_pop
  let B : ℕ := max (max N_rec (max N_out N_in)) (max N₁ (max N₂ N₃))
  obtain ⟨N, hB_lt_N, hmN, hrec, _⟩ :=
    exists_properRecord_gt hT hcard hcut hm hstart hinf B
  have hN_rec : N_rec ≤ N := by omega
  have hN_out : N_out ≤ N := by omega
  have hN_in : N_in ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  set X : ℝ := (p : ℝ) * (ewSeq N : ℝ)
  have hε_le : ε X ≤ δ := hN₁ N hN1
  have hε'_le : ε' X ≤ δ := hN₂ N hN2
  have hpop_gt : (properCount T m : ℝ) / c_gap < c_F * (X / cutoffL X) := hN₃ N hN3
  obtain ⟨hTY_lt, _, _, hF_lb, _, hG_lb⟩ := hrec_bd N hN_rec hmN hrec
  have hTY : ∀ s ∈ T, (s : ℝ) ≤ cutoffY X := fun s hs ↦ (hTY_lt s hs).le
  have h_dbl := sum_outgoingWeight_eq_sum_incomingWeight hT hpT hqT hpq hTY hcut hm hstart
  have hW_lb : (alphaConst p q - δ) * (goodCount T p m N : ℝ) ≤
      ∑ i ∈ goodSourceIndices T p m N, outgoingWeight T p q m N i := by
    calc (alphaConst p q - δ) * (goodCount T p m N : ℝ)
        = ∑ _i ∈ goodSourceIndices T p m N, (alphaConst p q - δ) := by
          rw [goodCount_def, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ goodSourceIndices T p m N, outgoingWeight T p q m N i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have h1 := hout_bd N hN_out hmN hrec i hi
          linarith
  have hW_ub :
      ∑ w ∈ ((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq,
          incomingWeight T p q m N w ≤
        (betaConst T + δ) * (properCount T N : ℝ) := by
    calc ∑ w ∈ ((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq,
            incomingWeight T p q m N w
        ≤ ∑ _w ∈ ((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq,
            (betaConst T + δ) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have h1 := hin_bd N hN_in hmN hrec w
          linarith
      _ = (betaConst T + δ) * (properCount T N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_image_ewSeq_isTProper_eq_properCount, mul_comm]
  have hGF : (alphaConst p q - δ) * ((1 - δ) * (fullCount T N : ℝ)) ≤
      (alphaConst p q - δ) * (goodCount T p m N : ℝ) :=
    mul_le_mul_of_nonneg_left hG_lb (by linarith)
  have hFP : (1 + c_gap) * (betaConst T + δ) * (fullCount T N : ℝ) ≤
      (betaConst T + δ) * (properCount T N : ℝ) := by
    calc (1 + c_gap) * (betaConst T + δ) * (fullCount T N : ℝ)
        ≤ (alphaConst p q - δ) * (1 - δ) * (fullCount T N : ℝ) :=
          mul_le_mul_of_nonneg_right hgap_mul (Nat.cast_nonneg _)
      _ = (alphaConst p q - δ) * ((1 - δ) * (fullCount T N : ℝ)) := by ring
      _ ≤ (alphaConst p q - δ) * (goodCount T p m N : ℝ) := hGF
      _ ≤ ∑ i ∈ goodSourceIndices T p m N, outgoingWeight T p q m N i := hW_lb
      _ = ∑ w ∈ ((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq,
            incomingWeight T p q m N w := h_dbl
      _ ≤ (betaConst T + δ) * (properCount T N : ℝ) := hW_ub
  have hF_le_P : (1 + c_gap) * (fullCount T N : ℝ) ≤ (properCount T N : ℝ) := by
    have h1 : (betaConst T + δ) * ((1 + c_gap) * (fullCount T N : ℝ)) ≤
        (betaConst T + δ) * (properCount T N : ℝ) := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hP_le_F : (properCount T N : ℝ) ≤ (fullCount T N : ℝ) + (properCount T m : ℝ) := by
    exact_mod_cast properCount_le_fullCount_add hcut hm hstart (N := N)
  have hcF_le_Pm : c_gap * (fullCount T N : ℝ) ≤ (properCount T m : ℝ) := by linarith
  have hF_gt : (properCount T m : ℝ) / c_gap < (fullCount T N : ℝ) := lt_of_lt_of_le hpop_gt hF_lb
  have hcontra : (properCount T m : ℝ) < c_gap * (fullCount T N : ℝ) := by
    have := mul_lt_mul_of_pos_left hF_gt hc_gap_pos
    rwa [mul_div_cancel₀ _ hc_gap_pos.ne'] at this
  linarith

end EpisodeExclusion

end Papers.arxiv_2609_18054
