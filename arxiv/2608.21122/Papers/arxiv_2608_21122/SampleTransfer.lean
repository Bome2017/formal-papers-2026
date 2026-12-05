module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.ContinuumPopulation
public import Papers.arxiv_2608_21122.WindowLocalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum-to-Sample Window Transfer for LABS

This module formalizes the continuum-to-sample profile transfer on tracking windows and the
single-kink sample localization transfer for Look-Ahead Binary Segmentation (LABS).

## Main declarations

- `tracksWindow_right_le`: right-endpoint bound $e \le n$ on sample windows tracking $(\alpha,
  \beta)$ with $\beta \le 1$.
- `linContrast_ge_subsetDiscreteProfile_sub`: lower bound on the observed contrast at any
  candidate $b \in B_{s,e}$ on the uniform noise event $E_n$ in terms of the subset discrete
  profile $|D_U(b)|$, exterior signal strength, and uniform noise bound.
- `transfer_to_sample_window`: transfers non-degenerate continuum population profile maximization,
  margin, amplitude, and quadratic curvature on a fixed rescaled window $(\alpha, \beta)$ to the
  noiseless discrete subset profile $D_V$ on any tracking sample window $(s, e]$.
- `single_kink_sample_transfer`, `single_kink_detection_and_localization`: direct sample-window
  transfer and $O(\bar r_n)$ detection-and-localization for windows containing a single live kink.

## Source correspondence

Formalizes Supplement Lemma S3.6 (`\ref{lem:transfer}`, `LABS_arxiv.tex:1854-2004`) and the
single-kink sample transfer used in Proposition S3.1 (`\ref{prop:track_prop}`, Case $k = 1$ and
Case B re-test, `LABS_arxiv.tex:2075-2095`, `2121-2136`) and Lemma S4.3 (`\ref{lem:grt}`,
`LABS_arxiv.tex:2525-2532`) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary
segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open scoped Topology

section Helpers

private lemma rBar_le_two_rpow' {n : ℕ} (hn : 1 ≤ n) :
    rBar n ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [rBar_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hn_pos.le
  have h2 : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
  have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
    calc (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hle : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  linarith [show (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) = 4 * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) by
    ring]

private lemma exists_nat_rBar_le_mul' (A B c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ A * rBar n + B ≤ c * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * max A 0 + max B 0) / c + 1)
  refine ⟨max 4 (M ^ 4), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnM : (M : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (le_max_right 4 (M ^ 4)).trans hn
  have hq : (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]; norm_num
    exact hnM
  have hc_bound : 2 * max A 0 + max B 0 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [(div_le_iff₀ hc).mp (show (2 * max A 0 + max B 0) / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) by
      linarith)]
  have hA : A * rBar n ≤ max A 0 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (rBar_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (rBar_le_two_rpow' (by omega)) (le_max_right _ _))
  have hB : B ≤ max B 0 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right _ _)
      (Real.one_le_rpow hn1 (by norm_num)))
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc A * rBar n + B ≤ (2 * max A 0 + max B 0) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hc_bound (by positivity)
    _ = c * (n : ℝ) := by rw [mul_assoc, hmul]

private lemma exists_nat_small_regime_lt' (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      C * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) < ε := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ C * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))
      Filter.atTop (𝓝 0) := by
    have hconst : signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
      rw [Real.one_rpow, mul_one, mul_one]; exact signalStrengthUpperConst_pos.ne'
    have hscaled := (tendsto_signalStrength_small_regime_bound 1 1).const_mul
      (C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ)))
    rw [mul_zero] at hscaled
    refine hscaled.congr fun n ↦ ?_
    rw [show (C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) *
            (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) =
        ((C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) by ring,
      div_mul_cancel₀ _ hconst]
  exact Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))

private lemma exists_nat_sqrt_ge (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ B ≤ Real.sqrt (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max B 0)
  refine ⟨max 4 (M ^ 2), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  exact (le_max_left B 0).trans (hM.trans ((Real.le_sqrt (Nat.cast_nonneg M)
    (Nat.cast_nonneg n)).mpr (by exact_mod_cast (le_max_right 4 (M ^ 2)).trans hn)))

private lemma exists_nat_log_div_sqrt_lt' (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.sqrt (Real.log (n : ℝ)) < ε * Real.sqrt (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul' (max C 0) 0 (ε / 2) (by positivity)
  refine ⟨max n₀ 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbound := (hn₀ n ((le_max_left _ _).trans hn)).2
  rw [add_zero, rBar_def, Real.sqrt_mul hn_pos.le] at hbound
  have hC : C * Real.sqrt (Real.log (n : ℝ)) ≤ max C 0 * Real.sqrt (Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul : max C 0 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
      (ε / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.mul_self_sqrt hn_pos.le]; linarith
  nlinarith [mul_pos (half_pos hε) hsn]

private lemma one_le_sqrt_log {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.one_le_sqrt.mpr ((Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9]))

/-- Any sample window tracking a population window $(\alpha, \beta)$ with $\beta \le 1$ at scale
$C_\star \bar r_n$ satisfies $e \le n$ for all sufficiently large $n$. -/
theorem tracksWindow_right_le {Cstar α β : ℝ} (hβ1 : β ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e → e ≤ n := by
  rcases eq_or_lt_of_le hβ1 with rfl | hβlt
  · exact ⟨0, fun n _ s e htr ↦ by rw [TracksWindow_def] at htr; rw [htr.2.2.2 rfl]⟩
  · obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul' Cstar 0 (1 - β) (sub_pos.mpr hβlt)
    refine ⟨n₀, fun n hn s e htr ↦ ?_⟩
    rw [TracksWindow_def] at htr
    have hstep := (hn₀ n hn).2
    have he_hi := (abs_le.mp htr.2.1).2
    exact_mod_cast (by linarith : (e : ℝ) ≤ (n : ℝ))

private lemma sum_hinge_mul_contrastVec_eq_zero_of_notMem' {s e b τ : ℕ}
    (hτ : τ ∉ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, hinge τ t * contrastVec s e b t = 0 := by
  rw [mem_plCandidateSet] at hτ
  rcases le_or_gt τ (s + 1) with hle | hgt
  · have hterm : ∀ t ∈ windowSet s e,
        hinge τ t * contrastVec s e b t =
          (t : ℝ) * contrastVec s e b t - (τ : ℝ) * contrastVec s e b t := fun t ht ↦ by
      rw [mem_windowSet] at ht; rw [hinge_of_le (by omega)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_contrastVec_eq_zero, sum_contrastVec_eq_zero, mul_zero, sub_zero]
  · exact Finset.sum_eq_zero fun t ht ↦ by
      rw [mem_windowSet] at ht; rw [hinge_eq_zero_of_le (by omega), zero_mul]

/-- Lower bound on the observed contrast at any interior candidate $b \in B_{s,e}$ on the uniform
noise event $E_n$ in terms of the noiseless subset profile $|D_U(b)|$, exterior signal strength,
and uniform noise level. -/
theorem linContrast_ge_subsetDiscreteProfile_sub {N : ℕ} (d : Fin N → ℝ)
    {n : ℕ} {σ : NNReal} {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
    {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ}
    (hω : ω ∈ noiseGoodEvent n σ ε)
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ))
    {s e b : ℕ} (he : e ≤ n) (hb : b ∈ plCandidateSet s e) (U : Finset (Fin N)) :
    |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b| -
        exteriorSignalStrength d U n s e τ -
        (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
      linContrast (fun t ↦ f t + ε t ω) s e b := by
  have hb' := mem_plCandidateSet.mp hb
  have hnoise : |∑ t ∈ windowSet s e, ε t ω * contrastVec s e b t| ≤
      (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) := by
    rw [noiseGoodEvent_def] at hω
    have h1 := hω.1
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1
    rw [Finset.sum_congr rfl fun t _ ↦ mul_comm (ε t ω) (contrastVec s e b t)]
    exact h1 s (Finset.mem_range.mpr (by omega)) e (Finset.mem_Icc.mpr ⟨by omega, he⟩) b hb
  have hf_all : ∑ t ∈ windowSet s e, f t * contrastVec s e b t =
      ∑ j : Fin N, (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t := by
    rw [inner_signal_contrastVec hf he b,
      ← Finset.sum_sdiff (Finset.subset_univ (liveKinks τ s e))]
    have hzero : ∑ j ∈ Finset.univ \ liveKinks τ s e,
        (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : τ j ∉ plCandidateSet s e := by
        have h1 := (Finset.mem_sdiff.mp hj).2; rwa [mem_liveKinks] at h1
      rw [sum_hinge_mul_contrastVec_eq_zero_of_notMem' hnot, mul_zero]
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j]
  have hf_split : ∑ t ∈ windowSet s e, f t * contrastVec s e b t =
      -subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b +
        ∑ j ∈ Finset.univ \ U,
          (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t := by
    rw [hf_all, ← Finset.sum_sdiff (Finset.subset_univ U), add_comm, subsetDiscreteProfile_def,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg : (∑ t ∈ windowSet s e, hinge (τ j) t * (-contrastVec s e b t)) =
        -(∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hneg]; ring
  have hext_le :
      |∑ j ∈ Finset.univ \ U,
          (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t| ≤
        exteriorSignalStrength d U n s e τ := by
    rw [exteriorSignalStrength_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    by_cases hτ : τ j ∈ plCandidateSet s e
    · have hτ' := mem_plCandidateSet.mp hτ
      rw [signalStrength_of_mem (d j) n hτ, sum_hinge_mul_contrastVec_eq hb (by omega)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_div, abs_neg, abs_norm]
      exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _)
    · rw [signalStrength_eq_zero_of_notMem (d j) n hτ,
        sum_hinge_mul_contrastVec_eq_zero_of_notMem' hτ, abs_zero, mul_zero]
  rw [linContrast_def]
  set D_val := subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b
  set E_val := ∑ j ∈ Finset.univ \ U,
    (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t
  set N_val := ∑ t ∈ windowSet s e, ε t ω * contrastVec s e b t
  have htot : (∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e b t) =
      -D_val + E_val + N_val := by
    have h1 : (∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e b t) =
        (∑ t ∈ windowSet s e, f t * contrastVec s e b t) + N_val := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1, hf_split]
  have hrev := abs_sub_abs_le_abs_sub (-D_val) (-E_val - N_val)
  rw [show -D_val - (-E_val - N_val) = -D_val + E_val + N_val by ring, ← htot,
    show -E_val - N_val = -(E_val + N_val) by ring, abs_neg, abs_neg] at hrev
  linarith [abs_add_le E_val N_val, hext_le, hnoise, hrev]

private lemma unitGram_abs_and_lip_w {p w₁ w₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw₁0 : 0 ≤ w₁) (hw₁1 : w₁ ≤ 1)
    (hw₂0 : 0 ≤ w₂) (hw₂1 : w₂ ≤ 1) :
    |unitGram p w₁| ≤ 2 ∧ |unitGram p w₁ - unitGram p w₂| ≤ 3 * |w₁ - w₂| := by
  have hc2_nn : 0 ≤ p * (1 - p) ^ 2 / 2 := div_nonneg (mul_nonneg hp0 (sq_nonneg _)) (by norm_num)
  have hc2_le : p * (1 - p) ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - p)]
  have hc3_nn : 0 ≤ (1 - p) ^ 2 * (2 * p + 1) / 6 := by positivity
  have hc3_le : (1 - p) ^ 2 * (2 * p + 1) / 6 ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - p)]
  have hm1_0 : 0 ≤ max (w₁ - p) 0 := le_max_right _ _
  have hm1_1 : max (w₁ - p) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  have hm2_0 : 0 ≤ max (w₂ - p) 0 := le_max_right _ _
  have hm2_1 : max (w₂ - p) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  constructor
  · rw [unitGram_def, show -w₁ ^ 2 * (1 - p) ^ 2 * (2 * w₁ * p + w₁ - 3 * p) / 6 +
        max (w₁ - p) 0 ^ 3 / 6 = (p * (1 - p) ^ 2 / 2) * w₁ ^ 2 -
        ((1 - p) ^ 2 * (2 * p + 1) / 6) * w₁ ^ 3 + max (w₁ - p) 0 ^ 3 / 6 by ring]
    have h1 : (p * (1 - p) ^ 2 / 2) * w₁ ^ 2 ≤ 1 / 2 :=
      (mul_le_of_le_one_right hc2_nn (by nlinarith)).trans hc2_le
    have h2 : ((1 - p) ^ 2 * (2 * p + 1) / 6) * w₁ ^ 3 ≤ 1 / 2 :=
      (mul_le_of_le_one_right hc3_nn (pow_le_one₀ hw₁0 hw₁1)).trans hc3_le
    have h3 : max (w₁ - p) 0 ^ 3 ≤ 1 := pow_le_one₀ hm1_0 hm1_1
    exact abs_le.mpr ⟨by linarith [mul_nonneg hc2_nn (sq_nonneg w₁), pow_nonneg hm1_0 3],
      by linarith [mul_nonneg hc3_nn (pow_nonneg hw₁0 3)]⟩
  · rw [unitGram_def, unitGram_def]
    set c₂ := p * (1 - p) ^ 2 / 2; set c₃ := (1 - p) ^ 2 * (2 * p + 1) / 6
    set m₁ := max (w₁ - p) 0; set m₂ := max (w₂ - p) 0
    rw [show (-w₁ ^ 2 * (1 - p) ^ 2 * (2 * w₁ * p + w₁ - 3 * p) / 6 + m₁ ^ 3 / 6) -
        (-w₂ ^ 2 * (1 - p) ^ 2 * (2 * w₂ * p + w₂ - 3 * p) / 6 + m₂ ^ 3 / 6) =
        c₂ * (w₁ - w₂) * (w₁ + w₂) - c₃ * (w₁ - w₂) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) +
          (m₁ - m₂) * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) / 6 by dsimp [c₂, c₃]; ring]
    have hsum_w : |w₁ + w₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hquad_w : |w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2| ≤ 3 :=
      abs_le.mpr ⟨by nlinarith [mul_nonneg hw₁0 hw₂0], by nlinarith⟩
    have hquad_m : |m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2| ≤ 3 :=
      abs_le.mpr ⟨by nlinarith [mul_nonneg hm1_0 hm2_0], by nlinarith⟩
    have hm_diff : |m₁ - m₂| ≤ |w₁ - w₂| := (abs_max_sub_max_le_abs _ _ _).trans_eq (by ring_nf)
    have ht1 : |c₂ * (w₁ - w₂) * (w₁ + w₂)| ≤ |w₁ - w₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc2_nn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hc2_le (abs_nonneg _)) hsum_w (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht2 : |c₃ * (w₁ - w₂) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)| ≤ (3 / 2) * |w₁ - w₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc3_nn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hc3_le (abs_nonneg _)) hquad_w (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht3 : |(m₁ - m₂) * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) / 6| ≤ (1 / 2) * |w₁ - w₂| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul hm_diff hquad_m (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
    linarith [abs_sub (c₂ * (w₁ - w₂) * (w₁ + w₂))
        (c₃ * (w₁ - w₂) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)),
      abs_add_le (c₂ * (w₁ - w₂) * (w₁ + w₂) - c₃ * (w₁ - w₂) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))
        ((m₁ - m₂) * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) / 6)]

private lemma sqrt_cube_norm_ge {η w : ℝ} (hη0 : 0 < η) (hw_lo : η ≤ w) (hw_hi : w ≤ 1 - η) :
    η ^ 3 / 2 ≤ Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hprod : η ^ 2 ≤ w * (1 - w) := by
    nlinarith [mul_le_mul hw_lo (by linarith : η ≤ 1 - w) hη0.le (by linarith)]
  have hcu : η ^ 6 ≤ (w * (1 - w)) ^ 3 :=
    (show η ^ 6 = (η ^ 2) ^ 3 by ring) ▸ pow_le_pow_left₀ (by positivity) hprod 3
  calc (η ^ 3 / 2) ^ 2 = η ^ 6 / 4 := by ring
    _ ≤ η ^ 6 / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    _ ≤ w ^ 3 * (1 - w) ^ 3 / 3 :=
        (div_le_div_of_nonneg_right hcu (by norm_num)).trans_eq (by ring)

private lemma unitRatio_lipschitz_w {η p w₁ w₂ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw₁_lo : η ≤ w₁) (hw₁_hi : w₁ ≤ 1 - η)
    (hw₂_lo : η ≤ w₂) (hw₂_hi : w₂ ≤ 1 - η) :
    |unitGram p w₁ / Real.sqrt (w₁ ^ 3 * (1 - w₁) ^ 3 / 3) -
      unitGram p w₂ / Real.sqrt (w₂ ^ 3 * (1 - w₂) ^ 3 / 3)| ≤ (14 / η ^ 9) * |w₁ - w₂| := by
  have hw₁0 : 0 ≤ w₁ := by linarith
  have hw₁1 : w₁ ≤ 1 := by linarith
  have hw₂0 : 0 ≤ w₂ := by linarith
  have hw₂1 : w₂ ≤ 1 := by linarith
  set N₁ := w₁ ^ 3 * (1 - w₁) ^ 3 / 3; set N₂ := w₂ ^ 3 * (1 - w₂) ^ 3 / 3
  set S₁ := Real.sqrt N₁; set S₂ := Real.sqrt N₂
  have hS₁_low : η ^ 3 / 2 ≤ S₁ := sqrt_cube_norm_ge hη0 hw₁_lo hw₁_hi
  have hS₂_low : η ^ 3 / 2 ≤ S₂ := sqrt_cube_norm_ge hη0 hw₂_lo hw₂_hi
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (by positivity) hS₁_low
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (by positivity) hS₂_low
  have hN_diff : |N₂ - N₁| ≤ |w₁ - w₂| := by
    set u₁ := w₁ * (1 - w₁); set u₂ := w₂ * (1 - w₂)
    have hu₁0 : 0 ≤ u₁ := mul_nonneg hw₁0 (by linarith)
    have hu₁1 : u₁ ≤ 1 := by nlinarith
    have hu₂0 : 0 ≤ u₂ := mul_nonneg hw₂0 (by linarith)
    have hu₂1 : u₂ ≤ 1 := by nlinarith
    rw [show N₂ - N₁ = -(w₁ - w₂) * (1 - w₁ - w₂) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) / 3 by
      dsimp [N₁, N₂, u₁, u₂]; ring,
      abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : |1 - w₁ - w₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2| ≤ 3 :=
      abs_le.mpr ⟨by nlinarith [mul_nonneg hu₁0 hu₂0], by nlinarith⟩
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
        (by positivity)) (by norm_num)).trans_eq (by ring)
  obtain ⟨hG₂_abs, hG_lip⟩ := unitGram_abs_and_lip_w hp0 hp1 hw₂0 hw₂1 hw₁0 hw₁1
  rw [abs_sub_comm w₂ w₁, abs_sub_comm (unitGram p w₂) (unitGram p w₁)] at hG_lip
  have hsplit : unitGram p w₁ / S₁ - unitGram p w₂ / S₂ =
      (unitGram p w₁ - unitGram p w₂) / S₁ +
        unitGram p w₂ * (N₂ - N₁) / (S₁ * S₂ * (S₁ + S₂)) := by
    have hdiff_S : N₂ - N₁ = (S₂ - S₁) * (S₂ + S₁) := by
      dsimp [S₁, S₂]; nlinarith [Real.mul_self_sqrt (by dsimp [N₁]; positivity : 0 ≤ N₁),
        Real.mul_self_sqrt (by dsimp [N₂]; positivity : 0 ≤ N₂)]
    have hsum_ne : S₁ + S₂ ≠ 0 := by positivity
    have h1_ne := hS₁_pos.ne'; have h2_ne := hS₂_pos.ne'; rw [hdiff_S]; field_simp; ring
  have ht1 : |(unitGram p w₁ - unitGram p w₂) / S₁| ≤ (6 / η ^ 3) * |w₁ - w₂| := by
    rw [abs_div, abs_of_pos hS₁_pos]
    exact (div_le_div₀ (by positivity) hG_lip (by positivity) hS₁_low).trans_eq
      (by field_simp; ring)
  have ht2 : |unitGram p w₂ * (N₂ - N₁) / (S₁ * S₂ * (S₁ + S₂))| ≤ (8 / η ^ 9) * |w₁ - w₂| := by
    have hden_low : η ^ 9 / 4 ≤ S₁ * S₂ * (S₁ + S₂) :=
      (by ring : η ^ 9 / 4 = (η ^ 3 / 2) * (η ^ 3 / 2) * η ^ 3).trans_le
        (mul_le_mul (mul_le_mul hS₁_low hS₂_low (by positivity) hS₁_pos.le) (by linarith)
          (by positivity) (by positivity))
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < S₁ * S₂ * (S₁ + S₂))]
    exact (div_le_div₀ (by positivity) (mul_le_mul hG₂_abs hN_diff (abs_nonneg _) (by norm_num))
      (by positivity) hden_low).trans_eq (by field_simp; ring)
  have h6_le : 6 / η ^ 3 ≤ 6 / η ^ 9 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((by ring : η ^ 9 = η ^ 3 * η ^ 6).trans_le
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ hη0.le (by linarith)) (by positivity)).trans_eq
          (mul_one _)))
  rw [hsplit]
  calc _ ≤ |(unitGram p w₁ - unitGram p w₂) / S₁| +
          |unitGram p w₂ * (N₂ - N₁) / (S₁ * S₂ * (S₁ + S₂))| := abs_add_le _ _
    _ ≤ (6 / η ^ 9) * |w₁ - w₂| + (8 / η ^ 9) * |w₁ - w₂| :=
          add_le_add (ht1.trans (mul_le_mul_of_nonneg_right h6_le (abs_nonneg _))) ht2
    _ = (14 / η ^ 9) * |w₁ - w₂| := by ring

private lemma popProfileSubset_lip_interior {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α' β' η v₁ v₂ : ℝ} (hαβ' : α' < β') (hlen2 : β' - α' ≤ 2) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hv₁_lo : α' + η * (β' - α') ≤ v₁) (hv₁_hi : v₁ ≤ β' - η * (β' - α'))
    (hv₂_lo : α' + η * (β' - α') ≤ v₂) (hv₂_hi : v₂ ≤ β' - η * (β' - α')) :
    |popProfileSubset q d V α' β' v₁ - popProfileSubset q d V α' β' v₂| ≤
      4 * (∑ j ∈ V, |d j|) * (14 / η ^ 9) * (|v₁ - v₂| / (β' - α')) := by
  have hden : 0 < β' - α' := sub_pos.mpr hαβ'
  set w₁ := (v₁ - α') / (β' - α'); set w₂ := (v₂ - α') / (β' - α')
  have hw₁_lo : η ≤ w₁ := (le_div_iff₀ hden).mpr (by linarith)
  have hw₁_hi : w₁ ≤ 1 - η := (div_le_iff₀ hden).mpr (by linarith)
  have hw₂_lo : η ≤ w₂ := (le_div_iff₀ hden).mpr (by linarith)
  have hw₂_hi : w₂ ≤ 1 - η := (div_le_iff₀ hden).mpr (by linarith)
  have hw_diff : |w₁ - w₂| = |v₁ - v₂| / (β' - α') := by
    dsimp [w₁, w₂]; rw [← sub_div, abs_div, abs_of_pos hden]; ring_nf
  have hscale_le : (β' - α') ^ (3 / 2 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow hden.le hlen2 (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℝ))).trans (by norm_num))
  rw [popProfileSubset_eq_sum_unit q d V hαβ' ⟨by nlinarith, by nlinarith⟩,
    popProfileSubset_eq_sum_unit q d V hαβ' ⟨by nlinarith, by nlinarith⟩, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hden _), ← Finset.sum_sub_distrib]
  have hsum_le :
      |∑ j ∈ V, (d j * (unitGram (max 0 (min ((q j - α') / (β' - α')) 1)) w₁ /
            Real.sqrt (w₁ ^ 3 * (1 - w₁) ^ 3 / 3)) -
          d j * (unitGram (max 0 (min ((q j - α') / (β' - α')) 1)) w₂ /
            Real.sqrt (w₂ ^ 3 * (1 - w₂) ^ 3 / 3)))| ≤
        (∑ j ∈ V, |d j|) * ((14 / η ^ 9) * |w₁ - w₂|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (unitRatio_lipschitz_w hη0 hη1 (le_max_left _ _)
        (max_le (by norm_num) (min_le_right _ _)) hw₁_lo hw₁_hi hw₂_lo hw₂_hi) (abs_nonneg _)
  rw [hw_diff] at hsum_le
  exact (mul_le_mul hscale_le hsum_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private def unitGramFormula (p w : ℝ) : ℝ :=
  -w ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6 + max (w - p) 0 ^ 3 / 6

private lemma continuous_unitGramFormula :
    Continuous (fun x : ℝ × ℝ ↦ unitGramFormula x.1 x.2) := by
  unfold unitGramFormula
  fun_prop

private def popProfileContTerm {N : ℕ} (q d : Fin N → ℝ) (j : Fin N) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  let w := (z.2 - z.1.1) / (z.1.2 - z.1.1)
  let p := max 0 (min ((q j - z.1.1) / (z.1.2 - z.1.1)) 1)
  d j * (unitGramFormula p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))

private lemma continuousAt_popProfileContTerm {N : ℕ} (q d : Fin N → ℝ) (j : Fin N)
    {z₀ : (ℝ × ℝ) × ℝ} (hlt1 : z₀.1.1 < z₀.2) (hlt2 : z₀.2 < z₀.1.2) :
    ContinuousAt (popProfileContTerm q d j) z₀ := by
  unfold popProfileContTerm
  have hden : 0 < z₀.1.2 - z₀.1.1 := sub_pos.mpr (hlt1.trans hlt2)
  have hw_cont : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ (z.2 - z.1.1) / (z.1.2 - z.1.1)) z₀ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hden.ne'
  have hq_cont : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ (q j - z.1.1) / (z.1.2 - z.1.1)) z₀ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hden.ne'
  have hp_cont : ContinuousAt
      (fun z : (ℝ × ℝ) × ℝ ↦ max 0 (min ((q j - z.1.1) / (z.1.2 - z.1.1)) 1)) z₀ :=
    continuousAt_const.max (hq_cont.min continuousAt_const)
  have hw0 : 0 < (z₀.2 - z₀.1.1) / (z₀.1.2 - z₀.1.1) := div_pos (sub_pos.mpr hlt1) hden
  have hw1 : 0 < 1 - (z₀.2 - z₀.1.1) / (z₀.1.2 - z₀.1.1) :=
    sub_pos.mpr ((div_lt_one hden).mpr (sub_lt_sub_right hlt2 z₀.1.1))
  have hsqrt_cont : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦
      Real.sqrt (((z.2 - z.1.1) / (z.1.2 - z.1.1)) ^ 3 *
        (1 - (z.2 - z.1.1) / (z.1.2 - z.1.1)) ^ 3 / 3)) z₀ :=
    Real.continuous_sqrt.continuousAt.comp
      (((hw_cont.pow 3).mul ((continuousAt_const.sub hw_cont).pow 3)).div_const 3)
  have hsqrt_ne : Real.sqrt (((z₀.2 - z₀.1.1) / (z₀.1.2 - z₀.1.1)) ^ 3 *
      (1 - (z₀.2 - z₀.1.1) / (z₀.1.2 - z₀.1.1)) ^ 3 / 3) ≠ 0 := by positivity
  exact ((continuous_unitGramFormula.continuousAt.comp (hp_cont.prodMk hw_cont)).div
    hsqrt_cont hsqrt_ne).const_mul (d j)

private def popProfileContAux {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    (z : (ℝ × ℝ) × ℝ) : ℝ :=
  |(z.1.2 - z.1.1) ^ (3 / 2 : ℝ) * ∑ j ∈ V, popProfileContTerm q d j z|

private lemma continuousAt_popProfileContAux {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {z₀ : (ℝ × ℝ) × ℝ} (hlt1 : z₀.1.1 < z₀.2) (hlt2 : z₀.2 < z₀.1.2) :
    ContinuousAt (popProfileContAux q d V) z₀ := by
  unfold popProfileContAux
  have hden : 0 < z₀.1.2 - z₀.1.1 := sub_pos.mpr (hlt1.trans hlt2)
  have hscale : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2 - z.1.1) ^ (3 / 2 : ℝ)) z₀ :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl hden.ne')
  have hsum : ContinuousAt (fun z ↦ ∑ j ∈ V, popProfileContTerm q d j z) z₀ := by
    refine Finset.induction_on V continuousAt_const fun j s hj ih ↦ ?_
    have heq : (fun z ↦ ∑ i ∈ insert j s, popProfileContTerm q d i z) =
        fun z ↦ popProfileContTerm q d j z + ∑ i ∈ s, popProfileContTerm q d i z := by
      ext z; exact Finset.sum_insert hj
    rw [heq]
    exact (continuousAt_popProfileContTerm q d j hlt1 hlt2).add ih
  exact (hscale.mul hsum).abs

private lemma popProfileContAux_eq {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {a b u : ℝ} (hab : a < b) (hu : u ∈ Set.Ioo a b) :
    popProfileContAux q d V ((a, b), u) = |popProfileSubset q d V a b u| := by
  rw [popProfileContAux, popProfileSubset_eq_sum_unit q d V hab hu]
  have hs : (∑ j ∈ V, popProfileContTerm q d j ((a, b), u)) =
      ∑ j ∈ V, d j * (unitGram (max 0 (min ((q j - a) / (b - a)) 1)) ((u - a) / (b - a)) /
        Real.sqrt (((u - a) / (b - a)) ^ 3 * (1 - (u - a) / (b - a)) ^ 3 / 3)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [popProfileContTerm, unitGramFormula, unitGram_def]
  rw [hs]

private lemma exists_delta_popProfileSubset_near {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β c : ℝ} (hαβ : α < β) (hc : c ∈ Set.Ioo α β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {α' β' v : ℝ}, |α' - α| < δ → |β' - β| < δ → |v - c| < δ →
      abs (|popProfileSubset q d V α' β' v| - |popProfileSubset q d V α β c|) < ε := by
  obtain ⟨δ₁, hδ₁, hF_ball⟩ := Metric.continuousAt_iff.mp
    (continuousAt_popProfileContAux q d V (z₀ := ((α, β), c)) hc.1 hc.2) ε hε
  set δ := min δ₁ (min (c - α) (β - c) / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁ (half_pos (lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)))
  refine ⟨δ, hδ_pos, fun {α' β' v} hα' hβ' hv' ↦ ?_⟩
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have h1 : δ ≤ (c - α) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have h2 : δ ≤ (β - c) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hv_mem : v ∈ Set.Ioo α' β' :=
    ⟨by linarith only [(abs_lt.mp hα').2, (abs_lt.mp hv').1, h1],
     by linarith only [(abs_lt.mp hβ').1, (abs_lt.mp hv').2, h2]⟩
  have hdist : dist ((α', β'), v) ((α, β), c) < δ₁ := by
    rw [Prod.dist_eq, Prod.dist_eq]; simp only [Real.dist_eq]
    exact max_lt (max_lt (hα'.trans_le hδ_le1) (hβ'.trans_le hδ_le1)) (hv'.trans_le hδ_le1)
  have hlt := hF_ball hdist
  rwa [Real.dist_eq, popProfileContAux_eq q d V (hv_mem.1.trans hv_mem.2) hv_mem,
    popProfileContAux_eq q d V hαβ hc] at hlt

private lemma sqrt_mul_div_self {x A : ℝ} (hx : 0 < x) :
    Real.sqrt x * (A / x) = A / Real.sqrt x := by
  refine (eq_div_iff (Real.sqrt_pos.mpr hx).ne').mpr ?_
  calc Real.sqrt x * (A / x) * Real.sqrt x
      = A / x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = A := by rw [Real.mul_self_sqrt hx.le, div_mul_cancel₀ A hx.ne']

private lemma quad_rate_bound_of_sqrt {ϰ B x y z : ℝ} (hϰ : 0 < ϰ) (hB : 0 ≤ B) (hz : 0 < z)
    (hq : (1 / 2) * ϰ * Real.sqrt z * (x / z - y) ^ 2 ≤ B / Real.sqrt z) :
    |x - z * y| ≤ Real.sqrt (2 * B / ϰ) * Real.sqrt z := by
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hz_ne : z ≠ 0 := hz.ne'
  have hmul := mul_le_mul_of_nonneg_right hq (mul_nonneg hz.le hsz.le)
  have hlhs : (1 / 2) * ϰ * Real.sqrt z * (x / z - y) ^ 2 * (z * Real.sqrt z) =
      (1 / 2) * ϰ * (x - z * y) ^ 2 := by
    rw [show x / z - y = (x - z * y) / z by field_simp, div_pow]
    calc (1 / 2) * ϰ * Real.sqrt z * ((x - z * y) ^ 2 / z ^ 2) * (z * Real.sqrt z)
        = (1 / 2) * ϰ * ((x - z * y) ^ 2 / z ^ 2 * (z * (Real.sqrt z * Real.sqrt z))) := by ring
      _ = (1 / 2) * ϰ * (x - z * y) ^ 2 := by
            rw [Real.mul_self_sqrt hz.le, ← sq z, div_mul_cancel₀ _ (pow_ne_zero 2 hz_ne)]
  have hrhs : B / Real.sqrt z * (z * Real.sqrt z) = B * z := by
    rw [show B / Real.sqrt z * (z * Real.sqrt z) = B / Real.sqrt z * Real.sqrt z * z by ring,
      div_mul_cancel₀ _ hsz.ne']
  rw [hlhs, hrhs] at hmul
  have hsq : |x - z * y| ^ 2 ≤ (Real.sqrt (2 * B / ϰ) * Real.sqrt z) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hz.le]
    exact ((le_div_iff₀ hϰ).mpr (by linarith : (x - z * y) ^ 2 * ϰ ≤ 2 * B * z)).trans_eq (by ring)
  exact le_of_sq_le_sq hsq (by positivity)

private lemma quarter_div_sq_le {u v y z : ℝ} (hz : 0 < z)
    (h : (1 / 2) * |u - v| ≤ |u - z * y|) :
    (1 / 4) * ((u - v) / z) ^ 2 ≤ (u / z - y) ^ 2 := by
  have hz_ne : z ≠ 0 := hz.ne'
  have hdiv : (1 / 2) * (|u - v| / z) ≤ |u / z - y| := by
    rw [show u / z - y = (u - z * y) / z by field_simp, abs_div, abs_of_pos hz, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hz.le
  have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
  rwa [sq_abs (u / z - y), mul_pow, div_pow |u - v| z, sq_abs (u - v), ← div_pow,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hsq

private lemma interior_quad_dom {ϰ A z C_r u v : ℝ} (hϰ : 0 < ϰ) (hA : 0 ≤ A) (hz : 0 < z)
    (hCr_nn : 0 ≤ C_r) (hCr_sq : 32 * A / ϰ ≤ C_r ^ 2)
    (hdist : C_r * Real.sqrt z ≤ |u - v|) :
    A / Real.sqrt z ≤ (ϰ / 16) * Real.sqrt z * ((u - v) / z) ^ 2 := by
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hsq_b : (C_r * Real.sqrt z / z) ^ 2 ≤ ((u - v) / z) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hdist hz.le) 2
    rwa [div_pow, div_pow, sq_abs (u - v), ← div_pow, ← div_pow] at h2
  have hrew : (ϰ / 16) * Real.sqrt z * (C_r * Real.sqrt z / z) ^ 2 =
      ((ϰ / 16) * C_r ^ 2) / Real.sqrt z := by
    have hq : C_r * Real.sqrt z / z = C_r / Real.sqrt z := by
      rw [mul_comm C_r, mul_div_assoc, sqrt_mul_div_self hz]
    rw [hq, div_pow, Real.sq_sqrt hz.le]
    refine (eq_div_iff hsz.ne').mpr ?_
    calc (ϰ / 16) * Real.sqrt z * (C_r ^ 2 / z) * Real.sqrt z
        = (ϰ / 16) * C_r ^ 2 / z * (Real.sqrt z * Real.sqrt z) := by ring
      _ = (ϰ / 16) * C_r ^ 2 := by rw [Real.mul_self_sqrt hz.le, div_mul_cancel₀ _ hz.ne']
  have hnum_le : A ≤ (ϰ / 16) * C_r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hCr_sq (by positivity : 0 ≤ ϰ / 16)
    have h2 : (ϰ / 16) * (32 * A / ϰ) = 2 * A := by
      rw [show (ϰ / 16) * (32 * A / ϰ) = 2 * A / ϰ * ϰ by ring, div_mul_cancel₀ _ hϰ.ne']
    linarith
  exact (div_le_div_of_nonneg_right hnum_le hsz.le).trans
    (hrew.symm ▸ mul_le_mul_of_nonneg_left hsq_b (by positivity))

private lemma subsetDiscreteProfile_triangular_eq {N : ℕ} (q d : Fin N → ℝ)
    (V : Finset (Fin N)) (n s e b : ℕ) :
    subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) V s e b =
      ∑ j ∈ V, (d j / (n : ℝ)) *
        ∑ t ∈ windowSet s e, hinge (Nat.floor (q j * (n : ℝ))) t * (-contrastVec s e b t) := by
  rw [subsetDiscreteProfile_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [triangularKink_def]

end Helpers

section SampleWindowTransfer

/-- Transfers non-degenerate continuum population profile maximization, boundary margin,
amplitude bounds, and quadratic deficit at a fixed rescaled window $(\alpha, \beta)$ with
$\beta - \alpha \ge \kappa$ and $V(\alpha, \beta) \ne \emptyset$ to the noiseless discrete subset
profile $D_V$ on any sample window $(s, e]$ tracking $(\alpha, \beta)$ at scale $C_\star$. -/
theorem transfer_to_sample_window {N : ℕ} (q d : Fin N → ℝ)
    {α β κ dUnder dBar Λmin Λmax ϱ₀ ϰ ς₀ C_L : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hκ : 0 < κ) (hκ_len : κ ≤ β - α)
    (hdU_pos : 0 < dUnder) (hdU : ∀ j, dUnder ≤ |d j|) (hdB : ∀ j, |d j| ≤ dBar)
    (hVne : (popLiveKinks q α β).Nonempty)
    (hInt : ∀ j ∈ popLiveKinks q α β, α + κ ≤ q j ∧ q j ≤ β - κ)
    (hExt : ∀ j ∉ popLiveKinks q α β, q j = α ∨ q j = β ∨ q j + κ ≤ α ∨ β + κ ≤ q j)
    (hΛmin : 0 < Λmin) (hΛmax : Λmin ≤ Λmax) (hϱ₀ : 0 < ϱ₀) (hϱ₀_half : ϱ₀ ≤ 1 / 2)
    (hϰ : 0 < ϰ) (hς₀ : 0 < ς₀) (hCL : 0 < C_L)
    {c : ℝ} (hc : c ∈ Set.Ioo α β)
    (hc_amp_lo : Λmin ≤ |popProfileSubset q d (popLiveKinks q α β) α β c|)
    (hc_amp_hi : |popProfileSubset q d (popLiveKinks q α β) α β c| ≤ Λmax)
    (hc_margin : ϱ₀ * (β - α) ≤ min (c - α) (β - c))
    (hconseq : ∀ α' β' : ℝ, |α' - α| + |β' - β| < ς₀ →
      α' < β' ∧ (∀ j ∈ popLiveKinks q α β, α' < q j ∧ q j < β') ∧
      ∃ c' ∈ Set.Ioo α' β',
        (∀ v ∈ Set.Ioo α' β',
          |popProfileSubset q d (popLiveKinks q α β) α' β' v| ≤
            |popProfileSubset q d (popLiveKinks q α β) α' β' c'|) ∧
        (∀ v ∈ Set.Ioo α' β',
          |popProfileSubset q d (popLiveKinks q α β) α' β' v| =
            |popProfileSubset q d (popLiveKinks q α β) α' β' c'| → v = c') ∧
        |c' - c| ≤ C_L * (|α' - α| + |β' - β|) ∧
        (1 / 2) * |popProfileSubset q d (popLiveKinks q α β) α β c| ≤
          |popProfileSubset q d (popLiveKinks q α β) α' β' c'| ∧
        (∀ v ∈ Set.Ioo α' β',
          (1 / 2) * ϰ * (v - c') ^ 2 ≤
            |popProfileSubset q d (popLiveKinks q α β) α' β' c'| -
              |popProfileSubset q d (popLiveKinks q α β) α' β' v|) ∧
        (1 / 2) * (min (c - α) (β - c) / (β - α)) * (β' - α') ≤
          min (c' - α') (β' - c')) :
    ∃ C_r ≥ 0, ∃ C'_0 ≥ 0, ∃ C'_L ≥ 0,
      ∀ (Cstar : ℝ), 0 ≤ Cstar → ∀ (σ : NNReal), 0 < (σ : ℝ) →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e →
          s < e ∧ (plCandidateSet s e).Nonempty ∧
          ∃ bStar ∈ plCandidateSet s e,
            |(bStar : ℝ) - (n : ℝ) * c| ≤ (C'_0 + C'_L * Cstar) * rBar n ∧
            (ϱ₀ * κ / 4) * (n : ℝ) ≤ ((min (bStar - s) (e - bStar) : ℕ) : ℝ) ∧
            (Λmin / 4) * Real.sqrt (n : ℝ) ≤
              |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
                (popLiveKinks q α β) s e bStar| ∧
            (7 / 8) * |popProfileSubset q d (popLiveKinks q α β) α β c| *
                Real.sqrt (n : ℝ) ≤
              |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
                (popLiveKinks q α β) s e bStar| ∧
            (∀ b ∈ plCandidateSet s e, C_r * Real.sqrt (n : ℝ) ≤ |(b : ℝ) - (bStar : ℝ)| →
              (ϰ / (32 * Λmax)) *
                  |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
                    (popLiveKinks q α β) s e bStar| *
                  (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
                |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
                  (popLiveKinks q α β) s e bStar| -
                |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
                  (popLiveKinks q α β) s e b|) ∧
            exteriorSignalStrength d (popLiveKinks q α β) n s e (triangularKink q n) ≤
              (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  set V := popLiveKinks q α β
  obtain ⟨j₀, hj₀⟩ := hVne
  have hdBar_pos : 0 < dBar := lt_of_lt_of_le (lt_of_lt_of_le hdU_pos (hdU j₀)) (hdB j₀)
  have hΛmax_pos : 0 < Λmax := lt_of_lt_of_le hΛmin hΛmax
  have hlen_pos : 0 < β - α := sub_pos.mpr hαβ
  have hlen_le1 : β - α ≤ 1 := by linarith [hα0, hβ1]
  set γ : ℝ := min (κ / (β - α)) (1 / 2)
  have hγ0 : 0 < γ := lt_min (div_pos hκ hlen_pos) (by norm_num)
  have hγ1 : γ ≤ 1 / 2 := min_le_right _ _
  have hV_margin : ∀ j ∈ V, α + γ * (β - α) ≤ q j ∧ q j ≤ β - γ * (β - α) := fun j hj ↦ by
    have hγlen : γ * (β - α) ≤ κ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hlen_pos.le).trans_eq
        (div_mul_cancel₀ κ hlen_pos.ne')
    exact ⟨by linarith [(hInt j hj).1], by linarith [(hInt j hj).2]⟩
  obtain ⟨C_disc, hCdisc_pos, hdisc_all⟩ :=
    discreteProfile_sub_continuum_bound q d hαβ hγ0 hγ1 V hV_margin
  set η₀ : ℝ := 3 * ϱ₀ * (β - α) / 16
  have hη₀_pos : 0 < η₀ := by positivity
  set C_int : ℝ := 2 * C_disc * η₀ ^ (-1 / 2 : ℝ)
  have hCint_pos : 0 < C_int := by positivity
  set C_lip : ℝ := 4 * (∑ j ∈ V, |d j|) * (14 / (ϱ₀ / 4) ^ 9) * (4 / (3 * (β - α))) + 1
  have hClip_pos : 0 < C_lip := by
    have : 0 ≤ ∑ j ∈ V, |d j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; positivity
  set C_b : ℝ := Real.sqrt (2 * (C_lip + 2 * C_int) / ϰ)
  have hCb_nn : 0 ≤ C_b := Real.sqrt_nonneg _
  set C_r : ℝ := max (2 * C_b) (Real.sqrt (32 * (C_lip + 2 * C_int) / ϰ))
  refine ⟨C_r, le_max_of_le_left (by positivity), C_b, hCb_nn, 2 * C_L, by positivity,
    fun Cstar hC σ hσ ↦ ?_⟩
  set D_c : ℝ := |popProfileSubset q d V α β c|
  have hDc_pos : 0 < D_c := lt_of_lt_of_le hΛmin hc_amp_lo
  obtain ⟨δ_amp, hδ_amp, hamp_near⟩ :=
    exists_delta_popProfileSubset_near q d V hαβ hc (ε := (1 / 16) * D_c) (by positivity)
  obtain ⟨n_trk, hn_trk⟩ := tracking_separates_kinks q d hαβ hκ hdU hdB hC hα0 hβ1 hInt hExt
  obtain ⟨n_disc, hn_disc⟩ := hdisc_all Cstar
  set δ_end : ℝ := min (ς₀ / 2) (min ((β - α) / 8) (min (δ_amp / 2) (δ_amp / (2 * (C_L + 1)))))
  have hδ_end_pos : 0 < δ_end :=
    lt_min (half_pos hς₀) (lt_min (by positivity) (lt_min (half_pos hδ_amp) (by positivity)))
  obtain ⟨n_end, hn_end⟩ := exists_nat_rBar_le_mul' (2 * Cstar) 0 δ_end hδ_end_pos
  obtain ⟨n_int_gap, hn_int_gap⟩ := exists_nat_rBar_le_mul' 0 3 (3 * ϱ₀ * (β - α) / 16) hη₀_pos
  set δ₀ : ℝ := (1 / 2) * ϰ * ((3 / 16) * ϱ₀ * (β - α)) ^ 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨n_sq1, hn_sq1⟩ := exists_nat_sqrt_ge (max ((2 * C_disc + C_lip + C_int + 1) / (δ₀ / 2))
    (max ((16 * (C_lip + C_int)) / Λmin) ((16 * C_int) / Λmax)))
  obtain ⟨n_sq2, hn_sq2⟩ := exists_nat_sqrt_ge (8 * C_b / (ϱ₀ * κ))
  set K_ext : ℝ := (N : ℝ) * signalStrengthUpperConst * dBar * (Cstar + 1) ^ (3 / 2 : ℝ)
  obtain ⟨n_ext, hn_ext⟩ := exists_nat_small_regime_lt' K_ext (σ : ℝ) hσ
  refine ⟨max (max n_trk n_disc) (max (max n_end n_int_gap) (max (max n_sq1 n_sq2) n_ext)),
    fun n hn s e htr ↦ ?_⟩
  have hmax_l := (le_max_left _ _).trans hn; have hmax_r := (le_max_right _ _).trans hn
  have hn_ge_trk : n_trk ≤ n := (le_max_left _ _).trans hmax_l
  have hn_ge_disc : n_disc ≤ n := (le_max_right _ _).trans hmax_l
  have hn_ge_end : n_end ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hmax_r
  have hn_ge_gap : n_int_gap ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hmax_r
  have hn_ge_sq1 : n_sq1 ≤ n :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hmax_r
  have hn_ge_sq2 : n_sq2 ≤ n :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hmax_r
  have hn_ge_ext : n_ext ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax_r
  obtain ⟨hn4, hend_step⟩ := hn_end n hn_ge_end
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨hse, hm4, hInt_trk, _, hext_trk⟩ := hn_trk n hn_ge_trk s e htr
  have hcand_ne : (plCandidateSet s e).Nonempty := ⟨triangularKink q n j₀, (hInt_trk j₀ hj₀).1⟩
  refine ⟨hse, hcand_ne, ?_⟩
  set α_n : ℝ := (s : ℝ) / (n : ℝ); set β_n : ℝ := (e : ℝ) / (n : ℝ); set m : ℕ := e - s
  have hm_cast : (m : ℝ) = (e : ℝ) - (s : ℝ) := Nat.cast_sub hse.le
  have htr_unfold := (TracksWindow_def n Cstar α β s e).mp htr
  have hαn_err : |α_n - α| ≤ Cstar * rBar n / (n : ℝ) := by
    rw [show α_n - α = ((s : ℝ) - (n : ℝ) * α) / (n : ℝ) by dsimp [α_n]; field_simp,
      abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right htr_unfold.1 hn_pos.le
  have hβn_err : |β_n - β| ≤ Cstar * rBar n / (n : ℝ) := by
    rw [show β_n - β = ((e : ℝ) - (n : ℝ) * β) / (n : ℝ) by dsimp [β_n]; field_simp,
      abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right htr_unfold.2.1 hn_pos.le
  have hend_sum_le : |α_n - α| + |β_n - β| ≤ δ_end := by
    have h2 : 2 * Cstar * rBar n / (n : ℝ) ≤ δ_end := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith [hαn_err, hβn_err, show Cstar * rBar n / (n : ℝ) + Cstar * rBar n / (n : ℝ) =
      2 * Cstar * rBar n / (n : ℝ) by ring]
  have hend_lt_ς₀ : |α_n - α| + |β_n - β| < ς₀ :=
    lt_of_le_of_lt (hend_sum_le.trans (min_le_left _ _)) (half_lt_self hς₀)
  have hend_le_len : |α_n - α| + |β_n - β| ≤ (β - α) / 8 :=
    hend_sum_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_div_eq : (m : ℝ) / (n : ℝ) = β_n - α_n := by dsimp [α_n, β_n]; rw [hm_cast]; field_simp
  have hlen_n_bounds : (3 / 4) * (β - α) ≤ β_n - α_n ∧ β_n - α_n ≤ 2 := by
    have hα_b := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hend_le_len)
    have hβ_b := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hend_le_len)
    exact ⟨by linarith, by linarith [hlen_le1]⟩
  have hm_lo : (3 / 4) * (β - α) * (n : ℝ) ≤ (m : ℝ) := by
    linarith [(le_div_iff₀ hn_pos).mp (hm_div_eq ▸ hlen_n_bounds.1)]
  have hm_div_le2 : (m : ℝ) / (n : ℝ) ≤ 2 := hm_div_eq ▸ hlen_n_bounds.2
  obtain ⟨hαβ_n, _, c_n, hc_n_mem, hc_n_max, _, hc_n_lip, _, hc_n_quad, hc_n_margin⟩ :=
    hconseq α_n β_n hend_lt_ς₀
  have hc_n_edge : (ϱ₀ / 2) * (β_n - α_n) ≤ min (c_n - α_n) (β_n - c_n) := by
    have hrat : ϱ₀ ≤ min (c - α) (β - c) / (β - α) := (le_div_iff₀ hlen_pos).mpr hc_margin
    have h1 := mul_le_mul_of_nonneg_right (show (1 / 2) * ϱ₀ ≤
      (1 / 2) * (min (c - α) (β - c) / (β - α)) by linarith) (sub_pos.mpr hαβ_n).le
    linarith [hc_n_margin]
  have hc_n_near : abs (|popProfileSubset q d V α_n β_n c_n| - D_c) < (1 / 16) * D_c := by
    have hmid := hend_sum_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hδ1 : |α_n - α| < δ_amp := lt_of_le_of_lt
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hmid.trans (min_le_left _ _)))
      (half_lt_self hδ_amp)
    have hδ2 : |β_n - β| < δ_amp := lt_of_le_of_lt
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hmid.trans (min_le_left _ _)))
      (half_lt_self hδ_amp)
    have hδ3 : |c_n - c| < δ_amp := by
      have hlt_half : C_L * (δ_amp / (2 * (C_L + 1))) < δ_amp := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (C_L + 1))]
        linarith only [hδ_amp, mul_pos hδ_amp hCL]
      exact lt_of_le_of_lt hc_n_lip
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hmid.trans (min_le_right _ _)) hCL.le) hlt_half)
    exact hamp_near hδ1 hδ2 hδ3
  have hc_n_amp_lo : (15 / 16) * D_c ≤ |popProfileSubset q d V α_n β_n c_n| := by
    linarith only [(abs_lt.mp hc_n_near).1]
  have hc_n_amp_hi : |popProfileSubset q d V α_n β_n c_n| ≤ (17 / 16) * Λmax := by
    linarith only [(abs_lt.mp hc_n_near).2, hc_amp_hi]
  let D_disc : ℕ → ℝ := subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) V s e
  have hdisc_raw : ∀ b ∈ plCandidateSet s e,
      |D_disc b - Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| ≤
        C_disc * ((m : ℝ) / (n : ℝ)) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := fun b hb ↦ by
    dsimp [D_disc, α_n, β_n, m]; rw [subsetDiscreteProfile_triangular_eq]
    have hs_r := htr_unfold.1; have he_r := htr_unfold.2.1; rw [rBar_def] at hs_r he_r
    exact hn_disc n hn_ge_disc s e b hm4 hs_r he_r hb
  have hdisc_unif : ∀ b ∈ plCandidateSet s e,
      |D_disc b - Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| ≤
        2 * C_disc := fun b hb ↦ by
    have hx2 : (1 : ℝ) ≤ (edgeDist s e b : ℝ) := by
      have h2 := two_le_edgeDist_of_mem hb; exact_mod_cast (by omega : 1 ≤ edgeDist s e b)
    have hpow : (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hx2 (by norm_num)).trans_eq (Real.rpow_zero _)
    calc _ ≤ C_disc * ((m : ℝ) / (n : ℝ)) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := hdisc_raw b hb
      _ ≤ C_disc * 2 * 1 := by gcongr
      _ = 2 * C_disc := by ring
  have hdisc_int : ∀ b ∈ plCandidateSet s e, (ϱ₀ / 4) * (m : ℝ) ≤ (edgeDist s e b : ℝ) →
      |D_disc b - Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| ≤
        C_int / Real.sqrt (n : ℝ) := by
    intro b hb hint
    have hx_lo : η₀ * (n : ℝ) ≤ (edgeDist s e b : ℝ) := by
      calc η₀ * (n : ℝ) = (ϱ₀ / 4) * ((3 / 4) * (β - α) * (n : ℝ)) := by dsimp [η₀]; ring
        _ ≤ (ϱ₀ / 4) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_lo (by positivity)
        _ ≤ (edgeDist s e b : ℝ) := hint
    have hpow : (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) ≤ η₀ ^ (-1 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
      have h1 : (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) ≤ (η₀ * (n : ℝ)) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
          Real.rpow_neg (by positivity : 0 ≤ η₀ * (n : ℝ))]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hx_lo (by norm_num))
      have h2 : (η₀ * (n : ℝ)) ^ (-1 / 2 : ℝ) = η₀ ^ (-1 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
        rw [Real.mul_rpow hη₀_pos.le hn_pos.le,
          show (n : ℝ) ^ (-1 / 2 : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ by
            rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hn_pos.le],
          ← Real.sqrt_eq_rpow]; ring
      exact h1.trans_eq h2
    calc _ ≤ C_disc * ((m : ℝ) / (n : ℝ)) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := hdisc_raw b hb
      _ ≤ C_disc * 2 * (η₀ ^ (-1 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by gcongr
      _ = C_int / Real.sqrt (n : ℝ) := by dsimp [C_int]; ring
  have hcn_n_pos : 0 ≤ c_n * (n : ℝ) :=
    mul_nonneg ((by dsimp [α_n]; positivity : 0 ≤ α_n).trans hc_n_mem.1.le) hn_pos.le
  set b_n : ℕ := Nat.floor (c_n * (n : ℝ))
  have hbn_le : (b_n : ℝ) ≤ c_n * (n : ℝ) := Nat.floor_le hcn_n_pos
  have hbn_gt : c_n * (n : ℝ) - 1 < (b_n : ℝ) := Nat.sub_one_lt_floor (c_n * (n : ℝ))
  have hcn_s : (ϱ₀ / 2) * (m : ℝ) ≤ c_n * (n : ℝ) - (s : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (hc_n_edge.trans (min_le_left _ _)) hn_pos.le
    rw [show (c_n - α_n) * (n : ℝ) = c_n * (n : ℝ) - (s : ℝ) by dsimp [α_n]; field_simp,
      show (ϱ₀ / 2) * (β_n - α_n) * (n : ℝ) = (ϱ₀ / 2) * (m : ℝ) by
        rw [← hm_div_eq]; field_simp] at h2
    exact h2
  have hcn_e : (ϱ₀ / 2) * (m : ℝ) ≤ (e : ℝ) - c_n * (n : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (hc_n_edge.trans (min_le_right _ _)) hn_pos.le
    rw [show (β_n - c_n) * (n : ℝ) = (e : ℝ) - c_n * (n : ℝ) by dsimp [β_n]; field_simp,
      show (ϱ₀ / 2) * (β_n - α_n) * (n : ℝ) = (ϱ₀ / 2) * (m : ℝ) by
        rw [← hm_div_eq]; field_simp] at h2
    exact h2
  have hgap3 : (3 : ℝ) ≤ (ϱ₀ / 4) * (m : ℝ) := by
    have h1 : 0 * rBar n + 3 ≤ η₀ * (n : ℝ) := (hn_int_gap n hn_ge_gap).2
    have h2 : η₀ * (n : ℝ) ≤ (ϱ₀ / 4) * (m : ℝ) :=
      (show η₀ * (n : ℝ) = (ϱ₀ / 4) * ((3 / 4) * (β - α) * (n : ℝ)) by dsimp [η₀]; ring) ▸
        mul_le_mul_of_nonneg_left hm_lo (by positivity)
    linarith only [h1, h2]
  have hbn_cand : b_n ∈ plCandidateSet s e := by
    rw [mem_plCandidateSet]
    exact ⟨by exact_mod_cast (by push_cast; linarith only [hcn_s, hgap3, hbn_gt] :
        ((s + 2 : ℕ) : ℝ) ≤ (b_n : ℝ)),
      by exact_mod_cast (by push_cast; linarith only [hcn_e, hgap3, hbn_le] :
        ((b_n + 1 : ℕ) : ℝ) ≤ (e : ℝ))⟩
  have hbn_int : (ϱ₀ / 4) * (m : ℝ) ≤ (edgeDist s e b_n : ℝ) := by
    rw [edgeDist_of_mem hbn_cand, Nat.cast_min]
    have hbn_m := mem_plCandidateSet.mp hbn_cand
    refine le_min (by rw [Nat.cast_sub (by omega : s ≤ b_n)]; linarith only [hcn_s, hgap3, hbn_gt])
      ?_
    rw [Nat.cast_sub (by omega : b_n ≤ e + 1)]; push_cast
    linarith only [hcn_e, hgap3, hbn_le]
  have hbn_lip : abs (|popProfileSubset q d V α_n β_n c_n| -
      |popProfileSubset q d V α_n β_n ((b_n : ℝ) / (n : ℝ))|) ≤ C_lip / (n : ℝ) := by
    have hbn_lo : α_n + (ϱ₀ / 4) * (β_n - α_n) ≤ (b_n : ℝ) / (n : ℝ) := by
      rw [show α_n + (ϱ₀ / 4) * (β_n - α_n) = ((s : ℝ) + (ϱ₀ / 4) * (m : ℝ)) / (n : ℝ) by
        rw [← hm_div_eq]; dsimp [α_n]; field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [hcn_s, hgap3, hbn_gt]) hn_pos.le
    have hbn_hi : (b_n : ℝ) / (n : ℝ) ≤ β_n - (ϱ₀ / 4) * (β_n - α_n) := by
      rw [show β_n - (ϱ₀ / 4) * (β_n - α_n) = ((e : ℝ) - (ϱ₀ / 4) * (m : ℝ)) / (n : ℝ) by
        rw [← hm_div_eq]; dsimp [β_n]; field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [hcn_e, hgap3, hbn_le]) hn_pos.le
    have hhalf_step : (ϱ₀ / 4) * (β_n - α_n) ≤ (ϱ₀ / 2) * (β_n - α_n) :=
      mul_le_mul_of_nonneg_right (by linarith only [hϱ₀]) (sub_pos.mpr hαβ_n).le
    have hcn_lo : α_n + (ϱ₀ / 4) * (β_n - α_n) ≤ c_n := by
      have h1 := hc_n_edge.trans (min_le_left _ _); linarith only [h1, hhalf_step]
    have hcn_hi : c_n ≤ β_n - (ϱ₀ / 4) * (β_n - α_n) := by
      have h1 := hc_n_edge.trans (min_le_right _ _); linarith only [h1, hhalf_step]
    have hlip := popProfileSubset_lip_interior q d V hαβ_n hlen_n_bounds.2 (by positivity)
      (by linarith only [hϱ₀_half]) hcn_lo hcn_hi hbn_lo hbn_hi
    have hdist_bn : |c_n - (b_n : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
      rw [show c_n - (b_n : ℝ) / (n : ℝ) = (c_n * (n : ℝ) - (b_n : ℝ)) / (n : ℝ) by field_simp,
        abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith only [hbn_le], by linarith only [hbn_gt]⟩) hn_pos.le
    have hquot : |c_n - (b_n : ℝ) / (n : ℝ)| / (β_n - α_n) ≤
        (4 / (3 * (β - α))) * (1 / (n : ℝ)) := by
      refine (div_le_div₀ (by positivity) hdist_bn (by positivity) hlen_n_bounds.1).trans_eq ?_
      have hba_ne : β - α ≠ 0 := hlen_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    have hsum_nn : 0 ≤ 4 * (∑ j ∈ V, |d j|) * (14 / (ϱ₀ / 4) ^ 9) := by
      have : 0 ≤ ∑ j ∈ V, |d j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; positivity
    calc _ ≤ |popProfileSubset q d V α_n β_n c_n -
            popProfileSubset q d V α_n β_n ((b_n : ℝ) / (n : ℝ))| := abs_abs_sub_abs_le _ _
      _ ≤ 4 * (∑ j ∈ V, |d j|) * (14 / (ϱ₀ / 4) ^ 9) * ((4 / (3 * (β - α))) * (1 / (n : ℝ))) :=
          hlip.trans (mul_le_mul_of_nonneg_left hquot hsum_nn)
      _ ≤ C_lip / (n : ℝ) := by
          dsimp [C_lip]
          have hpos_inv : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          have hr : 4 * (∑ j ∈ V, |d j|) * (14 / (ϱ₀ / 4) ^ 9) *
              ((4 / (3 * (β - α))) * (1 / (n : ℝ))) + 1 / (n : ℝ) =
            (4 * (∑ j ∈ V, |d j|) * (14 / (ϱ₀ / 4) ^ 9) * (4 / (3 * (β - α))) + 1) / (n : ℝ) := by
            ring
          linarith only [hpos_inv, hr]
  set bStar : ℕ := leftmostArgmax (plCandidateSet s e) hcand_ne (fun b ↦ |D_disc b|)
  have hbStar_mem : bStar ∈ plCandidateSet s e :=
    leftmostArgmax_mem (plCandidateSet s e) hcand_ne (fun b ↦ |D_disc b|)
  have hbStar_max : ∀ b ∈ plCandidateSet s e, |D_disc b| ≤ |D_disc bStar| :=
    le_leftmostArgmax (plCandidateSet s e) hcand_ne (fun b ↦ |D_disc b|)
  have hbn_disc_lb : Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
      (C_lip + C_int) / Real.sqrt (n : ℝ) ≤ |D_disc bStar| := by
    have htri := abs_sub_abs_le_abs_sub
      (Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((b_n : ℝ) / (n : ℝ))) (D_disc b_n)
    rw [abs_sub_comm, abs_mul, abs_of_pos hsn_pos] at htri
    have htri' := htri.trans (hdisc_int b_n hbn_cand hbn_int)
    have hlip_sn : Real.sqrt (n : ℝ) * (|popProfileSubset q d V α_n β_n c_n| -
        |popProfileSubset q d V α_n β_n ((b_n : ℝ) / (n : ℝ))|) ≤ C_lip / Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbn_lip) hsn_pos.le).trans_eq
        (sqrt_mul_div_self hn_pos)
    have hmax_bn := hbStar_max b_n hbn_cand
    have hadd_eq : C_lip / Real.sqrt (n : ℝ) + C_int / Real.sqrt (n : ℝ) =
        (C_lip + C_int) / Real.sqrt (n : ℝ) := by ring
    have hsub_mul : Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
        Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((b_n : ℝ) / (n : ℝ))| =
      Real.sqrt (n : ℝ) * (|popProfileSubset q d V α_n β_n c_n| -
        |popProfileSubset q d V α_n β_n ((b_n : ℝ) / (n : ℝ))|) := by ring
    linarith only [htri', hlip_sn, hmax_bn, hadd_eq, hsub_mul]
  have hsq1_val := (hn_sq1 n hn_ge_sq1).2
  have hδ₀_sn : 2 * C_disc + C_lip + C_int + 1 ≤ (δ₀ / 2) * Real.sqrt (n : ℝ) :=
    ((div_le_iff₀ (half_pos hδ₀_pos)).mp ((le_max_left _ _).trans hsq1_val)).trans_eq
      (mul_comm _ _)
  have hnonint_def : ∀ b ∈ plCandidateSet s e, (edgeDist s e b : ℝ) < (ϱ₀ / 4) * (m : ℝ) →
      δ₀ ≤ |popProfileSubset q d V α_n β_n c_n| -
        |popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| := by
    intro b hb hlt_edge
    obtain ⟨hsb, hbe⟩ := mem_plCandidateSet.mp hb
    have hbv_mem : (b : ℝ) / (n : ℝ) ∈ Set.Ioo α_n β_n :=
      ⟨div_lt_div_of_pos_right (by exact_mod_cast (by omega : s < b)) hn_pos,
       div_lt_div_of_pos_right (by exact_mod_cast (by omega : b < e)) hn_pos⟩
    rw [edgeDist_of_mem hb] at hlt_edge
    have hmin_lt : min ((b : ℝ) - (s : ℝ)) ((e : ℝ) - (b : ℝ)) < (ϱ₀ / 4) * (m : ℝ) := by
      have hcast : ((min (b - s) (e - b) : ℕ) : ℝ) < (ϱ₀ / 4) * (m : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast (min_le_min le_rfl (by omega : e - b ≤ e + 1 - b)))
          hlt_edge
      rwa [Nat.cast_min, Nat.cast_sub (by omega : s ≤ b), Nat.cast_sub (by omega : b ≤ e)] at hcast
    have h1 : (ϱ₀ / 4) * (β_n - α_n) ≤ |(b : ℝ) / (n : ℝ) - c_n| := by
      rcases min_lt_iff.mp hmin_lt with hL | hR
      · have hdiv : (b : ℝ) / (n : ℝ) - α_n < (ϱ₀ / 4) * (β_n - α_n) := by
          rw [show (b : ℝ) / (n : ℝ) - α_n = ((b : ℝ) - (s : ℝ)) / (n : ℝ) by
            dsimp [α_n]; field_simp, show (ϱ₀ / 4) * (β_n - α_n) = ((ϱ₀ / 4) * (m : ℝ)) / (n : ℝ)
            by rw [← hm_div_eq]; ring]
          exact div_lt_div_of_pos_right hL hn_pos
        have hc_l := hc_n_edge.trans (min_le_left _ _)
        exact (by linarith only [hdiv, hc_l] :
          (ϱ₀ / 4) * (β_n - α_n) ≤ c_n - (b : ℝ) / (n : ℝ)).trans
          ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      · have hdiv : β_n - (b : ℝ) / (n : ℝ) < (ϱ₀ / 4) * (β_n - α_n) := by
          rw [show β_n - (b : ℝ) / (n : ℝ) = ((e : ℝ) - (b : ℝ)) / (n : ℝ) by
            dsimp [β_n]; field_simp, show (ϱ₀ / 4) * (β_n - α_n) = ((ϱ₀ / 4) * (m : ℝ)) / (n : ℝ)
            by rw [← hm_div_eq]; ring]
          exact div_lt_div_of_pos_right hR hn_pos
        have hc_r := hc_n_edge.trans (min_le_right _ _)
        exact (by linarith only [hdiv, hc_r] :
          (ϱ₀ / 4) * (β_n - α_n) ≤ (b : ℝ) / (n : ℝ) - c_n).trans (le_abs_self _)
    have hsep : (3 / 16) * ϱ₀ * (β - α) ≤ |(b : ℝ) / (n : ℝ) - c_n| :=
      ((show (3 / 16) * ϱ₀ * (β - α) = (ϱ₀ / 4) * ((3 / 4) * (β - α)) by ring) ▸
        mul_le_mul_of_nonneg_left hlen_n_bounds.1 (by positivity)).trans h1
    have hsq : ((3 / 16) * ϱ₀ * (β - α)) ^ 2 ≤ ((b : ℝ) / (n : ℝ) - c_n) ^ 2 :=
      (sq_abs ((b : ℝ) / (n : ℝ) - c_n)) ▸ pow_le_pow_left₀ (by positivity) hsep 2
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
      (hc_n_quad ((b : ℝ) / (n : ℝ)) hbv_mem)
  have hbStar_int : (ϱ₀ / 4) * (m : ℝ) ≤ (edgeDist s e bStar : ℝ) := by
    by_contra hlt; push Not at hlt
    have hdef := hnonint_def bStar hbStar_mem hlt
    have h1 := abs_sub_abs_le_abs_sub (D_disc bStar)
      (Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ)))
    rw [abs_mul, abs_of_pos hsn_pos] at h1
    have hu := h1.trans (hdisc_unif bStar hbStar_mem)
    have hm := mul_le_mul_of_nonneg_left hdef hsn_pos.le
    have hr : Real.sqrt (n : ℝ) * (|popProfileSubset q d V α_n β_n c_n| -
        |popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ))|) =
      Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
        Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ))| := by ring
    have hdiv_s := div_le_self (by positivity : 0 ≤ C_lip + C_int) hsn_ge1
    have hp := mul_pos (half_pos hδ₀_pos) hsn_pos
    have hr2 : Real.sqrt (n : ℝ) * δ₀ = 2 * ((δ₀ / 2) * Real.sqrt (n : ℝ)) := by ring
    linarith only [hbn_disc_lb, hu, hm, hr, hdiv_s, hδ₀_sn, hp, hr2]
  have hbStar_mem' := mem_plCandidateSet.mp hbStar_mem
  have hbStar_v : (bStar : ℝ) / (n : ℝ) ∈ Set.Ioo α_n β_n :=
    ⟨div_lt_div_of_pos_right (by exact_mod_cast (by omega : s < bStar)) hn_pos,
     div_lt_div_of_pos_right (by exact_mod_cast (by omega : bStar < e)) hn_pos⟩
  have hbStar_disc_ub : |D_disc bStar| ≤
      Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ))| +
        C_int / Real.sqrt (n : ℝ) := by
    have h1 := abs_sub_abs_le_abs_sub (D_disc bStar)
      (Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ)))
    rw [abs_mul, abs_of_pos hsn_pos] at h1
    have hi := h1.trans (hdisc_int bStar hbStar_mem hbStar_int); linarith only [hi]
  have hbStar_close_cn : |(bStar : ℝ) - (n : ℝ) * c_n| ≤ C_b * Real.sqrt (n : ℝ) := by
    have hmul_q : (1 / 2) * ϰ * Real.sqrt (n : ℝ) * ((bStar : ℝ) / (n : ℝ) - c_n) ^ 2 ≤
        (C_lip + 2 * C_int) / Real.sqrt (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (hc_n_quad ((bStar : ℝ) / (n : ℝ)) hbStar_v) hsn_pos.le
      have hr1 : Real.sqrt (n : ℝ) * ((1 / 2) * ϰ * ((bStar : ℝ) / (n : ℝ) - c_n) ^ 2) =
          (1 / 2) * ϰ * Real.sqrt (n : ℝ) * ((bStar : ℝ) / (n : ℝ) - c_n) ^ 2 := by ring
      have hr2 : Real.sqrt (n : ℝ) * (|popProfileSubset q d V α_n β_n c_n| -
          |popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ))|) =
        Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
          Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((bStar : ℝ) / (n : ℝ))| := by ring
      have hr3 : (C_lip + C_int) / Real.sqrt (n : ℝ) + C_int / Real.sqrt (n : ℝ) =
          (C_lip + 2 * C_int) / Real.sqrt (n : ℝ) := by ring
      linarith only [h1, hr1, hr2, hr3, hbn_disc_lb, hbStar_disc_ub]
    exact quad_rate_bound_of_sqrt hϰ (by positivity) hn_pos hmul_q
  have hamp_78 : (7 / 8) * D_c * Real.sqrt (n : ℝ) ≤ |D_disc bStar| := by
    have h1 := (div_le_iff₀ hΛmin).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hsq1_val)
    have h2 := div_le_self (by positivity : 0 ≤ C_lip + C_int) hsn_ge1
    have hm := mul_le_mul_of_nonneg_right hc_amp_lo hsn_pos.le
    have h4 := mul_le_mul_of_nonneg_left hc_n_amp_lo hsn_pos.le
    have hr : Real.sqrt (n : ℝ) * ((15 / 16) * D_c) - (1 / 16) * D_c * Real.sqrt (n : ℝ) =
        (7 / 8) * D_c * Real.sqrt (n : ℝ) := by ring
    linarith only [hbn_disc_lb, h1, h2, hm, h4, hr]
  have hamp_quarter : (Λmin / 4) * Real.sqrt (n : ℝ) ≤ |D_disc bStar| := by
    have hm := mul_le_mul_of_nonneg_right hc_amp_lo hsn_pos.le
    linarith only [hamp_78, hm, mul_pos hΛmin hsn_pos]
  refine ⟨bStar, hbStar_mem, ?_, ?_, hamp_quarter, hamp_78, ?_, ?_⟩
  · have htri : |(bStar : ℝ) - (n : ℝ) * c| ≤
        |(bStar : ℝ) - (n : ℝ) * c_n| + (n : ℝ) * |c_n - c| :=
      (by ring_nf : |(bStar : ℝ) - (n : ℝ) * c| =
        |((bStar : ℝ) - (n : ℝ) * c_n) + (n : ℝ) * (c_n - c)|) ▸
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hn_pos])
    have h1 := hbStar_close_cn.trans (mul_le_mul_of_nonneg_left (sqrt_le_rBar (by omega)) hCb_nn)
    have hsum_err : |α_n - α| + |β_n - β| ≤ 2 * Cstar * rBar n / (n : ℝ) := by
      have hr : Cstar * rBar n / (n : ℝ) + Cstar * rBar n / (n : ℝ) =
          2 * Cstar * rBar n / (n : ℝ) := by ring
      linarith only [hαn_err, hβn_err, hr]
    have h2 : (n : ℝ) * |c_n - c| ≤ (2 * C_L * Cstar) * rBar n :=
      (mul_le_mul_of_nonneg_left (hc_n_lip.trans (mul_le_mul_of_nonneg_left hsum_err hCL.le))
        hn_pos.le).trans_eq (by
        calc (n : ℝ) * (C_L * (2 * Cstar * rBar n / (n : ℝ)))
            = 2 * C_L * Cstar * rBar n / (n : ℝ) * (n : ℝ) := by ring
          _ = (2 * C_L * Cstar) * rBar n := div_mul_cancel₀ _ hn_pos.ne')
    have hr : C_b * rBar n + 2 * C_L * Cstar * rBar n = (C_b + 2 * C_L * Cstar) * rBar n := by ring
    linarith only [htri, h1, h2, hr]
  · have hcb_le : C_b * Real.sqrt (n : ℝ) ≤ (1 / 8) * ϱ₀ * κ * (n : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < ϱ₀ * κ)).mp (hn_sq2 n hn_ge_sq2).2
      have h2 := mul_le_mul_of_nonneg_right h1 hsn_pos.le
      have hr : Real.sqrt (n : ℝ) * (ϱ₀ * κ) * Real.sqrt (n : ℝ) =
          ϱ₀ * κ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      rw [hr, Real.mul_self_sqrt hn_pos.le] at h2
      have hr2 : 8 * C_b * Real.sqrt (n : ℝ) = 8 * (C_b * Real.sqrt (n : ℝ)) := by ring
      linarith only [h2, hr2]
    have hcn_κ : (3 / 8) * ϱ₀ * κ * (n : ℝ) ≤ (ϱ₀ / 2) * (m : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hκ_len (by positivity : 0 ≤ (3 / 8) * ϱ₀)) hn_pos.le
      have hr : (3 / 8) * ϱ₀ * (β - α) * (n : ℝ) =
          (ϱ₀ / 2) * ((3 / 4) * (β - α) * (n : ℝ)) := by ring
      exact (by linarith only [hm1, hr] :
        (3 / 8) * ϱ₀ * κ * (n : ℝ) ≤ (ϱ₀ / 2) * ((3 / 4) * (β - α) * (n : ℝ))).trans
        (mul_le_mul_of_nonneg_left hm_lo (by positivity))
    obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hbStar_close_cn
    have hmul_eq : (n : ℝ) * c_n = c_n * (n : ℝ) := mul_comm _ _
    rw [Nat.cast_min, Nat.cast_sub (by omega : s ≤ bStar), Nat.cast_sub (by omega : bStar ≤ e)]
    exact le_min (by linarith only [hcn_s, hcn_κ, hcb_le, hd_lo, hmul_eq])
      (by linarith only [hcn_e, hcn_κ, hcb_le, hd_hi, hmul_eq])
  · intro b hb hdist
    obtain ⟨hsb, hbe⟩ := mem_plCandidateSet.mp hb
    have hbv_mem : (b : ℝ) / (n : ℝ) ∈ Set.Ioo α_n β_n :=
      ⟨div_lt_div_of_pos_right (by exact_mod_cast (by omega : s < b)) hn_pos,
       div_lt_div_of_pos_right (by exact_mod_cast (by omega : b < e)) hn_pos⟩
    have hDstar_ub : |D_disc bStar| ≤ 2 * Λmax * Real.sqrt (n : ℝ) := by
      have h1 := (div_le_iff₀ hΛmax_pos).mp
        (((le_max_right _ _).trans (le_max_right _ _)).trans hsq1_val)
      have hm1 := mul_le_mul_of_nonneg_left
        ((hc_n_max ((bStar : ℝ) / (n : ℝ)) hbStar_v).trans hc_n_amp_hi) hsn_pos.le
      have hdiv_c := div_le_self hCint_pos.le hsn_ge1
      have hpos_m := mul_pos hΛmax_pos hsn_pos
      have hr0 : Real.sqrt (n : ℝ) * Λmax = Λmax * Real.sqrt (n : ℝ) := mul_comm _ _
      have hr : Real.sqrt (n : ℝ) * ((17 / 16) * Λmax) + (1 / 16) * (Λmax * Real.sqrt (n : ℝ)) =
          (18 / 16) * (Λmax * Real.sqrt (n : ℝ)) := by ring
      have hr2 : 2 * Λmax * Real.sqrt (n : ℝ) = 2 * (Λmax * Real.sqrt (n : ℝ)) := by ring
      linarith only [hbStar_disc_ub, hm1, hdiv_c, h1, hpos_m, hr0, hr, hr2]
    have hhalf_dist : (1 / 2) * |(b : ℝ) - (bStar : ℝ)| ≤ |(b : ℝ) - (n : ℝ) * c_n| := by
      have hm := mul_le_mul_of_nonneg_right
        (le_max_left (2 * C_b) (Real.sqrt (32 * (C_lip + 2 * C_int) / ϰ))) hsn_pos.le
      have htri : |(b : ℝ) - (bStar : ℝ)| ≤
          |(b : ℝ) - (n : ℝ) * c_n| + |(bStar : ℝ) - (n : ℝ) * c_n| :=
        (by ring_nf : |(b : ℝ) - (bStar : ℝ)| =
          |((b : ℝ) - (n : ℝ) * c_n) - ((bStar : ℝ) - (n : ℝ) * c_n)|) ▸ abs_sub _ _
      linarith only [hbStar_close_cn, hm, hdist, htri]
    have hsq_step : (1 / 4) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
        ((b : ℝ) / (n : ℝ) - c_n) ^ 2 := quarter_div_sq_le hn_pos hhalf_dist
    have hcont_def : (1 / 8) * ϰ * Real.sqrt (n : ℝ) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
        Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
          Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| := by
      have hm := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hsq_step (by positivity : 0 ≤ (1 / 2) * ϰ)).trans
          (hc_n_quad ((b : ℝ) / (n : ℝ)) hbv_mem)) hsn_pos.le
      have hr1 : Real.sqrt (n : ℝ) * ((1 / 2) * ϰ * ((1 / 4) *
          (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2)) =
        (1 / 8) * ϰ * Real.sqrt (n : ℝ) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 := by ring
      have hr2 : Real.sqrt (n : ℝ) * (|popProfileSubset q d V α_n β_n c_n| -
          |popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))|) =
        Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
          Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| := by ring
      linarith only [hm, hr1, hr2]
    have hcore : (ϰ / 16) * Real.sqrt (n : ℝ) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
        |D_disc bStar| - |D_disc b| := by
      have hr_q : (1 / 8) * ϰ * Real.sqrt (n : ℝ) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 =
          2 * ((ϰ / 16) * Real.sqrt (n : ℝ) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2) := by ring
      by_cases hint : (ϱ₀ / 4) * (m : ℝ) ≤ (edgeDist s e b : ℝ)
      · have h1 := abs_sub_abs_le_abs_sub (D_disc b)
          (Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ)))
        rw [abs_mul, abs_of_pos hsn_pos] at h1
        have hi := h1.trans (hdisc_int b hb hint)
        have hCr_sq : 32 * (C_lip + 2 * C_int) / ϰ ≤ C_r ^ 2 := by
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (le_max_right (2 * C_b) (Real.sqrt (32 * (C_lip + 2 * C_int) / ϰ))) 2
          rwa [Real.sq_sqrt (by positivity)] at h2
        have hdom : (C_lip + 2 * C_int) / Real.sqrt (n : ℝ) ≤
            (ϰ / 16) * Real.sqrt (n : ℝ) * (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 :=
          interior_quad_dom hϰ (by positivity) hn_pos (le_max_of_le_left (by positivity))
            hCr_sq hdist
        have hr1 : (C_lip + C_int) / Real.sqrt (n : ℝ) + C_int / Real.sqrt (n : ℝ) =
            (C_lip + 2 * C_int) / Real.sqrt (n : ℝ) := by ring
        linarith only [hbn_disc_lb, hi, hcont_def, hdom, hr1, hr_q]
      · push Not at hint
        have h1 := abs_sub_abs_le_abs_sub (D_disc b)
          (Real.sqrt (n : ℝ) * popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ)))
        rw [abs_mul, abs_of_pos hsn_pos] at h1
        have hu := h1.trans (hdisc_unif b hb)
        have hm := mul_le_mul_of_nonneg_left (hnonint_def b hb hint) hsn_pos.le
        have hr : Real.sqrt (n : ℝ) * (|popProfileSubset q d V α_n β_n c_n| -
            |popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))|) =
          Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n c_n| -
            Real.sqrt (n : ℝ) * |popProfileSubset q d V α_n β_n ((b : ℝ) / (n : ℝ))| := by ring
        have hdiv_s := div_le_self (by positivity : 0 ≤ C_lip + C_int) hsn_ge1
        have hr1 : Real.sqrt (n : ℝ) * δ₀ = 2 * ((δ₀ / 2) * Real.sqrt (n : ℝ)) := by ring
        have hnn_q : 0 ≤ (ϰ / 16) * Real.sqrt (n : ℝ) *
            (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 := by positivity
        linarith only [hbn_disc_lb, hu, hcont_def, hm, hr, hdiv_s, hδ₀_sn, hr1, hr_q, hnn_q]
    have hcoeff : (ϰ / (32 * Λmax)) * |D_disc bStar| ≤ (ϰ / 16) * Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hDstar_ub (by positivity : 0 ≤ ϰ / (32 * Λmax))).trans_eq (by
        calc (ϰ / (32 * Λmax)) * (2 * Λmax * Real.sqrt (n : ℝ))
            = (ϰ / 16) * Real.sqrt (n : ℝ) * (Λmax / Λmax) := by ring
          _ = (ϰ / 16) * Real.sqrt (n : ℝ) := by rw [div_self hΛmax_pos.ne', mul_one])
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hcore
  · -- 6. exteriorSignalStrength ≤ σ * √(log n)
    exact (hext_trk.trans (hn_ext n hn_ge_ext).le).trans
      (le_mul_of_one_le_right hσ.le (one_le_sqrt_log (by omega)))

end SampleWindowTransfer

section SingleKinkTransfer

private lemma sum_contrastVec_mul_eq_corr' {s e θ b : ℕ}
    (hθ : θ ∈ plCandidateSet s e) (hb : b ∈ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, contrastVec s e θ t * contrastVec s e b t =
      inner ℝ (projHingeVec (e - s) (θ - s)) (projHingeVec (e - s) (b - s)) /
        (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) := by
  rw [sum_windowSet_eq_sum_fin]
  have hterm : ∀ i : Fin (e - s),
      contrastVec s e θ (s + i.1 + 1) * contrastVec s e b (s + i.1 + 1) =
        (projHingeVec (e - s) (θ - s) i * projHingeVec (e - s) (b - s) i) /
          (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) := fun i ↦ by
    rw [contrastVec_eq_neg_unitProjHingeVec hθ i, contrastVec_eq_neg_unitProjHingeVec hb i]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  congr 1; simp [PiLp.inner_apply, mul_comm]

private lemma norm_projHingeVec_pos_of_mem {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    0 < ‖projHingeVec (e - s) (b - s)‖ := by
  have hb' := mem_plCandidateSet.mp hb
  have hlow := (norm_projHingeVec_two_sided (m := e - s) (k := b - s) (by omega) (by omega)).1
  have hmin : (2 : ℝ) ≤ ((min (b - s) ((e - s) - (b - s) + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ min (b - s) ((e - s) - (b - s) + 1))
  have hpow : (0 : ℝ) < ((min (b - s) ((e - s) - (b - s) + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact lt_of_lt_of_le (mul_pos signalStrengthLowerConst_pos hpow) hlow

private lemma abs_subsetDiscreteProfile_singleton_eq {N : ℕ} (τ : Fin N → ℕ) (d : Fin N → ℝ)
    {n s e b : ℕ} {jstar : Fin N} (hτ : τ jstar ∈ plCandidateSet s e)
    (hb : b ∈ plCandidateSet s e) :
    |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) {jstar} s e b| =
      signalStrength (d jstar) n s e (τ jstar) *
        (∑ t ∈ windowSet s e, contrastVec s e (τ jstar) t * contrastVec s e b t) := by
  have hτ' := mem_plCandidateSet.mp hτ
  rw [subsetDiscreteProfile_def, Finset.sum_singleton, signalStrength_of_mem (d jstar) n hτ]
  have hneg : (∑ t ∈ windowSet s e, hinge (τ jstar) t * (-contrastVec s e b t)) =
      -(∑ t ∈ windowSet s e, hinge (τ jstar) t * contrastVec s e b t) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hneg, sum_hinge_mul_contrastVec_eq hb (by omega), neg_div, neg_neg, abs_mul, mul_assoc]
  congr 1
  have hcorr := sum_contrastVec_mul_eq_corr' hτ hb
  have hnorm_τ_pos := norm_projHingeVec_pos_of_mem hτ
  have hnorm_b_pos := norm_projHingeVec_pos_of_mem hb
  have hinner_nn := ((div_pos_iff_of_pos_right (mul_pos hnorm_τ_pos hnorm_b_pos)).mp
    (hcorr ▸ inner_contrastVec_pos hτ hb)).le
  rw [hcorr, abs_div, abs_of_nonneg hinner_nn, abs_norm]
  have h1 := hnorm_τ_pos.ne'; have h2 := hnorm_b_pos.ne'; field_simp

private lemma abs_subsetDiscreteProfile_singleton_self {N : ℕ} (τ : Fin N → ℕ) (d : Fin N → ℝ)
    {n s e : ℕ} {jstar : Fin N} (hτ : τ jstar ∈ plCandidateSet s e) :
    |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) {jstar} s e (τ jstar)| =
      signalStrength (d jstar) n s e (τ jstar) := by
  rw [abs_subsetDiscreteProfile_singleton_eq τ d hτ hτ,
    show (∑ t ∈ windowSet s e, contrastVec s e (τ jstar) t * contrastVec s e (τ jstar) t) = 1 by
      simpa [sq] using sum_sq_contrastVec_eq_one hτ, mul_one]

private lemma popProfile_singleton_pos {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    {jstar : Fin N} (hV : popLiveKinks q α β = {jstar}) (hd_ne : d jstar ≠ 0) :
    0 < |popProfile q d α β (q jstar)| := by
  obtain ⟨hlo, hhi⟩ := mem_popLiveKinks.mp (hV ▸ Finset.mem_singleton_self jstar)
  have hden : 0 < β - α := sub_pos.mpr hαβ
  set p := (q jstar - α) / (β - α)
  have hp0 : 0 < p := div_pos (sub_pos.mpr hlo) hden
  have hp1 : p < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hhi α)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [popProfile_def, popProfileSubset_eq_sum_unit q d _ hαβ ⟨hlo, hhi⟩, hV, Finset.sum_singleton,
    min_eq_left hp1.le, max_eq_right hp0.le,
    show unitGram p p = p ^ 3 * (1 - p) ^ 3 / 3 by rw [unitGram_def, sub_self, max_self]; ring,
    Real.div_sqrt, abs_mul, abs_mul]
  have h1 : 0 < |(β - α) ^ (3 / 2 : ℝ)| := abs_pos.mpr (Real.rpow_pos_of_pos hden _).ne'
  have h2 : 0 < |d jstar| := abs_pos.mpr hd_ne
  have h3 : 0 < |Real.sqrt (p ^ 3 * (1 - p) ^ 3 / 3)| :=
    abs_pos.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  positivity

/-- Direct sample-window transfer on a window $(\alpha, \beta)$ containing a single live kink
$j^*$: on any tracking window $(s, e]$ for sufficiently large $n$, the discrete kink location
$b^* = \lfloor n q_{j^*} \rfloor$ satisfies all detection-and-localization hypotheses with
explicit tracking-independent constants and achieves at least $\frac{7}{8}$ of the continuum
amplitude. -/
theorem single_kink_sample_transfer {N : ℕ} (q d : Fin N → ℝ)
    {α β κ dUnder dBar Cstar : ℝ} {σ : NNReal}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hdU_pos : 0 < dUnder) (hdU : ∀ j, dUnder ≤ |d j|) (hdB : ∀ j, |d j| ≤ dBar)
    {jstar : Fin N} (hV : popLiveKinks q α β = {jstar})
    (hInt_star : α + κ ≤ q jstar ∧ q jstar ≤ β - κ)
    (hExt : ∀ j ∉ popLiveKinks q α β, q j = α ∨ q j = β ∨ q j + κ ≤ α ∨ β + κ ≤ q j)
    (hC : 0 ≤ Cstar) (hσ : 0 < (σ : ℝ)) :
    let a₀ : ℝ := signalStrengthLowerConst * dUnder * (κ / 2) ^ (3 / 2 : ℝ)
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e →
      s < e ∧ e ≤ n ∧ (plCandidateSet s e).Nonempty ∧
      triangularKink q n jstar ∈ plCandidateSet s e ∧
      (κ / 3) * (n : ℝ) ≤
        ((min (triangularKink q n jstar - s) (e - triangularKink q n jstar) : ℕ) : ℝ) ∧
      a₀ * Real.sqrt (n : ℝ) ≤
        |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e
          (triangularKink q n jstar)| ∧
      (7 / 8) * |popProfile q d α β (q jstar)| * Real.sqrt (n : ℝ) ≤
        |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e
          (triangularKink q n jstar)| ∧
      (∀ b ∈ plCandidateSet s e, (0 : ℝ) * Real.sqrt (n : ℝ) ≤
          |(b : ℝ) - (triangularKink q n jstar : ℝ)| →
        sepLowerConst *
            |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e
              (triangularKink q n jstar)| *
            (((b : ℝ) - (triangularKink q n jstar : ℝ)) / (n : ℝ)) ^ 2 ≤
          |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e
              (triangularKink q n jstar)| -
          |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e b|) ∧
      exteriorSignalStrength d {jstar} n s e (triangularKink q n) ≤
        (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  intro a₀
  have hInt : ∀ j ∈ popLiveKinks q α β, α + κ ≤ q j ∧ q j ≤ β - κ := fun j hj ↦ by
    rw [hV, Finset.mem_singleton] at hj; exact hj ▸ hInt_star
  have hd_ne : d jstar ≠ 0 := abs_pos.mp (lt_of_lt_of_le hdU_pos (hdU jstar))
  have hdBar_pos : 0 < dBar := lt_of_lt_of_le (lt_of_lt_of_le hdU_pos (hdU jstar)) (hdB jstar)
  have hlen_pos : 0 < β - α := sub_pos.mpr hαβ
  have hγ0 : 0 < κ / (β - α) := div_pos hκ hlen_pos
  have hγ1 : κ / (β - α) ≤ 1 / 2 := (div_le_iff₀ hlen_pos).mpr (by linarith [hInt_star.1,
    hInt_star.2])
  have hV_margin : ∀ j ∈ ({jstar} : Finset (Fin N)),
      α + (κ / (β - α)) * (β - α) ≤ q j ∧ q j ≤ β - (κ / (β - α)) * (β - α) := fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; rw [hj, div_mul_cancel₀ κ hlen_pos.ne']; exact hInt_star
  obtain ⟨C_disc, hCdisc_pos, hdisc_all⟩ :=
    discreteProfile_sub_continuum_bound q d hαβ hγ0 hγ1 {jstar} hV_margin
  obtain ⟨n_disc, hn_disc⟩ := hdisc_all Cstar
  obtain ⟨n_trk, hn_trk⟩ := tracking_separates_kinks q d hαβ hκ hdU hdB hC hα0 hβ1 hInt hExt
  obtain ⟨n_rt, hn_rt⟩ := tracksWindow_right_le (Cstar := Cstar) (α := α) hβ1
  set D_star : ℝ := |popProfile q d α β (q jstar)|
  have hDstar_pos : 0 < D_star := popProfile_singleton_pos hαβ hV hd_ne
  have hqj_mem : q jstar ∈ Set.Ioo α β := ⟨by linarith [hInt_star.1], by linarith [hInt_star.2]⟩
  obtain ⟨δ_amp, hδ_amp, hamp_near⟩ := exists_delta_popProfileSubset_near q d {jstar} hαβ hqj_mem
    (ε := (1 / 16) * D_star) (by positivity)
  obtain ⟨n_end, hn_end⟩ := exists_nat_rBar_le_mul' Cstar 1 (min (δ_amp / 2) (κ / 6))
    (lt_min (half_pos hδ_amp) (by positivity))
  set C_s : ℝ := C_disc * (κ / 2) ^ (-1 / 2 : ℝ); have hCs_pos : 0 < C_s := by positivity
  obtain ⟨n_amp, hn_amp⟩ := exists_nat_sqrt_ge (16 * C_s / D_star)
  set K_ext : ℝ := (N : ℝ) * signalStrengthUpperConst * dBar * (Cstar + 1) ^ (3 / 2 : ℝ)
  obtain ⟨n_ext, hn_ext⟩ := exists_nat_small_regime_lt' K_ext (σ : ℝ) hσ
  refine ⟨max (max (max n_trk n_rt) n_disc) (max (max n_end n_amp) n_ext),
    fun n hn s e htr ↦ ?_⟩
  have hml := (le_max_left _ _).trans hn; have hmr := (le_max_right _ _).trans hn
  have hn_ge_trk : n_trk ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hml
  have hn_ge_rt : n_rt ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hml
  have hn_ge_disc : n_disc ≤ n := (le_max_right _ _).trans hml
  have hn_ge_end : n_end ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hmr
  have hn_ge_amp : n_amp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hmr
  have hn_ge_ext : n_ext ≤ n := (le_max_right _ _).trans hmr
  obtain ⟨hn4, hend_step⟩ := hn_end n hn_ge_end
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨hse, hm4, hInt_trk, _, hext_trk⟩ := hn_trk n hn_ge_trk s e htr
  have he_le_n : e ≤ n := hn_rt n hn_ge_rt s e htr
  obtain ⟨hτ_mem, hτ_edge, hτ_sig⟩ := hInt_trk jstar (hV ▸ Finset.mem_singleton_self jstar)
  set τstar : ℕ := triangularKink q n jstar
  have hτ_mem' := mem_plCandidateSet.mp hτ_mem
  have hself_eq := abs_subsetDiscreteProfile_singleton_self (triangularKink q n) d (n := n) hτ_mem
  refine ⟨hse, he_le_n, ⟨τstar, hτ_mem⟩, hτ_mem, ?_, ?_, ?_, ?_, ?_⟩
  · have hκ6 : 1 ≤ (κ / 6) * (n : ℝ) := by
      have h1 := hend_step.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
      linarith [mul_nonneg hC (rBar_nonneg n)]
    rw [edgeDist_of_mem hτ_mem, Nat.cast_min, Nat.cast_sub (by omega : s ≤ τstar),
      Nat.cast_sub (by omega : τstar ≤ e + 1)] at hτ_edge
    rw [Nat.cast_min, Nat.cast_sub (by omega : s ≤ τstar), Nat.cast_sub (by omega : τstar ≤ e)]
    have hR : (1 / 2) * κ * (n : ℝ) ≤ (e : ℝ) + 1 - (τstar : ℝ) := by
      have := hτ_edge.trans (min_le_right _ _); push_cast at this; linarith
    exact le_min (by linarith [hτ_edge.trans (min_le_left _ _)]) (by linarith)
  · rw [hself_eq]; simpa [a₀, Real.sqrt_eq_rpow] using hτ_sig
  · have htr_u := (TracksWindow_def n Cstar α β s e).mp htr
    have hs_r := htr_u.1; have he_r := htr_u.2.1; rw [rBar_def] at hs_r he_r
    have hdisc_at := hn_disc n hn_ge_disc s e τstar hm4 hs_r he_r hτ_mem
    rw [← subsetDiscreteProfile_triangular_eq] at hdisc_at
    have hδ_step : Cstar * rBar n + 1 ≤ (δ_amp / 2) * (n : ℝ) :=
      hend_step.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
    have hαn_near : |(s : ℝ) / (n : ℝ) - α| < δ_amp := by
      rw [show (s : ℝ) / (n : ℝ) - α = ((s : ℝ) - (n : ℝ) * α) / (n : ℝ) by field_simp,
        abs_div, abs_of_pos hn_pos]
      have h1 := (div_le_iff₀ hn_pos).mpr
        (by linarith only [htr_u.1, hδ_step] : |(s : ℝ) - (n : ℝ) * α| ≤ (δ_amp / 2) * (n : ℝ))
      linarith only [h1, half_lt_self hδ_amp]
    have hβn_near : |(e : ℝ) / (n : ℝ) - β| < δ_amp := by
      rw [show (e : ℝ) / (n : ℝ) - β = ((e : ℝ) - (n : ℝ) * β) / (n : ℝ) by field_simp,
        abs_div, abs_of_pos hn_pos]
      have h1 := (div_le_iff₀ hn_pos).mpr
        (by linarith only [htr_u.2.1, hδ_step] : |(e : ℝ) - (n : ℝ) * β| ≤ (δ_amp / 2) * (n : ℝ))
      linarith only [h1, half_lt_self hδ_amp]
    have hτn_near : |(τstar : ℝ) / (n : ℝ) - q jstar| < δ_amp := by
      have hqj_nn : 0 ≤ q jstar * (n : ℝ) := mul_nonneg (by linarith [hInt_star.1]) hn_pos.le
      have hfl_le : (τstar : ℝ) ≤ q jstar * (n : ℝ) := by
        dsimp [τstar]; rw [triangularKink_def]; exact Nat.floor_le hqj_nn
      have hfl_gt : q jstar * (n : ℝ) - 1 < (τstar : ℝ) := by
        dsimp [τstar]; rw [triangularKink_def]; exact Nat.sub_one_lt_floor _
      rw [show (τstar : ℝ) / (n : ℝ) - q jstar = ((τstar : ℝ) - q jstar * (n : ℝ)) / (n : ℝ) by
        field_simp, abs_div, abs_of_pos hn_pos]
      have h1 : |(τstar : ℝ) - q jstar * (n : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hfl_gt], by linarith only [hfl_le]⟩
      have h2 : 1 / (n : ℝ) ≤ δ_amp / 2 :=
        (div_le_iff₀ hn_pos).mpr (by linarith only [hδ_step, mul_nonneg hC (rBar_nonneg n)])
      linarith only [div_le_div_of_nonneg_right h1 hn_pos.le, h2, half_lt_self hδ_amp]
    have hnear := hamp_near hαn_near hβn_near hτn_near
    rw [show popProfileSubset q d {jstar} α β (q jstar) = popProfile q d α β (q jstar) by
      rw [popProfile_def, hV]] at hnear
    have hcont_lb : (15 / 16) * D_star ≤
        |popProfileSubset q d {jstar} ((s : ℝ) / (n : ℝ)) ((e : ℝ) / (n : ℝ))
          ((τstar : ℝ) / (n : ℝ))| := by linarith only [(abs_lt.mp hnear).1]
    have hm_div_le1 : ((e - s : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : e - s ≤ n))
    have hpow_le : (edgeDist s e τstar : ℝ) ^ (-1 / 2 : ℝ) ≤
        (κ / 2) ^ (-1 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
      have h1 : (edgeDist s e τstar : ℝ) ^ (-1 / 2 : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by linarith only [hτ_edge]) (by norm_num))
      exact h1.trans_eq (by
        rw [Real.mul_rpow (by positivity) hn_pos.le,
          show (n : ℝ) ^ (-1 / 2 : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ by
            rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hn_pos.le],
          ← Real.sqrt_eq_rpow]; ring)
    have hdisc_cs :
        |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e τstar -
          Real.sqrt (n : ℝ) * popProfileSubset q d {jstar} ((s : ℝ) / (n : ℝ)) ((e : ℝ) / (n : ℝ))
            ((τstar : ℝ) / (n : ℝ))| ≤ C_s / Real.sqrt (n : ℝ) := by
      calc _ ≤ C_disc * (((e - s : ℕ) : ℝ) / (n : ℝ)) *
              (edgeDist s e τstar : ℝ) ^ (-1 / 2 : ℝ) := hdisc_at
        _ ≤ C_disc * 1 * ((κ / 2) ^ (-1 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by gcongr
        _ = C_s / Real.sqrt (n : ℝ) := by dsimp [C_s]; ring
    have htri := abs_sub_abs_le_abs_sub
      (Real.sqrt (n : ℝ) * popProfileSubset q d {jstar} ((s : ℝ) / (n : ℝ)) ((e : ℝ) / (n : ℝ))
        ((τstar : ℝ) / (n : ℝ)))
      (subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) {jstar} s e τstar)
    rw [abs_sub_comm, abs_mul, abs_of_pos hsn_pos] at htri
    have hCs_le : C_s / Real.sqrt (n : ℝ) ≤ (1 / 16) * D_star * Real.sqrt (n : ℝ) := by
      have h1 := (div_le_iff₀ hDstar_pos).mp (hn_amp n hn_ge_amp).2
      have h2 := div_le_self hCs_pos.le hsn_ge1
      have hr : Real.sqrt (n : ℝ) * D_star = D_star * Real.sqrt (n : ℝ) := mul_comm _ _
      linarith only [h1, h2, hr]
    have hm_c := mul_le_mul_of_nonneg_left hcont_lb hsn_pos.le
    have ht_c := htri.trans hdisc_cs
    have hr_c : Real.sqrt (n : ℝ) * ((15 / 16) * D_star) - (1 / 16) * D_star * Real.sqrt (n : ℝ) =
        (7 / 8) * D_star * Real.sqrt (n : ℝ) := by ring
    linarith only [hm_c, ht_c, hCs_le, hr_c]
  · intro b hb _
    have hb' := mem_plCandidateSet.mp hb
    rw [hself_eq, abs_subsetDiscreteProfile_singleton_eq (triangularKink q n) d (n := n) hτ_mem hb]
    have hsep := (discrete_two_sided_separation hτ_mem hb).1
    have hx_pos : (0 : ℝ) < (edgeDist s e τstar : ℝ) := by
      have h2 := two_le_edgeDist_of_mem hτ_mem; exact_mod_cast (by omega : 0 < edgeDist s e τstar)
    have hx_le_n : (edgeDist s e τstar : ℝ) ≤ (n : ℝ) := by
      rw [edgeDist_of_mem hτ_mem]
      exact_mod_cast (min_le_left (τstar - s) (e + 1 - τstar)).trans (by omega : τstar - s ≤ n)
    have hdiff_le_n : |(b : ℝ) - (τstar : ℝ)| ≤ (n : ℝ) :=
      abs_le.mpr ⟨by linarith [show (τstar : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : τstar ≤ n)],
        by linarith [show (b : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : b ≤ n)]⟩
    have hmin_ge : (((b : ℝ) - (τstar : ℝ)) / (n : ℝ)) ^ 2 ≤
        min (((b : ℝ) - (τstar : ℝ)) ^ 2 / (edgeDist s e τstar : ℝ) ^ 2) 1 := by
      rw [div_pow]
      exact le_min (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hx_pos 2)
          (pow_le_pow_left₀ hx_pos.le hx_le_n 2))
        ((div_le_one (pow_pos hn_pos 2)).mpr ((sq_abs ((b : ℝ) - (τstar : ℝ))).symm ▸
          pow_le_pow_left₀ (abs_nonneg _) hdiff_le_n 2))
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hmin_ge sepLowerConst_pos.le).trans hsep)
      (signalStrength_nonneg (d jstar) n s e τstar)
    have hr1 : signalStrength (d jstar) n s e τstar *
        (sepLowerConst * (((b : ℝ) - (τstar : ℝ)) / (n : ℝ)) ^ 2) =
      sepLowerConst * signalStrength (d jstar) n s e τstar *
        (((b : ℝ) - (τstar : ℝ)) / (n : ℝ)) ^ 2 := by ring
    have hr2 : signalStrength (d jstar) n s e τstar *
        (1 - ∑ t ∈ windowSet s e, contrastVec s e τstar t * contrastVec s e b t) =
      signalStrength (d jstar) n s e τstar - signalStrength (d jstar) n s e τstar *
        ∑ t ∈ windowSet s e, contrastVec s e τstar t * contrastVec s e b t := by ring
    linarith only [hmul, hr1, hr2]
  · rw [← hV]
    exact (hext_trk.trans (hn_ext n hn_ge_ext).le).trans
      (le_mul_of_one_le_right hσ.le (one_le_sqrt_log (by omega)))

/-- Combined detection and $O(\bar r_n)$ localization on a tracking sample window containing a
single live kink $j^*$: on the uniform noise event $E_n$, any empirical maximizer $\hat b$
satisfies $\mathcal{C}_{s,e}(\hat b) \ge \frac{3}{4} |\bar D_{\alpha\beta}(q_{j^*})| n^{1/2}$
and $|\hat b - \tau_{j^*}| \le C_1 \bar r_n$ with a tracking-independent constant $C_1$. -/
theorem single_kink_detection_and_localization {N : ℕ} (q d : Fin N → ℝ)
    {α β κ dUnder dBar Cstar : ℝ} {σ : NNReal}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hdU_pos : 0 < dUnder) (hdU : ∀ j, dUnder ≤ |d j|) (hdB : ∀ j, |d j| ≤ dBar)
    {jstar : Fin N} (hV : popLiveKinks q α β = {jstar})
    (hInt_star : α + κ ≤ q jstar ∧ q jstar ≤ β - κ)
    (hExt : ∀ j ∉ popLiveKinks q α β, q j = α ∨ q j = β ∨ q j + κ ≤ α ∨ β + κ ≤ q j)
    (hC : 0 ≤ Cstar) (hσ : 0 < (σ : ℝ)) :
    let a₀ : ℝ := signalStrengthLowerConst * dUnder * (κ / 2) ^ (3 / 2 : ℝ)
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e →
      s < e ∧ e ≤ n ∧ (plCandidateSet s e).Nonempty ∧
      triangularKink q n jstar ∈ plCandidateSet s e ∧
      ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ bHat ∈ plCandidateSet s e,
          (∀ b ∈ plCandidateSet s e,
            linContrast (fun t ↦ f t + ε t ω) s e b ≤
              linContrast (fun t ↦ f t + ε t ω) s e bHat) →
          (3 / 4) * |popProfile q d α β (q jstar)| * Real.sqrt (n : ℝ) ≤
              linContrast (fun t ↦ f t + ε t ω) s e bHat ∧
            |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤
              locConst 0 (σ : ℝ) (κ / 3) sepLowerConst a₀ * rBar n := by
  intro a₀
  have ha₀ : 0 < a₀ := by dsimp [a₀]; have := signalStrengthLowerConst_pos; positivity
  have hd_ne : d jstar ≠ 0 := abs_pos.mp (lt_of_lt_of_le hdU_pos (hdU jstar))
  have hDstar_pos : 0 < |popProfile q d α β (q jstar)| := popProfile_singleton_pos hαβ hV hd_ne
  obtain ⟨n₁, hn₁⟩ :=
    single_kink_sample_transfer q d hα0 hαβ hβ1 hκ hdU_pos hdU hdB hV hInt_star hExt hC hσ
  obtain ⟨n₂, hn₂⟩ :=
    detection_and_localization d (ϱ₁ := κ / 3) hdB ha₀ sepLowerConst_pos (by positivity) le_rfl hσ
  obtain ⟨n₃, hn₃⟩ := exists_nat_log_div_sqrt_lt' (4 * (σ : ℝ))
    ((1 / 8) * |popProfile q d α β (q jstar)|) (by positivity)
  refine ⟨max (max n₁ n₂) n₃, fun n hn s e htr ↦ ?_⟩
  obtain ⟨hse, he_le, hcand_ne, hτ_mem, hmargin, hsig, hamp, hquad, hext⟩ :=
    hn₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) s e htr
  refine ⟨hse, he_le, hcand_ne, hτ_mem, fun {Ω ε ω f θ₁ θ₂} hω hf hd bHat hbHat hbHat_max ↦ ?_⟩
  have hloc := hn₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hω hf hd s e he_le
    {jstar} (triangularKink q n jstar) hτ_mem hmargin hsig hquad hext bHat hbHat hbHat_max
  have hlow_at := linContrast_ge_subsetDiscreteProfile_sub d hω hf hd he_le hτ_mem {jstar}
  have h8 : Real.sqrt (8 * Real.log (n : ℝ)) ≤ 3 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg _)
  have hnoise_le := mul_le_mul_of_nonneg_left h8 hσ.le
  have hlog_lt := hn₃ n ((le_max_right _ _).trans hn)
  have hmax := hbHat_max (triangularKink q n jstar) hτ_mem
  exact ⟨by linarith, hloc.2⟩

end SingleKinkTransfer

end Papers.arxiv_2608_21122

end

end
