module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04600.GoodEvent6

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subpolynomial Burn-In Bounds and Error-Slack Decay for `AO-Pri-BAI`

This module formalizes, under standard Lean axioms, the subpolynomial growth combinators, the
burn-in ratio limits $T_3(T, \delta_T) / T \to 0$, $T_4(T, \delta_T) / T \to 0$,
$T_5(T, \delta_T) / T \to 0$, and $T_6(T, \delta_T) / T \to 0$, the post-burn-in average mean
estimation decay $\frac{1}{T} \sum_{t = T_6}^T \Delta_t \to 0$, the forced-exploration average
decay $\frac{1}{T} \sum_{t = 1}^T \gamma_t \to 0$, the Azuma–Hoeffding slack decay, and the
deterministic log-density-ratio slack convergence $\varepsilon_{5, T} \to 0$ under the summable
confidence schedule $\delta_T = 1 / T^3$ from `arXiv:2610.04600v1`.

## Main declarations

- `Papers.arxiv_2610_04600.tendsto_avg_meanEstDev_zero`:
  post-burn-in average mean estimation error decay along trajectories eventually in
  `goodEvent1 ∩ goodEvent3`.
- `Papers.arxiv_2610_04600.tendsto_avg_explorationGamma_zero`:
  Cesàro decay $\frac{1}{T} \sum_{t = 1}^T \gamma_t \to 0$ for $\alpha \in (0, 1 / 2)$.
- `Papers.arxiv_2610_04600.tendsto_thresholdT3_div_zero`,
  `Papers.arxiv_2610_04600.tendsto_thresholdT4_div_zero`,
  `Papers.arxiv_2610_04600.tendsto_thresholdT5_div_zero`,
  `Papers.arxiv_2610_04600.tendsto_thresholdT6_div_zero`,
  `Papers.arxiv_2610_04600.eventually_thresholdT6_le`,
  `Papers.arxiv_2610_04600.eventually_thresholdT5_le`:
  sublinearity of burn-in thresholds $T_3, T_4, T_5, T_6$ relative to the horizon $T$.
- `Papers.arxiv_2610_04600.tendsto_azumaTerm_zero`:
  decay of the Azuma–Hoeffding pull-proportion slack term.
- `Papers.arxiv_2610_04600.tendsto_estRadius_deltaSchedule_zero`,
  `Papers.arxiv_2610_04600.tendsto_eps5_zero`:
  deterministic convergence $\varepsilon_{5, T} \to 0$ as $T \to \infty$.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.8.3 (`\label{sublem:GE6control3}`,
  lines 1646–1695): `tendsto_avg_meanEstDev_zero`.
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.8.4 (`\label{sublem:GE6control4}`,
  lines 1697–1711): `tendsto_avg_explorationGamma_zero`.
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.8.5 (`\label{sublem:GE6control5}`,
  lines 1713–1784): `tendsto_thresholdT3_div_zero`, `tendsto_thresholdT4_div_zero`,
  `tendsto_thresholdT5_div_zero`, `tendsto_thresholdT6_div_zero`, `eventually_thresholdT6_le`,
  `eventually_thresholdT5_le`.
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.8.6 (`\label{sublem:GE6control6}`,
  lines 1786–1793): `tendsto_azumaTerm_zero`.
- `Appendix/upper_bound_proof.tex` (Appendix G, lines 40–45):
  `tendsto_estRadius_deltaSchedule_zero`, `tendsto_eps5_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Subpolynomial Growth Combinators and Integral-Comparison Sum Bound -/

private lemma log_le_rpow_div {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ η / η := by
  have hx_pos : 0 < x := by linarith
  have hlog : η * Real.log x ≤ x ^ η := by
    rw [← Real.log_rpow hx_pos η]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)]
  exact (le_div_iff₀ hη).mpr (by linarith)

private lemma treeHeight_le_two_add_log {T : ℕ} (hT : 1 ≤ T) :
    (treeHeight T : ℝ) ≤ 2 + (1 / Real.log 2) * Real.log (T : ℝ) := by
  have hpow : (2 : ℝ) ^ treeDepth T ≤ 2 * (T : ℝ) := by
    have hle := treeLeaves_le_two_mul hT
    rw [treeLeaves_def] at hle
    exact_mod_cast hle
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_log : (treeDepth T : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (T : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_mul two_ne_zero hT_pos.ne'] at h1
  have hd_le : (treeDepth T : ℝ) ≤ 1 + (1 / Real.log 2) * Real.log (T : ℝ) := by
    rw [← le_div_iff₀ hlog2, add_div, div_self hlog2.ne'] at hd_log
    linarith [show Real.log (T : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (T : ℝ) by ring]
  rw [treeHeight_def, Nat.cast_add, Nat.cast_one]
  linarith

private def IsSubpoly (f : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, |f T| ≤ C * (T : ℝ) ^ η

private lemma isSubpoly_of_eventually_le {f g : ℕ → ℝ} (hg : IsSubpoly g)
    (hfg : ∀ᶠ T in atTop, |f T| ≤ g T) : IsSubpoly f := fun η hη ↦ by
  obtain ⟨C, hC, h⟩ := hg η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfg, h] with T h1 h2
  exact h1.trans ((le_abs_self _).trans h2)

private lemma isSubpoly_const (c : ℝ) : IsSubpoly (fun _ ↦ c) := fun η hη ↦ by
  refine ⟨|c|, abs_nonneg c, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_rpow (Nat.one_le_cast.mpr hT) hη.le)

private lemma IsSubpoly.abs {f : ℕ → ℝ} (hf : IsSubpoly f) : IsSubpoly (fun T ↦ |f T|) :=
  fun η hη ↦ by
    obtain ⟨C, hC, h⟩ := hf η hη
    exact ⟨C, hC, h.mono fun _ hT ↦ by rwa [abs_abs]⟩

private lemma IsSubpoly.const_mul {f : ℕ → ℝ} (hf : IsSubpoly f) (c : ℝ) :
    IsSubpoly (fun T ↦ c * f T) := fun η hη ↦ by
  obtain ⟨C, hC, h⟩ := hf η hη
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, ?_⟩
  filter_upwards [h] with T hT
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hT (abs_nonneg c)

private lemma IsSubpoly.add {f g : ℕ → ℝ} (hf : IsSubpoly f) (hg : IsSubpoly g) :
    IsSubpoly (fun T ↦ f T + g T) := fun η hη ↦ by
  obtain ⟨Cf, hCf, h1⟩ := hf η hη
  obtain ⟨Cg, hCg, h2⟩ := hg η hη
  refine ⟨Cf + Cg, add_nonneg hCf hCg, ?_⟩
  filter_upwards [h1, h2] with T hT1 hT2
  exact (abs_add_le _ _).trans (by linarith [add_mul Cf Cg ((T : ℝ) ^ η)])

private lemma IsSubpoly.mul {f g : ℕ → ℝ} (hf : IsSubpoly f) (hg : IsSubpoly g) :
    IsSubpoly (fun T ↦ f T * g T) := fun η hη ↦ by
  obtain ⟨Cf, hCf, h1⟩ := hf (η / 2) (half_pos hη)
  obtain ⟨Cg, hCg, h2⟩ := hg (η / 2) (half_pos hη)
  refine ⟨Cf * Cg, mul_nonneg hCf hCg, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h1, h2] with T hT hT1 hT2
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  calc |f T * g T|
      = |f T| * |g T| := abs_mul _ _
    _ ≤ (Cf * (T : ℝ) ^ (η / 2)) * (Cg * (T : ℝ) ^ (η / 2)) :=
        mul_le_mul hT1 hT2 (abs_nonneg _) (by positivity)
    _ = (Cf * Cg) * ((T : ℝ) ^ (η / 2) * (T : ℝ) ^ (η / 2)) := by ring
    _ = (Cf * Cg) * (T : ℝ) ^ η := by rw [← Real.rpow_add hT_pos, add_halves]

private lemma IsSubpoly.max {f g : ℕ → ℝ} (hf : IsSubpoly f) (hg : IsSubpoly g) :
    IsSubpoly (fun T ↦ max (f T) (g T)) :=
  isSubpoly_of_eventually_le (hf.abs.add hg.abs) (Filter.Eventually.of_forall fun T ↦ by
    rcases le_total (f T) (g T) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (f T)]
    · rw [max_eq_left h]; linarith [abs_nonneg (g T)])

private lemma IsSubpoly.rpow_of_eventually_nonneg {f : ℕ → ℝ} (hf : IsSubpoly f)
    (hnn : ∀ᶠ T in atTop, 0 ≤ f T) {p : ℝ} (hp : 0 < p) :
    IsSubpoly (fun T ↦ (f T) ^ p) := fun η hη ↦ by
  obtain ⟨C, hC, h⟩ := hf (η / p) (div_pos hη hp)
  refine ⟨C ^ p, Real.rpow_nonneg hC p, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hnn, h] with T _ hfT hT_le
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  rw [abs_of_nonneg (Real.rpow_nonneg hfT p)]
  calc (f T) ^ p
      ≤ (C * (T : ℝ) ^ (η / p)) ^ p :=
        Real.rpow_le_rpow hfT ((le_abs_self _).trans hT_le) hp.le
    _ = C ^ p * ((T : ℝ) ^ (η / p)) ^ p := Real.mul_rpow hC (Real.rpow_nonneg hT_nn _)
    _ = C ^ p * (T : ℝ) ^ η := by
        rw [← Real.rpow_mul hT_nn, div_mul_cancel₀ η hp.ne']

private lemma IsSubpoly.natCeil {f : ℕ → ℝ} (hf : IsSubpoly f) :
    IsSubpoly (fun T ↦ (⌈f T⌉₊ : ℝ)) :=
  isSubpoly_of_eventually_le (hf.abs.add (isSubpoly_const 1))
    (Filter.Eventually.of_forall fun T ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases h0 : 0 ≤ f T
      · linarith [Nat.ceil_lt_add_one h0, le_abs_self (f T)]
      · rw [Nat.ceil_eq_zero.mpr (not_le.mp h0).le, Nat.cast_zero]
        linarith [abs_nonneg (f T)])

private lemma IsSubpoly.tendsto_mul_rpow_neg_zero {f : ℕ → ℝ} (hf : IsSubpoly f) {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ f T * (T : ℝ) ^ (-c)) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := hf (c / 2) (half_pos hc)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hup : Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
    simpa using
      ((tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1, h] with T hT hT_le
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hT_pos (-c))]
  calc |f T| * (T : ℝ) ^ (-c)
      ≤ (C * (T : ℝ) ^ (c / 2)) * (T : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_right hT_le (Real.rpow_nonneg hT_pos.le (-c))
    _ = C * ((T : ℝ) ^ (c / 2) * (T : ℝ) ^ (-c)) := by ring
    _ = C * (T : ℝ) ^ (-(c / 2)) := by
        rw [← Real.rpow_add hT_pos, show c / 2 + -c = -(c / 2) by ring]

private lemma IsSubpoly.tendsto_div_zero {f : ℕ → ℝ} (hf : IsSubpoly f) :
    Tendsto (fun T : ℕ ↦ f T / (T : ℝ)) atTop (𝓝 0) := by
  refine (hf.tendsto_mul_rpow_neg_zero one_pos).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T _
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  rw [Real.rpow_neg hT_nn, Real.rpow_one, div_eq_mul_inv]

private lemma isSubpoly_log_natCast : IsSubpoly (fun T : ℕ ↦ Real.log (T : ℝ)) := fun η hη ↦ by
  refine ⟨1 / η, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  rw [abs_of_nonneg (Real.log_nonneg hT1), one_div_mul_eq_div]
  exact log_le_rpow_div hη hT1

private lemma isSubpoly_treeHeight : IsSubpoly (fun T : ℕ ↦ (treeHeight T : ℝ)) :=
  isSubpoly_of_eventually_le
    ((isSubpoly_const 2).add (isSubpoly_log_natCast.const_mul (1 / Real.log 2)))
    (by filter_upwards [eventually_ge_atTop 1] with T hT
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact treeHeight_le_two_add_log hT)

private lemma isSubpoly_log_mul_deltaSchedule {c : ℝ} (hc : 0 < c) :
    IsSubpoly (fun T : ℕ ↦ Real.log (c * (T : ℝ) / deltaSchedule T)) :=
  isSubpoly_of_eventually_le
    ((isSubpoly_const |Real.log c|).add (isSubpoly_log_natCast.const_mul 4))
    (by filter_upwards [eventually_ge_atTop 1] with T hT
        have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
        have harg : c * (T : ℝ) / deltaSchedule T = c * (T : ℝ) ^ 4 := by
          rw [deltaSchedule_def, one_div, div_inv_eq_mul]
          ring
        have hlog_eq : Real.log (c * (T : ℝ) ^ 4) = Real.log c + 4 * Real.log (T : ℝ) := by
          rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
        rw [harg, hlog_eq]
        have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
        have h4 : |4 * Real.log (T : ℝ)| = 4 * Real.log (T : ℝ) :=
          abs_of_nonneg (mul_nonneg (by norm_num) hlog_nn)
        exact (abs_add_le _ _).trans (by linarith))

private lemma isSubpoly_laplaceNumer {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) :
    IsSubpoly (fun T : ℕ ↦
      ((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_sub : IsSubpoly (fun T : ℕ ↦
      Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T)) :=
    isSubpoly_of_eventually_le
      (isSubpoly_log_mul_deltaSchedule (c := 8 * (K : ℝ)) (by positivity))
      (by filter_upwards [eventually_ge_atTop 1] with T hT
          have hδ : 0 < deltaSchedule T := deltaSchedule_pos hT
          have hL1 : (1 : ℝ) ≤ 2 * (treeLeaves T : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (treeLeaves T : ℝ) := by exact_mod_cast treeLeaves_pos T
            linarith
          have hL_hi : 2 * (treeLeaves T : ℝ) - 1 ≤ 4 * (T : ℝ) := by
            have : (treeLeaves T : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast treeLeaves_le_two_mul hT
            linarith
          have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          have hge1 : 1 ≤ 2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T :=
            (one_le_div hδ).mpr (by nlinarith [deltaSchedule_le_one hT])
          rw [abs_of_nonneg (Real.log_nonneg hge1)]
          refine Real.log_le_log (by positivity) ?_
          rw [show 8 * (K : ℝ) * (T : ℝ) = 2 * (K : ℝ) * (4 * (T : ℝ)) by ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_hi (by positivity)) hδ.le)
  have hth2 : IsSubpoly (fun T : ℕ ↦ (treeHeight T : ℝ) ^ 2 / ε) := by
    have heq : (fun T : ℕ ↦ (treeHeight T : ℝ) ^ 2 / ε) =
        fun T ↦ (1 / ε) * ((treeHeight T : ℝ) * (treeHeight T : ℝ)) := by ext T; ring
    rw [heq]
    exact (isSubpoly_treeHeight.mul isSubpoly_treeHeight).const_mul (1 / ε)
  exact (hth2.mul hlog_sub).add (isSubpoly_const 1)

private lemma sum_Icc_rpow_neg_le {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-β) ≤ (T : ℝ) ^ (1 - β) / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp [Real.zero_rpow h1β.ne']
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
  have hstep : ∀ k : ℕ,
      (1 - β) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-β) ≤
        (((k + 1 : ℕ) : ℝ) + 1) ^ (1 - β) - ((k : ℝ) + 1) ^ (1 - β) := fun k ↦ by
    set a := (k : ℝ) + 1
    have ha : 1 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = a + 1 := by dsimp only [a]; push_cast; ring
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - β)) (Set.Icc a (a + 1)) := fun x hx ↦
      (Real.hasDerivAt_rpow_const (p := 1 - β)
        (Or.inl (by linarith [hx.1] : x ≠ 0))).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a (a + 1),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - β)) ((1 - β) * x ^ (-β)) x := fun x hx ↦ by
      simpa [show 1 - β - 1 = -β by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl (by linarith [hx.1] : x ≠ 0))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - β))
      (fun x : ℝ ↦ (1 - β) * x ^ (-β)) (by linarith) hcont hderiv
    have hc_ge : (a + 1) ^ (-β) ≤ c ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) hc.2.le (neg_nonpos.mpr hβ.1.le)
    have hdiff : (a + 1) ^ (1 - β) - a ^ (1 - β) = (1 - β) * c ^ (-β) := by
      have : (a + 1) - a = 1 := by ring
      rw [this, div_one] at hslope
      exact hslope.symm
    rw [hcast, hdiff]
    exact mul_le_mul_of_nonneg_left hc_ge h1β.le
  have hsplit : ∑ t ∈ Finset.Icc 1 (m + 1), (t : ℝ) ^ (-β) =
      1 + ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-β) := by
    have hbij : ∑ t ∈ Finset.Icc 1 (m + 1), (t : ℝ) ^ (-β) =
        ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ (-β) :=
      Finset.sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun t₁ ht₁ t₂ ht₂ h ↦ by
          have := (Finset.mem_Icc.mp ht₁).1; have := (Finset.mem_Icc.mp ht₂).1; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel _ _⟩)
        (fun t ht ↦ by
          have ht1 := (Finset.mem_Icc.mp ht).1
          rw [show ((t - 1 : ℕ) : ℝ) + 1 = ((t - 1 + 1 : ℕ) : ℝ) by push_cast; rfl,
            Nat.sub_add_cancel ht1])
    rw [hbij, Finset.sum_range_succ']
    simp [add_comm]
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - β)) m
  have htail : (1 - β) * ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-β) ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1 := by
    calc (1 - β) * ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-β)
        = ∑ k ∈ Finset.range m, (1 - β) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-β) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range m,
            ((((k + 1 : ℕ) : ℝ) + 1) ^ (1 - β) - ((k : ℝ) + 1) ^ (1 - β)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ((m : ℝ) + 1) ^ (1 - β) - 1 := by simpa using htel
      _ = ((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1 := by push_cast; rfl
  rw [hsplit, le_div_iff₀ h1β]
  nlinarith [hβ.1]

/-! ### 2. Post-Burn-In Mean-Deviation Decay, Exploration Decay, and Threshold Sublinearity -/

private lemma estRadius_rpow_le_of_four_le {K : ℕ} (hK : 2 ≤ K) {ε α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {T s : ℕ} (hs : 4 ≤ s) :
    estRadius K ε T (((s : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α))) (deltaSchedule T) ≤
      Real.sqrt (2 * (K : ℝ) * (1 - α) *
          |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) *
        (s : ℝ) ^ (-((1 - α) / 2)) +
      (4 * (K : ℝ) * (1 - α)) *
        (|(((treeHeight T : ℝ) ^ 2 / ε) *
            Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1)| + 1) *
        (s : ℝ) ^ (-(1 - α)) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have htwo_le : (2 : ℝ) ≤ (s : ℝ) ^ (1 - α) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ (4 : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
      _ ≤ (s : ℝ) ^ (1 - α) := Real.rpow_le_rpow (by norm_num) (Nat.ofNat_le_cast.mpr hs) h1α.le
  set x := ((s : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α))
  have hx_lo : (s : ℝ) ^ (1 - α) / (4 * (K : ℝ) * (1 - α)) ≤ x := by
    have hnum : (s : ℝ) ^ (1 - α) / 2 ≤ (s : ℝ) ^ (1 - α) - 1 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum
      (show (0 : ℝ) ≤ 2 * (K : ℝ) * (1 - α) by positivity)
    have hid : (s : ℝ) ^ (1 - α) / 2 / (2 * (K : ℝ) * (1 - α)) =
        (s : ℝ) ^ (1 - α) / (4 * (K : ℝ) * (1 - α)) := by
      field_simp [hK_pos.ne', h1α.ne']; ring
    dsimp only [x]
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hinv_x : 1 / x ≤ (4 * (K : ℝ) * (1 - α)) * (s : ℝ) ^ (-(1 - α)) := by
    have hpos_lo : 0 < (s : ℝ) ^ (1 - α) / (4 * (K : ℝ) * (1 - α)) := by positivity
    calc 1 / x
        ≤ 1 / ((s : ℝ) ^ (1 - α) / (4 * (K : ℝ) * (1 - α))) :=
          one_div_le_one_div_of_le hpos_lo hx_lo
      _ = (4 * (K : ℝ) * (1 - α)) * ((s : ℝ) ^ (1 - α))⁻¹ := by
          rw [one_div_div, div_eq_mul_inv]
      _ = (4 * (K : ℝ) * (1 - α)) * (s : ℝ) ^ (-(1 - α)) := by
          rw [← Real.rpow_neg hs_pos.le]
  have h1 : Real.sqrt (Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (x + 1))) ≤
      Real.sqrt (2 * (K : ℝ) * (1 - α) *
          |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) *
        (s : ℝ) ^ (-((1 - α) / 2)) := by
    have hden : 2 * x ≤ 2 * (x + 1) := by linarith
    have hq : Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (x + 1)) ≤
        (2 * (K : ℝ) * (1 - α) * |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) *
          ((s : ℝ) ^ (-((1 - α) / 2))) ^ 2 := by
      have hsq_s : ((s : ℝ) ^ (-((1 - α) / 2))) ^ 2 = (s : ℝ) ^ (-(1 - α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
        congr 1; push_cast; ring
      rw [hsq_s]
      calc Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (x + 1))
          ≤ |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)| / (2 * (x + 1)) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)| / (2 * x) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
        _ = (|Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)| / 2) * (1 / x) := by ring
        _ ≤ (|Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)| / 2) *
              ((4 * (K : ℝ) * (1 - α)) * (s : ℝ) ^ (-(1 - α))) :=
            mul_le_mul_of_nonneg_left hinv_x (by positivity)
        _ = (2 * (K : ℝ) * (1 - α) * |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) *
              (s : ℝ) ^ (-(1 - α)) := by ring
    exact (Real.sqrt_le_sqrt hq).trans_eq
      (by rw [Real.sqrt_mul (by positivity),
            Real.sqrt_sq (Real.rpow_nonneg hs_pos.le _)])
  set L_num := ((treeHeight T : ℝ) ^ 2 / ε) *
    Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1
  have h2 : L_num / (x + 1) + 1 / (x + 2) ≤ (|L_num| + 1) * (1 / x) := by
    have ha : L_num / (x + 1) ≤ |L_num| / x :=
      (div_le_div_of_nonneg_right (le_abs_self L_num) (by positivity)).trans
        (div_le_div_of_nonneg_left (abs_nonneg L_num) hx_pos (by linarith))
    have hb : 1 / (x + 2) ≤ 1 / x :=
      div_le_div_of_nonneg_left zero_le_one hx_pos (by linarith)
    linarith [show |L_num| / x + 1 / x = (|L_num| + 1) * (1 / x) by ring]
  have h2' : (|L_num| + 1) * (1 / x) ≤
      (4 * (K : ℝ) * (1 - α)) * (|L_num| + 1) * (s : ℝ) ^ (-(1 - α)) :=
    (mul_le_mul_of_nonneg_left hinv_x (by positivity)).trans_eq (by ring)
  rw [estRadius_def, rhoRadius_def]
  linarith

/-- Along any trajectory sequence eventually belonging to `goodEvent1 ∩ goodEvent3` under the
schedule $\delta_T = 1 / T^3$, the post-burn-in average mean estimation error
$\frac{1}{T} \sum_{t = T_6(T, \delta_T)}^T \Delta_t$ converges to $0$ as $T \to \infty$. -/
theorem tendsto_avg_meanEstDev_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ)
    (ω_seq : (T : ℕ) → AoPriRun K T)
    (hω : ∀ᶠ T in atTop,
      ω_seq T ∈ goodEvent1 K ε θ_star T (deltaSchedule T) ∩
        goodEvent3 K ε α T (deltaSchedule T)) :
    Tendsto (fun T : ℕ ↦
      (1 / (T : ℝ)) *
        ∑ t ∈ Finset.Icc (thresholdT6 K ε α θ_star T (deltaSchedule T)) T,
          meanEstDev θ_star (ω_seq T) t)
      atTop (𝓝 0) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hβ1 : (1 - α) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hα.1]⟩
  have hβ2 : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1α, by linarith [hα.1]⟩
  let C₁ (T : ℕ) : ℝ := Real.sqrt (2 * (K : ℝ) * (1 - α) *
    |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|)
  let C₂ (T : ℕ) : ℝ := (4 * (K : ℝ) * (1 - α)) *
    (|(((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1)| + 1)
  have hC1_sub : IsSubpoly C₁ := by
    have hinside : IsSubpoly (fun T : ℕ ↦
        2 * (K : ℝ) * (1 - α) * |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) :=
      (isSubpoly_log_mul_deltaSchedule (c := 4 * (K : ℝ)) (by positivity)).abs.const_mul _
    have heq : C₁ = fun T : ℕ ↦ (2 * (K : ℝ) * (1 - α) *
        |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) ^ (1 / 2 : ℝ) := by
      ext T; exact Real.sqrt_eq_rpow _
    rw [heq]
    exact hinside.rpow_of_eventually_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (by norm_num)
  have hC2_sub : IsSubpoly C₂ :=
    ((isSubpoly_laplaceNumer hK ε).abs.add (isSubpoly_const 1)).const_mul
      (4 * (K : ℝ) * (1 - α))
  have hup : Tendsto (fun T : ℕ ↦
      (C₁ T / (1 - (1 - α) / 2)) * (T : ℝ) ^ (-((1 - α) / 2)) +
        (C₂ T / α) * (T : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ ↦
        (C₁ T / (1 - (1 - α) / 2)) * (T : ℝ) ^ (-((1 - α) / 2))) atTop (𝓝 0) :=
      ((hC1_sub.const_mul (1 / (1 - (1 - α) / 2))).tendsto_mul_rpow_neg_zero hβ1.1).congr
        fun T ↦ by ring
    have h2 : Tendsto (fun T : ℕ ↦
        (C₂ T / α) * (T : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
      ((hC2_sub.const_mul (1 / α)).tendsto_mul_rpow_neg_zero hβ2.1).congr fun T ↦ by ring
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.Eventually.of_forall fun T ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ meanEstDev_nonneg θ_star (ω_seq T) t)) ?_
  filter_upwards [eventually_ge_atTop 1, hω] with T hT hωT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set T6 := thresholdT6 K ε α θ_star T (deltaSchedule T)
  have hT6_ge5 : 5 ≤ T6 := by
    have := four_le_thresholdT3 K α T (deltaSchedule T)
    have := thresholdT3_lt_thresholdT6 K ε α θ_star T (deltaSchedule T)
    omega
  have hsum_shift : ∀ β : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 →
      (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc T6 T, ((t - 1 : ℕ) : ℝ) ^ (-β)) ≤
        (T : ℝ) ^ (-β) / (1 - β) := fun β hβ ↦ by
    have hinj : Set.InjOn (fun x : ℕ ↦ x - 1) ↑(Finset.Icc T6 T) := fun t₁ ht₁ t₂ ht₂ h ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at ht₁ ht₂
      dsimp only at h
      omega
    have hsub : (Finset.Icc T6 T).image (fun x : ℕ ↦ x - 1) ⊆ Finset.Icc 1 T := fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_le : ∑ t ∈ Finset.Icc T6 T, ((t - 1 : ℕ) : ℝ) ^ (-β) ≤
        (T : ℝ) ^ (1 - β) / (1 - β) := by
      rw [← Finset.sum_image (f := fun s : ℕ ↦ (s : ℝ) ^ (-β)) hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun s _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) (-β)).trans (sum_Icc_rpow_neg_le hβ T)
    calc (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc T6 T, ((t - 1 : ℕ) : ℝ) ^ (-β))
        ≤ (1 / (T : ℝ)) * ((T : ℝ) ^ (1 - β) / (1 - β)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (1 - β)) / (1 - β) := by
          rw [Real.rpow_neg hT_pos.le, Real.rpow_one]; ring
      _ = (T : ℝ) ^ (-β) / (1 - β) := by
          rw [← Real.rpow_add hT_pos, show (-1 : ℝ) + (1 - β) = -β by ring]
  have hterm : ∀ t ∈ Finset.Icc T6 T,
      meanEstDev θ_star (ω_seq T) t ≤
        C₁ T * ((t - 1 : ℕ) : ℝ) ^ (-((1 - α) / 2)) +
          C₂ T * ((t - 1 : ℕ) : ℝ) ^ (-(1 - α)) := fun t ht ↦ by
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    have hs_t3 : t - 1 ∈ Set.Icc (thresholdT3 K α T (deltaSchedule T)) T := by
      have := thresholdT3_lt_thresholdT6 K ε α θ_star T (deltaSchedule T)
      exact ⟨by omega, by omega⟩
    have hs4 : 4 ≤ t - 1 := (four_le_thresholdT3 K α T (deltaSchedule T)).trans hs_t3.1
    rw [meanEstDev_def]
    refine Finset.sup'_le _ _ fun a _ ↦ ?_
    exact (abs_runPrivMean_sub_le_of_goodEvent1_inter_goodEvent3 hK hε hα (deltaSchedule_pos hT)
      (deltaSchedule_le_one hT) hωT hs_t3 a).trans
      (estRadius_rpow_le_of_four_le hK hα (T := T) hs4)
  have h1 := hsum_shift ((1 - α) / 2) hβ1
  have h2 := hsum_shift (1 - α) hβ2
  rw [show 1 - (1 - α) = α by ring] at h2
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star (ω_seq T) t
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc T6 T,
          (C₁ T * ((t - 1 : ℕ) : ℝ) ^ (-((1 - α) / 2)) +
            C₂ T * ((t - 1 : ℕ) : ℝ) ^ (-(1 - α))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = C₁ T * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc T6 T, ((t - 1 : ℕ) : ℝ) ^ (-((1 - α) / 2))) +
          C₂ T * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc T6 T, ((t - 1 : ℕ) : ℝ) ^ (-(1 - α))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ C₁ T * ((T : ℝ) ^ (-((1 - α) / 2)) / (1 - (1 - α) / 2)) +
          C₂ T * ((T : ℝ) ^ (-(1 - α)) / α) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (by dsimp only [C₂]; positivity))
    _ = (C₁ T / (1 - (1 - α) / 2)) * (T : ℝ) ^ (-((1 - α) / 2)) +
          (C₂ T / α) * (T : ℝ) ^ (-(1 - α)) := by ring

/-- For $\alpha \in (0, 1 / 2)$, the Cesàro average of the forced-exploration weights
$\frac{1}{T} \sum_{t = 1}^T \gamma_t$ converges to $0$ as $T \to \infty$. -/
theorem tendsto_avg_explorationGamma_zero {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, explorationGamma α t)
      atTop (𝓝 0) := by
  have hβ : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have hup : Tendsto (fun T : ℕ ↦ (1 / (1 - α)) * (T : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα.1).comp tendsto_natCast_atTop_atTop).const_mul
      (1 / (1 - α))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.Eventually.of_forall fun T ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ (explorationGamma_mem_Icc α t).1)) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_eq : ∑ t ∈ Finset.Icc 1 T, explorationGamma α t =
      ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-α) :=
    Finset.sum_congr rfl fun t ht ↦ explorationGamma_eq_rpow hα.1.le (Finset.mem_Icc.mp ht).1
  rw [hsum_eq]
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-α)
      ≤ (1 / (T : ℝ)) * ((T : ℝ) ^ (1 - α) / (1 - α)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hβ T) (by positivity)
    _ = (1 / (1 - α)) * ((T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (1 - α)) := by
        rw [Real.rpow_neg hT_pos.le, Real.rpow_one]; ring
    _ = (1 / (1 - α)) * (T : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hT_pos, show (-1 : ℝ) + (1 - α) = -α by ring]

private lemma isSubpoly_thresholdT3 {K : ℕ} (hK : 2 ≤ K) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsSubpoly (fun T : ℕ ↦ (thresholdT3 K α T (deltaSchedule T) : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12α : 0 < 1 - 2 * α := by linarith [hα.2]
  have hbase : IsSubpoly (fun T : ℕ ↦
      8 * (K : ℝ) ^ 2 * (1 - α) ^ 2 * Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T)) :=
    (isSubpoly_log_mul_deltaSchedule (c := 2 * (K : ℝ)) (by positivity)).const_mul _
  have hnn : ∀ᶠ T : ℕ in atTop,
      0 ≤ 8 * (K : ℝ) ^ 2 * (1 - α) ^ 2 *
        Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    have hlog : 0 ≤ Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T) :=
      Real.log_nonneg ((one_le_div (deltaSchedule_pos hT)).mpr
        (by nlinarith [deltaSchedule_le_one hT]))
    positivity
  have heq : (fun T : ℕ ↦ (thresholdT3 K α T (deltaSchedule T) : ℝ)) = fun T : ℕ ↦
      max 4 (⌈(8 * (K : ℝ) ^ 2 * (1 - α) ^ 2 *
        Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T)) ^ (1 / (1 - 2 * α))⌉₊ : ℝ) := by
    ext T; rw [thresholdT3_def, Nat.cast_max, Nat.cast_ofNat]
  rw [heq]
  exact (isSubpoly_const 4).max
    (hbase.rpow_of_eventually_nonneg hnn (one_div_pos.mpr h12α)).natCeil

private lemma isSubpoly_thresholdN4 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ)
    (θ_star : Fin K → ℝ) :
    IsSubpoly (fun T : ℕ ↦ (thresholdN4 K ε θ_star T (deltaSchedule T) : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : IsSubpoly (fun T : ℕ ↦
      (⌈72 / (minGap θ_star) ^ 2 *
        Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)⌉₊ : ℝ)) :=
    ((isSubpoly_log_mul_deltaSchedule (c := 4 * (K : ℝ)) (by positivity)).const_mul _).natCeil
  have ht2 : IsSubpoly (fun T : ℕ ↦
      (⌈12 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
        minGap θ_star⌉₊ : ℝ)) := by
    have heq : (fun T : ℕ ↦ 12 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
          minGap θ_star) =
        fun T : ℕ ↦ (12 / minGap θ_star) * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) := by
      ext T; ring
    rw [show (fun T : ℕ ↦ (⌈12 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
        minGap θ_star⌉₊ : ℝ)) = fun T : ℕ ↦
        (⌈(12 / minGap θ_star) * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1)⌉₊ : ℝ) from
      congrArg (fun g ↦ fun T : ℕ ↦ (⌈g T⌉₊ : ℝ)) heq]
    exact ((isSubpoly_laplaceNumer hK ε).const_mul (12 / minGap θ_star)).natCeil
  have ht3 : IsSubpoly (fun _ : ℕ ↦ (⌈12 / minGap θ_star⌉₊ : ℝ)) := isSubpoly_const _
  have heq : (fun T : ℕ ↦ (thresholdN4 K ε θ_star T (deltaSchedule T) : ℝ)) = fun T : ℕ ↦
      max (⌈72 / (minGap θ_star) ^ 2 *
          Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)⌉₊ : ℝ)
        (max (⌈12 * (((treeHeight T : ℝ) ^ 2 / ε) *
              Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
            minGap θ_star⌉₊ : ℝ)
          (⌈12 / minGap θ_star⌉₊ : ℝ)) := by
    ext T; rw [thresholdN4_def, Nat.cast_max, Nat.cast_max]
  rw [heq]
  exact ht1.max (ht2.max ht3)

private lemma isSubpoly_thresholdT4 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    IsSubpoly (fun T : ℕ ↦ (thresholdT4 K ε α θ_star T (deltaSchedule T) : ℝ)) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hbase : IsSubpoly (fun T : ℕ ↦
      1 + 2 * (K : ℝ) * (1 - α) * (thresholdN4 K ε θ_star T (deltaSchedule T) : ℝ)) :=
    (isSubpoly_const 1).add
      ((isSubpoly_thresholdN4 hK ε θ_star).const_mul (2 * (K : ℝ) * (1 - α)))
  have hnn : ∀ᶠ T : ℕ in atTop,
      0 ≤ 1 + 2 * (K : ℝ) * (1 - α) * (thresholdN4 K ε θ_star T (deltaSchedule T) : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ by positivity
  have heq : (fun T : ℕ ↦ (thresholdT4 K ε α θ_star T (deltaSchedule T) : ℝ)) = fun T : ℕ ↦
      max (thresholdT3 K α T (deltaSchedule T) : ℝ)
        (⌈(1 + 2 * (K : ℝ) * (1 - α) * (thresholdN4 K ε θ_star T (deltaSchedule T) : ℝ)) ^
          (1 / (1 - α))⌉₊ : ℝ) := by
    ext T; rw [thresholdT4_def, Nat.cast_max]
  rw [heq]
  exact (isSubpoly_thresholdT3 hK hα).max
    (hbase.rpow_of_eventually_nonneg hnn (one_div_pos.mpr h1α)).natCeil

private lemma isSubpoly_thresholdN5 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ)
    (θ_star : Fin K → ℝ) :
    IsSubpoly (fun T : ℕ ↦ (thresholdN5 K ε θ_star T (deltaSchedule T) : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : IsSubpoly (fun T : ℕ ↦
      (⌈9 / (2 * (marginXi θ_star) ^ 2) *
        Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)⌉₊ : ℝ)) :=
    ((isSubpoly_log_mul_deltaSchedule (c := 4 * (K : ℝ)) (by positivity)).const_mul _).natCeil
  have ht2 : IsSubpoly (fun T : ℕ ↦
      (⌈3 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
        marginXi θ_star⌉₊ : ℝ)) := by
    have heq : (fun T : ℕ ↦ 3 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
          marginXi θ_star) =
        fun T : ℕ ↦ (3 / marginXi θ_star) * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) := by
      ext T; ring
    rw [show (fun T : ℕ ↦ (⌈3 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
        marginXi θ_star⌉₊ : ℝ)) = fun T : ℕ ↦
        (⌈(3 / marginXi θ_star) * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1)⌉₊ : ℝ) from
      congrArg (fun g ↦ fun T : ℕ ↦ (⌈g T⌉₊ : ℝ)) heq]
    exact ((isSubpoly_laplaceNumer hK ε).const_mul (3 / marginXi θ_star)).natCeil
  have ht3 : IsSubpoly (fun _ : ℕ ↦ (⌈3 / marginXi θ_star⌉₊ : ℝ)) := isSubpoly_const _
  have heq : (fun T : ℕ ↦ (thresholdN5 K ε θ_star T (deltaSchedule T) : ℝ)) = fun T : ℕ ↦
      max (⌈9 / (2 * (marginXi θ_star) ^ 2) *
          Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)⌉₊ : ℝ)
        (max (⌈3 * (((treeHeight T : ℝ) ^ 2 / ε) *
              Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1) /
            marginXi θ_star⌉₊ : ℝ)
          (⌈3 / marginXi θ_star⌉₊ : ℝ)) := by
    ext T; rw [thresholdN5_def, Nat.cast_max, Nat.cast_max]
  rw [heq]
  exact ht1.max (ht2.max ht3)

private lemma isSubpoly_thresholdT5 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    IsSubpoly (fun T : ℕ ↦ (thresholdT5 K ε α θ_star T (deltaSchedule T) : ℝ)) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hbase : IsSubpoly (fun T : ℕ ↦
      1 + 2 * (K : ℝ) * (1 - α) * (thresholdN5 K ε θ_star T (deltaSchedule T) : ℝ)) :=
    (isSubpoly_const 1).add
      ((isSubpoly_thresholdN5 hK ε θ_star).const_mul (2 * (K : ℝ) * (1 - α)))
  have hnn : ∀ᶠ T : ℕ in atTop,
      0 ≤ 1 + 2 * (K : ℝ) * (1 - α) * (thresholdN5 K ε θ_star T (deltaSchedule T) : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ by positivity
  have heq : (fun T : ℕ ↦ (thresholdT5 K ε α θ_star T (deltaSchedule T) : ℝ)) = fun T : ℕ ↦
      max (thresholdT3 K α T (deltaSchedule T) : ℝ)
        (⌈(1 + 2 * (K : ℝ) * (1 - α) * (thresholdN5 K ε θ_star T (deltaSchedule T) : ℝ)) ^
          (1 / (1 - α))⌉₊ : ℝ) := by
    ext T; rw [thresholdT5_def, Nat.cast_max]
  rw [heq]
  exact (isSubpoly_thresholdT3 hK hα).max
    (hbase.rpow_of_eventually_nonneg hnn (one_div_pos.mpr h1α)).natCeil

private lemma isSubpoly_thresholdT6 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    IsSubpoly (fun T : ℕ ↦ (thresholdT6 K ε α θ_star T (deltaSchedule T) : ℝ)) := by
  have heq : (fun T : ℕ ↦ (thresholdT6 K ε α θ_star T (deltaSchedule T) : ℝ)) = fun T : ℕ ↦
      max (thresholdT4 K ε α θ_star T (deltaSchedule T) : ℝ)
        (thresholdT5 K ε α θ_star T (deltaSchedule T) : ℝ) + 1 := by
    ext T; rw [thresholdT6_def, Nat.cast_add, Nat.cast_max, Nat.cast_one]
  rw [heq]
  exact ((isSubpoly_thresholdT4 hK ε hα θ_star).max
    (isSubpoly_thresholdT5 hK ε hα θ_star)).add (isSubpoly_const 1)

/-- Sublinearity `thresholdT3 K α T (deltaSchedule T) / T → 0` for $K \ge 2$ and
$\alpha \in (0, 1 / 2)$. -/
theorem tendsto_thresholdT3_div_zero {K : ℕ} (hK : 2 ≤ K) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun T : ℕ ↦ (thresholdT3 K α T (deltaSchedule T) : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
  (isSubpoly_thresholdT3 hK hα).tendsto_div_zero

/-- Sublinearity `thresholdT4 K ε α θ_star T (deltaSchedule T) / T → 0` as $T \to \infty$ for
$K \ge 2$ and $\alpha \in (0, 1 / 2)$. -/
theorem tendsto_thresholdT4_div_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    Tendsto (fun T : ℕ ↦ (thresholdT4 K ε α θ_star T (deltaSchedule T) : ℝ) / (T : ℝ))
      atTop (𝓝 0) :=
  (isSubpoly_thresholdT4 hK ε hα θ_star).tendsto_div_zero

/-- Sublinearity `thresholdT5 K ε α θ_star T (deltaSchedule T) / T → 0` as $T \to \infty$ for
$K \ge 2$ and $\alpha \in (0, 1 / 2)$. -/
theorem tendsto_thresholdT5_div_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    Tendsto (fun T : ℕ ↦ (thresholdT5 K ε α θ_star T (deltaSchedule T) : ℝ) / (T : ℝ))
      atTop (𝓝 0) :=
  (isSubpoly_thresholdT5 hK ε hα θ_star).tendsto_div_zero

/-- Sublinearity `thresholdT6 K ε α θ_star T (deltaSchedule T) / T → 0` as $T \to \infty$ for
$K \ge 2$ and $\alpha \in (0, 1 / 2)$. -/
theorem tendsto_thresholdT6_div_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    Tendsto (fun T : ℕ ↦ (thresholdT6 K ε α θ_star T (deltaSchedule T) : ℝ) / (T : ℝ))
      atTop (𝓝 0) :=
  (isSubpoly_thresholdT6 hK ε hα θ_star).tendsto_div_zero

/-- Eventually $T_6(T, \delta_T) \le T$ as $T \to \infty$ for $K \ge 2$ and
$\alpha \in (0, 1 / 2)$. -/
theorem eventually_thresholdT6_le {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    ∀ᶠ T in atTop, thresholdT6 K ε α θ_star T (deltaSchedule T) ≤ T := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_thresholdT6_div_zero hK ε hα θ_star).eventually (gt_mem_nhds zero_lt_one)]
    with T hT hlt
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  exact (Nat.cast_lt.mp ((div_lt_one hT_pos).mp hlt)).le

/-- Eventually $T_5(T, \delta_T) \le T$ as $T \to \infty$ for $K \ge 2$ and
$\alpha \in (0, 1 / 2)$. -/
theorem eventually_thresholdT5_le {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (θ_star : Fin K → ℝ) :
    ∀ᶠ T in atTop, thresholdT5 K ε α θ_star T (deltaSchedule T) ≤ T := by
  filter_upwards [eventually_thresholdT6_le hK ε hα θ_star] with T hT
  exact (thresholdT5_lt_thresholdT6 K ε α θ_star T (deltaSchedule T)).le.trans hT

/-- Convergence $\varepsilon K \sqrt{\frac{\log(2 K T / \delta_T)}{2 T}} \to 0$ as
$T \to \infty$. -/
theorem tendsto_azumaTerm_zero (K : ℕ) (ε : ℝ) :
    Tendsto (fun T : ℕ ↦
      ε * (K : ℝ) *
        Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (T : ℝ))))
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp
  · have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hdiv : Tendsto (fun T : ℕ ↦
        Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (T : ℝ))) atTop (𝓝 0) :=
      (((isSubpoly_log_mul_deltaSchedule (c := 2 * (K : ℝ)) (by positivity)).const_mul
        (1 / 2)).tendsto_div_zero).congr fun T ↦ by ring
    have hsqrt : Tendsto (fun T : ℕ ↦
        Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (T : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    simpa using hsqrt.const_mul (ε * (K : ℝ))

/-! ### 3. Deterministic Decay of `estRadius` and `eps5` -/

/-- Deterministic decay $r_T\bigl(\frac{T^{1 - \alpha} - 1}{2 K (1 - \alpha)}, \delta_T\bigr) \to
0$ as $T \to \infty$ for $K \ge 2$, $\varepsilon > 0$, and $\alpha \in (0, 1 / 2)$. -/
theorem tendsto_estRadius_deltaSchedule_zero {K : ℕ} (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun T : ℕ ↦
      estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α))) (deltaSchedule T))
      atTop (𝓝 0) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1α : 0 < 1 - α := by linarith [hα.2]
  let C₁ (T : ℕ) : ℝ := Real.sqrt (2 * (K : ℝ) * (1 - α) *
    |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|)
  let C₂ (T : ℕ) : ℝ := (4 * (K : ℝ) * (1 - α)) *
    (|(((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / deltaSchedule T) + 1)| + 1)
  have hC1_sub : IsSubpoly C₁ := by
    have hinside : IsSubpoly (fun T : ℕ ↦
        2 * (K : ℝ) * (1 - α) * |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) :=
      (isSubpoly_log_mul_deltaSchedule (c := 4 * (K : ℝ)) (by positivity)).abs.const_mul _
    have heq : C₁ = fun T : ℕ ↦ (2 * (K : ℝ) * (1 - α) *
        |Real.log (4 * (K : ℝ) * (T : ℝ) / deltaSchedule T)|) ^ (1 / 2 : ℝ) := by
      ext T; exact Real.sqrt_eq_rpow _
    rw [heq]
    exact hinside.rpow_of_eventually_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (by norm_num)
  have hC2_sub : IsSubpoly C₂ :=
    ((isSubpoly_laplaceNumer hK ε).abs.add (isSubpoly_const 1)).const_mul
      (4 * (K : ℝ) * (1 - α))
  have hup : Tendsto (fun T : ℕ ↦
      C₁ T * (T : ℝ) ^ (-((1 - α) / 2)) + C₂ T * (T : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    simpa using (hC1_sub.tendsto_mul_rpow_neg_zero (by linarith : 0 < (1 - α) / 2)).add
      (hC2_sub.tendsto_mul_rpow_neg_zero h1α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hx_nn : 0 ≤ ((T : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α)) := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (1 - α) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hT) h1α.le
      exact div_nonneg (by linarith) (by positivity)
    exact estRadius_nonneg hK hε T hx_nn (deltaSchedule_pos hT) (deltaSchedule_le_one hT)
  · filter_upwards [eventually_ge_atTop 4] with T hT4
    exact estRadius_rpow_le_of_four_le hK hα (T := T) hT4

/-- Deterministic convergence $\varepsilon_{5, T} \to 0$ as $T \to \infty$ for $K \ge 2$,
$\varepsilon > 0$, $\alpha \in (0, 1 / 2)$, and $\theta^* \in \Theta$. -/
theorem tendsto_eps5_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) :
    Tendsto (fun T : ℕ ↦ eps5 K ε α θ_star T) atTop (𝓝 0) := by
  have hup : Tendsto (fun T : ℕ ↦
      2 * lipschitzConst θ_star *
        estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α))) (deltaSchedule T))
      atTop (𝓝 0) := by
    simpa using (tendsto_estRadius_deltaSchedule_zero hK hε hα).const_mul
      (2 * lipschitzConst θ_star)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact eps5_nonneg hK hε hα hθ hT
  · exact Filter.Eventually.of_forall fun T ↦ (eps5_def K ε α θ_star T).le

end Papers.arxiv_2610_04600
