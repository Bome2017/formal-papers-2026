module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15468.MultiObserver
public import Papers.arxiv_2608_15468.NormalForm
public import Papers.arxiv_2608_15468.OutputFeedbackExistence
public import Papers.arxiv_2608_15468.StateFeedbackSMC

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.DifferentialInclusion
import PaperLib.Analysis.ODE.HurwitzISS
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Bounded Continuous Non-Lipschitz `(A2)` Counterexamples

Counterexamples demonstrating the necessity of uniform Lipschitz/derivative regularity on the
disturbance `d(t)` beyond uniform boundedness in Assumption `(A2)` (`|d(t)| ≤ 2`, continuous on
`ℝ`) for the benchmark plant of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `nonLipDisturbance`, `nonLipDisturbance_def`, `nonLipDisturbance_abs_le`,
  `continuous_nonLipDisturbance`, `nonLipDisturbance_not_uniformLipschitz`: continuous uniformly
  bounded (`|d(t)| ≤ 2`) disturbance on `ℝ` with slopes `2^(k + 4)` on
  `[2k, 2k + 2^(-(k+2))]` and `[2k + 1, 2k + 1 + 2^(-(k+2))]`.
* `nonLipDisturbance_eq22_counterexample`: open-loop counterexample refuting the `O(ε)` bound of
  Section 4.1, eq. `(22)` on `η = 0`, `y = 0`, `ηHat = η`, and `yHat 0 = y 0`
  even though `nonLipDisturbance` is continuous and uniformly bounded (`|d(t)| ≤ 2`).
* `nonLipDisturbance_closedLoop_counterexample`: closed-loop counterexample showing that for every
  `ε > 0` and `c ∈ Ioo 0 2`, a global Filippov trajectory of `IsOutputFeedbackFilippovSol` exists
  from `(0, 0, 0, 0)` while **every** global closed-loop trajectory fails
  `s(t) → 0 ∧ η(t) → 0 ∧ y(t) → 0`.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 2, Assumption `(A2)`: `nonLipDisturbance`,
  `nonLipDisturbance_abs_le`, `continuous_nonLipDisturbance`,
  `nonLipDisturbance_not_uniformLipschitz`.
- Section 4.1, eq. `(22)`:
  `nonLipDisturbance_eq22_counterexample`.
- Section 4.4 (`Stability Analysis`) and Section 5 (`Simulation Results`):
  `nonLipDisturbance_closedLoop_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Section 5) for why boundedness of `d` alone in
Assumption `(A2)` does not yield eq. `(22)` or closed-loop convergence for
`c ∈ (0, 2)` without uniform Lipschitz/derivative regularity on `d`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Bounded Continuous Non-Lipschitz `(A2)` Counterexample -/

section NonLipschitzDisturbanceCounterexamples

private noncomputable def rampAlpha (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

private lemma rampAlpha_pos (k : ℕ) : 0 < rampAlpha k := by
  dsimp only [rampAlpha]; positivity

private lemma rampAlpha_le_quarter (k : ℕ) : rampAlpha k ≤ 1 / 4 := by
  dsimp only [rampAlpha]
  calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 2 k)
    _ = 1 / 4 := by norm_num

private lemma tendsto_rampAlpha : Tendsto rampAlpha atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact h.comp (tendsto_add_atTop_nat 2)

/-- Continuous uniformly bounded (`|d(t)| ≤ 2`) disturbance on `ℝ` with slopes
`2^(k + 4)` on `[2k, 2k + 2^(-(k+2))]` and `[2k + 1, 2k + 1 + 2^(-(k+2))]`, hence not uniformly
Lipschitz on `[0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def nonLipDisturbance (t : ℝ) : ℝ :=
  if t < 0 then 2
  else
    let n : ℕ := ⌊t⌋₊
    let α : ℝ := (1 / 2 : ℝ) ^ (n / 2 + 2)
    let f : ℝ := t - (n : ℝ)
    if n % 2 = 0 then max (-2) (2 - (4 / α) * f) else min 2 (-2 + (4 / α) * f)

/-- Definitional unfolding of `nonLipDisturbance`. -/
theorem nonLipDisturbance_def (t : ℝ) :
    nonLipDisturbance t =
      if t < 0 then 2
      else
        let n : ℕ := ⌊t⌋₊
        let α : ℝ := (1 / 2 : ℝ) ^ (n / 2 + 2)
        let f : ℝ := t - (n : ℝ)
        if n % 2 = 0 then max (-2) (2 - (4 / α) * f) else min 2 (-2 + (4 / α) * f) := by
  unfold nonLipDisturbance; rfl

/-- Pointwise uniform bound `|nonLipDisturbance t| ≤ 2` for all `t : ℝ`. -/
theorem nonLipDisturbance_abs_le (t : ℝ) : |nonLipDisturbance t| ≤ 2 := by
  rw [nonLipDisturbance_def]
  rcases lt_or_ge t 0 with ht | ht
  · rw [ite_eq_left ht]; norm_num
  · rw [ite_eq_right (not_lt.mpr ht)]
    dsimp only
    set n : ℕ := ⌊t⌋₊
    set α : ℝ := (1 / 2 : ℝ) ^ (n / 2 + 2)
    set f : ℝ := t - (n : ℝ)
    have hfn : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le ht)
    have hα : 0 < α := by dsimp only [α]; positivity
    have hmul : 0 ≤ (4 / α) * f := by positivity
    split_ifs
    · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    · exact abs_le.mpr ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

private lemma nonLipDisturbance_isUniformlyBoundedFrom (t₀ : ℝ) :
    IsUniformlyBoundedFrom t₀ nonLipDisturbance :=
  (isUniformlyBoundedFrom_iff ..).2 ⟨2, by norm_num, fun t _ ↦ nonLipDisturbance_abs_le t⟩

private lemma nonLipDisturbance_eq_Iic_zero {t : ℝ} (ht : t ≤ 0) :
    nonLipDisturbance t = 2 := by
  rw [nonLipDisturbance_def]
  rcases lt_or_eq_of_le ht with ht0 | rfl
  · rw [ite_eq_left ht0]
  · simp

private lemma nonLipDisturbance_eq_even_Icc {k : ℕ} {t : ℝ}
    (ht₁ : (2 * k : ℝ) ≤ t) (ht₂ : t ≤ 2 * k + 1) :
    nonLipDisturbance t = max (-2) (2 - (4 / rampAlpha k) * (t - 2 * k)) := by
  have h4α : 4 ≤ 4 / rampAlpha k := by
    have hle := rampAlpha_le_quarter k
    have hpos := rampAlpha_pos k
    have : 4 * rampAlpha k ≤ 4 * (1 / 4) := by linarith
    exact (le_div_iff₀ hpos).mpr (by linarith)
  rcases lt_or_eq_of_le ht₂ with ht_lt | rfl
  · have hnn : 0 ≤ t := le_trans (by positivity) ht₁
    have hnot : ¬ t < 0 := not_lt.mpr hnn
    have hfl : ⌊t⌋₊ = 2 * k := (Nat.floor_eq_iff hnn).mpr
      ⟨by exact_mod_cast ht₁, by push_cast; linarith⟩
    rw [nonLipDisturbance_def, ite_eq_right hnot, hfl]
    dsimp only
    have hdiv : (2 * k) / 2 = k := Nat.mul_div_cancel_left k zero_lt_two
    have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
    rw [hdiv, hmod, ite_eq_left rfl]
    dsimp only [rampAlpha]; push_cast; rfl
  · have hnot : ¬ ((2 * k : ℝ) + 1) < 0 := not_lt.mpr (by positivity)
    have hfl : ⌊(2 * k : ℝ) + 1⌋₊ = 2 * k + 1 := by
      have hcast : ((2 * k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_natCast]
    rw [nonLipDisturbance_def, ite_eq_right hnot, hfl]
    dsimp only
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod]
    have hf0 : (2 * k : ℝ) + 1 - ((2 * k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [hf0, mul_zero, add_zero, min_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]
    symm
    exact max_eq_left (by rw [show (2 * (k : ℝ) + 1 - 2 * k) = 1 by ring, mul_one]; linarith)

private lemma nonLipDisturbance_eq_odd_Icc {k : ℕ} {t : ℝ}
    (ht₁ : (2 * k + 1 : ℝ) ≤ t) (ht₂ : t ≤ 2 * k + 2) :
    nonLipDisturbance t = min 2 (-2 + (4 / rampAlpha k) * (t - (2 * k + 1))) := by
  have h4α : 4 ≤ 4 / rampAlpha k := by
    have hle := rampAlpha_le_quarter k
    have hpos := rampAlpha_pos k
    have : 4 * rampAlpha k ≤ 4 * (1 / 4) := by linarith
    exact (le_div_iff₀ hpos).mpr (by linarith)
  rcases lt_or_eq_of_le ht₂ with ht_lt | rfl
  · have hnn : 0 ≤ t := le_trans (by positivity) ht₁
    have hnot : ¬ t < 0 := not_lt.mpr hnn
    have hfl : ⌊t⌋₊ = 2 * k + 1 := (Nat.floor_eq_iff hnn).mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [nonLipDisturbance_def, ite_eq_right hnot, hfl]
    dsimp only
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [hdiv, ite_eq_right hmod]
    dsimp only [rampAlpha]; push_cast; rfl
  · have hnot : ¬ ((2 * k : ℝ) + 2) < 0 := not_lt.mpr (by positivity)
    have hfl : ⌊(2 * k : ℝ) + 2⌋₊ = 2 * (k + 1) := by
      have hcast : ((2 * k : ℝ) + 2) = ((2 * (k + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_natCast]
    rw [nonLipDisturbance_def, ite_eq_right hnot, hfl]
    dsimp only
    have hmod : (2 * (k + 1)) % 2 = 0 := Nat.mul_mod_right 2 (k + 1)
    rw [ite_eq_left hmod]
    have hf0 : (2 * k : ℝ) + 2 - ((2 * (k + 1) : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [hf0, mul_zero, sub_zero, max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]
    symm
    exact min_eq_left (by rw [show (2 * (k : ℝ) + 2 - (2 * k + 1)) = 1 by ring, mul_one]; linarith)

private lemma nonLipDisturbance_eq_neg_two {k : ℕ} {t : ℝ}
    (ht₁ : (2 * k : ℝ) + rampAlpha k ≤ t) (ht₂ : t ≤ 2 * k + 1) :
    nonLipDisturbance t = -2 := by
  rw [nonLipDisturbance_eq_even_Icc (by linarith [(rampAlpha_pos k).le]) ht₂]
  have hmul : 4 ≤ (4 / rampAlpha k) * (t - 2 * k) := by
    have h1 := mul_le_mul_of_nonneg_left (show rampAlpha k ≤ t - 2 * k by linarith)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (rampAlpha_pos k).le)
    rwa [div_mul_cancel₀ _ (rampAlpha_pos k).ne'] at h1
  exact max_eq_left (by linarith)

private lemma nonLipDisturbance_eq_two {k : ℕ} {t : ℝ}
    (ht₁ : (2 * k + 1 : ℝ) + rampAlpha k ≤ t) (ht₂ : t ≤ 2 * k + 2) :
    nonLipDisturbance t = 2 := by
  rw [nonLipDisturbance_eq_odd_Icc (by linarith [(rampAlpha_pos k).le]) ht₂]
  have hmul : 4 ≤ (4 / rampAlpha k) * (t - (2 * k + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left (show rampAlpha k ≤ t - (2 * k + 1) by linarith)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (rampAlpha_pos k).le)
    rwa [div_mul_cancel₀ _ (rampAlpha_pos k).ne'] at h1
  exact min_eq_left (by linarith)

/-- Continuity of `nonLipDisturbance` everywhere on `ℝ`. -/
theorem continuous_nonLipDisturbance : Continuous nonLipDisturbance := by
  have hc_iic : ContinuousOn nonLipDisturbance (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ nonLipDisturbance_eq_Iic_zero ht
  have hc_icc : ∀ m : ℕ, ContinuousOn nonLipDisturbance (Icc (m : ℝ) (m + 1)) := fun m ↦ by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hcont : Continuous (fun t : ℝ ↦ max (-2) (2 - (4 / rampAlpha k) * (t - 2 * k))) := by
        fun_prop
      exact hcont.continuousOn.congr fun t ht ↦
        nonLipDisturbance_eq_even_Icc (by push_cast at ht; linarith [ht.1])
          (by push_cast at ht; linarith [ht.2])
    · have hcont : Continuous
          (fun t : ℝ ↦ min 2 (-2 + (4 / rampAlpha k) * (t - (2 * k + 1)))) := by fun_prop
      exact hcont.continuousOn.congr fun t ht ↦
        nonLipDisturbance_eq_odd_Icc (by push_cast at ht; linarith [ht.1])
          (by push_cast at ht; linarith [ht.2])
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · exact (hc_iic.mono Iio_subset_Iic_self t ht_neg).continuousAt (Iio_mem_nhds ht_neg)
  · have h0 : ContinuousWithinAt nonLipDisturbance (Iic 0 ∪ Icc 0 1) 0 :=
      (hc_iic 0 le_rfl).union (by simpa using hc_icc 0 0 (by simp))
    have hsub : Iio (1 : ℝ) ⊆ Iic 0 ∪ Icc 0 1 := fun x hx ↦
      (le_or_gt x 0).imp id fun hx0 ↦ ⟨hx0.le, hx.le⟩
    exact (h0.mono hsub).continuousAt (Iio_mem_nhds zero_lt_one)
  · let m : ℕ := ⌊t⌋₊
    have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero] at hm_eq
        linarith
      obtain ⟨p, hp_eq⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, by omega⟩
      have hm_p : t = ((p + 1 : ℕ) : ℝ) := by rw [← hm_eq, hp_eq]
      have hU : ContinuousWithinAt nonLipDisturbance
          (Icc (p : ℝ) ((p : ℝ) + 1) ∪ Icc ((p + 1 : ℕ) : ℝ) (((p + 1 : ℕ) : ℝ) + 1))
          ((p + 1 : ℕ) : ℝ) := by
        have h1 := hc_icc p ((p + 1 : ℕ) : ℝ) ⟨by push_cast; linarith, by push_cast; exact le_rfl⟩
        have h2 := hc_icc (p + 1) ((p + 1 : ℕ) : ℝ) ⟨le_rfl, by push_cast; linarith⟩
        exact h1.union h2
      have hsub : Ioo (p : ℝ) ((p : ℝ) + 2) ⊆
          Icc (p : ℝ) ((p : ℝ) + 1) ∪ Icc ((p + 1 : ℕ) : ℝ) (((p + 1 : ℕ) : ℝ) + 1) :=
        fun x hx ↦ by
          rcases le_or_gt x ((p : ℝ) + 1) with hx1 | hx1
          · exact Or.inl ⟨hx.1.le, hx1⟩
          · exact Or.inr ⟨by push_cast; linarith, by push_cast; linarith [hx.2]⟩
      have hmem : Ioo (p : ℝ) ((p : ℝ) + 2) ∈ 𝓝 ((p + 1 : ℕ) : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hAt : ContinuousAt nonLipDisturbance ((p + 1 : ℕ) : ℝ) :=
        (hU.mono hsub).continuousAt hmem
      rwa [hm_p]
    · have hmem : Ioo (m : ℝ) ((m : ℝ) + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hm_lt, ht_lt⟩
      exact (hc_icc m t ⟨hm_lt.le, ht_lt.le⟩).mono Ioo_subset_Icc_self |>.continuousAt hmem

/-- `nonLipDisturbance` is not uniformly Lipschitz on `[0, ∞)`. -/
theorem nonLipDisturbance_not_uniformLipschitz :
    ¬ ∃ L_d ≥ 0, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |nonLipDisturbance s - nonLipDisturbance t| ≤ L_d * |s - t| := by
  rintro ⟨L_d, hLd_nn, hlip⟩
  have htend : Tendsto (fun k : ℕ ↦ L_d * rampAlpha k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rampAlpha.const_mul L_d
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 4))).exists
  have hs0 : (0 : ℝ) ≤ 2 * k := by positivity
  have ht0 : (0 : ℝ) ≤ 2 * k + rampAlpha k := by linarith [(rampAlpha_pos k).le]
  have hds : nonLipDisturbance (2 * k) = 2 := by
    rw [nonLipDisturbance_eq_even_Icc le_rfl (by linarith)]
    simp
  have hdt : nonLipDisturbance (2 * k + rampAlpha k) = -2 :=
    nonLipDisturbance_eq_neg_two le_rfl (by linarith [rampAlpha_le_quarter k])
  have hbound := hlip (2 * k) hs0 (2 * k + rampAlpha k) ht0
  rw [hds, hdt] at hbound
  have habs : |(2 * k : ℝ) - (2 * k + rampAlpha k)| = rampAlpha k := by
    rw [show (2 * k : ℝ) - (2 * k + rampAlpha k) = -rampAlpha k by ring,
      abs_neg, abs_of_pos (rampAlpha_pos k)]
  rw [habs] at hbound
  norm_num at hbound
  linarith

private lemma ac_interval_voc {z g : ℝ → ℝ} {ε a b : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (hz_ac : ODE.IsAbsolutelyContinuousOn z a b)
    (hz_ae : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt z (g s - z s / ε) s)
    (hg_int : IntervalIntegrable g volume a b) :
    z b = z a * Real.exp (-(b - a) / ε) + ∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  obtain ⟨vz, hvz_int, hz_rep⟩ := hz_ac
  have hz_ac_int : AbsolutelyContinuousOnInterval z a b :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hvz_int)).mpr hz_rep).1
  let φ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 / ε) * p.2
  have hφ_cd : ContDiff ℝ 1 φ :=
    (Real.contDiff_exp.comp (contDiff_fst.div_const ε)).mul contDiff_snd
  have hF_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (s / ε) * z s) a b :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      hz_ac_int).comp_of_contDiffAt (φ := φ) fun _ _ ↦ hφ_cd.contDiffAt
  have hF_deriv : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ Real.exp (r / ε) * z r) (Real.exp (s / ε) * g s) s := by
    filter_upwards [hz_ae] with s hzs
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (r / ε)) (Real.exp (s / ε) * (1 / ε)) s := by
      simpa using ((hasDerivAt_id s).div_const ε).exp
    refine (hexp_d.mul hzs).congr_deriv ?_; field_simp [hε.ne']; ring
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (s / ε)) := by fun_prop
  have hh_int : IntegrableOn (fun s ↦ Real.exp (s / ε) * g s) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hg_int.continuousOn_mul hexp_cont.continuousOn)
  have hF_eq : Real.exp (b / ε) * z b - Real.exp (a / ε) * z a =
      ∫ y in a..b, Real.exp (y / ε) * g y := by
    have hftc := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hh_int).mp ⟨hF_ac, hF_deriv⟩) b ⟨hab, le_rfl⟩
    linarith
  have hmul := congrArg (fun x : ℝ ↦ Real.exp (-b / ε) * x) hF_eq.symm
  rw [← intervalIntegral.integral_const_mul] at hmul
  have hint_congr : (∫ τ in a..b, Real.exp (-b / ε) * (Real.exp (τ / ε) * g τ)) =
      ∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlhs : Real.exp (-b / ε) * (Real.exp (b / ε) * z b - Real.exp (a / ε) * z a) =
      z b - z a * Real.exp (-(b - a) / ε) := by
    rw [mul_sub]; congr 1
    · rw [← mul_assoc, ← Real.exp_add, ← add_div, neg_add_cancel, zero_div, Real.exp_zero, one_mul]
    · rw [mul_comm (Real.exp (a / ε)) (z a), ← mul_assoc, mul_comm (Real.exp (-b / ε)) (z a),
        mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hint_congr, hlhs] at hmul
  linarith

private lemma l_interval_approx {l p : ℝ → ℝ} {ε a α b c_d M_p : ℝ}
    (hε : 0 < ε) (haα : a ≤ a + α) (hαb : a + α ≤ b) (hM_p : 0 ≤ M_p)
    (hl_ac : ODE.IsAbsolutelyContinuousOn l a b)
    (hl_ae : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt l (-((nonLipDisturbance s + p s) + l s) / ε) s)
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_bdd : ∀ τ ∈ Icc a b, |p τ| ≤ M_p)
    (hd_flat : ∀ τ ∈ Icc (a + α) b, nonLipDisturbance τ = c_d)
    (hd_jump : ∀ τ ∈ Icc a (a + α), |nonLipDisturbance τ - c_d| ≤ 4) :
    |l b - (l a * Real.exp (-(b - a) / ε) - c_d * (1 - Real.exp (-(b - a) / ε)))| ≤
      (4 / ε) * α + M_p := by
  have hab : a ≤ b := haα.trans hαb
  let g : ℝ → ℝ := fun s ↦ -(nonLipDisturbance s + p s) / ε
  have hg_cont : ContinuousOn g (Icc a b) :=
    ((continuous_nonLipDisturbance.continuousOn.add hp_cont).neg).div_const ε
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab
  have hl_ae' : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt l (g s - l s / ε) s := by
    filter_upwards [hl_ae] with s hs
    refine hs.congr_deriv ?_; dsimp only [g]; ring
  have hvoc := ac_interval_voc hε hab hl_ac hl_ae' hg_int
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (-(b - τ) / ε)) := by fun_prop
  have hconst_int : (∫ τ in a..b, Real.exp (-(b - τ) / ε) * (-c_d / ε)) =
      -c_d * (1 - Real.exp (-(b - a) / ε)) := by
    have hF : ∀ τ ∈ uIcc a b,
        HasDerivAt (fun r : ℝ ↦ (-c_d) * Real.exp (-(b - r) / ε))
          (Real.exp (-(b - τ) / ε) * (-c_d / ε)) τ := fun τ _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(b - r) / ε) (1 / ε) τ :=
        ((hasDerivAt_const τ b).fun_sub (hasDerivAt_id τ)).neg.div_const ε |>.congr_deriv
          (by ring)
      refine (hlin.exp.const_mul (-c_d)).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hexp_cont.mul continuous_const).intervalIntegrable a b)]
    rw [sub_self, neg_zero, zero_div, Real.exp_zero]; ring
  have hjump_cont : ContinuousOn
      (fun τ ↦ Real.exp (-(b - τ) / ε) * (-(nonLipDisturbance τ - c_d) / ε)) (Icc a b) :=
    hexp_cont.continuousOn.mul
      (((continuous_nonLipDisturbance.continuousOn.sub continuousOn_const).neg).div_const ε)
  have hjump_int : IntervalIntegrable
      (fun τ ↦ Real.exp (-(b - τ) / ε) * (-(nonLipDisturbance τ - c_d) / ε)) volume a b :=
    hjump_cont.intervalIntegrable_of_Icc hab
  have hp_int : IntervalIntegrable (fun τ ↦ Real.exp (-(b - τ) / ε) * (-p τ / ε)) volume a b :=
    (hexp_cont.continuousOn.mul (hp_cont.neg.div_const ε)).intervalIntegrable_of_Icc hab
  have hg_prod_int : IntervalIntegrable (fun τ ↦ Real.exp (-(b - τ) / ε) * g τ) volume a b :=
    (hexp_cont.continuousOn.mul hg_cont).intervalIntegrable_of_Icc hab
  have hc_int : IntervalIntegrable (fun τ ↦ Real.exp (-(b - τ) / ε) * (-c_d / ε)) volume a b :=
    (hexp_cont.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have hsplit : (∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ) -
      (-c_d * (1 - Real.exp (-(b - a) / ε))) =
      (∫ τ in a..b, Real.exp (-(b - τ) / ε) * (-(nonLipDisturbance τ - c_d) / ε)) +
        ∫ τ in a..b, Real.exp (-(b - τ) / ε) * (-p τ / ε) := by
    rw [← hconst_int, ← intervalIntegral.integral_sub hg_prod_int hc_int,
      ← intervalIntegral.integral_add hjump_int hp_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [g]; ring
  have hJ1 : |∫ τ in a..b, Real.exp (-(b - τ) / ε) * (-(nonLipDisturbance τ - c_d) / ε)| ≤
      (4 / ε) * α := by
    have hsub1 : uIcc a (a + α) ⊆ uIcc a b :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le haα hαb)
    have hsub2 : uIcc (a + α) b ⊆ uIcc a b :=
      uIcc_subset_uIcc (mem_uIcc_of_le haα hαb) right_mem_uIcc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hjump_int.mono_set hsub1) (hjump_int.mono_set hsub2)]
    have hflat_zero :
        (∫ τ in (a + α)..b, Real.exp (-(b - τ) / ε) * (-(nonLipDisturbance τ - c_d) / ε)) = 0 := by
      have hcongr := intervalIntegral.integral_congr (a := a + α) (b := b) (μ := volume)
        (f := fun τ ↦ Real.exp (-(b - τ) / ε) * (-(nonLipDisturbance τ - c_d) / ε))
        (g := fun _ ↦ 0) fun τ hτ ↦ by
          rw [uIcc_of_le hαb] at hτ
          dsimp only
          rw [hd_flat τ hτ, sub_self, neg_zero, zero_div, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hflat_zero, add_zero]
    refine (intervalIntegral.abs_integral_le_integral_abs haα).trans ?_
    refine (intervalIntegral.integral_mono_on haα (hjump_int.mono_set hsub1).abs
      (intervalIntegrable_const (c := 4 / ε)) fun τ hτ ↦ ?_).trans_eq ?_
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_neg, abs_of_pos hε]
      have hexp1 : Real.exp (-(b - τ) / ε) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (hτ.2.trans hαb)))
          hε.le
      calc Real.exp (-(b - τ) / ε) * (|nonLipDisturbance τ - c_d| / ε)
          ≤ 1 * (4 / ε) :=
            mul_le_mul hexp1 (div_le_div_of_nonneg_right (hd_jump τ hτ) hε.le) (by positivity)
              zero_le_one
        _ = 4 / ε := one_mul _
    · rw [intervalIntegral.integral_const, smul_eq_mul, show a + α - a = α by ring, mul_comm]
  have hJ2 : |∫ τ in a..b, Real.exp (-(b - τ) / ε) * (-p τ / ε)| ≤ M_p := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have hdom : IntervalIntegrable (fun τ ↦ Real.exp (-(b - τ) / ε) * (M_p / ε)) volume a b :=
      (hexp_cont.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hab
    refine (intervalIntegral.integral_mono_on hab hp_int.abs hdom fun τ hτ ↦ ?_).trans ?_
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_neg, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hp_bdd τ hτ) hε.le)
        (Real.exp_pos _).le
    · rw [intervalIntegral.integral_mul_const]
      have hF : ∀ τ ∈ uIcc a b,
          HasDerivAt (fun r : ℝ ↦ ε * Real.exp (-(b - r) / ε)) (Real.exp (-(b - τ) / ε)) τ :=
        fun τ _ ↦ by
          have hlin : HasDerivAt (fun r : ℝ ↦ -(b - r) / ε) (1 / ε) τ :=
            ((hasDerivAt_const τ b).fun_sub (hasDerivAt_id τ)).neg.div_const ε |>.congr_deriv
              (by ring)
          refine (hlin.exp.const_mul ε).congr_deriv ?_
          rw [mul_left_comm, mul_one_div_cancel hε.ne', mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hexp_cont.intervalIntegrable a b), sub_self, neg_zero, zero_div, Real.exp_zero]
      rw [show (ε * 1 - ε * Real.exp (-(b - a) / ε)) * (M_p / ε) =
          M_p * (1 - Real.exp (-(b - a) / ε)) by field_simp [hε.ne']]
      have h1sub : 1 - Real.exp (-(b - a) / ε) ≤ 1 := by linarith [Real.exp_pos (-(b - a) / ε)]
      exact (mul_le_mul_of_nonneg_left h1sub hM_p).trans_eq (mul_one M_p)
  have hdiff_eq : l b - (l a * Real.exp (-(b - a) / ε) - c_d * (1 - Real.exp (-(b - a) / ε))) =
      (∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ) - (-c_d * (1 - Real.exp (-(b - a) / ε))) := by
    rw [hvoc]; ring
  rw [hdiff_eq, hsplit]
  exact (abs_add_le _ _).trans (add_le_add hJ1 hJ2)

private noncomputable def sStar (ε : ℝ) : ℝ :=
  ε * Real.log (2 / (1 + Real.exp (-1 / ε)))

private noncomputable def lIdeal (ε s : ℝ) : ℝ :=
  let x := Real.exp (-1 / ε)
  let L₁ := 2 * (1 - x) / (1 + x)
  L₁ * Real.exp (-s / ε) - 2 * (1 - Real.exp (-s / ε))

private lemma sStar_pos {ε : ℝ} (hε : 0 < ε) : 0 < sStar ε := by
  have hx1 : Real.exp (-1 / ε) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hε)
  have hx0 : 0 < Real.exp (-1 / ε) := Real.exp_pos _
  have hgt : 1 < 2 / (1 + Real.exp (-1 / ε)) :=
    (one_lt_div (by linarith)).mpr (by linarith)
  exact mul_pos hε (Real.log_pos hgt)

private lemma sStar_lt_half {ε : ℝ} (hε : 0 < ε) : sStar ε < 1 / 2 := by
  let y : ℝ := Real.exp (-1 / (2 * ε))
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hy2 : y ^ 2 = Real.exp (-1 / ε) := by
    dsimp only [y]; rw [sq, ← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  have hsq : 2 * y < 1 + y ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hy1.ne')]
  have hdiv : 2 / (1 + Real.exp (-1 / ε)) < Real.exp (1 / (2 * ε)) := by
    rw [← hy2]
    have hinv : y⁻¹ = Real.exp (1 / (2 * ε)) := by
      dsimp only [y]; rw [← Real.exp_neg]; congr 1; ring
    rw [← hinv, div_lt_iff₀ (by positivity), mul_comm y⁻¹ _]
    exact (lt_mul_inv_iff₀ hy0).mpr hsq
  have hlog : Real.log (2 / (1 + Real.exp (-1 / ε))) < 1 / (2 * ε) :=
    (Real.log_lt_iff_lt_exp (div_pos (by norm_num) (by positivity))).mpr hdiv
  calc sStar ε = ε * Real.log (2 / (1 + Real.exp (-1 / ε))) := rfl
    _ < ε * (1 / (2 * ε)) := mul_lt_mul_of_pos_left hlog hε
    _ = 1 / 2 := by field_simp [hε.ne']

private lemma lIdeal_sStar {ε : ℝ} (hε : 0 < ε) : lIdeal ε (sStar ε) = 0 := by
  have hx0 : 0 < Real.exp (-1 / ε) := Real.exp_pos _
  have hexp_s : Real.exp (-sStar ε / ε) = (1 + Real.exp (-1 / ε)) / 2 := by
    have harg : -sStar ε / ε = -Real.log (2 / (1 + Real.exp (-1 / ε))) := by
      dsimp only [sStar]; field_simp [hε.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) (by linarith)), inv_div]
  dsimp only [lIdeal]
  rw [hexp_s]
  field_simp [(by linarith : 1 + Real.exp (-1 / ε) ≠ 0)]
  ring

private lemma abs_lIdeal_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    |lIdeal ε s| ≤ (4 / ε) * |s - sStar ε| := by
  let x := Real.exp (-1 / ε)
  have hx0 : 0 < x := Real.exp_pos _
  let L₁ := 2 * (1 - x) / (1 + x)
  have hdiff : lIdeal ε s = (L₁ + 2) * (Real.exp (-s / ε) - Real.exp (-sStar ε / ε)) := by
    have hs0 := lIdeal_sStar hε
    have hs0' : L₁ * Real.exp (-sStar ε / ε) - 2 * (1 - Real.exp (-sStar ε / ε)) = 0 := hs0
    dsimp only [lIdeal]
    linear_combination hs0'
  have hL_nn : 0 ≤ L₁ + 2 := by
    have heq : L₁ + 2 = 4 / (1 + x) := by
      dsimp only [L₁]; field_simp [(by linarith : 1 + x ≠ 0)]; ring
    rw [heq]; positivity
  have hL_le : L₁ + 2 ≤ 4 := by
    have heq : L₁ + 2 = 4 / (1 + x) := by
      dsimp only [L₁]; field_simp [(by linarith : 1 + x ≠ 0)]; ring
    rw [heq]
    exact div_le_self (by norm_num) (by linarith)
  have hexp_lip : |Real.exp (-s / ε) - Real.exp (-sStar ε / ε)| ≤ |s - sStar ε| / ε := by
    have ha : -s / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hε.le
    have hb : -sStar ε / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sStar_pos hε).le) hε.le
    have hsub_le : ∀ u v : ℝ, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
      intro u v huv hv0
      have hexp1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv0
      have h1sub : 1 - Real.exp (u - v) ≤ v - u := by linarith [Real.add_one_le_exp (u - v)]
      have hfac : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      rw [hfac]
      exact (mul_le_mul_of_nonneg_left h1sub (Real.exp_pos v).le).trans
        ((mul_le_mul_of_nonneg_right hexp1 (sub_nonneg.mpr huv)).trans_eq (one_mul _))
    have hcore : |Real.exp (-s / ε) - Real.exp (-sStar ε / ε)| ≤ |-s / ε - (-sStar ε / ε)| := by
      rcases le_total (-s / ε) (-sStar ε / ε) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact hsub_le _ _ h hb
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact hsub_le _ _ h ha
    refine hcore.trans_eq ?_
    rw [show -s / ε - -sStar ε / ε = -(s - sStar ε) / ε by ring,
      abs_div, abs_neg, abs_of_pos hε]
  rw [hdiff, abs_mul, abs_of_nonneg hL_nn]
  calc (L₁ + 2) * |Real.exp (-s / ε) - Real.exp (-sStar ε / ε)|
      ≤ 4 * (|s - sStar ε| / ε) :=
        mul_le_mul hL_le hexp_lip (abs_nonneg _) (by norm_num)
    _ = (4 / ε) * |s - sStar ε| := by ring

private lemma isAbsolutelyContinuousOn_of_zero {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn f 0 T) :
    ODE.IsAbsolutelyContinuousOn f a b := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb_pos
  · obtain rfl : b = 0 := hb0.symm
    obtain rfl : a = 0 := le_antisymm hab ha
    exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ by
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp⟩
  · obtain ⟨v, hv_int, hrep⟩ := hf (b + 1) (by linarith)
    have hsub1 : uIcc 0 a ⊆ uIcc 0 (b + 1) :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ha (by linarith))
    have hsub2 : uIcc a b ⊆ uIcc 0 (b + 1) :=
      uIcc_subset_uIcc (mem_uIcc_of_le ha (by linarith))
        (mem_uIcc_of_le (ha.trans hab) (by linarith))
    refine ⟨v, hv_int.mono_set hsub2, fun t ht ↦ ?_⟩
    have hsub_t : uIcc a t ⊆ uIcc 0 (b + 1) :=
      uIcc_subset_uIcc (mem_uIcc_of_le ha (by linarith))
        (mem_uIcc_of_le (ha.trans ht.1) (ht.2.trans (by linarith)))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv_int.mono_set hsub1) (hv_int.mono_set hsub_t)
    rw [hrep t ⟨ha.trans ht.1, ht.2.trans (by linarith)⟩,
      hrep a ⟨ha, hab.trans (by linarith)⟩, ← hadj, add_assoc]

private lemma nonLipDisturbance_filter_close {ε : ℝ} (hε : 0 < ε)
    {l p : ℝ → ℝ} (hp_tend : Tendsto p atTop (𝓝 0))
    (hl_ac : ∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn l 0 T)
    (hl_ae : ∀ T > (0 : ℝ), ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt l (-((nonLipDisturbance s + p s) + l s) / ε) s)
    (hp_cont : ∀ T > (0 : ℝ), ContinuousOn p (Icc 0 T))
    {δ : ℝ} (hδ : 0 < δ) (K_min : ℕ) :
    ∃ k ≥ K_min, rampAlpha k ≤ sStar ε / 2 ∧
      ∀ s ∈ Icc (rampAlpha k) 1, |l (2 * k + 1 + s) - lIdeal ε s| ≤ δ := by
  let x : ℝ := Real.exp (-1 / ε)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hε)
  have hx2 : x ^ 2 < 1 := by nlinarith
  let L₀ : ℝ := -2 * (1 - x) / (1 + x)
  let L₁ : ℝ := 2 * (1 - x) / (1 + x)
  have hL₁_step : L₁ = L₀ * x + 2 * (1 - x) := by
    dsimp only [L₀, L₁]; field_simp [(by linarith : 1 + x ≠ 0)]; ring
  have hL₀_step : L₀ = L₁ * x - 2 * (1 - x) := by
    dsimp only [L₀, L₁]; field_simp [(by linarith : 1 + x ≠ 0)]; ring
  let γ : ℝ := min (δ / 4) ((1 - x ^ 2) * δ / 16)
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  obtain ⟨T_p, hTp⟩ := Metric.tendsto_atTop.mp hp_tend γ hγ
  have ha1 : Tendsto (fun k : ℕ ↦ (4 / ε) * rampAlpha k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rampAlpha.const_mul (4 / ε)
  obtain ⟨K_a, hKa⟩ := eventually_atTop.mp (ha1.eventually (gt_mem_nhds hγ))
  obtain ⟨K_s, hKs⟩ := eventually_atTop.mp (tendsto_rampAlpha.eventually
    (gt_mem_nhds (by linarith [sStar_pos hε] : (0 : ℝ) < sStar ε / 2)))
  obtain ⟨K_t, hKt⟩ := exists_nat_gt T_p
  let K₀ : ℕ := max (max K_min K_a) (max K_s K_t)
  have hK₀_min : K_min ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hK₀_a : K_a ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hK₀_s : K_s ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀_t : K_t ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hstep_half : ∀ k ≥ K₀,
      |l (2 * k + 1) - L₁| ≤ x * |l (2 * k) - L₀| + 2 * γ := fun k hk ↦ by
    have hk_a : (4 / ε) * rampAlpha k ≤ γ := (hKa k (hK₀_a.trans hk)).le
    have hk_p : ∀ τ ∈ Icc (2 * k : ℝ) (2 * k + 1), |p τ| ≤ γ := fun τ hτ ↦ by
      have hKt_le : T_p ≤ (2 * k : ℝ) := by
        have h1 : (K_t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hK₀_t.trans hk)
        have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      simpa only [Real.dist_eq, sub_zero] using (hTp τ (hKt_le.trans hτ.1)).le
    have hl_ac_i := isAbsolutelyContinuousOn_of_zero (by positivity : (0 : ℝ) ≤ 2 * k)
      (by linarith : (2 * k : ℝ) ≤ 2 * k + 1) hl_ac
    have hsub_icc : Icc (2 * k : ℝ) (2 * k + 1) ⊆ Icc 0 (2 * k + 2) :=
      Icc_subset_Icc (by positivity) (by linarith)
    have hl_ae_i := ae_restrict_of_ae_restrict_of_subset hsub_icc
      (hl_ae (2 * k + 2) (by positivity))
    have hp_c_i : ContinuousOn p (Icc (2 * k : ℝ) (2 * k + 1)) :=
      (hp_cont (2 * k + 2) (by positivity)).mono hsub_icc
    have hapx := l_interval_approx hε (by linarith [(rampAlpha_pos k).le])
      (by linarith [rampAlpha_le_quarter k]) hγ.le hl_ac_i hl_ae_i hp_c_i hk_p
      (fun τ hτ ↦ nonLipDisturbance_eq_neg_two hτ.1 hτ.2)
      (fun τ _ ↦ by
        calc |nonLipDisturbance τ - (-2 : ℝ)| ≤ |nonLipDisturbance τ| + |(-2 : ℝ)| :=
              abs_sub _ _
          _ ≤ 2 + 2 := add_le_add (nonLipDisturbance_abs_le τ) (by norm_num)
          _ = 4 := by norm_num)
    have harg : -((2 * k : ℝ) + 1 - 2 * k) / ε = -1 / ε := by ring
    rw [harg] at hapx
    have hdiff_eq : l (2 * k + 1) - L₁ =
        (l (2 * k + 1) - (l (2 * k) * x - (-2) * (1 - x))) + (l (2 * k) - L₀) * x := by
      rw [hL₁_step]; ring
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans
      ((add_le_add (hapx.trans (by linarith)) ?_).trans_eq (add_comm _ _))
    rw [abs_mul, abs_of_pos hx0, mul_comm]
  have hstep_tail : ∀ k ≥ K₀, ∀ s ∈ Icc (rampAlpha k) 1,
      |l (2 * k + 1 + s) - (l (2 * k + 1) * Real.exp (-s / ε) - 2 * (1 - Real.exp (-s / ε)))| ≤
        2 * γ := fun k hk s hs ↦ by
    have hk_a : (4 / ε) * rampAlpha k ≤ γ := (hKa k (hK₀_a.trans hk)).le
    have hk_p : ∀ τ ∈ Icc (2 * k + 1 : ℝ) (2 * k + 1 + s), |p τ| ≤ γ := fun τ hτ ↦ by
      have hKt_le : T_p ≤ (2 * k + 1 : ℝ) := by
        have h1 : (K_t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hK₀_t.trans hk)
        have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      simpa only [Real.dist_eq, sub_zero] using (hTp τ (hKt_le.trans hτ.1)).le
    have hl_ac_i := isAbsolutelyContinuousOn_of_zero (by positivity : (0 : ℝ) ≤ 2 * k + 1)
      (by linarith [(rampAlpha_pos k).le, hs.1] : (2 * k + 1 : ℝ) ≤ 2 * k + 1 + s) hl_ac
    have hsub_icc : Icc (2 * k + 1 : ℝ) (2 * k + 1 + s) ⊆ Icc 0 (2 * k + 2) :=
      Icc_subset_Icc (by positivity) (by linarith [hs.2])
    have hl_ae_i := ae_restrict_of_ae_restrict_of_subset hsub_icc
      (hl_ae (2 * k + 2) (by positivity))
    have hp_c_i : ContinuousOn p (Icc (2 * k + 1 : ℝ) (2 * k + 1 + s)) :=
      (hp_cont (2 * k + 2) (by positivity)).mono hsub_icc
    have hapx := l_interval_approx hε (by linarith [(rampAlpha_pos k).le])
      (by linarith [hs.1]) hγ.le hl_ac_i hl_ae_i hp_c_i hk_p
      (fun τ hτ ↦ nonLipDisturbance_eq_two hτ.1 (hτ.2.trans (by linarith [hs.2])))
      (fun τ _ ↦ by
        calc |nonLipDisturbance τ - (2 : ℝ)| ≤ |nonLipDisturbance τ| + |(2 : ℝ)| := abs_sub _ _
          _ ≤ 2 + 2 := add_le_add (nonLipDisturbance_abs_le τ) (by norm_num)
          _ = 4 := by norm_num)
    have harg : -((2 * k + 1 + s : ℝ) - (2 * k + 1)) / ε = -s / ε := by ring
    rw [harg] at hapx
    exact hapx.trans (by linarith)
  have hstep_full : ∀ k ≥ K₀,
      |l (2 * (k + 1 : ℕ)) - L₀| ≤ x ^ 2 * |l (2 * k) - L₀| + 4 * γ := fun k hk ↦ by
    have h1 : 1 ∈ Icc (rampAlpha k) 1 := ⟨(rampAlpha_le_quarter k).trans (by norm_num), le_rfl⟩
    have htail := hstep_tail k hk 1 h1
    have hhalf := hstep_half k hk
    have harg1 : (2 * k + 1 + 1 : ℝ) = (2 * (k + 1 : ℕ) : ℝ) := by push_cast; ring
    have harg2 : -(1 : ℝ) / ε = -1 / ε := by ring
    rw [harg1, harg2] at htail
    have hdiff_eq : l (2 * (k + 1 : ℕ)) - L₀ =
        (l (2 * (k + 1 : ℕ)) - (l (2 * k + 1) * x - 2 * (1 - x))) + (l (2 * k + 1) - L₁) * x := by
      rw [hL₀_step]; ring
    rw [hdiff_eq]
    have h2 : |(l (2 * k + 1) - L₁) * x| ≤ x ^ 2 * |l (2 * k) - L₀| + x * (2 * γ) := by
      rw [abs_mul, abs_of_pos hx0]
      calc |l (2 * k + 1) - L₁| * x ≤ (x * |l (2 * k) - L₀| + 2 * γ) * x :=
            mul_le_mul_of_nonneg_right hhalf hx0.le
        _ = x ^ 2 * |l (2 * k) - L₀| + x * (2 * γ) := by ring
    have hx_le1 : x * (2 * γ) ≤ 2 * γ := (mul_le_of_le_one_left (by positivity) hx1.le)
    calc |l (2 * (k + 1 : ℕ)) - (l (2 * k + 1) * x - 2 * (1 - x)) + (l (2 * k + 1) - L₁) * x|
        ≤ |l (2 * (k + 1 : ℕ)) - (l (2 * k + 1) * x - 2 * (1 - x))| + |(l (2 * k + 1) - L₁) * x| :=
          abs_add_le _ _
      _ ≤ 2 * γ + (x ^ 2 * |l (2 * k) - L₀| + 2 * γ) := add_le_add htail (by linarith)
      _ = x ^ 2 * |l (2 * k) - L₀| + 4 * γ := by ring
  have hgeom : ∀ j : ℕ, |l (2 * (K₀ + j : ℕ)) - L₀| ≤
      (x ^ 2) ^ j * |l (2 * K₀) - L₀| + δ / 4 := fun j ↦ by
    induction j with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    | succ j ih =>
      have hk := hstep_full (K₀ + j) (Nat.le_add_right K₀ j)
      have harg : (2 * ((K₀ + j : ℕ) : ℝ) + 2 : ℝ) = (2 * ((K₀ + (j + 1) : ℕ) : ℝ)) := by
        push_cast; ring
      have hk_cast : K₀ + j + 1 = K₀ + (j + 1) := by omega
      rw [hk_cast] at hk
      have h4γ : 4 * γ ≤ (1 - x ^ 2) * (δ / 4) := by
        have h1 : γ ≤ (1 - x ^ 2) * δ / 16 := min_le_right _ _
        linarith
      calc |l (2 * (K₀ + (j + 1) : ℕ)) - L₀|
          ≤ x ^ 2 * |l (2 * (K₀ + j : ℕ)) - L₀| + 4 * γ := by
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hk
        _ ≤ x ^ 2 * ((x ^ 2) ^ j * |l (2 * K₀) - L₀| + δ / 4) + (1 - x ^ 2) * (δ / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) h4γ
        _ = (x ^ 2) ^ (j + 1) * |l (2 * K₀) - L₀| + δ / 4 := by rw [pow_succ']; ring
  obtain ⟨J, hJ⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < (δ / 8) / max 1 |l (2 * K₀) - L₀| by positivity) hx2
  let k : ℕ := K₀ + J
  have hk_ge : K₀ ≤ k := Nat.le_add_right K₀ J
  have hk_alpha : rampAlpha k ≤ sStar ε / 2 := (hKs k (hK₀_s.trans hk_ge)).le
  have hk_L₀ : |l (2 * k) - L₀| ≤ 3 * δ / 8 := by
    have hm1 : 0 < max 1 |l (2 * K₀) - L₀| := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hmul : (x ^ 2) ^ J * max 1 |l (2 * K₀) - L₀| < δ / 8 := (lt_div_iff₀ hm1).mp hJ
    have hpow : (x ^ 2) ^ J * |l (2 * K₀) - L₀| ≤ (x ^ 2) ^ J * max 1 |l (2 * K₀) - L₀| :=
      mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
    have hgj := hgeom J
    have hl_cast : ((2 * (K₀ + J : ℕ) : ℕ) : ℝ) = 2 * (k : ℝ) := by dsimp only [k]; push_cast; ring
    have hgj' : |l (2 * (k : ℝ)) - L₀| ≤ (x ^ 2) ^ J * |l (2 * K₀) - L₀| + δ / 4 := by
      simpa only [k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] using hgj
    linarith
  have hk_L₁ : |l (2 * k + 1) - L₁| ≤ δ / 2 := by
    have hhalf := hstep_half k hk_ge
    have h2γ : 2 * γ ≤ δ / 8 := by
      have h1 : γ ≤ (1 - x ^ 2) * δ / 16 := min_le_right _ _
      have h2 : (1 - x ^ 2) * δ / 16 ≤ 1 * δ / 16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg x]) hδ.le)
          (by norm_num)
      linarith
    have hx_le : x * |l (2 * k) - L₀| ≤ 3 * δ / 8 :=
      (mul_le_of_le_one_left (abs_nonneg _) hx1.le).trans hk_L₀
    linarith
  refine ⟨k, hK₀_min.trans hk_ge, hk_alpha, fun s hs ↦ ?_⟩
  have htail := hstep_tail k hk_ge s hs
  have h2γ : 2 * γ ≤ δ / 2 := by
    have h1 : γ ≤ δ / 4 := min_le_left _ _
    linarith
  have hsplit : l (2 * k + 1 + s) - lIdeal ε s =
      (l (2 * k + 1 + s) - (l (2 * k + 1) * Real.exp (-s / ε) - 2 * (1 - Real.exp (-s / ε)))) +
        (l (2 * k + 1) - L₁) * Real.exp (-s / ε) := by
    dsimp only [lIdeal, L₁, x]; ring
  rw [hsplit]
  have hexp_le1 : Real.exp (-s / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ((rampAlpha_pos k).le.trans hs.1)) hε.le
  have h2 : |(l (2 * k + 1) - L₁) * Real.exp (-s / ε)| ≤ δ / 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le1).trans hk_L₁
  exact (abs_add_le _ _).trans (by linarith)

/-- Open-loop counterexample showing that when `d` only satisfies boundedness in Assumption `(A2)`
(`|d(t)| ≤ 2`, continuous on `ℝ`) without uniform Lipschitz regularity, the `O(ε)` disturbance
estimation bound of eq. `(22)` fails even on `η = 0`, `y = 0`, `ηHat = η`,
and peaking-free initialization `yHat 0 = y 0`: along `t_k = 2k + 1 + sStar ε`, the auxiliary
filter `l(t_k)` approaches `0` while `|k_p δ(t_k)| = 2`. -/
theorem nonLipDisturbance_eq22_counterexample :
    IsUniformlyBoundedFrom 0 nonLipDisturbance ∧
    Continuous nonLipDisturbance ∧
    (¬ ∃ L_d ≥ 0, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |nonLipDisturbance s - nonLipDisturbance t| ≤ L_d * |s - t|) ∧
    (∀ ε > (0 : ℝ),
      ∃ (u yHat y : ℝ → ℝ) (η ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
          u nonLipDisturbance 0 η y ∧
        IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0 yHat y ηHat ∧
        yHat 0 = y 0 ∧ ηHat = η ∧
        ∀ C₀ M : ℝ, M < 2 → ∀ T : ℝ, ∃ t ≥ T,
          |auxFilterVar ε (yHat t) (y t)| + C₀ * Real.exp (-t / ε) + M <
            |section5Kp * lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
              nonLipDisturbance (η t) (y t) t|) ∧
    (¬ ∃ C₁ ≥ 0, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ∀ (u yHat y : ℝ → ℝ) (η ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
          u nonLipDisturbance 0 η y →
        IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0 yHat y ηHat →
        yHat 0 = y 0 → ηHat = η →
        ∃ C₀ ≥ 0, ∀ t ≥ (0 : ℝ),
          |section5Kp * lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
            nonLipDisturbance (η t) (y t) t| ≤
          |auxFilterVar ε (yHat t) (y t)| + C₀ * Real.exp (-t / ε) + C₁ * ε) := by
  have hA2 := nonLipDisturbance_isUniformlyBoundedFrom 0
  have hcont := continuous_nonLipDisturbance
  have hnotlip := nonLipDisturbance_not_uniformLipschitz
  have hopen : ∀ ε > (0 : ℝ),
      ∃ (u yHat y : ℝ → ℝ) (η ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
          u nonLipDisturbance 0 η y ∧
        IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0 yHat y ηHat ∧
        yHat 0 = y 0 ∧ ηHat = η ∧
        ∀ C₀ M : ℝ, M < 2 → ∀ T : ℝ, ∃ t ≥ T,
          |auxFilterVar ε (yHat t) (y t)| + C₀ * Real.exp (-t / ε) + M <
            |section5Kp * lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
              nonLipDisturbance (η t) (y t) t| := by
    intro ε hε
    let u : ℝ → ℝ := fun t ↦ -nonLipDisturbance t
    let yHat : ℝ → ℝ := fun t ↦
      -Real.exp (-t / ε) * ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) * nonLipDisturbance τ
    have hint_cont : Continuous (fun τ : ℝ ↦ Real.exp (τ / ε) * nonLipDisturbance τ) :=
      ((Real.continuous_exp.comp (continuous_id.div_const ε)).mul hcont)
    have hyHat_deriv : ∀ t : ℝ, HasDerivAt yHat (-nonLipDisturbance t - yHat t / ε) t := fun t ↦ by
      have hexp_d : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s / ε))
          ((1 / ε) * Real.exp (-t / ε)) t := by
        simpa [neg_div, one_div, mul_comm] using
          ((hasDerivAt_id t).fun_neg.div_const ε).exp.fun_neg
      have hI_d : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, Real.exp (τ / ε) * nonLipDisturbance τ)
          (Real.exp (t / ε) * nonLipDisturbance t) t :=
        intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
          (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
      refine (hexp_d.mul hI_d).congr_deriv ?_
      have hexp_id : -Real.exp (-t / ε) * (Real.exp (t / ε) * nonLipDisturbance t) =
          -nonLipDisturbance t := by
        rw [← mul_assoc, neg_mul, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
          neg_one_mul]
      dsimp only [yHat]
      linear_combination hexp_id + (by field_simp [hε.ne'] :
        (1 / ε) * Real.exp (-t / ε) *
          (∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) * nonLipDisturbance τ) =
        -((-Real.exp (-t / ε) *
          ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) * nonLipDisturbance τ) / ε))
    have hnorm : IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u nonLipDisturbance 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
      (isNormalFormTrajectory_iff ..).2 fun t _ ↦
      ⟨(hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv
          (by simp [scalarToEuclid_zero]),
        (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [u, section5Kp_def])⟩
    have hyHat_obs : IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0
        yHat (fun _ ↦ 0) (fun _ ↦ 0) := isHighGainOutputObserver_iff.mpr fun t _ ↦
      (hyHat_deriv t).congr_deriv (by
        simp only [u, section5Bbar₁_def, section5Kp_def, map_zero, PiLp.zero_apply,
          mul_zero, add_zero, sub_zero]; ring)
    refine ⟨u, yHat, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, hnorm, hyHat_obs,
      by simp [yHat], rfl, fun C₀ M hM T ↦ ?_⟩
    let l : ℝ → ℝ := fun t ↦ auxFilterVar ε (yHat t) 0
    have hl_cont : Continuous l := by
      have hyHat_c : Continuous yHat :=
        continuous_iff_continuousAt.mpr fun t ↦ (hyHat_deriv t).continuousAt
      simpa only [l, auxFilterVar_apply, sub_zero] using hyHat_c.div_const ε
    have hy_obs : ∀ s ≥ (0 : ℝ), HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
        ((matCLM section5Abar₁ (0 : EuclideanSpace ℝ (Fin 1))) 0 + section5Bbar₁ * 0 +
          section5Kp * (u s + lumpedUncertainty section5Kp (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
            (1 / 2) nonLipDisturbance (0 : EuclideanSpace ℝ (Fin 1)) 0 s)) s := fun s _ ↦
      (hasDerivAt_const s (0 : ℝ)).congr_deriv (by
        simp [u, section5Kp_def, lumpedUncertainty_apply])
    have hl_ac : ∀ T' > (0 : ℝ), ODE.IsAbsolutelyContinuousOn l 0 T' := fun T' hT' ↦ by
      let vl : ℝ → ℝ := fun s ↦ -((nonLipDisturbance s + 0) + l s) / ε
      have hvl_cont : Continuous vl := ((hcont.add continuous_const).add hl_cont).neg.div_const ε
      refine ⟨vl, hvl_cont.continuousOn.intervalIntegrable_of_Icc hT'.le, fun s hs ↦ ?_⟩
      have hderiv : ∀ r ∈ uIcc 0 s, HasDerivAt l (vl r) r := fun r hr ↦
        (hasDerivAt_auxFilterVar hε.ne' hy_obs hyHat_obs (uIcc_of_le hs.1 ▸ hr).1).congr_deriv (by
          simp [vl, l, section5Kp_def, lumpedUncertainty_apply])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hvl_cont.continuousOn.intervalIntegrable_of_Icc hs.1)
      linarith
    have hl_ae : ∀ T' > (0 : ℝ), ∀ᵐ s ∂volume.restrict (Icc 0 T'),
        HasDerivAt l (-((nonLipDisturbance s + 0) + l s) / ε) s := fun T' _ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hasDerivAt_auxFilterVar hε.ne' hy_obs hyHat_obs hs.1).congr_deriv (by
        simp [l, section5Kp_def, lumpedUncertainty_apply])
    let gap : ℝ := 2 - M
    have hgap : 0 < gap := by linarith
    have hexp_z : Tendsto (fun t : ℝ ↦ |C₀| * Real.exp (-t / ε)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun t : ℝ ↦ -t / ε) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hε)).congr fun t ↦ by
          dsimp only [Function.comp_def, id_eq]; ring
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp hbot).const_mul |C₀|
    obtain ⟨T_exp, hTexp⟩ :=
      Metric.tendsto_atTop.mp hexp_z (gap / 2) (by positivity)
    obtain ⟨K_t, hKt⟩ := exists_nat_gt (max 0 (max T T_exp) / 2)
    obtain ⟨k, hk_ge, hk_α, hk_close⟩ := nonLipDisturbance_filter_close hε tendsto_const_nhds
      hl_ac hl_ae (fun _ _ ↦ continuousOn_const) (by positivity : 0 < gap / 4) K_t
    let t : ℝ := 2 * k + 1 + sStar ε
    have hs_mem : sStar ε ∈ Icc (rampAlpha k) 1 :=
      ⟨by linarith [sStar_pos hε], (sStar_lt_half hε).le.trans (by norm_num)⟩
    have ht_T : T ≤ t := by
      have h1 : (K_t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
      have h2 : max 0 (max T T_exp) / 2 < k := hKt.trans_le h1
      have h3 : T ≤ 2 * (k : ℝ) := by
        have hm1 : T ≤ max T T_exp := le_max_left T T_exp
        have hm2 : max T T_exp ≤ max 0 (max T T_exp) := le_max_right 0 (max T T_exp)
        linarith
      dsimp only [t]; linarith [sStar_pos hε]
    have ht_Texp : T_exp ≤ t := by
      have h1 : (K_t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
      have h2 : max 0 (max T T_exp) / 2 < k := hKt.trans_le h1
      have h3 : T_exp ≤ 2 * (k : ℝ) := by
        have hm1 : T_exp ≤ max T T_exp := le_max_right T T_exp
        have hm2 : max T T_exp ≤ max 0 (max T T_exp) := le_max_right 0 (max T T_exp)
        linarith
      dsimp only [t]; linarith [sStar_pos hε]
    have hl_small : |l t| ≤ gap / 4 := by
      simpa only [lIdeal_sStar hε, sub_zero] using hk_close (sStar ε) hs_mem
    have hexp_small : C₀ * Real.exp (-t / ε) ≤ gap / 2 := by
      have h1 : |C₀| * Real.exp (-t / ε) < gap / 2 := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
          (mul_nonneg (abs_nonneg C₀) (Real.exp_pos _).le)] using hTexp t ht_Texp
      exact (le_trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.exp_pos _).le) h1.le)
    have hd_two : nonLipDisturbance t = 2 :=
      nonLipDisturbance_eq_two (by dsimp only [t]; linarith [hs_mem.1])
        (by dsimp only [t]; linarith [hs_mem.2])
    refine ⟨t, ht_T, ?_⟩
    simp only [section5Kp_def, lumpedUncertainty_apply, map_zero, PiLp.zero_apply, mul_zero,
      add_zero, div_one, one_mul, hd_two, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |l t| + C₀ * Real.exp (-t / ε) + M < 2
    linarith
  refine ⟨hA2, hcont, hnotlip, hopen, ?_⟩
  rintro ⟨C₁, hC₁, ε₀, hε₀, hclaim⟩
  let ε : ℝ := min (ε₀ / 2) (1 / (2 * (C₁ + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hC₁ε : C₁ * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (C₁ + 1)) := min_le_right _ _
    calc C₁ * ε ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁
      _ = (C₁ / (C₁ + 1)) * (1 / 2) := by field_simp [(by linarith : C₁ + 1 ≠ 0)]
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  obtain ⟨u, yHat, y, η, ηHat, hnorm, hobs, hyHat0, hηHat, hfail⟩ := hopen ε hε_pos
  obtain ⟨C₀, _, hC₀_bd⟩ := hclaim ε ⟨hε_pos, hε_lt⟩ u yHat y η ηHat hnorm hobs hyHat0 hηHat
  obtain ⟨t, ht0, ht_lt⟩ := hfail C₀ 1 (by norm_num) 0
  have hbd := hC₀_bd t ht0
  linarith

/-- Closed-loop counterexample showing that when uniform Lipschitz/derivative regularity on `d`
is omitted from Assumption `(A2)`, the continuous uniformly bounded disturbance `nonLipDisturbance`
(`|d(t)| ≤ 2`) admits a global closed-loop Filippov trajectory from `(0, 0, 0, 0)` for every `ε > 0`
and `c ∈ (0, 2)`, yet **every** global closed-loop trajectory fails
`s(t) → 0 ∧ η(t) → 0 ∧ y(t) → 0`. -/
theorem nonLipDisturbance_closedLoop_counterexample :
    ∀ ε > (0 : ℝ), ∀ c ∈ Ioo (0 : ℝ) 2,
      (∃ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        η 0 = 0 ∧ y 0 = 0 ∧ yHat 0 = 0 ∧ Z 0 = 0 ∧
        IsOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
          section5Kp section5ObserverGain section5StateFeedbackGain
          (Matrix.of fun _ _ ↦ 1) (1 / 2)
          (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp c)
          nonLipDisturbance ε 0 yHat y η Z ηHat) ∧
      (∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
          section5Kp section5ObserverGain section5StateFeedbackGain
          (Matrix.of fun _ _ ↦ 1) (1 / 2)
          (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp c)
          nonLipDisturbance ε 0 yHat y η Z ηHat →
        ¬ (Tendsto (fun t ↦ slidingVar section5StateFeedbackGain (ηHat t) (y t)) atTop (𝓝 0) ∧
            Tendsto η atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0))) := by
  intro ε hε c ⟨hc_pos, hc_lt2⟩
  refine ⟨exists_isOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
    section5Kp section5ObserverGain section5StateFeedbackGain (Matrix.of fun _ _ ↦ 1) (1 / 2)
    c ε 0 (by simp [section5Kp_def]) hc_pos.le hε
    (fun _ _ ↦ continuous_nonLipDisturbance.aestronglyMeasurable)
    (nonLipDisturbance_isUniformlyBoundedFrom 0) 0 0 0 0, ?_⟩
  intro yHat y η Z ηHat hsol ⟨hs_z, hη_z, hy_z⟩
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  have hη0_z : Tendsto (fun t ↦ (η t) 0) atTop (𝓝 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp hη_z
  have hηHat0_z : Tendsto (fun t ↦ (ηHat t) 0) atTop (𝓝 0) := by
    have hlin := (hy_z.sub hs_z).div_const (3 : ℝ)
    rw [sub_zero, zero_div] at hlin
    refine hlin.congr fun t ↦ ?_
    simp only [slidingVar_apply, matCLM_apply, Fin.sum_univ_one, section5StateFeedbackGain_apply]
    ring
  have hηHat_z : Tendsto ηHat atTop (𝓝 0) := by
    have hsc : Continuous (scalarToEuclid : ℝ → EuclideanSpace ℝ (Fin 1)) :=
      continuous_scalarToEuclid
    have ht := hsc.tendsto 0
    rw [scalarToEuclid_zero] at ht
    refine (ht.comp hηHat0_z).congr fun t ↦ ?_
    refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [scalarToEuclid_apply]
  let p : ℝ → ℝ := fun t ↦ 2 * (η t) 0 - (ηHat t) 0 + (1 / 2) * y t
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero, add_zero] using
      ((hη0_z.const_mul 2).sub hηHat0_z).add (hy_z.const_mul (1 / 2))
  let l : ℝ → ℝ := fun t ↦ auxFilterVar ε (yHat t) (y t)
  let pEta : ((EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pY : ((EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pYHat : ((EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pZ : ((EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (ℝ × EuclideanSpace ℝ (Fin 1)))
  let P_l : ((EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1))) →L[ℝ] ℝ :=
    (pYHat - pY).smulRight (1 / ε)
  have hP_l_eq : ∀ q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1)),
      P_l q = (q.2.1 - q.1.2) / ε := fun q ↦ by
    dsimp only [P_l, pYHat, pY]; simp [div_eq_mul_inv]
  have hl_ac : ∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn l 0 T := fun T hT ↦ by
    obtain ⟨v, hv_int, hrep, _⟩ := hinc.2 T hT
    refine ⟨fun s ↦ P_l (v s), ⟨P_l.integrable_comp hv_int.1, P_l.integrable_comp hv_int.2⟩,
      fun s hs ↦ ?_⟩
    have hsub : uIcc 0 s ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
    have h1 := congrArg P_l (hrep s hs)
    rw [map_add, ← P_l.intervalIntegral_comp_comm (hv_int.mono_set hsub), hP_l_eq, hP_l_eq] at h1
    simpa only [l, auxFilterVar_apply] using h1
  have hl_ae : ∀ T > (0 : ℝ), ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt l (-((nonLipDisturbance s + p s) + l s) / ε) s := fun T hT ↦ by
    obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T hT
    have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep
    have hPl_fun : l = fun r ↦ P_l ((η r, y r), (yHat r, Z r)) := funext fun r ↦ by
      dsimp only [l]; rw [hP_l_eq, auxFilterVar_apply]
    filter_upwards [hae_d, hae, ae_restrict_mem measurableSet_Icc] with s hdv hmem hs
    rcases hmem with ⟨u, _, hveq⟩
    have hderiv_pl : HasDerivAt l (P_l (v s)) s := by
      rw [hPl_fun]
      exact P_l.hasFDerivAt.comp_hasDerivAt s hdv
    have hηHat_s : Z s + matCLM section5ObserverGain (scalarToEuclid (y s)) = ηHat s :=
      (hηHat_eq s hs.1).symm
    refine hderiv_pl.congr_deriv ?_
    rw [hveq]
    dsimp only [P_l, pYHat, pY, p, l]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      hηHat_s, section5Bbar₁_def, section5Kp_def, auxFilterVar_apply, matCLM_apply,
      Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_one, section5Abar₁_apply]
    ring
  have hp_cont : ∀ T > (0 : ℝ), ContinuousOn p (Icc 0 T) := fun T _ ↦ by
    have hη_c : ContinuousOn η (Ici 0) := pEta.continuous.comp_continuousOn hinc.1
    have hy_c : ContinuousOn y (Ici 0) := pY.continuous.comp_continuousOn hinc.1
    have hZ_c : ContinuousOn Z (Ici 0) := pZ.continuous.comp_continuousOn hinc.1
    have hsc : Continuous (scalarToEuclid : ℝ → EuclideanSpace ℝ (Fin 1)) :=
      continuous_scalarToEuclid
    have hηHat_c : ContinuousOn ηHat (Ici 0) :=
      (hZ_c.add ((matCLM section5ObserverGain).continuous.comp_continuousOn
        (hsc.comp_continuousOn hy_c))).congr fun s hs ↦ hηHat_eq s hs
    have h0_c : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have h1 := ((h0_c.comp_continuousOn hη_c).const_mul 2).sub (h0_c.comp_continuousOn hηHat_c)
    exact (h1.add (hy_c.const_mul (1 / 2))).mono Icc_subset_Ici_self
  have h2c : 0 < 2 - c := by linarith
  let δ_half : ℝ := min (sStar ε / 2) ((2 - c) * ε / 32)
  have hδ_half : 0 < δ_half := lt_min (by linarith [sStar_pos hε]) (by positivity)
  have hδ_sStar : δ_half ≤ sStar ε / 2 := min_le_left _ _
  have hδ_lIdeal : ∀ s ∈ Icc (sStar ε - δ_half) (sStar ε + δ_half),
      |lIdeal ε s| ≤ (2 - c) / 8 := fun s hs ↦ by
    have hs0 : 0 ≤ s := by linarith [sStar_pos hε, hδ_sStar, hs.1]
    have hdist : |s - sStar ε| ≤ δ_half := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := abs_lIdeal_le hε hs0
    have h2 : (4 / ε) * |s - sStar ε| ≤ (4 / ε) * ((2 - c) * ε / 32) :=
      mul_le_mul_of_nonneg_left (hdist.trans (min_le_right _ _)) (by positivity)
    have h3 : (4 / ε) * ((2 - c) * ε / 32) = (2 - c) / 8 := by field_simp [hε.ne']; ring
    linarith
  let slack : ℝ → ℝ := fun t ↦ 2 * ‖η t‖ + (3 / 2) * |y t| + 4 * ‖ηHat t‖ + 4 * |y t|
  have hslack_tend : Tendsto slack atTop (𝓝 0) := by
    have hη_n : Tendsto (fun t ↦ ‖η t‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hη_z.norm
    have hy_a : Tendsto (fun t ↦ |y t|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hy_z.abs
    have hηHat_n : Tendsto (fun t ↦ ‖ηHat t‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hηHat_z.norm
    simpa only [slack, mul_zero, add_zero] using
      (((hη_n.const_mul 2).add (hy_a.const_mul (3 / 2))).add (hηHat_n.const_mul 4)).add
        (hy_a.const_mul 4)
  obtain ⟨T_sl, hTsl⟩ :=
    Metric.tendsto_atTop.mp hslack_tend ((2 - c) / 4) (by positivity)
  have hstep_y : ∀ K_min : ℕ, ∃ k ≥ K_min,
      (2 - c) * δ_half ≤ y (2 * k + 1 + sStar ε + δ_half) - y (2 * k + 1 + sStar ε - δ_half) := by
    intro K_min
    obtain ⟨K_sl, hKsl⟩ := exists_nat_gt (max 0 T_sl / 2)
    obtain ⟨k, hk_ge, hk_α, hk_close⟩ := nonLipDisturbance_filter_close hε hp_tend hl_ac hl_ae
      hp_cont (by positivity : 0 < (2 - c) / 8) (max K_min K_sl)
    have hk_min : K_min ≤ k := (le_max_left _ _).trans hk_ge
    have hk_sl : T_sl ≤ 2 * (k : ℝ) := by
      have h1 : (K_sl : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hk_ge)
      linarith [le_max_right (0 : ℝ) T_sl]
    let a_k : ℝ := 2 * k + 1 + (sStar ε - δ_half)
    let b_k : ℝ := 2 * k + 1 + (sStar ε + δ_half)
    have ha_k_eq : 2 * k + 1 + sStar ε - δ_half = a_k := by dsimp only [a_k]; ring
    have hb_k_eq : 2 * k + 1 + sStar ε + δ_half = b_k := by dsimp only [b_k]; ring
    have hab : a_k ≤ b_k := by dsimp only [a_k, b_k]; linarith [hδ_half]
    have ha_0 : 0 ≤ a_k := by dsimp only [a_k]; linarith [sStar_pos hε, hδ_sStar]
    have hb_2k2 : b_k ≤ 2 * k + 2 := by
      dsimp only [b_k]
      have h1 : sStar ε + δ_half ≤ 3 / 4 := by linarith [sStar_lt_half hε, hδ_sStar]
      linarith
    obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 (2 * k + 2) (by positivity)
    have hsub_u : uIcc a_k b_k ⊆ uIcc 0 (2 * k + 2) :=
      uIcc_subset_uIcc (mem_uIcc_of_le ha_0 (hab.trans hb_2k2))
        (mem_uIcc_of_le (ha_0.trans hab) hb_2k2)
    have hsub_icc : Icc a_k b_k ⊆ Icc 0 (2 * k + 2) := Icc_subset_Icc ha_0 hb_2k2
    have hvy_int : IntervalIntegrable (fun s ↦ pY (v s)) volume a_k b_k :=
      ⟨pY.integrable_comp (hv_int.mono_set hsub_u).1,
        pY.integrable_comp (hv_int.mono_set hsub_u).2⟩
    have hy_diff : y b_k - y a_k = ∫ s in a_k..b_k, pY (v s) := by
      have hsub_a : uIcc 0 a_k ⊆ uIcc 0 (2 * k + 2) :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ha_0 (hab.trans hb_2k2))
      have hsub_b : uIcc 0 b_k ⊆ uIcc 0 (2 * k + 2) :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (ha_0.trans hab) hb_2k2)
      have ha_eq := congrArg pY (hrep a_k ⟨ha_0, hab.trans hb_2k2⟩)
      have hb_eq := congrArg pY (hrep b_k ⟨ha_0.trans hab, hb_2k2⟩)
      change y a_k = pY (((η 0, y 0), (yHat 0, Z 0)) + ∫ r in (0 : ℝ)..a_k, v r) at ha_eq
      change y b_k = pY (((η 0, y 0), (yHat 0, Z 0)) + ∫ r in (0 : ℝ)..b_k, v r) at hb_eq
      rw [map_add, ← pY.intervalIntegral_comp_comm (hv_int.mono_set hsub_a)] at ha_eq
      rw [map_add, ← pY.intervalIntegral_comp_comm (hv_int.mono_set hsub_b)] at hb_eq
      have hv_all : IntervalIntegrable (fun s ↦ pY (v s)) volume 0 (2 * k + 2) :=
        ⟨pY.integrable_comp hv_int.1, pY.integrable_comp hv_int.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hv_all.mono_set hsub_a) (hv_all.mono_set hsub_u)
      dsimp only [pY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at ha_eq hb_eq hadj ⊢
      linarith
    have hae_ge : ∀ᵐ t ∂volume.restrict (Icc a_k b_k), (2 - c) / 2 ≤ pY (v t) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hae,
        ae_restrict_mem measurableSet_Icc] with t hmem ht_icc
      rcases hmem with ⟨u, hu_mem, hveq⟩
      obtain ⟨w, hw, hu_eq⟩ := mem_stateFeedbackSetValuedControl_iff.mp hu_mem
      have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
      have hsgn1 : |ODE.scalarSgn section5Kp| ≤ 1 :=
        (ODE.mem_setValuedSgn_iff.mp (ODE.scalarSgn_mem_setValuedSgn section5Kp)).1
      let s_loc : ℝ := t - (2 * k + 1)
      have hs_loc_sub : s_loc ∈ Icc (sStar ε - δ_half) (sStar ε + δ_half) := by
        dsimp only [s_loc, a_k, b_k] at ht_icc ⊢
        exact ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩
      have hs_loc_mem : s_loc ∈ Icc (rampAlpha k) 1 := by
        refine ⟨?_, ?_⟩
        · linarith [hs_loc_sub.1, hδ_sStar, hk_α]
        · linarith [hs_loc_sub.2, sStar_lt_half hε, hδ_sStar]
      have ht_eq : t = 2 * k + 1 + s_loc := by dsimp only [s_loc]; ring
      have hd_2 : nonLipDisturbance t = 2 := by
        rw [ht_eq]
        exact nonLipDisturbance_eq_two (by linarith [hs_loc_mem.1]) (by linarith [hs_loc_mem.2])
      have hl_bd : |l t| ≤ (2 - c) / 4 := by
        rw [ht_eq]
        have h1 := hk_close s_loc hs_loc_mem
        have h2 := hδ_lIdeal s_loc hs_loc_sub
        have htri : |l (2 * k + 1 + s_loc)| ≤
            |l (2 * k + 1 + s_loc) - lIdeal ε s_loc| + |lIdeal ε s_loc| := by
          calc |l (2 * k + 1 + s_loc)| =
                |(l (2 * k + 1 + s_loc) - lIdeal ε s_loc) + lIdeal ε s_loc| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      have hsl_bd : slack t ≤ (2 - c) / 4 := by
        have ht_ge : T_sl ≤ t := by
          have ha_2k : 2 * (k : ℝ) ≤ a_k := by
            dsimp only [a_k]; linarith [sStar_pos hε, hδ_sStar]
          exact hk_sl.trans (ha_2k.trans ht_icc.1)
        have hslack_nn : 0 ≤ slack t := by dsimp only [slack]; positivity
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hslack_nn] using (hTsl t ht_ge).le
      have hηHat_t : Z t + matCLM section5ObserverGain (scalarToEuclid (y t)) = ηHat t :=
        (hηHat_eq t (hsub_icc ht_icc).1).symm
      rw [hηHat_t] at hu_eq
      have norm_mat1x1_le : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, ‖M‖ ≤ |M 0 0| := fun M ↦ by
        rw [← opNorm_matCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
        rw [← abs_euclidScalar_eq_norm, euclidScalar_def, matCLM_apply, Fin.sum_univ_one, abs_mul,
          ← euclidScalar_def, abs_euclidScalar_eq_norm]
      have hρ_le :
          canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp c t (ηHat t) (y t) (l t) ≤
          4 * ‖ηHat t‖ + 4 * |y t| + |l t| + c := by
        rw [canonicalOutputFeedbackModulation_apply, section5Kp_def, abs_one, div_one]
        have hA1 : ‖section5Abar₁‖ ≤ 1 := by
          simpa using norm_mat1x1_le section5Abar₁
        have hB1 : |section5Bbar₁| = 1 := by simp [section5Bbar₁_def]
        have hKA : ‖section5StateFeedbackGain * section5A₀‖ ≤ 3 := by
          refine (norm_mat1x1_le _).trans_eq ?_
          simp [Matrix.mul_apply]
        have hKB : ‖section5StateFeedbackGain * section5B₀‖ ≤ 3 := by
          refine (norm_mat1x1_le _).trans_eq ?_
          simp [Matrix.mul_apply]
        have h1 := mul_le_mul_of_nonneg_right hA1 (norm_nonneg (ηHat t))
        have h2 := mul_le_mul_of_nonneg_right hKA (norm_nonneg (ηHat t))
        have h3 := mul_le_mul_of_nonneg_right hKB (abs_nonneg (y t))
        have h4 : |section5Bbar₁| * |y t| = |y t| := by rw [hB1, one_mul]
        linarith
      have hu_abs : |u| ≤ 4 * ‖ηHat t‖ + 4 * |y t| + |l t| + c := by
        rw [hu_eq, abs_mul, abs_mul, abs_neg]
        have hρ_nn : 0 ≤ canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
            section5Bbar₁ section5StateFeedbackGain section5Kp c t (ηHat t) (y t) (l t) := by
          rw [canonicalOutputFeedbackModulation_apply]; positivity
        rw [abs_of_nonneg hρ_nn]
        calc |ODE.scalarSgn section5Kp| *
                canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
                  section5Bbar₁ section5StateFeedbackGain section5Kp c t (ηHat t) (y t) (l t) *
                |w|
            ≤ 1 * (4 * ‖ηHat t‖ + 4 * |y t| + |l t| + c) * 1 :=
              mul_le_mul (mul_le_mul hsgn1 hρ_le hρ_nn zero_le_one) hw1 (abs_nonneg w)
                (by positivity)
          _ = 4 * ‖ηHat t‖ + 4 * |y t| + |l t| + c := by ring
      have hvy_eq : pY (v t) = 2 * (η t) 0 + (3 / 2) * y t + u + 2 := by
        have hv12 := congrArg (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) ×
            (ℝ × EuclideanSpace ℝ (Fin 1)) ↦ q.1.2) hveq
        dsimp only [pY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
        rw [hv12]
        simp only [matCLM_apply, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_one,
          section5Abar₁_apply, section5Bbar₁_def, section5Kp_def, hd_2]
        ring
      have hη0_le : |(η t) 0| ≤ ‖η t‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (η t) 0
      rw [hvy_eq]
      have hneg_u : -(4 * ‖ηHat t‖ + 4 * |y t| + |l t| + c) ≤ u := (abs_le.mp hu_abs).1
      have hneg_η : -‖η t‖ ≤ (η t) 0 := (abs_le.mp hη0_le).1
      have hneg_y : -|y t| ≤ y t := neg_abs_le (y t)
      dsimp only [slack] at hsl_bd
      linarith
    have hint_ge : (2 - c) / 2 * (b_k - a_k) ≤ ∫ s in a_k..b_k, pY (v s) := by
      have hconst : ∫ _ in a_k..b_k, (2 - c) / 2 = (2 - c) / 2 * (b_k - a_k) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const hvy_int hae_ge
    have hba_eq : b_k - a_k = 2 * δ_half := by dsimp only [a_k, b_k]; ring
    rw [← hy_diff, hba_eq] at hint_ge
    refine ⟨k, hk_min, ?_⟩
    rw [ha_k_eq, hb_k_eq]
    linarith
  have hpair : ∀ n : ℕ, ∃ k ≥ n,
      (2 - c) * δ_half ≤ y (2 * k + 1 + sStar ε + δ_half) - y (2 * k + 1 + sStar ε - δ_half) :=
    hstep_y
  choose k_seq hk_ge hk_diff using hpair
  have ha_top : Tendsto (fun n : ℕ ↦ 2 * (k_seq n : ℝ) + 1 + sStar ε - δ_half) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))
    have h1 : (n : ℝ) ≤ (k_seq n : ℝ) := Nat.cast_le.mpr (hk_ge n)
    linarith [sStar_pos hε, hδ_sStar]
  have hb_top : Tendsto (fun n : ℕ ↦ 2 * (k_seq n : ℝ) + 1 + sStar ε + δ_half) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))
    have h1 : (n : ℝ) ≤ (k_seq n : ℝ) := Nat.cast_le.mpr (hk_ge n)
    linarith [sStar_pos hε, hδ_sStar]
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      y (2 * k_seq n + 1 + sStar ε + δ_half) - y (2 * k_seq n + 1 + sStar ε - δ_half))
      atTop (𝓝 0) := by
    simpa only [sub_zero, Function.comp_apply] using (hy_z.comp hb_top).sub (hy_z.comp ha_top)
  obtain ⟨N, hN⟩ := (hdiff_zero.eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 - c) * δ_half))).exists
  linarith [hk_diff N]

end NonLipschitzDisturbanceCounterexamples

end Papers.arxiv_2608_15468
