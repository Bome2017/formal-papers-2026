module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.Defs
public import Papers.arxiv_2601_01502.ProbTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# i.i.d. Emulation Guarantees for Multiscale Experience Replay

This module formalizes the i.i.d. emulation analysis of Serial Skipped Experience Replay (SSER)
and Multiscale Experience Replay (MER) in Section 4.3 and Section 7.4 of Nakul, Li, and
Pananjady, *"Multiscale replay: A robust algorithm for stochastic variational inequalities with a
Markovian buffer"* (`arXiv:2601.01502`).

## Main declarations

- `IsStochasticLipschitz2`, `IsWassersteinMixing`: sample-argument Lipschitzness and multi-step
  `1`-Wasserstein contraction assumptions.
- `sser_trajectory_lipschitz`, `sser_trajectory_lipschitz_lp2`: trajectory Lipschitz bounds for
  the SSER error functional `‖x_{T+1} - xStar‖` on `PiLp 1` and `PiLp 2`.
- `wasserstein_bound`, `wasserstein_bound_lp2`: stationary `1`-Wasserstein trajectory coupling
  bounds between the subsampled Markov chain and the i.i.d. stationary product measure.
- `thm_emulate_iid`, `corollary_emulate_iid`: repaired expectation-error emulation bounds
  comparing Markovian SSER against i.i.d. stochastic approximation.
- `erratum_emulate_iid_counterexample`, `erratum_emulate_iid_counterexample_eighth`: explicit
  2-state stationary reversible Markov chains refuting the unguarded forms of Theorem 2 and its
  corollary in `arXiv:2601.01502`.

## Source correspondence

- `\label{assmp:wasserstein_mixing}`: `IsWassersteinMixing`.
- `\label{assmp:lipscitz2}`: `IsStochasticLipschitz2`.
- `\label{eq:convex_contraction}`–`\label{eq:lipschitz_bound_res}`: `sser_trajectory_lipschitz`,
  `sser_trajectory_lipschitz_lp2`.
- `\label{wasserstein_bound}` (repaired): `wasserstein_bound`, `wasserstein_bound_lp2`.
- `\label{thm:emulate_iid}`, `\label{corollary:emulate_iid}` (repaired): `thm_emulate_iid`,
  `corollary_emulate_iid`.

## Formalization Notes

In `arXiv:2601.01502` (Section 4.3, Theorem `thm:emulate_iid` / Eq. `corollary:emulate_iid`, and
Section 7.4, Lemma `wasserstein_bound`), the unguarded bounds omit both the stationary spread
factor `Δ_π = ∫ z, dist z.1 z.2 ∂(π.prod π)` (since `IsWassersteinMixing` is scale-invariant in
`Ξ`) and the sequential coupling future-tail geometric factor `(1 - c₀ ^ β)⁻¹`, and write
`exp (-β)` instead of `c₀ ^ β` without requiring `c₀ ≤ exp (-1)`. On the 2-state symmetric
reversible Markov chain on `Ξ = {-100, 100}` with `X = ℝ`, `F x = x`, `Ftilde x ξ = x + ξ / 100`,
`xStar = x₁ = 0`, `T = 4`, `η = 1 / 4`, `β = 3 * Real.log 2 > 1`, and `c₀ = Real.exp (-1)`, the
unguarded paper bound gives `3 * c₀ * (L2Tilde / L1Tilde) * √T * exp (-β) = 3 * exp (-1) / 400`,
whereas for stay probability `p = 2 / 3` (`τ_M = 1`, `k = 3 ≥ β * τ_M`) the exact discrepancy is
`176911 / 20155392 > 3 * exp (-1) / 400`, and at step eigenvalue `λ = 1 / 8 = exp (-β)`
(`p = 9 / 16`, `k = 1`) the exact discrepancy is `16133 / 524288 = 31.509765625 / 1024`
(whose 2-decimal-numerator approximation is `3151 / 102400`), also strictly exceeding
`3 * exp (-1) / 400`. See `erratum_emulate_iid_counterexample` and
`erratum_emulate_iid_counterexample_eighth`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2601_01502

/-! ### Additional Mixing and Regularity Assumptions -/

section Assumptions

/-- Uniform Lipschitz continuity of the stochastic operator `Ftilde` in its sample argument `ξ`
with constant `L2Tilde`. -/
def IsStochasticLipschitz2 {E Ξ : Type*} [NormedAddCommGroup E] [PseudoMetricSpace Ξ]
    (Ftilde : E → Ξ → E) (L2Tilde : ℝ) : Prop :=
  ∀ x : E, ∀ ξ₁ ξ₂ : Ξ, ‖Ftilde x ξ₁ - Ftilde x ξ₂‖ ≤ L2Tilde * dist ξ₁ ξ₂

theorem isStochasticLipschitz2_def {E Ξ : Type*} [NormedAddCommGroup E] [PseudoMetricSpace Ξ]
    (Ftilde : E → Ξ → E) (L2Tilde : ℝ) :
    IsStochasticLipschitz2 Ftilde L2Tilde ↔
      ∀ x : E, ∀ ξ₁ ξ₂ : Ξ, ‖Ftilde x ξ₁ - Ftilde x ξ₂‖ ≤ L2Tilde * dist ξ₁ ξ₂ :=
  Iff.rfl

@[simp, grind =]
theorem isStochasticLipschitz2_iff {E Ξ : Type*} [NormedAddCommGroup E] [PseudoMetricSpace Ξ]
    {Ftilde : E → Ξ → E} {L2Tilde : ℝ} :
    IsStochasticLipschitz2 Ftilde L2Tilde ↔
      ∀ x : E, ∀ ξ₁ ξ₂ : Ξ, ‖Ftilde x ξ₁ - Ftilde x ξ₂‖ ≤ L2Tilde * dist ξ₁ ξ₂ :=
  Iff.rfl

/-- `τM`-step `1`-Wasserstein contraction of a Markov kernel `P` with contraction factor `c₀`. -/
def IsWassersteinMixing {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    (P : Kernel Ξ Ξ) (τM : ℕ) (c₀ : ℝ) : Prop :=
  ∀ x y : Ξ, TauCeti.wassersteinEDist 1
    ((P ^ τM : Kernel Ξ Ξ) x) ((P ^ τM : Kernel Ξ Ξ) y) ≤ ENNReal.ofReal c₀ * edist x y

theorem isWassersteinMixing_def {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    (P : Kernel Ξ Ξ) (τM : ℕ) (c₀ : ℝ) :
    IsWassersteinMixing P τM c₀ ↔
      ∀ x y : Ξ, TauCeti.wassersteinEDist 1
        ((P ^ τM : Kernel Ξ Ξ) x) ((P ^ τM : Kernel Ξ Ξ) y) ≤ ENNReal.ofReal c₀ * edist x y :=
  Iff.rfl

@[simp, grind =]
theorem isWassersteinMixing_iff {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    {P : Kernel Ξ Ξ} {τM : ℕ} {c₀ : ℝ} :
    IsWassersteinMixing P τM c₀ ↔
      ∀ x y : Ξ, TauCeti.wassersteinEDist 1
        ((P ^ τM : Kernel Ξ Ξ) x) ((P ^ τM : Kernel Ξ Ξ) y) ≤ ENNReal.ofReal c₀ * edist x y :=
  Iff.rfl

end Assumptions

/-! ### Trajectory Lipschitz Continuity of SSER -/

section TrajectoryLipschitz

/-- Embeds a finite tuple `w : Fin T → Ξ` (`1 ≤ T`) into a `1`-indexed sample stream `ℕ → Ξ`
agreeing with `w ⟨s - 1, _⟩` for `1 ≤ s ≤ T`. -/
def sampleStreamOfFin {Ξ : Type*} {T : ℕ} (hT : 1 ≤ T) (w : Fin T → Ξ) : ℕ → Ξ :=
  fun s ↦ if h : 1 ≤ s ∧ s ≤ T then w ⟨s - 1, by omega⟩ else w ⟨0, hT⟩

private lemma epochSampleSchedule_sampleStreamOfFin {Ξ : Type*} {T : ℕ} (hT : 1 ≤ T)
    (w : Fin T → Ξ) {i : ℕ} (hi : i < T) :
    epochSampleSchedule (sampleStreamOfFin hT w) 1 i = w ⟨i, hi⟩ := by
  change sampleStreamOfFin hT w ((i + 1) * 1) = w ⟨i, hi⟩
  dsimp only [sampleStreamOfFin]
  split_ifs with h
  · simp only [mul_one, Nat.add_sub_cancel]
  · exfalso; exact h ⟨by omega, by omega⟩

private lemma saEpochIterates_eq_of_lt {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (x₁ : E) (s₁ s₂ : ℕ → Ξ) (t : ℕ)
    (hs : ∀ i < t, s₁ i = s₂ i) :
    saEpochIterates X Ftilde η x₁ s₁ t = saEpochIterates X Ftilde η x₁ s₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [saEpochIterates_succ, saEpochIterates_succ,
      ih (fun i hi ↦ hs i (Nat.lt_succ_of_lt hi)), hs t (Nat.lt_succ_self t)]

/-- Evaluating `sserIterate` at step `T + 1` with skipping gap `stepSkip` equals evaluating
`sserIterate` with unit gap on the embedded `T`-tuple of subsampled realizations. -/
theorem sserIterate_eq_sampleStreamOfFin {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (x₁ : E)
    (ξ : ℕ → Ξ) (stepSkip : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    sserIterate X Ftilde η x₁ ξ stepSkip (T + 1) =
      sserIterate X Ftilde η x₁
        (sampleStreamOfFin hT (fun i : Fin T ↦ ξ ((i.1 + 1) * stepSkip))) 1 (T + 1) := by
  rw [sserIterate_add_one, sserIterate_add_one]
  refine saEpochIterates_eq_of_lt X Ftilde η x₁ _ _ T fun i hi ↦ ?_
  rw [epochSampleSchedule_sampleStreamOfFin hT _ hi]
  rfl

private lemma sser_step_dist_le {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [PseudoMetricSpace Ξ] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {Ftilde : E → Ξ → E} {L1Tilde L2Tilde : ℝ}
    (hL1 : IsStochasticLipschitz1 Ftilde L1Tilde) (hL2 : IsStochasticLipschitz2 Ftilde L2Tilde)
    {η : ℝ} (hη : 0 ≤ η) (x y : E) (ξ₁ ξ₂ : Ξ) :
    ‖viProjStep X η x (Ftilde x ξ₁) - viProjStep X η y (Ftilde y ξ₂)‖ ≤
      (1 + η * L1Tilde) * ‖x - y‖ + η * L2Tilde * dist ξ₁ ξ₂ := by
  have hproj := viProjStep_nonexpansive hX_ne hX_closed hX_conv
    (x - η • Ftilde x ξ₁) (y - η • Ftilde y ξ₂)
  rw [← viProjStep_def, ← viProjStep_def] at hproj
  have hsplit : (x - η • Ftilde x ξ₁) - (y - η • Ftilde y ξ₂) =
      (x - y) - η • (Ftilde x ξ₁ - Ftilde y ξ₂) := by module
  have htri : ‖(x - y) - η • (Ftilde x ξ₁ - Ftilde y ξ₂)‖ ≤
      ‖x - y‖ + η * ‖Ftilde x ξ₁ - Ftilde y ξ₂‖ := by
    calc ‖(x - y) - η • (Ftilde x ξ₁ - Ftilde y ξ₂)‖
        ≤ ‖x - y‖ + ‖η • (Ftilde x ξ₁ - Ftilde y ξ₂)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + η * ‖Ftilde x ξ₁ - Ftilde y ξ₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη]
  rw [← hsplit] at htri
  have hFsplit : Ftilde x ξ₁ - Ftilde y ξ₂ =
      (Ftilde x ξ₁ - Ftilde y ξ₁) + (Ftilde y ξ₁ - Ftilde y ξ₂) := by abel
  have hFnorm : ‖Ftilde x ξ₁ - Ftilde y ξ₂‖ ≤ L1Tilde * ‖x - y‖ + L2Tilde * dist ξ₁ ξ₂ := by
    calc ‖Ftilde x ξ₁ - Ftilde y ξ₂‖
        = ‖(Ftilde x ξ₁ - Ftilde y ξ₁) + (Ftilde y ξ₁ - Ftilde y ξ₂)‖ := congrArg norm hFsplit
      _ ≤ ‖Ftilde x ξ₁ - Ftilde y ξ₁‖ + ‖Ftilde y ξ₁ - Ftilde y ξ₂‖ := norm_add_le _ _
      _ ≤ L1Tilde * ‖x - y‖ + L2Tilde * dist ξ₁ ξ₂ := add_le_add (hL1 x y ξ₁) (hL2 y ξ₁ ξ₂)
  have hmul : η * ‖Ftilde x ξ₁ - Ftilde y ξ₂‖ ≤
      η * L1Tilde * ‖x - y‖ + η * L2Tilde * dist ξ₁ ξ₂ := by
    calc η * ‖Ftilde x ξ₁ - Ftilde y ξ₂‖
        ≤ η * (L1Tilde * ‖x - y‖ + L2Tilde * dist ξ₁ ξ₂) := mul_le_mul_of_nonneg_left hFnorm hη
      _ = η * L1Tilde * ‖x - y‖ + η * L2Tilde * dist ξ₁ ξ₂ := by ring
  linarith

private lemma sserIterate_dist_le_sum {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [PseudoMetricSpace Ξ] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {Ftilde : E → Ξ → E} {L1Tilde L2Tilde : ℝ}
    (hL1 : IsStochasticLipschitz1 Ftilde L1Tilde) (hL1_nn : 0 ≤ L1Tilde)
    (hL2 : IsStochasticLipschitz2 Ftilde L2Tilde) (hL2_nn : 0 ≤ L2Tilde)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 ≤ η) (x₁ : E) (u v : Fin T → Ξ) :
    ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT u) 1 (T + 1) -
        sserIterate X Ftilde η x₁ (sampleStreamOfFin hT v) 1 (T + 1)‖ ≤
      η * L2Tilde * (1 + η * L1Tilde) ^ T * ∑ i : Fin T, dist (u i) (v i) := by
  rw [sserIterate_add_one, sserIterate_add_one]
  set r : ℝ := 1 + η * L1Tilde
  have hr_ge : 1 ≤ r := by dsimp [r]; linarith [mul_nonneg hη hL1_nn]
  have hr_nn : 0 ≤ r := by linarith
  have hprefix : ∀ t ≤ T,
      ‖saEpochIterates X Ftilde η x₁ (epochSampleSchedule (sampleStreamOfFin hT u) 1) t -
          saEpochIterates X Ftilde η x₁ (epochSampleSchedule (sampleStreamOfFin hT v) 1) t‖ ≤
        η * L2Tilde * r ^ t *
          ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t), dist (u i) (v i) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < T := ht
      have hih := ih (Nat.le_of_lt ht_lt)
      rw [saEpochIterates_succ, saEpochIterates_succ,
        epochSampleSchedule_sampleStreamOfFin hT u ht_lt,
        epochSampleSchedule_sampleStreamOfFin hT v ht_lt]
      have hstep := sser_step_dist_le hX_ne hX_closed hX_conv hL1 hL2 hη
        (saEpochIterates X Ftilde η x₁ (epochSampleSchedule (sampleStreamOfFin hT u) 1) t)
        (saEpochIterates X Ftilde η x₁ (epochSampleSchedule (sampleStreamOfFin hT v) 1) t)
        (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩)
      change _ ≤ r * _ + η * L2Tilde * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) at hstep
      have h1_le_pow : 1 ≤ r ^ (t + 1) := one_le_pow₀ hr_ge
      have hdist_nn : 0 ≤ dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) := dist_nonneg
      have hterm2 : η * L2Tilde * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) ≤
          η * L2Tilde * r ^ (t + 1) * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) := by
        have hηL2 : 0 ≤ η * L2Tilde := mul_nonneg hη hL2_nn
        calc η * L2Tilde * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩)
            = η * L2Tilde * 1 * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) := by ring
          _ ≤ η * L2Tilde * r ^ (t + 1) * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) := by gcongr
      have hterm1 : r * ‖saEpochIterates X Ftilde η x₁
            (epochSampleSchedule (sampleStreamOfFin hT u) 1) t -
          saEpochIterates X Ftilde η x₁
            (epochSampleSchedule (sampleStreamOfFin hT v) 1) t‖ ≤
          η * L2Tilde * r ^ (t + 1) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t), dist (u i) (v i) := by
        calc r * ‖saEpochIterates X Ftilde η x₁
              (epochSampleSchedule (sampleStreamOfFin hT u) 1) t -
            saEpochIterates X Ftilde η x₁
              (epochSampleSchedule (sampleStreamOfFin hT v) 1) t‖
            ≤ r * (η * L2Tilde * r ^ t *
                ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t), dist (u i) (v i)) :=
              mul_le_mul_of_nonneg_left hih hr_nn
          _ = η * L2Tilde * r ^ (t + 1) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t), dist (u i) (v i) := by
              rw [pow_succ']; ring
      have hsum_split :
          (∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t), dist (u i) (v i)) +
            dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t + 1), dist (u i) (v i) := by
        have hfilter : Finset.univ.filter (fun i : Fin T ↦ i.1 < t + 1) =
            insert ⟨t, ht_lt⟩ (Finset.univ.filter (fun i : Fin T ↦ i.1 < t)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hfilter, Finset.sum_insert (by simp)]
        ring
      calc ‖viProjStep X η _ _ - viProjStep X η _ _‖
          ≤ r * _ + η * L2Tilde * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) := hstep
        _ ≤ η * L2Tilde * r ^ (t + 1) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t), dist (u i) (v i) +
            η * L2Tilde * r ^ (t + 1) * dist (u ⟨t, ht_lt⟩) (v ⟨t, ht_lt⟩) :=
          add_le_add hterm1 hterm2
        _ = η * L2Tilde * r ^ (t + 1) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 < t + 1), dist (u i) (v i) := by
          rw [← mul_add, hsum_split]
  have hT_eq : Finset.univ.filter (fun i : Fin T ↦ i.1 < T) = Finset.univ := by
    ext i; simp
  simpa only [hT_eq] using hprefix T le_rfl

private lemma traj_lip_const_le {L1Tilde L2Tilde η : ℝ} (hL1 : 0 < L1Tilde) (hL2 : 0 ≤ L2Tilde)
    {T : ℕ} (hT : 1 ≤ T) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (L1Tilde * T)) :
    η * L2Tilde * (1 + η * L1Tilde) ^ T ≤ 3 * L2Tilde / (T * L1Tilde) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hηL1_le : η * L1Tilde ≤ 1 / (T : ℝ) := by
    calc η * L1Tilde ≤ (1 / (L1Tilde * T)) * L1Tilde := mul_le_mul_of_nonneg_right hη1 hL1.le
      _ = 1 / (T : ℝ) := by field_simp
  have hpow_le : (1 + η * L1Tilde) ^ T ≤ 3 := by
    have h1 : (1 + η * L1Tilde) ^ T ≤ (1 + (1 : ℝ) / T) ^ T :=
      pow_le_pow_left₀ (by positivity) (by linarith) T
    have h2 : (1 + (1 : ℝ) / T) ^ T ≤ Real.exp 1 := one_add_div_pow_le_exp zero_le_one hT
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hηL2_le : η * L2Tilde ≤ L2Tilde / (T * L1Tilde) := by
    calc η * L2Tilde ≤ (1 / (L1Tilde * T)) * L2Tilde := mul_le_mul_of_nonneg_right hη1 hL2
      _ = L2Tilde / (T * L1Tilde) := by ring
  calc η * L2Tilde * (1 + η * L1Tilde) ^ T
      ≤ (L2Tilde / (T * L1Tilde)) * 3 := mul_le_mul hηL2_le hpow_le (by positivity) (by positivity)
    _ = 3 * L2Tilde / (T * L1Tilde) := by ring

private lemma pilp1_dist_eq_sum {Ξ : Type*} [PseudoMetricSpace Ξ] {T : ℕ}
    (u v : PiLp 1 (fun _ : Fin T ↦ Ξ)) :
    dist u v = ∑ i : Fin T, dist (u i) (v i) := by
  rw [dist_edist, PiLp.edist_eq_sum (p := 1) (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one, edist_dist]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal dist_nonneg

private lemma pilp2_dist_eq_sqrt_sum {Ξ : Type*} [PseudoMetricSpace Ξ] {T : ℕ}
    (u v : PiLp 2 (fun _ : Fin T ↦ Ξ)) :
    dist u v = Real.sqrt (∑ i : Fin T, dist (u i) (v i) ^ 2) := by
  rw [dist_edist, PiLp.edist_eq_sum (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div, edist_dist]
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) ENNReal.ofReal_ne_top), Real.sqrt_eq_rpow, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal dist_nonneg, Real.rpow_two]

/-- Trajectory Lipschitz bound on `PiLp 1 (fun _ : Fin T ↦ Ξ)` for the SSER error functional
`ξ ↦ ‖x_{T+1}(ξ) - xStar‖`. -/
theorem sser_trajectory_lipschitz {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [PseudoMetricSpace Ξ] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {Ftilde : E → Ξ → E} {L1Tilde L2Tilde : ℝ}
    (hL1 : IsStochasticLipschitz1 Ftilde L1Tilde) (hL1_pos : 0 < L1Tilde)
    (hL2 : IsStochasticLipschitz2 Ftilde L2Tilde) (hL2_nonneg : 0 ≤ L2Tilde)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / (L1Tilde * T))
    (x₁ xStar : E) :
    LipschitzWith ⟨3 * L2Tilde / (T * L1Tilde), by positivity⟩
      (fun ξ : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦
        ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp ξ)) 1 (T + 1) - xStar‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq]
  have hrev := abs_norm_sub_norm_le
    (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) - xStar)
    (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) - xStar)
  have hsub_eq : (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) -
      xStar) - (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) -
      xStar) = sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) -
      sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) := by abel
  rw [hsub_eq] at hrev
  have htraj := sserIterate_dist_le_sum hX_ne hX_closed hX_conv hL1 hL1_pos.le hL2 hL2_nonneg
    hT hη_nonneg x₁ (WithLp.ofLp u) (WithLp.ofLp v)
  have hconst := traj_lip_const_le hL1_pos hL2_nonneg hT hη_nonneg hη_le
  calc |‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) - xStar‖ -
        ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) - xStar‖|
      ≤ ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) -
          sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1)‖ := hrev
    _ ≤ η * L2Tilde * (1 + η * L1Tilde) ^ T * ∑ i : Fin T, dist (u i) (v i) := htraj
    _ ≤ (3 * L2Tilde / (T * L1Tilde)) * ∑ i : Fin T, dist (u i) (v i) :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    _ = (3 * L2Tilde / (T * L1Tilde)) * dist u v := by rw [pilp1_dist_eq_sum]

/-- Trajectory Lipschitz bound on `PiLp 2 (fun _ : Fin T ↦ Ξ)` for the SSER error functional
`ξ ↦ ‖x_{T+1}(ξ) - xStar‖`. -/
theorem sser_trajectory_lipschitz_lp2 {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [PseudoMetricSpace Ξ] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {Ftilde : E → Ξ → E} {L1Tilde L2Tilde : ℝ}
    (hL1 : IsStochasticLipschitz1 Ftilde L1Tilde) (hL1_pos : 0 < L1Tilde)
    (hL2 : IsStochasticLipschitz2 Ftilde L2Tilde) (hL2_nonneg : 0 ≤ L2Tilde)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / (L1Tilde * T))
    (x₁ xStar : E) :
    LipschitzWith ⟨Real.sqrt T * (3 * L2Tilde / (T * L1Tilde)), by positivity⟩
      (fun ξ : PiLp 2 (fun _ : Fin T ↦ Ξ) ↦
        ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp ξ)) 1 (T + 1) - xStar‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq]
  have hrev := abs_norm_sub_norm_le
    (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) - xStar)
    (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) - xStar)
  have hsub_eq : (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) -
      xStar) - (sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) -
      xStar) = sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) -
      sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) := by abel
  rw [hsub_eq] at hrev
  have htraj := sserIterate_dist_le_sum hX_ne hX_closed hX_conv hL1 hL1_pos.le hL2 hL2_nonneg
    hT hη_nonneg x₁ (WithLp.ofLp u) (WithLp.ofLp v)
  have hconst := traj_lip_const_le hL1_pos hL2_nonneg hT hη_nonneg hη_le
  have hcs : ∑ i : Fin T, dist (u i) (v i) ≤ Real.sqrt T * dist u v := by
    have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin T))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ dist (u i) (v i))
    have h1 : ∑ _ : Fin T, (1 : ℝ) ^ 2 = (T : ℝ) := by simp
    simpa [h1, ← pilp2_dist_eq_sqrt_sum u v] using hsq
  calc |‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) - xStar‖ -
        ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1) - xStar‖|
      ≤ ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp u)) 1 (T + 1) -
          sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp v)) 1 (T + 1)‖ := hrev
    _ ≤ η * L2Tilde * (1 + η * L1Tilde) ^ T * ∑ i : Fin T, dist (u i) (v i) := htraj
    _ ≤ (3 * L2Tilde / (T * L1Tilde)) * ∑ i : Fin T, dist (u i) (v i) :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    _ ≤ (3 * L2Tilde / (T * L1Tilde)) * (Real.sqrt T * dist u v) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt T * (3 * L2Tilde / (T * L1Tilde))) * dist u v := by ring

end TrajectoryLipschitz

/-! ### Stationary 1-Wasserstein Trajectory Coupling Bounds -/

section WassersteinTrajectoryBounds

private lemma hasFiniteMoment_one_of_integrable_prod {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π)) :
    TauCeti.HasFiniteMoment 1 π := by
  obtain ⟨x₀, hx₀⟩ := ((integrable_prod_iff hΔ.aestronglyMeasurable).mp hΔ).1.exists
  exact TauCeti.hasFiniteMoment_def.mpr ⟨x₀, memLp_dist_iff_memLp_edist.1
    (memLp_one_iff_integrable.2 (by simpa only [dist_comm] using hx₀))⟩

private lemma hasFiniteMoment_kernel_of_stationary {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (hπ_stat : κ ∘ₘ π = π) {θ : ℝ}
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hπ_mom : TauCeti.HasFiniteMoment 1 π) (x : Ξ) :
    TauCeti.HasFiniteMoment 1 (κ x) := by
  have : StandardBorelSpace Ξ := inferInstance
  obtain ⟨a⟩ := Measure.nonempty_of_neZero π
  have ha' : ∫⁻ z : Ξ, edist a z ∂(κ ∘ₘ π) < ∞ := by
    rw [hπ_stat]
    have h1 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero
      ENNReal.one_ne_top a π).1 hπ_mom
    simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using h1.lt_top
  change ∫⁻ z : Ξ, edist a z ∂(π.bind κ) < ∞ at ha'
  have hmeas : Measurable (fun y : Ξ ↦ edist a y) :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  rw [Measure.lintegral_bind κ.aemeasurable hmeas.aemeasurable] at ha'
  obtain ⟨y₀, hy₀⟩ := (ae_lt_top hmeas.lintegral_kernel ha'.ne).exists
  have hmy₀ : TauCeti.HasFiniteMoment 1 (κ y₀) := by
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero
      ENNReal.one_ne_top a (κ y₀)).2 ?_
    simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using hy₀.ne
  have hW : TauCeti.wassersteinEDist 1 (κ y₀) (κ x) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top y₀ x)) (hκ y₀ x)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hmy₀).2 hW

/-- Iterating a `τM`-step `c₀`-Wasserstein contraction `m` times yields an `(m * τM)`-step
`c₀ ^ (m : ℝ)`-Wasserstein contraction when `P` preserves a finite-spread stationary measure `π`. -/
theorem isWassersteinMixing_mul {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [SecondCountableTopology Ξ] [CompleteSpace Ξ] (P : Kernel Ξ Ξ) [IsMarkovKernel P]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    {τM : ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hP : IsWassersteinMixing P τM c₀) (m : ℕ) :
    IsWassersteinMixing P (m * τM) (c₀ ^ (m : ℝ)) := by
  intro x y
  have hpow : (P ^ τM : Kernel Ξ Ξ) ∘ₘ π = π := Kernel.Invariant.pow_comp hπ_stat τM
  have hπ_mom := hasFiniteMoment_one_of_integrable_prod π hΔ
  have hMom := hasFiniteMoment_kernel_of_stationary (P ^ τM : Kernel Ξ Ξ) π hpow hP hπ_mom
  have hW := wassersteinEDist_pow_le (P ^ τM : Kernel Ξ Ξ) hc₀ hP hMom m x y
  rw [mul_comm m τM, pow_mul, Real.rpow_natCast]
  exact hW

/-- Subsampling a stationary Markov chain at multiples `(i + 1) * k` produces a stationary
Markov chain with transition kernel `P ^ k` on `PiLp 1`. -/
theorem markovLpLaw_subsample_eq {Ξ : Type*} [MeasurableSpace Ξ] (P : Kernel Ξ Ξ)
    [IsMarkovKernel P] (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π)
    (k T : ℕ) :
    (TauCeti.Probability.markovChainLaw π P).map
        (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x ((i.1 + 1) * k))) =
      (TauCeti.Probability.markovChainLaw π (P ^ k : Kernel Ξ Ξ)).map
        (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1)) := by
  have hpow : (P ^ k : Kernel Ξ Ξ) ∘ₘ π = π := Kernel.Invariant.pow_comp hπ_stat k
  have hsub := markovChainLaw_map_subsample π P k k
  rw [hpow] at hsub
  let φ : (ℕ → Ξ) → PiLp 1 (fun _ : Fin T ↦ Ξ) :=
    fun y ↦ WithLp.toLp 1 (fun i : Fin T ↦ y i.1)
  have hφ : Measurable φ := (WithLp.measurable_toLp 1 _).comp (by fun_prop)
  have hcomp : (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x ((i.1 + 1) * k))) =
      φ ∘ (fun x (i : ℕ) ↦ x (k + i * k)) := by
    funext x; simp [φ, add_mul, one_mul, add_comm]
  rw [hcomp, ← Measure.map_map hφ (by fun_prop), hsub]

/-- Subsampling a stationary Markov chain at multiples `(i + 1) * k` produces a stationary
Markov chain with transition kernel `P ^ k` on `PiLp 2`. -/
theorem markovLpLaw2_subsample_eq {Ξ : Type*} [MeasurableSpace Ξ] (P : Kernel Ξ Ξ)
    [IsMarkovKernel P] (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π)
    (k T : ℕ) :
    (TauCeti.Probability.markovChainLaw π P).map
        (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x ((i.1 + 1) * k))) =
      (TauCeti.Probability.markovChainLaw π (P ^ k : Kernel Ξ Ξ)).map
        (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x i.1)) := by
  have hpow : (P ^ k : Kernel Ξ Ξ) ∘ₘ π = π := Kernel.Invariant.pow_comp hπ_stat k
  have hsub := markovChainLaw_map_subsample π P k k
  rw [hpow] at hsub
  let φ : (ℕ → Ξ) → PiLp 2 (fun _ : Fin T ↦ Ξ) :=
    fun y ↦ WithLp.toLp 2 (fun i : Fin T ↦ y i.1)
  have hφ : Measurable φ := (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  have hcomp : (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x ((i.1 + 1) * k))) =
      φ ∘ (fun x (i : ℕ) ↦ x (k + i * k)) := by
    funext x; simp [φ, add_mul, one_mul, add_comm]
  rw [hcomp, ← Measure.map_map hφ (by fun_prop), hsub]

/-- Sequential `1`-Wasserstein trajectory coupling bound on `PiLp 1` between the `k`-subsampled
stationary Markov trajectory and the i.i.d. stationary product measure, with stationary spread
factor `Δ_π = ∫ z, dist z.1 z.2 ∂(π.prod π)` and future-tail geometric factor
`c₀ ^ β / (1 - c₀ ^ β)`. -/
theorem wasserstein_bound {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [SecondCountableTopology Ξ] [CompleteSpace Ξ] (P : Kernel Ξ Ξ) [IsMarkovKernel P]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π) (k : ℕ)
    {c₀ β : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hc₀_lt : c₀ < 1) (hβ_pos : 0 < β)
    (hP : IsWassersteinMixing P k (c₀ ^ β))
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π)) (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw π P).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x ((i.1 + 1) * k))))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)) ≤
      ENNReal.ofReal ((T : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) *
        (c₀ ^ β / (1 - c₀ ^ β))) := by
  have hpow : (P ^ k : Kernel Ξ Ξ) ∘ₘ π = π := Kernel.Invariant.pow_comp hπ_stat k
  have hθ0 : 0 ≤ c₀ ^ β := Real.rpow_nonneg hc₀_nonneg β
  have hθ1 : c₀ ^ β < 1 := Real.rpow_lt_one hc₀_nonneg hc₀_lt hβ_pos
  rw [markovLpLaw_subsample_eq P π hπ_stat k T]
  have hbase := wasserstein_markov_traj_bound_stationary (P ^ k : Kernel Ξ Ξ) π hpow
    hθ0 hθ1 hP hΔ T
  refine hbase.trans_eq ?_
  congr 1; ring

/-- Sequential `1`-Wasserstein trajectory coupling bound transported to the `PiLp 2` trajectory
metric. -/
theorem wasserstein_bound_lp2 {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [SecondCountableTopology Ξ] [CompleteSpace Ξ] (P : Kernel Ξ Ξ) [IsMarkovKernel P]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π) (k : ℕ)
    {c₀ β : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hc₀_lt : c₀ < 1) (hβ_pos : 0 < β)
    (hP : IsWassersteinMixing P k (c₀ ^ β))
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π)) (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw π P).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x ((i.1 + 1) * k))))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 2)) ≤
      ENNReal.ofReal ((T : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) *
        (c₀ ^ β / (1 - c₀ ^ β))) := by
  have hpow : (P ^ k : Kernel Ξ Ξ) ∘ₘ π = π := Kernel.Invariant.pow_comp hπ_stat k
  have hθ0 : 0 ≤ c₀ ^ β := Real.rpow_nonneg hc₀_nonneg β
  have hθ1 : c₀ ^ β < 1 := Real.rpow_lt_one hc₀_nonneg hc₀_lt hβ_pos
  rw [markovLpLaw2_subsample_eq P π hπ_stat k T]
  have hbase := wasserstein_markov_traj_bound_stationary_lp2 (P ^ k : Kernel Ξ Ξ) π hpow
    hθ0 hθ1 hP hΔ T
  refine hbase.trans_eq ?_
  congr 1; ring

end WassersteinTrajectoryBounds

/-! ### Repaired i.i.d. Emulation Theorem and Corollary -/

section EmulationTheorems

private lemma integrable_lipschitzWith_of_marginals {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
    (π : Measure Ξ) [IsProbabilityMeasure π]
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    {T : ℕ} (μ : Measure (PiLp 1 (fun _ : Fin T ↦ Ξ))) [IsProbabilityMeasure μ]
    (hmarg : ∀ i : Fin T, μ.map (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ w i) = π)
    {h : PiLp 1 (fun _ : Fin T ↦ Ξ) → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) :
    Integrable h μ := by
  obtain ⟨x₀, hx₀⟩ := ((integrable_prod_iff hΔ.aestronglyMeasurable).mp hΔ).1.exists
  have hx₀_int : Integrable (fun y : Ξ ↦ dist y x₀) π := by
    simpa only [dist_comm] using hx₀
  let w₀ : PiLp 1 (fun _ : Fin T ↦ Ξ) := WithLp.toLp 1 (fun _ ↦ x₀)
  have hcoord_int :
      ∀ i : Fin T, Integrable (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ dist (w i) x₀) μ := by
    intro i
    have hmap : Measure.map ((fun f : Fin T → Ξ ↦ f i) ∘ WithLp.ofLp) μ = π := hmarg i
    have hint := (integrable_map_measure (continuous_id.dist continuous_const).aestronglyMeasurable
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 1 _)).aemeasurable).1
      (by rw [hmap]; exact hx₀_int)
    exact hint
  have hsum_int : Integrable (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦
      ∑ i : Fin T, dist (w i) x₀) μ := by
    have haux : ∀ s : Finset (Fin T),
        Integrable (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ ∑ i ∈ s, dist (w i) x₀) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        convert (hcoord_int a).add ih using 1
        ext w
        simp [Finset.sum_insert ha]
    exact haux Finset.univ
  have hbound_int : Integrable (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦
      |h w₀| + (K : ℝ) * ∑ i : Fin T, dist (w i) x₀) μ :=
    (integrable_const _).add (hsum_int.const_mul _)
  refine hbound_int.mono' hh.continuous.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs : |h w| - |h w₀| ≤ |h w - h w₀| := abs_sub_abs_le_abs_sub (h w) (h w₀)
  have hlip : |h w - h w₀| ≤ (K : ℝ) * dist w w₀ := by
    rw [← Real.dist_eq]
    exact hh.dist_le_mul w w₀
  have hdist : dist w w₀ = ∑ i : Fin T, dist (w i) x₀ := pilp1_dist_eq_sum w w₀
  rw [hdist] at hlip
  linarith

/-- Subsampling an i.i.d. sequence on `ℕ` at positive multiples `(i + 1) * k` (`1 ≤ k`)
yields the `T`-fold i.i.d. product measure on `Fin T → Ξ`. -/
theorem map_pi_subsample_eq_of_iIndepFun {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (π : Measure Ξ) [IsProbabilityMeasure π] (μΩtilde : Measure Ω)
    (ξtilde : ℕ → Ω → Ξ) (hξtilde_meas : ∀ n, Measurable (ξtilde n))
    (hIndep : ProbabilityTheory.iIndepFun ξtilde μΩtilde)
    (hIdent : ∀ n, μΩtilde.map (ξtilde n) = π) {k : ℕ} (hk : 1 ≤ k) (T : ℕ) :
    μΩtilde.map (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) =
      Measure.pi (fun _ : Fin T ↦ π) := by
  refine (Measure.pi_eq (μ := fun _ : Fin T ↦ π) fun s hs ↦ ?_).symm
  have hinj : Function.Injective (fun i : Fin T ↦ (i.1 + 1) * k) := by
    intro i j hij
    have hij' : i.1 + 1 = j.1 + 1 := Nat.eq_of_mul_eq_mul_right hk hij
    exact Fin.ext (by omega)
  have hpre : (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) ⁻¹' (Set.univ.pi s) =
      ⋂ i : Fin T, ξtilde ((i.1 + 1) * k) ⁻¹' (s i) := by
    ext ω; simp
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre,
    (hIndep.precomp hinj).meas_iInter (fun i ↦ ⟨s i, hs i, rfl⟩)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply (hξtilde_meas _) (hs i), hIdent]

/-- Expectation-error difference bound comparing `T` steps of Markovian SSER with skipping gap `k`
against `T` steps of i.i.d. SA, including the stationary spread factor
`Δ_π = ∫ z, dist z.1 z.2 ∂(π.prod π)` and future-tail geometric factor `c₀ ^ β / (1 - c₀ ^ β)`. -/
theorem thm_emulate_iid {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {Ftilde : E → Ξ → E} {L1Tilde L2Tilde : ℝ}
    (hL1 : IsStochasticLipschitz1 Ftilde L1Tilde) (hL1_pos : 0 < L1Tilde)
    (hL2 : IsStochasticLipschitz2 Ftilde L2Tilde) (hL2_nonneg : 0 ≤ L2Tilde)
    (P : Kernel Ξ Ξ) [IsMarkovKernel P]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (k : ℕ) {c₀ β : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hc₀_lt : c₀ < 1) (hβ_pos : 0 < β)
    (hP : IsWassersteinMixing P k (c₀ ^ β))
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / (L1Tilde * T))
    (x₁ xStar : E)
    {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω) (ξ : ℕ → Ω → Ξ)
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_law : μΩ.map (fun ω n ↦ ξ n ω) = TauCeti.Probability.markovChainLaw π P)
    {Ωtilde : Type*} [MeasurableSpace Ωtilde] (μΩtilde : Measure Ωtilde)
    (ξtilde : ℕ → Ωtilde → Ξ) (hξtilde_meas : ∀ n, Measurable (ξtilde n))
    (hξtilde_law :
      μΩtilde.map (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) =
        Measure.pi (fun _ : Fin T ↦ π)) :
    let Δ := fun ω ↦ sserIterate X Ftilde η x₁ (fun n ↦ ξ n ω) k (T + 1) - xStar
    let Δtilde := fun ω ↦ sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar
    let Δπ := ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)
    |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
        3 * Δπ * (L2Tilde / L1Tilde) * (c₀ ^ β / (1 - c₀ ^ β)) ∧
      3 * Δπ * (L2Tilde / L1Tilde) * (c₀ ^ β / (1 - c₀ ^ β)) ≤
        3 * Δπ * (L2Tilde / L1Tilde) * Real.sqrt T * (c₀ ^ β / (1 - c₀ ^ β)) := by
  intro Δ Δtilde Δπ
  let h : PiLp 1 (fun _ : Fin T ↦ Ξ) → ℝ := fun w ↦
    ‖sserIterate X Ftilde η x₁ (sampleStreamOfFin hT (WithLp.ofLp w)) 1 (T + 1) - xStar‖
  have hh_lip := sser_trajectory_lipschitz hX_ne hX_closed hX_conv hL1 hL1_pos hL2 hL2_nonneg
    hT hη_nonneg hη_le x₁ xStar
  let μ : Measure (PiLp 1 (fun _ : Fin T ↦ Ξ)) :=
    (TauCeti.Probability.markovChainLaw π P).map
      (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x ((i.1 + 1) * k)))
  let ν : Measure (PiLp 1 (fun _ : Fin T ↦ Ξ)) :=
    (Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)
  have hpow : (P ^ k : Kernel Ξ Ξ) ∘ₘ π = π := Kernel.Invariant.pow_comp hπ_stat k
  have hμ_marg : ∀ i : Fin T, μ.map (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ w i) = π := by
    intro i
    have hmap : Measure.map (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ w i) μ =
        Measure.map ((fun f : Fin T → Ξ ↦ f i) ∘ WithLp.ofLp)
          ((TauCeti.Probability.markovChainLaw π (P ^ k : Kernel Ξ Ξ)).map
            (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun j : Fin T ↦ x j.1))) := by
      dsimp [μ]
      rw [markovLpLaw_subsample_eq P π hπ_stat k T]
      rfl
    rw [hmap,
      Measure.map_map ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 1 _)) (by fun_prop)]
    change (TauCeti.Probability.markovChainLaw π (P ^ k : Kernel Ξ Ξ)).map
      (fun x : ℕ → Ξ ↦ x i.1) = π
    rw [Measure.markovChainLaw_map_eval]
    exact Kernel.Invariant.pow_comp hpow i.1
  have hν_marg : ∀ i : Fin T, ν.map (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ w i) = π := by
    intro i
    have hmap : Measure.map (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ w i) ν =
        Measure.map ((fun f : Fin T → Ξ ↦ f i) ∘ WithLp.ofLp)
          ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)) := rfl
    rw [hmap, Measure.map_map ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 1 _))
      (WithLp.measurable_toLp 1 _)]
    exact (measurePreserving_eval (fun _ : Fin T ↦ π) i).map_eq
  have hμ_int : Integrable h μ := integrable_lipschitzWith_of_marginals π hΔ μ hμ_marg hh_lip
  have hν_int : Integrable h ν := integrable_lipschitzWith_of_marginals π hΔ ν hν_marg hh_lip
  let ψ : Ω → PiLp 1 (fun _ : Fin T ↦ Ξ) :=
    fun ω ↦ WithLp.toLp 1 (fun i : Fin T ↦ ξ ((i.1 + 1) * k) ω)
  have hψ_meas : Measurable ψ := (WithLp.measurable_toLp 1 _).comp (by fun_prop)
  have hψ_law : μΩ.map ψ = μ := by
    have hcomp : ψ = (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x ((i.1 + 1) * k))) ∘
        (fun ω n ↦ ξ n ω) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hξ_law]
  let ψtilde : Ωtilde → PiLp 1 (fun _ : Fin T ↦ Ξ) :=
    fun ω ↦ WithLp.toLp 1 (fun i : Fin T ↦ ξtilde ((i.1 + 1) * k) ω)
  have hψtilde_meas : Measurable ψtilde := (WithLp.measurable_toLp 1 _).comp (by fun_prop)
  have hψtilde_law : μΩtilde.map ψtilde = ν := by
    have hcomp : ψtilde = (WithLp.toLp 1) ∘
        (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) := rfl
    rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 1 _) (by fun_prop), hξtilde_law]
  have hint1 : ∫ ω, ‖Δ ω‖ ∂μΩ = ∫ w, h w ∂μ := by
    rw [← hψ_law, integral_map hψ_meas.aemeasurable hh_lip.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp [Δ, h, ψ]
    rw [sserIterate_eq_sampleStreamOfFin X Ftilde η x₁ (fun n ↦ ξ n ω) k hT]
  have hint2 : ∫ ω, ‖Δtilde ω‖ ∂μΩtilde = ∫ w, h w ∂ν := by
    rw [← hψtilde_law,
      integral_map hψtilde_meas.aemeasurable hh_lip.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp [Δtilde, h, ψtilde]
    rw [sserIterate_eq_sampleStreamOfFin X Ftilde η x₁ (fun n ↦ ξtilde n ω) k hT]
  have hθ0 : 0 ≤ c₀ ^ β := Real.rpow_nonneg hc₀_nonneg β
  have hθ1 : c₀ ^ β < 1 := Real.rpow_lt_one hc₀_nonneg hc₀_lt hβ_pos
  have hΔ_nn : 0 ≤ Δπ := integral_nonneg fun _ ↦ dist_nonneg
  have hB_nn : 0 ≤ (T : ℝ) * Δπ * (c₀ ^ β / (1 - c₀ ^ β)) := by
    have h1 : 0 < 1 - c₀ ^ β := sub_pos.2 hθ1
    positivity
  have hW := wasserstein_bound P π hπ_stat k hc₀_nonneg hc₀_lt hβ_pos hP hΔ T
  have hkr := abs_integral_sub_integral_le_of_lipschitzWith μ ν hh_lip hμ_int hν_int hB_nn hW
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hfirst : |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
      3 * Δπ * (L2Tilde / L1Tilde) * (c₀ ^ β / (1 - c₀ ^ β)) := by
    rw [hint1, hint2]
    refine hkr.trans_eq ?_
    change (3 * L2Tilde / (T * L1Tilde)) * ((T : ℝ) * Δπ * (c₀ ^ β / (1 - c₀ ^ β))) = _
    field_simp
  refine ⟨hfirst, ?_⟩
  have hsqrt : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.2 (by exact_mod_cast hT)
  have hpre_nn : 0 ≤ 3 * Δπ * (L2Tilde / L1Tilde) * (c₀ ^ β / (1 - c₀ ^ β)) := by
    have h1 : 0 < 1 - c₀ ^ β := sub_pos.2 hθ1
    positivity
  calc 3 * Δπ * (L2Tilde / L1Tilde) * (c₀ ^ β / (1 - c₀ ^ β))
      = 3 * Δπ * (L2Tilde / L1Tilde) * 1 * (c₀ ^ β / (1 - c₀ ^ β)) := by ring
    _ ≤ 3 * Δπ * (L2Tilde / L1Tilde) * Real.sqrt T * (c₀ ^ β / (1 - c₀ ^ β)) := by
        have h1 : 0 < 1 - c₀ ^ β := sub_pos.2 hθ1
        gcongr

/-- i.i.d. emulation guarantee specializing `thm_emulate_iid` to
`β = Real.log ((T : ℝ) ^ (3 / 2 : ℝ))` when `c₀ ≤ Real.exp (-1)` and `2 ≤ T`. -/
theorem corollary_emulate_iid {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {Ftilde : E → Ξ → E} {L1Tilde L2Tilde : ℝ}
    (hL1 : IsStochasticLipschitz1 Ftilde L1Tilde) (hL1_pos : 0 < L1Tilde)
    (hL2 : IsStochasticLipschitz2 Ftilde L2Tilde) (hL2_nonneg : 0 ≤ L2Tilde)
    (P : Kernel Ξ Ξ) [IsMarkovKernel P]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : P ∘ₘ π = π)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (k : ℕ) {c₀ : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hc₀_exp : c₀ ≤ Real.exp (-1))
    {T : ℕ} (hT2 : 2 ≤ T)
    (hP : IsWassersteinMixing P k (c₀ ^ Real.log ((T : ℝ) ^ (3 / 2 : ℝ))))
    {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / (L1Tilde * T))
    (x₁ xStar : E)
    {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω) (ξ : ℕ → Ω → Ξ)
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_law : μΩ.map (fun ω n ↦ ξ n ω) = TauCeti.Probability.markovChainLaw π P)
    {Ωtilde : Type*} [MeasurableSpace Ωtilde] (μΩtilde : Measure Ωtilde)
    (ξtilde : ℕ → Ωtilde → Ξ) (hξtilde_meas : ∀ n, Measurable (ξtilde n))
    (hξtilde_law :
      μΩtilde.map (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) =
        Measure.pi (fun _ : Fin T ↦ π)) :
    let Δ := fun ω ↦ sserIterate X Ftilde η x₁ (fun n ↦ ξ n ω) k (T + 1) - xStar
    let Δtilde := fun ω ↦ sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar
    let Δπ := ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)
    |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
        3 * Δπ * (L2Tilde / L1Tilde) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) ∧
      3 * Δπ * (L2Tilde / L1Tilde) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) ≤
        6 * Δπ * (L2Tilde / L1Tilde) / T := by
  intro Δ Δtilde Δπ
  have hT1 : 1 ≤ T := by omega
  have hT_gt : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  set β : ℝ := Real.log ((T : ℝ) ^ (3 / 2 : ℝ))
  have hpow_gt : (1 : ℝ) < (T : ℝ) ^ (3 / 2 : ℝ) := Real.one_lt_rpow hT_gt (by norm_num)
  have hβ_pos : 0 < β := Real.log_pos hpow_gt
  have hc₀_lt : c₀ < 1 := lt_of_le_of_lt hc₀_exp (Real.exp_lt_one_iff.mpr (by norm_num))
  have hthm := thm_emulate_iid hX_ne hX_closed hX_conv hL1 hL1_pos hL2 hL2_nonneg P π hπ_stat hΔ
    k hc₀_nonneg hc₀_lt hβ_pos hP hT1 hη_nonneg hη_le x₁ xStar μΩ ξ hξ_meas hξ_law
    μΩtilde ξtilde hξtilde_meas hξtilde_law
  have hc₀_rpow_le : c₀ ^ β ≤ (T : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc c₀ ^ β ≤ (Real.exp (-1)) ^ β := Real.rpow_le_rpow hc₀_nonneg hc₀_exp hβ_pos.le
      _ = Real.exp (-β) := by rw [← Real.exp_mul]; ring_nf
      _ = ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          dsimp [β]
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = (T : ℝ) ^ (-(3 / 2 : ℝ)) := (Real.rpow_neg hT_pos.le (3 / 2)).symm
  have hT_rpow_lt : (T : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg hT_pos.le]
    exact inv_lt_one_of_one_lt₀ hpow_gt
  have hden_pos : 0 < 1 - (T : ℝ) ^ (-(3 / 2 : ℝ)) := sub_pos.2 hT_rpow_lt
  have hc₀_pow_nn : 0 ≤ c₀ ^ β := Real.rpow_nonneg hc₀_nonneg β
  have hfrac_le : c₀ ^ β / (1 - c₀ ^ β) ≤
      (T : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 : 0 < 1 - c₀ ^ β := sub_pos.2 (lt_of_le_of_lt hc₀_rpow_le hT_rpow_lt)
    rw [div_le_div_iff₀ h1 hden_pos]
    nlinarith
  have hsqrt_mul : Real.sqrt T * (T : ℝ) ^ (-(3 / 2 : ℝ)) = (T : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]
    norm_num
    exact Real.rpow_neg_one (T : ℝ)
  have hΔ_nn : 0 ≤ Δπ := integral_nonneg fun _ ↦ dist_nonneg
  have hfirst : |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
      3 * Δπ * (L2Tilde / L1Tilde) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) := by
    calc |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde|
        ≤ 3 * Δπ * (L2Tilde / L1Tilde) * Real.sqrt T * (c₀ ^ β / (1 - c₀ ^ β)) :=
          hthm.1.trans hthm.2
      _ ≤ 3 * Δπ * (L2Tilde / L1Tilde) * Real.sqrt T *
            ((T : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (T : ℝ) ^ (-(3 / 2 : ℝ)))) := by
          gcongr
      _ = 3 * Δπ * (L2Tilde / L1Tilde) * (Real.sqrt T * (T : ℝ) ^ (-(3 / 2 : ℝ))) /
            (1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ = 3 * Δπ * (L2Tilde / L1Tilde) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) := by
          rw [hsqrt_mul]
          field_simp
  refine ⟨hfirst, ?_⟩
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hpow_ge2 : (2 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (T : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hT_ge2 (by norm_num)
  have hneg_le : (T : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hT_pos.le, one_div]
    exact inv_anti₀ (by norm_num) hpow_ge2
  have hden_ge : (1 / 2 : ℝ) * T ≤ (1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - (T : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
    exact mul_le_mul_of_nonneg_right h1 hT_pos.le
  calc 3 * Δπ * (L2Tilde / L1Tilde) / ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T)
      ≤ 3 * Δπ * (L2Tilde / L1Tilde) / ((1 / 2 : ℝ) * T) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 6 * Δπ * (L2Tilde / L1Tilde) / T := by ring

end EmulationTheorems

/-! ### Explicit Counterexample to Unguarded Theorem 2 and Corollary -/

section Counterexample

/-- Two-point state space `{-100, 100} ⊂ ℝ` for the counterexample Markov chain. -/
abbrev TwoStateΞ : Type := ↥({-100, 100} : Finset ℝ)

/-- State `-100` in `TwoStateΞ`. -/
def neg100 : TwoStateΞ := ⟨-100, by simp⟩

/-- State `100` in `TwoStateΞ`. -/
def pos100 : TwoStateΞ := ⟨100, by simp⟩

private lemma twoStateΞ_eq_or (x : TwoStateΞ) : x = neg100 ∨ x = pos100 := by
  rcases x with ⟨r, hr⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma neg100_ne_pos100 : neg100 ≠ pos100 := by
  intro h
  have hval : (neg100 : ℝ) = (pos100 : ℝ) := congrArg Subtype.val h
  norm_num [neg100, pos100] at hval

/-- State-swapping involution on `TwoStateΞ`. -/
noncomputable def swapTwoState (x : TwoStateΞ) : TwoStateΞ :=
  if x = neg100 then pos100 else neg100

@[simp]
private lemma swapTwoState_neg100 : swapTwoState neg100 = pos100 := by
  simp [swapTwoState]

@[simp]
private lemma swapTwoState_pos100 : swapTwoState pos100 = neg100 := by
  simp [swapTwoState, neg100_ne_pos100.symm]

private lemma dist_neg100_pos100 : dist neg100 pos100 = 200 := by
  change dist (-100 : ℝ) 100 = 200
  rw [Real.dist_eq]
  norm_num

private lemma edist_neg100_pos100 : edist neg100 pos100 = ENNReal.ofReal 200 := by
  rw [edist_dist, dist_neg100_pos100]

private noncomputable def twoStateEquivBool : TwoStateΞ ≃ Bool where
  toFun x := decide (x = pos100)
  invFun b := if b then pos100 else neg100
  left_inv x := by
    rcases twoStateΞ_eq_or x with rfl | rfl
    · simp [neg100_ne_pos100]
    · simp
  right_inv b := by
    cases b
    · simp [neg100_ne_pos100]
    · simp

private lemma sum_twoStateΞ {M : Type*} [AddCommMonoid M] (f : TwoStateΞ → M) :
    ∑ x : TwoStateΞ, f x = f neg100 + f pos100 := by
  rw [Fintype.sum_equiv twoStateEquivBool _ (fun b ↦ f (if b then pos100 else neg100))
    (fun x ↦ by
      rcases twoStateΞ_eq_or x with rfl | rfl <;>
        simp only [twoStateEquivBool, Equiv.coe_fn_mk, neg100_ne_pos100,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]),
    Fintype.sum_bool, add_comm]
  rfl

/-- Uniform stationary distribution `(1 / 2) δ_{-100} + (1 / 2) δ_{100}` on `TwoStateΞ`. -/
noncomputable def twoStatePi : Measure TwoStateΞ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac neg100 + (1 / 2 : ℝ≥0∞) • Measure.dirac pos100

instance : IsProbabilityMeasure twoStatePi := by
  refine ⟨?_⟩
  simp only [twoStatePi, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Symmetric 2-state Markov transition kernel on `TwoStateΞ` with stay probability `p ∈ [0, 1]`
and flip probability `1 - p`. -/
noncomputable def twoStateKernel (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    Kernel TwoStateΞ TwoStateΞ :=
  ⟨fun x ↦ ENNReal.ofReal p • Measure.dirac x +
      ENNReal.ofReal (1 - p) • Measure.dirac (swapTwoState x),
    measurable_of_countable _⟩

private lemma twoStateKernel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : TwoStateΞ) :
    twoStateKernel p hp0 hp1 x = ENNReal.ofReal p • Measure.dirac x +
      ENNReal.ofReal (1 - p) • Measure.dirac (swapTwoState x) :=
  rfl

instance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsMarkovKernel (twoStateKernel p hp0 hp1) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [twoStateKernel_apply, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]
  norm_num

private lemma dirac_singleton_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (a b : α) :
    Measure.dirac a {b} = if b = a then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

private lemma twoStateKernel_stationary {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoStateKernel p hp0 hp1) ∘ₘ twoStatePi = twoStatePi := by
  refine Measure.ext_iff_singleton.2 fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (twoStateKernel p hp0 hp1).aemeasurable,
    lintegral_fintype, sum_twoStateΞ]
  rcases twoStateΞ_eq_or y with rfl | rfl <;>
    simp only [twoStatePi, twoStateKernel_apply, add_apply, smul_apply, dirac_singleton_eq,
      swapTwoState_neg100, swapTwoState_pos100, neg100_ne_pos100, neg100_ne_pos100.symm,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
  · rw [← add_mul, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]; simp
  · rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0]; simp

private lemma twoStateKernel_reversible {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure.compProd twoStatePi (twoStateKernel p hp0 hp1) =
      (Measure.compProd twoStatePi (twoStateKernel p hp0 hp1)).map Prod.swap := by
  refine Measure.ext_iff_singleton.2 fun ⟨x, y⟩ ↦ ?_
  have hswap : ((Measure.compProd twoStatePi (twoStateKernel p hp0 hp1)).map Prod.swap) {(x, y)} =
      (Measure.compProd twoStatePi (twoStateKernel p hp0 hp1)) {(y, x)} := by
    rw [Measure.map_apply measurable_swap (measurableSet_singleton _)]
    congr 1; ext ⟨a, b⟩; simp [Prod.swap, Prod.ext_iff, and_comm]
  rw [hswap, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    Measure.compProd_apply_prod (measurableSet_singleton y) (measurableSet_singleton x),
    Measure.restrict_singleton, Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [smul_eq_mul, mul_comm (twoStatePi {x}), mul_comm (twoStatePi {y})]
  rcases twoStateΞ_eq_or x with rfl | rfl <;> rcases twoStateΞ_eq_or y with rfl | rfl <;>
    simp [twoStatePi, twoStateKernel_apply, neg100_ne_pos100, neg100_ne_pos100.symm]

private lemma twoStateKernel_comp {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq0 : 0 ≤ (1 + (2 * p - 1) * (2 * q - 1)) / 2)
    (hpq1 : (1 + (2 * p - 1) * (2 * q - 1)) / 2 ≤ 1) :
    (twoStateKernel p hp0 hp1) ∘ₖ (twoStateKernel q hq0 hq1) =
      twoStateKernel ((1 + (2 * p - 1) * (2 * q - 1)) / 2) hpq0 hpq1 := by
  ext1 x
  refine Measure.ext_iff_singleton.2 fun y ↦ ?_
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype, sum_twoStateΞ]
  rcases twoStateΞ_eq_or x with rfl | rfl <;> rcases twoStateΞ_eq_or y with rfl | rfl <;>
    simp only [twoStateKernel_apply, add_apply, smul_apply, dirac_singleton_eq,
      swapTwoState_neg100, swapTwoState_pos100, neg100_ne_pos100, neg100_ne_pos100.symm,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
  · rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.2 hp1),
      ← ENNReal.ofReal_add (mul_nonneg hp0 hq0) (mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hq1))]
    congr 1; ring
  · rw [← ENNReal.ofReal_mul (sub_nonneg.2 hp1), ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hp1) hq0) (mul_nonneg hp0 (sub_nonneg.2 hq1))]
    congr 1; ring
  · rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.2 hp1),
      ← ENNReal.ofReal_add (mul_nonneg hp0 (sub_nonneg.2 hq1)) (mul_nonneg (sub_nonneg.2 hp1) hq0)]
    congr 1; ring
  · rw [← ENNReal.ofReal_mul (sub_nonneg.2 hp1), ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hq1)) (mul_nonneg hp0 hq0)]
    congr 1; ring

private lemma twoStateKernel_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ (1 + (2 * p - 1) ^ k) / 2 ∧ (1 + (2 * p - 1) ^ k) / 2 ≤ 1 := by
  have hlam_abs : |2 * p - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hpow_abs : |(2 * p - 1) ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hlam_abs
  exact ⟨by linarith [(abs_le.1 hpow_abs).1], by linarith [(abs_le.1 hpow_abs).2]⟩

private lemma twoStateKernel_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (twoStateKernel p hp0 hp1 ^ k : Kernel TwoStateΞ TwoStateΞ) =
      twoStateKernel ((1 + (2 * p - 1) ^ k) / 2)
        (twoStateKernel_pow_bounds hp0 hp1 k).1 (twoStateKernel_pow_bounds hp0 hp1 k).2 := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext1 x
    change Kernel.id x = _
    rw [Kernel.id_apply]
    refine Measure.ext_iff_singleton.2 fun y ↦ ?_
    rcases twoStateΞ_eq_or x with rfl | rfl <;> rcases twoStateΞ_eq_or y with rfl | rfl <;>
      simp [twoStateKernel_apply, neg100_ne_pos100, neg100_ne_pos100.symm]
  | succ k ih =>
    have hb := twoStateKernel_pow_bounds hp0 hp1 k
    have hbs := twoStateKernel_pow_bounds hp0 hp1 (k + 1)
    rw [pow_succ, ih]
    have hcomp := twoStateKernel_comp hb.1 hb.2 hp0 hp1
      (by convert hbs.1 using 2; rw [pow_succ]; ring)
      (by convert hbs.2 using 2; rw [pow_succ]; ring)
    refine hcomp.trans ?_
    congr 1
    rw [pow_succ]
    ring

private lemma twoStateKernel_wasserstein {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    IsWassersteinMixing (twoStateKernel p (by linarith) hp1) 1 (2 * p - 1) := by
  intro x y
  rw [pow_one]
  have hp0 : 0 ≤ p := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have hlam : 0 ≤ 2 * p - 1 := by linarith
  have hneg_pos : TauCeti.wassersteinEDist 1
      (twoStateKernel p hp0 hp1 neg100) (twoStateKernel p hp0 hp1 pos100) ≤
      ENNReal.ofReal (2 * p - 1) * edist neg100 pos100 := by
    let γ : Measure (TwoStateΞ × TwoStateΞ) :=
      ENNReal.ofReal (1 - p) • Measure.dirac (neg100, neg100) +
      ENNReal.ofReal (1 - p) • Measure.dirac (pos100, pos100) +
      ENNReal.ofReal (2 * p - 1) • Measure.dirac (neg100, pos100)
    have hfst_dir : ∀ a b c : TwoStateΞ,
        (Measure.dirac (a, b)) (Prod.fst ⁻¹' {c}) = if a = c then 1 else 0 := by
      intro a b c
      classical
      rw [Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton c)),
        Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
      congr 1
    have hsnd_dir : ∀ a b c : TwoStateΞ,
        (Measure.dirac (a, b)) (Prod.snd ⁻¹' {c}) = if b = c then 1 else 0 := by
      intro a b c
      classical
      rw [Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton c)),
        Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
      congr 1
    have hγ : TauCeti.IsCoupling γ
        (twoStateKernel p hp0 hp1 neg100) (twoStateKernel p hp0 hp1 pos100) := by
      constructor
      · refine Measure.ext_iff_singleton.2 fun z ↦ ?_
        rw [Measure.fst_apply (measurableSet_singleton _)]
        rcases twoStateΞ_eq_or z with rfl | rfl
        · simp only [γ, twoStateKernel_apply, add_apply, smul_apply, hfst_dir, dirac_singleton_eq,
            swapTwoState_neg100, neg100_ne_pos100, neg100_ne_pos100.symm, ↓reduceIte, mul_one,
            mul_zero, add_zero, smul_eq_mul]
          rw [← ENNReal.ofReal_add h1p hlam]; ring_nf
        · simp only [γ, twoStateKernel_apply, add_apply, smul_apply, hfst_dir, dirac_singleton_eq,
            swapTwoState_neg100, neg100_ne_pos100, neg100_ne_pos100.symm, ↓reduceIte, mul_one,
            mul_zero, add_zero, zero_add, smul_eq_mul]
      · refine Measure.ext_iff_singleton.2 fun z ↦ ?_
        rw [Measure.snd_apply (measurableSet_singleton _)]
        rcases twoStateΞ_eq_or z with rfl | rfl
        · simp only [γ, twoStateKernel_apply, add_apply, smul_apply, hsnd_dir, dirac_singleton_eq,
            swapTwoState_pos100, neg100_ne_pos100, neg100_ne_pos100.symm, ↓reduceIte, mul_one,
            mul_zero, add_zero, zero_add, smul_eq_mul]
        · simp only [γ, twoStateKernel_apply, add_apply, smul_apply, hsnd_dir, dirac_singleton_eq,
            swapTwoState_pos100, neg100_ne_pos100, neg100_ne_pos100.symm, ↓reduceIte, mul_one,
            mul_zero, zero_add, smul_eq_mul]
          rw [← ENNReal.ofReal_add h1p hlam]; ring_nf
    have hW := TauCeti.wassersteinEDist_le hγ 1
    rw [eLpNorm_one_eq_lintegral_eNorm (Measurable.of_discrete).aestronglyMeasurable] at hW
    simp only [eNorm_eq_self, γ, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, edist_self, mul_zero, zero_add, smul_eq_mul] at hW
    exact hW
  rcases twoStateΞ_eq_or x with rfl | rfl <;> rcases twoStateΞ_eq_or y with rfl | rfl
  · simp
  · exact hneg_pos
  · rw [TauCeti.wassersteinEDist_comm Measurable.of_discrete, edist_comm]; exact hneg_pos
  · simp

private lemma twoStatePi_spread :
    ∫ z : TwoStateΞ × TwoStateΞ, dist z.1 z.2 ∂(twoStatePi.prod twoStatePi) = 100 := by
  rw [integral_fintype (hf := Integrable.of_finite), Fintype.sum_prod_type, sum_twoStateΞ,
    sum_twoStateΞ, sum_twoStateΞ]
  have hp_neg : twoStatePi {neg100} = 1 / 2 := by simp [twoStatePi, neg100_ne_pos100]
  have hp_pos : twoStatePi {pos100} = 1 / 2 := by simp [twoStatePi, neg100_ne_pos100.symm]
  have hprod_eq : ∀ a b : TwoStateΞ,
      (twoStatePi.prod twoStatePi) {(a, b)} = twoStatePi {a} * twoStatePi {b} :=
    fun a b ↦ by rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [Measure.real_def, smul_eq_mul]
  rw [hprod_eq neg100 neg100, hprod_eq neg100 pos100, hprod_eq pos100 neg100,
    hprod_eq pos100 pos100, hp_neg, hp_pos, dist_self, dist_comm pos100 neg100,
    dist_neg100_pos100]
  norm_num

private noncomputable def fin4TwoStateEquiv :
    (Fin 4 → TwoStateΞ) ≃ (Bool × Bool × Bool × Bool) where
  toFun w := (decide (w 0 = pos100), decide (w 1 = pos100),
    decide (w 2 = pos100), decide (w 3 = pos100))
  invFun b i :=
    let bit := match i.1 with
      | 0 => b.1
      | 1 => b.2.1
      | 2 => b.2.2.1
      | _ => b.2.2.2
    if bit then pos100 else neg100
  left_inv w := by
    funext i
    fin_cases i
    · rcases twoStateΞ_eq_or (w 0) with h | h <;> dsimp only <;> simp [h, neg100_ne_pos100]
    · rcases twoStateΞ_eq_or (w 1) with h | h <;> dsimp only <;> simp [h, neg100_ne_pos100]
    · rcases twoStateΞ_eq_or (w 2) with h | h <;> dsimp only <;> simp [h, neg100_ne_pos100]
    · rcases twoStateΞ_eq_or (w 3) with h | h <;> dsimp only <;> simp [h, neg100_ne_pos100]
  right_inv b := by
    rcases b with ⟨b₀, b₁, b₂, b₃⟩
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [neg100_ne_pos100]

private lemma viProjStep_univ_real (η x v : ℝ) :
    viProjStep (Set.univ : Set ℝ) η x v = x - η * v := by
  rw [viProjStep_def, smul_eq_mul]
  have hunp : Metric.unpSet (Set.univ : Set ℝ) = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex Set.univ_nonempty isClosed_univ convex_univ
  refine (Metric.eq_nearestPointProj_of_mem_unpSet (by rw [hunp]; exact Set.mem_univ _)
    (Metric.mem_metricProjSet_iff_norm.2 ⟨Set.mem_univ _, fun q _ ↦ ?_⟩)).symm
  rw [sub_self, norm_zero]
  exact norm_nonneg _

private lemma counterexample_sser5_eq (w : Fin 4 → TwoStateΞ) :
    sserIterate (Set.univ : Set ℝ) (fun (x : ℝ) (ξ : TwoStateΞ) ↦ x + (ξ : ℝ) / 100)
      (1 / 4 : ℝ) 0 (sampleStreamOfFin (by omega : 1 ≤ 4) w) 1 5 =
      -(27 * (w 0 : ℝ) + 36 * (w 1 : ℝ) + 48 * (w 2 : ℝ) + 64 * (w 3 : ℝ)) / 25600 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, sserIterate_add_one]
  simp only [saEpochIterates_succ, saEpochIterates_zero,
    epochSampleSchedule_sampleStreamOfFin (by omega : 1 ≤ 4) w (by omega : 0 < 4),
    epochSampleSchedule_sampleStreamOfFin (by omega : 1 ≤ 4) w (by omega : 1 < 4),
    epochSampleSchedule_sampleStreamOfFin (by omega : 1 ≤ 4) w (by omega : 2 < 4),
    epochSampleSchedule_sampleStreamOfFin (by omega : 1 ≤ 4) w (by omega : 3 < 4)]
  norm_num
  rw [viProjStep_univ_real, viProjStep_univ_real, viProjStep_univ_real, viProjStep_univ_real]
  ring

private lemma counterexample_iid_expectation (k : ℕ) (hk : 1 ≤ k) :
    let Ftilde : ℝ → TwoStateΞ → ℝ := fun x ξ ↦ x + (ξ : ℝ) / 100
    let ξtilde : ℕ → (Fin 4 → TwoStateΞ) → TwoStateΞ :=
      fun n ω ↦ ω ⟨(n / k - 1) % 4, Nat.mod_lt _ (by omega)⟩
    ∫ ω, ‖sserIterate (Set.univ : Set ℝ) Ftilde (1 / 4 : ℝ) 0 (fun n ↦ ξtilde n ω) k 5 - 0‖
      ∂(Measure.pi (fun _ : Fin 4 ↦ twoStatePi)) = 303 / 1024 := by
  intro Ftilde ξtilde
  have hsub : ∀ ω : Fin 4 → TwoStateΞ,
      (fun i : Fin 4 ↦ ξtilde ((i.1 + 1) * k) ω) = ω := by
    intro ω; ext i; dsimp [ξtilde]
    have hdiv : (i.1 + 1) * k / k = i.1 + 1 := Nat.mul_div_cancel (i.1 + 1) hk
    have hmod : (i.1 + 1 - 1) % 4 = i.1 := by rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt i.isLt
    simp only [hdiv, hmod, Fin.eta]
  have hint : ∀ ω : Fin 4 → TwoStateΞ,
      ‖sserIterate (Set.univ : Set ℝ) Ftilde (1 / 4 : ℝ) 0 (fun n ↦ ξtilde n ω) k 5 - 0‖ =
        |27 * (ω 0 : ℝ) + 36 * (ω 1 : ℝ) + 48 * (ω 2 : ℝ) + 64 * (ω 3 : ℝ)| / 25600 := by
    intro ω
    rw [sserIterate_eq_sampleStreamOfFin Set.univ Ftilde (1 / 4 : ℝ) 0 (fun n ↦ ξtilde n ω) k
      (by omega : 1 ≤ 4), hsub ω, counterexample_sser5_eq]
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 25600)]
  simp_rw [hint]
  rw [integral_fintype (hf := Integrable.of_finite)]
  have hmeas_eq : ∀ ω : Fin 4 → TwoStateΞ,
      (Measure.pi (fun _ : Fin 4 ↦ twoStatePi)).real {ω} = 1 / 16 := by
    intro ω
    rw [Measure.real_def, Measure.pi_singleton]
    have hcoord : ∀ i : Fin 4, twoStatePi {ω i} = 1 / 2 := fun i ↦ by
      rcases twoStateΞ_eq_or (ω i) with h | h <;>
        simp [h, twoStatePi, neg100_ne_pos100, neg100_ne_pos100.symm]
    simp_rw [hcoord]; norm_num
  simp_rw [hmeas_eq, smul_eq_mul]
  rw [← Fintype.sum_equiv fin4TwoStateEquiv.symm
    (fun b ↦ (1 / 16 : ℝ) *
      (|27 * ((fin4TwoStateEquiv.symm b 0 : TwoStateΞ) : ℝ) +
        36 * ((fin4TwoStateEquiv.symm b 1 : TwoStateΞ) : ℝ) +
        48 * ((fin4TwoStateEquiv.symm b 2 : TwoStateΞ) : ℝ) +
        64 * ((fin4TwoStateEquiv.symm b 3 : TwoStateΞ) : ℝ)| / 25600))
    _ (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin4TwoStateEquiv]
  norm_num [neg100, pos100]

private lemma counterexample_markov_expectation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : ℕ) (_hk : 1 ≤ k) :
    let Ftilde : ℝ → TwoStateΞ → ℝ := fun x ξ ↦ x + (ξ : ℝ) / 100
    let P := twoStateKernel p hp0 hp1
    ∫ ω, ‖sserIterate (Set.univ : Set ℝ) Ftilde (1 / 4 : ℝ) 0 ω k 5 - 0‖
      ∂(TauCeti.Probability.markovChainLaw twoStatePi P) =
      (303 + 239 * (2 * p - 1) ^ k + 97 * ((2 * p - 1) ^ k) ^ 2 +
        61 * ((2 * p - 1) ^ k) ^ 3) / 1024 := by
  intro Ftilde P
  have hstat := twoStateKernel_stationary hp0 hp1
  let h : (Fin 4 → TwoStateΞ) → ℝ := fun w ↦
    |27 * (w 0 : ℝ) + 36 * (w 1 : ℝ) + 48 * (w 2 : ℝ) + 64 * (w 3 : ℝ)| / 25600
  let φ : (ℕ → TwoStateΞ) → (Fin 4 → TwoStateΞ) := fun x i ↦ x ((i.1 + 1) * k)
  have hφ : Measurable φ := by fun_prop
  have hint_eq :
      ∫ ω, ‖sserIterate (Set.univ : Set ℝ) Ftilde (1 / 4 : ℝ) 0 ω k 5 - 0‖
        ∂(TauCeti.Probability.markovChainLaw twoStatePi P) =
      ∫ w, h w ∂((TauCeti.Probability.markovChainLaw twoStatePi P).map φ) := by
    rw [integral_map hφ.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp [h]
    rw [sserIterate_eq_sampleStreamOfFin Set.univ Ftilde (1 / 4 : ℝ) 0 ω k (by omega : 1 ≤ 4)]
    have hst : (fun i : Fin 4 ↦ ω ((i.1 + 1) * k)) = φ ω := rfl
    rw [hst, counterexample_sser5_eq, sub_zero, abs_div, abs_neg]
    norm_num
  have hlaw_eq : (TauCeti.Probability.markovChainLaw twoStatePi P).map φ =
      (TauCeti.Probability.markovChainLaw twoStatePi (P ^ k : Kernel TwoStateΞ TwoStateΞ)).map
        (fun y (i : Fin 4) ↦ y i.1) := by
    have hpow : (P ^ k : Kernel TwoStateΞ TwoStateΞ) ∘ₘ twoStatePi = twoStatePi :=
      Kernel.Invariant.pow_comp hstat k
    have hsub := markovChainLaw_map_subsample twoStatePi P k k
    rw [hpow] at hsub
    have hcomp : φ = (fun y (i : Fin 4) ↦ y i.1) ∘ (fun x (i : ℕ) ↦ x (k + i * k)) := by
      funext x i; simp [φ, add_mul, one_mul, add_comm]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hsub]
  rw [hint_eq, hlaw_eq, integral_fintype (hf := Integrable.of_finite)]
  set lam : ℝ := (2 * p - 1) ^ k
  have hb := twoStateKernel_pow_bounds hp0 hp1 k
  set pk : ℝ := (1 + lam) / 2
  have hpk0 : 0 ≤ pk := hb.1
  have hpk1 : pk ≤ 1 := hb.2
  have h1pk : 0 ≤ 1 - pk := by linarith
  have hPk_eq : (P ^ k : Kernel TwoStateΞ TwoStateΞ) = twoStateKernel pk hpk0 hpk1 :=
    twoStateKernel_pow hp0 hp1 k
  have hmass : ∀ w : Fin 4 → TwoStateΞ,
      ((TauCeti.Probability.markovChainLaw twoStatePi (P ^ k : Kernel TwoStateΞ TwoStateΞ)).map
        (fun y (i : Fin 4) ↦ y i.1)).real {w} =
      (1 / 2 : ℝ) *
        ((twoStateKernel pk hpk0 hpk1 (w 0) {w 1}).toReal *
         (twoStateKernel pk hpk0 hpk1 (w 1) {w 2}).toReal *
         (twoStateKernel pk hpk0 hpk1 (w 2) {w 3}).toReal) := by
    intro w
    rw [Measure.real_def,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton twoStatePi
        (P ^ k : Kernel TwoStateΞ TwoStateΞ) 3 w,
      hPk_eq, Fin.prod_univ_three]
    have hw0 : twoStatePi {w 0} = 1 / 2 := by
      rcases twoStateΞ_eq_or (w 0) with h0 | h0 <;>
        simp [h0, twoStatePi, neg100_ne_pos100, neg100_ne_pos100.symm]
    rw [hw0, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  simp_rw [hmass, smul_eq_mul]
  rw [← Fintype.sum_equiv fin4TwoStateEquiv.symm
    (fun b ↦
      ((1 / 2 : ℝ) *
        ((twoStateKernel pk hpk0 hpk1 (fin4TwoStateEquiv.symm b 0)
            {fin4TwoStateEquiv.symm b 1}).toReal *
         (twoStateKernel pk hpk0 hpk1 (fin4TwoStateEquiv.symm b 1)
            {fin4TwoStateEquiv.symm b 2}).toReal *
         (twoStateKernel pk hpk0 hpk1 (fin4TwoStateEquiv.symm b 2)
            {fin4TwoStateEquiv.symm b 3}).toReal)) *
      h (fin4TwoStateEquiv.symm b))
    _ (fun _ ↦ rfl)]
  have hdiag : ∀ x : TwoStateΞ, (twoStateKernel pk hpk0 hpk1 x {x}).toReal = pk := fun x ↦ by
    rcases twoStateΞ_eq_or x with rfl | rfl <;>
      simp [twoStateKernel_apply, neg100_ne_pos100, neg100_ne_pos100.symm,
        ENNReal.toReal_ofReal hpk0]
  have hoff : ∀ x y : TwoStateΞ, x ≠ y → (twoStateKernel pk hpk0 hpk1 x {y}).toReal = 1 - pk := by
    intro x y hxy
    rcases twoStateΞ_eq_or x with rfl | rfl <;> rcases twoStateΞ_eq_or y with rfl | rfl
    · exact absurd rfl hxy
    · simp [twoStateKernel_apply, neg100_ne_pos100, ENNReal.toReal_ofReal h1pk]
    · simp [twoStateKernel_apply, neg100_ne_pos100.symm, ENNReal.toReal_ofReal h1pk]
    · exact absurd rfl hxy
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin4TwoStateEquiv]
  dsimp only [h]
  norm_num [neg100, pos100]
  have h11 : ∀ h1 h2, (twoStateKernel pk hpk0 hpk1 ⟨100, h1⟩ {⟨100, h2⟩}).toReal = pk :=
    fun h1 _ ↦ hdiag ⟨100, h1⟩
  have h00 : ∀ h1 h2, (twoStateKernel pk hpk0 hpk1 ⟨-100, h1⟩ {⟨-100, h2⟩}).toReal = pk :=
    fun h1 _ ↦ hdiag ⟨-100, h1⟩
  have h10 : ∀ h1 h2, (twoStateKernel pk hpk0 hpk1 ⟨100, h1⟩ {⟨-100, h2⟩}).toReal = 1 - pk :=
    fun h1 h2 ↦ hoff ⟨100, h1⟩ ⟨-100, h2⟩ neg100_ne_pos100.symm
  have h01 : ∀ h1 h2, (twoStateKernel pk hpk0 hpk1 ⟨-100, h1⟩ {⟨100, h2⟩}).toReal = 1 - pk :=
    fun h1 h2 ↦ hoff ⟨-100, h1⟩ ⟨100, h2⟩ neg100_ne_pos100
  simp only [h11, h00, h10, h01]
  rw [show 1 - pk = (1 - lam) / 2 by dsimp [pk]; ring]; ring

private lemma three_log_two_eq :
    1 < 3 * Real.log 2 ∧ Real.exp (-(3 * Real.log 2)) = 1 / 8 := by
  refine ⟨?_, ?_⟩
  · have h2_gt : Real.exp (1 / 2) < 2 := by
      have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
        _ < Real.sqrt 4 := Real.sqrt_lt_sqrt (Real.exp_pos 1).le hexp_lt
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.log_exp (1 / 2), Real.log_lt_log (Real.exp_pos (1 / 2)) h2_gt]
  · rw [show -(3 * Real.log 2) = Real.log ((2 : ℝ) ^ (-3 : ℤ)) by
      rw [Real.log_zpow]; push_cast; ring, Real.exp_log (by positivity)]
    norm_num

private lemma twoStateKernel_wasserstein_exp_neg_one {p : ℝ} (hp_half : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (hp_le : 2 * p - 1 ≤ Real.exp (-1)) :
    IsWassersteinMixing (twoStateKernel p (by linarith) hp1) 1 (Real.exp (-1)) :=
  fun x y ↦ (twoStateKernel_wasserstein hp_half hp1 x y).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hp_le) bot_le)

/-- Counterexample showing that omitting the stationary spread factor `Δ_π`, the future-tail factor
`(1 - c₀ ^ β)⁻¹`, or `c₀ ≤ exp (-1)` invalidates the i.i.d. emulation bound: on a 2-state
stationary reversible Markov chain on `Ξ = {-100, 100}` with `X = ℝ`, `F x = x`,
`Ftilde x ξ = x + ξ / 100`, `xStar = x₁ = 0`, `T = 4`, `η = 1 / 4`, `β = 3 * Real.log 2 > 1`,
`c₀ = Real.exp (-1)`, `τ_M = 1`, and skipping gap `k = 3 ≥ β * τ_M`, the expectation discrepancy
equals `176911 / 20155392 > 3 * Real.exp (-1) / 400`, strictly exceeding
`3 * c₀ * (L2Tilde / L1Tilde) * √T * Real.exp (-β)`. -/
theorem erratum_emulate_iid_counterexample :
    let π := twoStatePi
    let P := twoStateKernel (2 / 3) (by norm_num) (by norm_num)
    let X : Set ℝ := Set.univ
    let F : ℝ → ℝ := id
    let Ftilde : ℝ → TwoStateΞ → ℝ := fun x ξ ↦ x + (ξ : ℝ) / 100
    let x₁ : ℝ := 0
    let xStar : ℝ := 0
    let T : ℕ := 4
    let η : ℝ := 1 / 4
    let τM : ℕ := 1
    let k : ℕ := 3
    let c₀ : ℝ := Real.exp (-1)
    let β : ℝ := 3 * Real.log 2
    let ξtilde : ℕ → (Fin T → TwoStateΞ) → TwoStateΞ :=
      fun n ω ↦ ω ⟨(n / k - 1) % T, Nat.mod_lt _ (by omega)⟩
    P ∘ₘ π = π ∧
    Measure.compProd π P = (Measure.compProd π P).map Prod.swap ∧
    IsStronglyMonotoneOn X F 1 ∧
    IsLipschitzOnSet X F 1 ∧
    IsVISolution X F xStar ∧
    (∀ x : ℝ, ∫ ξ : TwoStateΞ, Ftilde x ξ ∂π = F x) ∧
    IsStochasticLipschitz1 Ftilde 1 ∧
    IsWassersteinMixing P τM c₀ ∧
    IsStochasticLipschitz2 Ftilde (1 / 100) ∧
    1 < β ∧
    β * (τM : ℝ) ≤ (k : ℝ) ∧
    η ≤ 1 / (1 * (T : ℝ)) ∧
    ∫ z : TwoStateΞ × TwoStateΞ, dist z.1 z.2 ∂(π.prod π) = 100 ∧
    |∫ ω, ‖sserIterate X Ftilde η x₁ ω k (T + 1) - xStar‖
        ∂(TauCeti.Probability.markovChainLaw π P) -
      ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar‖
        ∂(Measure.pi (fun _ : Fin T ↦ π))| = 176911 / 20155392 ∧
    3 * c₀ * ((1 / 100 : ℝ) / 1) * Real.sqrt T * Real.exp (-β) = 3 * Real.exp (-1) / 400 ∧
    3 * Real.exp (-1) / 400 <
      |∫ ω, ‖sserIterate X Ftilde η x₁ ω k (T + 1) - xStar‖
          ∂(TauCeti.Probability.markovChainLaw π P) -
        ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar‖
          ∂(Measure.pi (fun _ : Fin T ↦ π))| := by
  intro π P X F Ftilde x₁ xStar T η τM k c₀ β ξtilde
  have hp0 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hp_half : (1 / 2 : ℝ) ≤ 2 / 3 := by norm_num
  have hp1 : (2 / 3 : ℝ) ≤ 1 := by norm_num
  have hstat : P ∘ₘ π = π := twoStateKernel_stationary hp0 hp1
  have hrev : Measure.compProd π P = (Measure.compProd π P).map Prod.swap :=
    twoStateKernel_reversible hp0 hp1
  have hF_mono : IsStronglyMonotoneOn X F 1 := fun x _ y _ ↦ by simp [F]
  have hF_lip : IsLipschitzOnSet X F 1 := fun x _ y _ ↦ by simp [F]
  have hF_vi : IsVISolution X F xStar := ⟨Set.mem_univ _, fun y _ ↦ by simp [F, xStar]⟩
  have hF_unbiased : ∀ x : ℝ, ∫ ξ : TwoStateΞ, Ftilde x ξ ∂π = F x := by
    intro x
    rw [integral_fintype (hf := Integrable.of_finite), sum_twoStateΞ]
    have hp_neg : twoStatePi {neg100} = 1 / 2 := by simp [twoStatePi, neg100_ne_pos100]
    have hp_pos : twoStatePi {pos100} = 1 / 2 := by simp [twoStatePi, neg100_ne_pos100.symm]
    simp only [Measure.real_def, smul_eq_mul]
    change (twoStatePi {neg100}).toReal * (x + (-100 : ℝ) / 100) +
      (twoStatePi {pos100}).toReal * (x + (100 : ℝ) / 100) = x
    rw [hp_neg, hp_pos]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hL1 : IsStochasticLipschitz1 Ftilde 1 := fun x y ξ ↦ by simp [Ftilde]
  have hW : IsWassersteinMixing P τM c₀ := by
    refine twoStateKernel_wasserstein_exp_neg_one hp_half hp1 ?_
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 * (2 / 3 : ℝ) - 1) = (3 : ℝ)⁻¹ by norm_num, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos 1) hexp_lt.le
  have hL2 : IsStochasticLipschitz2 Ftilde (1 / 100) := by
    intro x ξ₁ ξ₂
    simp only [Ftilde, Real.norm_eq_abs]
    have hsub : x + (ξ₁ : ℝ) / 100 - (x + (ξ₂ : ℝ) / 100) = ((ξ₁ : ℝ) - (ξ₂ : ℝ)) / 100 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    change |(ξ₁ : ℝ) - (ξ₂ : ℝ)| / 100 ≤ 1 / 100 * dist (ξ₁ : ℝ) (ξ₂ : ℝ)
    rw [Real.dist_eq]; ring_nf; rfl
  have hβ_gt : 1 < β := three_log_two_eq.1
  have hβ_le : β * (τM : ℝ) ≤ (k : ℝ) := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlog2_lt : Real.log 2 < 1 := by
      linarith [Real.log_exp 1, Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2_lt_e]
    dsimp [β, τM, k]; norm_num; linarith
  have hη_le : η ≤ 1 / (1 * (T : ℝ)) := by norm_num [η, T]
  have hspread : ∫ z : TwoStateΞ × TwoStateΞ, dist z.1 z.2 ∂(π.prod π) = 100 :=
    twoStatePi_spread
  have hm_exp := counterexample_markov_expectation hp0 hp1 3 (by omega)
  have hiid_exp := counterexample_iid_expectation 3 (by omega)
  have hdiff : |∫ ω, ‖sserIterate X Ftilde η x₁ ω k (T + 1) - xStar‖
        ∂(TauCeti.Probability.markovChainLaw π P) -
      ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar‖
        ∂(Measure.pi (fun _ : Fin T ↦ π))| = 176911 / 20155392 := by
    change |∫ ω, ‖sserIterate Set.univ Ftilde (1 / 4 : ℝ) 0 ω 3 5 - 0‖
        ∂(TauCeti.Probability.markovChainLaw twoStatePi (twoStateKernel (2 / 3) hp0 hp1)) -
      ∫ ω, ‖sserIterate Set.univ Ftilde (1 / 4 : ℝ) 0 (fun n ↦ ξtilde n ω) 3 5 - 0‖
        ∂(Measure.pi (fun _ : Fin 4 ↦ twoStatePi))| = _
    rw [hm_exp, hiid_exp]; norm_num
  have hunguarded :
      3 * c₀ * ((1 / 100 : ℝ) / 1) * Real.sqrt T * Real.exp (-β) = 3 * Real.exp (-1) / 400 := by
    have hsqrt4 : Real.sqrt (T : ℝ) = 2 := by
      rw [show (T : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4, three_log_two_eq.2]; ring
  have hviol : 3 * Real.exp (-1) / 400 <
      |∫ ω, ‖sserIterate X Ftilde η x₁ ω k (T + 1) - xStar‖
          ∂(TauCeti.Probability.markovChainLaw π P) -
        ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar‖
          ∂(Measure.pi (fun _ : Fin T ↦ π))| := by
    rw [hdiff, Real.exp_neg]
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp_neg_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hexp_gt
    linarith
  exact ⟨hstat, hrev, hF_mono, hF_lip, hF_vi, hF_unbiased, hL1, hW, hL2, hβ_gt, hβ_le,
    hη_le, hspread, hdiff, hunguarded, hviol⟩

/-- Companion 2-state counterexample at step eigenvalue `λ = 1 / 8 = Real.exp (-β)` (`p = 9 / 16`,
`k = 1`), where the exact discrepancy `16133 / 524288 = 31.509765625 / 1024` (whose 2-decimal
numerator approximation is `3151 / 102400`) strictly exceeds `3 * Real.exp (-1) / 400`. -/
theorem erratum_emulate_iid_counterexample_eighth :
    let π := twoStatePi
    let P := twoStateKernel (9 / 16) (by norm_num) (by norm_num)
    let X : Set ℝ := Set.univ
    let Ftilde : ℝ → TwoStateΞ → ℝ := fun x ξ ↦ x + (ξ : ℝ) / 100
    let x₁ : ℝ := 0
    let xStar : ℝ := 0
    let T : ℕ := 4
    let η : ℝ := 1 / 4
    let c₀ : ℝ := Real.exp (-1)
    let β : ℝ := 3 * Real.log 2
    let ξtilde : ℕ → (Fin T → TwoStateΞ) → TwoStateΞ :=
      fun n ω ↦ ω ⟨(n / 1 - 1) % T, Nat.mod_lt _ (by omega)⟩
    P ∘ₘ π = π ∧
    Measure.compProd π P = (Measure.compProd π P).map Prod.swap ∧
    IsWassersteinMixing P 1 c₀ ∧
    IsWassersteinMixing P 1 (Real.exp (-β)) ∧
    |∫ ω, ‖sserIterate X Ftilde η x₁ ω 1 (T + 1) - xStar‖
        ∂(TauCeti.Probability.markovChainLaw π P) -
      ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) 1 (T + 1) - xStar‖
        ∂(Measure.pi (fun _ : Fin T ↦ π))| = 16133 / 524288 ∧
    |(16133 / 524288 : ℝ) - 3151 / 102400| = 3 / 13107200 ∧
    3 * Real.exp (-1) / 400 <
      |∫ ω, ‖sserIterate X Ftilde η x₁ ω 1 (T + 1) - xStar‖
          ∂(TauCeti.Probability.markovChainLaw π P) -
        ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) 1 (T + 1) - xStar‖
          ∂(Measure.pi (fun _ : Fin T ↦ π))| := by
  intro π P X Ftilde x₁ xStar T η c₀ β ξtilde
  have hp0 : (0 : ℝ) ≤ 9 / 16 := by norm_num
  have hp_half : (1 / 2 : ℝ) ≤ 9 / 16 := by norm_num
  have hp1 : (9 / 16 : ℝ) ≤ 1 := by norm_num
  have hstat : P ∘ₘ π = π := twoStateKernel_stationary hp0 hp1
  have hrev : Measure.compProd π P = (Measure.compProd π P).map Prod.swap :=
    twoStateKernel_reversible hp0 hp1
  have hW_expβ : IsWassersteinMixing P 1 (Real.exp (-β)) := by
    rw [three_log_two_eq.2, show (1 / 8 : ℝ) = 2 * (9 / 16) - 1 by norm_num]
    exact twoStateKernel_wasserstein hp_half hp1
  have hW_c₀ : IsWassersteinMixing P 1 c₀ := by
    refine twoStateKernel_wasserstein_exp_neg_one hp_half hp1 ?_
    have hexp_lt : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 * (9 / 16 : ℝ) - 1) = (8 : ℝ)⁻¹ by norm_num, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos 1) hexp_lt.le
  have hm_exp := counterexample_markov_expectation hp0 hp1 1 (by omega)
  have hiid_exp := counterexample_iid_expectation 1 (by omega)
  have hdiff : |∫ ω, ‖sserIterate X Ftilde η x₁ ω 1 (T + 1) - xStar‖
        ∂(TauCeti.Probability.markovChainLaw π P) -
      ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) 1 (T + 1) - xStar‖
        ∂(Measure.pi (fun _ : Fin T ↦ π))| = 16133 / 524288 := by
    change |∫ ω, ‖sserIterate Set.univ Ftilde (1 / 4 : ℝ) 0 ω 1 5 - 0‖
        ∂(TauCeti.Probability.markovChainLaw twoStatePi (twoStateKernel (9 / 16) hp0 hp1)) -
      ∫ ω, ‖sserIterate Set.univ Ftilde (1 / 4 : ℝ) 0 (fun n ↦ ξtilde n ω) 1 5 - 0‖
        ∂(Measure.pi (fun _ : Fin 4 ↦ twoStatePi))| = _
    rw [hm_exp, hiid_exp]; norm_num
  have hround : |(16133 / 524288 : ℝ) - 3151 / 102400| = 3 / 13107200 := by norm_num
  have hviol : 3 * Real.exp (-1) / 400 <
      |∫ ω, ‖sserIterate X Ftilde η x₁ ω 1 (T + 1) - xStar‖
          ∂(TauCeti.Probability.markovChainLaw π P) -
        ∫ ω, ‖sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) 1 (T + 1) - xStar‖
          ∂(Measure.pi (fun _ : Fin T ↦ π))| := by
    rw [hdiff, Real.exp_neg]
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp_neg_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hexp_gt
    linarith
  exact ⟨hstat, hrev, hW_c₀, hW_expβ, hdiff, hround, hviol⟩

end Counterexample

end Papers.arxiv_2601_01502
