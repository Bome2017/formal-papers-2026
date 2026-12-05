module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Alexandre Duplessis,
   Arnaud Fickinger, "Towards Scalable Persistence-Based Topological Optimization",
   arXiv:2605.10996 (v1), https://arxiv.org/abs/2605.10996v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_10996.NadarayaWatsonField
public import Papers.arxiv_2605_10996.PersistentObjectives
public import Papers.arxiv_2605_10996.RandomSlicing

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Scalable NW-Convolution and Random-Slicing Optimization Pipeline

This module formalizes the exponential bandwidth parameterization, active-anchor Nadaraya-Watson
(NW) convolution field, one-step look-ahead gradient bandwidth learning, and full
random-slicing + NW-convolution optimization trajectory from Bendahi, Duplessis, and Fickinger,
"Towards Scalable Persistence-Based Topological Optimization" (`arXiv:2605.10996v1`).

## Main declarations

- **Exponential bandwidth schedule**: `bandwidthOfParam`, `bandwidthOfParam_def`,
  `bandwidthOfParam_apply`, `bandwidthOfParam_pos`, `bandwidthOfParam_ne_zero`,
  `bandwidthOfParam_zero`, `hasDerivAt_bandwidthOfParam`, `contDiff_bandwidthOfParam`.
- **Active-anchor NW field**: `activeAnchorField`, `activeAnchorField_def`,
  `activeAnchorField_of_nonempty`, `activeAnchorField_of_empty`, `norm_activeAnchorField_le`,
  `norm_activeAnchorField_le_of_nonempty`, `contDiff_activeAnchorField`,
  `lipschitzWith_activeAnchorField`, and `norm_activeAnchorField_at_anchor_sub_le`.
- **Look-ahead point cloud and online bandwidth learning**: `lookaheadPointCloud`,
  `lookaheadPointCloud_def`, `lookaheadPointCloud_apply`,
  `norm_lookaheadPointCloud_sub_le`, `contDiff_lookaheadPointCloud_param`,
  `differentiable_lookaheadPointCloud_param`, `lookaheadLoss`, `lookaheadLoss_def`,
  `lookaheadLoss_apply`, `learnSigmaStep`, `learnSigmaStep_def`, `learnSigmaStep_apply`,
  `bandwidthOfParam_learnSigmaStep_pos`, and `differentiable_lookaheadLoss`.
- **Full NW-Convolution + Random Slicing optimization pipeline**: `NWOptConfig`,
  `nwOptSubsample`, `nwOptSubsample_def`, `nwOptActiveAnchors`, `nwOptActiveAnchors_def`,
  `nwOptNextParam`, `nwOptNextParam_def`, `nwOptField`, `nwOptField_def`, `nwOptStep`,
  `nwOptStep_def`, `nwOptTrajectory`, `nwOptTrajectory_zero`, `nwOptTrajectory_succ`,
  `bandwidth_pos_nwOptTrajectory`, `activeAnchors_subset_subsample`,
  `card_activeAnchors_le_subsampleSize`, `norm_nwOptStep_sub_le`,
  `lipschitzWith_nwOptStep_field`, and `anchor_error_nwOptStep_field`.
- **Concrete non-vacuity witness**: `witnessConfig`, `witnessCloud`, `witnessCloud_apply`,
  `witnessGrad`, `witnessLoss`, `witnessDirs`, `differentiable_witnessLoss`,
  `bandwidth_pos_witnessTrajectory`, `subsample_witnessCloud_eq`,
  `activeAnchors_witnessCloud_eq`, `activeAnchorField_witnessCloud_eq`, and
  `nwOptStep_witnessCloud_eq`.

## Source correspondence

- `iclr2026_conference.tex` (`arXiv:2605.10996v1`):
  - Section 5: exponential bandwidth parameterization
    `\label{eq:sigma_param}` (`bandwidthOfParam`), one-step look-ahead point cloud
    `\label{eq:lookahead}` (`lookaheadPointCloud`), and look-ahead gradient update
    `\label{eq:meta_sigma}` (`learnSigmaStep`).
  - Appendix A.2 (`\label{app:learn_sigma}`, Algorithm 2 `\label{alg:learn_sigma}`):
    one-step look-ahead bandwidth update (`learnSigmaStep`, `bandwidthOfParam_learnSigmaStep_pos`).
  - Appendix A.3 (`\label{app:nw_algo}`, Algorithm 3 `\label{alg:nw_random_slicing}`):
    full random-slicing + NW-convolution optimization loop (`NWOptConfig`, `nwOptStep`,
    `nwOptTrajectory`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2605_10996

/-! ### 1. Exponential Bandwidth Schedule -/

section BandwidthSchedule

/-- Exponential bandwidth parameterization `σ(θ) = σ₀ * exp(θ)` enforcing positivity. -/
def bandwidthOfParam (σ₀ θ : ℝ) : ℝ :=
  σ₀ * Real.exp θ

/-- Definitional unfolding of `bandwidthOfParam`. -/
theorem bandwidthOfParam_def (σ₀ θ : ℝ) :
    bandwidthOfParam σ₀ θ = σ₀ * Real.exp θ :=
  rfl

/-- Evaluation formula for `bandwidthOfParam`. -/
@[simp, grind =]
theorem bandwidthOfParam_apply (σ₀ θ : ℝ) :
    bandwidthOfParam σ₀ θ = σ₀ * Real.exp θ :=
  rfl

/-- For `0 < σ₀`, `bandwidthOfParam σ₀ θ` is strictly positive for all `θ : ℝ`. -/
theorem bandwidthOfParam_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (θ : ℝ) :
    0 < bandwidthOfParam σ₀ θ := by
  rw [bandwidthOfParam_def]
  exact mul_pos hσ₀ (Real.exp_pos θ)

/-- For `σ₀ ≠ 0`, `bandwidthOfParam σ₀ θ` is nonzero for all `θ : ℝ`. -/
theorem bandwidthOfParam_ne_zero {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (θ : ℝ) :
    bandwidthOfParam σ₀ θ ≠ 0 := by
  rw [bandwidthOfParam_def]
  exact mul_ne_zero hσ₀ (Real.exp_ne_zero θ)

/-- At `θ = 0`, `bandwidthOfParam σ₀ 0` equals the base bandwidth `σ₀`. -/
theorem bandwidthOfParam_zero (σ₀ : ℝ) :
    bandwidthOfParam σ₀ 0 = σ₀ := by
  rw [bandwidthOfParam_def, Real.exp_zero, mul_one]

/-- Derivative of `bandwidthOfParam σ₀` at `θ` equals `bandwidthOfParam σ₀ θ`. -/
theorem hasDerivAt_bandwidthOfParam (σ₀ θ : ℝ) :
    HasDerivAt (bandwidthOfParam σ₀) (bandwidthOfParam σ₀ θ) θ := by
  have hfun : bandwidthOfParam σ₀ = fun t : ℝ ↦ σ₀ * Real.exp t := rfl
  rw [hfun]
  exact (Real.hasDerivAt_exp θ).const_mul σ₀

/-- `bandwidthOfParam σ₀` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_bandwidthOfParam (σ₀ : ℝ) :
    ContDiff ℝ ⊤ (bandwidthOfParam σ₀) := by
  have hfun : bandwidthOfParam σ₀ = fun t : ℝ ↦ σ₀ * Real.exp t := rfl
  rw [hfun]
  exact contDiff_const.mul contDiff_id.exp

end BandwidthSchedule

/-! ### 2. Active-Anchor Nadaraya-Watson Field -/

section ActiveField

/-- Nadaraya-Watson field restricted to an active anchor index subset `I : Finset (Fin n)`,
returning `0` when `I = ∅`. -/
def activeAnchorField {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if I.Nonempty then
    nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ z
  else 0

/-- Definitional unfolding of `activeAnchorField`. -/
theorem activeAnchorField_def {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    activeAnchorField X g I σ z =
      if I.Nonempty then
        nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ z
      else 0 :=
  rfl

/-- Evaluation of `activeAnchorField` when the active anchor set `I` is nonempty. -/
theorem activeAnchorField_of_nonempty {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    activeAnchorField X g I σ z =
      nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ z := by
  rw [activeAnchorField_def, ite_eq_left_iff]
  intro hnot
  exact (hnot hI).elim

/-- Evaluation of `activeAnchorField` on the empty anchor set `∅`. -/
@[simp, grind =]
theorem activeAnchorField_of_empty {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    activeAnchorField X g ∅ σ z = 0 := by
  simp [activeAnchorField_def]

/-- Uniform norm bound on `activeAnchorField X g I σ z` when `0 ≤ M` and `‖g i‖ ≤ M` for
all `i ∈ I`. -/
theorem norm_activeAnchorField_le {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ I, ‖g i‖ ≤ M) :
    ‖activeAnchorField X g I σ z‖ ≤ M := by
  by_cases hI : I.Nonempty
  · have : Nonempty I := hI.to_subtype
    rw [activeAnchorField_of_nonempty X g hI]
    exact norm_nwField_le (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ z fun i ↦ hM i.1 i.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, activeAnchorField_of_empty, norm_zero]
    exact hM0

/-- Uniform norm bound on `activeAnchorField X g I σ z` for nonempty `I` when `‖g i‖ ≤ M` for
all `i ∈ I`. -/
theorem norm_activeAnchorField_le_of_nonempty {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : ∀ i ∈ I, ‖g i‖ ≤ M) :
    ‖activeAnchorField X g I σ z‖ ≤ M := by
  obtain ⟨i₀, hi₀⟩ := hI
  exact norm_activeAnchorField_le X g I σ z (le_trans (norm_nonneg _) (hM i₀ hi₀)) hM

/-- The active-anchor field `activeAnchorField X g I σ` is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_activeAnchorField {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n)) (σ : ℝ) :
    ContDiff ℝ ⊤ (activeAnchorField X g I σ) := by
  by_cases hI : I.Nonempty
  · have : Nonempty I := hI.to_subtype
    have hfun :
        activeAnchorField X g I σ =
          nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ := by
      funext z
      exact activeAnchorField_of_nonempty X g hI σ z
    rw [hfun]
    exact contDiff_nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ
  · have hfun : activeAnchorField X g I σ = fun _ ↦ 0 := by
      funext z
      rw [Finset.not_nonempty_iff_eq_empty.mp hI, activeAnchorField_of_empty]
    rw [hfun]
    exact contDiff_const

/-- Global Lipschitz continuity of `activeAnchorField X g I σ` on nonempty anchor sets `I` with
constant `Metric.diam (X '' I) * M / σ ^ 2`. -/
theorem lipschitzWith_activeAnchorField {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) {I : Finset (Fin n)} (hI : I.Nonempty)
    {σ M : ℝ} (hσ : σ ≠ 0) (hM : ∀ i ∈ I, ‖g i‖ ≤ M) :
    LipschitzWith
      (Real.toNNReal ((Metric.diam (X '' (I : Set (Fin n))) * M) / σ ^ 2))
      (activeAnchorField X g I σ) := by
  have : Nonempty I := hI.to_subtype
  have hfun :
      activeAnchorField X g I σ =
        nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) σ := by
    funext z
    exact activeAnchorField_of_nonempty X g hI σ z
  have hrange :
      Set.range (fun i : I ↦ X i.1) = X '' (I : Set (Fin n)) := by
    ext y
    simp
  rw [hfun, ← hrange]
  exact lipschitzWith_nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) hσ
    fun i ↦ hM i.1 i.2

/-- Anchor interpolation error bound for `activeAnchorField` at any active anchor `i ∈ I`. -/
theorem norm_activeAnchorField_at_anchor_sub_le {d n : ℕ}
    (X g : Fin n → EuclideanSpace ℝ (Fin d)) {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I)
    (σ : ℝ) {M : ℝ} (hM : ∀ j ∈ I, ‖g j‖ ≤ M) :
    ‖activeAnchorField X g I σ (X i) - g i‖ ≤
      2 * M *
        (anchorMixing (fun j : I ↦ X j.1) σ ⟨i, hi⟩ /
          (1 + anchorMixing (fun j : I ↦ X j.1) σ ⟨i, hi⟩)) := by
  have hI : I.Nonempty := ⟨i, hi⟩
  have : Nonempty I := ⟨⟨i, hi⟩⟩
  rw [activeAnchorField_of_nonempty X g hI]
  exact norm_nwField_at_anchor_sub_le (fun j : I ↦ X j.1) (fun j : I ↦ g j.1) σ ⟨i, hi⟩
    fun j ↦ hM j.1 j.2

end ActiveField

/-! ### 3. Look-Ahead Point Cloud and Bandwidth Learning -/

section LookaheadAndLearnSigma

/-- One-step look-ahead point cloud `X⁺(θ) = X - η_X • v̄_θ(X)` parameterized by log-bandwidth
parameter `θ : ℝ` via `σ(θ) = bandwidthOfParam σ₀ θ`. -/
def lookaheadPointCloud {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX : ℝ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ X j - ηX • activeAnchorField X g I (bandwidthOfParam σ₀ θ) (X j)

/-- Definitional unfolding of `lookaheadPointCloud`. -/
theorem lookaheadPointCloud_def {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX : ℝ) :
    lookaheadPointCloud X I g σ₀ θ ηX =
      fun j ↦ X j - ηX • activeAnchorField X g I (bandwidthOfParam σ₀ θ) (X j) :=
  rfl

/-- Pointwise coordinate evaluation of `lookaheadPointCloud`. -/
@[simp, grind =]
theorem lookaheadPointCloud_apply {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX : ℝ) (j : Fin n) :
    lookaheadPointCloud X I g σ₀ θ ηX j =
      X j - ηX • activeAnchorField X g I (bandwidthOfParam σ₀ θ) (X j) :=
  rfl

/-- Pointwise displacement bound `‖lookaheadPointCloud X I g σ₀ θ ηX j - X j‖ ≤ |η_X| * M`
when `0 ≤ M` and `‖g i‖ ≤ M` for all `i ∈ I`. -/
theorem norm_lookaheadPointCloud_sub_le {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX : ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ I, ‖g i‖ ≤ M) (j : Fin n) :
    ‖lookaheadPointCloud X I g σ₀ θ ηX j - X j‖ ≤ |ηX| * M := by
  rw [lookaheadPointCloud_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_activeAnchorField_le X g I (bandwidthOfParam σ₀ θ) (X j) hM0 hM) (abs_nonneg ηX)

private lemma contDiff_gaussianAffinity_bandwidth {E : Type*} [NormedAddCommGroup E]
    (xᵢ z : E) {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ ⊤ σ) (hσ_ne : ∀ θ, σ θ ≠ 0) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ gaussianAffinity xᵢ (σ θ) z) := by
  have hfun :
      (fun θ : ℝ ↦ gaussianAffinity xᵢ (σ θ) z) =
        fun θ : ℝ ↦ Real.exp (- ‖z - xᵢ‖ ^ 2 / (2 * (σ θ) ^ 2)) := by
    ext θ
    rw [gaussianAffinity_def]
  rw [hfun]
  have hden : ContDiff ℝ ⊤ (fun θ : ℝ ↦ 2 * (σ θ) ^ 2) :=
    contDiff_const.mul (hσ_cd.pow 2)
  have hden_ne : ∀ θ : ℝ, 2 * (σ θ) ^ 2 ≠ 0 :=
    fun θ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hσ_ne θ))
  exact (contDiff_const.div hden hden_ne).exp

private lemma contDiff_nwPartition_bandwidth {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [Fintype ι] (x : ι → E) (z : E)
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ ⊤ σ) (hσ_ne : ∀ θ, σ θ ≠ 0) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ nwPartition x (σ θ) z) := by
  have hfun :
      (fun θ : ℝ ↦ nwPartition x (σ θ) z) =
        fun θ : ℝ ↦ ∑ i : ι, gaussianAffinity (x i) (σ θ) z := by
    ext θ
    rw [nwPartition_def]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_gaussianAffinity_bandwidth (x i) z hσ_cd hσ_ne

private lemma contDiff_nwWeight_bandwidth {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → E) (z : E)
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ ⊤ σ) (hσ_ne : ∀ θ, σ θ ≠ 0) (i : ι) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ nwWeight x (σ θ) z i) := by
  have hfun :
      (fun θ : ℝ ↦ nwWeight x (σ θ) z i) =
        fun θ : ℝ ↦ gaussianAffinity (x i) (σ θ) z / nwPartition x (σ θ) z := by
    ext θ
    rw [nwWeight_def]
  rw [hfun]
  exact (contDiff_gaussianAffinity_bandwidth (x i) z hσ_cd hσ_ne).div
    (contDiff_nwPartition_bandwidth x z hσ_cd hσ_ne)
    (fun θ ↦ (nwPartition_pos x (σ θ) z).ne')

private lemma contDiff_nwField_bandwidth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [Nonempty ι] (x g : ι → E) (z : E)
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ ⊤ σ) (hσ_ne : ∀ θ, σ θ ≠ 0) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ nwField x g (σ θ) z) := by
  have hfun :
      (fun θ : ℝ ↦ nwField x g (σ θ) z) =
        fun θ : ℝ ↦ ∑ i : ι, nwWeight x (σ θ) z i • g i := by
    ext θ
    rw [nwField_def]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦
    (contDiff_nwWeight_bandwidth x z hσ_cd hσ_ne i).smul contDiff_const

/-- For `σ₀ ≠ 0`, the look-ahead point cloud `θ ↦ lookaheadPointCloud X I g σ₀ θ ηX` is `C^∞`
smooth with respect to the log-bandwidth parameter `θ : ℝ`. -/
theorem contDiff_lookaheadPointCloud_param {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (ηX : ℝ) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ lookaheadPointCloud X I g σ₀ θ ηX) := by
  rw [contDiff_pi]
  intro j
  by_cases hI : I.Nonempty
  · have : Nonempty I := hI.to_subtype
    have hfun :
        (fun θ : ℝ ↦ lookaheadPointCloud X I g σ₀ θ ηX j) =
          fun θ : ℝ ↦
            X j - ηX • nwField (fun i : I ↦ X i.1) (fun i : I ↦ g i.1)
              (bandwidthOfParam σ₀ θ) (X j) := by
      ext θ
      rw [lookaheadPointCloud_apply, activeAnchorField_of_nonempty X g hI]
    rw [hfun]
    have hfield := contDiff_nwField_bandwidth
      (fun i : I ↦ X i.1) (fun i : I ↦ g i.1) (X j)
      (contDiff_bandwidthOfParam σ₀) (bandwidthOfParam_ne_zero hσ₀)
    exact contDiff_const.sub ((contDiff_const (c := ηX)).smul hfield)
  · have hfun :
        (fun θ : ℝ ↦ lookaheadPointCloud X I g σ₀ θ ηX j) = fun _ ↦ X j := by
      ext θ
      rw [lookaheadPointCloud_apply, Finset.not_nonempty_iff_eq_empty.mp hI,
        activeAnchorField_of_empty, smul_zero, sub_zero]
    rw [hfun]
    exact contDiff_const

/-- For `σ₀ ≠ 0`, the look-ahead point cloud `θ ↦ lookaheadPointCloud X I g σ₀ θ ηX` is
differentiable everywhere on `ℝ`. -/
theorem differentiable_lookaheadPointCloud_param {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (ηX : ℝ) :
    Differentiable ℝ (fun θ : ℝ ↦ lookaheadPointCloud X I g σ₀ θ ηX) :=
  (contDiff_lookaheadPointCloud_param X I g hσ₀ ηX).differentiable (by simp)

/-- One-step look-ahead objective `θ ↦ loss (lookaheadPointCloud X I g σ₀ θ ηX)`. -/
def lookaheadLoss {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ ηX θ : ℝ) : ℝ :=
  loss (lookaheadPointCloud X I g σ₀ θ ηX)

/-- Definitional unfolding of `lookaheadLoss`. -/
theorem lookaheadLoss_def {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ ηX θ : ℝ) :
    lookaheadLoss loss X I g σ₀ ηX θ =
      loss (lookaheadPointCloud X I g σ₀ θ ηX) :=
  rfl

/-- Evaluation formula for `lookaheadLoss`. -/
@[simp, grind =]
theorem lookaheadLoss_apply {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ ηX θ : ℝ) :
    lookaheadLoss loss X I g σ₀ ηX θ =
      loss (lookaheadPointCloud X I g σ₀ θ ηX) :=
  rfl

/-- Look-ahead gradient update for the log-bandwidth parameter `θ`:
`θ - η_σ * deriv (lookaheadLoss loss X I g σ₀ ηX) θ`. -/
def learnSigmaStep {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX ησ : ℝ) : ℝ :=
  θ - ησ * deriv (lookaheadLoss loss X I g σ₀ ηX) θ

/-- Definitional unfolding of `learnSigmaStep`. -/
theorem learnSigmaStep_def {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX ησ : ℝ) :
    learnSigmaStep loss X I g σ₀ θ ηX ησ =
      θ - ησ * deriv (lookaheadLoss loss X I g σ₀ ηX) θ :=
  rfl

/-- Evaluation formula for `learnSigmaStep`. -/
@[simp, grind =]
theorem learnSigmaStep_apply {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ₀ θ ηX ησ : ℝ) :
    learnSigmaStep loss X I g σ₀ θ ηX ησ =
      θ - ησ * deriv (lookaheadLoss loss X I g σ₀ ηX) θ :=
  rfl

/-- When `0 < σ₀`, the updated bandwidth `bandwidthOfParam σ₀ (learnSigmaStep ...)` remains
strictly positive after every look-ahead gradient step. -/
theorem bandwidthOfParam_learnSigmaStep_pos {d n : ℕ}
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (θ ηX ησ : ℝ) :
    0 < bandwidthOfParam σ₀ (learnSigmaStep loss X I g σ₀ θ ηX ησ) :=
  bandwidthOfParam_pos hσ₀ _

/-- When `loss` is differentiable on `(Fin n → EuclideanSpace ℝ (Fin d))` and `σ₀ ≠ 0`,
`lookaheadLoss loss X I g σ₀ ηX` is differentiable everywhere on `ℝ`. -/
theorem differentiable_lookaheadLoss {d n : ℕ}
    {loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hloss : Differentiable ℝ loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (ηX : ℝ) :
    Differentiable ℝ (lookaheadLoss loss X I g σ₀ ηX) :=
  hloss.comp (differentiable_lookaheadPointCloud_param X I g hσ₀ ηX)

end LookaheadAndLearnSigma

/-! ### 4. Full NW-Convolution + Random Slicing Optimization Pipeline -/

section OptimizationPipeline

/-- Hyperparameter configuration for the NW-convolution + random-slicing optimization pipeline. -/
@[ext]
structure NWOptConfig (n d : ℕ) where
  /-- Subsample budget `s` used at each random-slicing step. -/
  subsampleSize : ℕ
  /-- Minimum subsample size `2 ≤ s` required for projection stratification. -/
  hs₂ : 2 ≤ subsampleSize
  /-- Upper bound `s ≤ n` ensuring the subsample fits inside the `n`-point cloud. -/
  hsn : subsampleSize ≤ n
  /-- Base bandwidth `σ₀ > 0` in the exponential schedule `σ(θ) = σ₀ * exp(θ)`. -/
  baseBandwidth : ℝ
  /-- Strict positivity `0 < σ₀` of the base bandwidth. -/
  hσ₀ : 0 < baseBandwidth
  /-- Point-cloud update step size `η_X`. -/
  stepSizeX : ℝ
  /-- Look-ahead gradient learning rate `η_σ` for the log-bandwidth parameter `θ`. -/
  stepSizeSigma : ℝ
  /-- Flag indicating whether `θ` is updated online via `learnSigmaStep`. -/
  learnSigma : Bool

/-- Projection-stratified random-slicing subsample `S` selected at point cloud `X` along slice
direction `u`. -/
def nwOptSubsample {d n : ℕ} (cfg : NWOptConfig n d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin n) :=
  randomSlicingIndices X u cfg.subsampleSize cfg.hs₂ cfg.hsn

/-- Definitional unfolding of `nwOptSubsample`. -/
theorem nwOptSubsample_def {d n : ℕ} (cfg : NWOptConfig n d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    nwOptSubsample cfg X u =
      randomSlicingIndices X u cfg.subsampleSize cfg.hs₂ cfg.hsn :=
  rfl

/-- Active anchor subset `I = S ∩ anchorIndexSet (grad X S)` for subsample `S` and sparse
subsample gradient `grad X S`. -/
def nwOptActiveAnchors {d n : ℕ} (cfg : NWOptConfig n d)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin n) :=
  nwOptSubsample cfg X u ∩ anchorIndexSet (grad X (nwOptSubsample cfg X u))

/-- Definitional unfolding of `nwOptActiveAnchors`. -/
theorem nwOptActiveAnchors_def {d n : ℕ} (cfg : NWOptConfig n d)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    nwOptActiveAnchors cfg grad X u =
      nwOptSubsample cfg X u ∩ anchorIndexSet (grad X (nwOptSubsample cfg X u)) :=
  rfl

/-- Updated log-bandwidth parameter `θ'` in a single step of the NW-convolution pipeline
(updated via `learnSigmaStep` when `cfg.learnSigma = true`, and kept at `θ` otherwise). -/
def nwOptNextParam {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℝ :=
  if cfg.learnSigma then
    learnSigmaStep loss X (nwOptActiveAnchors cfg grad X u)
      (grad X (nwOptSubsample cfg X u)) cfg.baseBandwidth θ cfg.stepSizeX cfg.stepSizeSigma
  else θ

/-- Definitional unfolding of `nwOptNextParam`. -/
theorem nwOptNextParam_def {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    nwOptNextParam cfg loss grad X u θ =
      if cfg.learnSigma then
        learnSigmaStep loss X (nwOptActiveAnchors cfg grad X u)
          (grad X (nwOptSubsample cfg X u)) cfg.baseBandwidth θ cfg.stepSizeX cfg.stepSizeSigma
      else θ :=
  rfl

/-- Active-anchor Nadaraya-Watson vector field constructed at a single optimization step. -/
def nwOptField {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  activeAnchorField X (grad X (nwOptSubsample cfg X u))
    (nwOptActiveAnchors cfg grad X u)
    (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ))

/-- Definitional unfolding of `nwOptField`. -/
theorem nwOptField_def {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    nwOptField cfg loss grad X u θ =
      activeAnchorField X (grad X (nwOptSubsample cfg X u))
        (nwOptActiveAnchors cfg grad X u)
        (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ)) :=
  rfl

/-- One full iteration of the NW-Convolution + Random Slicing optimization algorithm, updating
both the point cloud `X` and the log-bandwidth parameter `θ`. -/
def nwOptStep {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) × ℝ :=
  (fun j ↦ X j - cfg.stepSizeX • nwOptField cfg loss grad X u θ (X j),
   nwOptNextParam cfg loss grad X u θ)

/-- Definitional unfolding of `nwOptStep`. -/
theorem nwOptStep_def {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    nwOptStep cfg loss grad u X θ =
      (fun j ↦ X j - cfg.stepSizeX • nwOptField cfg loss grad X u θ (X j),
       nwOptNextParam cfg loss grad X u θ) :=
  rfl

/-- Multi-epoch optimization trajectory `(X_t, θ_t)_{t ∈ ℕ}` generated by iterating `nwOptStep`
along a sequence of slice directions `dirs : ℕ → EuclideanSpace ℝ (Fin d)`. -/
def nwOptTrajectory {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : ℕ → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) × ℝ
  | 0 => (X₀, θ₀)
  | t + 1 =>
    let st := nwOptTrajectory cfg loss grad dirs X₀ θ₀ t
    nwOptStep cfg loss grad (dirs t) st.1 st.2

/-- Initial state of `nwOptTrajectory` at epoch `0`. -/
@[simp, grind =]
theorem nwOptTrajectory_zero {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : ℕ → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ) :
    nwOptTrajectory cfg loss grad dirs X₀ θ₀ 0 = (X₀, θ₀) :=
  rfl

/-- Recursive step relation of `nwOptTrajectory` at epoch `t + 1`. -/
@[simp, grind =]
theorem nwOptTrajectory_succ {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : ℕ → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ) (t : ℕ) :
    nwOptTrajectory cfg loss grad dirs X₀ θ₀ (t + 1) =
      nwOptStep cfg loss grad (dirs t)
        (nwOptTrajectory cfg loss grad dirs X₀ θ₀ t).1
        (nwOptTrajectory cfg loss grad dirs X₀ θ₀ t).2 :=
  rfl

/-- Strict positivity of the bandwidth `bandwidthOfParam cfg.baseBandwidth θ_t` at every epoch
`t : ℕ` along `nwOptTrajectory`. -/
theorem bandwidth_pos_nwOptTrajectory {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : ℕ → EuclideanSpace ℝ (Fin d))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ) (t : ℕ) :
    0 < bandwidthOfParam cfg.baseBandwidth
      (nwOptTrajectory cfg loss grad dirs X₀ θ₀ t).2 :=
  bandwidthOfParam_pos cfg.hσ₀ _

/-- At every step, the active anchor set `nwOptActiveAnchors cfg grad X u` is a subset of the
random-slicing subsample `nwOptSubsample cfg X u`. -/
theorem activeAnchors_subset_subsample {d n : ℕ} (cfg : NWOptConfig n d)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    nwOptActiveAnchors cfg grad X u ⊆ nwOptSubsample cfg X u :=
  Finset.inter_subset_left

/-- At every step, the number of active anchors is at most `cfg.subsampleSize`. -/
theorem card_activeAnchors_le_subsampleSize {d n : ℕ} (cfg : NWOptConfig n d)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    (nwOptActiveAnchors cfg grad X u).card ≤ cfg.subsampleSize := by
  calc
    (nwOptActiveAnchors cfg grad X u).card
      ≤ (nwOptSubsample cfg X u).card :=
        Finset.card_le_card (activeAnchors_subset_subsample cfg grad X u)
    _ = cfg.subsampleSize :=
        card_randomSlicingIndices X u cfg.subsampleSize cfg.hs₂ cfg.hsn

/-- Pointwise step displacement bound: if `‖grad X (nwOptSubsample cfg X u) i‖ ≤ M` for all
active anchors `i ∈ nwOptActiveAnchors cfg grad X u` with `0 ≤ M`, then every point moves by at
most `|cfg.stepSizeX| * M`. -/
theorem norm_nwOptStep_sub_le {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ nwOptActiveAnchors cfg grad X u,
      ‖grad X (nwOptSubsample cfg X u) i‖ ≤ M)
    (j : Fin n) :
    ‖(nwOptStep cfg loss grad u X θ).1 j - X j‖ ≤ |cfg.stepSizeX| * M := by
  rw [nwOptStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, nwOptField_def]
  exact mul_le_mul_of_nonneg_left
    (norm_activeAnchorField_le X (grad X (nwOptSubsample cfg X u))
      (nwOptActiveAnchors cfg grad X u)
      (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ))
      (X j) hM0 hM)
    (abs_nonneg cfg.stepSizeX)

/-- Global Lipschitz bound for the step vector field `nwOptField cfg loss grad X u θ` whenever
the active anchor set `nwOptActiveAnchors cfg grad X u` is nonempty. -/
theorem lipschitzWith_nwOptStep_field {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (hI : (nwOptActiveAnchors cfg grad X u).Nonempty)
    {M : ℝ}
    (hM : ∀ i ∈ nwOptActiveAnchors cfg grad X u,
      ‖grad X (nwOptSubsample cfg X u) i‖ ≤ M) :
    LipschitzWith
      (Real.toNNReal
        ((Metric.diam (X '' (nwOptActiveAnchors cfg grad X u : Set (Fin n))) * M) /
          (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ)) ^ 2))
      (nwOptField cfg loss grad X u θ) := by
  rw [nwOptField_def]
  exact lipschitzWith_activeAnchorField X (grad X (nwOptSubsample cfg X u)) hI
    (bandwidthOfParam_ne_zero cfg.hσ₀.ne' _) hM

/-- Anchor interpolation error bound for the step vector field `nwOptField cfg loss grad X u θ`
at every active anchor `i ∈ nwOptActiveAnchors cfg grad X u`. -/
theorem anchor_error_nwOptStep_field {d n : ℕ} (cfg : NWOptConfig n d)
    (loss : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (grad : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    {i : Fin n} (hi : i ∈ nwOptActiveAnchors cfg grad X u)
    {M : ℝ}
    (hM : ∀ j ∈ nwOptActiveAnchors cfg grad X u,
      ‖grad X (nwOptSubsample cfg X u) j‖ ≤ M) :
    ‖nwOptField cfg loss grad X u θ (X i) - grad X (nwOptSubsample cfg X u) i‖ ≤
      2 * M *
        (anchorMixing (fun j : nwOptActiveAnchors cfg grad X u ↦ X j.1)
          (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ)) ⟨i, hi⟩ /
        (1 + anchorMixing (fun j : nwOptActiveAnchors cfg grad X u ↦ X j.1)
          (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ)) ⟨i, hi⟩)) := by
  rw [nwOptField_def]
  exact norm_activeAnchorField_at_anchor_sub_le X (grad X (nwOptSubsample cfg X u)) hi
    (bandwidthOfParam cfg.baseBandwidth (nwOptNextParam cfg loss grad X u θ)) hM

end OptimizationPipeline

/-! ### 5. Concrete Non-Vacuity Witness (n = 6, d = 2, s = 3, learnSigma = true) -/

section ConcreteWitness

/-- Concrete `NWOptConfig` for `n = 6` points in `ℝ^2` with `subsampleSize = 3`,
`baseBandwidth = 1 / 10`, `stepSizeX = 1 / 5`, `stepSizeSigma = 1 / 10`, and `learnSigma = true`.
-/
def witnessConfig : NWOptConfig 6 2 where
  subsampleSize := 3
  hs₂ := by decide
  hsn := by decide
  baseBandwidth := 1 / 10
  hσ₀ := by norm_num
  stepSizeX := 1 / 5
  stepSizeSigma := 1 / 10
  learnSigma := true

/-- Concrete 6-point cloud in `ℝ^2` with strictly increasing first coordinates. -/
def witnessCloud : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 0 0
  | 1 => vec2 1 1
  | 2 => vec2 2 0
  | 3 => vec2 3 1
  | 4 => vec2 4 0
  | 5 => vec2 5 1

/-- Coordinate evaluation of `witnessCloud`. -/
@[simp, grind =]
lemma witnessCloud_apply (i : Fin 6) :
    witnessCloud i = vec2 (i.1 : ℝ) (if i.1 % 2 = 0 then 0 else 1) := by
  fin_cases i <;> simp [witnessCloud]

/-- Concrete sparse subsample gradient assigning `(-1, 0)` to odd-indexed points inside the
selected subsample `S` and `0` elsewhere. -/
def witnessGrad (_X : Fin 6 → EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin 6)) :
    Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i ∈ S ∧ i.1 % 2 = 1 then vec2 (-1) 0 else 0

/-- Concrete smooth quadratic radial objective `∑ i, ‖X i‖^2` on 6-point clouds in `ℝ^2`. -/
def witnessLoss (X : Fin 6 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 6, ‖X i‖ ^ 2

/-- Constant horizontal unit slice direction sequence `t ↦ (1, 0)` in `ℝ^2`. -/
def witnessDirs : ℕ → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ vec2 1 0

/-- Smoothness (`C^∞`) and differentiability of `witnessLoss`. -/
theorem differentiable_witnessLoss : Differentiable ℝ witnessLoss := by
  have hfun : witnessLoss = fun X : Fin 6 → EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 6, ‖X i‖ ^ 2 :=
    rfl
  rw [hfun]
  have hcd : ContDiff ℝ ⊤ (fun X : Fin 6 → EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 6, ‖X i‖ ^ 2) := by
    refine ContDiff.sum fun i _ ↦ ?_
    have hi : ContDiff ℝ ⊤ (fun X : Fin 6 → EuclideanSpace ℝ (Fin 2) ↦ X i) :=
      contDiff_pi.mp contDiff_id i
    exact hi.norm_sq ℝ
  exact hcd.differentiable (by simp)

/-- At every epoch `t : ℕ`, the learned bandwidth along `nwOptTrajectory witnessConfig` is
strictly positive. -/
theorem bandwidth_pos_witnessTrajectory (t : ℕ) :
    0 < bandwidthOfParam witnessConfig.baseBandwidth
      (nwOptTrajectory witnessConfig witnessLoss witnessGrad witnessDirs witnessCloud 0 t).2 :=
  bandwidth_pos_nwOptTrajectory witnessConfig witnessLoss witnessGrad witnessDirs witnessCloud 0 t

private lemma norm_vec2_one_zero : ‖vec2 1 0‖ = 1 := by
  have hsq : ‖vec2 1 0‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma sliceProjections_witnessCloud (i : Fin 6) :
    sliceProjections witnessCloud (vec2 1 0) i = (i.1 : ℝ) := by
  rw [sliceProjections_apply, normalizeDirection_of_norm_eq_one norm_vec2_one_zero,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp [witnessCloud_apply]

private lemma sliceSortPerm_witnessCloud :
    sliceSortPerm witnessCloud (vec2 1 0) = Equiv.refl (Fin 6) := by
  rw [sliceSortPerm_def, Tuple.sort_eq_refl_iff_monotone]
  intro i j hij
  rw [sliceProjections_witnessCloud i, sliceProjections_witnessCloud j]
  exact Nat.cast_le.mpr hij

/-- Along horizontal slice direction `(1, 0)`, random slicing of `witnessCloud` (`n = 6`, `s = 3`)
selects the evenly spaced subsample `{0, 2, 5}`. -/
theorem subsample_witnessCloud_eq :
    nwOptSubsample witnessConfig witnessCloud (vec2 1 0) = {0, 2, 5} := by
  rw [nwOptSubsample_def, randomSlicingIndices_def, sliceSortPerm_witnessCloud]
  ext i
  rw [Finset.mem_image]
  fin_cases i
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩⟩
    rw [randomSlicingIndexFun_apply]
    ext
    simp [stratifiedRank_apply, witnessConfig]
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨k, -, hk⟩
    rw [randomSlicingIndexFun_apply] at hk
    fin_cases k <;> simp [stratifiedRank_apply, witnessConfig] at hk
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩⟩
    rw [randomSlicingIndexFun_apply]
    ext
    simp [stratifiedRank_apply, witnessConfig]
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨k, -, hk⟩
    rw [randomSlicingIndexFun_apply] at hk
    fin_cases k <;> simp [stratifiedRank_apply, witnessConfig] at hk
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨k, -, hk⟩
    rw [randomSlicingIndexFun_apply] at hk
    fin_cases k <;> simp [stratifiedRank_apply, witnessConfig] at hk
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨2, by decide⟩, Finset.mem_univ _, ?_⟩⟩
    rw [randomSlicingIndexFun_apply]
    ext
    simp [stratifiedRank_apply, witnessConfig]

/-- On `witnessCloud`, the active anchor set under `witnessGrad` and horizontal slice `(1, 0)` is
the strict singleton `{5} ⊂ {0, 2, 5}`. -/
theorem activeAnchors_witnessCloud_eq :
    nwOptActiveAnchors witnessConfig witnessGrad witnessCloud (vec2 1 0) = {5} := by
  rw [nwOptActiveAnchors_def, subsample_witnessCloud_eq]
  ext i
  rw [Finset.mem_inter, mem_anchorIndexSet_iff, Finset.mem_singleton]
  simp only [witnessGrad]
  fin_cases i
  · simp
  · simp
  · simp
  · simp
  · simp
  · have hne : vec2 (-1) 0 ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at hcoord
    simp [hne]

/-- Exact evaluation of `activeAnchorField` on `witnessCloud` with active anchor `{5}`:
since `I = {5}` is a singleton, the normalized NW weight at anchor `5` is identically `1`. -/
theorem activeAnchorField_witnessCloud_eq (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    activeAnchorField witnessCloud (witnessGrad witnessCloud {0, 2, 5}) {5} σ z =
      vec2 (-1) 0 := by
  have h5 : ({5} : Finset (Fin 6)).Nonempty := ⟨5, Finset.mem_singleton_self 5⟩
  have : Nonempty ({5} : Finset (Fin 6)) := h5.to_subtype
  rw [activeAnchorField_of_nonempty _ _ h5]
  have hconst :
      (fun i : ({5} : Finset (Fin 6)) ↦ witnessGrad witnessCloud {0, 2, 5} i.1) =
        fun _ ↦ vec2 (-1) 0 := by
    ext ⟨i, hi⟩ k
    obtain rfl : i = 5 := Finset.mem_singleton.mp hi
    simp [witnessGrad]
  rw [hconst, nwField_const]

/-- Exact one-step update of `witnessCloud` and log-bandwidth parameter `θ₀ = 0` under
`witnessConfig` (`learnSigma = true`): every point advances by `(1 / 5, 0)` and `θ` updates to
`0` (so `σ = 1 / 10`). -/
theorem nwOptStep_witnessCloud_eq :
    nwOptStep witnessConfig witnessLoss witnessGrad (vec2 1 0) witnessCloud 0 =
      (fun j : Fin 6 ↦ witnessCloud j + vec2 (1 / 5) 0, 0) := by
  have hI : nwOptActiveAnchors witnessConfig witnessGrad witnessCloud (vec2 1 0) = {5} :=
    activeAnchors_witnessCloud_eq
  have hS : nwOptSubsample witnessConfig witnessCloud (vec2 1 0) = {0, 2, 5} :=
    subsample_witnessCloud_eq
  have hlook :
      lookaheadLoss witnessLoss witnessCloud {5} (witnessGrad witnessCloud {0, 2, 5})
        witnessConfig.baseBandwidth witnessConfig.stepSizeX =
      fun _ : ℝ ↦
        witnessLoss (fun j : Fin 6 ↦ witnessCloud j + vec2 (1 / 5) 0) := by
    ext θ
    rw [lookaheadLoss_apply]
    congr 1
    ext j k
    rw [lookaheadPointCloud_apply, activeAnchorField_witnessCloud_eq]
    fin_cases k <;> simp [witnessConfig]
  have hderiv :
      deriv (lookaheadLoss witnessLoss witnessCloud {5} (witnessGrad witnessCloud {0, 2, 5})
        witnessConfig.baseBandwidth witnessConfig.stepSizeX) 0 = 0 := by
    rw [hlook, deriv_const]
  have hnext :
      nwOptNextParam witnessConfig witnessLoss witnessGrad witnessCloud (vec2 1 0) 0 = 0 := by
    rw [nwOptNextParam_def, hI, hS, learnSigmaStep_apply, hderiv]
    simp [witnessConfig]
  rw [nwOptStep_def, nwOptField_def, hS, hI, hnext]
  congr 1
  ext j k
  rw [activeAnchorField_witnessCloud_eq]
  fin_cases k <;> simp [witnessConfig]

end ConcreteWitness

end Papers.arxiv_2605_10996

end
