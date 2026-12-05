module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and
   Its Inexact Version", arXiv:2608.01584, https://arxiv.org/abs/2608.01584v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.CompactRContinuity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity Modulus Calculus and Minkowskian Characterizations of R-Continuity

This module bridges Section 2 of `arXiv:2608.01584` (*Convergence and Stability
Analysis of a Generalized Proximal Point Algorithm and Its Inexact Version* by Ba Khiet Le,
Boris S. Mordukhovich, and Michel A. Théra) to the canonical `PaperLib` $R$-continuity and
compact $R$-continuity predicates in `PaperLib.Optimization.PairMonotonicity.CompactRContinuity`
(`MonotoneOperator.IsRContinuousAt`, `MonotoneOperator.IsGloballyRContinuousAt`,
`MonotoneOperator.IsRContinuousAtWith`, `MonotoneOperator.IsGloballyRContinuousAtWith`,
`MonotoneOperator.IsRLipschitzAt`, `MonotoneOperator.IsRHolderAt`,
`MonotoneOperator.IsCompactlyRContinuousAt`, `MonotoneOperator.IsCompactlyRLipschitzAt`,
`MonotoneOperator.IsCompactlyRHolderAt`), providing continuity-modulus calculus and Minkowskian
closed-ball neighborhood characterizations $A(x) \subseteq A(x_0) + \rho(\|x - x_0\|)\mathbb{B}$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_01584.IsContinuityModulus`,
  `Papers.arxiv_2608_01584.isContinuityModulus_def`,
  `Papers.arxiv_2608_01584.isContinuityModulus_iff`,
  `Papers.arxiv_2608_01584.IsContinuityModulus.monotoneOn`,
  `Papers.arxiv_2608_01584.IsContinuityModulus.map_zero`,
  `Papers.arxiv_2608_01584.IsContinuityModulus.tendsto_nhdsGT`,
  `Papers.arxiv_2608_01584.IsContinuityModulus.nonneg`,
  `Papers.arxiv_2608_01584.IsContinuityModulus.continuousWithinAt_zero`,
  `Papers.arxiv_2608_01584.isContinuityModulus_linear`,
  `Papers.arxiv_2608_01584.isContinuityModulus_holder`,
  `Papers.arxiv_2608_01584.isContinuityModulus_comp`,
  `Papers.arxiv_2608_01584.isContinuityModulus_add`,
  `Papers.arxiv_2608_01584.isContinuityModulus_smul`: continuity modulus functions on
  $[0, \infty)$ and closure under linear, Hölder, composition, sum, and nonnegative scaling
  operations.
- `Papers.arxiv_2608_01584.mem_add_smul_closedBall_iff`,
  `Papers.arxiv_2608_01584.infDist_le_of_mem_add_smul_closedBall`:
  Minkowskian closed-ball neighborhood and residual distance bounds.
- `Papers.arxiv_2608_01584.isContinuityModulus_of_isRContinuousAtWith`,
  `Papers.arxiv_2608_01584.isContinuityModulus_of_isGloballyRContinuousAtWith`,
  `Papers.arxiv_2608_01584.isRContinuousAtWith_iff_add_smul_closedBall`,
  `Papers.arxiv_2608_01584.isCompactlyRLipschitzAt_iff_add_smul_closedBall`:
  modulus extraction and Minkowskian closed-ball equivalences for the canonical
  `MonotoneOperator` $R$-continuity and compact $R$-Lipschitz predicates.

## Source correspondence

Anchored to `Inexact_GPPA.tex` (`arXiv:2608.01584`, Section 2
`\label{s2}`):
- Definition `\label{rdef}` (`L479–489`): `IsContinuityModulus`,
  `isContinuityModulus_of_isRContinuousAtWith`,
  `isContinuityModulus_of_isGloballyRContinuousAtWith`,
  `isRContinuousAtWith_iff_add_smul_closedBall` (connecting to canonical
  `MonotoneOperator.IsRContinuousAtWith`, `MonotoneOperator.IsRContinuousAt`,
  `MonotoneOperator.IsGloballyRContinuousAt`, `MonotoneOperator.IsGloballyRContinuousAtWith`,
  `MonotoneOperator.IsRLipschitzAt`, `MonotoneOperator.IsRHolderAt`).
- Definition `\label{crdef}` (`L491–504`): `isCompactlyRLipschitzAt_iff_add_smul_closedBall`
  (connecting to canonical `MonotoneOperator.IsCompactlyRContinuousAt`,
  `MonotoneOperator.IsCompactlyRLipschitzAt`, `MonotoneOperator.IsCompactlyRHolderAt`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_01584

open Filter Metric PaperLib Set Topology
open scoped Pointwise

/-! ### Continuity Modulus Functions -/

section ContinuityModulus

/-- A function `ρ : ℝ → ℝ` is a continuity modulus if it is monotone nondecreasing on `[0, ∞)`,
satisfies `ρ 0 = 0`, and converges to `0` as `r → 0⁺`. -/
def IsContinuityModulus (ρ : ℝ → ℝ) : Prop :=
  MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsContinuityModulus`. -/
lemma isContinuityModulus_def (ρ : ℝ → ℝ) :
    IsContinuityModulus ρ = (MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0)) := by
  rfl

/-- Characterization of `IsContinuityModulus`. -/
@[simp, grind =] lemma isContinuityModulus_iff {ρ : ℝ → ℝ} :
    IsContinuityModulus ρ ↔ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A continuity modulus is monotone on `[0, ∞)`. -/
lemma IsContinuityModulus.monotoneOn {ρ : ℝ → ℝ} (h : IsContinuityModulus ρ) :
    MonotoneOn ρ (Ici 0) :=
  h.1

/-- A continuity modulus vanishes at `0`. -/
lemma IsContinuityModulus.map_zero {ρ : ℝ → ℝ} (h : IsContinuityModulus ρ) : ρ 0 = 0 :=
  h.2.1

/-- A continuity modulus tends to `0` along `𝓝[>] 0`. -/
lemma IsContinuityModulus.tendsto_nhdsGT {ρ : ℝ → ℝ} (h : IsContinuityModulus ρ) :
    Tendsto ρ (𝓝[>] 0) (𝓝 0) :=
  h.2.2

/-- A continuity modulus is nonnegative on `[0, ∞)`. -/
theorem IsContinuityModulus.nonneg {ρ : ℝ → ℝ} (h : IsContinuityModulus ρ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ρ r := by
  rw [← h.map_zero]
  exact h.monotoneOn le_rfl hr hr

/-- A continuity modulus is right-continuous at `0` within `[0, ∞)`. -/
theorem IsContinuityModulus.continuousWithinAt_zero {ρ : ℝ → ℝ} (h : IsContinuityModulus ρ) :
    ContinuousWithinAt ρ (Ici 0) 0 := by
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  rw [ContinuousWithinAt, hIci, nhdsWithin_insert, tendsto_sup]
  refine ⟨tendsto_pure_nhds ρ 0, ?_⟩
  rw [h.map_zero]
  exact h.tendsto_nhdsGT

/-- Linear modulus `r ↦ L * r` is a continuity modulus for any `0 ≤ L`. -/
theorem isContinuityModulus_linear {L : ℝ} (hL : 0 ≤ L) :
    IsContinuityModulus (fun r ↦ L * r) := by
  refine ⟨fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left hab hL, mul_zero L, ?_⟩
  have hcont : Tendsto (fun r : ℝ ↦ L * r) (𝓝 0) (𝓝 (L * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto
  rw [mul_zero] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- Hölder modulus `r ↦ L * r ^ θ` is a continuity modulus for `0 ≤ L` and `0 < θ`. -/
theorem isContinuityModulus_holder {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ) :
    IsContinuityModulus (fun r ↦ L * r ^ θ) := by
  refine ⟨fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hθ.le) hL,
    by simp [Real.zero_rpow hθ.ne'], ?_⟩
  have hcont : Tendsto (fun r : ℝ ↦ L * r ^ θ) (𝓝 0) (𝓝 (L * (0 : ℝ) ^ θ)) :=
    (continuous_const.mul (Real.continuous_rpow_const hθ.le)).continuousAt.tendsto
  rw [Real.zero_rpow hθ.ne', mul_zero] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- Composition of two continuity moduli is a continuity modulus. -/
theorem isContinuityModulus_comp {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : IsContinuityModulus ρ₁)
    (h₂ : IsContinuityModulus ρ₂) : IsContinuityModulus (fun r ↦ ρ₁ (ρ₂ r)) := by
  refine ⟨fun a ha b hb hab ↦ h₁.monotoneOn (h₂.nonneg ha) (h₂.nonneg hb) (h₂.monotoneOn ha hb hab),
    by simp [h₁.map_zero, h₂.map_zero], ?_⟩
  have hwithin : Tendsto ρ₂ (𝓝[>] 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h₂.tendsto_nhdsGT
      (eventually_nhdsWithin_of_forall fun r hr ↦ h₂.nonneg (le_of_lt hr))
  have h0 : Tendsto ρ₁ (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa only [h₁.map_zero] using h₁.continuousWithinAt_zero.tendsto
  exact h0.comp hwithin

/-- Sum of two continuity moduli is a continuity modulus. -/
theorem isContinuityModulus_add {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : IsContinuityModulus ρ₁)
    (h₂ : IsContinuityModulus ρ₂) : IsContinuityModulus (fun r ↦ ρ₁ r + ρ₂ r) := by
  refine ⟨fun a ha b hb hab ↦ add_le_add (h₁.monotoneOn ha hb hab) (h₂.monotoneOn ha hb hab),
    by simp [h₁.map_zero, h₂.map_zero], ?_⟩
  simpa only [add_zero] using h₁.tendsto_nhdsGT.add h₂.tendsto_nhdsGT

/-- Nonnegative scalar multiple of a continuity modulus is a continuity modulus. -/
theorem isContinuityModulus_smul {c : ℝ} (hc : 0 ≤ c) {ρ : ℝ → ℝ} (hρ : IsContinuityModulus ρ) :
    IsContinuityModulus (fun r ↦ c * ρ r) := by
  refine ⟨fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (hρ.monotoneOn ha hb hab) hc,
    by simp [hρ.map_zero], ?_⟩
  simpa only [mul_zero] using tendsto_const_nhds.mul hρ.tendsto_nhdsGT

end ContinuityModulus

/-! ### Minkowskian Unit-Ball Neighborhoods and Bridges to Canonical R-Continuity -/

section BallNeighborhoods

variable {E F : Type*}

/-- Membership in `S + r • closedBall (0 : F) 1` for `0 ≤ r` holds iff some `a ∈ S` lies at
distance at most `r` from `y`. -/
theorem mem_add_smul_closedBall_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} {r : ℝ} (hr : 0 ≤ r) {y : F} :
    y ∈ S + r • closedBall (0 : F) 1 ↔ ∃ a ∈ S, dist y a ≤ r := by
  constructor
  · rintro ⟨a, ha, b, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [mem_closedBall_zero_iff] at hz
    change dist (a + r • z) a ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hz
  · rintro ⟨a, ha, hdist⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hya : y = a := dist_le_zero.mp hdist
      subst hya
      exact ⟨y, ha, 0, ⟨0, mem_closedBall_self zero_le_one, smul_zero 0⟩, add_zero y⟩
    · refine ⟨a, ha, y - a, ⟨r⁻¹ • (y - a), ?_, smul_inv_smul₀ hr_pos.ne' _⟩,
        add_sub_cancel a y⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        ← dist_eq_norm]
      exact (inv_mul_le_one₀ hr_pos).mpr hdist

/-- If `y ∈ S + r • closedBall (0 : F) 1` with `0 ≤ r`, then `Metric.infDist y S ≤ r`. -/
theorem infDist_le_of_mem_add_smul_closedBall [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} {r : ℝ} (hr : 0 ≤ r) {y : F} (hy : y ∈ S + r • closedBall (0 : F) 1) :
    Metric.infDist y S ≤ r := by
  obtain ⟨a, ha, hdist⟩ := (mem_add_smul_closedBall_iff hr).mp hy
  exact (Metric.infDist_le_dist_of_mem ha).trans hdist

/-- Extracts `IsContinuityModulus ρ` from `MonotoneOperator.IsRContinuousAtWith A x₀ σ ρ`. -/
theorem isContinuityModulus_of_isRContinuousAtWith
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {A : E → Set F} {x₀ : E} {σ : ℝ} {ρ : ℝ → ℝ}
    (h : MonotoneOperator.IsRContinuousAtWith A x₀ σ ρ) :
    IsContinuityModulus ρ :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Extracts `IsContinuityModulus ρ` from `MonotoneOperator.IsGloballyRContinuousAtWith A x₀ ρ`. -/
theorem isContinuityModulus_of_isGloballyRContinuousAtWith
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {A : E → Set F} {x₀ : E} {ρ : ℝ → ℝ}
    (h : MonotoneOperator.IsGloballyRContinuousAtWith A x₀ ρ) :
    IsContinuityModulus ρ :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Minkowskian closed-ball neighborhood characterization of
`MonotoneOperator.IsRContinuousAtWith`: `A(x) ⊆ A(x₀) + ρ(‖x - x₀‖) 𝔹` on `closedBall x₀ σ`. -/
theorem isRContinuousAtWith_iff_add_smul_closedBall
    [SeminormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → Set F} {x₀ : E} {σ : ℝ} {ρ : ℝ → ℝ} :
    MonotoneOperator.IsRContinuousAtWith A x₀ σ ρ ↔
      (A x₀).Nonempty ∧ 0 < σ ∧ IsContinuityModulus ρ ∧
        ∀ x ∈ Metric.closedBall x₀ σ,
          A x ⊆ A x₀ + (ρ ‖x - x₀‖) • closedBall (0 : F) 1 := by
  constructor
  · intro h
    have hρ : IsContinuityModulus ρ := isContinuityModulus_of_isRContinuousAtWith h
    refine ⟨h.1, h.2.1, hρ, fun x hx y hy ↦ ?_⟩
    obtain ⟨y₀, hy₀, hle⟩ := h.2.2.2.2.2 x hx y hy
    exact (mem_add_smul_closedBall_iff (hρ.nonneg (norm_nonneg _))).mpr
      ⟨y₀, hy₀, by simpa [dist_eq_norm] using hle⟩
  · rintro ⟨hdom, hσ, hρ, hsub⟩
    refine ⟨hdom, hσ, hρ.monotoneOn, hρ.map_zero, hρ.tendsto_nhdsGT, fun x hx y hy ↦ ?_⟩
    obtain ⟨y₀, hy₀, hdist⟩ :=
      (mem_add_smul_closedBall_iff (hρ.nonneg (norm_nonneg _))).mp (hsub x hx hy)
    exact ⟨y₀, hy₀, by simpa [dist_eq_norm] using hdist⟩

/-- Minkowskian closed-ball neighborhood characterization of
`MonotoneOperator.IsCompactlyRLipschitzAt`: for every compact `K`, there exists `σ > 0` such that
`A(x) ∩ K ⊆ A(x₀) + (L * ‖x - x₀‖) 𝔹` on `closedBall x₀ σ`. -/
theorem isCompactlyRLipschitzAt_iff_add_smul_closedBall
    [SeminormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → Set F} {x₀ : E} {L : ℝ} :
    MonotoneOperator.IsCompactlyRLipschitzAt A x₀ L ↔
      0 < L ∧ (A x₀).Nonempty ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ σ,
            A x ∩ K ⊆ A x₀ + (L * ‖x - x₀‖) • closedBall (0 : F) 1 := by
  constructor
  · rintro ⟨hL, hdom, hK⟩
    refine ⟨hL, hdom, fun K hKc ↦ ?_⟩
    obtain ⟨σ, hσ, hbound⟩ := hK K hKc
    refine ⟨σ, hσ, fun x hx y hy ↦ ?_⟩
    obtain ⟨y₀, hy₀, hle⟩ := hbound x hx y hy
    exact (mem_add_smul_closedBall_iff (mul_nonneg hL.le (norm_nonneg _))).mpr
      ⟨y₀, hy₀, by simpa [dist_eq_norm] using hle⟩
  · rintro ⟨hL, hdom, hK⟩
    refine ⟨hL, hdom, fun K hKc ↦ ?_⟩
    obtain ⟨σ, hσ, hsub⟩ := hK K hKc
    refine ⟨σ, hσ, fun x hx y hy ↦ ?_⟩
    obtain ⟨y₀, hy₀, hdist⟩ :=
      (mem_add_smul_closedBall_iff (mul_nonneg hL.le (norm_nonneg _))).mp (hsub x hx hy)
    exact ⟨y₀, hy₀, by simpa [dist_eq_norm] using hdist⟩

end BallNeighborhoods

end Papers.arxiv_2608_01584
