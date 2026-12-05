module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.NormedSpace.Opial
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Graph Regularity, $R$-Continuity, Inertial Recurrences, and Opial Convergence

This module formalizes the topological regularity predicates, scalar recurrence lemmas, and Opial's
weak convergence lemma from Section 2 of `arXiv:2601.12738v1`:

1. **Weak sequential cluster points, graph closedness, and $R$-continuity**: `IsWeakSeqClusterPt`,
   `HasStronglyWeaklyClosedGraph`, `HasClosedGraphAt`, and `IsRContinuousAt`, together with
   vanishing infimal distance to $G(0)$ along sequences approaching $0$.
2. **Affine squared-norm identity and scalar recurrences**: the affine norm-square identity on real
   inner product spaces, first-order nonnegative multiplicative-additive recurrence convergence and
   summability, positive-part variation convergence, and boundedness, summability, and convergence
   for the inertial second-order nonnegative scalar recurrence.
3. **Opial's weak convergence lemma**: uniqueness and existence of weak sequential limits in a
   nonempty subset $S \subseteq H$ of a real Hilbert space (reusing `NormedSpace.HasOpialShifted`
   from `PaperLib.Analysis.NormedSpace.Opial`).

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- Weak sequential cluster points, graph closedness, and $R$-continuity: `IsWeakSeqClusterPt`,
  `isWeakSeqClusterPt_def`, `isWeakSeqClusterPt_iff`, `HasStronglyWeaklyClosedGraph`,
  `hasStronglyWeaklyClosedGraph_def`, `hasStronglyWeaklyClosedGraph_iff`, `HasClosedGraphAt`,
  `hasClosedGraphAt_def`, `hasClosedGraphAt_iff`, `IsRContinuousAt`, `isRContinuousAt_def`,
  `isRContinuousAt_iff`, `IsRContinuousAt.tendsto_infDist_zero_of_mem`.
- Technical recurrence and Hilbert-space lemmas: `norm_smul_add_one_sub_smul_sq`,
  `exists_tendsto_of_le_mul_add_summable`, `summable_of_le_mul_add_summable_of_lt_one`,
  `exists_tendsto_of_nonneg_of_summable_posPart_sub`,
  `bddAbove_of_inertial_recurrence`, `isBounded_range_of_inertial_recurrence`,
  `summable_of_inertial_recurrence`,
  `isBounded_and_summable_and_exists_tendsto_of_inertial_recurrence`,
  `exists_tendsto_of_inertial_recurrence`,
  `opial_weak_convergence`, `opial_exists_weak_limit`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 2):
- Weak continuity, strongly-weakly closed graph, closed graph at a point, and $R$-continuity
  (lines 382–405): `IsWeakSeqContinuous` (from
  `PaperLib.Optimization.GameTheory.InverseVariationalInequality`), `IsWeakSeqClusterPt`,
  `HasStronglyWeaklyClosedGraph`, `HasClosedGraphAt`, `IsRContinuousAt`,
  `IsRContinuousAt.tendsto_infDist_zero_of_mem`.
- Affine norm-square identity (`\label{lem5-a}`, lines 412–419): `norm_smul_add_one_sub_smul_sq`.
- First-order nonnegative scalar recurrence (`\label{lem-sum}`, lines 423–445):
  `exists_tendsto_of_le_mul_add_summable`, `summable_of_le_mul_add_summable_of_lt_one`.
- Inertial second-order nonnegative scalar recurrence (`\label{lem-sum1}`,
  lines 446–500): `bddAbove_of_inertial_recurrence`, `isBounded_range_of_inertial_recurrence`,
  `summable_of_inertial_recurrence`,
  `isBounded_and_summable_and_exists_tendsto_of_inertial_recurrence`,
  `exists_tendsto_of_nonneg_of_summable_posPart_sub`, `exists_tendsto_of_inertial_recurrence`.
- Opial's weak convergence lemma (`\label{l:Opial}`, lines 505–515): `opial_weak_convergence`,
  `opial_exists_weak_limit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Pointwise

/-! ### Weak Sequential Cluster Points, Graph Closedness, and $R$-Continuity -/

section WeakAndContinuity

section WeakTopology

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]

/-- A point $x^* \in H$ is a *sequential weak cluster point* of a sequence $x : \mathbb{N} \to H$
if some strictly increasing subsequence $x \circ \varphi$ converges weakly to $x^*$. -/
def IsWeakSeqClusterPt (x : ℕ → H) (xStar : H) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xStar))

/-- Definitional unfolding of `IsWeakSeqClusterPt`. -/
theorem isWeakSeqClusterPt_def (x : ℕ → H) (xStar : H) :
    IsWeakSeqClusterPt x xStar =
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xStar))) :=
  rfl

@[simp, grind =]
theorem isWeakSeqClusterPt_iff {x : ℕ → H} {xStar : H} :
    IsWeakSeqClusterPt x xStar ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  Iff.rfl

/-- A set-valued operator $F : H \to \mathcal{P}(H)$ has a *strongly-weakly closed graph* (meaning
weakly closed in input and strongly closed in output: $x_n \rightharpoonup x_0$ and $y_n \to y_0$
with $y_n \in F(x_n)$ imply $y_0 \in F(x_0)$). -/
def HasStronglyWeaklyClosedGraph (F : H → Set H) : Prop :=
  ∀ (x y : ℕ → H) (x₀ y₀ : H), (∀ n, y n ∈ F (x n)) →
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
    Tendsto y atTop (𝓝 y₀) → y₀ ∈ F x₀

/-- Definitional unfolding of `HasStronglyWeaklyClosedGraph`. -/
theorem hasStronglyWeaklyClosedGraph_def (F : H → Set H) :
    HasStronglyWeaklyClosedGraph F =
      (∀ (x y : ℕ → H) (x₀ y₀ : H), (∀ n, y n ∈ F (x n)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
        Tendsto y atTop (𝓝 y₀) → y₀ ∈ F x₀) :=
  rfl

@[simp, grind =]
theorem hasStronglyWeaklyClosedGraph_iff {F : H → Set H} :
    HasStronglyWeaklyClosedGraph F ↔
      ∀ (x y : ℕ → H) (x₀ y₀ : H), (∀ n, y n ∈ F (x n)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
        Tendsto y atTop (𝓝 y₀) → y₀ ∈ F x₀ :=
  Iff.rfl

end WeakTopology

section ClosedGraphAt

variable {H : Type*} [TopologicalSpace H]

/-- A set-valued operator $F : H \to \mathcal{P}(H)$ has a *closed graph at $\bar{x}$* if for all
sequences $x_n \to \bar{x}$ and $y_n \to y_0$ with $y_n \in F(x_n)$, one has $y_0 \in F(\bar{x})$.
-/
def HasClosedGraphAt (F : H → Set H) (xBar : H) : Prop :=
  ∀ (x y : ℕ → H) (y₀ : H), (∀ n, y n ∈ F (x n)) →
    Tendsto x atTop (𝓝 xBar) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ F xBar

/-- Definitional unfolding of `HasClosedGraphAt`. -/
theorem hasClosedGraphAt_def (F : H → Set H) (xBar : H) :
    HasClosedGraphAt F xBar =
      (∀ (x y : ℕ → H) (y₀ : H), (∀ n, y n ∈ F (x n)) →
        Tendsto x atTop (𝓝 xBar) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ F xBar) :=
  rfl

@[simp, grind =]
theorem hasClosedGraphAt_iff {F : H → Set H} {xBar : H} :
    HasClosedGraphAt F xBar ↔
      ∀ (x y : ℕ → H) (y₀ : H), (∀ n, y n ∈ F (x n)) →
        Tendsto x atTop (𝓝 xBar) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ F xBar :=
  Iff.rfl

end ClosedGraphAt

section RContinuity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A set-valued operator $F : H \to \mathcal{P}(H)$ is *$R$-continuous at $\bar{x}$* if there
exist a radius $\sigma > 0$ and a nondecreasing modulus $\rho : \mathbb{R} \to \mathbb{R}$ on
$[0, +\infty)$ with $\rho(r) \ge 0$ for $r \ge 0$, $\rho(0) = 0$, and
$\lim_{r \to 0^+} \rho(r) = 0$ such that
$F(x) \subseteq F(\bar{x}) + \rho(\|x - \bar{x}\|) \mathbb{B}$ for all
$x \in \mathbb{B}(\bar{x}, \sigma)$. -/
def IsRContinuousAt (F : H → Set H) (xBar : H) : Prop :=
  ∃ σ > 0, ∃ ρ : ℝ → ℝ, (∀ r, 0 ≤ r → 0 ≤ ρ r) ∧ MonotoneOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧
    Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
    ∀ x ∈ Metric.closedBall xBar σ,
      F x ⊆ F xBar + ρ ‖x - xBar‖ • Metric.closedBall (0 : H) 1

/-- Definitional unfolding of `IsRContinuousAt`. -/
theorem isRContinuousAt_def (F : H → Set H) (xBar : H) :
    IsRContinuousAt F xBar =
      (∃ σ > 0, ∃ ρ : ℝ → ℝ, (∀ r, 0 ≤ r → 0 ≤ ρ r) ∧ MonotoneOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x ∈ Metric.closedBall xBar σ,
          F x ⊆ F xBar + ρ ‖x - xBar‖ • Metric.closedBall (0 : H) 1) :=
  rfl

@[grind =]
theorem isRContinuousAt_iff {F : H → Set H} {xBar : H} :
    IsRContinuousAt F xBar ↔
      ∃ σ > 0, ∃ ρ : ℝ → ℝ, (∀ r, 0 ≤ r → 0 ≤ ρ r) ∧ MonotoneOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x ∈ Metric.closedBall xBar σ,
          F x ⊆ F xBar + ρ ‖x - xBar‖ • Metric.closedBall (0 : H) 1 :=
  Iff.rfl

/-- If $G : H \to \mathcal{P}(H)$ is $R$-continuous at $0$ with $G(0)$ nonempty, $x_n \in G(u_n)$
eventually, and $u_n \to 0$, then $\mathrm{dist}(x_n, G(0)) \to 0$. -/
theorem IsRContinuousAt.tendsto_infDist_zero_of_mem {G : H → Set H}
    (hG : IsRContinuousAt G 0) (hG0 : (G 0).Nonempty) {u x : ℕ → H}
    (hx : ∀ᶠ n in atTop, x n ∈ G (u n)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist (x n) (G 0)) atTop (𝓝 0) := by
  obtain ⟨σ, hσ_pos, ρ, hρ_nn, _, hρ0, hρ_lim, hsub⟩ := hG
  have hρu_lim : Tendsto (fun n ↦ ρ ‖u n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_ρ : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (ρ r) 0 < ε :=
      Metric.tendsto_nhds.mp hρ_lim ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ρ
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_ρ
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually (gt_mem_nhds hδ_pos)]
      with n hn
    rcases eq_or_lt_of_le (norm_nonneg (u n)) with h0 | hpos
    · rw [← h0, hρ0, dist_self]
      exact hε
    · exact hδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hpos]) hpos
  have hu_ball : ∀ᶠ n in atTop, u n ∈ Metric.closedBall (0 : H) σ := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually (gt_mem_nhds hσ_pos)]
      with n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn.le
  have hdist_nn : ∀ n, 0 ≤ Metric.infDist (x n) (G 0) := fun n ↦
    (Metric.le_infDist hG0).mpr fun _ _ ↦ dist_nonneg
  have hdist_le : ∀ᶠ n in atTop, Metric.infDist (x n) (G 0) ≤ ρ ‖u n‖ := by
    filter_upwards [hx, hu_ball] with n hxn hun
    have hmem := hsub (u n) hun hxn
    rw [sub_zero] at hmem
    rcases Set.mem_add.mp hmem with ⟨z, hz, w, hw, hzw⟩
    rcases Set.mem_smul_set.mp hw with ⟨b, hb, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    calc Metric.infDist (x n) (G 0)
        ≤ dist (x n) z := Metric.infDist_le_dist_of_mem hz
      _ = ‖ρ ‖u n‖ • b‖ := by rw [← hzw, dist_eq_norm, add_sub_cancel_left]
      _ = |ρ ‖u n‖| * ‖b‖ := norm_smul _ _
      _ = ρ ‖u n‖ * ‖b‖ := by rw [abs_of_nonneg (hρ_nn ‖u n‖ (norm_nonneg _))]
      _ ≤ ρ ‖u n‖ * 1 := mul_le_mul_of_nonneg_left hb (hρ_nn ‖u n‖ (norm_nonneg _))
      _ = ρ ‖u n‖ := mul_one _
  exact squeeze_zero' (Eventually.of_forall hdist_nn) hdist_le hρu_lim

end RContinuity

end WeakAndContinuity

/-! ### Technical Scalar Recurrence and Hilbert-Space Convergence Lemmas -/

section TechnicalLemmas

section AffineNormIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Affine squared-norm identity on a real inner product space:
$\|\beta x + (1 - \beta) y\|^2 =
\beta \|x\|^2 + (1 - \beta) \|y\|^2 - \beta (1 - \beta) \|x - y\|^2$
for all $x, y \in H$ and $\beta \in \mathbb{R}$. -/
theorem norm_smul_add_one_sub_smul_sq (x y : H) (β : ℝ) :
    ‖β • x + (1 - β) • y‖ ^ 2 =
      β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

end AffineNormIdentity

section ScalarRecurrences

/-- If nonnegative sequences $b, w, \theta : \mathbb{N} \to \mathbb{R}$ satisfy
$\theta_k \le \bar{\theta} \le 1$, $b_{k+1} \le \theta_k b_k + w_k$, and
$\sum_{k=0}^\infty w_k < \infty$, then $(b_k)$ converges to a nonnegative real limit. -/
theorem exists_tendsto_of_le_mul_add_summable {b w θSeq : ℕ → ℝ} {θ : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hw : ∀ k, 0 ≤ w k) (hθ_nn : ∀ k, 0 ≤ θSeq k)
    (hθ_le : ∀ k, θSeq k ≤ θ) (hθ1 : θ ≤ 1)
    (hrec : ∀ k, b (k + 1) ≤ θSeq k * b k + w k) (hw_sum : Summable w) :
    ∃ l ≥ 0, Tendsto b atTop (𝓝 l) := by
  have hθ0 : 0 ≤ θ := (hθ_nn 0).trans (hθ_le 0)
  have hθk1 : ∀ k, θSeq k ≤ 1 := fun k ↦ (hθ_le k).trans hθ1
  have hquasi : ∀ k, b (k + 1) ≤ b k - (1 - θSeq k) * b k + w k := fun k ↦ by
    have := hrec k
    linarith [hθ0]
  exact (quasi_fejer_additive hb (fun k ↦ mul_nonneg (sub_nonneg.mpr (hθk1 k)) (hb k))
    hw hquasi hw_sum).2.2

/-- If nonnegative sequences $b, w, \theta : \mathbb{N} \to \mathbb{R}$ satisfy
$\theta_k \le \bar{\theta} < 1$, $b_{k+1} \le \theta_k b_k + w_k$, and
$\sum_{k=0}^\infty w_k < \infty$, then $\sum_{k=0}^\infty b_k < \infty$. -/
theorem summable_of_le_mul_add_summable_of_lt_one {b w θSeq : ℕ → ℝ} {θ : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hw : ∀ k, 0 ≤ w k) (hθ_nn : ∀ k, 0 ≤ θSeq k)
    (hθ_le : ∀ k, θSeq k ≤ θ) (hθ1 : θ < 1)
    (hrec : ∀ k, b (k + 1) ≤ θSeq k * b k + w k) (hw_sum : Summable w) :
    Summable b := by
  have hθ0 : 0 ≤ θ := (hθ_nn 0).trans (hθ_le 0)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine summable_of_sum_range_le hb (c := (b 0 + ∑' k, w k) / (1 - θ)) fun N ↦ ?_
  have hstep : ∀ k ∈ Finset.range N, (1 - θ) * b k ≤ (b k - b (k + 1)) + w k := fun k _ ↦ by
    have hmul : θSeq k * b k ≤ θ * b k := mul_le_mul_of_nonneg_right (hθ_le k) (hb k)
    linarith [hrec k, hθ0]
  have hsum : (1 - θ) * ∑ k ∈ Finset.range N, b k ≤ b 0 + ∑' k, w k := by
    calc (1 - θ) * ∑ k ∈ Finset.range N, b k
        = ∑ k ∈ Finset.range N, (1 - θ) * b k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N, ((b k - b (k + 1)) + w k) := Finset.sum_le_sum hstep
      _ = ∑ k ∈ Finset.range N, (b k - b (k + 1)) + ∑ k ∈ Finset.range N, w k :=
          Finset.sum_add_distrib
      _ = b 0 - b N + ∑ k ∈ Finset.range N, w k := by rw [Finset.sum_range_sub' b N]
      _ ≤ b 0 + ∑' k, w k := by
          linarith [hb N, hw_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hw k]
  rwa [le_div_iff₀ h1θ, mul_comm]

/-- Positive-part variation convergence: if $a : \mathbb{N} \to \mathbb{R}$ is nonnegative and
$\sum_{k=0}^\infty \max(a_{k+1} - a_k, 0) < \infty$, then $(a_k)$ converges to a nonnegative
real limit. -/
theorem exists_tendsto_of_nonneg_of_summable_posPart_sub {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hpos_sum : Summable (fun k ↦ max (a (k + 1) - a k) 0)) :
    ∃ l ≥ 0, Tendsto a atTop (𝓝 l) := by
  have hrec : ∀ k, a (k + 1) ≤ a k - 0 + max (a (k + 1) - a k) 0 := fun k ↦ by
    have hle : a (k + 1) - a k ≤ max (a (k + 1) - a k) 0 := le_max_left _ _
    linarith
  exact (quasi_fejer_additive ha (fun _ ↦ le_rfl) (fun _ ↦ le_max_right _ _) hrec hpos_sum).2.2

private lemma inertial_telescope_le {α : ℝ} {αSeq a Δ w : ℕ → ℝ}
    (hα_nn : 0 ≤ α) (ha : ∀ k, 0 ≤ a k) (hαSeq_nn : ∀ k, 0 ≤ αSeq k)
    (hαSeq_le : ∀ k, αSeq k ≤ α)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (αSeq k + 1) * a k - αSeq (k - 1) * a (k - 1) - Δ k + w k)
    (n : ℕ) :
    a (n + 1) + ∑ j ∈ Finset.range n, Δ (j + 1) ≤
      α * a n + a 1 + ∑ j ∈ Finset.range n, w (j + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
    linarith [mul_nonneg hα_nn (ha 0)]
  | succ m _ =>
    have htel : ∀ k : ℕ,
        a (k + 2) + ∑ j ∈ Finset.range (k + 1), Δ (j + 1) ≤
          αSeq (k + 1) * a (k + 1) - αSeq 0 * a 0 + a 1 +
            ∑ j ∈ Finset.range (k + 1), w (j + 1) := by
      intro k
      induction k with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        have h1 := hrec 1 le_rfl
        linarith
      | succ k ihk =>
        have hk2 : a (k + 3) ≤
            (αSeq (k + 2) + 1) * a (k + 2) - αSeq (k + 1) * a (k + 1) - Δ (k + 2) + w (k + 2) :=
          hrec (k + 2) (by omega)
        rw [Finset.sum_range_succ (fun j ↦ Δ (j + 1)) (k + 1),
          Finset.sum_range_succ (fun j ↦ w (j + 1)) (k + 1)]
        change a (k + 3) + (∑ j ∈ Finset.range (k + 1), Δ (j + 1) + Δ (k + 2)) ≤
          αSeq (k + 2) * a (k + 2) - αSeq 0 * a 0 + a 1 +
            (∑ j ∈ Finset.range (k + 1), w (j + 1) + w (k + 2))
        linarith
    have hm := htel m
    have hα_mul : αSeq (m + 1) * a (m + 1) ≤ α * a (m + 1) :=
      mul_le_mul_of_nonneg_right (hαSeq_le (m + 1)) (ha (m + 1))
    have hα0_nn : 0 ≤ αSeq 0 * a 0 := mul_nonneg (hαSeq_nn 0) (ha 0)
    linarith

private lemma tail_sum_shift_le_tsum {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, w (j + 1) ≤ ∑' k, w k := by
  have hshift : Summable (fun j ↦ w (j + 1)) := (summable_nat_add_iff 1).mpr hw_sum
  calc ∑ j ∈ Finset.range n, w (j + 1)
      ≤ ∑' j, w (j + 1) := hshift.sum_le_tsum _ fun j _ ↦ hw (j + 1)
    _ ≤ w 0 + ∑' j, w (j + 1) := le_add_of_nonneg_left (hw 0)
    _ = ∑' k, w k := hw_sum.tsum_eq_zero_add.symm

/-- Upper boundedness of $(a_k)$ for the inertial second-order scalar recurrence
$a_{k+1} \le (\alpha_k + 1) a_k - \alpha_{k-1} a_{k-1} - \Delta_k + w_k$ ($k \ge 1$) under
nondecreasing $\alpha_k \in [0, \alpha]$ with $\alpha < 1$ and $\sum_{k=0}^\infty w_k < \infty$. -/
theorem bddAbove_of_inertial_recurrence {α : ℝ} {αSeq a Δ w : ℕ → ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hαSeq_nn : ∀ k, 0 ≤ αSeq k) (ha : ∀ k, 0 ≤ a k)
    (hΔ : ∀ k, 0 ≤ Δ k) (hw : ∀ k, 0 ≤ w k)
    (hαSeq_mono : Monotone αSeq) (hαSeq_le : ∀ k, αSeq k ≤ α)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (αSeq k + 1) * a k - αSeq (k - 1) * a (k - 1) - Δ k + w k)
    (hw_sum : Summable w) :
    BddAbove (Set.range a) := by
  have hα0_le : αSeq 0 ≤ αSeq 1 := hαSeq_mono (Nat.zero_le 1)
  set K : ℝ := a 1 + ∑' k, w k
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  set M : ℝ := max (a 0) (K / (1 - α))
  have han : ∀ n, a n ≤ M := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ihn =>
      have htel := inertial_telescope_le hα_nn ha hαSeq_nn hαSeq_le hrec n
      have hΔ_sum_nn : 0 ≤ ∑ j ∈ Finset.range n, Δ (j + 1) :=
        Finset.sum_nonneg fun j _ ↦ hΔ (j + 1)
      have hw_le := tail_sum_shift_le_tsum hw hw_sum n
      have hstep : a (n + 1) ≤ α * a n + K := by linarith [hα0_le]
      have hKM : K ≤ (1 - α) * M := by
        have hdiv : K / (1 - α) ≤ M := le_max_right _ _
        rwa [div_le_iff₀ h1α, mul_comm] at hdiv
      calc a (n + 1) ≤ α * a n + K := hstep
        _ ≤ α * M + (1 - α) * M := add_le_add (mul_le_mul_of_nonneg_left ihn hα_nn) hKM
        _ = M := by ring
  exact ⟨M, by rintro _ ⟨n, rfl⟩; exact han n⟩

/-- Metric boundedness of `Set.range a` for the inertial second-order scalar recurrence. -/
theorem isBounded_range_of_inertial_recurrence {α : ℝ} {αSeq a Δ w : ℕ → ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hαSeq_nn : ∀ k, 0 ≤ αSeq k) (ha : ∀ k, 0 ≤ a k)
    (hΔ : ∀ k, 0 ≤ Δ k) (hw : ∀ k, 0 ≤ w k)
    (hαSeq_mono : Monotone αSeq) (hαSeq_le : ∀ k, αSeq k ≤ α)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (αSeq k + 1) * a k - αSeq (k - 1) * a (k - 1) - Δ k + w k)
    (hw_sum : Summable w) :
    Bornology.IsBounded (Set.range a) := by
  obtain ⟨M, hM⟩ := bddAbove_of_inertial_recurrence hα_nn hα_lt hαSeq_nn ha hΔ hw
    hαSeq_mono hαSeq_le hrec hw_sum
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Real.norm_of_nonneg (ha n)]
  exact hM (mem_range_self n)

/-- Summability of $(\Delta_k)$ for the inertial second-order scalar recurrence under
nondecreasing $\alpha_k \in [0, \alpha]$ with $\alpha < 1$ and $\sum_{k=0}^\infty w_k < \infty$. -/
theorem summable_of_inertial_recurrence {α : ℝ} {αSeq a Δ w : ℕ → ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hαSeq_nn : ∀ k, 0 ≤ αSeq k) (ha : ∀ k, 0 ≤ a k)
    (hΔ : ∀ k, 0 ≤ Δ k) (hw : ∀ k, 0 ≤ w k)
    (hαSeq_mono : Monotone αSeq) (hαSeq_le : ∀ k, αSeq k ≤ α)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (αSeq k + 1) * a k - αSeq (k - 1) * a (k - 1) - Δ k + w k)
    (hw_sum : Summable w) :
    Summable Δ := by
  obtain ⟨M, hM⟩ := bddAbove_of_inertial_recurrence hα_nn hα_lt hαSeq_nn ha hΔ hw
    hαSeq_mono hαSeq_le hrec hw_sum
  have hshift : Summable (fun j ↦ Δ (j + 1)) := by
    refine summable_of_sum_range_le (fun j ↦ hΔ (j + 1))
      (c := α * M + a 1 + ∑' k, w k) fun n ↦ ?_
    have htel := inertial_telescope_le hα_nn ha hαSeq_nn hαSeq_le hrec n
    have han : a n ≤ M := hM (mem_range_self n)
    have hw_le := tail_sum_shift_le_tsum hw hw_sum n
    linarith [ha (n + 1), mul_le_mul_of_nonneg_left han hα_nn]
  exact (summable_nat_add_iff 1).mp hshift

/-- Combined statement for the inertial second-order scalar recurrence
$a_{k+1} \le (\alpha_k + 1) a_k - \alpha_{k-1} a_{k-1} - \Delta_k + w_k$ ($k \ge 1$) under
nondecreasing $\alpha_k \in [0, \alpha]$ with $\alpha < 1$ and $\sum_{k=0}^\infty w_k < \infty$:
$(a_k)$ is bounded, $(\Delta_k)$ is summable, and $(a_k)$ converges to a nonnegative limit. -/
theorem isBounded_and_summable_and_exists_tendsto_of_inertial_recurrence
    {α : ℝ} {αSeq a Δ w : ℕ → ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hαSeq_nn : ∀ k, 0 ≤ αSeq k) (ha : ∀ k, 0 ≤ a k)
    (hΔ : ∀ k, 0 ≤ Δ k) (hw : ∀ k, 0 ≤ w k)
    (hαSeq_mono : Monotone αSeq) (hαSeq_le : ∀ k, αSeq k ≤ α)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (αSeq k + 1) * a k - αSeq (k - 1) * a (k - 1) - Δ k + w k)
    (hw_sum : Summable w) :
    Bornology.IsBounded (Set.range a) ∧ Summable Δ ∧ ∃ l ≥ 0, Tendsto a atTop (𝓝 l) := by
  obtain ⟨C, hC⟩ := bddAbove_of_inertial_recurrence hα_nn hα_lt hαSeq_nn ha hΔ hw
    hαSeq_mono hαSeq_le hrec hw_sum
  have hC_nn : 0 ≤ C := (ha 0).trans (hC (mem_range_self 0))
  let b : ℕ → ℝ := fun k ↦ max (a (k + 1) - a k) 0
  let v : ℕ → ℝ := fun k ↦ (αSeq (k + 1) - αSeq k) * C + w (k + 1)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ le_max_right _ _
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr (hαSeq_mono (Nat.le_succ k))) hC_nn) (hw (k + 1))
  have hdiff_sum : Summable (fun k ↦ αSeq (k + 1) - αSeq k) := by
    refine summable_of_sum_range_le (fun k ↦ sub_nonneg.mpr (hαSeq_mono (Nat.le_succ k)))
      (c := α) fun N ↦ ?_
    rw [Finset.sum_range_sub (f := αSeq)]
    linarith [hαSeq_nn 0, hαSeq_le N]
  have hv_sum : Summable v :=
    (hdiff_sum.mul_right C).add ((summable_nat_add_iff 1).mpr hw_sum)
  have hb_rec : ∀ k, b (k + 1) ≤ α * b k + v k := by
    intro k
    have hk := hrec (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hk
    have hak1 : a (k + 1) ≤ C := hC (mem_range_self (k + 1))
    have hdiff_le : (αSeq (k + 1) - αSeq k) * a (k + 1) ≤ (αSeq (k + 1) - αSeq k) * C :=
      mul_le_mul_of_nonneg_left hak1 (sub_nonneg.mpr (hαSeq_mono (Nat.le_succ k)))
    have hpos_le : αSeq k * (a (k + 1) - a k) ≤ α * b k := calc
      αSeq k * (a (k + 1) - a k) ≤ αSeq k * b k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hαSeq_nn k)
      _ ≤ α * b k := mul_le_mul_of_nonneg_right (hαSeq_le k) (hb_nn k)
    have hsub_le : a (k + 2) - a (k + 1) ≤ α * b k + v k := by
      dsimp only [v]
      linarith [hΔ (k + 1)]
    exact max_le hsub_le (add_nonneg (mul_nonneg hα_nn (hb_nn k)) (hv_nn k))
  have hb_sum : Summable b :=
    summable_of_le_mul_add_summable_of_lt_one (θSeq := fun _ ↦ α) hb_nn hv_nn
      (fun _ ↦ hα_nn) (fun _ ↦ le_rfl) hα_lt hb_rec hv_sum
  exact ⟨isBounded_range_of_inertial_recurrence hα_nn hα_lt hαSeq_nn ha hΔ hw
      hαSeq_mono hαSeq_le hrec hw_sum,
    summable_of_inertial_recurrence hα_nn hα_lt hαSeq_nn ha hΔ hw hαSeq_mono hαSeq_le hrec hw_sum,
    exists_tendsto_of_nonneg_of_summable_posPart_sub ha hb_sum⟩

/-- Convergence of $(a_k)$ to a nonnegative limit for the inertial second-order scalar recurrence
$a_{k+1} \le (\alpha_k + 1) a_k - \alpha_{k-1} a_{k-1} - \Delta_k + w_k$ ($k \ge 1$) under
nondecreasing $\alpha_k \in [0, \alpha]$ with $\alpha < 1$ and $\sum_{k=0}^\infty w_k < \infty$. -/
theorem exists_tendsto_of_inertial_recurrence {α : ℝ} {αSeq a Δ w : ℕ → ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hαSeq_nn : ∀ k, 0 ≤ αSeq k) (ha : ∀ k, 0 ≤ a k)
    (hΔ : ∀ k, 0 ≤ Δ k) (hw : ∀ k, 0 ≤ w k)
    (hαSeq_mono : Monotone αSeq) (hαSeq_le : ∀ k, αSeq k ≤ α)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (αSeq k + 1) * a k - αSeq (k - 1) * a (k - 1) - Δ k + w k)
    (hw_sum : Summable w) :
    ∃ l ≥ 0, Tendsto a atTop (𝓝 l) :=
  (isBounded_and_summable_and_exists_tendsto_of_inertial_recurrence hα_nn hα_lt hαSeq_nn ha hΔ hw
    hαSeq_mono hαSeq_le hrec hw_sum).2.2

end ScalarRecurrences

section OpialLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Opial's weak convergence lemma**: on a real Hilbert space $H$, if $S \subseteq H$ is
nonempty, $\lim_{n \to \infty} \|x_n - x^*\|$ exists for every $x^* \in S$, and every sequential
weak cluster point of $(x_n)$ belongs to $S$, then $(x_n)$ converges weakly to a unique point
$x_\infty \in S$. -/
theorem opial_weak_convergence [CompleteSpace H] {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ xStar ∈ S, ∃ l, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l))
    (hcluster : ∀ xStar : H, IsWeakSeqClusterPt x xStar → xStar ∈ S) :
    ∃! xInf : H, xInf ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xInf)) := by
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim s₀ hs₀
  have hbdd : Bornology.IsBounded (Set.range x) := by
    have hev : ∀ᶠ n in atTop, dist ‖x n - s₀‖ l₀ < 1 :=
      Metric.tendsto_nhds.mp hl₀ 1 zero_lt_one
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let B : ℝ := (∑ i ∈ Finset.range N, ‖x i‖) + (|l₀| + 1 + ‖s₀‖)
    refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rcases lt_or_ge n N with hnlt | hnge
    · have hmem : ‖x n‖ ≤ ∑ i ∈ Finset.range N, ‖x i‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hnlt)
      have htail : 0 ≤ |l₀| + 1 + ‖s₀‖ := by positivity
      dsimp only [B]
      linarith
    · have hd := hN n hnge
      rw [Real.dist_eq] at hd
      have h1 : ‖x n - s₀‖ - l₀ ≤ |‖x n - s₀‖ - l₀| := le_abs_self _
      have h2 : l₀ ≤ |l₀| := le_abs_self l₀
      have h3 : ‖x n‖ ≤ ‖x n - s₀‖ + ‖s₀‖ := by
        calc ‖x n‖ = ‖(x n - s₀) + s₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖x n - s₀‖ + ‖s₀‖ := norm_add_le _ _
      dsimp only [B]
      linarith
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {z₁ z₂ : H}, z₁ ∈ S → z₂ ∈ S →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := by
    intro φ ψ hφ hψ z₁ z₂ hz₁ hz₂ hlim₁ hlim₂
    by_contra hne
    obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
    have hlt₁ : l₁ < l₂ := by
      have hop := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hlim₁ (Ne.symm hne)
      have heq₁ : liminf (fun n ↦ ‖x (φ n) - z₁‖) atTop = l₁ :=
        (hl₁.comp hφ.tendsto_atTop).liminf_eq
      have heq₂ : liminf (fun n ↦ ‖x (φ n) - z₂‖) atTop = l₂ :=
        (hl₂.comp hφ.tendsto_atTop).liminf_eq
      rwa [heq₁, heq₂] at hop
    have hlt₂ : l₂ < l₁ := by
      have hop := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hlim₂ hne
      have heq₂ : liminf (fun n ↦ ‖x (ψ n) - z₂‖) atTop = l₂ :=
        (hl₂.comp hψ.tendsto_atTop).liminf_eq
      have heq₁ : liminf (fun n ↦ ‖x (ψ n) - z₁‖) atTop = l₁ :=
        (hl₁.comp hψ.tendsto_atTop).liminf_eq
      rwa [heq₂, heq₁] at hop
    exact lt_asymm hlt₁ hlt₂
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xInf, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxInf_mem : xInf ∈ S := hcluster xInf ⟨φ₀, hφ₀, hlim₀⟩
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xInf)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun _ ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster z ⟨fun k ↦ ν (σ (τ k)), hψ, hlim_z⟩
    have hz_eq : z = xInf := huniq_cl hψ hφ₀ hz_mem hxInf_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xInf, ⟨hxInf_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Existential form of Opial's weak convergence lemma on a real Hilbert space. -/
theorem opial_exists_weak_limit [CompleteSpace H] {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ xStar ∈ S, ∃ l, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l))
    (hcluster : ∀ xStar : H, IsWeakSeqClusterPt x xStar → xStar ∈ S) :
    ∃ xInf ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xInf)) := by
  obtain ⟨xInf, ⟨hxS, hx_lim⟩, -⟩ := opial_weak_convergence hS hlim hcluster
  exact ⟨xInf, hxS, hx_lim⟩

end OpialLemma

end TechnicalLemmas

end Papers.arxiv_2601_12738
