module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. J. Font, S. Macario, M. Sanchis, "A
   general framework for level continuous fuzzy-valued functions", arXiv:2603.26854 (v1),
   https://arxiv.org/abs/2603.26854, DOI: https://doi.org/10.22111/ijfs.2026.52126.9197.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.Monotone

/-!
# The Space of Left-Continuous–Continuous Functions

This module formalizes the one-sided joint and separate continuity notions on $[0, 1] \times K$,
the Young / Kruse–Deely joint one-sided continuity theorem under monotonicity in the first
coordinate, the space $\overline{C}([0, 1] \times K)$ of left-continuous–continuous functions,
boundedness over compact $K$, the Alexandroff one-point compactification counterexample showing
that monotonicity in the first coordinate cannot be dropped, completeness under uniform
convergence, and the closed convex subcones $\overline{C}_{nd}([0, 1] \times K)$ and
$\overline{C}_{ni}([0, 1] \times K)$.

## Main declarations

- `Papers.arxiv_2603_26854.IsJointlyLeftContContAt`,
  `Papers.arxiv_2603_26854.IsJointlyRightContContAt`,
  `Papers.arxiv_2603_26854.IsSeparatelyLeftContCont`,
  `Papers.arxiv_2603_26854.IsSeparatelyRightContCont`,
  `Papers.arxiv_2603_26854.MonotoneInFirst`: one-sided joint and separate continuity predicates
  and monotonicity in the first coordinate.
- `Papers.arxiv_2603_26854.jointlyLeftContContAt_of_separately`,
  `Papers.arxiv_2603_26854.jointlyRightContContAt_of_separately`: Young / Kruse–Deely joint
  one-sided continuity from separate one-sided continuity and monotonicity in the first
  coordinate.
- `Papers.arxiv_2603_26854.not_jointlyLeftContContAt_pointwise_counterexample`: counterexample
  demonstrating that separate continuity at a single level $\lambda_0$ does not imply joint
  left-continuous–continuity at $(\lambda_0, t_0)$.
- `Papers.arxiv_2603_26854.IsLeftContCont`, `Papers.arxiv_2603_26854.LeftContCont`,
  `Papers.arxiv_2603_26854.rightLimFirst`, `Papers.arxiv_2603_26854.tendsto_rightLimFirst`:
  the function space $\overline{C}([0, 1] \times K)$ and right-sided limits in the first
  coordinate.
- `Papers.arxiv_2603_26854.isBounded_range_of_isLeftContCont`,
  `Papers.arxiv_2603_26854.BoundedProductFun`, `Papers.arxiv_2603_26854.toBoundedProductFun`,
  `Papers.arxiv_2603_26854.leftContContSubspace`: boundedness of $\overline{C}([0, 1] \times K)$
  for compact $K$ and embedding into the supremum-norm Banach space $B([0, 1] \times K)$.
- `Papers.arxiv_2603_26854.alexandroffPeakSeq`,
  `Papers.arxiv_2603_26854.alexandroffUnboundedExample`: unbounded example on
  $[0, 1] \times \mathbb{N}^*$ satisfying the joint continuity conditions without monotonicity.
- `Papers.arxiv_2603_26854.isLeftContCont_of_tendstoUniformly`,
  `Papers.arxiv_2603_26854.isClosed_leftContContSubspace`,
  `Papers.arxiv_2603_26854.completeSpace_leftContContSubspace`: closedness and completeness of
  $\overline{C}([0, 1] \times K)$ under the supremum norm.
- `Papers.arxiv_2603_26854.exists_not_isLeftContCont_add`,
  `Papers.arxiv_2603_26854.leftContContNdSubspace`,
  `Papers.arxiv_2603_26854.leftContContNiSubspace`: failure of closure under addition and the
  two closed convex subcones $\overline{C}_{nd}$ and $\overline{C}_{ni}$.

## Source correspondence

All references are to `IJFS_postprint.tex` (`arXiv:2603.26854v1`):

- Section 4, Definition 4.1: `IsJointlyLeftContContAt`,
  `IsJointlyRightContContAt`, `IsSeparatelyLeftContCont`, `IsSeparatelyRightContCont`,
  `MonotoneInFirst`.
- Section 4, Theorem 4.2: `jointlyLeftContContAt_of_separately`,
  `jointlyRightContContAt_of_separately`, `not_jointlyLeftContContAt_pointwise_counterexample`.
- Section 4, Definition 4.3: `IsLeftContCont`, `LeftContCont`,
  `IsLeftContCont.continuous_second`, `rightLimFirst`, `tendsto_rightLimFirst`.
- Section 4, Theorem 4.4: `isBounded_range_of_isLeftContCont`,
  `BoundedProductFun`, `toBoundedProductFun`, `leftContContSubspace`.
- Section 4, Example 4.5: `alexandroffPeakSeq`, `alexandroffUnboundedExample`,
  `isJointlyLeftContContAt_alexandroffUnboundedExample`,
  `isJointlyRightContContAt_zero_alexandroffUnboundedExample`,
  `not_isBounded_range_alexandroffUnboundedExample`.
- Section 4, Proposition 4.6: `isLeftContCont_of_tendstoUniformly`,
  `isClosed_leftContContSubspace`, `completeSpace_leftContContSubspace`.
- Section 4, closing remarks on cones: `exists_not_isLeftContCont_add`,
  `leftContContNdSubspace`, `leftContContNiSubspace`.

## Formalization Notes

- Section 4, Definition 4.1 and Theorem 4.2: the prose statement of
  Theorem 4.2 refers to a function being "separately left continuous - continuous at
  $(\lambda_0, t_0)$" while its proof evaluates continuity of $f(\lambda_0 - \delta, \cdot)$ at
  $t_0$ for arbitrarily small $\delta > 0$, requiring the global separate condition of
  Definition 4.1 (`IsSeparatelyLeftContCont`); see
  `not_jointlyLeftContContAt_pointwise_counterexample`.
-/

public section

namespace Papers.arxiv_2603_26854

open scoped unitInterval
open Filter Topology

/-! ### Definition 4.1: One-sided joint and separate continuity -/

/-- A function `f : [0, 1] × K → ℝ` is jointly left-continuous–continuous at `(lam₀, t₀)` if
`f (α, s)` approaches `f (lam₀, t₀)` as `α ↑ lam₀` and `s → t₀`. -/
def IsJointlyLeftContContAt {K : Type*} [TopologicalSpace K] (f : I × K → ℝ)
    (lam₀ : I) (t₀ : K) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
    ∀ (α : I) (s : K), (lam₀ : ℝ) - δ < (α : ℝ) → (α : ℝ) < (lam₀ : ℝ) → s ∈ V →
      |f (α, s) - f (lam₀, t₀)| < ε

/-- Unfolding characterization of `IsJointlyLeftContContAt`. -/
@[simp]
theorem isJointlyLeftContContAt_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    {lam₀ : I} {t₀ : K} :
    IsJointlyLeftContContAt f lam₀ t₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
        ∀ (α : I) (s : K), (lam₀ : ℝ) - δ < (α : ℝ) → (α : ℝ) < (lam₀ : ℝ) → s ∈ V →
          |f (α, s) - f (lam₀, t₀)| < ε :=
  Iff.rfl

/-- A function `f : [0, 1] × K → ℝ` is jointly right-continuous–continuous at `(lam₀, t₀)` if
`f (α, s)` approaches `f (lam₀, t₀)` as `α ↓ lam₀` and `s → t₀`. -/
def IsJointlyRightContContAt {K : Type*} [TopologicalSpace K] (f : I × K → ℝ)
    (lam₀ : I) (t₀ : K) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
    ∀ (α : I) (s : K), (lam₀ : ℝ) < (α : ℝ) → (α : ℝ) < (lam₀ : ℝ) + δ → s ∈ V →
      |f (α, s) - f (lam₀, t₀)| < ε

/-- Unfolding characterization of `IsJointlyRightContContAt`. -/
@[simp]
theorem isJointlyRightContContAt_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    {lam₀ : I} {t₀ : K} :
    IsJointlyRightContContAt f lam₀ t₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
        ∀ (α : I) (s : K), (lam₀ : ℝ) < (α : ℝ) → (α : ℝ) < (lam₀ : ℝ) + δ → s ∈ V →
          |f (α, s) - f (lam₀, t₀)| < ε :=
  Iff.rfl

/-- A function `f : [0, 1] × K → ℝ` is separately left-continuous–continuous if each cross-section
`f (·, t)` is left-continuous on `(0, 1]` and each cross-section `f (lam, ·)` is continuous on
`K` for every `lam ∈ (0, 1]`. -/
def IsSeparatelyLeftContCont {K : Type*} [TopologicalSpace K] (f : I × K → ℝ) : Prop :=
  (∀ (t : K) (lam : I), (0 : ℝ) < (lam : ℝ) →
    ContinuousWithinAt (fun α : I ↦ f (α, t)) (Set.Iic lam) lam) ∧
  (∀ (lam : I), (0 : ℝ) < (lam : ℝ) → Continuous (fun s : K ↦ f (lam, s)))

/-- Unfolding characterization of `IsSeparatelyLeftContCont`. -/
@[simp]
theorem isSeparatelyLeftContCont_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ} :
    IsSeparatelyLeftContCont f ↔
      (∀ (t : K) (lam : I), (0 : ℝ) < (lam : ℝ) →
        ContinuousWithinAt (fun α : I ↦ f (α, t)) (Set.Iic lam) lam) ∧
      (∀ (lam : I), (0 : ℝ) < (lam : ℝ) → Continuous (fun s : K ↦ f (lam, s))) :=
  Iff.rfl

/-- A function `f : [0, 1] × K → ℝ` is separately right-continuous–continuous if each
cross-section `f (·, t)` is right-continuous on `[0, 1)` and each cross-section `f (lam, ·)` is
continuous on `K` for every `lam ∈ [0, 1)`. -/
def IsSeparatelyRightContCont {K : Type*} [TopologicalSpace K] (f : I × K → ℝ) : Prop :=
  (∀ (t : K) (lam : I), (lam : ℝ) < 1 →
    ContinuousWithinAt (fun α : I ↦ f (α, t)) (Set.Ici lam) lam) ∧
  (∀ (lam : I), (lam : ℝ) < 1 → Continuous (fun s : K ↦ f (lam, s)))

/-- Unfolding characterization of `IsSeparatelyRightContCont`. -/
@[simp]
theorem isSeparatelyRightContCont_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ} :
    IsSeparatelyRightContCont f ↔
      (∀ (t : K) (lam : I), (lam : ℝ) < 1 →
        ContinuousWithinAt (fun α : I ↦ f (α, t)) (Set.Ici lam) lam) ∧
      (∀ (lam : I), (lam : ℝ) < 1 → Continuous (fun s : K ↦ f (lam, s))) :=
  Iff.rfl

/-- A function `f : [0, 1] × K → ℝ` is monotone in the first coordinate if for every `t : K`,
the cross-section `f (·, t)` is either monotone nondecreasing or antitone nonincreasing. -/
def MonotoneInFirst {K : Type*} (f : I × K → ℝ) : Prop :=
  ∀ t : K, Monotone (fun α : I ↦ f (α, t)) ∨ Antitone (fun α : I ↦ f (α, t))

/-- Unfolding characterization of `MonotoneInFirst`. -/
@[simp]
theorem monotoneInFirst_iff {K : Type*} {f : I × K → ℝ} :
    MonotoneInFirst f ↔
      ∀ t : K, Monotone (fun α : I ↦ f (α, t)) ∨ Antitone (fun α : I ↦ f (α, t)) :=
  Iff.rfl

private theorem exists_open_nhds_abs_lt {K : Type*} [TopologicalSpace K] {g : K → ℝ}
    (hg : Continuous g) (t₀ : K) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧ ∀ s ∈ V, |g s - g t₀| < ε := by
  refine ⟨g ⁻¹' Metric.ball (g t₀) ε, hg.isOpen_preimage _ Metric.isOpen_ball,
    Metric.mem_ball_self hε, fun s hs ↦ ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq] using hs

/-! ### Theorem 4.2: Young / Kruse–Deely joint one-sided continuity -/

/-- Theorem 4.2 (left case): a separately left-continuous–continuous function that is monotone in
the first coordinate is jointly left-continuous–continuous at every `(lam₀, t₀) ∈ (0, 1] × K`. -/
theorem jointlyLeftContContAt_of_separately {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hsep : IsSeparatelyLeftContCont f) (hmono : MonotoneInFirst f) {lam₀ : I}
    (hlam₀ : (0 : ℝ) < (lam₀ : ℝ)) (t₀ : K) :
    IsJointlyLeftContContAt f lam₀ t₀ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hleft⟩ := Metric.continuousWithinAt_iff.mp (hsep.1 t₀ lam₀ hlam₀) (ε / 2)
    (half_pos hε)
  set δ : ℝ := min (δ₁ / 2) ((lam₀ : ℝ) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hlam₀)
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hδ_lt_lam₀ : δ < (lam₀ : ℝ) := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hlam₀)
  let lam₁ : I := ⟨(lam₀ : ℝ) - δ, ⟨by linarith, by linarith [lam₀.2.2]⟩⟩
  have hlam₁_pos : (0 : ℝ) < (lam₁ : ℝ) := by simp [lam₁]; linarith
  have hlam₁_le : lam₁ ≤ lam₀ := by
    change (lam₁ : ℝ) ≤ (lam₀ : ℝ)
    simp [lam₁]; linarith
  have hdist_lam₁ : dist lam₁ lam₀ < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have habs : |(lam₁ : ℝ) - (lam₀ : ℝ)| = δ := by
      simp [lam₁, abs_of_neg (by linarith : -δ < 0)]
    linarith
  have hf_lam₁ : |f (lam₁, t₀) - f (lam₀, t₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hleft hlam₁_le hdist_lam₁
  obtain ⟨V₁, hV₁_open, ht₀V₁, hV₁⟩ :=
    exists_open_nhds_abs_lt (hsep.2 lam₁ hlam₁_pos) t₀ (half_pos hε)
  obtain ⟨V₂, hV₂_open, ht₀V₂, hV₂⟩ :=
    exists_open_nhds_abs_lt (hsep.2 lam₀ hlam₀) t₀ (half_pos hε)
  refine ⟨δ, hδ_pos, V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨ht₀V₁, ht₀V₂⟩, ?_⟩
  intro α s hα_gt hα_lt hs
  have hlam₁_le_α : lam₁ ≤ α := by
    change (lam₁ : ℝ) ≤ (α : ℝ)
    simp [lam₁]; linarith
  have hα_le_lam₀ : α ≤ lam₀ := le_of_lt (Subtype.coe_lt_coe.mp hα_lt)
  rcases abs_lt.mp hf_lam₁ with ⟨h1a, h1b⟩
  rcases abs_lt.mp (hV₁ s hs.1) with ⟨h2a, h2b⟩
  rcases abs_lt.mp (hV₂ s hs.2) with ⟨h3a, h3b⟩
  rcases hmono s with hm | ha
  · have hlo : f (lam₁, s) ≤ f (α, s) := hm hlam₁_le_α
    have hhi : f (α, s) ≤ f (lam₀, s) := hm hα_le_lam₀
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hlo : f (lam₀, s) ≤ f (α, s) := ha hα_le_lam₀
    have hhi : f (α, s) ≤ f (lam₁, s) := ha hlam₁_le_α
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Theorem 4.2 (right case): a separately right-continuous–continuous function that is monotone in
the first coordinate is jointly right-continuous–continuous at every `(lam₀, t₀) ∈ [0, 1) × K`. -/
theorem jointlyRightContContAt_of_separately {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hsep : IsSeparatelyRightContCont f) (hmono : MonotoneInFirst f) {lam₀ : I}
    (hlam₀ : (lam₀ : ℝ) < 1) (t₀ : K) :
    IsJointlyRightContContAt f lam₀ t₀ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hright⟩ := Metric.continuousWithinAt_iff.mp (hsep.1 t₀ lam₀ hlam₀) (ε / 2)
    (half_pos hε)
  set δ : ℝ := min (δ₁ / 2) ((1 - (lam₀ : ℝ)) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hlam₀))
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hδ_lt_rem : δ < 1 - (lam₀ : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hlam₀))
  let lam₁ : I := ⟨(lam₀ : ℝ) + δ, ⟨by linarith [lam₀.2.1], by linarith⟩⟩
  have hlam₁_lt : (lam₁ : ℝ) < 1 := by simp [lam₁]; linarith
  have hlam₀_le : lam₀ ≤ lam₁ := by
    change (lam₀ : ℝ) ≤ (lam₁ : ℝ)
    simp [lam₁]; linarith
  have hdist_lam₁ : dist lam₁ lam₀ < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have habs : |(lam₁ : ℝ) - (lam₀ : ℝ)| = δ := by
      simp [lam₁, abs_of_pos hδ_pos]
    linarith
  have hf_lam₁ : |f (lam₁, t₀) - f (lam₀, t₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hright hlam₀_le hdist_lam₁
  obtain ⟨V₁, hV₁_open, ht₀V₁, hV₁⟩ :=
    exists_open_nhds_abs_lt (hsep.2 lam₁ hlam₁_lt) t₀ (half_pos hε)
  obtain ⟨V₂, hV₂_open, ht₀V₂, hV₂⟩ :=
    exists_open_nhds_abs_lt (hsep.2 lam₀ hlam₀) t₀ (half_pos hε)
  refine ⟨δ, hδ_pos, V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨ht₀V₁, ht₀V₂⟩, ?_⟩
  intro α s hα_gt hα_lt hs
  have hlam₀_le_α : lam₀ ≤ α := le_of_lt (Subtype.coe_lt_coe.mp hα_gt)
  have hα_le_lam₁ : α ≤ lam₁ := by
    change (α : ℝ) ≤ (lam₁ : ℝ)
    simp [lam₁]; linarith
  rcases abs_lt.mp hf_lam₁ with ⟨h1a, h1b⟩
  rcases abs_lt.mp (hV₁ s hs.1) with ⟨h2a, h2b⟩
  rcases abs_lt.mp (hV₂ s hs.2) with ⟨h3a, h3b⟩
  rcases hmono s with hm | ha
  · have hlo : f (lam₀, s) ≤ f (α, s) := hm hlam₀_le_α
    have hhi : f (α, s) ≤ f (lam₁, s) := hm hα_le_lam₁
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hlo : f (lam₁, s) ≤ f (α, s) := ha hα_le_lam₁
    have hhi : f (α, s) ≤ f (lam₀, s) := ha hlam₀_le_α
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Counterexample showing why `IsSeparatelyLeftContCont` requires continuity of `f (lam, ·)` for
all `lam ∈ (0, 1]` rather than only at `lam₀ = 1`. -/
theorem not_jointlyLeftContContAt_pointwise_counterexample :
    let f : I × ℝ → ℝ := fun p ↦ if p.2 = 0 then 0 else if p.1 = 1 then 0 else -1
    MonotoneInFirst f ∧
    Continuous (fun α : I ↦ f (α, 0)) ∧
    Continuous (fun s : ℝ ↦ f (1, s)) ∧
    ¬ IsJointlyLeftContContAt f 1 0 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · left
      intro α β _
      simp [f, ht]
    · left
      intro α β hαβ
      simp only [f, ht, ↓reduceIte]
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exfalso
        exact h2 (le_antisymm β.2.2 (h1 ▸ hαβ))
      · norm_num
      · exact le_rfl
  · have hconst : (fun α : I ↦ f (α, 0)) = fun _ ↦ 0 := by
      ext α
      simp [f]
    rw [hconst]
    exact continuous_const
  · have hconst : (fun s : ℝ ↦ f (1, s)) = fun _ ↦ 0 := by
      ext s
      simp [f]
    rw [hconst]
    exact continuous_const
  · intro hjoint
    obtain ⟨δ, hδ, V, hV_open, h0V, hbound⟩ := hjoint 1 zero_lt_one
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set s : ℝ := r / 2
    have hs_ne : s ≠ 0 := ne_of_gt (half_pos hr)
    have hsV : s ∈ V := hrV (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    set d : ℝ := min (δ / 2) (1 / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ) (by norm_num)
    have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hd_lt_one : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let α : I := ⟨1 - d, ⟨by linarith, by linarith⟩⟩
    have hα_lt_one : (α : ℝ) < (1 : I) := by simp [α]; linarith
    have hα_ne_one : α ≠ 1 := ne_of_lt (Subtype.coe_lt_coe.mp hα_lt_one)
    have hα_gt : ((1 : I) : ℝ) - δ < (α : ℝ) := by simp [α]; linarith
    have hval := hbound α s hα_gt hα_lt_one hsV
    simp [f, hs_ne, hα_ne_one] at hval

/-! ### Definition 4.3: The space `C̄([0, 1] × K)` and right limits -/

/-- A function `f : [0, 1] × K → ℝ` belongs to `C̄([0, 1] × K)` if it is jointly
left-continuous–continuous on `(0, 1] × K`, jointly right-continuous–continuous on `{0} × K`,
and monotone in the first coordinate. -/
def IsLeftContCont {K : Type*} [TopologicalSpace K] (f : I × K → ℝ) : Prop :=
  (∀ (lam : I) (t : K), (0 : ℝ) < (lam : ℝ) → IsJointlyLeftContContAt f lam t) ∧
  (∀ t : K, IsJointlyRightContContAt f 0 t) ∧
  MonotoneInFirst f

/-- Unfolding characterization of `IsLeftContCont`. -/
@[simp]
theorem isLeftContCont_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ} :
    IsLeftContCont f ↔
      (∀ (lam : I) (t : K), (0 : ℝ) < (lam : ℝ) → IsJointlyLeftContContAt f lam t) ∧
      (∀ t : K, IsJointlyRightContContAt f 0 t) ∧
      MonotoneInFirst f :=
  Iff.rfl

/-- Every jointly continuous function on `[0, 1] × K` that is monotone in the first coordinate
satisfies `IsLeftContCont`. -/
theorem IsLeftContCont.of_continuous {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hcont : Continuous f) (hmono : MonotoneInFirst f) :
    IsLeftContCont f := by
  refine ⟨?_, ?_, hmono⟩
  · intro lam₀ t₀ _ ε hε
    obtain ⟨U, V, hU_open, hV_open, hlam₀U, ht₀V, hUV⟩ :=
      isOpen_prod_iff.mp (hcont.isOpen_preimage _ Metric.isOpen_ball) lam₀ t₀
        (Metric.mem_ball_self hε)
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU_open lam₀ hlam₀U
    refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hsV ↦ ?_⟩
    have hαU : α ∈ U := hδU (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩)
    simpa [Metric.mem_ball, Real.dist_eq] using hUV ⟨hαU, hsV⟩
  · intro t₀ ε hε
    obtain ⟨U, V, hU_open, hV_open, h0U, ht₀V, hUV⟩ :=
      isOpen_prod_iff.mp (hcont.isOpen_preimage _ Metric.isOpen_ball) 0 t₀
        (Metric.mem_ball_self hε)
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hsV ↦ ?_⟩
    have hαU : α ∈ U := hδU (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩)
    simpa [Metric.mem_ball, Real.dist_eq] using hUV ⟨hαU, hsV⟩

/-- For any `f` satisfying `IsLeftContCont f` and every `lam : I`, the cross-section
`s ↦ f (lam, s)` is continuous on `K`. -/
theorem IsLeftContCont.continuous_second {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hf : IsLeftContCont f) (lam : I) :
    Continuous (fun s : K ↦ f (lam, s)) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases hlam : (0 : ℝ) < (lam : ℝ)
  · obtain ⟨δ, hδ, V, hV_open, ht₀V, hV⟩ := hf.1 lam t₀ hlam (ε / 2) (half_pos hε)
    refine eventually_nhds_iff.mpr ⟨V, fun s hsV ↦ ?_, hV_open, ht₀V⟩
    obtain ⟨δ', hδ', V', hV'_open, hsV', hV'⟩ := hf.1 lam s hlam (ε / 2) (half_pos hε)
    set d : ℝ := min (min (δ / 2) (δ' / 2)) ((lam : ℝ) / 2)
    have hd_pos : 0 < d := lt_min (lt_min (half_pos hδ) (half_pos hδ')) (half_pos hlam)
    have hd_lt_δ : d < δ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ)
    have hd_lt_δ' : d < δ' :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ')
    have hd_lt_lam : d < (lam : ℝ) := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hlam)
    let α : I := ⟨(lam : ℝ) - d, ⟨by linarith, by linarith [lam.2.2]⟩⟩
    have h1 := hV α s (by simp [α]; linarith) (by simp [α]; linarith) hsV
    have h2 := hV' α s (by simp [α]; linarith) (by simp [α]; linarith) hsV'
    rw [Real.dist_eq]
    calc |f (lam, s) - f (lam, t₀)|
        = |(f (α, s) - f (lam, t₀)) - (f (α, s) - f (lam, s))| := by ring_nf
      _ ≤ |f (α, s) - f (lam, t₀)| + |f (α, s) - f (lam, s)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · have hlam0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp hlam) lam.2.1)
    subst hlam0
    obtain ⟨δ, hδ, V, hV_open, ht₀V, hV⟩ := hf.2.1 t₀ (ε / 2) (half_pos hε)
    refine eventually_nhds_iff.mpr ⟨V, fun s hsV ↦ ?_, hV_open, ht₀V⟩
    obtain ⟨δ', hδ', V', hV'_open, hsV', hV'⟩ := hf.2.1 s (ε / 2) (half_pos hε)
    set d : ℝ := min (min (δ / 2) (δ' / 2)) (1 / 2)
    have hd_pos : 0 < d := lt_min (lt_min (half_pos hδ) (half_pos hδ')) (by norm_num)
    have hd_lt_δ : d < δ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ)
    have hd_lt_δ' : d < δ' :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ')
    have hd_lt_one : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let α : I := ⟨d, ⟨le_of_lt hd_pos, le_of_lt hd_lt_one⟩⟩
    have h1 := hV α s hd_pos (by simp [α]; linarith) hsV
    have h2 := hV' α s hd_pos (by simp [α]; linarith) hsV'
    rw [Real.dist_eq]
    calc |f (0, s) - f (0, t₀)|
        = |(f (α, s) - f (0, t₀)) - (f (α, s) - f (0, s))| := by ring_nf
      _ ≤ |f (α, s) - f (0, t₀)| + |f (α, s) - f (0, s)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- The space `C̄([0, 1] × K)` of left-continuous–continuous functions on `[0, 1] × K`. -/
@[expose] def LeftContCont (K : Type*) [TopologicalSpace K] : Type _ :=
  {f : I × K → ℝ // IsLeftContCont f}

namespace LeftContCont

/-- Coercion of an element of `LeftContCont K` to its underlying function `I × K → ℝ`. -/
instance instCoeFun {K : Type*} [TopologicalSpace K] :
    CoeFun (LeftContCont K) (fun _ ↦ I × K → ℝ) where
  coe f := f.1

/-- Construct an element of `LeftContCont K` from a function satisfying `IsLeftContCont`. -/
@[expose] def mk {K : Type*} [TopologicalSpace K] (f : I × K → ℝ) (hf : IsLeftContCont f) :
    LeftContCont K :=
  ⟨f, hf⟩

/-- Every element of `LeftContCont K` satisfies `IsLeftContCont`. -/
theorem isLeftContCont {K : Type*} [TopologicalSpace K] (f : LeftContCont K) :
    IsLeftContCont f :=
  f.2

/-- Evaluating `LeftContCont.mk` at a point returns the underlying function value. -/
@[simp]
theorem mk_apply {K : Type*} [TopologicalSpace K] (f : I × K → ℝ) (hf : IsLeftContCont f)
    (p : I × K) :
    mk f hf p = f p :=
  rfl

/-- Extensionality for `LeftContCont K`. -/
@[ext]
theorem ext {K : Type*} [TopologicalSpace K] {f g : LeftContCont K} (h : ∀ p, f p = g p) :
    f = g :=
  Subtype.ext (funext h)

end LeftContCont

/-- The right-sided limit `f(lam₀+, t₀)` of `f (·, t₀)` at `lam₀ ∈ [0, 1)`. -/
@[expose] noncomputable def rightLimFirst {K : Type*} (f : I × K → ℝ) (lam₀ : I) (t₀ : K) : ℝ :=
  limUnder (nhdsWithin lam₀ (Set.Ioi lam₀)) (fun α : I ↦ f (α, t₀))

/-- Definitional unfolding of `rightLimFirst`. -/
theorem rightLimFirst_def {K : Type*} (f : I × K → ℝ) (lam₀ : I) (t₀ : K) :
    rightLimFirst f lam₀ t₀ =
      limUnder (nhdsWithin lam₀ (Set.Ioi lam₀)) (fun α : I ↦ f (α, t₀)) :=
  rfl

/-- Existence of the right-sided limit: if `f` is monotone in the first coordinate and
`lam₀ < 1`, then `f (·, t₀)` converges to `rightLimFirst f lam₀ t₀` along `𝓝[>] lam₀`. -/
theorem tendsto_rightLimFirst {K : Type*} {f : I × K → ℝ} (hmono : MonotoneInFirst f)
    {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) (t₀ : K) :
    Tendsto (fun α : I ↦ f (α, t₀)) (nhdsWithin lam₀ (Set.Ioi lam₀))
      (nhds (rightLimFirst f lam₀ t₀)) := by
  have hne : (nhdsWithin lam₀ (Set.Ioi lam₀)).NeBot := by
    refine nhdsWithin_neBot.mpr fun U hU ↦ ?_
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    set d : ℝ := min (r / 2) ((1 - (lam₀ : ℝ)) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hr) (half_pos (sub_pos.mpr hlam₀))
    have hd_lt_r : d < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hd_lt_rem : d < 1 - (lam₀ : ℝ) :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hlam₀))
    let α : I := ⟨(lam₀ : ℝ) + d, ⟨by linarith [lam₀.2.1], by linarith⟩⟩
    refine ⟨α, hrU ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have habs : |(α : ℝ) - (lam₀ : ℝ)| = d := by simp [α, abs_of_pos hd_pos]
      linarith
    · change (lam₀ : ℝ) < (α : ℝ)
      simp [α]; linarith
  have hex : ∃ l : ℝ,
      Tendsto (fun α : I ↦ f (α, t₀)) (nhdsWithin lam₀ (Set.Ioi lam₀)) (nhds l) := by
    rcases hmono t₀ with hm | ha
    · exact ⟨_, hm.tendsto_nhdsGT lam₀⟩
    · exact ⟨_, ha.tendsto_nhdsGT lam₀⟩
  obtain ⟨l, hl⟩ := hex
  have hlim : rightLimFirst f lam₀ t₀ = l := hl.limUnder_eq
  rwa [hlim]

/-! ### Theorem 4.4: Boundedness on compact `K` and embedding into `lp _ ⊤` -/

private theorem exists_open_nhds_bound_of_isLeftContCont {K : Type*} [TopologicalSpace K]
    {f : I × K → ℝ} (hf : IsLeftContCont f) (p : I × K) :
    ∃ (U : Set (I × K)) (ρ : ℝ), IsOpen U ∧ p ∈ U ∧ 0 ≤ ρ ∧ ∀ q ∈ U, |f q| ≤ ρ := by
  rcases p with ⟨lam₀, t₀⟩
  by_cases h0 : (lam₀ : ℝ) = 0
  · have hlam₀ : lam₀ = 0 := Subtype.ext h0
    subst hlam₀
    obtain ⟨δ, hδ, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.2.1 t₀ 1 zero_lt_one
    obtain ⟨V₀, hV₀_open, ht₀V₀, hV₀⟩ :=
      exists_open_nhds_abs_lt (hf.continuous_second 0) t₀ zero_lt_one
    refine ⟨{α : I | (α : ℝ) < δ} ×ˢ (V₁ ∩ V₀), 1 + |f (0, t₀)|, ?_, ?_, ?_, ?_⟩
    · exact (isOpen_lt continuous_subtype_val continuous_const).prod (hV₁_open.inter hV₀_open)
    · exact ⟨hδ, ht₀V₁, ht₀V₀⟩
    · positivity
    · rintro ⟨β, s⟩ ⟨hβ_lt, hs₁, hs₀⟩
      change (β : ℝ) < δ at hβ_lt
      by_cases hβ0 : (β : ℝ) = 0
      · have hβ_eq : β = 0 := Subtype.ext hβ0
        subst hβ_eq
        have hs' := hV₀ s hs₀
        calc |f (0, s)| = |(f (0, s) - f (0, t₀)) + f (0, t₀)| := by ring_nf
          _ ≤ |f (0, s) - f (0, t₀)| + |f (0, t₀)| := abs_add_le _ _
          _ ≤ 1 + |f (0, t₀)| := by linarith
      · have hβ_pos : (0 : ℝ) < (β : ℝ) := lt_of_le_of_ne β.2.1 (Ne.symm hβ0)
        have hβ' := hV₁ β s hβ_pos (by linarith) hs₁
        calc |f (β, s)| = |(f (β, s) - f (0, t₀)) + f (0, t₀)| := by ring_nf
          _ ≤ |f (β, s) - f (0, t₀)| + |f (0, t₀)| := abs_add_le _ _
          _ ≤ 1 + |f (0, t₀)| := by linarith
  · by_cases h1 : (lam₀ : ℝ) = 1
    · have hlam₀ : lam₀ = 1 := Subtype.ext h1
      subst hlam₀
      obtain ⟨δ, hδ, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.1 1 t₀ zero_lt_one 1 zero_lt_one
      obtain ⟨V₀, hV₀_open, ht₀V₀, hV₀⟩ :=
        exists_open_nhds_abs_lt (hf.continuous_second 1) t₀ zero_lt_one
      refine ⟨{α : I | 1 - δ < (α : ℝ)} ×ˢ (V₁ ∩ V₀), 1 + |f (1, t₀)|, ?_, ?_, ?_, ?_⟩
      · exact (isOpen_lt continuous_const continuous_subtype_val).prod (hV₁_open.inter hV₀_open)
      · refine ⟨?_, ht₀V₁, ht₀V₀⟩
        change (1 : ℝ) - δ < 1
        linarith
      · positivity
      · rintro ⟨β, s⟩ ⟨hβ_gt, hs₁, hs₀⟩
        change 1 - δ < (β : ℝ) at hβ_gt
        by_cases hβ1 : (β : ℝ) = 1
        · have hβ_eq : β = 1 := Subtype.ext hβ1
          subst hβ_eq
          have hs' := hV₀ s hs₀
          calc |f (1, s)| = |(f (1, s) - f (1, t₀)) + f (1, t₀)| := by ring_nf
            _ ≤ |f (1, s) - f (1, t₀)| + |f (1, t₀)| := abs_add_le _ _
            _ ≤ 1 + |f (1, t₀)| := by linarith
        · have hβ_lt : (β : ℝ) < 1 := lt_of_le_of_ne β.2.2 hβ1
          have hβ' := hV₁ β s (by linarith) hβ_lt hs₁
          calc |f (β, s)| = |(f (β, s) - f (1, t₀)) + f (1, t₀)| := by ring_nf
            _ ≤ |f (β, s) - f (1, t₀)| + |f (1, t₀)| := abs_add_le _ _
            _ ≤ 1 + |f (1, t₀)| := by linarith
    · have hpos : (0 : ℝ) < (lam₀ : ℝ) := lt_of_le_of_ne lam₀.2.1 (Ne.symm h0)
      have hlt1 : (lam₀ : ℝ) < 1 := lt_of_le_of_ne lam₀.2.2 h1
      obtain ⟨δ_left, hδ_left, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.1 lam₀ t₀ hpos 1 zero_lt_one
      obtain ⟨V₀, hV₀_open, ht₀V₀, hV₀⟩ :=
        exists_open_nhds_abs_lt (hf.continuous_second lam₀) t₀ zero_lt_one
      obtain ⟨δ₁, hδ₁, hrl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_rightLimFirst hf.2.2 hlt1 t₀) 1 zero_lt_one
      set δ_right : ℝ := min (δ₁ / 2) ((1 - (lam₀ : ℝ)) / 2)
      have hδ_right_pos : 0 < δ_right := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hlt1))
      have hδ_right_lt_δ₁ : δ_right < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
      have hδ_right_lt_rem : δ_right < 1 - (lam₀ : ℝ) :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hlt1))
      let lam_right : I := ⟨(lam₀ : ℝ) + δ_right, ⟨by linarith, by linarith⟩⟩
      have hlam_right_gt : lam₀ < lam_right := by
        change (lam₀ : ℝ) < (lam_right : ℝ)
        simp [lam_right]; linarith
      have hrl_lam_right : |f (lam_right, t₀) - rightLimFirst f lam₀ t₀| < 1 := by
        have hdist : dist lam_right lam₀ < δ₁ := by
          rw [Subtype.dist_eq, Real.dist_eq]
          have habs : |(lam_right : ℝ) - (lam₀ : ℝ)| = δ_right := by
            simp [lam_right, abs_of_pos hδ_right_pos]
          linarith
        simpa [Real.dist_eq] using hrl hlam_right_gt hdist
      obtain ⟨V₂, hV₂_open, ht₀V₂, hV₂⟩ :=
        exists_open_nhds_abs_lt (hf.continuous_second lam_right) t₀ zero_lt_one
      set W : Set K := V₁ ∩ V₀ ∩ V₂
      set ρ : ℝ := max (1 + |f (lam₀, t₀)|) (2 + |rightLimFirst f lam₀ t₀|)
      refine ⟨{α : I | (lam₀ : ℝ) - δ_left < (α : ℝ) ∧ (α : ℝ) < (lam₀ : ℝ) + δ_right} ×ˢ W,
        ρ, ?_, ?_, ?_, ?_⟩
      · exact ((isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)).prod
          ((hV₁_open.inter hV₀_open).inter hV₂_open)
      · exact ⟨⟨by linarith, by linarith⟩, ⟨⟨ht₀V₁, ht₀V₀⟩, ht₀V₂⟩⟩
      · exact le_trans (by positivity) (le_max_left _ _)
      · rintro ⟨β, s⟩ ⟨⟨hβ_gt, hβ_lt⟩, ⟨hs₁, hs₀⟩, hs₂⟩
        rcases lt_trichotomy (β : ℝ) (lam₀ : ℝ) with hlt | heq | hgt
        · have hβ' := hV₁ β s hβ_gt hlt hs₁
          have hle : |f (β, s)| ≤ 1 + |f (lam₀, t₀)| := by
            calc |f (β, s)| = |(f (β, s) - f (lam₀, t₀)) + f (lam₀, t₀)| := by ring_nf
              _ ≤ |f (β, s) - f (lam₀, t₀)| + |f (lam₀, t₀)| := abs_add_le _ _
              _ ≤ 1 + |f (lam₀, t₀)| := by linarith
          exact le_trans hle (le_max_left _ _)
        · have hβ_eq : β = lam₀ := Subtype.ext heq
          subst β
          have hs' := hV₀ s hs₀
          have hle : |f (lam₀, s)| ≤ 1 + |f (lam₀, t₀)| := by
            calc |f (lam₀, s)| = |(f (lam₀, s) - f (lam₀, t₀)) + f (lam₀, t₀)| := by ring_nf
              _ ≤ |f (lam₀, s) - f (lam₀, t₀)| + |f (lam₀, t₀)| := abs_add_le _ _
              _ ≤ 1 + |f (lam₀, t₀)| := by linarith
          exact le_trans hle (le_max_left _ _)
        · have hlam₀_le_β : lam₀ ≤ β := le_of_lt (Subtype.coe_lt_coe.mp hgt)
          have hβ_le_lam_right : β ≤ lam_right := by
            change (β : ℝ) ≤ (lam_right : ℝ)
            simp [lam_right]; linarith
          rcases abs_lt.mp (hV₀ s hs₀) with ⟨ha0, hb0⟩
          rcases abs_lt.mp (hV₂ s hs₂) with ⟨ha2, hb2⟩
          rcases abs_lt.mp hrl_lam_right with ⟨har, hbr⟩
          rcases abs_le.mp (le_rfl : |f (lam₀, t₀)| ≤ |f (lam₀, t₀)|) with ⟨habs0_lo, habs0_hi⟩
          rcases abs_le.mp (le_rfl : |rightLimFirst f lam₀ t₀| ≤ |rightLimFirst f lam₀ t₀|) with
            ⟨habsr_lo, habsr_hi⟩
          have h1_le_ρ : 1 + |f (lam₀, t₀)| ≤ ρ := le_max_left _ _
          have h2_le_ρ : 2 + |rightLimFirst f lam₀ t₀| ≤ ρ := le_max_right _ _
          rw [abs_le]
          rcases hf.2.2 s with hm | ha
          · have hlo : f (lam₀, s) ≤ f (β, s) := hm hlam₀_le_β
            have hhi : f (β, s) ≤ f (lam_right, s) := hm hβ_le_lam_right
            exact ⟨by linarith, by linarith⟩
          · have hlo : f (lam_right, s) ≤ f (β, s) := ha hβ_le_lam_right
            have hhi : f (β, s) ≤ f (lam₀, s) := ha hlam₀_le_β
            exact ⟨by linarith, by linarith⟩

/-- Theorem 4.4 (explicit bound): if `K` is compact and `f` satisfies `IsLeftContCont f`,
then `f` is uniformly bounded on `[0, 1] × K`. -/
theorem exists_bound_of_isLeftContCont {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : I × K → ℝ} (hf : IsLeftContCont f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : I × K, |f p| ≤ C := by
  choose U ρ hU_open hpU hρ_nonneg hU_bound using exists_open_nhds_bound_of_isLeftContCont hf
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun p _ ↦ (hU_open p).mem_nhds (hpU p))
  refine ⟨∑ p ∈ t, ρ p, Finset.sum_nonneg (fun p _ ↦ hρ_nonneg p), fun q ↦ ?_⟩
  obtain ⟨p, hp_mem, hqU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
  exact le_trans (hU_bound p q hqU) (Finset.single_le_sum (fun r _ ↦ hρ_nonneg r) hp_mem)

/-- Theorem 4.4: if `K` is compact and `f` satisfies `IsLeftContCont f`, then `Set.range f` is
bounded. -/
theorem isBounded_range_of_isLeftContCont {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : I × K → ℝ} (hf : IsLeftContCont f) :
    Bornology.IsBounded (Set.range f) := by
  obtain ⟨C, _, hC⟩ := exists_bound_of_isLeftContCont hf
  exact isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr fun p ↦ by
    simpa [Real.norm_eq_abs] using hC p⟩

/-- The Banach space `B([0, 1] × K)` of bounded real-valued functions on `[0, 1] × K` equipped
with the supremum norm `lp (fun _ : I × K ↦ ℝ) ⊤`. -/
abbrev BoundedProductFun (K : Type*) : Type _ :=
  lp (fun _ : I × K ↦ ℝ) ⊤

/-- Embed an element of `LeftContCont K` (for compact `K`) into `BoundedProductFun K`. -/
@[expose] noncomputable def toBoundedProductFun {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : LeftContCont K) : BoundedProductFun K :=
  ⟨fun p ↦ f p, memℓp_infty (by
    obtain ⟨C, _, hC⟩ := exists_bound_of_isLeftContCont f.isLeftContCont
    exact ⟨C, Set.forall_mem_range.mpr fun p ↦ by simpa [Real.norm_eq_abs] using hC p⟩)⟩

/-- Pointwise evaluation of `toBoundedProductFun f`. -/
@[simp]
theorem toBoundedProductFun_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : LeftContCont K) (p : I × K) :
    toBoundedProductFun f p = f p :=
  rfl

/-- The subset of `BoundedProductFun K` consisting of functions satisfying `IsLeftContCont`. -/
def leftContContSubspace (K : Type*) [TopologicalSpace K] : Set (BoundedProductFun K) :=
  {g | IsLeftContCont (fun p ↦ g p)}

/-- Membership characterization for `leftContContSubspace K`. -/
@[simp]
theorem mem_leftContContSubspace_iff {K : Type*} [TopologicalSpace K] {g : BoundedProductFun K} :
    g ∈ leftContContSubspace K ↔ IsLeftContCont (fun p ↦ g p) :=
  Iff.rfl

/-! ### Example 4.5: Alexandroff one-point compactification counterexample -/

/-- The sequence `f_{n+1} : [0, 1] → ℝ` (`n : ℕ`) of tent functions peaking at
`1 / 2 + 1 / (2(n+1))` used in Example 4.5 to show that monotonicity in the first coordinate
cannot be omitted in Theorem 4.4. -/
@[expose] noncomputable def alexandroffPeakSeq (n : ℕ) (lam : I) : ℝ :=
  if (lam : ℝ) ≤ 1 / 2 then 0
  else if (lam : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 1) then
    -((n : ℝ) + 1) ^ 2 * (lam : ℝ) + (((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1)) / 2
  else 0

/-- Definitional unfolding of `alexandroffPeakSeq`. -/
theorem alexandroffPeakSeq_def (n : ℕ) (lam : I) :
    alexandroffPeakSeq n lam =
      if (lam : ℝ) ≤ 1 / 2 then 0
      else if (lam : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 1) then
        -((n : ℝ) + 1) ^ 2 * (lam : ℝ) + (((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1)) / 2
      else 0 :=
  rfl

/-- On `(-∞, 1 / 2]`, `alexandroffPeakSeq n` vanishes identically. -/
theorem alexandroffPeakSeq_of_le_half (n : ℕ) {lam : I} (h : (lam : ℝ) ≤ 1 / 2) :
    alexandroffPeakSeq n lam = 0 := by
  rw [alexandroffPeakSeq_def, ite_eq_left h]

/-- On `(1 / 2, 1 / 2 + 1 / (n + 1)]`, `alexandroffPeakSeq n` agrees with the affine tent leg. -/
theorem alexandroffPeakSeq_of_mem_Ioc (n : ℕ) {lam : I} (h1 : 1 / 2 < (lam : ℝ))
    (h2 : (lam : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 1)) :
    alexandroffPeakSeq n lam =
      -((n : ℝ) + 1) ^ 2 * (lam : ℝ) + (((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1)) / 2 := by
  rw [alexandroffPeakSeq_def, ite_eq_right (not_le.mpr h1), ite_eq_left h2]

/-- Beyond `1 / 2 + 1 / (n + 1)`, `alexandroffPeakSeq n` vanishes identically. -/
theorem alexandroffPeakSeq_of_gt (n : ℕ) {lam : I}
    (h : 1 / 2 + 1 / ((n : ℝ) + 1) < (lam : ℝ)) :
    alexandroffPeakSeq n lam = 0 := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ¬ ((lam : ℝ) ≤ 1 / 2) := not_le.mpr (by linarith [one_div_pos.mpr hm])
  have h2 : ¬ ((lam : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 1)) := not_le.mpr h
  rw [alexandroffPeakSeq_def, ite_eq_right h1, ite_eq_right h2]

/-- The function `f : [0, 1] × OnePoint ℕ → ℝ` from Example 4.5, given by
`f (lam, ↑n) = alexandroffPeakSeq n lam` and `f (lam, ∞) = 0`. -/
@[expose] noncomputable def alexandroffUnboundedExample (p : I × OnePoint ℕ) : ℝ :=
  OnePoint.rec 0 (fun n ↦ alexandroffPeakSeq n p.1) p.2

/-- Evaluation of `alexandroffUnboundedExample` at finite points `some n`. -/
@[simp]
theorem alexandroffUnboundedExample_some (lam : I) (n : ℕ) :
    alexandroffUnboundedExample (lam, some n) = alexandroffPeakSeq n lam :=
  rfl

/-- Evaluation of `alexandroffUnboundedExample` at finite points `↑n`. -/
theorem alexandroffUnboundedExample_coe (lam : I) (n : ℕ) :
    alexandroffUnboundedExample (lam, (n : OnePoint ℕ)) = alexandroffPeakSeq n lam :=
  rfl

/-- Evaluation of `alexandroffUnboundedExample` at the point at infinity `none`. -/
@[simp]
theorem alexandroffUnboundedExample_infty (lam : I) :
    alexandroffUnboundedExample (lam, none) = 0 :=
  rfl

private theorem continuousWithinAt_Iic_alexandroffPeakSeq (n : ℕ) (lam₀ : I) :
    ContinuousWithinAt (alexandroffPeakSeq n) (Set.Iic lam₀) lam₀ := by
  by_cases h1 : (lam₀ : ℝ) ≤ 1 / 2
  · have hev : alexandroffPeakSeq n =ᶠ[nhdsWithin lam₀ (Set.Iic lam₀)] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact alexandroffPeakSeq_of_le_half n (le_trans hα h1)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (alexandroffPeakSeq_of_le_half n h1)
  · push Not at h1
    by_cases h2 : (lam₀ : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 1)
    · let g : I → ℝ := fun α ↦
        -((n : ℝ) + 1) ^ 2 * (α : ℝ) + (((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1)) / 2
      have hg_cont : Continuous g := by fun_prop
      have hev : alexandroffPeakSeq n =ᶠ[nhdsWithin lam₀ (Set.Iic lam₀)] g := by
        have hopen : {α : I | 1 / 2 < (α : ℝ)} ∈ nhds lam₀ :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds h1
        filter_upwards [inter_mem_nhdsWithin (Set.Iic lam₀) hopen] with α ⟨hα_le, hα_gt⟩
        change 1 / 2 < (α : ℝ) at hα_gt
        exact alexandroffPeakSeq_of_mem_Ioc n hα_gt (le_trans hα_le h2)
      exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hev
        (alexandroffPeakSeq_of_mem_Ioc n h1 h2)
    · push Not at h2
      have hev : alexandroffPeakSeq n =ᶠ[nhdsWithin lam₀ (Set.Iic lam₀)] fun _ ↦ 0 := by
        have hopen : {α : I | 1 / 2 + 1 / ((n : ℝ) + 1) < (α : ℝ)} ∈ nhds lam₀ :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds h2
        filter_upwards [nhdsWithin_le_nhds hopen] with α hα
        exact alexandroffPeakSeq_of_gt n hα
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (alexandroffPeakSeq_of_gt n h2)

/-- Example 4.5 (joint left continuity): `alexandroffUnboundedExample` is jointly
left-continuous–continuous at every `(lam₀, t) ∈ (0, 1] × OnePoint ℕ`. -/
theorem isJointlyLeftContContAt_alexandroffUnboundedExample (lam₀ : I) (t : OnePoint ℕ)
    (_ : (0 : ℝ) < (lam₀ : ℝ)) :
    IsJointlyLeftContContAt alexandroffUnboundedExample lam₀ t := by
  rcases t with _ | n
  · intro ε hε
    by_cases hhalf : (lam₀ : ℝ) ≤ 1 / 2
    · refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, Set.mem_univ _, fun α s _ hα_lt _ ↦ ?_⟩
      have hα_le : (α : ℝ) ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hα_lt hhalf)
      rcases s with _ | n
      · simp [hε]
      · simp [alexandroffPeakSeq_of_le_half n hα_le, hε]
    · push Not at hhalf
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hhalf)
      have hb_lt : 1 / 2 + 1 / ((N : ℝ) + 1) < (lam₀ : ℝ) := by linarith
      set δ : ℝ := ((lam₀ : ℝ) - (1 / 2 + 1 / ((N : ℝ) + 1))) / 2
      have hδ_eq : δ = ((lam₀ : ℝ) - (1 / 2 + 1 / ((N : ℝ) + 1))) / 2 := rfl
      have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hb_lt)
      let S : Set (OnePoint ℕ) := ((↑) : ℕ → OnePoint ℕ) '' ↑(Finset.range N)
      have hS_closed : IsClosed S := ((Finset.finite_toSet (Finset.range N)).image _).isClosed
      have hinfty_mem : (none : OnePoint ℕ) ∈ Sᶜ := by
        rintro ⟨n, _, hEq⟩
        exact OnePoint.coe_ne_infty n hEq
      refine ⟨δ, hδ_pos, Sᶜ, hS_closed.isOpen_compl, hinfty_mem, fun α s hα_gt _ hs ↦ ?_⟩
      rcases s with _ | n
      · simp [hε]
      · have hn_ge : N ≤ n := by
          by_contra hlt
          push Not at hlt
          exact hs ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
        have hbn : 1 / 2 + 1 / ((n : ℝ) + 1) ≤ 1 / 2 + 1 / ((N : ℝ) + 1) := by
          have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn_ge 1
          have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          linarith [one_div_le_one_div_of_le hpos hle]
        have hα_gt_bn : 1 / 2 + 1 / ((n : ℝ) + 1) < (α : ℝ) := by linarith [hδ_eq]
        simp [alexandroffPeakSeq_of_gt n hα_gt_bn, hε]
  · intro ε hε
    obtain ⟨δ, hδ, hleft⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Iic_alexandroffPeakSeq n lam₀) ε hε
    refine ⟨δ, hδ, {(n : OnePoint ℕ)}, ?_, Set.mem_singleton _, fun α s hα_gt hα_lt hs ↦ ?_⟩
    · have hsing : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) = ((↑) : ℕ → OnePoint ℕ) '' {n} := by
        simp
      rw [hsing]
      exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete {n})
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      have hα_le : α ≤ lam₀ := le_of_lt (Subtype.coe_lt_coe.mp hα_lt)
      have hdist : dist α lam₀ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      simpa [alexandroffUnboundedExample_coe, Real.dist_eq] using hleft hα_le hdist

/-- Example 4.5 (joint right continuity at `0`): `alexandroffUnboundedExample` is jointly
right-continuous–continuous at every `(0, t) ∈ {0} × OnePoint ℕ`. -/
theorem isJointlyRightContContAt_zero_alexandroffUnboundedExample (t : OnePoint ℕ) :
    IsJointlyRightContContAt alexandroffUnboundedExample 0 t := by
  intro ε hε
  refine ⟨1 / 2, by norm_num, Set.univ, isOpen_univ, Set.mem_univ _, fun α s _ hα_lt _ ↦ ?_⟩
  have hα_le : (α : ℝ) ≤ 1 / 2 := le_of_lt (by simpa using hα_lt)
  have ht0 : alexandroffUnboundedExample (0, t) = 0 := by
    rcases t with _ | n
    · rfl
    · exact alexandroffPeakSeq_of_le_half n (by norm_num)
  have hαs : alexandroffUnboundedExample (α, s) = 0 := by
    rcases s with _ | n
    · rfl
    · exact alexandroffPeakSeq_of_le_half n hα_le
  simp [ht0, hαs, hε]

/-- Example 4.5 (unboundedness): `alexandroffUnboundedExample` is unbounded on
`[0, 1] × OnePoint ℕ` even though `OnePoint ℕ` is compact. -/
theorem not_isBounded_range_alexandroffUnboundedExample :
    ¬ Bornology.IsBounded (Set.range alexandroffUnboundedExample) := by
  intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C 0)
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let lam : I := ⟨1 / 2 + 1 / (2 * ((N : ℝ) + 1)), ⟨by positivity, by
    have hle : 1 / (2 * ((N : ℝ) + 1)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    linarith⟩⟩
  have hgt_half : 1 / 2 < (lam : ℝ) := by
    change 1 / 2 < 1 / 2 + 1 / (2 * ((N : ℝ) + 1))
    linarith [one_div_pos.mpr (show (0 : ℝ) < 2 * ((N : ℝ) + 1) by positivity)]
  have hle1 : (lam : ℝ) ≤ 1 / 2 + 1 / ((N : ℝ) + 1) := by
    change 1 / 2 + 1 / (2 * ((N : ℝ) + 1)) ≤ 1 / 2 + 1 / ((N : ℝ) + 1)
    have h1 : 1 / (2 * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div_le_one_div (by positivity) hm]
      linarith
    linarith
  have hval : alexandroffUnboundedExample (lam, (N : OnePoint ℕ)) = ((N : ℝ) + 1) / 2 := by
    rw [alexandroffUnboundedExample_coe, alexandroffPeakSeq_of_mem_Ioc N hgt_half hle1]
    dsimp [lam]
    set m : ℝ := (N : ℝ) + 1
    have hm_ne : m ≠ 0 := ne_of_gt hm
    field_simp [hm_ne]
    ring
  have hbound := hC _ ⟨(lam, (N : OnePoint ℕ)), rfl⟩
  rw [hval, Real.norm_eq_abs, abs_of_pos (half_pos hm)] at hbound
  linarith [le_max_left C 0]

/-! ### Proposition 4.6: Uniform convergence and completeness -/

/-- Proposition 4.6: the uniform limit of a sequence of functions in `C̄([0, 1] × K)` also
belongs to `C̄([0, 1] × K)`. -/
theorem isLeftContCont_of_tendstoUniformly {K : Type*} [TopologicalSpace K]
    {F : ℕ → I × K → ℝ} {f : I × K → ℝ} (hF : ∀ n, IsLeftContCont (F n))
    (hunif : TendstoUniformly F f atTop) :
    IsLeftContCont f := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam₀ t₀ hlam₀ ε hε
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity)).exists
    obtain ⟨δ, hδ, V, hV_open, ht₀V, hFN⟩ := (hF N).1 lam₀ t₀ hlam₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hsV ↦ ?_⟩
    have h1 : |f (α, s) - F N (α, s)| < ε / 3 := by simpa [Real.dist_eq] using hN (α, s)
    have h2 : |F N (α, s) - F N (lam₀, t₀)| < ε / 3 := hFN α s hα_gt hα_lt hsV
    have h3 : |F N (lam₀, t₀) - f (lam₀, t₀)| < ε / 3 := by
      simpa [Real.dist_eq, abs_sub_comm] using hN (lam₀, t₀)
    calc |f (α, s) - f (lam₀, t₀)|
        ≤ |f (α, s) - F N (α, s)| + |F N (α, s) - f (lam₀, t₀)| := abs_sub_le _ _ _
      _ ≤ |f (α, s) - F N (α, s)| +
            (|F N (α, s) - F N (lam₀, t₀)| + |F N (lam₀, t₀) - f (lam₀, t₀)|) := by
          gcongr; exact abs_sub_le _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  · intro t₀ ε hε
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity)).exists
    obtain ⟨δ, hδ, V, hV_open, ht₀V, hFN⟩ := (hF N).2.1 t₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hsV ↦ ?_⟩
    have h1 : |f (α, s) - F N (α, s)| < ε / 3 := by simpa [Real.dist_eq] using hN (α, s)
    have h2 : |F N (α, s) - F N (0, t₀)| < ε / 3 := hFN α s hα_gt hα_lt hsV
    have h3 : |F N (0, t₀) - f (0, t₀)| < ε / 3 := by
      simpa [Real.dist_eq, abs_sub_comm] using hN (0, t₀)
    calc |f (α, s) - f (0, t₀)|
        ≤ |f (α, s) - F N (α, s)| + |F N (α, s) - f (0, t₀)| := abs_sub_le _ _ _
      _ ≤ |f (α, s) - F N (α, s)| +
            (|F N (α, s) - F N (0, t₀)| + |F N (0, t₀) - f (0, t₀)|) := by
          gcongr; exact abs_sub_le _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  · intro t
    by_cases hmono : Monotone (fun α : I ↦ f (α, t))
    · exact Or.inl hmono
    · right
      unfold Monotone at hmono
      push Not at hmono
      obtain ⟨α₀, β₀, hαβ₀, hgt₀⟩ := hmono
      set η : ℝ := (f (α₀, t) - f (β₀, t)) / 2
      have hη_eq : η = (f (α₀, t) - f (β₀, t)) / 2 := rfl
      have hη : 0 < η := half_pos (sub_pos.mpr hgt₀)
      have hev_anti : ∀ᶠ n in atTop, Antitone (fun α : I ↦ F n (α, t)) := by
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hunif.tendsto_at (α₀, t)) η hη
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hunif.tendsto_at (β₀, t)) η hη
        rw [eventually_atTop]
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have hα' : |F n (α₀, t) - f (α₀, t)| < η := by
          simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn)
        have hβ' : |F n (β₀, t) - f (β₀, t)| < η := by
          simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
        rcases abs_lt.mp hα' with ⟨ha1, _⟩
        rcases abs_lt.mp hβ' with ⟨_, hb2⟩
        rcases (hF n).2.2 t with hm | ha
        · exfalso
          have hle : F n (α₀, t) ≤ F n (β₀, t) := hm hαβ₀
          linarith [hη_eq]
        · exact ha
      intro α β hαβ
      have hev_le : ∀ᶠ n in atTop, F n (β, t) ≤ F n (α, t) :=
        hev_anti.mono fun n hn ↦ hn hαβ
      exact le_of_tendsto_of_tendsto (hunif.tendsto_at (β, t)) (hunif.tendsto_at (α, t)) hev_le

/-- Proposition 4.6: `leftContContSubspace K` is closed in the Banach space
`BoundedProductFun K`. -/
theorem isClosed_leftContContSubspace (K : Type*) [TopologicalSpace K] :
    IsClosed (leftContContSubspace K) := by
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  rw [mem_leftContContSubspace_iff]
  refine isLeftContCont_of_tendstoUniformly (fun n ↦ hu n) ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn p
  rw [dist_eq_norm, norm_sub_rev] at hn
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero (g - u n) p) hn

/-- Proposition 4.6: `leftContContSubspace K` is a complete metric space. -/
instance completeSpace_leftContContSubspace (K : Type*) [TopologicalSpace K] :
    CompleteSpace (leftContContSubspace K) :=
  (isClosed_leftContContSubspace K).completeSpace_coe

/-! ### Non-cone property and the closed convex subcones `C̄_nd` and `C̄_ni` -/

/-- `C̄([0, 1] × K)` is not closed under addition when `K` is nonempty, because the sum of a
nondecreasing and a nonincreasing function need not be monotone in the first coordinate. -/
theorem exists_not_isLeftContCont_add {K : Type*} [TopologicalSpace K] [Nonempty K] :
    ∃ f g : I × K → ℝ, IsLeftContCont f ∧ IsLeftContCont g ∧ ¬ IsLeftContCont (f + g) := by
  let t₀ : K := Classical.arbitrary K
  let f : I × K → ℝ := fun p ↦ 2 * (p.1 : ℝ)
  let g : I × K → ℝ := fun p ↦ -3 * max 0 ((p.1 : ℝ) - 1 / 2)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · refine IsLeftContCont.of_continuous (by fun_prop) fun t ↦ Or.inl fun α β hαβ ↦ ?_
    change 2 * (α : ℝ) ≤ 2 * (β : ℝ)
    linarith [show (α : ℝ) ≤ (β : ℝ) from hαβ]
  · refine IsLeftContCont.of_continuous (by fun_prop) fun t ↦ Or.inr fun α β hαβ ↦ ?_
    change -3 * max 0 ((β : ℝ) - 1 / 2) ≤ -3 * max 0 ((α : ℝ) - 1 / 2)
    have hle : max 0 ((α : ℝ) - 1 / 2) ≤ max 0 ((β : ℝ) - 1 / 2) :=
      max_le_max_left 0 (by linarith [show (α : ℝ) ≤ (β : ℝ) from hαβ])
    linarith
  · intro hadd
    let α₀ : I := 0
    let α₁ : I := ⟨1 / 2, by norm_num⟩
    let α₂ : I := 1
    have h01 : α₀ ≤ α₁ := by change (0 : ℝ) ≤ 1 / 2; norm_num
    have h12 : α₁ ≤ α₂ := by change (1 / 2 : ℝ) ≤ 1; norm_num
    have hv0 : (f + g) (α₀, t₀) = 0 := by simp [f, g, α₀]
    have hv1 : (f + g) (α₁, t₀) = 1 := by simp [f, g, α₁]
    have hv2 : (f + g) (α₂, t₀) = 1 / 2 := by
      have hcoe : ((α₂ : I) : ℝ) = 1 := rfl
      simp only [Pi.add_apply, f, g, hcoe]
      norm_num
    rcases hadd.2.2 t₀ with hm | ha
    · have hle := hm h12
      linarith
    · have hle := ha h01
      linarith

/-- The closed convex subcone `C̄_nd([0, 1] × K)` of functions in `C̄([0, 1] × K)` that are
nondecreasing in the first coordinate for every `t : K`. -/
def leftContContNdSubspace (K : Type*) [TopologicalSpace K] : Set (BoundedProductFun K) :=
  {g ∈ leftContContSubspace K | ∀ t : K, Monotone (fun α : I ↦ g (α, t))}

/-- Membership characterization for `leftContContNdSubspace K`. -/
@[simp]
theorem mem_leftContContNdSubspace_iff {K : Type*} [TopologicalSpace K] {g : BoundedProductFun K} :
    g ∈ leftContContNdSubspace K ↔
      g ∈ leftContContSubspace K ∧ ∀ t : K, Monotone (fun α : I ↦ g (α, t)) :=
  Iff.rfl

/-- The closed convex subcone `C̄_ni([0, 1] × K)` of functions in `C̄([0, 1] × K)` that are
nonincreasing in the first coordinate for every `t : K`. -/
def leftContContNiSubspace (K : Type*) [TopologicalSpace K] : Set (BoundedProductFun K) :=
  {g ∈ leftContContSubspace K | ∀ t : K, Antitone (fun α : I ↦ g (α, t))}

/-- Membership characterization for `leftContContNiSubspace K`. -/
@[simp]
theorem mem_leftContContNiSubspace_iff {K : Type*} [TopologicalSpace K] {g : BoundedProductFun K} :
    g ∈ leftContContNiSubspace K ↔
      g ∈ leftContContSubspace K ∧ ∀ t : K, Antitone (fun α : I ↦ g (α, t)) :=
  Iff.rfl

/-- `leftContContNdSubspace K` is closed in `BoundedProductFun K`. -/
theorem isClosed_leftContContNdSubspace (K : Type*) [TopologicalSpace K] :
    IsClosed (leftContContNdSubspace K) := by
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  refine ⟨(isClosed_leftContContSubspace K).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ (hu n).1), fun t α β hαβ ↦ ?_⟩
  have heval : ∀ p : I × K, Tendsto (fun n ↦ u n p) atTop (nhds (g p)) := fun p ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hlim ε hε).mono fun n hn ↦
      lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - g) p)
        (dist_eq_norm (u n) g ▸ hn)
  exact le_of_tendsto_of_tendsto (heval (α, t)) (heval (β, t))
    (Eventually.of_forall fun n ↦ (hu n).2 t hαβ)

/-- `leftContContNiSubspace K` is closed in `BoundedProductFun K`. -/
theorem isClosed_leftContContNiSubspace (K : Type*) [TopologicalSpace K] :
    IsClosed (leftContContNiSubspace K) := by
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  refine ⟨(isClosed_leftContContSubspace K).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ (hu n).1), fun t α β hαβ ↦ ?_⟩
  have heval : ∀ p : I × K, Tendsto (fun n ↦ u n p) atTop (nhds (g p)) := fun p ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hlim ε hε).mono fun n hn ↦
      lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - g) p)
        (dist_eq_norm (u n) g ▸ hn)
  exact le_of_tendsto_of_tendsto (heval (β, t)) (heval (α, t))
    (Eventually.of_forall fun n ↦ (hu n).2 t hαβ)

/-- `leftContContNdSubspace K` is closed under addition. -/
theorem add_mem_leftContContNdSubspace {K : Type*} [TopologicalSpace K] {f g : BoundedProductFun K}
    (hf : f ∈ leftContContNdSubspace K) (hg : g ∈ leftContContNdSubspace K) :
    f + g ∈ leftContContNdSubspace K := by
  have hmono : ∀ t : K, Monotone (fun α : I ↦ (f + g) (α, t)) := fun t α β hαβ ↦ by
    simpa [lp.coeFn_add] using add_le_add (hf.2 t hαβ) (hg.2 t hαβ)
  refine ⟨⟨?_, ?_, fun t ↦ Or.inl (hmono t)⟩, hmono⟩
  · intro lam₀ t₀ hlam₀ ε hε
    obtain ⟨δ₁, hδ₁, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.1.1 lam₀ t₀ hlam₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, V₂, hV₂_open, ht₀V₂, hV₂⟩ := hg.1.1 lam₀ t₀ hlam₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨ht₀V₁, ht₀V₂⟩, ?_⟩
    intro α s hα_gt hα_lt hs
    have h1 := hV₁ α s (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hα_gt) hα_lt hs.1
    have h2 := hV₂ α s (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hα_gt) hα_lt hs.2
    simp only [lp.coeFn_add, Pi.add_apply]
    calc |(f (α, s) + g (α, s)) - (f (lam₀, t₀) + g (lam₀, t₀))|
        = |(f (α, s) - f (lam₀, t₀)) + (g (α, s) - g (lam₀, t₀))| := by ring_nf
      _ ≤ |f (α, s) - f (lam₀, t₀)| + |g (α, s) - g (lam₀, t₀)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · intro t₀ ε hε
    obtain ⟨δ₁, hδ₁, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.1.2.1 t₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, V₂, hV₂_open, ht₀V₂, hV₂⟩ := hg.1.2.1 t₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨ht₀V₁, ht₀V₂⟩, ?_⟩
    intro α s hα_gt hα_lt hs
    have h1 := hV₁ α s hα_gt (by linarith [min_le_left δ₁ δ₂]) hs.1
    have h2 := hV₂ α s hα_gt (by linarith [min_le_right δ₁ δ₂]) hs.2
    simp only [lp.coeFn_add, Pi.add_apply]
    calc |(f (α, s) + g (α, s)) - (f (0, t₀) + g (0, t₀))|
        = |(f (α, s) - f (0, t₀)) + (g (α, s) - g (0, t₀))| := by ring_nf
      _ ≤ |f (α, s) - f (0, t₀)| + |g (α, s) - g (0, t₀)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- `leftContContNdSubspace K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_leftContContNdSubspace {K : Type*} [TopologicalSpace K] {f : BoundedProductFun K}
    (hf : f ∈ leftContContNdSubspace K) {c : ℝ} (hc : 0 ≤ c) :
    c • f ∈ leftContContNdSubspace K := by
  have hmono : ∀ t : K, Monotone (fun α : I ↦ (c • f) (α, t)) := fun t α β hαβ ↦ by
    simpa [lp.coeFn_smul] using mul_le_mul_of_nonneg_left (hf.2 t hαβ) hc
  refine ⟨⟨?_, ?_, fun t ↦ Or.inl (hmono t)⟩, hmono⟩
  · intro lam₀ t₀ hlam₀ ε hε
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ _ _ ↦ ?_⟩
      simp [hε]
    · obtain ⟨δ, hδ, V, hV_open, ht₀V, hV⟩ := hf.1.1 lam₀ t₀ hlam₀ (ε / c) (div_pos hε hc_pos)
      refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hs ↦ ?_⟩
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
      exact (lt_div_iff₀' hc_pos).mp (hV α s hα_gt hα_lt hs)
  · intro t₀ ε hε
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ _ _ ↦ ?_⟩
      simp [hε]
    · obtain ⟨δ, hδ, V, hV_open, ht₀V, hV⟩ := hf.1.2.1 t₀ (ε / c) (div_pos hε hc_pos)
      refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hs ↦ ?_⟩
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
      exact (lt_div_iff₀' hc_pos).mp (hV α s hα_gt hα_lt hs)

/-- `leftContContNdSubspace K` is a convex subset of `BoundedProductFun K`. -/
theorem convex_leftContContNdSubspace (K : Type*) [TopologicalSpace K] :
    Convex ℝ (leftContContNdSubspace K) :=
  convex_iff_add_mem.mpr fun _ hf _ hg _ _ ha hb _ ↦
    add_mem_leftContContNdSubspace (smul_mem_leftContContNdSubspace hf ha)
      (smul_mem_leftContContNdSubspace hg hb)

/-- `leftContContNiSubspace K` is closed under addition. -/
theorem add_mem_leftContContNiSubspace {K : Type*} [TopologicalSpace K] {f g : BoundedProductFun K}
    (hf : f ∈ leftContContNiSubspace K) (hg : g ∈ leftContContNiSubspace K) :
    f + g ∈ leftContContNiSubspace K := by
  have hanti : ∀ t : K, Antitone (fun α : I ↦ (f + g) (α, t)) := fun t α β hαβ ↦ by
    simpa [lp.coeFn_add] using add_le_add (hf.2 t hαβ) (hg.2 t hαβ)
  refine ⟨⟨?_, ?_, fun t ↦ Or.inr (hanti t)⟩, hanti⟩
  · intro lam₀ t₀ hlam₀ ε hε
    obtain ⟨δ₁, hδ₁, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.1.1 lam₀ t₀ hlam₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, V₂, hV₂_open, ht₀V₂, hV₂⟩ := hg.1.1 lam₀ t₀ hlam₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨ht₀V₁, ht₀V₂⟩, ?_⟩
    intro α s hα_gt hα_lt hs
    have h1 := hV₁ α s (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hα_gt) hα_lt hs.1
    have h2 := hV₂ α s (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hα_gt) hα_lt hs.2
    simp only [lp.coeFn_add, Pi.add_apply]
    calc |(f (α, s) + g (α, s)) - (f (lam₀, t₀) + g (lam₀, t₀))|
        = |(f (α, s) - f (lam₀, t₀)) + (g (α, s) - g (lam₀, t₀))| := by ring_nf
      _ ≤ |f (α, s) - f (lam₀, t₀)| + |g (α, s) - g (lam₀, t₀)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · intro t₀ ε hε
    obtain ⟨δ₁, hδ₁, V₁, hV₁_open, ht₀V₁, hV₁⟩ := hf.1.2.1 t₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, V₂, hV₂_open, ht₀V₂, hV₂⟩ := hg.1.2.1 t₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨ht₀V₁, ht₀V₂⟩, ?_⟩
    intro α s hα_gt hα_lt hs
    have h1 := hV₁ α s hα_gt (by linarith [min_le_left δ₁ δ₂]) hs.1
    have h2 := hV₂ α s hα_gt (by linarith [min_le_right δ₁ δ₂]) hs.2
    simp only [lp.coeFn_add, Pi.add_apply]
    calc |(f (α, s) + g (α, s)) - (f (0, t₀) + g (0, t₀))|
        = |(f (α, s) - f (0, t₀)) + (g (α, s) - g (0, t₀))| := by ring_nf
      _ ≤ |f (α, s) - f (0, t₀)| + |g (α, s) - g (0, t₀)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- `leftContContNiSubspace K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_leftContContNiSubspace {K : Type*} [TopologicalSpace K] {f : BoundedProductFun K}
    (hf : f ∈ leftContContNiSubspace K) {c : ℝ} (hc : 0 ≤ c) :
    c • f ∈ leftContContNiSubspace K := by
  have hanti : ∀ t : K, Antitone (fun α : I ↦ (c • f) (α, t)) := fun t α β hαβ ↦ by
    simpa [lp.coeFn_smul] using mul_le_mul_of_nonneg_left (hf.2 t hαβ) hc
  refine ⟨⟨?_, ?_, fun t ↦ Or.inr (hanti t)⟩, hanti⟩
  · intro lam₀ t₀ hlam₀ ε hε
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ _ _ ↦ ?_⟩
      simp [hε]
    · obtain ⟨δ, hδ, V, hV_open, ht₀V, hV⟩ := hf.1.1 lam₀ t₀ hlam₀ (ε / c) (div_pos hε hc_pos)
      refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hs ↦ ?_⟩
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
      exact (lt_div_iff₀' hc_pos).mp (hV α s hα_gt hα_lt hs)
  · intro t₀ ε hε
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ _ _ ↦ ?_⟩
      simp [hε]
    · obtain ⟨δ, hδ, V, hV_open, ht₀V, hV⟩ := hf.1.2.1 t₀ (ε / c) (div_pos hε hc_pos)
      refine ⟨δ, hδ, V, hV_open, ht₀V, fun α s hα_gt hα_lt hs ↦ ?_⟩
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
      exact (lt_div_iff₀' hc_pos).mp (hV α s hα_gt hα_lt hs)

/-- `leftContContNiSubspace K` is a convex subset of `BoundedProductFun K`. -/
theorem convex_leftContContNiSubspace (K : Type*) [TopologicalSpace K] :
    Convex ℝ (leftContContNiSubspace K) :=
  convex_iff_add_mem.mpr fun _ hf _ hg _ _ ha hb _ ↦
    add_mem_leftContContNiSubspace (smul_mem_leftContContNiSubspace hf ha)
      (smul_mem_leftContContNiSubspace hg hb)

end Papers.arxiv_2603_26854
