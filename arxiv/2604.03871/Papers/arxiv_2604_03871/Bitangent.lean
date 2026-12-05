module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Li, Daniel Ovalle, Barnabas Poczos,
   Carl Laird, Ignacio Grossmann, Javier Pena, "Efficient Convexification of Kolmogorov-Arnold
   Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach",
   arXiv:2604.03871, https://arxiv.org/abs/2604.03871. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03871.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique Polynomial Bitangents and Bisection Algorithm

Formalizes Section 3.2 of `arXiv:2604.03871`:
- Bitangent predicate `IsBitangent` for a univariate polynomial over disjoint compact intervals
  `[a₁, b₁]` and `[a₂, b₂]`.
- Characterization of bitangent slopes as unique solutions of `p|_{I₁}^*(s) = p|_{I₂}^*(s)` via
  the mean value theorem and intermediate value theorem.
- Uniqueness of the affine bitangent `bitanFn` and dominance over `p` across concave gaps.
- Evaluation of restricted convex conjugates on convex polynomial intervals via endpoint derivative
  checks and derivative bisection.
- Functional doubling bracket `doublingBracket` and `T`-step bisection `bisectBitangentSlope`
  with explicit convergence guarantees.
-/

public section

namespace Papers.arxiv_2604_03871

open Set Filter Topology Polynomial

/-! ### 1. Bitangent Definition -/

/-- An affine function `x ↦ s * x + c` is a **bitangent** of `p` across disjoint compact
intervals `[a₁, b₁]` and `[a₂, b₂]` if it lies below `p` on
`[a₁, b₁] ∪ [a₂, b₂]` and touches `p` at least once in each interval. -/
@[expose] def IsBitangent (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ s c : ℝ) : Prop :=
  (∀ x ∈ Icc a₁ b₁ ∪ Icc a₂ b₂, s * x + c ≤ p.eval x) ∧
    (∃ x₁ ∈ Icc a₁ b₁, s * x₁ + c = p.eval x₁) ∧
    (∃ x₂ ∈ Icc a₂ b₂, s * x₂ + c = p.eval x₂)

theorem isBitangent_def (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ s c : ℝ) :
    IsBitangent p a₁ b₁ a₂ b₂ s c ↔
      (∀ x ∈ Icc a₁ b₁ ∪ Icc a₂ b₂, s * x + c ≤ p.eval x) ∧
        (∃ x₁ ∈ Icc a₁ b₁, s * x₁ + c = p.eval x₁) ∧
        (∃ x₂ ∈ Icc a₂ b₂, s * x₂ + c = p.eval x₂) := Iff.rfl

/-! ### 2. Slope Equation and Binary Search Lemma -/

private lemma mvt_eval_Icc (p : Polynomial ℝ) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, (derivative p).eval ξ = (p.eval y - p.eval x) / (y - x) :=
  exists_hasDerivAt_eq_slope (fun t ↦ p.eval t) (fun t ↦ (derivative p).eval t) hxy
    p.continuous.continuousOn (fun ξ _ ↦ p.hasDerivAt ξ)

/-- Lemma `\label{lemma:binary}`(a), endpoint signs: lower and upper bounds `m` and `M` on `p'`
over `conv([a₁, b₁] ∪ [a₂, b₂]) = [a₁, b₂]` yield opposite signs for
`p|_{[a₁, b₁]}^*(s) - p|_{[a₂, b₂]}^*(s)` at `s = m` and `s = M`. -/
theorem binary_endpoint_signs (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ m M : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hm : ∀ x ∈ Icc a₁ b₂, m ≤ (derivative p).eval x)
    (hM : ∀ x ∈ Icc a₁ b₂, (derivative p).eval x ≤ M) :
    restrictedConj (Icc a₂ b₂) p.eval m ≤ restrictedConj (Icc a₁ b₁) p.eval m ∧
      restrictedConj (Icc a₁ b₁) p.eval M ≤ restrictedConj (Icc a₂ b₂) p.eval M := by
  have hpair : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      m * y - p.eval y ≤ m * x - p.eval x ∧ M * x - p.eval x ≤ M * y - p.eval y := by
    intro x hx y hy
    have hxy : x < y := lt_of_le_of_lt hx.2 (lt_of_lt_of_le hb₁a₂ hy.1)
    obtain ⟨ξ, hξ, hslope⟩ := mvt_eval_Icc p hxy
    have hξ_mem : ξ ∈ Icc a₁ b₂ := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
    have hsub : 0 < y - x := sub_pos.mpr hxy
    have hm_le : m * (y - x) ≤ p.eval y - p.eval x :=
      (le_div_iff₀ hsub).mp (hslope ▸ hm ξ hξ_mem)
    have hM_le : p.eval y - p.eval x ≤ M * (y - x) :=
      (div_le_iff₀ hsub).mp (hslope ▸ hM ξ hξ_mem)
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · refine (restrictedConj_le_iff (nonempty_Icc.mpr ha₂b₂)
      isCompact_Icc p.continuous.continuousOn m _).mpr fun y hy ↦ ?_
    have h1 := (hpair a₁ (left_mem_Icc.mpr ha₁b₁) y hy).1
    have h2 := le_restrictedConj isCompact_Icc p.continuous.continuousOn
      (left_mem_Icc.mpr ha₁b₁) m
    linarith
  · refine (restrictedConj_le_iff (nonempty_Icc.mpr ha₁b₁)
      isCompact_Icc p.continuous.continuousOn M _).mpr fun x hx ↦ ?_
    have h1 := (hpair x hx a₂ (left_mem_Icc.mpr ha₂b₂)).2
    have h2 := le_restrictedConj isCompact_Icc p.continuous.continuousOn
      (left_mem_Icc.mpr ha₂b₂) M
    linarith

/-- Lemma `\label{lemma:binary}`(a), existence: by continuity of restricted conjugates and the
intermediate value theorem, there exists `s₀ ∈ [m, M]` solving
`p|_{[a₁, b₁]}^*(s₀) = p|_{[a₂, b₂]}^*(s₀)`. -/
theorem exists_bitangent_slope (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ m M : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hm : ∀ x ∈ Icc a₁ b₂, m ≤ (derivative p).eval x)
    (hM : ∀ x ∈ Icc a₁ b₂, (derivative p).eval x ≤ M) :
    ∃ s₀ ∈ Icc m M,
      restrictedConj (Icc a₁ b₁) p.eval s₀ = restrictedConj (Icc a₂ b₂) p.eval s₀ := by
  obtain ⟨h_m, h_M⟩ := binary_endpoint_signs p ha₁b₁ ha₂b₂ hb₁a₂ hm hM
  have ha₁b₂ : a₁ ≤ b₂ := ha₁b₁.trans (hb₁a₂.le.trans ha₂b₂)
  have hmM : m ≤ M :=
    (hm a₁ (left_mem_Icc.mpr ha₁b₂)).trans (hM a₁ (left_mem_Icc.mpr ha₁b₂))
  let g : ℝ → ℝ := fun s ↦
    restrictedConj (Icc a₂ b₂) p.eval s - restrictedConj (Icc a₁ b₁) p.eval s
  have hg_cont : Continuous g :=
    (continuous_restrictedConj (nonempty_Icc.mpr ha₂b₂) isCompact_Icc p.continuous.continuousOn).sub
      (continuous_restrictedConj (nonempty_Icc.mpr ha₁b₁) isCompact_Icc p.continuous.continuousOn)
  obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc hmM hg_cont.continuousOn
    ⟨sub_nonpos.mpr h_m, sub_nonneg.mpr h_M⟩
  exact ⟨s₀, hs₀, (sub_eq_zero.mp hgs₀).symm⟩

/-- Lemma `\label{lemma:binary}`(b): any slope `s₀` satisfying
`p|_{[a₁, b₁]}^*(s₀) = p|_{[a₂, b₂]}^*(s₀)` defines a bitangent
`x ↦ s₀ * x - p|_{[a₁, b₁]}^*(s₀)` of `p` on `[a₁, b₁]` and `[a₂, b₂]`. -/
theorem isBitangent_of_restrictedConj_eq (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ s₀ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (heq : restrictedConj (Icc a₁ b₁) p.eval s₀ = restrictedConj (Icc a₂ b₂) p.eval s₀) :
    IsBitangent p a₁ b₁ a₂ b₂ s₀ (-restrictedConj (Icc a₁ b₁) p.eval s₀) := by
  obtain ⟨x₁, hx₁, hx₁_eq, _⟩ := exists_argmax_restrictedConj
    (nonempty_Icc.mpr ha₁b₁) isCompact_Icc p.continuous.continuousOn s₀
  obtain ⟨x₂, hx₂, hx₂_eq, _⟩ := exists_argmax_restrictedConj
    (nonempty_Icc.mpr ha₂b₂) isCompact_Icc p.continuous.continuousOn s₀
  refine ⟨?_, ⟨x₁, hx₁, by linarith⟩, ⟨x₂, hx₂, by linarith⟩⟩
  rintro x (hx | hx)
  · linarith [le_restrictedConj isCompact_Icc p.continuous.continuousOn hx s₀]
  · linarith [le_restrictedConj isCompact_Icc p.continuous.continuousOn hx s₀]

/-- Lemma `\label{lemma:binary}`(c), right half: for `s > s₀`,
`p|_{[a₁, b₁]}^*(s) < p|_{[a₂, b₂]}^*(s)`. -/
theorem restrictedConj_lt_of_gt (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ s₀ s : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (heq : restrictedConj (Icc a₁ b₁) p.eval s₀ = restrictedConj (Icc a₂ b₂) p.eval s₀)
    (hs : s₀ < s) :
    restrictedConj (Icc a₁ b₁) p.eval s < restrictedConj (Icc a₂ b₂) p.eval s := by
  obtain ⟨x₂, hx₂, hx₂_eq, _⟩ := exists_argmax_restrictedConj
    (nonempty_Icc.mpr ha₂b₂) isCompact_Icc p.continuous.continuousOn s₀
  obtain ⟨z₁, hz₁, hz₁_eq, _⟩ := exists_argmax_restrictedConj
    (nonempty_Icc.mpr ha₁b₁) isCompact_Icc p.continuous.continuousOn s
  have h1 : s₀ * z₁ - p.eval z₁ ≤ s₀ * x₂ - p.eval x₂ := by
    linarith [le_restrictedConj isCompact_Icc p.continuous.continuousOn hz₁ s₀]
  have h2 : z₁ < x₂ := lt_of_le_of_lt hz₁.2 (lt_of_lt_of_le hb₁a₂ hx₂.1)
  have h3 : (s - s₀) * z₁ < (s - s₀) * x₂ := mul_lt_mul_of_pos_left h2 (sub_pos.mpr hs)
  have h4 : s * x₂ - p.eval x₂ ≤ restrictedConj (Icc a₂ b₂) p.eval s :=
    le_restrictedConj isCompact_Icc p.continuous.continuousOn hx₂ s
  linarith

/-- Lemma `\label{lemma:binary}`(c), left half: for `s < s₀`,
`p|_{[a₂, b₂]}^*(s) < p|_{[a₁, b₁]}^*(s)`. -/
theorem restrictedConj_gt_of_lt (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ s₀ s : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (heq : restrictedConj (Icc a₁ b₁) p.eval s₀ = restrictedConj (Icc a₂ b₂) p.eval s₀)
    (hs : s < s₀) :
    restrictedConj (Icc a₂ b₂) p.eval s < restrictedConj (Icc a₁ b₁) p.eval s := by
  obtain ⟨x₁, hx₁, hx₁_eq, _⟩ := exists_argmax_restrictedConj
    (nonempty_Icc.mpr ha₁b₁) isCompact_Icc p.continuous.continuousOn s₀
  obtain ⟨z₂, hz₂, hz₂_eq, _⟩ := exists_argmax_restrictedConj
    (nonempty_Icc.mpr ha₂b₂) isCompact_Icc p.continuous.continuousOn s
  have h1 : s₀ * z₂ - p.eval z₂ ≤ s₀ * x₁ - p.eval x₁ := by
    linarith [le_restrictedConj isCompact_Icc p.continuous.continuousOn hz₂ s₀]
  have h2 : x₁ < z₂ := lt_of_le_of_lt hx₁.2 (lt_of_lt_of_le hb₁a₂ hz₂.1)
  have h3 : (s₀ - s) * x₁ < (s₀ - s) * z₂ := mul_lt_mul_of_pos_left h2 (sub_pos.mpr hs)
  have h4 : s * x₁ - p.eval x₁ ≤ restrictedConj (Icc a₁ b₁) p.eval s :=
    le_restrictedConj isCompact_Icc p.continuous.continuousOn hx₁ s
  linarith

/-! ### 3. Uniqueness and Properties of Polynomial Bitangents -/

/-- Corollary `\label{cor.bitangent}`, slope uniqueness: there is a unique `s₀` satisfying
`p|_{[a₁, b₁]}^*(s₀) = p|_{[a₂, b₂]}^*(s₀)`. -/
theorem existsUnique_bitangent_slope (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂) :
    ∃! s₀ : ℝ, restrictedConj (Icc a₁ b₁) p.eval s₀ = restrictedConj (Icc a₂ b₂) p.eval s₀ := by
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image (derivative p).continuous.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (derivative p).continuous.continuousOn
  obtain ⟨s₀, _, hs₀⟩ := exists_bitangent_slope p ha₁b₁ ha₂b₂ hb₁a₂
    (fun x hx ↦ hm ⟨x, hx, rfl⟩) (fun x hx ↦ hM ⟨x, hx, rfl⟩)
  refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · linarith [restrictedConj_gt_of_lt p ha₁b₁ ha₂b₂ hb₁a₂ hs₀ hlt]
  · rfl
  · linarith [restrictedConj_lt_of_gt p ha₁b₁ ha₂b₂ hb₁a₂ hs₀ hgt]

/-- Corollary `\label{cor.bitangent}`, bitangent uniqueness: `p` admits a unique pair `(s, c)`
satisfying `IsBitangent p a₁ b₁ a₂ b₂ s c`. -/
theorem existsUnique_bitangent (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂) :
    ∃! sc : ℝ × ℝ, IsBitangent p a₁ b₁ a₂ b₂ sc.1 sc.2 := by
  obtain ⟨s₀, hs₀, huniq⟩ := existsUnique_bitangent_slope p ha₁b₁ ha₂b₂ hb₁a₂
  refine ⟨(s₀, -restrictedConj (Icc a₁ b₁) p.eval s₀),
    isBitangent_of_restrictedConj_eq p ha₁b₁ ha₂b₂ hs₀, ?_⟩
  rintro ⟨s, c⟩ ⟨hle, ⟨x₁, hx₁, hx₁_eq⟩, ⟨x₂, hx₂, hx₂_eq⟩⟩
  have hc₁ : restrictedConj (Icc a₁ b₁) p.eval s = -c := by
    refine le_antisymm ?_ ?_
    · refine (restrictedConj_le_iff (nonempty_Icc.mpr ha₁b₁)
        isCompact_Icc p.continuous.continuousOn s (-c)).mpr fun x hx ↦ ?_
      linarith [hle x (Or.inl hx)]
    · linarith [le_restrictedConj isCompact_Icc p.continuous.continuousOn hx₁ s]
  have hc₂ : restrictedConj (Icc a₂ b₂) p.eval s = -c := by
    refine le_antisymm ?_ ?_
    · refine (restrictedConj_le_iff (nonempty_Icc.mpr ha₂b₂)
        isCompact_Icc p.continuous.continuousOn s (-c)).mpr fun x hx ↦ ?_
      linarith [hle x (Or.inr hx)]
    · linarith [le_restrictedConj isCompact_Icc p.continuous.continuousOn hx₂ s]
  have hs_eq : s = s₀ := huniq s (hc₁.trans hc₂.symm)
  subst hs_eq
  exact Prod.ext rfl (by linarith)

/-- Unique slope `s₀` of the bitangent to `p` across `[a₁, b₁]` and `[a₂, b₂]`. -/
noncomputable def bitanSlope (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  if h : a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ b₁ < a₂ then
    Classical.choose (existsUnique_bitangent_slope p h.1 h.2.1 h.2.2)
  else 0

/-- Unique intercept `c₀ = -p|_{[a₁, b₁]}^*(s₀)` of the bitangent to `p` across
`[a₁, b₁]` and `[a₂, b₂]`. -/
@[expose] noncomputable def bitanIntercept (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  -restrictedConj (Icc a₁ b₁) p.eval (bitanSlope p a₁ b₁ a₂ b₂)

/-- Unique affine bitangent function `x ↦ bitanSlope * x + bitanIntercept` of `p` across
disjoint compact intervals `[a₁, b₁]` and `[a₂, b₂]`. -/
@[expose] noncomputable def bitanFn (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ x : ℝ) : ℝ :=
  bitanSlope p a₁ b₁ a₂ b₂ * x + bitanIntercept p a₁ b₁ a₂ b₂

@[simp] theorem bitanFn_apply (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ x : ℝ) :
    bitanFn p a₁ b₁ a₂ b₂ x =
      bitanSlope p a₁ b₁ a₂ b₂ * x + bitanIntercept p a₁ b₁ a₂ b₂ := rfl

theorem restrictedConj_bitanSlope_eq (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂) :
    restrictedConj (Icc a₁ b₁) p.eval (bitanSlope p a₁ b₁ a₂ b₂) =
      restrictedConj (Icc a₂ b₂) p.eval (bitanSlope p a₁ b₁ a₂ b₂) := by
  have h : a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ b₁ < a₂ := ⟨ha₁b₁, ha₂b₂, hb₁a₂⟩
  have hdef : bitanSlope p a₁ b₁ a₂ b₂ =
      Classical.choose (existsUnique_bitangent_slope p h.1 h.2.1 h.2.2) := by
    simp [bitanSlope, h]
  rw [hdef]
  exact (Classical.choose_spec (existsUnique_bitangent_slope p h.1 h.2.1 h.2.2)).1

theorem isBitangent_bitanFn (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂) :
    IsBitangent p a₁ b₁ a₂ b₂
      (bitanSlope p a₁ b₁ a₂ b₂) (bitanIntercept p a₁ b₁ a₂ b₂) :=
  isBitangent_of_restrictedConj_eq p ha₁b₁ ha₂b₂
    (restrictedConj_bitanSlope_eq p ha₁b₁ ha₂b₂ hb₁a₂)

theorem eq_bitanFn_of_isBitangent {p : Polynomial ℝ} {a₁ b₁ a₂ b₂ s c : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hbit : IsBitangent p a₁ b₁ a₂ b₂ s c) (x : ℝ) :
    s * x + c = bitanFn p a₁ b₁ a₂ b₂ x := by
  obtain ⟨_, _, huniq⟩ := existsUnique_bitangent p ha₁b₁ ha₂b₂ hb₁a₂
  have heq₁ := huniq (s, c) hbit
  have heq₂ := huniq (bitanSlope p a₁ b₁ a₂ b₂, bitanIntercept p a₁ b₁ a₂ b₂)
    (isBitangent_bitanFn p ha₁b₁ ha₂b₂ hb₁a₂)
  have hsc : (s, c) = (bitanSlope p a₁ b₁ a₂ b₂, bitanIntercept p a₁ b₁ a₂ b₂) :=
    heq₁.trans heq₂.symm
  rw [Prod.mk.injEq] at hsc
  rw [hsc.1, hsc.2, bitanFn_apply]

theorem bitanSlope_lt_iff (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ s : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂) :
    bitanSlope p a₁ b₁ a₂ b₂ < s ↔
      restrictedConj (Icc a₁ b₁) p.eval s < restrictedConj (Icc a₂ b₂) p.eval s := by
  have heq := restrictedConj_bitanSlope_eq p ha₁b₁ ha₂b₂ hb₁a₂
  refine ⟨restrictedConj_lt_of_gt p ha₁b₁ ha₂b₂ hb₁a₂ heq, fun hlt ↦ ?_⟩
  rcases lt_trichotomy (bitanSlope p a₁ b₁ a₂ b₂) s with h | h | h
  · exact h
  · rw [h] at heq
    linarith
  · linarith [restrictedConj_gt_of_lt p ha₁b₁ ha₂b₂ hb₁a₂ heq h]

theorem bitanSlope_le_iff (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ s : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂) :
    bitanSlope p a₁ b₁ a₂ b₂ ≤ s ↔
      restrictedConj (Icc a₁ b₁) p.eval s ≤ restrictedConj (Icc a₂ b₂) p.eval s := by
  have heq := restrictedConj_bitanSlope_eq p ha₁b₁ ha₂b₂ hb₁a₂
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact heq.le
    · exact (restrictedConj_lt_of_gt p ha₁b₁ ha₂b₂ hb₁a₂ heq hlt).le
  · by_contra! hgt
    linarith [restrictedConj_gt_of_lt p ha₁b₁ ha₂b₂ hb₁a₂ heq hgt]

/-- Second part of Corollary `\label{cor.bitangent}`: if `p` is concave on the gap `[b₁, a₂]`,
then `bitanFn` lies below `p` on all of `conv([a₁, b₁] ∪ [a₂, b₂]) = [a₁, b₂]`. -/
theorem bitanFn_le_of_concave_gap (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hconc : ConcaveOn ℝ (Icc b₁ a₂) p.eval) :
    ∀ x ∈ Icc a₁ b₂, bitanFn p a₁ b₁ a₂ b₂ x ≤ p.eval x := by
  have hbit := (isBitangent_bitanFn p ha₁b₁ ha₂b₂ hb₁a₂).1
  intro x hx
  by_cases hxb₁ : x ≤ b₁
  · exact hbit x (Or.inl ⟨hx.1, hxb₁⟩)
  · push Not at hxb₁
    by_cases ha₂x : a₂ ≤ x
    · exact hbit x (Or.inr ⟨ha₂x, hx.2⟩)
    · push Not at ha₂x
      have hgap : 0 < a₂ - b₁ := sub_pos.mpr hb₁a₂
      set u : ℝ := (a₂ - x) / (a₂ - b₁)
      set v : ℝ := (x - b₁) / (a₂ - b₁)
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha₂x.le) hgap.le
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hxb₁.le) hgap.le
      have huv : u + v = 1 := by
        dsimp [u, v]
        rw [← add_div, sub_add_sub_cancel, div_self hgap.ne']
      have hcomb : u * b₁ + v * a₂ = x := by
        dsimp [u, v]
        field_simp [hgap.ne']
        ring
      have haff : bitanFn p a₁ b₁ a₂ b₂ x =
          u * bitanFn p a₁ b₁ a₂ b₂ b₁ + v * bitanFn p a₁ b₁ a₂ b₂ a₂ := by
        simp only [bitanFn_apply]
        calc bitanSlope p a₁ b₁ a₂ b₂ * x + bitanIntercept p a₁ b₁ a₂ b₂
            = bitanSlope p a₁ b₁ a₂ b₂ * (u * b₁ + v * a₂) +
                (u + v) * bitanIntercept p a₁ b₁ a₂ b₂ := by rw [hcomb, huv, one_mul]
          _ = u * (bitanSlope p a₁ b₁ a₂ b₂ * b₁ + bitanIntercept p a₁ b₁ a₂ b₂) +
                v * (bitanSlope p a₁ b₁ a₂ b₂ * a₂ + bitanIntercept p a₁ b₁ a₂ b₂) := by ring
      have hb₁_le : bitanFn p a₁ b₁ a₂ b₂ b₁ ≤ p.eval b₁ :=
        hbit b₁ (Or.inl (right_mem_Icc.mpr ha₁b₁))
      have ha₂_le : bitanFn p a₁ b₁ a₂ b₂ a₂ ≤ p.eval a₂ :=
        hbit a₂ (Or.inr (left_mem_Icc.mpr ha₂b₂))
      have hconc_pt := hconc.2 (left_mem_Icc.mpr hb₁a₂.le) (right_mem_Icc.mpr hb₁a₂.le) hu hv huv
      simp only [smul_eq_mul, hcomb] at hconc_pt
      calc bitanFn p a₁ b₁ a₂ b₂ x
          = u * bitanFn p a₁ b₁ a₂ b₂ b₁ + v * bitanFn p a₁ b₁ a₂ b₂ a₂ := haff
        _ ≤ u * p.eval b₁ + v * p.eval a₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hb₁_le hu) (mul_le_mul_of_nonneg_left ha₂_le hv)
        _ ≤ p.eval x := hconc_pt

/-! ### 4. Restricted Conjugate Evaluation on Convex Intervals -/

private lemma monotoneOn_derivative_eval {p : Polynomial ℝ} {s : Set ℝ}
    (hconv : ConvexOn ℝ s p.eval) :
    MonotoneOn (derivative p).eval s := by
  have hmono := hconv.monotoneOn_deriv (fun x _ ↦ p.differentiableAt)
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  rwa [(p.hasDerivAt x).deriv, (p.hasDerivAt y).deriv] at h

/-- Lemma `\label{lem:conj}`, left boundary case: if `p` is convex on `[a, b]` and
`s ≤ p'(a)`, then `p|_{[a, b]}^*(s) = s * a - p(a)`. -/
theorem restrictedConj_eq_left_of_convexOn (p : Polynomial ℝ) {a b s : ℝ}
    (hab : a ≤ b) (hconv : ConvexOn ℝ (Icc a b) p.eval)
    (hs : s ≤ (derivative p).eval a) :
    restrictedConj (Icc a b) p.eval s = s * a - p.eval a := by
  have hmono := monotoneOn_derivative_eval hconv
  refine le_antisymm ?_
    (le_restrictedConj isCompact_Icc p.continuous.continuousOn (left_mem_Icc.mpr hab) s)
  refine (restrictedConj_le_iff (nonempty_Icc.mpr hab)
    isCompact_Icc p.continuous.continuousOn s _).mpr fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := mvt_eval_Icc p hax
    have hξ_mem : ξ ∈ Icc a b := ⟨hξ.1.le, hξ.2.le.trans hx.2⟩
    have h1 := hmono (left_mem_Icc.mpr hab) hξ_mem hξ.1.le
    dsimp only at h1
    rw [hslope] at h1
    have hmul : s * (x - a) ≤ p.eval x - p.eval a :=
      (le_div_iff₀ (sub_pos.mpr hax)).mp (hs.trans h1)
    linarith

/-- Lemma `\label{lem:conj}`, right boundary case: if `p` is convex on `[a, b]` and
`p'(b) ≤ s`, then `p|_{[a, b]}^*(s) = s * b - p(b)`. -/
theorem restrictedConj_eq_right_of_convexOn (p : Polynomial ℝ) {a b s : ℝ}
    (hab : a ≤ b) (hconv : ConvexOn ℝ (Icc a b) p.eval)
    (hs : (derivative p).eval b ≤ s) :
    restrictedConj (Icc a b) p.eval s = s * b - p.eval b := by
  have hmono := monotoneOn_derivative_eval hconv
  refine le_antisymm ?_
    (le_restrictedConj isCompact_Icc p.continuous.continuousOn (right_mem_Icc.mpr hab) s)
  refine (restrictedConj_le_iff (nonempty_Icc.mpr hab)
    isCompact_Icc p.continuous.continuousOn s _).mpr fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := mvt_eval_Icc p hxb
    have hξ_mem : ξ ∈ Icc a b := ⟨hx.1.trans hξ.1.le, hξ.2.le⟩
    have h1 := hmono hξ_mem (right_mem_Icc.mpr hab) hξ.2.le
    dsimp only at h1
    rw [hslope] at h1
    have hmul : p.eval b - p.eval x ≤ s * (b - x) :=
      (div_le_iff₀ (sub_pos.mpr hxb)).mp (h1.trans hs)
    linarith

/-- Lemma `\label{lem:conj}`, interior case: if `p` is convex on `[a, b]` and
`p'(a) < s < p'(b)`, then there exists `x₀ ∈ (a, b)` with `p'(x₀) = s` and
`p|_{[a, b]}^*(s) = s * x₀ - p(x₀)`. -/
theorem exists_interior_deriv_eq_of_convexOn (p : Polynomial ℝ) {a b s : ℝ}
    (hab : a ≤ b) (hconv : ConvexOn ℝ (Icc a b) p.eval)
    (hlo : (derivative p).eval a < s) (hhi : s < (derivative p).eval b) :
    ∃ x₀ ∈ Ioo a b, (derivative p).eval x₀ = s ∧
      restrictedConj (Icc a b) p.eval s = s * x₀ - p.eval x₀ := by
  obtain ⟨x₀, hx₀, hder₀⟩ := intermediate_value_Icc hab
    (derivative p).continuous.continuousOn ⟨hlo.le, hhi.le⟩
  dsimp only at hder₀
  have hax₀ : a < x₀ := lt_of_le_of_ne hx₀.1 fun h ↦ by rw [← h] at hder₀; linarith
  have hx₀b : x₀ < b := lt_of_le_of_ne hx₀.2 fun h ↦ by rw [h] at hder₀; linarith
  have hmono := monotoneOn_derivative_eval hconv
  refine ⟨x₀, ⟨hax₀, hx₀b⟩, hder₀, le_antisymm ?_
    (le_restrictedConj isCompact_Icc p.continuous.continuousOn hx₀ s)⟩
  refine (restrictedConj_le_iff (nonempty_Icc.mpr hab)
    isCompact_Icc p.continuous.continuousOn s _).mpr fun x hx ↦ ?_
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := mvt_eval_Icc p hlt
    have hξ_mem : ξ ∈ Icc a b := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hx₀.2⟩
    have h1 := hmono hξ_mem hx₀ hξ.2.le
    dsimp only at h1
    rw [hslope, hder₀] at h1
    have hmul : p.eval x₀ - p.eval x ≤ s * (x₀ - x) := (div_le_iff₀ (sub_pos.mpr hlt)).mp h1
    linarith
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := mvt_eval_Icc p hgt
    have hξ_mem : ξ ∈ Icc a b := ⟨hx₀.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩
    have h1 := hmono hx₀ hξ_mem hξ.1.le
    dsimp only at h1
    rw [hslope, hder₀] at h1
    have hmul : s * (x - x₀) ≤ p.eval x - p.eval x₀ := (le_div_iff₀ (sub_pos.mpr hgt)).mp h1
    linarith

/-- One derivative-bisection step on `[l, u]` for solving `p'(x) = s` on a convex interval. -/
noncomputable def derivBisectStep (p : Polynomial ℝ) (s : ℝ) (lu : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (lu.1 + lu.2) / 2
  if (derivative p).eval mid ≤ s then (mid, lu.2) else (lu.1, mid)

/-- `T`-step derivative bisection on `[a, b]`. -/
noncomputable def derivBisect (p : Polynomial ℝ) (s a b : ℝ) (T : ℕ) : ℝ × ℝ :=
  (derivBisectStep p s)^[T] (a, b)

/-- Lemma `\label{lem:conj}`, bisection width: `T` steps of `derivBisect` shrink the bracket
to width `(b - a) / 2 ^ T` while enclosing a derivative root `x₀` with `p'(x₀) = s`. -/
theorem derivBisect_spec (p : Polynomial ℝ) {a b s : ℝ}
    (hab : a ≤ b) (hlo : (derivative p).eval a ≤ s) (hhi : s ≤ (derivative p).eval b) (T : ℕ) :
    let lu := derivBisect p s a b T
    a ≤ lu.1 ∧ lu.1 ≤ lu.2 ∧ lu.2 ≤ b ∧
      (derivative p).eval lu.1 ≤ s ∧ s ≤ (derivative p).eval lu.2 ∧
      lu.2 - lu.1 = (b - a) / (2 : ℝ) ^ T ∧
      ∃ x₀ ∈ Icc lu.1 lu.2, (derivative p).eval x₀ = s := by
  have hinv : ∀ k : ℕ,
      let lu := derivBisect p s a b k
      a ≤ lu.1 ∧ lu.1 ≤ lu.2 ∧ lu.2 ≤ b ∧
        (derivative p).eval lu.1 ≤ s ∧ s ≤ (derivative p).eval lu.2 ∧
        lu.2 - lu.1 = (b - a) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp [derivBisect, hab, hlo, hhi]
    | succ k ih =>
        obtain ⟨hal, hlu, hub, hfl, hfu, hwidth⟩ := ih
        rw [derivBisect, Function.iterate_succ_apply']
        have hprev : (derivBisectStep p s)^[k] (a, b) = derivBisect p s a b k := rfl
        rw [hprev]
        set prev := derivBisect p s a b k
        dsimp [derivBisectStep]
        split_ifs with hmid
        · refine ⟨by linarith, by linarith, hub, hmid, hfu, ?_⟩
          rw [pow_succ]
          calc prev.2 - (prev.1 + prev.2) / 2 = (prev.2 - prev.1) / 2 := by ring
            _ = (b - a) / ((2 : ℝ) ^ k * 2) := by rw [hwidth]; ring
        · push Not at hmid
          refine ⟨hal, by linarith, by linarith, hfl, hmid.le, ?_⟩
          rw [pow_succ]
          calc (prev.1 + prev.2) / 2 - prev.1 = (prev.2 - prev.1) / 2 := by ring
            _ = (b - a) / ((2 : ℝ) ^ k * 2) := by rw [hwidth]; ring
  obtain ⟨hal, hlu, hub, hfl, hfu, hwidth⟩ := hinv T
  obtain ⟨x₀, hx₀, hder₀⟩ := intermediate_value_Icc hlu
    (derivative p).continuous.continuousOn ⟨hfl, hfu⟩
  exact ⟨hal, hlu, hub, hfl, hfu, hwidth, x₀, hx₀, hder₀⟩

/-! ### 5. Doubling Bracket and Bisection -/

private lemma div_two_pow_clog_le {w ε : ℝ} (hε : 0 < ε) :
    w / (2 : ℝ) ^ Nat.clog 2 ⌈w / ε⌉₊ ≤ ε := by
  have hpow : (⌈w / ε⌉₊ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈w / ε⌉₊ := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈w / ε⌉₊
  have hle : w ≤ ε * (2 : ℝ) ^ Nat.clog 2 ⌈w / ε⌉₊ := by
    have h1 := (div_le_iff₀ hε).mp ((Nat.le_ceil (w / ε)).trans hpow)
    linarith
  exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr hle

private lemma two_pow_clog_ceil_le_two_mul {L : ℝ} (hL : 1 ≤ L) :
    (2 : ℝ) ^ Nat.clog 2 ⌈L⌉₊ ≤ 2 * L := by
  set N : ℕ := ⌈L⌉₊
  set k : ℕ := Nat.clog 2 N
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by linarith)
  rcases eq_or_lt_of_le hN1 with hN_eq | hN_gt
  · simp [k, ← hN_eq]; linarith
  · have hk_pos : 1 ≤ k := Nat.clog_pos (by norm_num : 1 < 2) hN_gt
    have hlt_N : 2 ^ (k - 1) < N := by
      by_contra! hge
      have hclog : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
      omega
    have hsub_lt : (N : ℝ) - 1 < L := by
      have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ L)
      linarith
    have hpow_le : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
      have h2 : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt_N)
      rwa [Nat.cast_sub hN1, Nat.cast_one] at h2
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by rw [← hk_eq]
      _ = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by rw [pow_succ', Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 2 * ((N : ℝ) - 1) := by linarith
      _ ≤ 2 * L := by linarith

/-- One doubling-bracket update for `\label{alg:bisect}`: doubles any endpoint that has not
yet achieved the required conjugate sign. -/
noncomputable def doublingStep (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) (mM : ℝ × ℝ) : ℝ × ℝ :=
  let c₁m := restrictedConj (Icc a₁ b₁) p.eval mM.1
  let c₂m := restrictedConj (Icc a₂ b₂) p.eval mM.1
  let c₁M := restrictedConj (Icc a₁ b₁) p.eval mM.2
  let c₂M := restrictedConj (Icc a₂ b₂) p.eval mM.2
  (if c₂m ≤ c₁m then mM.1 else 2 * mM.1, if c₁M ≤ c₂M then mM.2 else 2 * mM.2)

/-- Functional doubling bracket starting from `(-1, 1)` for `K` steps. -/
noncomputable def doublingBracket (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) (K : ℕ) : ℝ × ℝ :=
  (doublingStep p a₁ b₁ a₂ b₂)^[K] (-1, 1)

private lemma doublingBracket_track (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) (k : ℕ) :
    let mM := doublingBracket p a₁ b₁ a₂ b₂ k
    mM.1 < 0 ∧ 0 < mM.2 ∧ -((2 : ℝ) ^ k) ≤ mM.1 ∧ mM.2 ≤ (2 : ℝ) ^ k ∧
      (restrictedConj (Icc a₂ b₂) p.eval mM.1 ≤ restrictedConj (Icc a₁ b₁) p.eval mM.1 ∨
        mM.1 = -((2 : ℝ) ^ k)) ∧
      (restrictedConj (Icc a₁ b₁) p.eval mM.2 ≤ restrictedConj (Icc a₂ b₂) p.eval mM.2 ∨
        mM.2 = (2 : ℝ) ^ k) := by
  induction k with
  | zero => simp [doublingBracket]
  | succ k ih =>
      obtain ⟨hm_neg, hM_pos, hm_ge, hM_le, hm_disj, hM_disj⟩ := ih
      rw [doublingBracket, Function.iterate_succ_apply']
      have hprev : (doublingStep p a₁ b₁ a₂ b₂)^[k] (-1, 1) = doublingBracket p a₁ b₁ a₂ b₂ k := rfl
      rw [hprev]
      set prev := doublingBracket p a₁ b₁ a₂ b₂ k
      dsimp [doublingStep]
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs with hm_ok
        · exact Or.inl hm_ok
        · rcases hm_disj with h | heq
          · exact False.elim (hm_ok h)
          · exact Or.inr (by rw [heq, hpow]; ring)
      · split_ifs with hM_ok
        · exact Or.inl hM_ok
        · rcases hM_disj with h | heq
          · exact False.elim (hM_ok h)
          · exact Or.inr (by rw [heq, hpow])

private lemma doublingBracket_freeze (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) (k j : ℕ)
    (hm_ok : restrictedConj (Icc a₂ b₂) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).1 ≤
      restrictedConj (Icc a₁ b₁) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).1)
    (hM_ok : restrictedConj (Icc a₁ b₁) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).2 ≤
      restrictedConj (Icc a₂ b₂) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).2) :
    doublingBracket p a₁ b₁ a₂ b₂ (k + j) = doublingBracket p a₁ b₁ a₂ b₂ k := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [← Nat.add_assoc, doublingBracket, Function.iterate_succ_apply']
      change doublingStep p a₁ b₁ a₂ b₂ (doublingBracket p a₁ b₁ a₂ b₂ (k + j)) =
        doublingBracket p a₁ b₁ a₂ b₂ k
      rw [ih]
      dsimp [doublingStep]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hm_ok),
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hM_ok)]

/-- Correctness of the doubling bracket in `\label{alg:bisect}`: when `1 ≤ L` and `|p'| ≤ L` on
`[a₁, b₂]`, `K = Nat.clog 2 ⌈2 * L⌉₊` doubling steps produce `m < 0 < M` with `-2 * L ≤ m`,
`M ≤ 2 * L`, and opposite conjugate signs at `m` and `M`. -/
theorem doublingBracket_spec (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ L : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hL : 1 ≤ L) (hderiv : ∀ x ∈ Icc a₁ b₂, |(derivative p).eval x| ≤ L) :
    let mM := doublingBracket p a₁ b₁ a₂ b₂ (Nat.clog 2 ⌈2 * L⌉₊)
    mM.1 < 0 ∧ 0 < mM.2 ∧ -2 * L ≤ mM.1 ∧ mM.2 ≤ 2 * L ∧
      restrictedConj (Icc a₂ b₂) p.eval mM.1 ≤ restrictedConj (Icc a₁ b₁) p.eval mM.1 ∧
      restrictedConj (Icc a₁ b₁) p.eval mM.2 ≤ restrictedConj (Icc a₂ b₂) p.eval mM.2 := by
  set k : ℕ := Nat.clog 2 ⌈L⌉₊
  set K : ℕ := Nat.clog 2 ⌈2 * L⌉₊
  have hkK : k ≤ K := Nat.clog_mono_right 2 (Nat.ceil_mono (by linarith))
  have hL_pow : L ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil L).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈L⌉₊)
  have hpow_2L : (2 : ℝ) ^ k ≤ 2 * L := two_pow_clog_ceil_le_two_mul hL
  have hsigns := @binary_endpoint_signs p a₁ b₁ a₂ b₂ (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k)
    ha₁b₁ ha₂b₂ hb₁a₂
    (fun x hx ↦ by linarith [(abs_le.mp (hderiv x hx)).1])
    (fun x hx ↦ by linarith [(abs_le.mp (hderiv x hx)).2])
  obtain ⟨hm_neg, hM_pos, hm_ge, hM_le, hm_disj, hM_disj⟩ :=
    doublingBracket_track p a₁ b₁ a₂ b₂ k
  have hm_ok : restrictedConj (Icc a₂ b₂) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).1 ≤
      restrictedConj (Icc a₁ b₁) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).1 := by
    rcases hm_disj with h | heq
    · exact h
    · rw [heq]
      exact hsigns.1
  have hM_ok : restrictedConj (Icc a₁ b₁) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).2 ≤
      restrictedConj (Icc a₂ b₂) p.eval (doublingBracket p a₁ b₁ a₂ b₂ k).2 := by
    rcases hM_disj with h | heq
    · exact h
    · rw [heq]
      exact hsigns.2
  have hK_eq : doublingBracket p a₁ b₁ a₂ b₂ K = doublingBracket p a₁ b₁ a₂ b₂ k := by
    rw [← Nat.add_sub_of_le hkK]
    exact doublingBracket_freeze p a₁ b₁ a₂ b₂ k (K - k) hm_ok hM_ok
  dsimp only
  rw [hK_eq]
  exact ⟨hm_neg, hM_pos, by linarith, by linarith, hm_ok, hM_ok⟩

/-- One bisection step on `[s_min, s_max]` in Algorithm `\label{alg:bisect}`: updates `s_max`
to `s_mid` if `p|_{[a₁, b₁]}^*(s_mid) ≤ p|_{[a₂, b₂]}^*(s_mid)`, and `s_min` to `s_mid`
otherwise. -/
noncomputable def bitanBisectStep (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ : ℝ) (lu : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (lu.1 + lu.2) / 2
  if restrictedConj (Icc a₁ b₁) p.eval mid ≤ restrictedConj (Icc a₂ b₂) p.eval mid then
    (lu.1, mid)
  else
    (mid, lu.2)

/-- `T`-step bisection algorithm returning the midpoint slope estimate
`(s_min + s_max) / 2` after `T` halvings of `[m, M]`. -/
noncomputable def bisectBitangentSlope (p : Polynomial ℝ) (a₁ b₁ a₂ b₂ m M : ℝ) (T : ℕ) : ℝ :=
  let lu := (bitanBisectStep p a₁ b₁ a₂ b₂)^[T] (m, M)
  (lu.1 + lu.2) / 2

/-- Bisection invariant for `\label{alg:bisect}`: starting from a valid sign bracket `[m, M]`,
`T` halvings sandwich `bitanSlope` within an interval of width `(M - m) / 2 ^ T`. -/
theorem bisectBitangentSlope_error (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ m M : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hm : restrictedConj (Icc a₂ b₂) p.eval m ≤ restrictedConj (Icc a₁ b₁) p.eval m)
    (hM : restrictedConj (Icc a₁ b₁) p.eval M ≤ restrictedConj (Icc a₂ b₂) p.eval M) (T : ℕ) :
    |bisectBitangentSlope p a₁ b₁ a₂ b₂ m M T - bitanSlope p a₁ b₁ a₂ b₂| ≤
      (M - m) / (2 : ℝ) ^ T := by
  set s₀ : ℝ := bitanSlope p a₁ b₁ a₂ b₂
  have hs₀_lower : m ≤ s₀ := by
    by_contra! hlt
    have hlt' := (bitanSlope_lt_iff p ha₁b₁ ha₂b₂ hb₁a₂).mp hlt
    linarith
  have hs₀_upper : s₀ ≤ M := (bitanSlope_le_iff p ha₁b₁ ha₂b₂ hb₁a₂).mpr hM
  have hinv : ∀ k : ℕ,
      let lu := (bitanBisectStep p a₁ b₁ a₂ b₂)^[k] (m, M)
      lu.1 ≤ s₀ ∧ s₀ ≤ lu.2 ∧ lu.2 - lu.1 = (M - m) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp [hs₀_lower, hs₀_upper]
    | succ k ih =>
        obtain ⟨hl, hu, hwidth⟩ := ih
        rw [Function.iterate_succ_apply']
        set prev := (bitanBisectStep p a₁ b₁ a₂ b₂)^[k] (m, M)
        dsimp [bitanBisectStep]
        split_ifs with hmid
        · refine ⟨hl, (bitanSlope_le_iff p ha₁b₁ ha₂b₂ hb₁a₂).mpr hmid, ?_⟩
          rw [pow_succ]
          calc (prev.1 + prev.2) / 2 - prev.1 = (prev.2 - prev.1) / 2 := by ring
            _ = (M - m) / ((2 : ℝ) ^ k * 2) := by rw [hwidth]; ring
        · have hmid' : (prev.1 + prev.2) / 2 ≤ s₀ := by
            by_contra! hlt
            exact hmid ((bitanSlope_le_iff p ha₁b₁ ha₂b₂ hb₁a₂).mp hlt.le)
          refine ⟨hmid', hu, ?_⟩
          rw [pow_succ]
          calc prev.2 - (prev.1 + prev.2) / 2 = (prev.2 - prev.1) / 2 := by ring
            _ = (M - m) / ((2 : ℝ) ^ k * 2) := by rw [hwidth]; ring
  obtain ⟨hl, hu, hwidth⟩ := hinv T
  dsimp [bisectBitangentSlope]
  rw [abs_le]
  refine ⟨by linarith, by linarith⟩

/-- Theorem `\label{thm:bitangent}` (Correctness of Algorithm `\label{alg:bisect}`):
given `1 ≤ L`, `0 < ε`, and `|p'(x)| ≤ L` on `[a₁, b₂]`, `Nat.clog 2 ⌈2 * L⌉₊` doubling steps
find `m < 0 < M` with `-2 * L ≤ m` and `M ≤ 2 * L`, and `T = Nat.clog 2 ⌈(M - m) / ε⌉₊`
bisection steps approximate the unique bitangent slope within `ε`. -/
theorem bisectBitangentSlope_approx (p : Polynomial ℝ) {a₁ b₁ a₂ b₂ L ε : ℝ}
    (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) (hb₁a₂ : b₁ < a₂)
    (hL : 1 ≤ L) (hε : 0 < ε)
    (hderiv : ∀ x ∈ Icc a₁ b₂, |(derivative p).eval x| ≤ L) :
    let mM := doublingBracket p a₁ b₁ a₂ b₂ (Nat.clog 2 ⌈2 * L⌉₊)
    let T := Nat.clog 2 ⌈(mM.2 - mM.1) / ε⌉₊
    mM.1 < 0 ∧ 0 < mM.2 ∧ -2 * L ≤ mM.1 ∧ mM.2 ≤ 2 * L ∧
      |bisectBitangentSlope p a₁ b₁ a₂ b₂ mM.1 mM.2 T - bitanSlope p a₁ b₁ a₂ b₂| ≤ ε := by
  obtain ⟨hm_neg, hM_pos, hm_ge, hM_le, hm_ok, hM_ok⟩ :=
    doublingBracket_spec p ha₁b₁ ha₂b₂ hb₁a₂ hL hderiv
  dsimp only
  refine ⟨hm_neg, hM_pos, hm_ge, hM_le, ?_⟩
  set mM := doublingBracket p a₁ b₁ a₂ b₂ (Nat.clog 2 ⌈2 * L⌉₊)
  set T := Nat.clog 2 ⌈(mM.2 - mM.1) / ε⌉₊
  exact (bisectBitangentSlope_error p ha₁b₁ ha₂b₂ hb₁a₂ hm_ok hM_ok T).trans
    (div_two_pow_clog_le hε)

end Papers.arxiv_2604_03871
