module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Raj Joshi, Sanjay Mishra, Piyush Kumar
   Tripathi, "Common Fixed Points of Co-Cyclic and Sub-Cyclic Mappings in Complete Metric
   Spaces", arXiv:2609.12492, https://arxiv.org/abs/2609.12492. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12492.MainTheorems
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Examples, Remarks, Non-Vacuity Witnesses, and Proof-Step Counterexample

This module formalizes the illustrative examples and remarks of Joshi, Mishra, and Tripathi
(`arXiv:2609.12492`), an intended-domain witness for generalized cyclic contractions, and an
explicit counterexample on $\mathbb{R}$ refuting the intermediate inclusion claim
$f(V \cap W) \subseteq g(V \cap W)$ asserted at line 379 in the proof of Theorem 2.9.

## Main declarations

- `Papers.arxiv_2609_12492.exampleEquivalentCauchy`: Cauchy equivalent sequences
  $x_n = 2 - 1/n$ and $y_n = 2 + 1/n$ on $\mathbb{R}$ converging to $2$ (Example 2.4).
- `Papers.arxiv_2609_12492.exampleNonCauchyEquivalent`: non-Cauchy equivalent sequences
  $x_n = n^2$ and $y_n = n^2 + 1/n$ on $\mathbb{R}$ (Example 2.5).
- `Papers.arxiv_2609_12492.exampleCoCyclicF`, `Papers.arxiv_2609_12492.exampleCoCyclicG`,
  `Papers.arxiv_2609_12492.exampleCoCyclic_spec`: co-cyclic contraction on $[-1, 0] \cup [0, 1]$
  with unique common fixed point $0$ (Example 2.11).
- `Papers.arxiv_2609_12492.exampleSubCyclicG`,
  `Papers.arxiv_2609_12492.exampleSubCyclic_spec`: sub-cyclic contraction on $[-1, 0] \cup [0, 1]$
  with unique common fixed point $0$ (Example 2.12).
- `Papers.arxiv_2609_12492.isSubCyclic_id_iff`,
  `Papers.arxiv_2609_12492.kirk_cyclic_of_subCyclic_commonFixedPt`: specialization of
  `subCyclic_commonFixedPt` at $g = \mathrm{id}$ to continuous cyclic contractions (Remark 2.13).
- `Papers.arxiv_2609_12492.isGeneralizedCyclicContraction_example`: explicit witness on
  $\mathbb{R}$ satisfying `IsGeneralizedCyclicContraction` (Definition 1.3).
- `Papers.arxiv_2609_12492.errataG₀`, `Papers.arxiv_2609_12492.errataF₀`,
  `Papers.arxiv_2609_12492.errataG`, `Papers.arxiv_2609_12492.errataF`,
  `Papers.arxiv_2609_12492.coCyclic_errata_counterexample`: continuous compatible co-cyclic
  contraction pair $(f, g)$ on $[-1, 1] \cup [0, 2] \subseteq \mathbb{R}$ satisfying every
  hypothesis of Theorem 2.9 while violating $f(V \cap W) \subseteq g(V \cap W)$ (since
  $f(1) = 3/8 \notin [1/2, 3/4] = g(V \cap W)$), with unique common fixed point $1/2$.
- `Papers.arxiv_2609_12492.remark213DiscontinuousF₀`,
  `Papers.arxiv_2609_12492.remark213DiscontinuousF`,
  `Papers.arxiv_2609_12492.remark213_discontinuous_cyclic_counterexample`: discontinuous cyclic
  contraction on $[-1, 0] \cup [0, 1] \subseteq \mathbb{R}$ satisfying every hypothesis of
  Theorem 1.2 while failing continuity (Remark 2.13).

## Source correspondence

- `\label{exmp:equivalent-cauchy}`: `Papers.arxiv_2609_12492.exampleEquivalentCauchy`.
- `\label{exmp:non-cauchy-equivalent}`: `Papers.arxiv_2609_12492.exampleNonCauchyEquivalent`.
- `\label{exmp:sub-cyclic}`: `Papers.arxiv_2609_12492.exampleCoCyclicF`,
  `Papers.arxiv_2609_12492.exampleCoCyclicG`,
  `Papers.arxiv_2609_12492.exampleCoCyclic_spec`.
- `\label{exmp:sub-cyclic-example}`: `Papers.arxiv_2609_12492.exampleSubCyclicG`,
  `Papers.arxiv_2609_12492.exampleSubCyclic_spec`.
- `\label{rk:generalization}`: `Papers.arxiv_2609_12492.isSubCyclic_id_iff`,
  `Papers.arxiv_2609_12492.kirk_cyclic_of_subCyclic_commonFixedPt`,
  `Papers.arxiv_2609_12492.remark213DiscontinuousF₀`,
  `Papers.arxiv_2609_12492.remark213DiscontinuousF`,
  `Papers.arxiv_2609_12492.remark213_discontinuous_cyclic_counterexample`.
- `\label{def:generalized-cyclic-contraction}`:
  `Papers.arxiv_2609_12492.isGeneralizedCyclicContraction_example`.
- `\label{thm:co-cyclic-common-fixed-point}` (proof line 379):
  `Papers.arxiv_2609_12492.coCyclic_errata_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12492

open Filter Set
open scoped Topology

section SequenceExamples

/-- On $\mathbb{R}$ with the usual metric, $x_n = 2 - 1/n$ and $y_n = 2 + 1/n$ are equivalent
Cauchy sequences both converging to $2$. -/
theorem exampleEquivalentCauchy :
    let x : ℕ → ℝ := fun n ↦ 2 - 1 / (n : ℝ)
    let y : ℕ → ℝ := fun n ↦ 2 + 1 / (n : ℝ)
    CauchySeq x ∧ CauchySeq y ∧ Metric.EquivSeq x y ∧
      Tendsto x atTop (𝓝 2) ∧ Tendsto y atTop (𝓝 2) :=
  Metric.equivSeq_two_sub_add_one_div

/-- On $\mathbb{R}$ with the usual metric, $x_n = n^2$ and $y_n = n^2 + 1/n$ are non-Cauchy
equivalent sequences. -/
theorem exampleNonCauchyEquivalent :
    Metric.NonCauchyEquivSeq (fun n : ℕ ↦ (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ) ^ 2 + 1 / (n : ℝ)) :=
  Metric.nonCauchyEquivSeq_sq_add_one_div

end SequenceExamples

section CoAndSubCyclicExamples

/-- The self-mapping $f(x) = -x / 4$ on $[-1, 0] \cup [0, 1] \subseteq \mathbb{R}$. -/
noncomputable def exampleCoCyclicF :
    ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) → ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) :=
  restrictUnion (Icc (-1) 0) (Icc 0 1) (fun x ↦ -x / 4) (by
    intro _ hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩)

/-- Unfolding identity for `exampleCoCyclicF`. -/
lemma exampleCoCyclicF_def :
    exampleCoCyclicF = restrictUnion (Icc (-1) 0) (Icc 0 1) (fun x ↦ -x / 4) (by
      intro _ hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩) :=
  rfl

/-- Evaluation of `exampleCoCyclicF` in $\mathbb{R}$. -/
@[simp, grind =]
lemma exampleCoCyclicF_apply (x : ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1)) :
    (exampleCoCyclicF x : ℝ) = -(x : ℝ) / 4 :=
  rfl

/-- The self-mapping $g(x) = -x / 2$ on $[-1, 0] \cup [0, 1] \subseteq \mathbb{R}$. -/
noncomputable def exampleCoCyclicG :
    ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) → ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) :=
  restrictUnion (Icc (-1) 0) (Icc 0 1) (fun x ↦ -x / 2) (by
    intro _ hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩)

/-- Unfolding identity for `exampleCoCyclicG`. -/
lemma exampleCoCyclicG_def :
    exampleCoCyclicG = restrictUnion (Icc (-1) 0) (Icc 0 1) (fun x ↦ -x / 2) (by
      intro _ hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩) :=
  rfl

/-- Evaluation of `exampleCoCyclicG` in $\mathbb{R}$. -/
@[simp, grind =]
lemma exampleCoCyclicG_apply (x : ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1)) :
    (exampleCoCyclicG x : ℝ) = -(x : ℝ) / 2 :=
  rfl

/-- On $M = \mathbb{R}$ with $V = [-1, 0]$ and $W = [0, 1]$, the mappings $f(x) = -x / 4$ and
$g(x) = -x / 2$ are continuous, commuting (hence compatible), co-cyclic, and satisfy
$d(f(x), f(y)) = \frac{1}{2} d(g(x), g(y))$ on $V \cup W$, with unique common fixed point
$0 \in V \cap W$. -/
theorem exampleCoCyclic_spec :
    let V : Set ℝ := Icc (-1) 0
    let W : Set ℝ := Icc 0 1
    IsClosed V ∧ IsClosed W ∧ Convex ℝ V ∧ Convex ℝ W ∧ (V ∩ W).Nonempty ∧
      Continuous exampleCoCyclicF ∧ Continuous exampleCoCyclicG ∧
      IsCoCyclic V W exampleCoCyclicF exampleCoCyclicG ∧
      (∀ x y : ↥(V ∪ W),
        dist (exampleCoCyclicF x) (exampleCoCyclicF y) ≤
          (1 / 2 : ℝ) * dist (exampleCoCyclicG x) (exampleCoCyclicG y)) ∧
      Function.MetricCompatible exampleCoCyclicF exampleCoCyclicG ∧
      (∃! z : ↥(V ∪ W), (z : ℝ) ∈ V ∩ W ∧
        exampleCoCyclicF z = z ∧ exampleCoCyclicG z = z) ∧
      (∃ z : ↥(V ∪ W), (z : ℝ) = 0 ∧ (z : ℝ) ∈ V ∩ W ∧
        exampleCoCyclicF z = z ∧ exampleCoCyclicG z = z) := by
  intro V W
  have hVc : IsClosed V := isClosed_Icc
  have hWc : IsClosed W := isClosed_Icc
  have hVconv : Convex ℝ V := convex_Icc (-1) 0
  have hWconv : Convex ℝ W := convex_Icc 0 1
  have hVW : (V ∩ W).Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hf_cont : Continuous exampleCoCyclicF :=
    continuous_restrictUnion ((continuous_neg.div_const 4).continuousOn)
  have hg_cont : Continuous exampleCoCyclicG :=
    continuous_restrictUnion ((continuous_neg.div_const 2).continuousOn)
  have hfg : IsCoCyclic V W exampleCoCyclicF exampleCoCyclicG := by
    dsimp only [V, W]
    rw [exampleCoCyclicF_def, exampleCoCyclicG_def, isCoCyclic_restrictUnion_iff]
    refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    · intro x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro x hx
      refine ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    · intro x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcontr : ∀ x y : ↥(V ∪ W),
      dist (exampleCoCyclicF x) (exampleCoCyclicF y) ≤
        (1 / 2 : ℝ) * dist (exampleCoCyclicG x) (exampleCoCyclicG y) := by
    intro x y
    simp only [Subtype.dist_eq, exampleCoCyclicF_apply, exampleCoCyclicG_apply, Real.dist_eq]
    have hsub : -(x : ℝ) / 4 - -(y : ℝ) / 4 = (1 / 2) * (-(x : ℝ) / 2 - -(y : ℝ) / 2) := by
      ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcomm : Function.Commute exampleCoCyclicF exampleCoCyclicG := by
    intro x
    ext
    simp only [exampleCoCyclicF_apply, exampleCoCyclicG_apply]
    ring
  have hcompat : Function.MetricCompatible exampleCoCyclicF exampleCoCyclicG :=
    hcomm.metricCompatible
  have huniq := coCyclic_commonFixedPt hVc hWc hVW hf_cont hg_cont hfg
    (by norm_num) (by norm_num) (fun x y _ _ ↦ hcontr x y) hcompat
  let z₀ : ↥(V ∪ W) := ⟨0, subset_union_left ⟨by norm_num, by norm_num⟩⟩
  have hz₀ : (z₀ : ℝ) = 0 ∧ (z₀ : ℝ) ∈ V ∩ W ∧
      exampleCoCyclicF z₀ = z₀ ∧ exampleCoCyclicG z₀ = z₀ := by
    refine ⟨rfl, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩ <;>
      ext <;> simp [z₀]
  exact ⟨hVc, hWc, hVconv, hWconv, hVW, hf_cont, hg_cont, hfg, hcontr, hcompat,
    huniq, ⟨z₀, hz₀⟩⟩

/-- The self-mapping $g(x) = x / 2$ on $[-1, 0] \cup [0, 1] \subseteq \mathbb{R}$. -/
noncomputable def exampleSubCyclicG :
    ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) → ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) :=
  restrictUnion (Icc (-1) 0) (Icc 0 1) (fun x ↦ x / 2) (by
    intro _ hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩)

/-- Unfolding identity for `exampleSubCyclicG`. -/
lemma exampleSubCyclicG_def :
    exampleSubCyclicG = restrictUnion (Icc (-1) 0) (Icc 0 1) (fun x ↦ x / 2) (by
      intro _ hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩) :=
  rfl

/-- Evaluation of `exampleSubCyclicG` in $\mathbb{R}$. -/
@[simp, grind =]
lemma exampleSubCyclicG_apply (x : ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1)) :
    (exampleSubCyclicG x : ℝ) = (x : ℝ) / 2 :=
  rfl

/-- On $M = \mathbb{R}$ with $V = [-1, 0]$ and $W = [0, 1]$, the mappings $f(x) = -x / 4$ and
$g(x) = x / 2$ are continuous, commuting (hence compatible), $f$ is sub-cyclic in $g$, and
$d(f(x), f(y)) = \frac{1}{2} d(g(x), g(y))$ for $x \in V, y \in W$, with unique common fixed point
$0 \in V \cap W$. -/
theorem exampleSubCyclic_spec :
    let V : Set ℝ := Icc (-1) 0
    let W : Set ℝ := Icc 0 1
    IsClosed V ∧ IsClosed W ∧
      Continuous exampleCoCyclicF ∧ Continuous exampleSubCyclicG ∧
      IsSubCyclic V W exampleCoCyclicF exampleSubCyclicG ∧
      (∀ x y : ↥(V ∪ W), (x : ℝ) ∈ V → (y : ℝ) ∈ W →
        dist (exampleCoCyclicF x) (exampleCoCyclicF y) ≤
          (1 / 2 : ℝ) * dist (exampleSubCyclicG x) (exampleSubCyclicG y)) ∧
      Function.MetricCompatible exampleCoCyclicF exampleSubCyclicG ∧
      (∃! z : ↥(V ∪ W), (z : ℝ) ∈ V ∩ W ∧
        exampleCoCyclicF z = z ∧ exampleSubCyclicG z = z) ∧
      (∃ z : ↥(V ∪ W), (z : ℝ) = 0 ∧ (z : ℝ) ∈ V ∩ W ∧
        exampleCoCyclicF z = z ∧ exampleSubCyclicG z = z) := by
  intro V W
  have hVc : IsClosed V := isClosed_Icc
  have hWc : IsClosed W := isClosed_Icc
  have hf_cont : Continuous exampleCoCyclicF :=
    continuous_restrictUnion ((continuous_neg.div_const 4).continuousOn)
  have hg_cont : Continuous exampleSubCyclicG :=
    continuous_restrictUnion ((continuous_id.div_const 2).continuousOn)
  have hfg : IsSubCyclic V W exampleCoCyclicF exampleSubCyclicG := by
    dsimp only [V, W]
    rw [exampleCoCyclicF_def, exampleSubCyclicG_def, isSubCyclic_restrictUnion_iff]
    refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨-x / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩
    · intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro y hy
      refine ⟨-y / 2, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩
    · intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcontr : ∀ x y : ↥(V ∪ W), (x : ℝ) ∈ V → (y : ℝ) ∈ W →
      dist (exampleCoCyclicF x) (exampleCoCyclicF y) ≤
        (1 / 2 : ℝ) * dist (exampleSubCyclicG x) (exampleSubCyclicG y) := by
    intro x y _ _
    simp only [Subtype.dist_eq, exampleCoCyclicF_apply, exampleSubCyclicG_apply, Real.dist_eq]
    have hsub : -(x : ℝ) / 4 - -(y : ℝ) / 4 = (1 / 2) * ((y : ℝ) / 2 - (x : ℝ) / 2) := by
      ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
  have hcomm : Function.Commute exampleCoCyclicF exampleSubCyclicG := by
    intro x
    ext
    simp only [exampleCoCyclicF_apply, exampleSubCyclicG_apply]
    ring
  have hcompat : Function.MetricCompatible exampleCoCyclicF exampleSubCyclicG :=
    hcomm.metricCompatible
  have huniq := subCyclic_commonFixedPt hVc hWc hf_cont hg_cont hfg
    (by norm_num) (by norm_num) hcontr hcompat
  let z₀ : ↥(V ∪ W) := ⟨0, subset_union_left ⟨by norm_num, by norm_num⟩⟩
  have hz₀ : (z₀ : ℝ) = 0 ∧ (z₀ : ℝ) ∈ V ∩ W ∧
      exampleCoCyclicF z₀ = z₀ ∧ exampleSubCyclicG z₀ = z₀ := by
    refine ⟨rfl, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩ <;>
      ext <;> simp [z₀]
  exact ⟨hVc, hWc, hf_cont, hg_cont, hfg, hcontr, hcompat, huniq, ⟨z₀, hz₀⟩⟩

/-- A mapping $f : V \cup W \to V \cup W$ is sub-cyclic in $\mathrm{id}$ if and only if $f$ is
cyclic on $V \cup W$. -/
theorem isSubCyclic_id_iff {M : Type*} {V W : Set M} {f : ↥(V ∪ W) → ↥(V ∪ W)} :
    IsSubCyclic V W f id ↔ IsCyclicOnUnion V W f := by
  simp only [isSubCyclic_iff, isCyclicOnUnion_iff, id_eq]
  refine ⟨fun ⟨hV, hW, h1, _, h3, _⟩ ↦ ⟨hV, hW,
      fun x hx ↦ by obtain ⟨y, hyW, hy_eq⟩ := h1 x hx; rwa [← hy_eq],
      fun y hy ↦ by obtain ⟨x, hxV, hx_eq⟩ := h3 y hy; rwa [← hx_eq]⟩,
    fun ⟨hV, hW, hVW, hWV⟩ ↦ ⟨hV, hW,
      fun x hx ↦ ⟨f x, hVW x hx, rfl⟩,
      fun y hy ↦ hy,
      fun y hy ↦ ⟨f y, hWV y hy, rfl⟩,
      fun x hx ↦ hx⟩⟩

/-- When $f$ is continuous, the cyclic contraction fixed-point theorem follows from the sub-cyclic
common fixed-point theorem applied with $g = \mathrm{id}$. -/
theorem kirk_cyclic_of_subCyclic_commonFixedPt {M : Type*} [MetricSpace M] [CompleteSpace M]
    {V W : Set M} (hVc : IsClosed V) (hWc : IsClosed W)
    {f : ↥(V ∪ W) → ↥(V ∪ W)} (hf_cont : Continuous f) (hf : IsCyclicOnUnion V W f)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : ↥(V ∪ W), (x : M) ∈ V → (y : M) ∈ W →
      dist (f x) (f y) ≤ q * dist x y) :
    ∃! z : ↥(V ∪ W), (z : M) ∈ V ∩ W ∧ f z = z := by
  have hsub : IsSubCyclic V W f id := isSubCyclic_id_iff.mpr hf
  obtain ⟨z, ⟨hzVW, hfz, _⟩, huniq⟩ := subCyclic_commonFixedPt hVc hWc hf_cont continuous_id hsub
    hq0 hq1 (fun x y hx hy ↦ hcontr x y hx hy) (Function.metricCompatible_id_right f)
  exact ⟨z, ⟨hzVW, hfz⟩, fun w ⟨hwVW, hfw⟩ ↦ huniq w ⟨hwVW, hfw, rfl⟩⟩

/-- Intended-domain non-vacuity witness for `IsGeneralizedCyclicContraction`: on $\mathbb{R}$
with $A_0 = [-1, 0]$ and $A_1 = [0, 1]$, the maps $f(x) = -x/4$ and $g(x) = x/2$ form a
generalized cyclic contraction with altering distance $\psi(t) = t$ and control
$\varphi(t) = t / 2$. -/
theorem isGeneralizedCyclicContraction_example :
    let A : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Icc (-1) 0 else Icc 0 1
    let f : ↥(cyclicUnion A) → ↥(cyclicUnion A) := fun x ↦
      ⟨-(x : ℝ) / 4, by
        rcases mem_cyclicUnion_iff.mp x.2 with ⟨i, hi⟩
        fin_cases i
        · have hx0 : (x : ℝ) ∈ Icc (-1 : ℝ) 0 := by simpa [A] using hi
          exact mem_cyclicUnion_iff.mpr ⟨1, ⟨by linarith [hx0.2], by linarith [hx0.1]⟩⟩
        · have hx1 : (x : ℝ) ∈ Icc (0 : ℝ) 1 := by simpa [A] using hi
          exact mem_cyclicUnion_iff.mpr ⟨0, ⟨by linarith [hx1.2], by linarith [hx1.1]⟩⟩⟩
    let g : ↥(cyclicUnion A) → ↥(cyclicUnion A) := fun x ↦
      ⟨(x : ℝ) / 2, by
        rcases mem_cyclicUnion_iff.mp x.2 with ⟨i, hi⟩
        fin_cases i
        · have hx0 : (x : ℝ) ∈ Icc (-1 : ℝ) 0 := by simpa [A] using hi
          exact mem_cyclicUnion_iff.mpr ⟨0, ⟨by linarith [hx0.1], by linarith [hx0.2]⟩⟩
        · have hx1 : (x : ℝ) ∈ Icc (0 : ℝ) 1 := by simpa [A] using hi
          exact mem_cyclicUnion_iff.mpr ⟨1, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩⟩⟩
    IsGeneralizedCyclicContraction A f g := by
  intro A f g
  rw [isGeneralizedCyclicContraction_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨isClosed_Icc, isClosed_Icc⟩, ?_, ?_⟩
  · rw [isPairCyclicRepresentation_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩⟩, ?_⟩
    intro i x hx
    fin_cases i
    · have hx0 : (x : ℝ) ∈ Icc (-1 : ℝ) 0 := by simpa [A] using hx
      have hy1 : -(x : ℝ) / 2 ∈ A (cyclicShiftIndex (0 : Fin 2) 1) := by
        have hidx : cyclicShiftIndex (0 : Fin 2) 1 = 1 := rfl
        rw [hidx]
        refine ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
      refine ⟨⟨-(x : ℝ) / 2, mem_cyclicUnion_iff.mpr ⟨_, hy1⟩⟩, hy1, ?_⟩
      ext
      simp only [f, g]
      ring
    · have hx1 : (x : ℝ) ∈ Icc (0 : ℝ) 1 := by simpa [A] using hx
      have hy0 : -(x : ℝ) / 2 ∈ A (cyclicShiftIndex (1 : Fin 2) 1) := by
        have hidx : cyclicShiftIndex (1 : Fin 2) 1 = 0 := rfl
        rw [hidx]
        refine ⟨by linarith [hx1.2], by linarith [hx1.1]⟩
      refine ⟨⟨-(x : ℝ) / 2, mem_cyclicUnion_iff.mpr ⟨_, hy0⟩⟩, hy0, ?_⟩
      ext
      simp only [f, g]
      ring
  · refine ⟨id, fun t ↦ t / 2, ?_, ?_, fun i x _ y _ ↦ ?_⟩
    · rw [isAlteringDistance_iff]
      exact ⟨mapsTo_id _, continuousOn_id, monotoneOn_id, fun _ _ ↦ Iff.rfl⟩
    · rw [isLowerSemicontZeroControl_iff]
      refine ⟨fun t (ht : 0 ≤ t) ↦ show (0 : ℝ) ≤ t / 2 by linarith,
        ContinuousOn.lowerSemicontinuousOn (continuous_id.div_const (2 : ℝ)).continuousOn,
        fun t _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩⟩
    · simp only [id_eq, abbasMaxDist_apply]
      have hdist : dist (f x) (f y) = (1 / 2 : ℝ) * dist (g x) (g y) := by
        simp only [Subtype.dist_eq, f, g, Real.dist_eq]
        have hsub : -(x : ℝ) / 4 - -(y : ℝ) / 4 =
            (1 / 2) * ((y : ℝ) / 2 - (x : ℝ) / 2) := by
          ring
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
      have hmax : dist (g x) (g y) ≤
          max (dist (g x) (g y)) (max (dist (g x) (f x)) (dist (g y) (f x))) :=
        le_max_left _ _
      linarith

end CoAndSubCyclicExamples

section Theorem29ErrataCounterexample

/-- Auxiliary continuous map $g_0 : \mathbb{R} \to \mathbb{R}$ on $V = [-1, 1]$ and
$W = [0, 2]$ given by
$g_0(x) = \min(\max(\min((x + 1)/2, 1/2), x/2 + 1/4), \frac{3}{4}(2 - x))$. -/
noncomputable def errataG₀ (x : ℝ) : ℝ :=
  min (max (min ((x + 1) / 2) (1 / 2)) (x / 2 + 1 / 4)) ((3 / 4) * (2 - x))

/-- Unfolding identity for `errataG₀`. -/
lemma errataG₀_def :
    errataG₀ = fun x : ℝ ↦
      min (max (min ((x + 1) / 2) (1 / 2)) (x / 2 + 1 / 4)) ((3 / 4) * (2 - x)) :=
  rfl

/-- Evaluation formula for `errataG₀ x`. -/
@[simp, grind =]
lemma errataG₀_apply (x : ℝ) :
    errataG₀ x = min (max (min ((x + 1) / 2) (1 / 2)) (x / 2 + 1 / 4)) ((3 / 4) * (2 - x)) :=
  rfl

/-- Auxiliary continuous map $f_0(x) = \frac{3}{4} - \frac{1}{2} g_0(x)$ on $\mathbb{R}$. -/
noncomputable def errataF₀ (x : ℝ) : ℝ :=
  3 / 4 - (1 / 2) * errataG₀ x

/-- Unfolding identity for `errataF₀`. -/
lemma errataF₀_def :
    errataF₀ = fun x : ℝ ↦ 3 / 4 - (1 / 2) * errataG₀ x :=
  rfl

/-- Evaluation formula for `errataF₀ x`. -/
@[simp, grind =]
lemma errataF₀_apply (x : ℝ) :
    errataF₀ x = 3 / 4 - (1 / 2) * errataG₀ x :=
  rfl

private lemma errataG₀_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    errataG₀ x = (x + 1) / 2 := by
  rw [errataG₀_apply, min_eq_left (by linarith : (x + 1) / 2 ≤ 1 / 2),
    max_eq_left (by linarith), min_eq_left (by linarith)]

private lemma errataG₀_of_zero_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    errataG₀ x = 1 / 2 := by
  rw [errataG₀_apply, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ (x + 1) / 2),
    max_eq_left (by linarith), min_eq_left (by linarith)]

private lemma errataG₀_of_half_le_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    errataG₀ x = x / 2 + 1 / 4 := by
  rw [errataG₀_apply, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ (x + 1) / 2),
    max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma errataG₀_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    errataG₀ x = (3 / 4) * (2 - x) := by
  rw [errataG₀_apply, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ (x + 1) / 2),
    max_eq_right (by linarith), min_eq_right (by linarith)]

private lemma errataG₀_bounds {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1 ∪ Icc 0 2) :
    0 ≤ errataG₀ x ∧ errataG₀ x ≤ 3 / 4 := by
  have hx_range : -1 ≤ x ∧ x ≤ 2 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [errataG₀_apply]
  refine ⟨le_min (le_max_of_le_left (le_min (by linarith) (by norm_num))) (by linarith), ?_⟩
  rcases le_total x 1 with hx1 | hx1
  · exact min_le_of_left_le (max_le (min_le_of_right_le (by norm_num)) (by linarith))
  · exact min_le_of_right_le (by linarith)

/-- Restricted counterexample mapping $g : [-1, 1] \cup [0, 2] \to [-1, 1] \cup [0, 2]$. -/
noncomputable def errataG : ↥(Icc (-1 : ℝ) 1 ∪ Icc 0 2) → ↥(Icc (-1 : ℝ) 1 ∪ Icc 0 2) :=
  restrictUnion (Icc (-1) 1) (Icc 0 2) errataG₀ (by
    intro _ hx
    obtain ⟨h0, h34⟩ := errataG₀_bounds hx
    exact Or.inl ⟨by linarith, by linarith⟩)

/-- Unfolding identity for `errataG`. -/
lemma errataG_def :
    errataG = restrictUnion (Icc (-1) 1) (Icc 0 2) errataG₀ (by
      intro _ hx
      obtain ⟨h0, h34⟩ := errataG₀_bounds hx
      exact Or.inl ⟨by linarith, by linarith⟩) :=
  rfl

/-- Evaluation of `errataG` in $\mathbb{R}$. -/
@[simp, grind =]
lemma errataG_apply (x : ↥(Icc (-1 : ℝ) 1 ∪ Icc 0 2)) :
    (errataG x : ℝ) = errataG₀ (x : ℝ) :=
  rfl

/-- Restricted counterexample mapping $f : [-1, 1] \cup [0, 2] \to [-1, 1] \cup [0, 2]$. -/
noncomputable def errataF : ↥(Icc (-1 : ℝ) 1 ∪ Icc 0 2) → ↥(Icc (-1 : ℝ) 1 ∪ Icc 0 2) :=
  restrictUnion (Icc (-1) 1) (Icc 0 2) errataF₀ (by
    intro _ hx
    obtain ⟨h0, h34⟩ := errataG₀_bounds hx
    rw [errataF₀_apply]
    exact Or.inl ⟨by linarith, by linarith⟩)

/-- Unfolding identity for `errataF`. -/
lemma errataF_def :
    errataF = restrictUnion (Icc (-1) 1) (Icc 0 2) errataF₀ (by
      intro _ hx
      obtain ⟨h0, h34⟩ := errataG₀_bounds hx
      rw [errataF₀_apply]
      exact Or.inl ⟨by linarith, by linarith⟩) :=
  rfl

/-- Evaluation of `errataF` in $\mathbb{R}$. -/
@[simp, grind =]
lemma errataF_apply (x : ↥(Icc (-1 : ℝ) 1 ∪ Icc 0 2)) :
    (errataF x : ℝ) = errataF₀ (x : ℝ) :=
  rfl

/-- On $M = \mathbb{R}$ with $V = [-1, 1]$ and $W = [0, 2]$, the pair
$(f, g) = (\mathrm{errataF}, \mathrm{errataG})$ is closed, convex, continuous, compatible,
co-cyclic with $V \cap W = [0, 1] \neq \emptyset$, and contractive with $q = 1/2$, yet
$f(V \cap W) \not\subseteq g(V \cap W)$ because $1 \in V \cap W$ has $f(1) = 3/8$ while
$g(y) \ge 1/2$ for all $y \in V \cap W$; its unique common fixed point is $1/2$. -/
theorem coCyclic_errata_counterexample :
    let V : Set ℝ := Icc (-1) 1
    let W : Set ℝ := Icc 0 2
    IsClosed V ∧ IsClosed W ∧ Convex ℝ V ∧ Convex ℝ W ∧ (V ∩ W).Nonempty ∧
      Continuous errataF ∧ Continuous errataG ∧
      IsCoCyclic V W errataF errataG ∧
      (∀ x y : ↥(V ∪ W), (x : ℝ) ∈ V → (y : ℝ) ∈ W →
        dist (errataF x) (errataF y) ≤ (1 / 2 : ℝ) * dist (errataG x) (errataG y)) ∧
      Function.MetricCompatible errataF errataG ∧
      (¬ ∀ x : ↥(V ∪ W), (x : ℝ) ∈ V ∩ W →
        ∃ y : ↥(V ∪ W), (y : ℝ) ∈ V ∩ W ∧ errataG y = errataF x) ∧
      (∃! z : ↥(V ∪ W), (z : ℝ) ∈ V ∩ W ∧ errataF z = z ∧ errataG z = z) ∧
      (∃ z : ↥(V ∪ W), (z : ℝ) = 1 / 2 ∧ (z : ℝ) ∈ V ∩ W ∧
        errataF z = z ∧ errataG z = z) := by
  intro V W
  have hVc : IsClosed V := isClosed_Icc
  have hWc : IsClosed W := isClosed_Icc
  have hVconv : Convex ℝ V := convex_Icc (-1) 1
  have hWconv : Convex ℝ W := convex_Icc 0 2
  have hVW : (V ∩ W).Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hg₀_cont : Continuous errataG₀ := by
    rw [errataG₀_def]
    fun_prop
  have hf₀_cont : Continuous errataF₀ := by
    rw [errataF₀_def]
    fun_prop
  have hf_cont : Continuous errataF := continuous_restrictUnion hf₀_cont.continuousOn
  have hg_cont : Continuous errataG := continuous_restrictUnion hg₀_cont.continuousOn
  have hfg : IsCoCyclic V W errataF errataG := by
    dsimp only [V, W]
    rw [errataF_def, errataG_def, isCoCyclic_restrictUnion_iff]
    refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h0, h34⟩ := errataG₀_bounds (Or.inl hx)
      have hfz : 3 / 8 ≤ errataF₀ x ∧ errataF₀ x ≤ 3 / 4 := by
        rw [errataF₀_apply]
        exact ⟨by linarith, by linarith⟩
      rcases le_total (errataF₀ x) (1 / 2) with hle | hgt
      · refine ⟨2 * errataF₀ x - 1, ⟨by linarith, by linarith⟩, ?_⟩
        rw [errataG₀_of_le_zero (by linarith)]
        ring
      · refine ⟨2 * errataF₀ x - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [errataG₀_of_half_le_one (by linarith) (by linarith)]
        ring
    · intro x hx
      obtain ⟨h0, h34⟩ := errataG₀_bounds (Or.inl hx)
      exact ⟨h0, by linarith⟩
    · intro x hx
      obtain ⟨h0, h34⟩ := errataG₀_bounds (Or.inr hx)
      have hfz : 3 / 8 ≤ errataF₀ x ∧ errataF₀ x ≤ 3 / 4 := by
        rw [errataF₀_apply]
        exact ⟨by linarith, by linarith⟩
      refine ⟨2 - (4 / 3) * errataF₀ x, ⟨by linarith, by linarith⟩, ?_⟩
      rw [errataG₀_of_one_le (by linarith)]
      ring
    · intro x hx
      obtain ⟨h0, h34⟩ := errataG₀_bounds (Or.inr hx)
      exact ⟨by linarith, by linarith⟩
  have hcontr : ∀ x y : ↥(V ∪ W), (x : ℝ) ∈ V → (y : ℝ) ∈ W →
      dist (errataF x) (errataF y) ≤ (1 / 2 : ℝ) * dist (errataG x) (errataG y) := by
    intro x y _ _
    simp only [Subtype.dist_eq, errataF_apply, errataG_apply, errataF₀_apply, Real.dist_eq]
    have hsub : (3 / 4 - (1 / 2) * errataG₀ (x : ℝ)) - (3 / 4 - (1 / 2) * errataG₀ (y : ℝ)) =
        (1 / 2) * (errataG₀ (y : ℝ) - errataG₀ (x : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
  have hcompat : Function.MetricCompatible errataF errataG := by
    intro x z hfx hgx
    have hfxR : Tendsto (fun n ↦ errataF₀ (x n : ℝ)) atTop (𝓝 (z : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hfx
    have hgxR : Tendsto (fun n ↦ errataG₀ (x n : ℝ)) atTop (𝓝 (z : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hgx
    have hlimF : Tendsto (fun n ↦ 3 / 4 - (1 / 2) * errataG₀ (x n : ℝ)) atTop
        (𝓝 (3 / 4 - (1 / 2) * (z : ℝ))) :=
      tendsto_const_nhds.sub (hgxR.const_mul (1 / 2 : ℝ))
    have hzeq : (z : ℝ) = 3 / 4 - (1 / 2) * (z : ℝ) := tendsto_nhds_unique hfxR hlimF
    have hzval : (z : ℝ) = 1 / 2 := by linarith
    have hg_at_z : errataG z = z := by
      ext
      simp only [errataG_apply, hzval]
      exact errataG₀_of_zero_le_half (by norm_num) (by norm_num)
    have hf_at_z : errataF z = z := by
      ext
      simp only [errataF_apply, errataF₀_apply, hzval]
      rw [errataG₀_of_zero_le_half (by norm_num) (by norm_num)]
      norm_num
    have h1 : Tendsto (fun n ↦ errataF (errataG (x n))) atTop (𝓝 z) := by
      have hcomp1 : Tendsto (fun n ↦ errataF (errataG (x n))) atTop (𝓝 (errataF z)) :=
        (hf_cont.tendsto z).comp hgx
      rwa [hf_at_z] at hcomp1
    have h2 : Tendsto (fun n ↦ errataG (errataF (x n))) atTop (𝓝 z) := by
      have hcomp2 : Tendsto (fun n ↦ errataG (errataF (x n))) atTop (𝓝 (errataG z)) :=
        (hg_cont.tendsto z).comp hfx
      rwa [hg_at_z] at hcomp2
    simpa using h1.dist h2
  have hnot_sub : ¬ ∀ x : ↥(V ∪ W), (x : ℝ) ∈ V ∩ W →
      ∃ y : ↥(V ∪ W), (y : ℝ) ∈ V ∩ W ∧ errataG y = errataF x := by
    intro hall
    let x₁ : ↥(V ∪ W) := ⟨1, subset_union_left ⟨by norm_num, by norm_num⟩⟩
    have hx₁ : (x₁ : ℝ) ∈ V ∩ W := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    obtain ⟨y, hyVW, hy_eq⟩ := hall x₁ hx₁
    have hy01 : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1 := ⟨hyVW.2.1, hyVW.1.2⟩
    have hfx₁ : (errataF x₁ : ℝ) = 3 / 8 := by
      simp only [errataF_apply, errataF₀_apply, x₁]
      rw [errataG₀_of_half_le_one (by norm_num) (by norm_num)]
      norm_num
    have hgy_ge : 1 / 2 ≤ (errataG y : ℝ) := by
      simp only [errataG_apply]
      rcases le_total (y : ℝ) (1 / 2) with hy_le | hy_ge
      · rw [errataG₀_of_zero_le_half hy01.1 hy_le]
      · rw [errataG₀_of_half_le_one hy_ge hy01.2]
        linarith
    have hval_eq : (errataG y : ℝ) = (errataF x₁ : ℝ) := congrArg Subtype.val hy_eq
    linarith
  have huniq := coCyclic_commonFixedPt hVc hWc hVW hf_cont hg_cont hfg
    (by norm_num) (by norm_num) hcontr hcompat
  let z₀ : ↥(V ∪ W) := ⟨1 / 2, subset_union_left ⟨by norm_num, by norm_num⟩⟩
  have hz₀ : (z₀ : ℝ) = 1 / 2 ∧ (z₀ : ℝ) ∈ V ∩ W ∧ errataF z₀ = z₀ ∧ errataG z₀ = z₀ := by
    refine ⟨rfl, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
    · ext
      simp only [errataF_apply, errataF₀_apply, z₀]
      rw [errataG₀_of_zero_le_half (by norm_num) (by norm_num)]
      norm_num
    · ext
      simp only [errataG_apply, z₀]
      exact errataG₀_of_zero_le_half (by norm_num) (by norm_num)
  exact ⟨hVc, hWc, hVconv, hWconv, hVW, hf_cont, hg_cont, hfg, hcontr, hcompat,
    hnot_sub, huniq, ⟨z₀, hz₀⟩⟩

end Theorem29ErrataCounterexample

section Remark213Counterexample

/-- Auxiliary discontinuous map on $\mathbb{R}$ defined by $f_0(-1) = 1/3$ and
$f_0(x) = -x/4$ for $x \neq -1$. -/
noncomputable def remark213DiscontinuousF₀ (x : ℝ) : ℝ :=
  if x = -1 then 1 / 3 else -x / 4

/-- Unfolding identity for `remark213DiscontinuousF₀`. -/
lemma remark213DiscontinuousF₀_def :
    remark213DiscontinuousF₀ = fun x : ℝ ↦ if x = -1 then 1 / 3 else -x / 4 :=
  rfl

/-- Evaluation formula for `remark213DiscontinuousF₀ x`. -/
@[simp, grind =]
lemma remark213DiscontinuousF₀_apply (x : ℝ) :
    remark213DiscontinuousF₀ x = if x = -1 then 1 / 3 else -x / 4 :=
  rfl

/-- Restricted discontinuous cyclic contraction on $[-1, 0] \cup [0, 1] \subseteq \mathbb{R}$. -/
noncomputable def remark213DiscontinuousF :
    ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) → ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1) :=
  restrictUnion (Icc (-1) 0) (Icc 0 1) remark213DiscontinuousF₀ (by
    intro x hx
    rw [remark213DiscontinuousF₀_apply]
    split_ifs
    · exact Or.inr ⟨by norm_num, by norm_num⟩
    · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩)

/-- Unfolding identity for `remark213DiscontinuousF`. -/
lemma remark213DiscontinuousF_def :
    remark213DiscontinuousF = restrictUnion (Icc (-1) 0) (Icc 0 1) remark213DiscontinuousF₀ (by
      intro x hx
      rw [remark213DiscontinuousF₀_apply]
      split_ifs
      · exact Or.inr ⟨by norm_num, by norm_num⟩
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩) :=
  rfl

/-- Evaluation of `remark213DiscontinuousF` in $\mathbb{R}$. -/
@[simp, grind =]
lemma remark213DiscontinuousF_apply (x : ↥(Icc (-1 : ℝ) 0 ∪ Icc 0 1)) :
    (remark213DiscontinuousF x : ℝ) = remark213DiscontinuousF₀ (x : ℝ) :=
  rfl

/-- On $M = \mathbb{R}$ with $V = [-1, 0]$ and $W = [0, 1]$, the self-mapping
$f = \mathrm{remark213DiscontinuousF}$ is cyclic on $V \cup W$ and satisfies
$d(f x, f y) \le \frac{1}{2} d(x, y)$ for all $x \in V$ and $y \in W$ (with unique fixed point
$0 \in V \cap W$), yet $f$ is not continuous on $V \cup W$. -/
theorem remark213_discontinuous_cyclic_counterexample :
    let V : Set ℝ := Icc (-1) 0
    let W : Set ℝ := Icc 0 1
    IsClosed V ∧ IsClosed W ∧
      IsCyclicOnUnion V W remark213DiscontinuousF ∧
      (∀ x y : ↥(V ∪ W), (x : ℝ) ∈ V → (y : ℝ) ∈ W →
        dist (remark213DiscontinuousF x) (remark213DiscontinuousF y) ≤
          (1 / 2 : ℝ) * dist x y) ∧
      ¬ Continuous remark213DiscontinuousF ∧
      (∃! z : ↥(V ∪ W), (z : ℝ) ∈ V ∩ W ∧ remark213DiscontinuousF z = z) ∧
      (∃ z : ↥(V ∪ W), (z : ℝ) = 0 ∧ (z : ℝ) ∈ V ∩ W ∧ remark213DiscontinuousF z = z) := by
  intro V W
  have hVc : IsClosed V := isClosed_Icc
  have hWc : IsClosed W := isClosed_Icc
  have hf : IsCyclicOnUnion V W remark213DiscontinuousF := by
    dsimp only [V, W]
    rw [remark213DiscontinuousF_def, isCyclicOnUnion_restrictUnion_iff]
    refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ?_, ?_⟩
    · intro x hx
      rw [remark213DiscontinuousF₀_apply]
      split_ifs
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro y hy
      rw [remark213DiscontinuousF₀_apply]
      have hne : y ≠ -1 := by linarith [hy.1]
      rw [ite_eq_right hne]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcontr : ∀ x y : ↥(V ∪ W), (x : ℝ) ∈ V → (y : ℝ) ∈ W →
      dist (remark213DiscontinuousF x) (remark213DiscontinuousF y) ≤
        (1 / 2 : ℝ) * dist x y := by
    intro x y hx hy
    simp only [Subtype.dist_eq, remark213DiscontinuousF_apply, remark213DiscontinuousF₀_apply,
      Real.dist_eq]
    have hy_ne : (y : ℝ) ≠ -1 := by linarith [hy.1]
    rw [ite_eq_right hy_ne]
    split_ifs with hx_eq
    · rw [hx_eq]
      have h1 : |(1 / 3 : ℝ) - -(y : ℝ) / 4| = 1 / 3 + (y : ℝ) / 4 := by
        rw [abs_of_nonneg (by linarith [hy.1])]
        ring
      have h2 : |(-1 : ℝ) - (y : ℝ)| = 1 + (y : ℝ) := by
        rw [abs_of_nonpos (by linarith [hy.1])]
        ring
      rw [h1, h2]
      linarith [hy.1]
    · have hsub : -(x : ℝ) / 4 - -(y : ℝ) / 4 = (1 / 4) * ((y : ℝ) - (x : ℝ)) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_sub_comm]
      linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
  have hnot_cont : ¬ Continuous remark213DiscontinuousF := by
    intro hf_cont
    let x₀ : ↥(V ∪ W) := ⟨-1, subset_union_left ⟨by norm_num, by norm_num⟩⟩
    let u : ℕ → ↥(V ∪ W) := fun n ↦
      ⟨-1 + 1 / ((n : ℝ) + 2), subset_union_left ⟨by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        linarith [one_div_pos.mpr hn], by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hn
        linarith⟩⟩
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 2))
      exact hle.trans_lt hN
    have huR : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
      simpa [u] using (tendsto_const_nhds (x := (-1 : ℝ))).add hinv
    have hu : Tendsto u atTop (𝓝 x₀) :=
      tendsto_subtype_rng.mpr (by simpa [x₀] using huR)
    have hfu1 : Tendsto (fun n : ℕ ↦ (remark213DiscontinuousF (u n) : ℝ)) atTop
        (𝓝 (1 / 3 : ℝ)) := by
      have hsub : Tendsto (fun n : ℕ ↦ (remark213DiscontinuousF (u n) : ℝ)) atTop
          (𝓝 (remark213DiscontinuousF x₀ : ℝ)) :=
        (continuous_subtype_val.continuousAt.tendsto.comp (hf_cont.tendsto x₀)).comp hu
      have hfx₀ : (remark213DiscontinuousF x₀ : ℝ) = 1 / 3 := by
        simp [remark213DiscontinuousF_apply, remark213DiscontinuousF₀_apply, x₀]
      rwa [hfx₀] at hsub
    have hfu2 : Tendsto (fun n : ℕ ↦ (remark213DiscontinuousF (u n) : ℝ)) atTop
        (𝓝 (1 / 4 : ℝ)) := by
      have heq : (fun n : ℕ ↦ (remark213DiscontinuousF (u n) : ℝ)) =
          fun n : ℕ ↦ 1 / 4 - (1 / 4) * (1 / ((n : ℝ) + 2)) := by
        ext n
        have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hne : -1 + 1 / ((n : ℝ) + 2) ≠ -1 := by linarith
        simp only [remark213DiscontinuousF_apply, remark213DiscontinuousF₀_apply, u]
        rw [ite_eq_right hne]
        ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
        (hinv.const_mul (1 / 4 : ℝ))
    have h13_14 : (1 / 3 : ℝ) = 1 / 4 := tendsto_nhds_unique hfu1 hfu2
    norm_num at h13_14
  have huniq := kirk_cyclic_fixedPt hVc hWc hf (by norm_num) (by norm_num) hcontr
  let z₀ : ↥(V ∪ W) := ⟨0, subset_union_left ⟨by norm_num, by norm_num⟩⟩
  have hz₀ : (z₀ : ℝ) = 0 ∧ (z₀ : ℝ) ∈ V ∩ W ∧ remark213DiscontinuousF z₀ = z₀ := by
    refine ⟨rfl, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    ext
    simp [remark213DiscontinuousF_apply, remark213DiscontinuousF₀_apply, z₀]
  exact ⟨hVc, hWc, hf, hcontr, hnot_cont, huniq, ⟨z₀, hz₀⟩⟩

end Remark213Counterexample

end Papers.arxiv_2609_12492
