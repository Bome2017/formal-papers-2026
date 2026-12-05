module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_10179.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function

/-!
# Auxiliary Tangency Bounds for Strictly Convex Monotone Branches

Formalization of the Section 3.1 / Appendix A tangency graph predicate, calculus lemmas, and
Propositions `prop:y<0`, `prop:y>f(x)`, and `cor:convex-extension` for $C^2$ functions $f$ on
$(b, a)$ ($b \in [-\infty, a)$) with $f' > 0$, $f'' > 0$,
$\lim_{x \to b^+} f(x) = \lim_{x \to b^+} f'(x) = 0$, and $\lim_{x \to a^-} f'(x) = \infty$.

## Main declarations

- **Graph predicate & tangent lines**: `openInterval`, `leftFilter`, `IsTangencyGraph`,
  `convexExtension`, `evalExt`, `horizTangentLine`, `vertTangentLine`, `graphTangentLine`,
  `tangentLinesThrough`, distinctness and injectivity lemmas.
- **Calculus properties**: `IsTangencyGraph.strictMonoOn_deriv`, `IsTangencyGraph.strictMonoOn`,
  `IsTangencyGraph.strictConvexOn`, `IsTangencyGraph.pos`, `tangent_strict_ineq`,
  `finite_left_tangent_lt_zero`.
- **Auxiliary bounds**: `tangentLines_ncard_le_one_of_y_neg`,
  `tangentLines_eq_empty_of_x_gt_and_y_neg`, `tangentLines_eq_empty_of_above_graph`,
  `hasDerivAt_convexExtension`, `convexOn_convexExtension`,
  `tangentLines_eq_empty_of_lt_a_above_ext`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179):
- Section 3.1.
- Appendix A (`\label{sec:supp-auxiliary-tangency-proofs}`, proofs of `prop:y<0`, `prop:y>f(x)`,
  `cor:convex-extension`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_10179

/-! ### 1. Domain Intervals, Extensions, and Tangency Graph Predicate -/

/-- Open domain `(b, a)` where `b : WithBot ℝ` may be `⊥` (`-∞`). -/
def openInterval (b : WithBot ℝ) (a : ℝ) : Set ℝ :=
  {x : ℝ | (b : WithBot ℝ) < x ∧ x < a}

/-- Definitional unfolding of `openInterval`. -/
theorem openInterval_def (b : WithBot ℝ) (a : ℝ) :
    openInterval b a = {x : ℝ | (b : WithBot ℝ) < x ∧ x < a} := by rfl

@[simp]
theorem mem_openInterval_iff {b : WithBot ℝ} {a x : ℝ} :
    x ∈ openInterval b a ↔ (b : WithBot ℝ) < x ∧ x < a := by rfl

@[simp]
theorem openInterval_coe (b₀ a : ℝ) : openInterval (b₀ : WithBot ℝ) a = Set.Ioo b₀ a := by
  ext x; simp [WithBot.coe_lt_coe]

@[simp]
theorem openInterval_bot (a : ℝ) : openInterval ⊥ a = Set.Iio a := by
  ext x; simp [WithBot.bot_lt_coe]

/-- `openInterval b a` is open. -/
theorem isOpen_openInterval (b : WithBot ℝ) (a : ℝ) : IsOpen (openInterval b a) := by
  cases b with
  | bot => rw [openInterval_bot]; exact isOpen_Iio
  | coe b₀ => rw [openInterval_coe]; exact isOpen_Ioo

/-- `openInterval b a` is convex. -/
theorem convex_openInterval (b : WithBot ℝ) (a : ℝ) : Convex ℝ (openInterval b a) := by
  cases b with
  | bot => rw [openInterval_bot]; exact convex_Iio a
  | coe b₀ => rw [openInterval_coe]; exact convex_Ioo b₀ a

/-- Approach filter at the left endpoint `b` (`atBot` if `b = ⊥`, `𝓝[>] b₀` if `b = b₀`). -/
noncomputable def leftFilter (b : WithBot ℝ) : Filter ℝ :=
  WithBot.recBotCoe atBot (fun b₀ ↦ 𝓝[>] b₀) b

@[simp] theorem leftFilter_bot : leftFilter ⊥ = atBot := by rfl
@[simp] theorem leftFilter_coe (b₀ : ℝ) : leftFilter (b₀ : WithBot ℝ) = 𝓝[>] b₀ := by rfl

/-- Hypotheses of Proposition 3.3 (`prop:y<0`) on `f : ℝ → ℝ` over `(b, a)`. -/
def IsTangencyGraph (b : WithBot ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  b < (a : WithBot ℝ) ∧
    ContDiffOn ℝ 2 f (openInterval b a) ∧
    (∀ x ∈ openInterval b a, 0 < deriv f x) ∧
    (∀ x ∈ openInterval b a, 0 < deriv (deriv f) x) ∧
    Tendsto f (leftFilter b) (𝓝 0) ∧
    Tendsto (deriv f) (leftFilter b) (𝓝 0) ∧
    Tendsto (deriv f) (𝓝[<] a) atTop

/-- Definitional unfolding of `IsTangencyGraph`. -/
theorem isTangencyGraph_def (b : WithBot ℝ) (a : ℝ) (f : ℝ → ℝ) :
    IsTangencyGraph b a f =
      (b < (a : WithBot ℝ) ∧
        ContDiffOn ℝ 2 f (openInterval b a) ∧
        (∀ x ∈ openInterval b a, 0 < deriv f x) ∧
        (∀ x ∈ openInterval b a, 0 < deriv (deriv f) x) ∧
        Tendsto f (leftFilter b) (𝓝 0) ∧
        Tendsto (deriv f) (leftFilter b) (𝓝 0) ∧
        Tendsto (deriv f) (𝓝[<] a) atTop) := by rfl

/-- Constant extension `F(x) = 0` (`x ≤ b₀`), `f(x)` (`b₀ < x`) from `cor:convex-extension`. -/
noncomputable def convexExtension (b₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ b₀ then 0 else f x

/-- Definitional unfolding of `convexExtension`. -/
theorem convexExtension_def (b₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convexExtension b₀ f x = if x ≤ b₀ then 0 else f x := by rfl

@[simp]
theorem convexExtension_of_le {b₀ x : ℝ} (f : ℝ → ℝ) (h : x ≤ b₀) :
    convexExtension b₀ f x = 0 := by
  rw [convexExtension_def]; split_ifs; rfl

@[simp]
theorem convexExtension_of_lt {b₀ x : ℝ} (f : ℝ → ℝ) (h : b₀ < x) :
    convexExtension b₀ f x = f x := by
  rw [convexExtension_def]; split_ifs with hle
  · exact absurd h (not_lt.mpr hle)
  · rfl

/-- Extension of `f` by `0` on `(-∞, b₀]` when `b = ↑b₀` is finite, and `f` when `b = ⊥`. -/
noncomputable def evalExt (b : WithBot ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  match b with
  | ⊥ => f x
  | (b₀ : ℝ) => convexExtension b₀ f x

@[simp] theorem evalExt_bot (f : ℝ → ℝ) (x : ℝ) : evalExt ⊥ f x = f x := by rfl

@[simp] theorem evalExt_coe (b₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalExt (b₀ : WithBot ℝ) f x = convexExtension b₀ f x := by rfl

/-! ### 2. Basic Calculus Properties of `IsTangencyGraph` -/

lemma IsTangencyGraph.lt {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) : b < (a : WithBot ℝ) := hf.1

lemma IsTangencyGraph.deriv_pos {b : WithBot ℝ} {a x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx : x ∈ openInterval b a) : 0 < deriv f x :=
  hf.2.2.1 x hx

lemma IsTangencyGraph.deriv_deriv_pos {b : WithBot ℝ} {a x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx : x ∈ openInterval b a) :
    0 < deriv (deriv f) x :=
  hf.2.2.2.1 x hx

lemma IsTangencyGraph.differentiableOn {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) : DifferentiableOn ℝ f (openInterval b a) :=
  hf.2.1.differentiableOn (by norm_num)

lemma IsTangencyGraph.continuousOn {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) : ContinuousOn f (openInterval b a) :=
  hf.2.1.continuousOn

lemma IsTangencyGraph.differentiableAt {b : WithBot ℝ} {a x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx : x ∈ openInterval b a) : DifferentiableAt ℝ f x :=
  hf.differentiableOn.differentiableAt ((isOpen_openInterval b a).mem_nhds hx)

lemma IsTangencyGraph.differentiableAt_deriv {b : WithBot ℝ} {a x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx : x ∈ openInterval b a) :
    DifferentiableAt ℝ (deriv f) x := by
  have h1 : ContDiffOn ℝ 1 (deriv f) (openInterval b a) :=
    hf.2.1.deriv_of_isOpen (isOpen_openInterval b a) (by norm_num)
  exact (h1.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_openInterval b a).mem_nhds hx)

lemma IsTangencyGraph.strictMonoOn_deriv {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) : StrictMonoOn (deriv f) (openInterval b a) :=
  strictMonoOn_of_deriv_pos (convex_openInterval b a)
    (fun x hx ↦ (hf.differentiableAt_deriv hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [(isOpen_openInterval b a).interior_eq] at hx
      exact hf.2.2.2.1 x hx

lemma IsTangencyGraph.strictMonoOn {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) : StrictMonoOn f (openInterval b a) :=
  strictMonoOn_of_deriv_pos (convex_openInterval b a) hf.continuousOn
    fun x hx ↦ by
      rw [(isOpen_openInterval b a).interior_eq] at hx
      exact hf.2.2.1 x hx

lemma IsTangencyGraph.strictConvexOn {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) : StrictConvexOn ℝ (openInterval b a) f :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_openInterval b a) hf.continuousOn
    (by rw [(isOpen_openInterval b a).interior_eq]; exact hf.strictMonoOn_deriv)

lemma IsTangencyGraph.pos {b : WithBot ℝ} {a x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx : x ∈ openInterval b a) : 0 < f x := by
  have hlim : Tendsto f (leftFilter b) (𝓝 0) := hf.2.2.2.2.1
  cases b with
  | bot =>
    have hxa : x < a := (mem_openInterval_iff.mp hx).2
    rw [leftFilter_bot] at hlim
    have ht_mem : x - 1 ∈ openInterval ⊥ a :=
      mem_openInterval_iff.mpr ⟨WithBot.bot_lt_coe _, by linarith⟩
    have h0le : 0 ≤ f (x - 1) := le_of_tendsto hlim <| eventually_atBot.mpr
      ⟨x - 2, fun (u : ℝ) (hu : u ≤ x - 2) ↦
        (hf.strictMonoOn
          (mem_openInterval_iff.mpr ⟨WithBot.bot_lt_coe _, by linarith⟩) ht_mem
          (by linarith)).le⟩
    exact h0le.trans_lt (hf.strictMonoOn ht_mem hx (by linarith))
  | coe b₀ =>
    have hx' : b₀ < x ∧ x < a := by simpa using hx
    rw [leftFilter_coe] at hlim
    obtain ⟨t, hbt, htx⟩ := exists_between hx'.1
    have ht_mem : t ∈ openInterval (b₀ : WithBot ℝ) a := by simp [hbt, htx.trans hx'.2]
    have hmem : ∀ᶠ u in 𝓝[>] b₀, u ∈ openInterval (b₀ : WithBot ℝ) a := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨a - b₀, sub_pos.mpr (hx'.1.trans hx'.2), fun u hu hbu ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hu
      rw [mem_Ioi] at hbu
      simp [hbu, show u < a by linarith]
    have h0le : 0 ≤ f t := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hmem, eventually_nhdsWithin_iff.mpr
        (Metric.eventually_nhds_iff.mpr ⟨t - b₀, sub_pos.mpr hbt, fun u hu hbu ↦ by
          rw [Real.dist_eq, abs_lt] at hu; exact (by linarith : u < t)⟩)] with u hu_mem hut
      exact (hf.strictMonoOn hu_mem ht_mem hut).le
    exact h0le.trans_lt (hf.strictMonoOn ht_mem hx htx)

/-- Strict supporting-tangent inequality for any two distinct points in `(b, a)`. -/
theorem tangent_strict_ineq {b : WithBot ℝ} {a x₁ x₂ : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx₁ : x₁ ∈ openInterval b a) (hx₂ : x₂ ∈ openInterval b a)
    (hne : x₁ ≠ x₂) : f x₁ + deriv f x₁ * (x₂ - x₁) < f x₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconv : ContinuousOn f (Icc x₁ x₂) :=
      hf.continuousOn.mono fun y hy ↦
        ⟨lt_of_lt_of_le hx₁.1 (WithBot.coe_le_coe.mpr hy.1), hy.2.trans_lt hx₂.2⟩
    have hdiff : ∀ y ∈ Ioo x₁ x₂, HasDerivAt f (deriv f y) y := fun y hy ↦
      (hf.differentiableAt ⟨hx₁.1.trans (WithBot.coe_lt_coe.mpr hy.1), hy.2.trans hx₂.2⟩).hasDerivAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hconv hdiff
    have hc_mem : c ∈ openInterval b a :=
      ⟨hx₁.1.trans (WithBot.coe_lt_coe.mpr hc.1), hc.2.trans hx₂.2⟩
    have hlt_d := hf.strictMonoOn_deriv hx₁ hc_mem hc.1
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
    nlinarith [sub_pos.mpr hlt]
  · have hconv : ContinuousOn f (Icc x₂ x₁) :=
      hf.continuousOn.mono fun y hy ↦
        ⟨lt_of_lt_of_le hx₂.1 (WithBot.coe_le_coe.mpr hy.1), hy.2.trans_lt hx₁.2⟩
    have hdiff : ∀ y ∈ Ioo x₂ x₁, HasDerivAt f (deriv f y) y := fun y hy ↦
      (hf.differentiableAt ⟨hx₂.1.trans (WithBot.coe_lt_coe.mpr hy.1), hy.2.trans hx₁.2⟩).hasDerivAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt hconv hdiff
    have hc_mem : c ∈ openInterval b a :=
      ⟨hx₂.1.trans (WithBot.coe_lt_coe.mpr hc.1), hc.2.trans hx₁.2⟩
    have hlt_d := hf.strictMonoOn_deriv hc_mem hx₁ hc.2
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hmv
    nlinarith [sub_pos.mpr hgt]

/-- For finite left endpoint `b₀`, every interior tangent crosses `x = b₀` strictly below `0`. -/
theorem finite_left_tangent_lt_zero {b₀ a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph (b₀ : WithBot ℝ) a f) (hx₀ : x₀ ∈ Set.Ioo b₀ a) :
    f x₀ < deriv f x₀ * (x₀ - b₀) := by
  have hx₀' : x₀ ∈ openInterval (b₀ : WithBot ℝ) a := by simpa using hx₀
  obtain ⟨m, hbm, hmx⟩ := exists_between hx₀.1
  have hm' : m ∈ openInterval (b₀ : WithBot ℝ) a := by simp [hbm, hmx.trans hx₀.2]
  have hm_le : f m ≤ deriv f x₀ * (m - b₀) := by
    have hlim : Tendsto (fun t ↦ deriv f x₀ * (m - t) + f t)
        (𝓝[>] b₀) (𝓝 (deriv f x₀ * (m - b₀) + 0)) :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds).add (by simpa using hf.2.2.2.2.1)
    rw [add_zero] at hlim
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_nhdsWithin_iff.mpr
      (Metric.eventually_nhds_iff.mpr ⟨m - b₀, sub_pos.mpr hbm, fun t ht hbt ↦ by
        rw [Real.dist_eq, abs_lt] at ht; exact (by linarith : t < m)⟩),
      self_mem_nhdsWithin] with t htm hbt
    rw [mem_Ioi] at hbt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) htm
      (hf.continuousOn.mono fun y hy ↦ by
        simp [hbt.trans_le hy.1, hy.2.trans_lt (hmx.trans hx₀.2)])
      fun y hy ↦ (hf.differentiableAt (by
        simp [hbt.trans hy.1, hy.2.trans (hmx.trans hx₀.2)])).hasDerivAt
    have hc' : c ∈ openInterval (b₀ : WithBot ℝ) a := by
      simp [hbt.trans hc.1, hc.2.trans (hmx.trans hx₀.2)]
    have hdc := hf.strictMonoOn_deriv hc' hx₀' (hc.2.trans hmx)
    rw [eq_div_iff (sub_ne_zero.mpr htm.ne')] at hmv
    nlinarith [sub_pos.mpr htm]
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hmx
    (hf.continuousOn.mono fun y hy ↦ by simp [hbm.trans_le hy.1, hy.2.trans_lt hx₀.2])
    fun y hy ↦ (hf.differentiableAt (by simp [hbm.trans hy.1, hy.2.trans hx₀.2])).hasDerivAt
  have hc' : c ∈ openInterval (b₀ : WithBot ℝ) a := by
    simp [hbm.trans hc.1, hc.2.trans hx₀.2]
  have hdc := hf.strictMonoOn_deriv hc' hx₀' hc.2
  rw [eq_div_iff (sub_ne_zero.mpr hmx.ne')] at hmv
  nlinarith [sub_pos.mpr hmx]

/-! ### 3. Tangent Lines and Bounds (`prop:y<0`, `prop:y>f(x)`, `cor:convex-extension`) -/

/-- Horizontal endpoint tangent line `y = 0`. -/
def horizTangentLine : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}

/-- Vertical limiting right-endpoint tangent line `x = a`. -/
def vertTangentLine (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = a}

/-- Tangent line to the graph of `f` at `x₀`. -/
noncomputable def graphTangentLine (f : ℝ → ℝ) (x₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = f x₀ + deriv f x₀ * (p 0 - x₀)}

@[simp] theorem mem_horizTangentLine_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizTangentLine ↔ p 1 = 0 := by rfl

@[simp] theorem mem_vertTangentLine_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vertTangentLine a ↔ p 0 = a := by rfl

@[simp] theorem mem_graphTangentLine_iff {f : ℝ → ℝ} {x₀ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ graphTangentLine f x₀ ↔ p 1 = f x₀ + deriv f x₀ * (p 0 - x₀) := by rfl

/-- Set of tangent lines to the graph of `f` (including the horizontal tangent at finite `b` and
vertical limiting tangent at `a`) passing through `q`. -/
noncomputable def tangentLinesThrough (b : WithBot ℝ) (a : ℝ) (f : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {L | q ∈ L ∧ ((b ≠ ⊥ ∧ L = horizTangentLine) ∨ L = vertTangentLine a ∨
    ∃ x₀ ∈ openInterval b a, L = graphTangentLine f x₀)}

/-- Definitional unfolding of `tangentLinesThrough`. -/
theorem tangentLinesThrough_def (b : WithBot ℝ) (a : ℝ) (f : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    tangentLinesThrough b a f q =
      {L | q ∈ L ∧ ((b ≠ ⊥ ∧ L = horizTangentLine) ∨ L = vertTangentLine a ∨
        ∃ x₀ ∈ openInterval b a, L = graphTangentLine f x₀)} := by rfl

@[simp]
theorem mem_tangentLinesThrough_iff {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {L : Set (EuclideanSpace ℝ (Fin 2))} :
    L ∈ tangentLinesThrough b a f q ↔
      q ∈ L ∧ ((b ≠ ⊥ ∧ L = horizTangentLine) ∨ L = vertTangentLine a ∨
        ∃ x₀ ∈ openInterval b a, L = graphTangentLine f x₀) := by rfl

/-- Any interior graph tangent line is distinct from `horizTangentLine`. -/
theorem graphTangentLine_ne_horiz {b : WithBot ℝ} {a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx₀ : x₀ ∈ openInterval b a) :
    graphTangentLine f x₀ ≠ horizTangentLine := by
  intro heq
  have hp : vec2 x₀ (f x₀) ∈ graphTangentLine f x₀ := by simp
  rw [heq, mem_horizTangentLine_iff, vec2_one] at hp
  exact (hf.pos hx₀).ne' hp

/-- Any graph tangent line is distinct from `vertTangentLine a`. -/
theorem graphTangentLine_ne_vert (a x₀ : ℝ) (f : ℝ → ℝ) :
    graphTangentLine f x₀ ≠ vertTangentLine a := by
  intro f_ne
  have hp : vec2 (a + 1) (f x₀ + deriv f x₀ * (a + 1 - x₀)) ∈ graphTangentLine f x₀ := by simp
  rw [f_ne, mem_vertTangentLine_iff, vec2_zero] at hp
  linarith

/-- `horizTangentLine` and `vertTangentLine a` are distinct. -/
theorem horiz_ne_vert (a : ℝ) : horizTangentLine ≠ vertTangentLine a := by
  intro heq
  have hp : vec2 (a + 1) 0 ∈ horizTangentLine := by simp
  rw [heq, mem_vertTangentLine_iff, vec2_zero] at hp
  linarith

/-- `graphTangentLine f` is injective on `openInterval b a`. -/
theorem graphTangentLine_injOn {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) :
    (openInterval b a).InjOn (graphTangentLine f) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hp0 : vec2 x₁ (f x₁) ∈ graphTangentLine f x₂ := by rw [← heq]; simp
  have hp1 : vec2 (x₁ + 1) (f x₁ + deriv f x₁) ∈ graphTangentLine f x₂ := by rw [← heq]; simp
  simp only [mem_graphTangentLine_iff, vec2_zero, vec2_one] at hp0 hp1
  exact hf.strictMonoOn_deriv.injOn hx₁ hx₂ (by linarith)

/-- Proposition 3.3 (`prop:y<0`), first assertion: if `q_y < 0`, at most one tangent line to the
graph of `f` passes through `q`. -/
theorem tangentLines_ncard_le_one_of_y_neg {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f) (hqy : q 1 < 0) :
    (tangentLinesThrough b a f q).ncard ≤ 1 := by
  have hsub : (tangentLinesThrough b a f q).Subsingleton := by
    intro L₁ hL₁ L₂ hL₂
    rcases hL₁ with ⟨hq₁, (⟨_, rfl⟩ | rfl | ⟨x₁, hx₁, rfl⟩)⟩
    · simp only [mem_horizTangentLine_iff] at hq₁; linarith
    · rcases hL₂ with ⟨hq₂, (⟨_, rfl⟩ | rfl | ⟨x₂, hx₂, rfl⟩)⟩
      · simp only [mem_horizTangentLine_iff] at hq₂; linarith
      · rfl
      · simp only [mem_vertTangentLine_iff] at hq₁
        simp only [mem_graphTangentLine_iff, hq₁] at hq₂
        have hpos : 0 < f x₂ + deriv f x₂ * (a - x₂) :=
          add_pos (hf.pos hx₂) (mul_pos (hf.2.2.1 x₂ hx₂) (sub_pos.mpr hx₂.2))
        linarith
    · rcases hL₂ with ⟨hq₂, (⟨_, rfl⟩ | rfl | ⟨x₂, hx₂, rfl⟩)⟩
      · simp only [mem_horizTangentLine_iff] at hq₂; linarith
      · simp only [mem_vertTangentLine_iff] at hq₂
        simp only [mem_graphTangentLine_iff, hq₂] at hq₁
        have hpos : 0 < f x₁ + deriv f x₁ * (a - x₁) :=
          add_pos (hf.pos hx₁) (mul_pos (hf.2.2.1 x₁ hx₁) (sub_pos.mpr hx₁.2))
        linarith
      · suffices h_eq : x₁ = x₂ by subst h_eq; rfl
        by_contra hne
        wlog hlt : x₁ < x₂ generalizing x₁ x₂
        · exact this x₂ hx₂ hq₂ x₁ hx₁ hq₁ (Ne.symm hne)
            ((lt_or_gt_of_ne hne).resolve_left hlt)
        simp only [mem_graphTangentLine_iff] at hq₁ hq₂
        have h1 : f x₁ + deriv f x₁ * (x₂ - x₁) < f x₂ := tangent_strict_ineq hf hx₁ hx₂ hlt.ne
        have h2 : f x₂ + deriv f x₂ * (x₁ - x₂) < f x₁ := tangent_strict_ineq hf hx₂ hx₁ hlt.ne'
        have hd1 : 0 < deriv f x₁ := hf.2.2.1 x₁ hx₁
        have hdiff_d : 0 < deriv f x₂ - deriv f x₁ :=
          sub_pos.mpr (hf.strictMonoOn_deriv hx₁ hx₂ hlt)
        have hmul : (deriv f x₂ - deriv f x₁) * q 1 =
            deriv f x₁ * (deriv f x₂ * (x₂ - x₁) - (f x₂ - f x₁)) +
              (deriv f x₂ - deriv f x₁) * f x₁ := by
          linear_combination deriv f x₂ * hq₁ - deriv f x₁ * hq₂
        have hrhs : 0 < deriv f x₁ * (deriv f x₂ * (x₂ - x₁) - (f x₂ - f x₁)) +
            (deriv f x₂ - deriv f x₁) * f x₁ :=
          add_pos (mul_pos hd1 (by linarith)) (mul_pos hdiff_d (hf.pos hx₁))
        have hlhs : (deriv f x₂ - deriv f x₁) * q 1 < 0 := mul_neg_of_pos_of_neg hdiff_d hqy
        linarith
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- Proposition 3.3 (`prop:y<0`), second assertion: if `q_x > a` and `q_y < 0`, no tangent line
passes through `q`. -/
theorem tangentLines_eq_empty_of_x_gt_and_y_neg {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f)
    (hqx : a < q 0) (hqy : q 1 < 0) :
    tangentLinesThrough b a f q = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro L ⟨hq, (⟨_, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
  · simp only [mem_horizTangentLine_iff] at hq; linarith
  · simp only [mem_vertTangentLine_iff] at hq; linarith
  · simp only [mem_graphTangentLine_iff] at hq
    have hpos : 0 < f x₀ + deriv f x₀ * (q 0 - x₀) :=
      add_pos (hf.pos hx₀) (mul_pos (hf.2.2.1 x₀ hx₀) (sub_pos.mpr (hx₀.2.trans hqx)))
    linarith

/-- Proposition 3.4 (`prop:y>f(x)`): if `q_x ∈ [b, a)` and `q_y > evalExt b f q_x`, no tangent line
to the graph of `f` passes through `q`. -/
theorem tangentLines_eq_empty_of_above_graph {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f)
    (hqx_lo : b ≤ (q 0 : WithBot ℝ)) (hqx_hi : q 0 < a) (hqy : evalExt b f (q 0) < q 1) :
    tangentLinesThrough b a f q = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro L ⟨hq, (⟨hb, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
  · simp only [mem_horizTangentLine_iff] at hq
    cases b with
    | bot => exact hb rfl
    | coe b₀ =>
      rw [evalExt_coe] at hqy
      by_cases hle : q 0 ≤ b₀
      · rw [convexExtension_of_le f hle] at hqy; linarith
      · rw [convexExtension_of_lt f (lt_of_not_ge hle)] at hqy
        have hmem : q 0 ∈ openInterval (b₀ : WithBot ℝ) a := by
          simp [lt_of_not_ge hle, hqx_hi]
        linarith [hf.pos hmem]
  · simp only [mem_vertTangentLine_iff] at hq; linarith
  · simp only [mem_graphTangentLine_iff] at hq
    cases b with
    | bot =>
      rw [evalExt_bot] at hqy
      have hq_mem : q 0 ∈ openInterval ⊥ a := by simpa using hqx_hi
      by_cases hxeq : q 0 = x₀
      · subst hxeq; linarith
      · have hineq := tangent_strict_ineq hf hx₀ hq_mem (Ne.symm hxeq)
        linarith
    | coe b₀ =>
      rw [WithBot.coe_le_coe] at hqx_lo
      rw [evalExt_coe] at hqy
      rcases eq_or_lt_of_le hqx_lo with hqb₀ | hltb₀
      · rw [convexExtension_of_le f hqb₀.symm.le] at hqy
        have hlt := finite_left_tangent_lt_zero hf (by simpa using hx₀)
        rw [← hqb₀] at hq
        linarith
      · rw [convexExtension_of_lt f hltb₀] at hqy
        have hq_mem : q 0 ∈ openInterval (b₀ : WithBot ℝ) a := by simp [hltb₀, hqx_hi]
        by_cases hxeq : q 0 = x₀
        · subst hxeq; linarith
        · have hineq := tangent_strict_ineq hf hx₀ hq_mem (Ne.symm hxeq)
          linarith

/-- Derivative of `convexExtension b₀ f` on `(-∞, a)`. -/
theorem hasDerivAt_convexExtension {b₀ a x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph (b₀ : WithBot ℝ) a f) (hx : x < a) :
    HasDerivAt (convexExtension b₀ f) (if x ≤ b₀ then 0 else deriv f x) x := by
  rcases lt_trichotomy x b₀ with hlt | rfl | hgt
  · rw [show (if x ≤ b₀ then 0 else deriv f x) = 0 from by
      split_ifs with hneg
      · rfl
      · exact absurd hlt.le hneg]
    have hev : convexExtension b₀ f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_nhds_iff.mpr ⟨Set.Iio b₀, fun y hy ↦
        convexExtension_of_le f (le_of_lt hy), isOpen_Iio, hlt⟩] with y hy
      exact hy
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev
  · rw [show (if x ≤ x then 0 else deriv f x) = 0 from by
      split_ifs with hneg
      · rfl
      · exact absurd le_rfl hneg]
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    have hlim_df : Tendsto (deriv f) (𝓝[>] x) (𝓝 0) := by simpa using hf.2.2.2.2.2.1
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim_df.eventually (Metric.ball_mem_nhds 0 hε)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ (a - x), lt_min hδ (sub_pos.mpr hx), fun t ht htx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    by_cases hle : x + t ≤ x
    · simp only [convexExtension_of_le f hle, convexExtension_of_le f le_rfl, sub_self,
        smul_zero, dist_zero_right, norm_zero, hε]
    · push Not at hle
      have ht_pos : 0 < t := by linarith
      have hxt_mem : x + t ∈ Set.Ioo x a :=
        ⟨hle, by linarith [(abs_lt.mp ht).2, min_le_right δ (a - x)]⟩
      have hfx_pos : 0 < f (x + t) := hf.pos (by simpa using hxt_mem)
      have hfx_lt := finite_left_tangent_lt_zero hf hxt_mem
      have hd_bound : ‖deriv f (x + t)‖ < ε := by
        have hball := hδ_prop ?_ hle
        · simpa [Real.dist_eq] using hball
        · rw [Real.dist_eq, add_sub_cancel_left]
          exact ht.trans_le (min_le_left δ (a - x))
      rw [Real.norm_eq_abs, abs_of_pos (hf.2.2.1 (x + t) (by simpa using hxt_mem))] at hd_bound
      simp only [convexExtension_of_lt f hle, convexExtension_of_le f le_rfl, sub_zero,
        smul_eq_mul, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht_pos,
        abs_of_pos hfx_pos]
      have hlt_eps : t⁻¹ * f (x + t) < deriv f (x + t) := by
        rw [inv_mul_lt_iff₀ ht_pos]; simpa [add_sub_cancel_left, mul_comm] using hfx_lt
      exact hlt_eps.trans hd_bound
  · rw [show (if x ≤ b₀ then 0 else deriv f x) = deriv f x from by
      split_ifs with hle
      · exact absurd hgt (not_lt.mpr hle)
      · rfl]
    have hx_mem : x ∈ openInterval (b₀ : WithBot ℝ) a := by simp [hgt, hx]
    have hev : convexExtension b₀ f =ᶠ[𝓝 x] f := by
      filter_upwards [eventually_nhds_iff.mpr ⟨Set.Ioi b₀, fun y hy ↦
        convexExtension_of_lt f hy, isOpen_Ioi, hgt⟩] with y hy
      exact hy
    exact (hf.differentiableAt hx_mem).hasDerivAt.congr_of_eventuallyEq hev

/-- Corollary 3.5 (`cor:convex-extension`), part 1: when `b = b₀` is finite, `F` is convex on
`(-∞, a)`. -/
theorem convexOn_convexExtension {b₀ a : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph (b₀ : WithBot ℝ) a f) :
    ConvexOn ℝ (Set.Iio a) (convexExtension b₀ f) := by
  have hderiv : ∀ x ∈ Set.Iio a,
      HasDerivAt (convexExtension b₀ f) (if x ≤ b₀ then 0 else deriv f x) x :=
    fun x hx ↦ hasDerivAt_convexExtension hf hx
  have hcont : ContinuousOn (convexExtension b₀ f) (Set.Iio a) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (convexExtension b₀ f) (interior (Set.Iio a)) := by
    rw [interior_Iio]; exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (convexExtension b₀ f)) (interior (Set.Iio a)) := by
    rw [interior_Iio]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    split_ifs with hxb hyb hyb
    · exact le_rfl
    · exact (hf.2.2.1 y (by simp [lt_of_not_ge hyb, mem_Iio.mp hy])).le
    · exfalso; exact hxb (hxy.trans hyb)
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact (hf.strictMonoOn_deriv (by simp [lt_of_not_ge hxb, mem_Iio.mp hx])
          (by simp [lt_of_not_ge hyb, mem_Iio.mp hy]) hlt).le
  exact hmono.convexOn_of_deriv (convex_Iio a) hcont hdiff

/-- Corollary 3.5 (`cor:convex-extension`), part 2: if `q_x < a` and `q_y > F(q_x)`, no tangent
line passes through `q`. -/
theorem tangentLines_eq_empty_of_lt_a_above_ext {b₀ a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph (b₀ : WithBot ℝ) a f)
    (hqx : q 0 < a) (hqy : convexExtension b₀ f (q 0) < q 1) :
    tangentLinesThrough (b₀ : WithBot ℝ) a f q = ∅ := by
  by_cases hle : b₀ ≤ q 0
  · exact tangentLines_eq_empty_of_above_graph hf (WithBot.coe_le_coe.mpr hle) hqx
      (by simpa [evalExt_coe] using hqy)
  · push Not at hle
    rw [convexExtension_of_le f hle.le] at hqy
    rw [eq_empty_iff_forall_notMem]
    rintro L ⟨hq, (⟨_, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
    · simp only [mem_horizTangentLine_iff] at hq; linarith
    · simp only [mem_vertTangentLine_iff] at hq; linarith
    · simp only [mem_graphTangentLine_iff] at hq
      have hx₀' : x₀ ∈ Set.Ioo b₀ a := by simpa using hx₀
      have h1 := finite_left_tangent_lt_zero hf hx₀'
      have h2 : deriv f x₀ * (q 0 - x₀) < deriv f x₀ * (b₀ - x₀) :=
        mul_lt_mul_of_pos_left (by linarith) (hf.2.2.1 x₀ hx₀)
      linarith

end Papers.arxiv_2609_10179
