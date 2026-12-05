module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.Foundations.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2601_01649.ProbabilityTools
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness, Polyak–Łojasiewicz Condition, and AUC Minimax Reformulation

This module establishes the first-order convex/smooth optimization primitives and AUC minimax
formulation from Sections 3–4 of `arXiv:2601.01649`:

1. `IsSmooth L f`: `L`-smoothness (differentiability + `L`-Lipschitz gradient), yielding the
   descent lemma, weak convexity lower bound, Nesterov gradient-suboptimality bound (Theorem 2.1.5),
   and proximal quadratic regularization (`IsSmooth.strongConvexOn_prox` and `IsSmooth.add_prox`).
2. `SatisfiesPLOn` / `SatisfiesPL`: Polyak–Łojasiewicz (PL) condition on a set or globally.
3. Two sharp global-hypothesis impossibility theorems (backing `README.md`
   `## Formalization Notes`):
   - `not_bdd_gradient_of_strongConvexOn`: a differentiable `m`-strongly convex function (`m > 0`)
     on a nontrivial Hilbert space cannot have a globally bounded gradient.
   - `eq_const_of_isSmooth_bdd_gradient_satisfiesPL`: an `L`-smooth function with globally bounded
     gradient satisfying the global `μ`-PL condition (`μ > 0`) is necessarily constant.
4. `aucSquaredSurrogate`, `aucMinimaxSample`, `aucMinimaxObj`, and the Ying et al. (2016)
   minimax saddle-point equivalence (`aucMinimaxObj_saddle_eq_squared` and
   `aucMinimaxObj_strongConcave`).

## Main definitions

* `Papers.arxiv_2601_01649.IsSmooth`: `L`-smoothness on a real Hilbert space.
* `Papers.arxiv_2601_01649.SatisfiesPLOn`, `Papers.arxiv_2601_01649.SatisfiesPL`:
  Polyak–Łojasiewicz condition.
* `Papers.arxiv_2601_01649.aucSquaredSurrogate`, `Papers.arxiv_2601_01649.aucMinimaxSample`,
  `Papers.arxiv_2601_01649.aucMinimaxObj`: squared AUC surrogate and minimax objective.

## Main results

* `Papers.arxiv_2601_01649.IsSmooth.descent_le`, `IsSmooth.le_descent`,
  `IsSmooth.norm_gradient_sq_le`, `IsSmooth.strongConvexOn_prox`, `IsSmooth.add_prox`.
* `Papers.arxiv_2601_01649.not_bdd_gradient_of_strongConvexOn`.
* `Papers.arxiv_2601_01649.eq_const_of_isSmooth_bdd_gradient_satisfiesPL`.
* `Papers.arxiv_2601_01649.aucMinimaxObj_strongConcave`,
  `Papers.arxiv_2601_01649.aucMinimaxObj_saddle_eq_squared`.
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace

section SmoothAndPL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient rule for negation. -/
theorem hasGradientAt_neg {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) :
    HasGradientAt (fun u => -f u) (-g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact hf.hasFDerivAt.neg

/-- Gradient rule for addition. -/
theorem hasGradientAt_add {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (hf₁ : HasGradientAt f₁ g₁ x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun u => f₁ u + f₂ u) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf₁.hasFDerivAt.add hf₂.hasFDerivAt

/-- Gradient rule for scalar multiplication by a constant. -/
theorem hasGradientAt_const_mul {f : E → ℝ} {g x : E} (c : ℝ) (hf : HasGradientAt f g x) :
    HasGradientAt (fun u => c * f u) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.const_mul c

/-- Gradient rule for finite sums. -/
theorem hasGradientAt_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {g : ι → E} {x : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt

/-- A differentiable function `f : E → ℝ` is `L`-smooth if its gradient `∇ f` is `L`-Lipschitz
(Section 3, `main.tex:706`). -/
def IsSmooth (L : NNReal) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ LipschitzWith L (gradient f)

/-- Constructor for `IsSmooth L f`. -/
theorem isSmooth_mk {L : NNReal} {f : E → ℝ} (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) : IsSmooth L f :=
  ⟨hd, hlip⟩

/-- Congruence of `IsSmooth L` under pointwise equality. -/
theorem IsSmooth.congr {L : NNReal} {f g : E → ℝ} (hf : IsSmooth L f) (h : ∀ x, f x = g x) :
    IsSmooth L g := by
  have hfg : f = g := funext h
  exact hfg ▸ hf

/-- Differentiability projection of `IsSmooth`. -/
theorem IsSmooth.differentiable {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) :
    Differentiable ℝ f := hf.1

/-- Gradient Lipschitzness projection of `IsSmooth`. -/
theorem IsSmooth.lipschitzWith_gradient {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) :
    LipschitzWith L (gradient f) := hf.2

/-- Pointwise `HasGradientAt` for an `L`-smooth function. -/
theorem IsSmooth.hasGradientAt {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (x : E) :
    HasGradientAt f (gradient f x) x :=
  (hf.1 x).hasGradientAt

/-- Gradient norm-difference bound for an `L`-smooth function. -/
theorem IsSmooth.norm_gradient_sub_le {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  simpa only [dist_eq_norm] using hf.2.dist_le_mul x y

/-- Smoothness descent upper bound:
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) ‖y - x‖²`. -/
theorem IsSmooth.descent_le {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let f' : E → E →L[ℝ] ℝ := fun u => InnerProductSpace.toDual ℝ E (gradient f u)
  have hdf : ∀ u, HasFDerivAt f (f' u) u := fun u => (hf.hasGradientAt u).hasFDerivAt
  have hlip : LipschitzWith L f' := LipschitzWith.of_dist_le_mul fun u v => by
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm : ‖f' u - f' v‖ = ‖gradient f u - gradient f v‖ := by
      change ‖(InnerProductSpace.toDual ℝ E) (gradient f u) -
        (InnerProductSpace.toDual ℝ E) (gradient f v)‖ = _
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact hf.norm_gradient_sub_le u v
  have h := image_le_of_lipschitzWith_hasFDerivAt hdf hlip x y
  simpa only [f', InnerProductSpace.toDual_apply_apply] using h

/-- Negation preserves `L`-smoothness. -/
theorem IsSmooth.neg {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) :
    IsSmooth L (fun x => -f x) := by
  refine ⟨hf.1.neg, ?_⟩
  have hgrad : gradient (fun x => -f x) = fun x => -gradient f x := by
    ext x
    exact (hasGradientAt_neg (hf.hasGradientAt x)).gradient
  rw [hgrad]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm, neg_sub_neg, norm_sub_rev] using hf.norm_gradient_sub_le x y

/-- Smoothness quadratic lower bound (`L`-weak convexity):
`f x + ⟪∇ f x, y - x⟫ - (L / 2) ‖y - x‖² ≤ f y`. -/
theorem IsSmooth.le_descent {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (x y : E) :
    f x + ⟪gradient f x, y - x⟫ - (L : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := hf.neg.descent_le x y
  have hgrad : gradient (fun u => -f u) x = -gradient f x :=
    (hasGradientAt_neg (hf.hasGradientAt x)).gradient
  rw [hgrad, inner_neg_left] at h
  linarith

/-- Nesterov's self-boundedness inequality (Theorem 2.1.5 of Nesterov 2004, cited at
`main.tex:1729`): for an `L`-smooth function bounded below by `m`,
`‖∇ f x‖² ≤ 2 L (f x - m)`. -/
theorem IsSmooth.norm_gradient_sq_le {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f)
    {m : ℝ} (hm : ∀ x, m ≤ f x) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - m) := by
  let g : E → ℝ := fun u => f u - m
  let f' : E → E →L[ℝ] ℝ := fun u => InnerProductSpace.toDual ℝ E (gradient f u)
  have hdg : ∀ u, HasFDerivAt g (f' u) u := fun u =>
    ((hf.hasGradientAt u).hasFDerivAt).sub_const m
  have hlip : LipschitzWith L f' := LipschitzWith.of_dist_le_mul fun u v => by
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm : ‖f' u - f' v‖ = ‖gradient f u - gradient f v‖ := by
      change ‖(InnerProductSpace.toDual ℝ E) (gradient f u) -
        (InnerProductSpace.toDual ℝ E) (gradient f v)‖ = _
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact hf.norm_gradient_sub_le u v
  have hg0 : ∀ u, 0 ≤ g u := fun u => sub_nonneg.mpr (hm u)
  have h := norm_sq_le_of_lipschitzWith_hasFDerivAt hdg hlip hg0 x
  have hnorm : ‖f' x‖ = ‖gradient f x‖ := (InnerProductSpace.toDual ℝ E).norm_map (gradient f x)
  rw [hnorm] at h
  exact h

/-- Gradient of the proximal quadratic term `(γ / 2) ‖x - x₀‖²`. -/
theorem hasGradientAt_half_mul_norm_sub_sq (γ : ℝ) (x₀ x : E) :
    HasGradientAt (fun u => (γ / 2) * ‖u - x₀‖ ^ 2) (γ • (x - x₀)) x := by
  have hsub : HasFDerivAt (fun u : E => u - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hinner : HasFDerivAt (fun u : E => ⟪u - x₀, u - x₀⟫)
      ((InnerProductSpace.toDual ℝ E (x - x₀)) + (InnerProductSpace.toDual ℝ E (x - x₀))) x := by
    have h := hsub.inner ℝ hsub
    convert h using 1
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hasGradientAt_iff_hasFDerivAt]
  simp_rw [← real_inner_self_eq_norm_sq]
  have hmul := hinner.const_mul (γ / 2)
  convert hmul using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
    smul_eq_mul, real_inner_smul_left]
  ring

/-- Gradient of `f u + (γ / 2) ‖u - x₀‖²`. -/
theorem gradient_add_prox {f : E → ℝ} (hf : Differentiable ℝ f) (γ : ℝ) (x₀ x : E) :
    gradient (fun u => f u + (γ / 2) * ‖u - x₀‖ ^ 2) x = gradient f x + γ • (x - x₀) :=
  (hasGradientAt_add (hf x).hasGradientAt (hasGradientAt_half_mul_norm_sub_sq γ x₀ x)).gradient

/-- Adding a proximal quadratic `(γ / 2) ‖u - x₀‖²` increases smoothness from `L` to `L + γ`. -/
theorem IsSmooth.add_prox {L γ : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (x₀ : E) :
    IsSmooth (L + γ) (fun u => f u + ((γ : ℝ) / 2) * ‖u - x₀‖ ^ 2) := by
  have hgrad : ∀ x, HasGradientAt (fun u => f u + ((γ : ℝ) / 2) * ‖u - x₀‖ ^ 2)
      (gradient f x + (γ : ℝ) • (x - x₀)) x :=
    fun x => hasGradientAt_add (hf.hasGradientAt x) (hasGradientAt_half_mul_norm_sub_sq γ x₀ x)
  refine ⟨fun x => (hgrad x).differentiableAt, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, (hgrad x).gradient, (hgrad y).gradient]
  have hsub : (gradient f x + (γ : ℝ) • (x - x₀)) - (gradient f y + (γ : ℝ) • (y - x₀)) =
      (gradient f x - gradient f y) + (γ : ℝ) • (x - y) := by
    have hxy : (γ : ℝ) • (x - x₀) - (γ : ℝ) • (y - x₀) = (γ : ℝ) • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    calc (gradient f x + (γ : ℝ) • (x - x₀)) - (gradient f y + (γ : ℝ) • (y - x₀))
        = (gradient f x - gradient f y) + ((γ : ℝ) • (x - x₀) - (γ : ℝ) • (y - x₀)) := by abel
      _ = (gradient f x - gradient f y) + (γ : ℝ) • (x - y) := by rw [hxy]
  rw [hsub]
  calc ‖(gradient f x - gradient f y) + (γ : ℝ) • (x - y)‖
      ≤ ‖gradient f x - gradient f y‖ + ‖(γ : ℝ) • (x - y)‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖x - y‖ + (γ : ℝ) * ‖x - y‖ := by
      gcongr
      · exact hf.norm_gradient_sub_le x y
      · rw [norm_smul, Real.norm_of_nonneg γ.coe_nonneg]
    _ = ((L + γ : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- An `L`-smooth function is `L`-weakly convex: `x ↦ f x + (L / 2) ‖x‖²` is convex on `univ`. -/
theorem IsSmooth.weaklyConvex {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) :
    ConvexOn ℝ Set.univ (fun x => f x + ((L : ℝ) / 2) * ‖x‖ ^ 2) := by
  refine convexOn_of_forall_add_inner_le convex_univ
    (g := fun x => gradient f x + (L : ℝ) • x) fun x _ y _ => ?_
  have hlow := hf.le_descent x y
  have hquad : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner : ⟪gradient f x + (L : ℝ) • x, y - x⟫ =
      ⟪gradient f x, y - x⟫ + (L : ℝ) * (⟪x, y⟫ - ‖x‖ ^ 2) := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_right (x := x), real_inner_self_eq_norm_sq]
  have hident : (L : ℝ) / 2 * ‖y‖ ^ 2 - (L : ℝ) / 2 * ‖x‖ ^ 2 -
      (L : ℝ) * (⟪x, y⟫ - ‖x‖ ^ 2) = (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
    rw [hquad]; ring
  rw [hinner]
  linarith

/-- With `γ = 2 L`, proximal regularization `u ↦ f u + L ‖u - x₀‖²` of an `L`-smooth function is
`L`-strongly convex (Remark after Assumption 1, `main.tex:798-799`). -/
theorem IsSmooth.strongConvexOn_prox {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (x₀ : E) :
    StrongConvexOn Set.univ (L : ℝ) (fun u => f u + (L : ℝ) * ‖u - x₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hrewrite : (fun u => f u + (L : ℝ) * ‖u - x₀‖ ^ 2 - (L : ℝ) / 2 * ‖u‖ ^ 2) =
      (fun u => f u + (L : ℝ) / 2 * ‖u‖ ^ 2) +
      (fun u => -(2 * (L : ℝ)) * ⟪x₀, u⟫ + (L : ℝ) * ‖x₀‖ ^ 2) := by
    ext u
    simp only [Pi.add_apply]
    have hsq : ‖u - x₀‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪x₀, u⟫ + ‖x₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hsq]
    ring
  rw [hrewrite]
  refine hf.weaklyConvex.add ?_
  refine convexOn_of_forall_add_inner_le convex_univ (g := fun _ => (-(2 * (L : ℝ))) • x₀) ?_
  intro x _ y _
  rw [real_inner_smul_left, inner_sub_right]
  linarith

/-- Nonnegative scalar multiple of an `L`-smooth function is `(c * L)`-smooth. -/
theorem IsSmooth.const_mul {L : NNReal} {f : E → ℝ} (hf : IsSmooth L f) (c : NNReal) :
    IsSmooth (c * L) (fun x => (c : ℝ) * f x) := by
  have hgrad : ∀ x, HasGradientAt (fun u => (c : ℝ) * f u) ((c : ℝ) • gradient f x) x :=
    fun x => hasGradientAt_const_mul (c : ℝ) (hf.hasGradientAt x)
  refine ⟨fun x => (hgrad x).differentiableAt, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, (hgrad x).gradient, (hgrad y).gradient, ← smul_sub, norm_smul,
    Real.norm_of_nonneg c.coe_nonneg]
  calc (c : ℝ) * ‖gradient f x - gradient f y‖
      ≤ (c : ℝ) * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hf.norm_gradient_sub_le x y) c.coe_nonneg
    _ = ((c * L : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- Finite average of `L`-smooth functions is `L`-smooth. -/
theorem isSmooth_avg {ι : Type*} [Fintype ι] [Nonempty ι] {L : NNReal}
    {f : ι → E → ℝ} (hf : ∀ i, IsSmooth L (f i)) :
    IsSmooth L (fun x => ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, f i x) := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hgrad : ∀ x, HasGradientAt (fun u => ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, f i u)
      (((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, gradient (f i) x) x := fun x =>
    hasGradientAt_const_mul ((Fintype.card ι : ℝ)⁻¹)
      (hasGradientAt_sum Finset.univ fun i _ => (hf i).hasGradientAt x)
  refine ⟨fun x => (hgrad x).differentiableAt, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, (hgrad x).gradient, (hgrad y).gradient, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc ((Fintype.card ι : ℝ)⁻¹) * ‖∑ i : ι, (gradient (f i) x - gradient (f i) y)‖
      ≤ ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, ‖gradient (f i) x - gradient (f i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((Fintype.card ι : ℝ)⁻¹) * ∑ _i : ι, ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => (hf i).norm_gradient_sub_le x y)
          (inv_nonneg.mpr hpos.le)
    _ = (L : ℝ) * ‖x - y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- The Polyak–Łojasiewicz (`μ`-PL) condition on a set `S`:
`μ (f x - fStar) ≤ (1 / 2) ‖∇ f x‖²` for all `x ∈ S`. -/
def SatisfiesPLOn (S : Set E) (μ : ℝ) (f : E → ℝ) (fStar : ℝ) : Prop :=
  ∀ x ∈ S, μ * (f x - fStar) ≤ (1 / 2) * ‖gradient f x‖ ^ 2

/-- Characterization of `SatisfiesPLOn`. -/
theorem satisfiesPLOn_iff {S : Set E} {μ : ℝ} {f : E → ℝ} {fStar : ℝ} :
    SatisfiesPLOn S μ f fStar ↔ ∀ x ∈ S, μ * (f x - fStar) ≤ (1 / 2) * ‖gradient f x‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `SatisfiesPLOn`. -/
theorem SatisfiesPLOn.apply {S : Set E} {μ : ℝ} {f : E → ℝ} {fStar : ℝ}
    (h : SatisfiesPLOn S μ f fStar) {x : E} (hx : x ∈ S) :
    μ * (f x - fStar) ≤ (1 / 2) * ‖gradient f x‖ ^ 2 :=
  h x hx

/-- Global Polyak–Łojasiewicz (`μ`-PL) condition on `E` (Assumption 1(ii), `main.tex:786`). -/
def SatisfiesPL (μ : ℝ) (f : E → ℝ) (fStar : ℝ) : Prop :=
  SatisfiesPLOn Set.univ μ f fStar

/-- Characterization of global `SatisfiesPL`. -/
theorem satisfiesPL_iff {μ : ℝ} {f : E → ℝ} {fStar : ℝ} :
    SatisfiesPL μ f fStar ↔ ∀ x : E, μ * (f x - fStar) ≤ (1 / 2) * ‖gradient f x‖ ^ 2 := by
  simp only [SatisfiesPL, SatisfiesPLOn, Set.mem_univ, forall_true_left]

/-- Pointwise evaluation of global `SatisfiesPL`. -/
theorem SatisfiesPL.apply {μ : ℝ} {f : E → ℝ} {fStar : ℝ}
    (h : SatisfiesPL μ f fStar) (x : E) :
    μ * (f x - fStar) ≤ (1 / 2) * ‖gradient f x‖ ^ 2 :=
  h x (Set.mem_univ x)

/-- For any non-constant `L`-smooth function satisfying global `μ`-PL, we have `μ ≤ L`. -/
theorem pl_le_smooth {L : NNReal} {μ fStar : ℝ} {f : E → ℝ}
    (hf : IsSmooth L f) (hm : ∀ x, fStar ≤ f x) (hpl : SatisfiesPL μ f fStar)
    {x₀ : E} (hx₀ : fStar < f x₀) :
    μ ≤ (L : ℝ) := by
  have h1 := hpl x₀ (Set.mem_univ x₀)
  have h2 := hf.norm_gradient_sq_le hm x₀
  have hpos : 0 < f x₀ - fStar := sub_pos.mpr hx₀
  nlinarith

/-- **Global bounded-gradient impossibility for strongly convex functions**:
On any nontrivial real Hilbert space `E`, no differentiable `m`-strongly convex function (`m > 0`)
can have globally bounded gradient norm `‖∇ f x‖² ≤ G²`. This witnesses that Assumption 1(iv)
(`main.tex:787`) must be interpreted along bounded trajectories / on compact domains rather than
globally on `ℝ^{d+2}`. -/
theorem not_bdd_gradient_of_strongConvexOn [Nontrivial E] {m : ℝ} (hm : 0 < m)
    {f : E → ℝ} (hdf : Differentiable ℝ f) (hsc : StrongConvexOn Set.univ m f) :
    ¬ ∃ G : ℝ, ∀ x : E, ‖gradient f x‖ ^ 2 ≤ G ^ 2 := by
  rintro ⟨G, hG⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hGabs : ∀ x : E, ‖gradient f x‖ ≤ |G| := fun x => by
    have hsq : ‖gradient f x‖ ^ 2 ≤ |G| ^ 2 := by rw [sq_abs]; exact hG x
    nlinarith [norm_nonneg (gradient f x), abs_nonneg G]
  let t : ℝ := (2 * |G| + 1) / (m * ‖u‖)
  have ht : 0 < t := by positivity
  let x : E := t • u
  have h1 := hsc.add_inner_add_le_of_hasGradientAt (Set.mem_univ 0) (Set.mem_univ x)
    (hdf 0).hasGradientAt
  have h2 := hsc.add_inner_add_le_of_hasGradientAt (Set.mem_univ x) (Set.mem_univ 0)
    (hdf x).hasGradientAt
  have hmon : m * ‖x‖ ^ 2 ≤ ⟪gradient f x - gradient f 0, x⟫ := by
    simp only [sub_zero, zero_sub, norm_neg, inner_neg_right] at h1 h2
    rw [inner_sub_left]
    linarith
  have hcs : ⟪gradient f x - gradient f 0, x⟫ ≤ 2 * |G| * ‖x‖ := by
    calc ⟪gradient f x - gradient f 0, x⟫
        ≤ ‖gradient f x - gradient f 0‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖gradient f x‖ + ‖gradient f 0‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg x)
      _ ≤ (|G| + |G|) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (hGabs x) (hGabs 0)) (norm_nonneg x)
      _ = 2 * |G| * ‖x‖ := by ring
  have hxnorm : ‖x‖ = (2 * |G| + 1) / m := by
    simp only [x, norm_smul, Real.norm_of_nonneg ht.le, t]
    field_simp [hm.ne', hunorm.ne']
  have hcontra : m * ‖x‖ ≤ 2 * |G| := by
    have hxpos : 0 < ‖x‖ := by rw [hxnorm]; positivity
    nlinarith [hmon, hcs]
  rw [hxnorm, mul_div_cancel₀ _ hm.ne'] at hcontra
  linarith

/-- **Global Lipschitz + smoothness + global PL impossibility**:
Any `L`-smooth function `f : E → ℝ` bounded below by `fStar` that satisfies BOTH a global gradient
bound `‖∇ f x‖ ≤ B` AND the global `μ`-PL condition (`μ > 0`) on all of `E` is necessarily constant
(`f x = fStar` for all `x`). This witnesses that Theorem 3 (`thm:pairwise_PL`, `main.tex:1048`)
requires PL on a bounded domain / along iterates (or local Lipschitzness of `ψ`) rather than
simultaneous global Lipschitzness and global PL on `ℝ^d`. -/
theorem eq_const_of_isSmooth_bdd_gradient_satisfiesPL {L : NNReal} {μ fStar B : ℝ}
    {f : E → ℝ} (hf : IsSmooth L f) (hm : ∀ x, fStar ≤ f x)
    (hpl : SatisfiesPL μ f fStar) (hμ : 0 < μ)
    (hB : ∀ x, ‖gradient f x‖ ≤ B) :
    ∀ x : E, f x = fStar := by
  intro x₀
  by_contra hne
  have hpos : 0 < f x₀ - fStar := lt_of_le_of_ne (sub_nonneg.mpr (hm x₀)) (sub_ne_zero.mpr hne).symm
  let L1 : ℝ := (L : ℝ) + 1
  have hL1 : 0 < L1 := by positivity
  let step : E → E := fun x => x + L1⁻¹ • gradient f x
  have hstep : ∀ x : E, (1 + μ / L1) * (f x - fStar) ≤ f (step x) - fStar := fun x => by
    have hlow := hf.le_descent x (step x)
    have hdiff : step x - x = L1⁻¹ • gradient f x := by simp only [step, add_sub_cancel_left]
    rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL1.le), mul_pow] at hlow
    have hLle : (L : ℝ) ≤ L1 := by dsimp only [L1]; linarith
    have hcoef : (1 / (2 * L1)) * ‖gradient f x‖ ^ 2 ≤
        L1⁻¹ * ‖gradient f x‖ ^ 2 - (L : ℝ) / 2 * ((L1⁻¹) ^ 2 * ‖gradient f x‖ ^ 2) := by
      have h1 : L1⁻¹ - (L : ℝ) / 2 * (L1⁻¹) ^ 2 = (2 * L1 - (L : ℝ)) / (2 * L1 ^ 2) := by
        field_simp [hL1.ne']
      have h2 : 1 / (2 * L1) = L1 / (2 * L1 ^ 2) := by field_simp [hL1.ne']
      have h3 : 1 / (2 * L1) ≤ L1⁻¹ - (L : ℝ) / 2 * (L1⁻¹) ^ 2 := by
        rw [h1, h2]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      nlinarith [sq_nonneg ‖gradient f x‖]
    have hplx := hpl x (Set.mem_univ x)
    have hinc : (μ / L1) * (f x - fStar) ≤ (1 / (2 * L1)) * ‖gradient f x‖ ^ 2 := by
      have : (μ / L1) * (f x - fStar) = L1⁻¹ * (μ * (f x - fStar)) := by
        rw [div_eq_mul_inv]; ring
      rw [this]
      calc L1⁻¹ * (μ * (f x - fStar))
          ≤ L1⁻¹ * ((1 / 2) * ‖gradient f x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hplx (inv_nonneg.mpr hL1.le)
        _ = (1 / (2 * L1)) * ‖gradient f x‖ ^ 2 := by field_simp [hL1.ne']
    linarith
  have hiter : ∀ n : ℕ, (1 + μ / L1) ^ n * (f x₀ - fStar) ≤ f (step^[n] x₀) - fStar := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_mul, Function.iterate_zero_apply, le_refl]
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc (1 + μ / L1) * (1 + μ / L1) ^ k * (f x₀ - fStar)
          = (1 + μ / L1) * ((1 + μ / L1) ^ k * (f x₀ - fStar)) := by ring
        _ ≤ (1 + μ / L1) * (f (step^[k] x₀) - fStar) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ f (step (step^[k] x₀)) - fStar := hstep _
  have hupper : ∀ x : E, f x - fStar ≤ B ^ 2 / (2 * μ) := fun x => by
    have h1 := hpl x (Set.mem_univ x)
    have h2 : ‖gradient f x‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
    have h3 : μ * (f x - fStar) ≤ (1 / 2) * B ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (μ / L1) ≤ (1 + μ / L1) ^ n := fun n => by
    have hge : (-2 : ℝ) ≤ μ / L1 := by
      have : 0 ≤ μ / L1 := div_nonneg hμ.le hL1.le
      linarith
    have h := one_add_mul_le_pow (a := μ / L1) hge n
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B ^ 2 / (2 * μ) / (f x₀ - fStar)) / (μ / L1))
  have h1 := hiter n
  have h2 := hupper (step^[n] x₀)
  have h3 := hbern n
  have hstep1 : (B ^ 2 / (2 * μ)) / (f x₀ - fStar) < (n : ℝ) * (μ / L1) :=
    (div_lt_iff₀ (by positivity : 0 < μ / L1)).mp hn
  have hstep2 : B ^ 2 / (2 * μ) < (n : ℝ) * (μ / L1) * (f x₀ - fStar) :=
    (div_lt_iff₀ hpos).mp hstep1
  nlinarith

end SmoothAndPL

section AUCMinimaxReformulation

/-- Squared pairwise AUC surrogate loss `ψ(a, b) = (1 - a + b)²` (`main.tex:656, 736`). -/
def aucSquaredSurrogate (a b : ℝ) : ℝ := (1 - a + b) ^ 2

/-- Sample-level minimax AUC objective `F(w, a, b, α; z)` of Ying et al. (2016)
(`main.tex:744-746`), parameterized by positive class prior `p`, prediction score `s = h(w; z)`,
class indicator `isPos` (`true` for `y = 1`, `false` for `y = -1`), and auxiliary variables
`(a, b, α)`. -/
def aucMinimaxSample (p s : ℝ) (isPos : Bool) (a b α : ℝ) : ℝ :=
  if isPos then
    (1 - p) * (s - a) ^ 2 - 2 * (1 + α) * (1 - p) * s - p * (1 - p) * α ^ 2
  else
    p * (s - b) ^ 2 + 2 * (1 + α) * p * s - p * (1 - p) * α ^ 2

/-- Population minimax AUC objective `f(a, b, α) = p 𝔼₊[F|y=1] + (1-p) 𝔼₋[F|y=-1]`
(`main.tex:739-747`) for finite positive/negative datasets `μPos`, `μNeg` and score functions
`sPos`, `sNeg`. -/
noncomputable def aucMinimaxObj {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (p : ℝ) (μPos : PMF Z₁) (μNeg : PMF Z₂) (sPos : Z₁ → ℝ) (sNeg : Z₂ → ℝ)
    (a b α : ℝ) : ℝ :=
  p * pmfExp μPos (fun z => aucMinimaxSample p (sPos z) true a b α) +
  (1 - p) * pmfExp μNeg (fun z' => aucMinimaxSample p (sNeg z') false a b α)

/-- Closed-form variance decomposition of `aucMinimaxObj`. -/
theorem aucMinimaxObj_eq {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (p : ℝ) (μPos : PMF Z₁) (μNeg : PMF Z₂) (sPos : Z₁ → ℝ) (sNeg : Z₂ → ℝ)
    (a b α : ℝ) :
    let mPos := pmfExp μPos sPos
    let mNeg := pmfExp μNeg sNeg
    let vPos := pmfExp μPos (fun z => (sPos z - mPos) ^ 2)
    let vNeg := pmfExp μNeg (fun z' => (sNeg z' - mNeg) ^ 2)
    aucMinimaxObj p μPos μNeg sPos sNeg a b α =
      p * (1 - p) * (vPos + (mPos - a) ^ 2 + vNeg + (mNeg - b) ^ 2 +
        2 * (1 + α) * (mNeg - mPos) - α ^ 2) := by
  intro mPos mNeg vPos vNeg
  have hpos_sq : pmfExp μPos (fun z => (sPos z - a) ^ 2) = vPos + (mPos - a) ^ 2 := by
    have hsplit : ∀ z, (sPos z - a) ^ 2 =
        (sPos z - mPos) ^ 2 + 2 * (mPos - a) * (sPos z - mPos) + (mPos - a) ^ 2 := fun z => by ring
    simp_rw [hsplit, pmfExp_add, pmfExp_const_mul, pmfExp_sub, pmfExp_const]
    have hm : pmfExp μPos sPos - mPos = 0 := sub_self mPos
    rw [hm, mul_zero, add_zero]
  have hneg_sq : pmfExp μNeg (fun z' => (sNeg z' - b) ^ 2) = vNeg + (mNeg - b) ^ 2 := by
    have hsplit : ∀ z', (sNeg z' - b) ^ 2 =
        (sNeg z' - mNeg) ^ 2 + 2 * (mNeg - b) * (sNeg z' - mNeg) + (mNeg - b) ^ 2 :=
      fun z' => by ring
    simp_rw [hsplit, pmfExp_add, pmfExp_const_mul, pmfExp_sub, pmfExp_const]
    have hm : pmfExp μNeg sNeg - mNeg = 0 := sub_self mNeg
    rw [hm, mul_zero, add_zero]
  have h1 : pmfExp μPos (fun z => aucMinimaxSample p (sPos z) true a b α) =
      (1 - p) * (vPos + (mPos - a) ^ 2) - 2 * (1 + α) * (1 - p) * mPos -
        p * (1 - p) * α ^ 2 := by
    simp only [aucMinimaxSample, ↓reduceIte, pmfExp_sub, pmfExp_const_mul, pmfExp_const, hpos_sq]
    ring
  have h2 : pmfExp μNeg (fun z' => aucMinimaxSample p (sNeg z') false a b α) =
      p * (vNeg + (mNeg - b) ^ 2) + 2 * (1 + α) * p * mNeg - p * (1 - p) * α ^ 2 := by
    simp only [aucMinimaxSample, Bool.false_eq_true, ↓reduceIte, pmfExp_sub, pmfExp_add,
      pmfExp_const_mul, pmfExp_const, hneg_sq]
    ring
  rw [aucMinimaxObj, h1, h2]
  ring

/-- The minimax AUC objective is `μ₂ = 2 p (1 - p)`-strongly concave in `α`
(`main.tex:1622`). -/
theorem aucMinimaxObj_strongConcave {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (p : ℝ) (μPos : PMF Z₁) (μNeg : PMF Z₂) (sPos : Z₁ → ℝ) (sNeg : Z₂ → ℝ) (a b : ℝ) :
    StrongConvexOn Set.univ (2 * p * (1 - p))
      (fun α => -aucMinimaxObj p μPos μNeg sPos sNeg a b α) := by
  let mPos := pmfExp μPos sPos
  let mNeg := pmfExp μNeg sNeg
  let vPos := pmfExp μPos (fun z => (sPos z - mPos) ^ 2)
  let vNeg := pmfExp μNeg (fun z' => (sNeg z' - mNeg) ^ 2)
  rw [strongConvexOn_iff_convex]
  have hrew : (fun α : ℝ => -aucMinimaxObj p μPos μNeg sPos sNeg a b α -
      2 * p * (1 - p) / 2 * ‖α‖ ^ 2) =
      fun α : ℝ => (-2 * p * (1 - p) * (mNeg - mPos)) * α +
        (-p * (1 - p) * (vPos + (mPos - a) ^ 2 + vNeg + (mNeg - b) ^ 2 + 2 * (mNeg - mPos))) := by
    ext α
    rw [aucMinimaxObj_eq, Real.norm_eq_abs, sq_abs]
    ring
  rw [hrew]
  refine convexOn_of_forall_add_inner_le convex_univ
    (g := fun _ => -2 * p * (1 - p) * (mNeg - mPos)) ?_
  intro x _ y _
  have hinner : ⟪(-2 * p * (1 - p) * (mNeg - mPos) : ℝ), y - x⟫ =
      (-2 * p * (1 - p) * (mNeg - mPos)) * (y - x) := by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  linarith

/-- **Ying et al. (2016) exact saddle-point equivalence** (`main.tex:736-748`):
for `p ∈ (0, 1)`, the point `(a*, b*, α*) = (𝔼₊[s], 𝔼₋[s], 𝔼₋[s] - 𝔼₊[s])` is a saddle point
of `aucMinimaxObj`, and its saddle value equals
`p (1 - p) * (𝔼₊ 𝔼₋ [(1 - s₊ + s₋)²] - 1)`. -/
theorem aucMinimaxObj_saddle_eq_squared {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (μPos : PMF Z₁) (μNeg : PMF Z₂) (sPos : Z₁ → ℝ) (sNeg : Z₂ → ℝ) :
    let aStar := pmfExp μPos sPos
    let bStar := pmfExp μNeg sNeg
    let αStar := bStar - aStar
    (∀ a b α,
      aucMinimaxObj p μPos μNeg sPos sNeg aStar bStar α ≤
        aucMinimaxObj p μPos μNeg sPos sNeg aStar bStar αStar ∧
      aucMinimaxObj p μPos μNeg sPos sNeg aStar bStar αStar ≤
        aucMinimaxObj p μPos μNeg sPos sNeg a b αStar) ∧
    aucMinimaxObj p μPos μNeg sPos sNeg aStar bStar αStar =
      p * (1 - p) *
        (pmfExp μPos (fun z => pmfExp μNeg (fun z' => aucSquaredSurrogate (sPos z) (sNeg z'))) -
          1) := by
  intro aStar bStar αStar
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  constructor
  · intro a b α
    rw [aucMinimaxObj_eq, aucMinimaxObj_eq, aucMinimaxObj_eq]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hpq.le
      nlinarith [sq_nonneg (α - (bStar - aStar))]
    · refine mul_le_mul_of_nonneg_left ?_ hpq.le
      nlinarith [sq_nonneg (aStar - a), sq_nonneg (bStar - b)]
  · rw [aucMinimaxObj_eq]
    have hexp : pmfExp μPos (fun z => pmfExp μNeg (fun z' =>
          aucSquaredSurrogate (sPos z) (sNeg z'))) =
        pmfExp μPos (fun z => (sPos z - aStar) ^ 2) +
        pmfExp μNeg (fun z' => (sNeg z' - bStar) ^ 2) +
        (1 - aStar + bStar) ^ 2 := by
      have hid : ∀ z z', aucSquaredSurrogate (sPos z) (sNeg z') =
          (sPos z - aStar) ^ 2 + (sNeg z' - bStar) ^ 2 + (1 - aStar + bStar) ^ 2 -
          2 * (sPos z - aStar) * (sNeg z' - bStar) -
          2 * (1 - aStar + bStar) * (sPos z - aStar) +
          2 * (1 - aStar + bStar) * (sNeg z' - bStar) := fun z z' => by
        unfold aucSquaredSurrogate
        ring
      have hneg0 : pmfExp μNeg (fun z' => sNeg z' - bStar) = 0 := by
        rw [pmfExp_sub, pmfExp_const, sub_self]
      have hpos0 : pmfExp μPos (fun z => sPos z - aStar) = 0 := by
        rw [pmfExp_sub, pmfExp_const, sub_self]
      have hinner : ∀ z, pmfExp μNeg (fun z' => aucSquaredSurrogate (sPos z) (sNeg z')) =
          (sPos z - aStar) ^ 2 + pmfExp μNeg (fun z' => (sNeg z' - bStar) ^ 2) +
            (1 - aStar + bStar) ^ 2 - 2 * (1 - aStar + bStar) * (sPos z - aStar) := fun z => by
        simp_rw [hid]
        simp only [pmfExp_add, pmfExp_sub, pmfExp_const_mul, pmfExp_const, hneg0, mul_zero,
          sub_zero, add_zero]
      simp_rw [hinner]
      simp only [pmfExp_add, pmfExp_sub, pmfExp_const_mul, pmfExp_const, hpos0, mul_zero,
        sub_zero]
    rw [hexp]
    dsimp only [αStar]
    ring

end AUCMinimaxReformulation

end Papers.arxiv_2601_01649
