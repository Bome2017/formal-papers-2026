module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Compact

/-!
# Smooth Series Calculus and Parameterized Taylor Peeling

This module develops the analytical calculus prerequisites for the smooth non-oscillatory
solution theorem in Subsection 3.1 of David Levin's paper on the Levin method for infinite
series, formalized under standard Lean axioms.

## Main declarations

* `hasFDerivWithinAt_tsum_of_convex`, `iteratedFDerivWithin_tsum_of_convex`,
  `contDiffOn_tsum_of_convex`, `contDiffOn_infty_tsum_of_convex`: termwise differentiation
  and smoothness of function series on convex `UniqueDiffOn` sets.
* `levinMapT`, `levinMapT_iterate`, `contDiffOn_levinMapT_iterate`,
  `norm_iteratedDerivWithin_levinMapT_iterate_le`,
  `norm_iteratedFDerivWithin_levinMapT_iterate_fst_le`: closed-form iteration formula and
  higher-derivative bounds for `t ↦ 1 / (2 - t)` on `[0, 1]`.
* `VanishesOrderInFst`, `norm_le_mul_one_sub_pow_of_vanishesOrderInFst`,
  `norm_iteratedFDerivWithin_comp_levinMapT_le`: vanishing-order remainder bounds and
  `O(n^{-(N + 1 - k)})` decay of higher derivatives under `levinMapT^[n]`.
* `exists_peelPoly_of_vanishesZero`, `exists_peelPoly_of_vanishesZero_real`: parameterized
  and one-dimensional Taylor peeling polynomials eliminating boundary Taylor terms at `t = 1`.

## Source correspondence

Technical calculus prerequisites for Subsection 3.1 Theorem `\label{ThmSmoothSolution}` of
`arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Set Filter Function
open scoped ContDiff Topology Nat Pointwise

/-! ### Convex-Domain Uniform Series Differentiation -/

section SeriesCalculus

/-- On a convex domain, pointwise summability at one point together with a uniform summable
bound on the Fréchet derivatives implies pointwise summability everywhere on the domain. -/
theorem summable_of_hasFDerivWithinAt_of_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set E} (hK : Convex ℝ K)
    {f : ℕ → E → F} {f' : ℕ → E → E →L[ℝ] F} {u : ℕ → ℝ}
    (hu : Summable u)
    (hf : ∀ i, ∀ y ∈ K, HasFDerivWithinAt (f i) (f' i y) K y)
    (hf' : ∀ i, ∀ y ∈ K, ‖f' i y‖ ≤ u i)
    {x₀ : E} (hx₀ : x₀ ∈ K) (hf₀ : Summable (fun i ↦ f i x₀))
    {x : E} (hx : x ∈ K) :
    Summable (fun i ↦ f i x) := by
  simpa using (Summable.of_norm_bounded (hu.mul_right ‖x - x₀‖) fun i ↦
    hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf i) (hf' i) hx₀ hx).add hf₀

/-- On a convex domain, if a series of differentiable functions converges pointwise and its
derivatives satisfy a uniform summable norm bound, then the sum is differentiable within the
domain with derivative equal to the sum of the derivatives. -/
theorem hasFDerivWithinAt_tsum_of_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set E} (hK : Convex ℝ K)
    {f : ℕ → E → F} {f' : ℕ → E → E →L[ℝ] F} {u : ℕ → ℝ}
    (hu : Summable u)
    (hf : ∀ i, ∀ y ∈ K, HasFDerivWithinAt (f i) (f' i y) K y)
    (hf' : ∀ i, ∀ y ∈ K, ‖f' i y‖ ≤ u i)
    (hf_sum : ∀ y ∈ K, Summable (fun i ↦ f i y))
    {x : E} (hx : x ∈ K) :
    HasFDerivWithinAt (fun y ↦ ∑' i, f i y) (∑' i, f' i x) K x := by
  classical
  have hf'_sum : Summable (fun i ↦ f' i x) := Summable.of_norm_bounded hu fun i ↦ hf' i x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨t, ht⟩ :=
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero u)).2 (ε / 4) (by linarith)).exists
  have hfin : HasFDerivWithinAt (fun y ↦ ∑ i ∈ t, f i y) (∑ i ∈ t, f' i x) K x :=
    HasFDerivWithinAt.fun_sum fun i _ ↦ hf i x hx
  filter_upwards [(hasFDerivWithinAt_iff_isLittleO.1 hfin).bound (half_pos hε),
    self_mem_nhdsWithin] with y hy_fin hyK
  have htail_eq :
      (∑' i : { i // i ∉ t }, f i.1 y) - (∑' i : { i // i ∉ t }, f i.1 x) -
        (∑' i : { i // i ∉ t }, f' i.1 x) (y - x) =
        ∑' i : { i // i ∉ t }, (f i.1 y - f i.1 x - f' i.1 x (y - x)) := by
    have h1 : Summable (fun i : { i // i ∉ t } ↦ f i.1 y) := (hf_sum y hyK).subtype _
    have h2 : Summable (fun i : { i // i ∉ t } ↦ f i.1 x) := (hf_sum x hx).subtype _
    have h3 : Summable (fun i : { i // i ∉ t } ↦ f' i.1 x (y - x)) :=
      ((hf'_sum.subtype _).hasSum.map (ContinuousLinearMap.apply ℝ F (y - x))
        (ContinuousLinearMap.continuous _)).summable
    have htsum_app :
        (∑' i : { i // i ∉ t }, f' i.1 x) (y - x) = ∑' i : { i // i ∉ t }, f' i.1 x (y - x) :=
      (ContinuousLinearMap.apply ℝ F (y - x)).map_tsum
        (f := fun i : { i // i ∉ t } ↦ f' i.1 x) (hf'_sum.subtype _)
    rw [htsum_app]
    change _ = ∑' i : { i // i ∉ t }, ((f i.1 y - f i.1 x) - f' i.1 x (y - x))
    rw [Summable.tsum_sub (h1.sub h2) h3, Summable.tsum_sub h1 h2]
  have htail_bound :
      ‖(∑' i : { i // i ∉ t }, f i.1 y) - (∑' i : { i // i ∉ t }, f i.1 x) -
        (∑' i : { i // i ∉ t }, f' i.1 x) (y - x)‖ ≤ (ε / 2) * ‖y - x‖ := by
    rw [htail_eq]
    calc ‖∑' i : { i // i ∉ t }, (f i.1 y - f i.1 x - f' i.1 x (y - x))‖
        ≤ ∑' i : { i // i ∉ t }, (2 * u i.1) * ‖y - x‖ := by
          refine tsum_of_norm_bounded (((hu.subtype _).mul_left 2).mul_right ‖y - x‖).hasSum
            fun i ↦ hK.norm_image_sub_le_of_norm_hasFDerivWithin_le' (hf i.1) (fun z hz ↦ ?_)
              hx hyK
          exact (norm_sub_le _ _).trans
            ((add_le_add (hf' i.1 z hz) (hf' i.1 x hx)).trans_eq (two_mul _).symm)
      _ = (2 * ∑' i : { i // i ∉ t }, u i.1) * ‖y - x‖ := by rw [tsum_mul_right, tsum_mul_left]
      _ ≤ (ε / 2) * ‖y - x‖ := by gcongr; linarith
  have hsplit :
      (∑' i, f i y) - (∑' i, f i x) - (∑' i, f' i x) (y - x) =
        ((∑ i ∈ t, f i y) - (∑ i ∈ t, f i x) - (∑ i ∈ t, f' i x) (y - x)) +
          ((∑' i : { i // i ∉ t }, f i.1 y) - (∑' i : { i // i ∉ t }, f i.1 x) -
            (∑' i : { i // i ∉ t }, f' i.1 x) (y - x)) := by
    rw [← (hf_sum y hyK).sum_add_tsum_subtype_compl t,
      ← (hf_sum x hx).sum_add_tsum_subtype_compl t, ← hf'_sum.sum_add_tsum_subtype_compl t]
    simp only [add_apply]; abel
  calc ‖(∑' i, f i y) - (∑' i, f i x) - (∑' i, f' i x) (y - x)‖
      ≤ ‖(∑ i ∈ t, f i y) - (∑ i ∈ t, f i x) - (∑ i ∈ t, f' i x) (y - x)‖ +
          ‖(∑' i : { i // i ∉ t }, f i.1 y) - (∑' i : { i // i ∉ t }, f i.1 x) -
            (∑' i : { i // i ∉ t }, f' i.1 x) (y - x)‖ := hsplit ▸ norm_add_le _ _
    _ ≤ (ε / 2) * ‖y - x‖ + (ε / 2) * ‖y - x‖ := add_le_add hy_fin htail_bound
    _ = ε * ‖y - x‖ := by ring

/-- Variant of `hasFDerivWithinAt_tsum_of_convex` yielding `fderivWithin` on a convex
`UniqueDiffOn` domain. -/
theorem fderivWithin_tsum_of_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {f : ℕ → E → F} {f' : ℕ → E → E →L[ℝ] F} {u : ℕ → ℝ}
    (hu : Summable u)
    (hf : ∀ i, ∀ y ∈ K, HasFDerivWithinAt (f i) (f' i y) K y)
    (hf' : ∀ i, ∀ y ∈ K, ‖f' i y‖ ≤ u i)
    (hf_sum : ∀ y ∈ K, Summable (fun i ↦ f i y))
    {x : E} (hx : x ∈ K) :
    fderivWithin ℝ (fun y ↦ ∑' i, f i y) K x = ∑' i, f' i x :=
  (hasFDerivWithinAt_tsum_of_convex hK hu hf hf' hf_sum hx).fderivWithin (hKu x hx)

/-- On a convex `UniqueDiffOn` domain, the `k`-th iterated Fréchet derivative of a series of
`C^N` functions with summable uniform derivative bounds equals the sum of the `k`-th
iterated Fréchet derivatives for all `k ≤ N`. -/
theorem iteratedFDerivWithin_tsum_of_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {N : ℕ} {f : ℕ → E → F} {u : ℕ → ℕ → ℝ}
    (hf : ∀ i, ContDiffOn ℝ N (f i) K)
    (hu : ∀ k ≤ N, Summable (u k))
    (hbound : ∀ k ≤ N, ∀ i, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k (f i) K x‖ ≤ u k i)
    {k : ℕ} (hk : k ≤ N) {x : E} (hx : x ∈ K) :
    iteratedFDerivWithin ℝ k (fun y ↦ ∑' i, f i y) K x =
      ∑' i, iteratedFDerivWithin ℝ k (f i) K x := by
  induction k generalizing x with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hk
    have hcongr : EqOn (iteratedFDerivWithin ℝ k (fun y ↦ ∑' i, f i y) K)
        (fun y ↦ ∑' i, iteratedFDerivWithin ℝ k (f i) K y) K := fun y hy ↦ ih hkN hy
    have hderiv := hasFDerivWithinAt_tsum_of_convex hK (hu (k + 1) hk)
      (f := fun i ↦ iteratedFDerivWithin ℝ k (f i) K)
      (f' := fun i ↦ fderivWithin ℝ (iteratedFDerivWithin ℝ k (f i) K) K) (u := u (k + 1))
      (fun i y hy ↦ ((hf i).differentiableOn_iteratedFDerivWithin
        (Nat.cast_lt.2 (Nat.lt_of_succ_le hk)) hKu y hy).hasFDerivWithinAt)
      (fun i y hy ↦ by rw [norm_fderivWithin_iteratedFDerivWithin]; exact hbound (k + 1) hk i y hy)
      (fun y hy ↦ Summable.of_norm_bounded (hu k hkN) fun i ↦ hbound k hkN i y hy) hx
    rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
      fderivWithin_congr hcongr (hcongr hx), hderiv.fderivWithin (hKu x hx)]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
      |>.toContinuousLinearEquiv.map_tsum

/-- On a convex `UniqueDiffOn` domain, a series of `C^N` functions with uniform summable
bounds on all iterated derivatives of order `≤ N` is itself `C^N` on the domain. -/
theorem contDiffOn_tsum_of_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {N : ℕ} {f : ℕ → E → F} {u : ℕ → ℕ → ℝ}
    (hf : ∀ i, ContDiffOn ℝ N (f i) K)
    (hu : ∀ k ≤ N, Summable (u k))
    (hbound : ∀ k ≤ N, ∀ i, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k (f i) K x‖ ≤ u k i) :
    ContDiffOn ℝ N (fun y ↦ ∑' i, f i y) K := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn hKu]
  refine ⟨fun m hm ↦ ContinuousOn.congr (continuousOn_tsum
      (fun i ↦ (hf i).continuousOn_iteratedFDerivWithin (mod_cast hm) hKu)
      (hu m hm) (fun i x hx ↦ hbound m hm i x hx))
      fun y hy ↦ iteratedFDerivWithin_tsum_of_convex hK hKu hf hu hbound hm hy, fun m hm x hx ↦ ?_⟩
  have hcongr : EqOn (iteratedFDerivWithin ℝ m (fun y ↦ ∑' i, f i y) K)
      (fun y ↦ ∑' i, iteratedFDerivWithin ℝ m (f i) K y) K :=
    fun y hy ↦ iteratedFDerivWithin_tsum_of_convex hK hKu hf hu hbound hm.le hy
  exact ((hasFDerivWithinAt_tsum_of_convex hK (hu (m + 1) hm)
    (f := fun i ↦ iteratedFDerivWithin ℝ m (f i) K)
    (f' := fun i ↦ fderivWithin ℝ (iteratedFDerivWithin ℝ m (f i) K) K) (u := u (m + 1))
    (fun i y hy ↦ ((hf i).differentiableOn_iteratedFDerivWithin
      (mod_cast hm) hKu y hy).hasFDerivWithinAt)
    (fun i y hy ↦ by rw [norm_fderivWithin_iteratedFDerivWithin]; exact hbound (m + 1) hm i y hy)
    (fun y hy ↦ Summable.of_norm_bounded (hu m hm.le) fun i ↦ hbound m hm.le i y hy) hx).congr
    (fun y hy ↦ hcongr hy) (hcongr hx)).differentiableWithinAt

/-- Smooth (`C^∞`) version of `contDiffOn_tsum_of_convex`. -/
theorem contDiffOn_infty_tsum_of_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {f : ℕ → E → F} {u : ℕ → ℕ → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) K)
    (hu : ∀ k : ℕ, Summable (u k))
    (hbound : ∀ k : ℕ, ∀ i, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k (f i) K x‖ ≤ u k i) :
    ContDiffOn ℝ ∞ (fun y ↦ ∑' i, f i y) K :=
  contDiffOn_infty.2 fun N ↦ contDiffOn_tsum_of_convex hK hKu (fun i ↦ (hf i).of_le (by simp))
    (fun k _ ↦ hu k) (fun k _ i x hx ↦ hbound k i x hx)

/-- One-dimensional corollary of `iteratedFDerivWithin_tsum_of_convex` for `iteratedDerivWithin`
on a convex `UniqueDiffOn` real set. -/
theorem iteratedDerivWithin_tsum_of_convex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set ℝ} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {N : ℕ} {f : ℕ → ℝ → F} {u : ℕ → ℕ → ℝ}
    (hf : ∀ i, ContDiffOn ℝ N (f i) K)
    (hu : ∀ k ≤ N, Summable (u k))
    (hbound : ∀ k ≤ N, ∀ i, ∀ x ∈ K, ‖iteratedDerivWithin k (f i) K x‖ ≤ u k i)
    {k : ℕ} (hk : k ≤ N) {x : ℝ} (hx : x ∈ K) :
    iteratedDerivWithin k (fun y ↦ ∑' i, f i y) K x =
      ∑' i, iteratedDerivWithin k (f i) K x := by
  have hF := iteratedFDerivWithin_tsum_of_convex hK hKu hf hu (fun m hm i y hy ↦ by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]; exact hbound m hm i y hy) hk hx
  rw [iteratedDerivWithin_eq_equiv_comp, Function.comp_apply, hF]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) F).symm.toContinuousLinearEquiv.map_tsum

end SeriesCalculus

/-! ### Higher Derivatives of Iterates of `T(t) = 1 / (2 - t)` -/

section LevinMapT

/-- The rational contraction map `T(t) = 1 / (2 - t)` arising from the change of variable
`x = 1 / (1 - t)`. -/
noncomputable def levinMapT (t : ℝ) : ℝ := 1 / (2 - t)

/-- Definitional equality for `levinMapT`. -/
theorem levinMapT_def : levinMapT = fun t : ℝ ↦ 1 / (2 - t) := by rfl

/-- Evaluation of `levinMapT` at `t`. -/
@[simp, grind =]
theorem levinMapT_apply (t : ℝ) : levinMapT t = 1 / (2 - t) := by rfl

/-- Closed-form iteration formula `T^[n] t = 1 - (1 - t) / (1 + n * (1 - t))` for `t ≤ 1`. -/
theorem levinMapT_iterate (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    levinMapT^[n] t = 1 - (1 - t) / (1 + (n : ℝ) * (1 - t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht
    have hden1 : 0 < 1 + (n : ℝ) * (1 - t) := by positivity
    have hden2 : 0 < 1 + ((n : ℝ) + 1) * (1 - t) := by positivity
    rw [Function.iterate_succ_apply', ih, levinMapT_apply,
      show 2 - (1 - (1 - t) / (1 + (n : ℝ) * (1 - t))) =
        (1 + ((n : ℝ) + 1) * (1 - t)) / (1 + (n : ℝ) * (1 - t)) by
          field_simp [hden1.ne']; ring,
      one_div_div]
    push_cast; field_simp [hden2.ne']; ring

/-- The interval `[0, 1]` is invariant under `levinMapT^[n]`. -/
theorem levinMapT_iterate_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    levinMapT^[n] t ∈ Icc (0 : ℝ) 1 := by
  rw [levinMapT_iterate n ht.2]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hden : 1 ≤ 1 + (n : ℝ) * (1 - t) := le_add_of_nonneg_right (by positivity)
  have hq0 : 0 ≤ (1 - t) / (1 + (n : ℝ) * (1 - t)) := by positivity
  have hq1 : (1 - t) / (1 + (n : ℝ) * (1 - t)) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith [ht.1])
  exact ⟨by linarith, by linarith⟩

/-- Alternate closed-form representation of `levinMapT^[n] t` for `n ≥ 1` and `t ≤ 1`. -/
theorem levinMapT_iterate_eq_sub_inv {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≤ 1) :
    levinMapT^[n] t = 1 - (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * (1 + (n : ℝ) * (1 - t))⁻¹ := by
  rw [levinMapT_iterate n ht]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht
  have hden : 1 + (n : ℝ) * (1 - t) ≠ 0 := by positivity
  field_simp [hn0, hden]; ring

/-- Decay of `1 - levinMapT^[n] t ≤ 1 / n` for `n ≥ 1` and `t ≤ 1`. -/
theorem one_sub_levinMapT_iterate_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≤ 1) :
    1 - levinMapT^[n] t ≤ 1 / (n : ℝ) := by
  rw [levinMapT_iterate n ht, sub_sub_cancel]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht
  have hden_pos : 0 < 1 + (n : ℝ) * (1 - t) := by positivity
  rw [div_le_div_iff₀ hden_pos hn_pos]; nlinarith

/-- Each iterate `levinMapT^[n]` is `C^∞` on `[0, 1]`. -/
theorem contDiffOn_levinMapT_iterate (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ levinMapT^[n] t) (Icc (0 : ℝ) 1) := by
  have hinv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (1 + (n : ℝ) * (1 - t))⁻¹) (Icc (0 : ℝ) 1) := by
    refine ContDiffOn.inv ?_ fun t ht ↦ by
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2; positivity
    exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
  have hreg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ 1 - (1 - t) * (1 + (n : ℝ) * (1 - t))⁻¹)
      (Icc (0 : ℝ) 1) :=
    contDiffOn_const.sub ((contDiffOn_const.sub contDiffOn_id).mul hinv)
  exact hreg.congr fun t ht ↦ by rw [levinMapT_iterate n ht.2, div_eq_mul_inv]

/-- Exact `k`-th derivative of `t ↦ (1 + n * (1 - t))⁻¹` on `[0, 1]` for `n ≥ 0`. -/
theorem iteratedDerivWithin_inv_one_add_mul_one_sub (n : ℝ) (hn : 0 ≤ n) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun s : ℝ ↦ (1 + n * (1 - s))⁻¹) (Icc (0 : ℝ) 1) t =
      (k.factorial : ℝ) * n ^ k * (1 + n * (1 - t))⁻¹ ^ (k + 1) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hcongr : EqOn (iteratedDerivWithin k (fun s : ℝ ↦ (1 + n * (1 - s))⁻¹) (Icc (0 : ℝ) 1))
        (fun s : ℝ ↦ (k.factorial : ℝ) * n ^ k * (1 + n * (1 - s))⁻¹ ^ (k + 1))
        (Icc (0 : ℝ) 1) := fun _ hs ↦ ih hs
    have hden : 1 + n * (1 - t) ≠ 0 := by linarith [mul_nonneg hn (sub_nonneg.2 ht.2)]
    have hd_aff : HasDerivAt (fun s : ℝ ↦ 1 + n * (1 - s)) (-n) t := by
      simpa using (((hasDerivAt_id t).const_sub 1).const_mul n).const_add 1
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (1 + n * (1 - s))⁻¹)
        (n / (1 + n * (1 - t)) ^ 2) t := by
      have h0 := hd_aff.inv hden
      rwa [neg_neg] at h0
    have hd_pow : HasDerivAt (fun s : ℝ ↦ (1 + n * (1 - s))⁻¹ ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 + n * (1 - t))⁻¹ ^ k * (n / (1 + n * (1 - t)) ^ 2)) t := by
      have h0 := hd_inv.pow (k + 1)
      rwa [Nat.add_sub_cancel] at h0
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr ht),
      (hd_pow.const_mul ((k.factorial : ℝ) * n ^ k)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc_zero_one t ht),
      Nat.factorial_succ, Nat.cast_mul, pow_succ, show k + 1 + 1 = k + 2 from rfl, pow_add]
    simp only [inv_pow]; field_simp [hden]; ring

/-- Derivative growth bound `‖(T^[n])^(k)(t)‖ ≤ k! * n^(k - 1)` on `[0, 1]` for `n ≥ 1`,
`k ≥ 1`. -/
theorem norm_iteratedDerivWithin_levinMapT_iterate_le
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin k (fun s : ℝ ↦ levinMapT^[n] s) (Icc (0 : ℝ) 1) t‖ ≤
      (k.factorial : ℝ) * (n : ℝ) ^ (k - 1) := by
  have hcongr : EqOn (fun s : ℝ ↦ levinMapT^[n] s)
      (fun s : ℝ ↦ 1 - (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * (1 + (n : ℝ) * (1 - s))⁻¹)
      (Icc (0 : ℝ) 1) := fun _ hs ↦ levinMapT_iterate_eq_sub_inv hn hs.2
  rw [iteratedDerivWithin_congr hcongr ht, iteratedDerivWithin_const_add hk,
    iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_inv_one_add_mul_one_sub (n : ℝ) (Nat.cast_nonneg n) k ht]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hden1 : 1 ≤ 1 + (n : ℝ) * (1 - t) := le_add_of_nonneg_right (by positivity)
  have hpow_le : (1 + (n : ℝ) * (1 - t))⁻¹ ^ (k + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hden1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsplit : (n : ℝ)⁻¹ * (((m + 1).factorial : ℝ) * (n : ℝ) ^ (m + 1) *
      (1 + (n : ℝ) * (1 - t))⁻¹ ^ (m + 2)) =
      (((m + 1).factorial : ℝ) * (n : ℝ) ^ m) * (1 + (n : ℝ) * (1 - t))⁻¹ ^ (m + 2) := by
    rw [pow_succ']; field_simp [hn_pos.ne']
  rw [Nat.add_sub_cancel, hsplit, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (((m + 1).factorial : ℝ) * (n : ℝ) ^ m) * (1 + (n : ℝ) * (1 - t))⁻¹ ^ (m + 2)
      ≤ (((m + 1).factorial : ℝ) * (n : ℝ) ^ m) * 1 := by gcongr
    _ = ((m + 1).factorial : ℝ) * (n : ℝ) ^ m := mul_one _

/-- Product-domain bound for derivatives of `(t, y) ↦ derivWithin (levinMapT^[n]) (Icc 0 1) t`
on `Icc 0 1 ×ˢ K`. -/
theorem norm_iteratedFDerivWithin_levinMapT_iterate_fst_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKu : UniqueDiffOn ℝ K)
    {n k : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ K) :
    ‖iteratedFDerivWithin ℝ k
        (fun p : ℝ × E ↦ derivWithin (fun s ↦ levinMapT^[n] s) (Icc (0 : ℝ) 1) p.1)
        (Icc (0 : ℝ) 1 ×ˢ K) (t, y)‖ ≤ ((k + 1).factorial : ℝ) * (n : ℝ) ^ k := by
  let g : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ levinMapT^[n] u) (Icc (0 : ℝ) 1) s
  have hg_cont : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) :=
    (((contDiffOn_levinMapT_iterate n).fderivWithin uniqueDiffOn_Icc_zero_one
      (m := ∞) (by simp)).clm_apply contDiffOn_const).congr fun _ _ ↦ rfl
  let fstL : ℝ × E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  have hpre : fstL ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ (univ : Set E) := by ext p; simp [fstL]
  have hU_pre : UniqueDiffOn ℝ (fstL ⁻¹' Icc (0 : ℝ) 1) := by
    rw [hpre]; exact uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hsub_eq := iteratedFDerivWithin_subset (fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ K) ↦ hp.1)
    (uniqueDiffOn_Icc_zero_one.prod hKu) hU_pre
    ((hg_cont.comp_continuousLinearMap fstL).of_le (mod_cast (le_top : (k : ENat) ≤ ⊤)))
    (x := (t, y)) ⟨ht, hy⟩
  have hcomp_eq := fstL.iteratedFDerivWithin_comp_right hg_cont uniqueDiffOn_Icc_zero_one
    hU_pre (x := (t, y)) ht (by simp) (i := k)
  have hfst_norm : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul]; exact (le_max_left ‖p.1‖ ‖p.2‖).trans_eq (Prod.norm_def p).symm
  have hnorm_le :
      ‖iteratedFDerivWithin ℝ k (g ∘ fstL) (Icc (0 : ℝ) 1 ×ˢ K) (t, y)‖ ≤
        ‖iteratedFDerivWithin ℝ k g (Icc (0 : ℝ) 1) t‖ := by
    rw [hsub_eq, hcomp_eq]
    calc ‖(iteratedFDerivWithin ℝ k g (Icc (0 : ℝ) 1) t).compContinuousLinearMap fun _ ↦ fstL‖
        ≤ ‖iteratedFDerivWithin ℝ k g (Icc (0 : ℝ) 1) t‖ * ∏ _ : Fin k, ‖fstL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDerivWithin ℝ k g (Icc (0 : ℝ) 1) t‖ * ∏ _ : Fin k, (1 : ℝ) := by gcongr
      _ = ‖iteratedFDerivWithin ℝ k g (Icc (0 : ℝ) 1) t‖ := by simp
  refine hnorm_le.trans ?_
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    show iteratedDerivWithin k g (Icc (0 : ℝ) 1) t =
      iteratedDerivWithin (k + 1) (fun s : ℝ ↦ levinMapT^[n] s) (Icc (0 : ℝ) 1) t by
      rw [iteratedDerivWithin_succ']]
  simpa using norm_iteratedDerivWithin_levinMapT_iterate_le hn (Nat.le_add_left 1 k) ht

end LevinMapT

/-! ### Vanishing-Order Decay and Parameterized Taylor Peeling -/

section TaylorPeeling

universe u uE uW

/-- A function `F : ℝ × E → W` vanishes to order `N` in its first coordinate at `t = 1`
uniformly over `y ∈ K` when all `t`-derivatives of order `j ≤ N` at `(1, y)` vanish. -/
def VanishesOrderInFst {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (N : ℕ) (F : ℝ × E → W) (K : Set E) : Prop :=
  ∀ j ≤ N, ∀ y ∈ K, iteratedDerivWithin j (fun t ↦ F (t, y)) (Icc (0 : ℝ) 1) 1 = 0

/-- Definitional equality for `VanishesOrderInFst`. -/
theorem vanishesOrderInFst_def {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (N : ℕ) (F : ℝ × E → W) (K : Set E) :
    VanishesOrderInFst N F K =
      (∀ j ≤ N, ∀ y ∈ K, iteratedDerivWithin j (fun t ↦ F (t, y)) (Icc (0 : ℝ) 1) 1 = 0) := by
  rfl

/-- Characterization of `VanishesOrderInFst`. -/
@[simp, grind =]
theorem vanishesOrderInFst_iff {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (N : ℕ) (F : ℝ × E → W) (K : Set E) :
    VanishesOrderInFst N F K ↔
      ∀ j ≤ N, ∀ y ∈ K, iteratedDerivWithin j (fun t ↦ F (t, y)) (Icc (0 : ℝ) 1) 1 = 0 := by
  rfl

private theorem contDiffOn_iteratedFDerivWithin
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set E} (hSu : UniqueDiffOn ℝ S) {F : E → W}
    (hF : ContDiffOn ℝ ∞ F S) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k F S) S := by
  induction k with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp_contDiffOn hF
  | succ k ih =>
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) W).symm
      |>.contDiff.comp_contDiffOn (ih.fderivWithin hSu (m := ∞) (by simp))

private theorem clm_comp_iteratedDerivWithin
    {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : F →L[ℝ] W) (m : ℕ) {g : ℝ → F} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun u ↦ L (g u)) (Icc (0 : ℝ) 1) t =
      L (iteratedDerivWithin m g (Icc (0 : ℝ) 1) t) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hg_diff : DifferentiableOn ℝ (iteratedDerivWithin m g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hg.differentiableOn_iteratedDerivWithin
        (mod_cast (WithTop.coe_lt_top m : (m : ENat) < ⊤)) uniqueDiffOn_Icc_zero_one
    have hcongr : EqOn (iteratedDerivWithin m (fun u ↦ L (g u)) (Icc (0 : ℝ) 1))
        (fun u ↦ L (iteratedDerivWithin m g (Icc (0 : ℝ) 1) u)) (Icc (0 : ℝ) 1) :=
      fun _ hu ↦ ih hu
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr ht)]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt t (hg_diff t ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)

private theorem iteratedDerivWithin_fst_eq_iteratedFDerivWithin
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} (hKu : UniqueDiffOn ℝ K) {F : ℝ × E → W}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ K) :
    iteratedDerivWithin k (fun s : ℝ ↦ F (s, y)) (Icc (0 : ℝ) 1) t =
      iteratedFDerivWithin ℝ k F (Icc (0 : ℝ) 1 ×ˢ K) (t, y) (fun _ ↦ (1, (0 : E))) := by
  let L₁ : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  let A : ℝ →ᴬ[ℝ] ℝ × E :=
    { toFun := fun s ↦ (s, y), linear := L₁,
      map_vadd' := fun s v ↦ by ext <;> simp [L₁],
      cont := continuous_id.prodMk continuous_const }
  have hpre : A ⁻¹' (Icc (0 : ℝ) 1 ×ˢ K) = Icc (0 : ℝ) 1 := by ext s; simp [A, hy]
  have hT := (hF.ftaylorSeriesWithin (uniqueDiffOn_Icc_zero_one.prod hKu)).comp_continuousAffineMap
    A
  rw [hpre] at hT
  have hEq := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
    uniqueDiffOn_Icc_zero_one ht
  change ((iteratedFDerivWithin ℝ k F (Icc (0 : ℝ) 1 ×ˢ K) (t, y)).compContinuousLinearMap
    fun _ ↦ L₁) = iteratedFDerivWithin ℝ k (fun s ↦ F (s, y)) (Icc (0 : ℝ) 1) t at hEq
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← hEq]; rfl

private theorem fderivWithin_snd_eq
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} (hKu : UniqueDiffOn ℝ K) {F : ℝ × E → W}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ K) :
    fderivWithin ℝ (fun y' ↦ F (t, y')) K y =
      (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ K) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hdF : HasFDerivWithinAt F (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ K) (t, y))
      (Icc (0 : ℝ) 1 ×ˢ K) (t, y) :=
    ((hF.differentiableOn (by simp)) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
  have hdB : HasFDerivAt (fun y' : E ↦ (t, y')) (ContinuousLinearMap.inr ℝ ℝ E) y := by
    rw [show (fun y' : E ↦ (t, y')) = fun y' ↦ (t, (0 : E)) + ContinuousLinearMap.inr ℝ ℝ E y'
      by ext <;> simp]
    exact (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt.const_add (t, (0 : E))
  exact (hdF.comp y hdB.hasFDerivWithinAt fun y' hy' ↦ ⟨ht, hy'⟩).fderivWithin (hKu y hy)

private theorem contDiffOn_derivWithin_fst
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} (hKu : UniqueDiffOn ℝ K) {F : ℝ × E → W}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ derivWithin (fun t ↦ F (t, p.2)) (Icc (0 : ℝ) 1) p.1)
      (Icc (0 : ℝ) 1 ×ˢ K) := by
  have hU_prod : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ K) := uniqueDiffOn_Icc_zero_one.prod hKu
  refine ((hF.fderivWithin hU_prod (m := ∞) (by simp)).clm_apply
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × E ↦ ((1 : ℝ), (0 : E))) _)).congr
    fun p hp ↦ ?_
  have h1 := iteratedDerivWithin_fst_eq_iteratedFDerivWithin hKu hF 1 hp.1 hp.2
  rwa [iteratedDerivWithin_one, iteratedFDerivWithin_one_apply (hU_prod p hp)] at h1

/-- Uniform `(1 - t) ^ (N + 1)` remainder bound for smooth functions vanishing to order `N` in
their first coordinate at `t = 1`. -/
theorem norm_le_mul_one_sub_pow_of_vanishesOrderInFst
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} (hK_comp : IsCompact K) (hK_uniq : UniqueDiffOn ℝ K)
    {N : ℕ} {F : ℝ × E → W}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K))
    (hvan : VanishesOrderInFst N F K) :
    ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ‖F (t, y)‖ ≤ C * (1 - t) ^ (N + 1) := by
  by_cases hKne : K.Nonempty
  · have hU_prod : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ K) := uniqueDiffOn_Icc_zero_one.prod hK_uniq
    obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod hK_comp).exists_isMaxOn
      ⟨(0, hKne.some), left_mem_Icc.2 zero_le_one, hKne.some_mem⟩
      (hF.continuousOn_iteratedFDerivWithin (by simp) hU_prod).norm
    let M : ℝ := ‖iteratedFDerivWithin ℝ (N + 1) F (Icc (0 : ℝ) 1 ×ˢ K) p₀‖
    have hM : 0 ≤ M := norm_nonneg _
    refine ⟨M / (N ! : ℝ), by positivity, fun t ht y hy ↦ ?_⟩
    let g : ℝ → W := fun s ↦ F (1 - s, y)
    have hg_cont : ContDiffOn ℝ (N + 1 : ℕ) g (Icc (0 : ℝ) 1) :=
      (hF.of_le (by simp)).comp ((contDiffOn_const.sub contDiffOn_id).prodMk contDiffOn_const)
        fun s hs ↦ ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hy⟩
    have hvadd : (1 : ℝ) +ᵥ -(Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
      ext u; simp only [Set.mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
      exact ⟨fun ⟨v, ⟨h0, h1⟩, hv⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨u - 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hslice_rev (j s) :
        iteratedDerivWithin j (fun u : ℝ ↦ F (1 - u, y)) (Icc (0 : ℝ) 1) s =
          (-1 : ℝ) ^ j • iteratedDerivWithin j (fun u : ℝ ↦ F (u, y)) (Icc (0 : ℝ) 1) (1 - s) := by
      change iteratedDerivWithin j (fun u : ℝ ↦ (fun z ↦ F (z, y)) (1 - u)) (Icc (0 : ℝ) 1) s = _
      rw [congrFun (iteratedDerivWithin_comp_const_sub (f := fun z ↦ F (z, y)) 1) s, hvadd]
    have hg_zero : ∀ j ≤ N, iteratedDerivWithin j g (Icc (0 : ℝ) 1) 0 = 0 := fun j hj ↦ by
      rw [show iteratedDerivWithin j g (Icc (0 : ℝ) 1) 0 =
        iteratedDerivWithin j (fun u ↦ F (1 - u, y)) (Icc (0 : ℝ) 1) 0 from rfl, hslice_rev,
        sub_zero, hvan j hj y hy, smul_zero]
    have htaylor_zero : taylorWithinEval g N (Icc (0 : ℝ) 1) 0 (1 - t) = 0 := by
      rw [taylor_within_apply]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [hg_zero j (Finset.mem_range_succ_iff.1 hj), smul_zero]
    have hg_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (N + 1) g (Icc (0 : ℝ) 1) s‖ ≤ M := by
      intro s hs
      rw [show iteratedDerivWithin (N + 1) g (Icc (0 : ℝ) 1) s =
        iteratedDerivWithin (N + 1) (fun u ↦ F (1 - u, y)) (Icc (0 : ℝ) 1) s from rfl,
        hslice_rev, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [iteratedDerivWithin_fst_eq_iteratedFDerivWithin hK_uniq hF (N + 1) hs' hy]
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDerivWithin ℝ (N + 1) F (Icc (0 : ℝ) 1 ×ˢ K) (1 - s, y))
        (fun _ : Fin (N + 1) ↦ (1, (0 : E)))
      have hvec : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
      simp only [hvec, Finset.prod_const, Finset.card_fin, one_pow, mul_one] at hle
      exact hle.trans (hp₀_max ⟨hs', hy⟩)
    have hrem := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1 - t) (C := M)
      hg_cont ⟨by linarith [ht.2], by linarith [ht.1]⟩ hg_bound
    rw [htaylor_zero, sub_zero, sub_zero] at hrem
    simpa [g, sub_sub_cancel, div_mul_eq_mul_div₀] using hrem
  · exact ⟨0, le_rfl, fun _ _ y hy ↦ False.elim (hKne ⟨y, hy⟩)⟩

/-- Differentiating once in the first variable lowers the vanishing order by `1`. -/
theorem vanishesOrderInFst_deriv_fst
    {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {F : ℝ × E → W} {K : Set E}
    (hvan : VanishesOrderInFst (N + 1) F K) :
    VanishesOrderInFst N
      (fun p : ℝ × E ↦ derivWithin (fun t ↦ F (t, p.2)) (Icc (0 : ℝ) 1) p.1) K := by
  intro j hj y hy
  change iteratedDerivWithin j (derivWithin (fun u ↦ F (u, y)) (Icc (0 : ℝ) 1))
    (Icc (0 : ℝ) 1) 1 = 0
  rw [← iteratedDerivWithin_succ']
  exact hvan (j + 1) (Nat.add_le_add_right hj 1) y hy

/-- Differentiating once in the first variable lowers positive vanishing order `N` to `N - 1`. -/
theorem vanishesOrderInFst_deriv_fst_pred
    {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} (hN : 1 ≤ N) {F : ℝ × E → W} {K : Set E}
    (hvan : VanishesOrderInFst N F K) :
    VanishesOrderInFst (N - 1)
      (fun p : ℝ × E ↦ derivWithin (fun t ↦ F (t, p.2)) (Icc (0 : ℝ) 1) p.1) K := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simpa using vanishesOrderInFst_deriv_fst hvan

private theorem continuousLinearMap_eq_zero_of_sub_ker
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} {y : E} (hy : UniqueDiffWithinAt ℝ K y)
    (L : E →L[ℝ] W) (hL : ∀ y' ∈ K, L (y' - y) = 0) : L = 0 := by
  have hcone : ∀ w ∈ tangentConeAt ℝ K y, L w = 0 := by
    intro w hw
    obtain ⟨_, l, hl, c, d, _, hdK, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
    refine tendsto_nhds_unique ((L.continuous.tendsto w).comp hcd)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hdK] with n hn
    have hdn := hL (y + d n) hn; rw [add_sub_cancel_left] at hdn
    simp [map_smul, hdn]
  have hspan :
      (Submodule.span ℝ (tangentConeAt ℝ K y) : Set E) ⊆ LinearMap.ker (L : E →ₗ[ℝ] W) :=
    fun _ hw ↦ Submodule.span_induction (fun z hz ↦ hcone z hz) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp only [SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at ha hb ⊢; rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by simp only [SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at ha ⊢; rw [map_smul, ha, smul_zero]) hw
  have huniv : (univ : Set E) ⊆ LinearMap.ker (L : E →ₗ[ℝ] W) := by
    rw [← hy.dense_tangentConeAt.closure_eq]
    exact closure_minimal hspan (isClosed_singleton.preimage L.continuous)
  ext w; exact huniv (mem_univ w)

private theorem symm_partial_deriv_Icc_sq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ × ℝ → W} (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u ↦ derivWithin (fun v ↦ G (u, v)) (Icc (0 : ℝ) 1) s) (Icc (0 : ℝ) 1) t =
      derivWithin (fun v ↦ derivWithin (fun u ↦ G (u, v)) (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) s := by
  let S₂ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hU2 : UniqueDiffOn ℝ S₂ := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hcl : (t, s) ∈ closure (interior S₂) := by
    have hcl_eq : closure (interior S₂) = S₂ := by
      dsimp only [S₂]
      rw [interior_prod_eq, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one]
    rw [hcl_eq]; exact ⟨ht, hs⟩
  have hsymm : fderivWithin ℝ (fderivWithin ℝ G S₂) S₂ (t, s) (1, 0) (0, 1) =
      fderivWithin ℝ (fderivWithin ℝ G S₂) S₂ (t, s) (0, 1) (1, 0) :=
    (hG (t, s) ⟨ht, hs⟩).isSymmSndFDerivWithinAt (by simp) hU2 hcl ⟨ht, hs⟩ (1, 0) (0, 1)
  have hfst : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      derivWithin (fun u ↦ G (u, b)) (Icc (0 : ℝ) 1) a = fderivWithin ℝ G S₂ (a, b) (1, 0) := by
    intro a ha b hb
    have h1 := iteratedDerivWithin_fst_eq_iteratedFDerivWithin uniqueDiffOn_Icc_zero_one hG 1 ha hb
    rwa [iteratedDerivWithin_one, iteratedFDerivWithin_one_apply (hU2 (a, b) ⟨ha, hb⟩)] at h1
  have hsnd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      derivWithin (fun v ↦ G (a, v)) (Icc (0 : ℝ) 1) b = fderivWithin ℝ G S₂ (a, b) (0, 1) := by
    intro a ha b hb
    have h1 := fderivWithin_snd_eq uniqueDiffOn_Icc_zero_one hG ha hb
    change fderivWithin ℝ (fun v ↦ G (a, v)) (Icc (0 : ℝ) 1) b 1 = _; rw [h1]; rfl
  have hF1 : HasFDerivWithinAt (fderivWithin ℝ G S₂)
      (fderivWithin ℝ (fderivWithin ℝ G S₂) S₂ (t, s)) S₂ (t, s) :=
    (((hG.fderivWithin hU2 (m := ∞) (by simp)).differentiableOn (by simp)) (t, s)
      ⟨ht, hs⟩).hasFDerivWithinAt
  have hd_fst_deriv :
      derivWithin (fun u ↦ fderivWithin ℝ G S₂ (u, s) (0, 1)) (Icc (0 : ℝ) 1) t =
        fderivWithin ℝ (fderivWithin ℝ G S₂) S₂ (t, s) (1, 0) (0, 1) := by
    have hF2 := (ContinuousLinearMap.apply ℝ W ((0 : ℝ), (1 : ℝ))).hasFDerivAt
      |>.comp_hasFDerivWithinAt (t, s) hF1
    have hmaps1 : MapsTo (fun u : ℝ ↦ (u, s)) (Icc (0 : ℝ) 1) S₂ := fun u hu ↦ ⟨hu, hs⟩
    have hd_line1 : HasDerivWithinAt (fun u : ℝ ↦ (u, s)) (1, (0 : ℝ)) (Icc (0 : ℝ) 1) t :=
      (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).prodMk (hasDerivWithinAt_const t _ s)
    exact (HasFDerivWithinAt.comp_hasDerivWithinAt t hF2 hd_line1 hmaps1).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  have hd_snd_deriv :
      derivWithin (fun v ↦ fderivWithin ℝ G S₂ (t, v) (1, 0)) (Icc (0 : ℝ) 1) s =
        fderivWithin ℝ (fderivWithin ℝ G S₂) S₂ (t, s) (0, 1) (1, 0) := by
    have hF2 := (ContinuousLinearMap.apply ℝ W ((1 : ℝ), (0 : ℝ))).hasFDerivAt
      |>.comp_hasFDerivWithinAt (t, s) hF1
    have hmaps2 : MapsTo (fun v : ℝ ↦ (t, v)) (Icc (0 : ℝ) 1) S₂ := fun v hv ↦ ⟨ht, hv⟩
    have hd_line2 : HasDerivWithinAt (fun v : ℝ ↦ (t, v)) ((0 : ℝ), 1) (Icc (0 : ℝ) 1) s :=
      (hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s (Icc (0 : ℝ) 1))
    exact (HasFDerivWithinAt.comp_hasDerivWithinAt s hF2 hd_line2 hmaps2).derivWithin
      (uniqueDiffOn_Icc_zero_one s hs)
  rw [derivWithin_congr (fun u hu ↦ hsnd u hu s hs) (hsnd t ht s hs), hd_fst_deriv,
    derivWithin_congr (fun v hv ↦ hfst t ht v hv) (hfst t ht s hs), hd_snd_deriv]
  exact hsymm

private theorem iteratedDerivWithin_derivWithin_snd_Icc_sq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ × ℝ → W} (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (j : ℕ) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin j (fun u ↦ derivWithin (fun v ↦ G (u, v)) (Icc (0 : ℝ) 1) s)
        (Icc (0 : ℝ) 1) t =
      derivWithin (fun v ↦ iteratedDerivWithin j (fun u ↦ G (u, v)) (Icc (0 : ℝ) 1) t)
        (Icc (0 : ℝ) 1) s := by
  induction j generalizing t s with
  | zero => simp
  | succ j ih =>
    let Gj : ℝ × ℝ → W := fun p ↦ iteratedDerivWithin j (fun u ↦ G (u, p.2)) (Icc (0 : ℝ) 1) p.1
    have hU2 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
    have hGj : ContDiffOn ℝ ∞ Gj (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) W
        (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).contDiff.comp_contDiffOn
          (contDiffOn_iteratedFDerivWithin hU2 hG j)).congr fun p hp ↦
        iteratedDerivWithin_fst_eq_iteratedFDerivWithin uniqueDiffOn_Icc_zero_one hG j hp.1 hp.2
    have hcongr1 : EqOn
        (iteratedDerivWithin j (fun u ↦ derivWithin (fun v ↦ G (u, v)) (Icc (0 : ℝ) 1) s)
          (Icc (0 : ℝ) 1))
        (fun u ↦ derivWithin (fun v ↦ Gj (u, v)) (Icc (0 : ℝ) 1) s) (Icc (0 : ℝ) 1) :=
      fun _ hu ↦ ih hu hs
    have hcongr2 : EqOn (fun v ↦ derivWithin (fun u ↦ Gj (u, v)) (Icc (0 : ℝ) 1) t)
        (fun v ↦ iteratedDerivWithin (j + 1) (fun u ↦ G (u, v)) (Icc (0 : ℝ) 1) t)
        (Icc (0 : ℝ) 1) := fun v _ ↦ by
      change derivWithin (iteratedDerivWithin j (fun u ↦ G (u, v)) (Icc (0 : ℝ) 1))
        (Icc (0 : ℝ) 1) t = iteratedDerivWithin (j + 1) (fun u ↦ G (u, v)) (Icc (0 : ℝ) 1) t
      rw [iteratedDerivWithin_succ]
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr1 (hcongr1 ht),
      symm_partial_deriv_Icc_sq hGj ht hs]
    exact derivWithin_congr (fun v hv ↦ hcongr2 hv) (hcongr2 hs)

/-- Differentiating in the second variable preserves vanishing order in the first variable. -/
theorem vanishesOrderInFst_deriv_snd
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_uniq : UniqueDiffOn ℝ K)
    {N : ℕ} {F : ℝ × E → W}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K))
    (hvan : VanishesOrderInFst N F K) :
    VanishesOrderInFst N
      (fun p : ℝ × E ↦ fderivWithin ℝ (fun y' ↦ F (p.1, y')) K p.2) K := by
  have hU_prod : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ K) := uniqueDiffOn_Icc_zero_one.prod hK_uniq
  intro j hj y hy
  have hslice_cont : ContDiffOn ℝ ∞
      (fun t : ℝ ↦ fderivWithin ℝ (fun y' ↦ F (t, y')) K y) (Icc (0 : ℝ) 1) :=
    (((hF.fderivWithin hU_prod (m := ∞) (by simp)).clm_comp
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × E ↦ ContinuousLinearMap.inr ℝ ℝ E) _)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, hy⟩)).congr
      fun t ht ↦ fderivWithin_snd_eq hK_uniq hF ht hy
  refine continuousLinearMap_eq_zero_of_sub_ker (hK_uniq y hy) _ fun y' hy' ↦ ?_
  let ev : (E →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W (y' - y)
  change ev (iteratedDerivWithin j (fun t ↦ fderivWithin ℝ (fun z ↦ F (t, z)) K y)
    (Icc (0 : ℝ) 1) 1) = 0
  rw [← clm_comp_iteratedDerivWithin ev j hslice_cont (right_mem_Icc.2 zero_le_one)]
  let G : ℝ × ℝ → W := fun p ↦ F (p.1, y + p.2 • (y' - y))
  have hG_cont : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hF.comp (contDiffOn_fst.prodMk (contDiffOn_const.add (contDiffOn_snd.smul contDiffOn_const)))
      fun p hp ↦ ⟨hp.1, hK_conv.add_smul_sub_mem hy hy' hp.2⟩
  have hd_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      ev (fderivWithin ℝ (fun z ↦ F (t, z)) K y) =
        derivWithin (fun s ↦ G (t, s)) (Icc (0 : ℝ) 1) 0 := by
    intro t ht
    have hdiff_F : DifferentiableWithinAt ℝ (fun z ↦ F (t, z)) K (y + (0 : ℝ) • (y' - y)) := by
      rw [zero_smul, add_zero]
      exact ((hF.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨ht, hz⟩)).differentiableOn (by simp)) y hy
    have hd_line : HasDerivAt (fun s : ℝ ↦ y + s • (y' - y)) (y' - y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y' - y)).const_add y
    have h0 := hdiff_F.hasFDerivWithinAt.comp_hasDerivWithinAt 0 hd_line.hasDerivWithinAt
      (fun s hs ↦ hK_conv.add_smul_sub_mem hy hy' hs)
    rw [zero_smul, add_zero] at h0
    exact (h0.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))).symm
  rw [iteratedDerivWithin_congr hd_seg (right_mem_Icc.2 zero_le_one),
    iteratedDerivWithin_derivWithin_snd_Icc_sq hG_cont j (right_mem_Icc.2 zero_le_one)
      (left_mem_Icc.2 zero_le_one)]
  have hvan_G : ∀ s ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin j (fun u ↦ G (u, s)) (Icc (0 : ℝ) 1) 1 = 0 :=
    fun s hs ↦ hvan j hj (y + s • (y' - y)) (hK_conv.add_smul_sub_mem hy hy' hs)
  rw [derivWithin_congr hvan_G (hvan_G 0 (left_mem_Icc.2 zero_le_one))]; simp

private theorem norm_iteratedFDerivWithin_comp_levinMapT_le_aux
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_uniq : UniqueDiffOn ℝ K)
    (k : ℕ) :
    ∀ {W : Type max uE uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {N : ℕ} (_hk : k ≤ N) {F : ℝ × E → W}
      (_hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K))
      (_hvan : VanishesOrderInFst N F K),
      ∃ C ≥ 0, ∀ n ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
        ‖iteratedFDerivWithin ℝ k (fun p : ℝ × E ↦ F (levinMapT^[n] p.1, p.2))
          (Icc (0 : ℝ) 1 ×ˢ K) (t, y)‖ ≤ C / (n : ℝ) ^ (N + 1 - k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro W _ _ N hk F hF hvan
    cases k with
    | zero =>
      obtain ⟨C, hC0, hC⟩ := norm_le_mul_one_sub_pow_of_vanishesOrderInFst hK_comp hK_uniq hF hvan
      refine ⟨C, hC0, fun n hn t ht y hy ↦ ?_⟩
      rw [norm_iteratedFDerivWithin_zero, Nat.sub_zero]
      have hTn := levinMapT_iterate_mem_Icc n ht
      have hsub := one_sub_levinMapT_iterate_le hn ht.2
      have hsub0 : 0 ≤ 1 - levinMapT^[n] t := sub_nonneg.2 hTn.2
      calc ‖F (levinMapT^[n] t, y)‖
          ≤ C * (1 - levinMapT^[n] t) ^ (N + 1) := hC _ hTn y hy
        _ ≤ C * (1 / (n : ℝ)) ^ (N + 1) := by gcongr
        _ = C / (n : ℝ) ^ (N + 1) := by rw [one_div, inv_pow, div_eq_mul_inv]
    | succ k =>
      have hN1 : 1 ≤ N := Nat.one_le_of_lt hk
      let S : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ K
      have hU : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_zero_one.prod hK_uniq
      let smulFst : W →L[ℝ] ((ℝ × E) →L[ℝ] W) :=
        ContinuousLinearMap.smulRightL ℝ (ℝ × E) W (ContinuousLinearMap.fst ℝ ℝ E)
      let compSnd : (E →L[ℝ] W) →L[ℝ] ((ℝ × E) →L[ℝ] W) :=
        (ContinuousLinearMap.compL ℝ (ℝ × E) E W).flip (ContinuousLinearMap.snd ℝ ℝ E)
      let G₁ : ℝ × E → (ℝ × E) →L[ℝ] W :=
        fun p ↦ smulFst (derivWithin (fun s ↦ F (s, p.2)) (Icc (0 : ℝ) 1) p.1)
      let G₂ : ℝ × E → (ℝ × E) →L[ℝ] W :=
        fun p ↦ compSnd (fderivWithin ℝ (fun y' ↦ F (p.1, y')) K p.2)
      have hG₁_cont : ContDiffOn ℝ ∞ G₁ S :=
        smulFst.contDiff.comp_contDiffOn (contDiffOn_derivWithin_fst hK_uniq hF)
      have hG₂_cont : ContDiffOn ℝ ∞ G₂ S := by
        have hcomp := (hF.fderivWithin hU (m := ∞) (by simp)).clm_comp
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × E ↦
            (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)) S)
        refine hcomp.congr fun p hp ↦ DFunLike.ext _ _ fun q ↦ ?_
        simp [G₂, compSnd, fderivWithin_snd_eq hK_uniq hF hp.1 hp.2]
      have hG₁_van : VanishesOrderInFst (N - 1) G₁ K := fun j hj y hy ↦ by
        have hsc : ContDiffOn ℝ ∞
            (fun t : ℝ ↦ derivWithin (fun s ↦ F (s, y)) (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) :=
          (contDiffOn_derivWithin_fst hK_uniq hF).comp
            (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, hy⟩)
        change iteratedDerivWithin j (fun t ↦ smulFst (derivWithin (fun s ↦ F (s, y))
          (Icc (0 : ℝ) 1) t)) (Icc (0 : ℝ) 1) 1 = 0
        rw [clm_comp_iteratedDerivWithin smulFst j hsc (right_mem_Icc.2 zero_le_one),
          vanishesOrderInFst_deriv_fst_pred hN1 hvan j hj y hy, map_zero]
      have hG₂_van : VanishesOrderInFst N G₂ K := fun j hj y hy ↦ by
        have hsc : ContDiffOn ℝ ∞
            (fun t : ℝ ↦ fderivWithin ℝ (fun y' ↦ F (t, y')) K y) (Icc (0 : ℝ) 1) :=
          (((hF.fderivWithin hU (m := ∞) (by simp)).clm_comp
            (contDiffOn_const : ContDiffOn ℝ ∞
              (fun _ : ℝ × E ↦ ContinuousLinearMap.inr ℝ ℝ E) S)).comp
            (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, hy⟩)).congr
            fun t ht ↦ fderivWithin_snd_eq hK_uniq hF ht hy
        change iteratedDerivWithin j (fun t ↦ compSnd (fderivWithin ℝ (fun y' ↦ F (t, y')) K y))
          (Icc (0 : ℝ) 1) 1 = 0
        rw [clm_comp_iteratedDerivWithin compSnd j hsc (right_mem_Icc.2 zero_le_one),
          vanishesOrderInFst_deriv_snd hK_conv hK_uniq hF hvan j hj y hy, map_zero]
      have hC₁ : ∀ i : ℕ, ∃ C ≥ 0, i ≤ k → ∀ n ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
          ‖iteratedFDerivWithin ℝ (k - i) (fun p : ℝ × E ↦ G₁ (levinMapT^[n] p.1, p.2))
            S (t, y)‖ ≤ C / (n : ℝ) ^ ((N - 1) + 1 - (k - i)) := fun i ↦ by
        by_cases hik : i ≤ k
        · obtain ⟨C, hC0, hC⟩ := ih (k - i) (by omega) (by omega) hG₁_cont hG₁_van
          exact ⟨C, hC0, fun _ ↦ hC⟩
        · exact ⟨0, le_rfl, fun h ↦ absurd h hik⟩
      choose C₁ hC₁_nonneg hC₁_le using hC₁
      obtain ⟨C₂, hC₂_nonneg, hC₂_le⟩ := ih k (Nat.lt_succ_self k) (Nat.le_of_succ_le hk)
        hG₂_cont hG₂_van
      let M₁ : ℝ := ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((i + 1).factorial : ℝ) * C₁ i
      have hM₁_nonneg : 0 ≤ M₁ :=
        Finset.sum_nonneg fun i _ ↦ by have := hC₁_nonneg i; positivity
      refine ⟨M₁ + C₂, add_nonneg hM₁_nonneg hC₂_nonneg, fun n hn t ht y hy ↦ ?_⟩
      let Φ : ℝ × E → ℝ × E := fun p ↦ (levinMapT^[n] p.1, p.2)
      let a : ℝ × E → ℝ := fun p ↦ derivWithin (fun s ↦ levinMapT^[n] s) (Icc (0 : ℝ) 1) p.1
      have hΦ_maps : MapsTo Φ S S := fun p hp ↦ ⟨levinMapT_iterate_mem_Icc n hp.1, hp.2⟩
      have hΦ_cont : ContDiffOn ℝ ∞ Φ S :=
        ((contDiffOn_levinMapT_iterate n).comp contDiffOn_fst
          (fun (p : ℝ × E) (hp : p ∈ S) ↦ hp.1)).prodMk contDiffOn_snd
      have ha_cont : ContDiffOn ℝ ∞ a S :=
        (((contDiffOn_levinMapT_iterate n).fderivWithin uniqueDiffOn_Icc_zero_one (m := ∞)
          (by simp)).clm_apply contDiffOn_const |>.comp contDiffOn_fst
          (fun (p : ℝ × E) (hp : p ∈ S) ↦ hp.1)).congr fun _ _ ↦ rfl
      have hG₁Φ_cont : ContDiffOn ℝ ∞ (G₁ ∘ Φ) S := hG₁_cont.comp hΦ_cont hΦ_maps
      have hG₂Φ_cont : ContDiffOn ℝ ∞ (G₂ ∘ Φ) S := hG₂_cont.comp hΦ_cont hΦ_maps
      have hderiv_eq : EqOn (fderivWithin ℝ (F ∘ Φ) S) (fun p ↦ a p • G₁ (Φ p) + G₂ (Φ p)) S := by
        intro p hp
        have hdF : HasFDerivWithinAt F (fderivWithin ℝ F S (Φ p)) S (Φ p) :=
          ((hF.differentiableOn (by simp)) (Φ p) (hΦ_maps hp)).hasFDerivWithinAt
        have hdT : HasDerivWithinAt (fun s ↦ levinMapT^[n] s) (a p) (Icc (0 : ℝ) 1) p.1 :=
          (((contDiffOn_levinMapT_iterate n).differentiableOn (by simp)) p.1 hp.1).hasDerivWithinAt
        have hd_fst := hdT.comp_hasFDerivWithinAt p
          (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivWithinAt
          (fun (q : ℝ × E) (hq : q ∈ S) ↦ hq.1)
        rw [(hdF.comp p (hd_fst.prodMk (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivWithinAt)
          hΦ_maps).fderivWithin (hU p hp)]
        have h1 : fderivWithin ℝ F S (Φ p) (1, (0 : E)) =
            derivWithin (fun s ↦ F (s, p.2)) (Icc (0 : ℝ) 1) (levinMapT^[n] p.1) := by
          have h := iteratedDerivWithin_fst_eq_iteratedFDerivWithin hK_uniq hF 1
            (levinMapT_iterate_mem_Icc n hp.1) hp.2
          rw [iteratedDerivWithin_one, iteratedFDerivWithin_one_apply (hU (Φ p) (hΦ_maps hp))] at h
          exact h.symm
        have h2 := fderivWithin_snd_eq hK_uniq hF (levinMapT_iterate_mem_Icc n hp.1) hp.2
        refine DFunLike.ext _ _ fun q ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, G₁, G₂, smulFst,
          compSnd, Φ]
        rw [show ((a p • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) q =
            (a p * q.1) • (1, (0 : E)) + (0, q.2) by ext <;> simp, map_add, map_smul, h1]
        have h2q : fderivWithin ℝ F S (levinMapT^[n] p.1, p.2) (0, q.2) =
            fderivWithin ℝ (fun y' ↦ F (levinMapT^[n] p.1, y')) K p.2 q.2 := by
          simpa using (DFunLike.congr_fun h2 q.2).symm
        rw [h2q]; simp [smul_smul, mul_comm]
      rw [← norm_iteratedFDerivWithin_fderivWithin hU ⟨ht, hy⟩]
      change ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ (F ∘ Φ) S) S (t, y)‖ ≤ _
      rw [iteratedFDerivWithin_congr hderiv_eq ⟨ht, hy⟩]
      change ‖iteratedFDerivWithin ℝ k (a • (G₁ ∘ Φ) + (G₂ ∘ Φ)) S (t, y)‖ ≤ _
      rw [iteratedFDerivWithin_add_apply
        (((ha_cont.smul hG₁Φ_cont).contDiffWithinAt ⟨ht, hy⟩).of_le
          (mod_cast (le_top : (k : ENat) ≤ ⊤)))
        ((hG₂Φ_cont.contDiffWithinAt ⟨ht, hy⟩).of_le (mod_cast (le_top : (k : ENat) ≤ ⊤)))
        hU ⟨ht, hy⟩]
      have hterm1 : ‖iteratedFDerivWithin ℝ k (a • (G₁ ∘ Φ)) S (t, y)‖ ≤
          M₁ / (n : ℝ) ^ (N + 1 - (k + 1)) := by
        refine (norm_iteratedFDerivWithin_smul_le ha_cont hG₁Φ_cont hU ⟨ht, hy⟩
          (n := k) (by simp)).trans ?_
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Finset.mem_range_succ_iff.1 hi
        have ha_b : ‖iteratedFDerivWithin ℝ i a S (t, y)‖ ≤ ((i + 1).factorial : ℝ) * (n : ℝ) ^ i :=
          norm_iteratedFDerivWithin_levinMapT_iterate_fst_le hK_uniq hn ht hy (k := i)
        have hG1_b : ‖iteratedFDerivWithin ℝ (k - i) (G₁ ∘ Φ) S (t, y)‖ ≤
            C₁ i / (n : ℝ) ^ ((N - 1) + 1 - (k - i)) := hC₁_le i hik n hn t ht y hy
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i a S (t, y)‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (G₁ ∘ Φ) S (t, y)‖
            ≤ (k.choose i : ℝ) * (((i + 1).factorial : ℝ) * (n : ℝ) ^ i) *
                (C₁ i / (n : ℝ) ^ ((N - 1) + 1 - (k - i))) := by gcongr
          _ = ((k.choose i : ℝ) * ((i + 1).factorial : ℝ) * C₁ i) /
                (n : ℝ) ^ (N + 1 - (k + 1)) := by
              rw [show (N - 1) + 1 - (k - i) = (N + 1 - (k + 1)) + i by omega, pow_add]
              field_simp [hn_pos.ne']
      have hterm2 : ‖iteratedFDerivWithin ℝ k (G₂ ∘ Φ) S (t, y)‖ ≤
          C₂ / (n : ℝ) ^ (N + 1 - (k + 1)) := by
        refine (hC₂_le n hn t ht y hy).trans ?_
        have hpow : (n : ℝ) ^ (N + 1 - (k + 1)) ≤ (n : ℝ) ^ (N + 1 - k) :=
          pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
        gcongr
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- For `F` vanishing to order `N` in its first coordinate at `t = 1`, the `k`-th Fréchet
derivative of `(t, y) ↦ F (levinMapT^[n] t, y)` on `Icc 0 1 ×ˢ K` decays as
`O(n^{-(N + 1 - k)})` for all `k ≤ N` and `n ≥ 1`. -/
theorem norm_iteratedFDerivWithin_comp_levinMapT_le
    {E : Type uE} {W : Type uW} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_uniq : UniqueDiffOn ℝ K)
    {N k : ℕ} (hk : k ≤ N) {F : ℝ × E → W}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ K))
    (hvan : VanishesOrderInFst N F K) :
    ∃ C ≥ 0, ∀ n ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × E ↦ F (levinMapT^[n] p.1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ K) (t, y)‖ ≤ C / (n : ℝ) ^ (N + 1 - k) := by
  let Wu : Type max uE uW := ULift.{uE, uW} W
  have isoW : Wu ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.ulift ℝ W
  let Fu : ℝ × E → Wu := isoW.symm ∘ F
  have hFu_van : VanishesOrderInFst N Fu K := fun j hj y hy ↦ by
    have hcont_y : ContDiffOn ℝ ∞ (fun t : ℝ ↦ F (t, y)) (Icc (0 : ℝ) 1) :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, hy⟩)
    let L : W →L[ℝ] Wu := isoW.symm.toContinuousLinearEquiv.toContinuousLinearMap
    change iteratedDerivWithin j (fun t ↦ L (F (t, y))) (Icc (0 : ℝ) 1) 1 = 0
    rw [clm_comp_iteratedDerivWithin L j hcont_y (right_mem_Icc.2 zero_le_one),
      hvan j hj y hy, map_zero]
  obtain ⟨C, hC0, hC⟩ := norm_iteratedFDerivWithin_comp_levinMapT_le_aux
    hK_comp hK_conv hK_uniq k hk (isoW.symm.contDiff.comp_contDiffOn hF) hFu_van
  refine ⟨C, hC0, fun n hn t ht y hy ↦ ?_⟩
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ K) := uniqueDiffOn_Icc_zero_one.prod hK_uniq
  rw [← LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left isoW.symm
    (fun p : ℝ × E ↦ F (levinMapT^[n] p.1, p.2)) hU ⟨ht, hy⟩ k]
  exact hC n hn t ht y hy

private theorem derivWithin_one_sub_pow_mul (k : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ (k + 1) * ψ s) (Icc (0 : ℝ) 1) t =
      -(((k + 1 : ℕ) : ℂ) * (((1 - t : ℝ) : ℂ) ^ k * ψ t)) +
        ((1 - t : ℝ) : ℂ) ^ (k + 1) * derivWithin ψ (Icc (0 : ℝ) 1) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ)) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (Complex.ofRealCLM (-1)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_neg, Complex.ofReal_one] using h2
  have hpow : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ (k + 1))
      (-((k + 1 : ℕ) : ℂ) * ((1 - t : ℝ) : ℂ) ^ k) t := by
    have h0 := hlin.pow (k + 1)
    rw [Nat.add_sub_cancel] at h0; convert h0 using 1; ring
  have hψt := ((hψ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hd := (hpow.hasDerivWithinAt.mul hψt).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  change derivWithin ((fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ (k + 1)) * ψ) (Icc (0 : ℝ) 1) t = _
  rw [hd]; ring

private theorem iteratedDerivWithin_one_sub_pow_mul (j k : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) 1)) :
    iteratedDerivWithin j (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ k * ψ t) (Icc (0 : ℝ) 1) 1 =
      if j < k then 0 else
        if j = k then (-1 : ℂ) ^ k * (k.factorial : ℂ) * ψ 1 else
          iteratedDerivWithin j (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ k * ψ t) (Icc (0 : ℝ) 1) 1 := by
  induction j generalizing k ψ with
  | zero => cases k <;> simp
  | succ j ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hψ' : ContDiffOn ℝ ∞ (derivWithin ψ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
        ((hψ.fderivWithin uniqueDiffOn_Icc_zero_one (m := ∞) (by simp)).clm_apply
          contDiffOn_const).congr fun _ _ ↦ rfl
      have h1_t : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (Icc (0 : ℝ) 1) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_id)
      have hterm1_cont : ContDiffOn ℝ ∞
          (fun s : ℝ ↦ -(((k + 1 : ℕ) : ℂ) * (((1 - s : ℝ) : ℂ) ^ k * ψ s))) (Icc (0 : ℝ) 1) :=
        (contDiffOn_const.mul ((h1_t.pow k).mul hψ)).neg
      have hterm2_cont : ContDiffOn ℝ ∞
          (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ (k + 1) * derivWithin ψ (Icc (0 : ℝ) 1) s)
          (Icc (0 : ℝ) 1) := (h1_t.pow (k + 1)).mul hψ'
      have hstep :
          iteratedDerivWithin (j + 1) (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (k + 1) * ψ t)
              (Icc (0 : ℝ) 1) 1 =
            -(((k + 1 : ℕ) : ℂ) *
              iteratedDerivWithin j (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ k * ψ s) (Icc (0 : ℝ) 1) 1) +
              iteratedDerivWithin j
                (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ (k + 1) * derivWithin ψ (Icc (0 : ℝ) 1) s)
                (Icc (0 : ℝ) 1) 1 := by
        rw [iteratedDerivWithin_succ',
          iteratedDerivWithin_congr (fun t ht ↦ derivWithin_one_sub_pow_mul k hψ ht)
            (right_mem_Icc.2 zero_le_one)]
        change iteratedDerivWithin j
          ((fun s ↦ -(((k + 1 : ℕ) : ℂ) * (((1 - s : ℝ) : ℂ) ^ k * ψ s))) +
            (fun s ↦ ((1 - s : ℝ) : ℂ) ^ (k + 1) * derivWithin ψ (Icc (0 : ℝ) 1) s))
          (Icc (0 : ℝ) 1) 1 = _
        rw [iteratedDerivWithin_add (right_mem_Icc.2 zero_le_one) uniqueDiffOn_Icc_zero_one
          ((hterm1_cont 1 (right_mem_Icc.2 zero_le_one)).of_le (mod_cast (le_top : (j : ENat) ≤ ⊤)))
          ((hterm2_cont 1 (right_mem_Icc.2 zero_le_one)).of_le
            (mod_cast (le_top : (j : ENat) ≤ ⊤))),
          iteratedDerivWithin_fun_neg, iteratedDerivWithin_const_mul_field]
      by_cases hlt : j + 1 < k + 1
      · simp only [hlt, ↓reduceIte]
        have h1 := ih k hψ; have h2 := ih (k + 1) hψ'
        simp only [show j < k by omega, show j < k + 1 by omega, ↓reduceIte] at h1 h2
        rw [hstep, h1, h2]; simp
      · by_cases heq : j + 1 = k + 1
        · obtain rfl : j = k := Nat.succ.inj heq
          simp only [lt_irrefl, ↓reduceIte]
          have h1 := ih j hψ; have h2 := ih (j + 1) hψ'
          simp only [lt_irrefl, ↓reduceIte] at h1
          simp only [show j < j + 1 by omega, ↓reduceIte] at h2
          rw [hstep, h1, h2, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
        · simp only [hlt, heq, ↓reduceIte]

/-- Telescoping identity for weighted differences along iterates of `levinMapT`. -/
theorem sum_pow_mul_sub_levinMapT_iterate {E : Type*} (z : ℂ) (P : ℝ × E → ℂ)
    (t : ℝ) (y : E) (M : ℕ) :
    (∑ n ∈ Finset.range M,
      z ^ n * (z * P (levinMapT^[n + 1] t, y) - P (levinMapT^[n] t, y))) =
      z ^ M * P (levinMapT^[M] t, y) - P (t, y) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Parameterized Taylor-peeling theorem: for `z ≠ 1` and `g ∈ C^∞([0, 1] × K, ℂ)` vanishing at
`t = 1`, there exists a smooth peeling polynomial `P` vanishing at `t = 1` such that
`g - (z * P ∘ (T × id) - P)` vanishes to order `N` in `t` at `t = 1`. -/
theorem exists_peelPoly_of_vanishesZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_uniq : UniqueDiffOn ℝ K)
    {z : ℂ} (hz : z ≠ 1) (N : ℕ) {g : ℝ × E → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ K))
    (hg1 : ∀ y ∈ K, g (1, y) = 0) :
    ∃ P : ℝ × E → ℂ,
      ContDiffOn ℝ ∞ P (Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ y ∈ K, P (1, y) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ M : ℕ,
        (∑ n ∈ Finset.range M,
          z ^ n * (z * P (levinMapT^[n + 1] t, y) - P (levinMapT^[n] t, y))) =
          z ^ M * P (levinMapT^[M] t, y) - P (t, y)) ∧
      VanishesOrderInFst N (fun p ↦ g p - (z * P (levinMapT p.1, p.2) - P p)) K := by
  have hU_prod : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ K) := uniqueDiffOn_Icc_zero_one.prod hK_uniq
  suffices hrec : ∀ m : ℕ, ∃ P : ℝ × E → ℂ,
      ContDiffOn ℝ ∞ P (Icc (0 : ℝ) 1 ×ˢ K) ∧ (∀ y ∈ K, P (1, y) = 0) ∧
      VanishesOrderInFst m (fun p ↦ g p - (z * P (levinMapT p.1, p.2) - P p)) K by
    obtain ⟨P, hP_cont, hP1, hP_van⟩ := hrec N
    exact ⟨P, hP_cont, hP1, fun t _ y _ M ↦ sum_pow_mul_sub_levinMapT_iterate z P t y M, hP_van⟩
  intro m
  induction m with
  | zero =>
    refine ⟨0, contDiffOn_const, fun _ _ ↦ rfl, fun j hj y hy ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj; simpa using hg1 y hy
  | succ m ih =>
    obtain ⟨Pm, hPm_cont, hPm1, hPm_van⟩ := ih
    let Rm : ℝ × E → ℂ := fun p ↦ g p - (z * Pm (levinMapT p.1, p.2) - Pm p)
    have hT_cont : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (levinMapT p.1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ K) := by
      have h1 : ContDiffOn ℝ ∞ levinMapT (Icc (0 : ℝ) 1) := by
        simpa only [Function.iterate_one] using contDiffOn_levinMapT_iterate 1
      exact (h1.comp contDiffOn_fst
        (fun (p : ℝ × E) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ K) ↦ hp.1)).prodMk contDiffOn_snd
    have hT_maps : MapsTo (fun p : ℝ × E ↦ (levinMapT p.1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ K) (Icc (0 : ℝ) 1 ×ˢ K) :=
      fun p hp ↦ ⟨by simpa only [Function.iterate_one] using levinMapT_iterate_mem_Icc 1 hp.1, hp.2⟩
    have hRm_cont : ContDiffOn ℝ ∞ Rm (Icc (0 : ℝ) 1 ×ˢ K) :=
      hg.sub ((contDiffOn_const.mul (hPm_cont.comp hT_cont hT_maps)).sub hPm_cont)
    let denom : ℂ := (z - 1) * (-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ)
    have hdenom_ne : denom ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hz) (pow_ne_zero _ (by norm_num)))
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    let c : E → ℂ := fun y ↦
      iteratedDerivWithin (m + 1) (fun t : ℝ ↦ Rm (t, y)) (Icc (0 : ℝ) 1) 1 / denom
    have hc_cont : ContDiffOn ℝ ∞ c K := by
      have hc' : ContDiffOn ℝ ∞ (fun y : E ↦
          iteratedFDerivWithin ℝ (m + 1) Rm (Icc (0 : ℝ) 1 ×ˢ K) (1, y)
            (fun _ ↦ (1, (0 : E))) / denom) K :=
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ ℝ × E) ℂ
          (fun _ ↦ ((1 : ℝ), (0 : E)))).contDiff.comp_contDiffOn
            (contDiffOn_iteratedFDerivWithin hU_prod hRm_cont (m + 1))).comp
          (contDiffOn_const.prodMk contDiffOn_id)
          (fun (y : E) (hy : y ∈ K) ↦ ⟨right_mem_Icc.2 zero_le_one, hy⟩)).div_const denom
      refine hc'.congr fun y hy ↦ ?_
      simp only [c]
      rw [iteratedDerivWithin_fst_eq_iteratedFDerivWithin hK_uniq hRm_cont (m + 1)
        (right_mem_Icc.2 zero_le_one) hy]
    let Q : ℝ × E → ℂ := fun p ↦ c p.2 * ((1 - p.1 : ℝ) : ℂ) ^ (m + 1)
    let P : ℝ × E → ℂ := fun p ↦ Pm p + Q p
    have hQ_cont : ContDiffOn ℝ ∞ Q (Icc (0 : ℝ) 1 ×ˢ K) :=
      (hc_cont.comp contDiffOn_snd (fun (p : ℝ × E) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ K) ↦ hp.2)).mul
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn
          (contDiffOn_const.sub contDiffOn_fst)).pow (m + 1))
    refine ⟨P, hPm_cont.add hQ_cont, fun y hy ↦ by simp [P, Q, hPm1 y hy], fun j hj y hy ↦ ?_⟩
    have hR_eq : ∀ t : ℝ, g (t, y) - (z * P (levinMapT t, y) - P (t, y)) =
        Rm (t, y) - c y * (z * ((1 - levinMapT t : ℝ) : ℂ) ^ (m + 1) -
          ((1 - t : ℝ) : ℂ) ^ (m + 1)) := fun t ↦ by simp only [Rm, P, Q]; ring
    have h1_sub_T : EqOn (fun t : ℝ ↦ ((1 - levinMapT t : ℝ) : ℂ) ^ (m + 1))
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (m + 1) * (((2 - t : ℝ) : ℂ)⁻¹) ^ (m + 1))
        (Icc (0 : ℝ) 1) := fun t ht ↦ by
      have h2t : (2 - t : ℝ) ≠ 0 := by linarith [ht.2]
      have h1T : 1 - levinMapT t = (1 - t) * (2 - t)⁻¹ := by
        rw [levinMapT_apply]; field_simp [h2t]; ring
      dsimp only; rw [h1T, Complex.ofReal_mul, Complex.ofReal_inv, mul_pow]
    let ψ₁ : ℝ → ℂ := fun _ ↦ 1
    let ψ₂ : ℝ → ℂ := fun t ↦ (((2 - t : ℝ) : ℂ)⁻¹) ^ (m + 1)
    have hψ₁ : ContDiffOn ℝ ∞ ψ₁ (Icc (0 : ℝ) 1) := contDiffOn_const
    have hψ₂ : ContDiffOn ℝ ∞ ψ₂ (Icc (0 : ℝ) 1) :=
      (ContDiffOn.inv (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_const.sub contDiffOn_id)) fun t ht ↦
        Complex.ofReal_ne_zero.2 (by change (2 - t : ℝ) ≠ 0; linarith [ht.2])).pow (m + 1)
    have hslice_Rm : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Rm (t, y)) (Icc (0 : ℝ) 1) :=
      hRm_cont.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, hy⟩)
    have hslice_p1 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (m + 1)) (Icc (0 : ℝ) 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_id)).pow (m + 1)
    have hslice_p2 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((1 - levinMapT t : ℝ) : ℂ) ^ (m + 1))
        (Icc (0 : ℝ) 1) := (hslice_p1.mul hψ₂).congr fun t ht ↦ h1_sub_T ht
    have hslice_sub : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ c y * (z * ((1 - levinMapT t : ℝ) : ℂ) ^ (m + 1) -
          ((1 - t : ℝ) : ℂ) ^ (m + 1))) (Icc (0 : ℝ) 1) :=
      contDiffOn_const.mul ((contDiffOn_const.mul hslice_p2).sub hslice_p1)
    rw [iteratedDerivWithin_congr (fun t _ ↦ hR_eq t) (right_mem_Icc.2 zero_le_one)]
    change iteratedDerivWithin j ((fun t ↦ Rm (t, y)) - (fun t ↦ c y *
      (z * ((1 - levinMapT t : ℝ) : ℂ) ^ (m + 1) - ((1 - t : ℝ) : ℂ) ^ (m + 1))))
      (Icc (0 : ℝ) 1) 1 = 0
    rw [iteratedDerivWithin_sub (right_mem_Icc.2 zero_le_one) uniqueDiffOn_Icc_zero_one
      ((hslice_Rm 1 (right_mem_Icc.2 zero_le_one)).of_le (mod_cast (le_top : (j : ENat) ≤ ⊤)))
      ((hslice_sub 1 (right_mem_Icc.2 zero_le_one)).of_le (mod_cast (le_top : (j : ENat) ≤ ⊤))),
      iteratedDerivWithin_const_mul_field]
    change iteratedDerivWithin j (fun t ↦ Rm (t, y)) (Icc (0 : ℝ) 1) 1 -
      c y * iteratedDerivWithin j ((fun t ↦ z * ((1 - levinMapT t : ℝ) : ℂ) ^ (m + 1)) -
        (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (m + 1))) (Icc (0 : ℝ) 1) 1 = 0
    rw [iteratedDerivWithin_sub (right_mem_Icc.2 zero_le_one) uniqueDiffOn_Icc_zero_one
      (((contDiffOn_const.mul hslice_p2) 1 (right_mem_Icc.2 zero_le_one)).of_le
        (mod_cast (le_top : (j : ENat) ≤ ⊤)))
      ((hslice_p1 1 (right_mem_Icc.2 zero_le_one)).of_le (mod_cast (le_top : (j : ENat) ≤ ⊤))),
      iteratedDerivWithin_const_mul_field,
      iteratedDerivWithin_congr (fun t ht ↦ h1_sub_T ht) (right_mem_Icc.2 zero_le_one)]
    have h_pow1 := iteratedDerivWithin_one_sub_pow_mul j (m + 1) hψ₁
    have h_pow2 := iteratedDerivWithin_one_sub_pow_mul j (m + 1) hψ₂
    have h_pow1' : iteratedDerivWithin j (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (m + 1))
        (Icc (0 : ℝ) 1) 1 =
        iteratedDerivWithin j (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (m + 1) * ψ₁ t)
          (Icc (0 : ℝ) 1) 1 := by simp [ψ₁]
    rw [h_pow1', h_pow1, h_pow2]
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · simp only [hlt, ↓reduceIte]
      rw [hPm_van j (Nat.lt_succ_iff.1 hlt) y hy]; simp
    · simp only [lt_irrefl, ↓reduceIte]
      have hψ₁1 : ψ₁ 1 = 1 := rfl
      have hψ₂1 : ψ₂ 1 = 1 := by norm_num [ψ₂]
      rw [hψ₁1, hψ₂1, mul_one, show z * ((-1 : ℂ) ^ (m + 1) * ↑(m + 1)!) -
        (-1 : ℂ) ^ (m + 1) * ↑(m + 1)! = denom by simp only [denom]; ring]
      simp only [c]; rw [div_mul_cancel₀ _ hdenom_ne, sub_self]

/-- One-dimensional specialization of `exists_peelPoly_of_vanishesZero`. -/
theorem exists_peelPoly_of_vanishesZero_real
    {z : ℂ} (hz : z ≠ 1) (N : ℕ) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1))
    (hg1 : g 1 = 0) :
    ∃ P : ℝ → ℂ,
      ContDiffOn ℝ ∞ P (Icc (0 : ℝ) 1) ∧
      P 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ M : ℕ,
        (∑ n ∈ Finset.range M,
          z ^ n * (z * P (levinMapT^[n + 1] t) - P (levinMapT^[n] t))) =
          z ^ M * P (levinMapT^[M] t) - P t) ∧
      (∀ j ≤ N, iteratedDerivWithin j (fun t ↦ g t - (z * P (levinMapT t) - P t))
        (Icc (0 : ℝ) 1) 1 = 0) := by
  let g' : ℝ × (Fin 0 → ℝ) → ℂ := fun p ↦ g p.1
  have hg' : ContDiffOn ℝ ∞ g' (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Fin 0 → ℝ))) :=
    hg.comp contDiffOn_fst (fun p hp ↦ hp.1)
  obtain ⟨P', hP'_cont, hP'1, hP'_tele, hP'_van⟩ :=
    exists_peelPoly_of_vanishesZero uniqueDiffOn_univ hz N hg' (fun _ _ ↦ hg1)
  refine ⟨fun t ↦ P' (t, 0), ?_, hP'1 0 (mem_univ _), ?_, ?_⟩
  · exact hP'_cont.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, mem_univ _⟩)
  · exact fun t ht M ↦ hP'_tele t ht 0 (mem_univ _) M
  · exact fun j hj ↦ hP'_van j hj 0 (mem_univ _)

end TaylorPeeling

end Papers.arxiv_2609_06152
