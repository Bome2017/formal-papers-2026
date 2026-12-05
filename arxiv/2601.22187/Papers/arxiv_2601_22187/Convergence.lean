module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A root finding method with
   arbitrary order of convergence", arXiv:2601.22187 (v2), https://arxiv.org/abs/2601.22187.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_22187.Derivatives

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence and Arbitrary Order of Convergence

Formalizes the local Banach contraction argument and the Taylor-remainder asymptotic order analysis
for `fixedPointFun a M P` around `r = a ^ ((1 : ℝ) / M)`:

1. `banach_fixedPoint_closed_convex`, `banach_fixedPoint_closed_interval`, and
   `banach_closed_subset_counterexample`: the 1D `C^1` Banach fixed-point theorem on a nonempty
   closed convex subset `U ⊆ ℝ` and on a closed nonempty interval `Set.Icc c d`, together with a
   globally `C^1(ℝ)` cubic Hermite counterexample showing that dropping nonemptiness and convexity
   (assuming only closedness of `U`) breaks the Section 2.3 fixed-point claim.
2. `exists_contraction_interval`: existence of `δ > 0` such that on `U_δ = Icc (r - δ) (r + δ)`,
   `fixedPointFun a M P` maps `U_δ` into `U_δ`, satisfies `|F'(x)| ≤ L < 1`, and has
   `iteratedDeriv (P + 1) F x ≠ 0`.
3. `fixedPointFun_sub_root_eq_taylor`: Taylor expansion of degree `P` at `r` with Lagrange
   remainder of order `P + 1`, giving
   `F(x) - r = (F^{(P + 1)}(ξ) / (P + 1)!) * (x - r) ^ (P + 1)`.
4. `exists_basin_tendsto_order_of_convergence`, `tendsto_order_of_convergence`,
   `hasAsymptoticErrorConst_fixedPointFun`, `hasConvergenceOrderAt_fixedPointFun`,
   `not_hasConvergenceOrderAt_fixedPointFun_succ`, and `main_theorem`: for `x₀` sufficiently close
   to `r`, `fixedPointSeq a M P x₀ n → r` with exact order `P + 1` (`=O[𝓝 r]` and not `=O[𝓝 r]`
   of order `P + 2`) and nonzero asymptotic error constant `asymptoticErrorConst a M P`.

## Main declarations

- `Papers.arxiv_2601_22187.banach_fixedPoint_closed_convex`
- `Papers.arxiv_2601_22187.banach_fixedPoint_closed_interval`
- `Papers.arxiv_2601_22187.banach_closed_subset_counterexample`
- `Papers.arxiv_2601_22187.asymptoticErrorConst_ne_zero`
- `Papers.arxiv_2601_22187.exists_contraction_interval`
- `Papers.arxiv_2601_22187.fixedPointFun_sub_root_eq_taylor`
- `Papers.arxiv_2601_22187.hasAsymptoticErrorConst_fixedPointFun`
- `Papers.arxiv_2601_22187.hasConvergenceOrderAt_fixedPointFun`
- `Papers.arxiv_2601_22187.not_hasConvergenceOrderAt_fixedPointFun_succ`
- `Papers.arxiv_2601_22187.tendsto_order_of_convergence`
- `Papers.arxiv_2601_22187.exists_basin_tendsto_order_of_convergence`
- `Papers.arxiv_2601_22187.main_theorem`

## Source correspondence

- `fp_rootfinding_by_integral.tex` (Section 1 Theorem (a)–(c),
  Section 2.3, and Section 2.4).

## Formalization notes

- Section 2.3 (`fp_rootfinding_by_integral.tex`, lines 391–406 and
  1112–1128, `arXiv:2601.22187v2`): the stated 1D Banach fixed-point theorem assumes only that
  `U ⊆ ℝ` is closed, omitting nonemptiness and convexity (which hold for the intervals `U_δ` used
  in the convergence proof); formalized with sharp hypotheses in `banach_fixedPoint_closed_convex`
  (and `banach_fixedPoint_closed_interval`), with globally `C^1(ℝ)` disconnected closed
  counterexample `banach_closed_subset_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2601_22187

open scoped Topology Nat Interval
open Filter Set

/-- Banach fixed-point theorem on a nonempty closed convex subset of `ℝ`: if `U ⊆ ℝ` is nonempty,
closed, and convex, `F : ℝ → ℝ` is differentiable at every point of `U`, maps `U` into `U`, and
satisfies `|deriv F x| ≤ L` on `U` for some `0 ≤ L < 1`, then `F` has a unique fixed point
`xStar ∈ U` and `F^[n] x₀ → xStar` as `n → ∞` for every `x₀ ∈ U`. -/
theorem banach_fixedPoint_closed_convex {U : Set ℝ} {L : ℝ} (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (hL0 : 0 ≤ L) (hL1 : L < 1)
    {F : ℝ → ℝ} (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x) (hF_maps : MapsTo F U U)
    (hF_lip : ∀ x ∈ U, |deriv F x| ≤ L) :
    ∃ xStar ∈ U, Function.IsFixedPt F xStar ∧
      (∀ y ∈ U, Function.IsFixedPt F y → y = xStar) ∧
      (∀ x₀ ∈ U, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 xStar)) := by
  let K : NNReal := ⟨L, hL0⟩
  have hK1 : K < 1 := hL1
  have hbound : ∀ x ∈ U, ‖deriv F x‖₊ ≤ K := fun x hx ↦ by
    change |deriv F x| ≤ L
    exact hF_lip x hx
  have hlips : LipschitzOnWith K F U :=
    hU_conv.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx ↦ hF_diff x hx) hbound
  have hcontr : ContractingWith K (hF_maps.restrict F U U) :=
    ⟨hK1, fun x y ↦ hlips x.2 y.2⟩
  have hcomp : IsComplete U := hU_closed.isComplete
  have hu0 : hU_ne.some ∈ U := hU_ne.some_mem
  obtain ⟨xStar, hxStar_mem, hxStar_fp, _, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hF_maps hu0 (edist_ne_top _ _)
  refine ⟨xStar, hxStar_mem, hxStar_fp, ?_, ?_⟩
  · intro y hy hfy
    have huniq := hcontr.fixedPoint_unique' (x := ⟨y, hy⟩) (y := ⟨xStar, hxStar_mem⟩)
      (Subtype.ext hfy) (Subtype.ext hxStar_fp)
    exact congrArg Subtype.val huniq
  · intro x₀ hx₀
    obtain ⟨y₀, hy₀_mem, hy₀_fp, hy₀_tendsto, _⟩ :=
      hcontr.exists_fixedPoint' hcomp hF_maps hx₀ (edist_ne_top _ _)
    have hy₀_eq : y₀ = xStar := by
      have huniq := hcontr.fixedPoint_unique' (x := ⟨y₀, hy₀_mem⟩) (y := ⟨xStar, hxStar_mem⟩)
        (Subtype.ext hy₀_fp) (Subtype.ext hxStar_fp)
      exact congrArg Subtype.val huniq
    simpa [hy₀_eq] using hy₀_tendsto

/-- Banach fixed-point theorem on a closed interval: if `c ≤ d`, `F : ℝ → ℝ` is differentiable at
every point of `U = Icc c d`, maps `U` into `U`, and satisfies `|deriv F x| ≤ L` on `U` for some
`0 ≤ L < 1`, then `F` has a unique fixed point `xStar ∈ U` and `F^[n] x₀ → xStar` as `n → ∞` for
every `x₀ ∈ U`. -/
theorem banach_fixedPoint_closed_interval {c d L : ℝ} (hcd : c ≤ d) (hL0 : 0 ≤ L) (hL1 : L < 1)
    {F : ℝ → ℝ} (hF_diff : ∀ x ∈ Icc c d, DifferentiableAt ℝ F x)
    (hF_maps : MapsTo F (Icc c d) (Icc c d)) (hF_lip : ∀ x ∈ Icc c d, |deriv F x| ≤ L) :
    ∃ xStar ∈ Icc c d, Function.IsFixedPt F xStar ∧
      (∀ y ∈ Icc c d, Function.IsFixedPt F y → y = xStar) ∧
      (∀ x₀ ∈ Icc c d, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 xStar)) :=
  banach_fixedPoint_closed_convex ⟨c, left_mem_Icc.mpr hcd⟩ isClosed_Icc (convex_Icc c d) hL0 hL1
    hF_diff hF_maps hF_lip

private noncomputable def hermiteBridge (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 else if x < 2 then 2 * (1 - 3 * (x - 1) ^ 2 + 2 * (x - 1) ^ 3) else 0

private lemma hasDerivAt_hermiteBridge (x : ℝ) :
    HasDerivAt hermiteBridge
      (12 * (max 1 (min 2 x) - 1) * (max 1 (min 2 x) - 2)) x := by
  let p : ℝ → ℝ := fun y ↦ 2 * (1 - 3 * (y - 1) ^ 2 + 2 * (y - 1) ^ 3)
  have hp : ∀ y : ℝ, HasDerivAt p (12 * (y - 1) * (y - 2)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (y - 1) ^ 1 * 1) y := h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 3) (3 * (y - 1) ^ 2 * 1) y := h1.pow 3
    have hcomb := (((hasDerivAt_const y (1 : ℝ)).sub (h2.const_mul 3)).add
      (h3.const_mul 2)).const_mul 2
    convert hcomb using 1
    ring
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hval : 12 * (max 1 (min 2 x) - 1) * (max 1 (min 2 x) - 2) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left hx1.le]
      ring
    rw [hval]
    have heq : hermiteBridge =ᶠ[𝓝 x] fun _ ↦ (2 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx1] with y hy
      simp only [hermiteBridge, hy.le, ↓reduceIte]
    exact (hasDerivAt_const x (2 : ℝ)).congr_of_eventuallyEq heq
  · have hval : 12 * (max 1 (min 2 (1 : ℝ)) - 1) * (max 1 (min 2 (1 : ℝ)) - 2) = 0 := by
      norm_num
    rw [hval, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have heq : hermiteBridge =ᶠ[𝓝[Iic 1] (1 : ℝ)] fun _ ↦ (2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [hermiteBridge, show y ≤ 1 from hy, ↓reduceIte]
      have h1 : hermiteBridge 1 = 2 := by simp [hermiteBridge]
      exact (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (2 : ℝ)).congr_of_eventuallyEq heq h1
    · have heq : hermiteBridge =ᶠ[𝓝[Ici 1] (1 : ℝ)] p := by
        filter_upwards [Ico_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hgt
        · simp [hermiteBridge, p]
        · have hnot : ¬ y ≤ 1 := not_le_of_gt hgt
          simp only [hermiteBridge, p, hnot, hy.2, ↓reduceIte]
      have h1 : hermiteBridge 1 = p 1 := by simp [hermiteBridge, p]
      have hp1 : HasDerivWithinAt p 0 (Ici 1) 1 := by
        simpa using (hp 1).hasDerivWithinAt (s := Ici 1)
      exact hp1.congr_of_eventuallyEq heq h1
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · have hval : 12 * (max 1 (min 2 x) - 1) * (max 1 (min 2 x) - 2) =
          12 * (x - 1) * (x - 2) := by
        rw [min_eq_right hx2.le, max_eq_right hx1.le]
      rw [hval]
      have heq : hermiteBridge =ᶠ[𝓝 x] p := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩] with y hy
        have hnot : ¬ y ≤ 1 := not_le_of_gt hy.1
        simp only [hermiteBridge, p, hnot, hy.2, ↓reduceIte]
      exact (hp x).congr_of_eventuallyEq heq
    · have hval : 12 * (max 1 (min 2 (2 : ℝ)) - 1) * (max 1 (min 2 (2 : ℝ)) - 2) = 0 := by
        norm_num
      rw [hval, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (2 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have heq : hermiteBridge =ᶠ[𝓝[Iic 2] (2 : ℝ)] p := by
          filter_upwards [Ioc_mem_nhdsLE (by norm_num : (1 : ℝ) < 2)] with y hy
          have hnot : ¬ y ≤ 1 := not_le_of_gt hy.1
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · norm_num [hermiteBridge, p]
          · simp only [hermiteBridge, p, hnot, hlt, ↓reduceIte]
        have h2 : hermiteBridge 2 = p 2 := by norm_num [hermiteBridge, p]
        have hp2 : HasDerivWithinAt p 0 (Iic 2) 2 := by
          simpa using (hp 2).hasDerivWithinAt (s := Iic 2)
        exact hp2.congr_of_eventuallyEq heq h2
      · have heq : hermiteBridge =ᶠ[𝓝[Ici 2] (2 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have h1 : ¬ y ≤ 1 := by linarith [show (2 : ℝ) ≤ y from hy]
          have h2 : ¬ y < 2 := not_lt_of_ge hy
          simp only [hermiteBridge, h1, h2, ↓reduceIte]
        have h2 : hermiteBridge 2 = 0 := by norm_num [hermiteBridge]
        exact (hasDerivWithinAt_const (2 : ℝ) (Ici 2) (0 : ℝ)).congr_of_eventuallyEq heq h2
    · have hval : 12 * (max 1 (min 2 x) - 1) * (max 1 (min 2 x) - 2) = 0 := by
        rw [min_eq_left hx2.le, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
        ring
      rw [hval]
      have heq : hermiteBridge =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx2] with y hy
        have h1 : ¬ y ≤ 1 := by linarith [show (2 : ℝ) < y from hy]
        have h2 : ¬ y < 2 := not_lt_of_gt hy
        simp only [hermiteBridge, h1, h2, ↓reduceIte]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

private lemma contDiff_hermiteBridge : ContDiff ℝ 1 hermiteBridge := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_hermiteBridge x).differentiableAt, ?_⟩
  have hderiv : deriv hermiteBridge =
      fun x ↦ 12 * (max 1 (min 2 x) - 1) * (max 1 (min 2 x) - 2) :=
    funext fun x ↦ (hasDerivAt_hermiteBridge x).deriv
  rw [hderiv]
  fun_prop

/-- Counterexample showing that the 1D `C¹` Banach fixed-point statement on a closed subset
`U ⊆ ℝ` fails without nonemptiness and convexity: on the disconnected closed set
`U = [0, 1] ∪ [2, 3]`, the globally `C¹(ℝ)` cubic Hermite bridge equal to `2` on `(-∞, 1]` and
`0` on `[2, ∞)` satisfies `F(U) ⊆ U` and `|F'(x)| ≤ 1 / 2` on `U`, yet has no fixed point in
`U`. -/
theorem banach_closed_subset_counterexample :
    let U : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
    let F : ℝ → ℝ := fun x ↦
      if x ≤ 1 then 2 else if x < 2 then 2 * (1 - 3 * (x - 1) ^ 2 + 2 * (x - 1) ^ 3) else 0
    ContDiff ℝ 1 F ∧ U.Nonempty ∧ IsClosed U ∧ MapsTo F U U ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧ (∀ x ∈ U, DifferentiableAt ℝ F x ∧ |deriv F x| ≤ (1 : ℝ) / 2) ∧
      ¬ ∃ xStar ∈ U, Function.IsFixedPt F xStar := by
  intro U F
  have hF_eq : F = hermiteBridge := rfl
  refine ⟨hF_eq ▸ contDiff_hermiteBridge, ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩,
    isClosed_Icc.union isClosed_Icc, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨_, hx1⟩ | ⟨hx2, _⟩
    · simp only [F, hx1, ↓reduceIte]
      exact Or.inr ⟨le_rfl, by norm_num⟩
    · have h1 : ¬ x ≤ 1 := by linarith
      have h2 : ¬ x < 2 := not_lt_of_ge hx2
      simp only [F, h1, h2, ↓reduceIte]
      exact Or.inl ⟨le_rfl, zero_le_one⟩
  · intro x hx
    have hderiv : HasDerivAt F (12 * (max 1 (min 2 x) - 1) * (max 1 (min 2 x) - 2)) x :=
      hasDerivAt_hermiteBridge x
    refine ⟨hderiv.differentiableAt, ?_⟩
    rw [hderiv.deriv]
    rcases hx with ⟨_, hx1⟩ | ⟨hx2, _⟩
    · rw [min_eq_right (by linarith), max_eq_left hx1]
      norm_num
    · rw [min_eq_left hx2, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
  · rintro ⟨xStar, hxStar, hfp⟩
    dsimp [Function.IsFixedPt, F] at hfp
    rcases hxStar with ⟨_, hx1⟩ | ⟨hx2, _⟩
    · simp only [hx1, ↓reduceIte] at hfp
      linarith
    · have h1 : ¬ xStar ≤ 1 := by linarith
      have h2 : ¬ xStar < 2 := not_lt_of_ge hx2
      simp only [h1, h2, ↓reduceIte] at hfp
      linarith

/-- For `a > 0`, `0 < M`, and `P : ℕ`, the asymptotic error constant `asymptoticErrorConst a M P`
is nonzero. -/
theorem asymptoticErrorConst_ne_zero {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    asymptoticErrorConst a M P ≠ 0 := by
  rw [asymptoticErrorConst_def]
  have hfact : ((P + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (a ^ P) ^ ((1 : ℝ) / M) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos ha P) _).ne'
  have hprod : (∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ ?_
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hℓ).1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    positivity
  exact mul_ne_zero (inv_ne_zero hfact)
    (mul_ne_zero (div_ne_zero (pow_ne_zero P (by norm_num : (-1 : ℝ) ≠ 0)) hpow) hprod)

/-- Existence of a symmetric closed neighborhood `U_δ = [r - δ, r + δ]` around `r = a ^ (1 / M)`
on which `fixedPointFun a M P` is a self-map, has derivative bounded in absolute value by `1 / 2`,
and has nonvanishing `(P + 1)`-st derivative. -/
theorem exists_contraction_interval {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {P : ℕ} (hP : 0 < P) :
    ∃ δ > 0,
      MapsTo (fixedPointFun a M P)
        (Icc (a ^ ((1 : ℝ) / M) - δ) (a ^ ((1 : ℝ) / M) + δ))
        (Icc (a ^ ((1 : ℝ) / M) - δ) (a ^ ((1 : ℝ) / M) + δ)) ∧
      (∀ x ∈ Icc (a ^ ((1 : ℝ) / M) - δ) (a ^ ((1 : ℝ) / M) + δ),
        |deriv (fixedPointFun a M P) x| ≤ (1 : ℝ) / 2) ∧
      (∀ x ∈ Icc (a ^ ((1 : ℝ) / M) - δ) (a ^ ((1 : ℝ) / M) + δ),
        iteratedDeriv (P + 1) (fixedPointFun a M P) x ≠ 0) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hF_diff : Differentiable ℝ (fixedPointFun a M P) :=
    (contDiff_fixedPointFun a M P).differentiable (by simp)
  have hderiv_cont : Continuous (deriv (fixedPointFun a M P)) := by
    rw [deriv_fixedPointFun]
    exact continuous_const.mul (contDiff_baseFun_pow a M P).continuous
  have hderiv_r : deriv (fixedPointFun a M P) r = 0 := deriv_fixedPointFun_root ha hM hP
  have hiter_cont : Continuous (iteratedDeriv (P + 1) (fixedPointFun a M P)) :=
    (contDiff_fixedPointFun a M P).continuous_iteratedDeriv (P + 1) (by exact_mod_cast le_top)
  have hiter_r : iteratedDeriv (P + 1) (fixedPointFun a M P) r ≠ 0 := by
    rw [iteratedDeriv_fixedPointFun_root_succ ha hM P]
    have hpow : (a ^ P) ^ ((1 : ℝ) / M) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos ha P) _).ne'
    have hprod : (∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ ?_
      have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hℓ).1
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      positivity
    exact mul_ne_zero
      (div_ne_zero (pow_ne_zero P (by norm_num : (-1 : ℝ) ≠ 0)) hpow) hprod
  have hnhds1 : ∀ᶠ x in 𝓝 r, |deriv (fixedPointFun a M P) x| < (1 : ℝ) / 2 := by
    have hcont1 : ContinuousAt (fun x ↦ |deriv (fixedPointFun a M P) x|) r :=
      hderiv_cont.continuousAt.abs
    have hlt1 : |deriv (fixedPointFun a M P) r| < (1 : ℝ) / 2 := by
      rw [hderiv_r, abs_zero]
      norm_num
    exact hcont1.eventually (gt_mem_nhds hlt1)
  have hnhds2 : ∀ᶠ x in 𝓝 r, iteratedDeriv (P + 1) (fixedPointFun a M P) x ≠ 0 :=
    hiter_cont.continuousAt.eventually_ne hiter_r
  rw [Metric.eventually_nhds_iff] at hnhds1 hnhds2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hnhds1
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hnhds2
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := by positivity
  have hlip : ∀ x ∈ Icc (r - δ) (r + δ), |deriv (fixedPointFun a M P) x| ≤ (1 : ℝ) / 2 := by
    intro x hx
    have hdist : dist x r < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have hδ_lt : δ < δ₁ := by
        dsimp [δ]
        linarith [min_le_left δ₁ δ₂]
      constructor <;> linarith [hx.1, hx.2]
    exact (hδ₁ hdist).le
  refine ⟨δ, hδ_pos, ?_, hlip, ?_⟩
  · intro x hx
    have hmv : ‖fixedPointFun a M P x - fixedPointFun a M P r‖ ≤ ((1 : ℝ) / 2) * ‖x - r‖ :=
      (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ hF_diff y)
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using hlip y hy)
        ⟨by linarith, by linarith⟩ hx
    rw [fixedPointFun_root ha hM P, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hxr : |x - r| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hFx : |fixedPointFun a M P x - r| ≤ δ := by linarith
    rw [abs_le] at hFx
    exact ⟨by linarith [hFx.1], by linarith [hFx.2]⟩
  · intro x hx
    have hdist : dist x r < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have hδ_lt : δ < δ₂ := by
        dsimp [δ]
        linarith [min_le_right δ₁ δ₂]
      constructor <;> linarith [hx.1, hx.2]
    exact hδ₂ hdist

/-- Taylor expansion at `r = a ^ (1 / M)` with Lagrange remainder: for `x ≠ r`,
there exists `ξ ∈ uIoo r x` such that
`F(x) - r = (F^{(P + 1)}(ξ) / (P + 1)!) * (x - r) ^ (P + 1)`. -/
theorem fixedPointFun_sub_root_eq_taylor {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) {x : ℝ} (hx : x ≠ a ^ ((1 : ℝ) / M)) :
    ∃ ξ ∈ uIoo (a ^ ((1 : ℝ) / M)) x,
      fixedPointFun a M P x - a ^ ((1 : ℝ) / M) =
        iteratedDeriv (P + 1) (fixedPointFun a M P) ξ *
          (x - a ^ ((1 : ℝ) / M)) ^ (P + 1) / ((P + 1).factorial : ℝ) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hr_ne : r ≠ x := hx.symm
  have hcont : ContDiffOn ℝ (P + 1) (fixedPointFun a M P) (uIcc r x) :=
    (contDiff_fixedPointFun a M P).contDiffOn.of_le (by exact_mod_cast le_top)
  obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hr_ne hcont
  refine ⟨ξ, hξ_mem, ?_⟩
  have htaylor : taylorWithinEval (fixedPointFun a M P) P (uIcc r x) r x = r := by
    rw [taylor_within_apply, Finset.sum_range_succ']
    have hu : UniqueDiffOn ℝ (uIcc r x) := uniqueDiffOn_uIcc hr_ne
    have hsum0 : ∑ k ∈ Finset.range P,
        (((k + 1)! : ℝ)⁻¹ * (x - r) ^ (k + 1)) •
          iteratedDerivWithin (k + 1) (fixedPointFun a M P) (uIcc r x) r = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < P := Finset.mem_range.mp hk
      have hcdAt : ContDiffAt ℝ (k + 1) (fixedPointFun a M P) r :=
        ((contDiff_fixedPointFun a M P).of_le (by exact_mod_cast le_top)).contDiffAt
      have h0 : iteratedDeriv (k + 1) (fixedPointFun a M P) r = 0 :=
        iteratedDeriv_fixedPointFun_root_of_le ha hM P (Nat.succ_pos k) (Nat.succ_le_of_lt hk_lt)
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcdAt left_mem_uIcc, h0, smul_zero]
    rw [hsum0, zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul]
    exact fixedPointFun_root ha hM P
  rwa [htaylor] at hrem

/-- Asymptotic error expansion for `fixedPointFun a M P` at `r = a ^ (1 / M)` with order
`P + 1` and constant `asymptoticErrorConst a M P`:
`F(x) - r - asymptoticErrorConst a M P * (x - r) ^ (P + 1) =O[𝓝 r] (x - r) ^ (P + 2)`. -/
theorem hasAsymptoticErrorConst_fixedPointFun {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) :
    (fun x ↦ fixedPointFun a M P x - a ^ ((1 : ℝ) / M) -
      asymptoticErrorConst a M P * (x - a ^ ((1 : ℝ) / M)) ^ (P + 1)) =O[𝓝 (a ^ ((1 : ℝ) / M))]
      fun x ↦ (x - a ^ ((1 : ℝ) / M)) ^ (P + 2) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hcont : ContDiff ℝ (P + 2) (fixedPointFun a M P) :=
    (contDiff_fixedPointFun a M P).of_le (by simp)
  have hlittle := (taylor_isLittleO_univ (x₀ := r) hcont).isBigO
  set cP2 : ℝ := ((P + 2)! : ℝ)⁻¹ * iteratedDerivWithin (P + 2) (fixedPointFun a M P) univ r
  have hrem2 : (fun x ↦ cP2 * (x - r) ^ (P + 2)) =O[𝓝 r] fun x ↦ (x - r) ^ (P + 2) :=
    (Asymptotics.isBigO_refl (fun x ↦ (x - r) ^ (P + 2)) (𝓝 r)).const_mul_left cP2
  have hbig1 : (fun x ↦ fixedPointFun a M P x -
      taylorWithinEval (fixedPointFun a M P) (P + 1) univ r x) =O[𝓝 r]
      fun x ↦ (x - r) ^ (P + 2) := by
    refine (hlittle.add hrem2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only [cP2]
    rw [taylorWithinEval_succ]
    simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_rev]
    ring
  have htaylor : ∀ x, taylorWithinEval (fixedPointFun a M P) (P + 1) univ r x =
      r + asymptoticErrorConst a M P * (x - r) ^ (P + 1) := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ']
    have hu : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
    have hsum0 : ∑ k ∈ Finset.range P,
        (((k + 1)! : ℝ)⁻¹ * (x - r) ^ (k + 1)) •
          iteratedDerivWithin (k + 1) (fixedPointFun a M P) univ r = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < P := Finset.mem_range.mp hk
      have hcdAt : ContDiffAt ℝ (k + 1) (fixedPointFun a M P) r :=
        ((contDiff_fixedPointFun a M P).of_le (by exact_mod_cast le_top)).contDiffAt
      have h0 : iteratedDeriv (k + 1) (fixedPointFun a M P) r = 0 :=
        iteratedDeriv_fixedPointFun_root_of_le ha hM P (Nat.succ_pos k) (Nat.succ_le_of_lt hk_lt)
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcdAt (mem_univ r), h0, smul_zero]
    rw [hsum0, zero_add]
    have hcdAtP1 : ContDiffAt ℝ (P + 1) (fixedPointFun a M P) r :=
      ((contDiff_fixedPointFun a M P).of_le (by exact_mod_cast le_top)).contDiffAt
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul]
    rw [fixedPointFun_root ha hM P,
      iteratedDerivWithin_eq_iteratedDeriv hu hcdAtP1 (mem_univ r),
      iteratedDeriv_fixedPointFun_root_succ ha hM P]
    simp only [smul_eq_mul]
    rw [asymptoticErrorConst_def]
    ring
  refine hbig1.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [htaylor x]
  ring

/-- Convergence order `P + 1` at `r = a ^ (1 / M)`:
`F(x) - r =O[𝓝 r] (x - r) ^ (P + 1)`. -/
theorem hasConvergenceOrderAt_fixedPointFun {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) :
    (fun x ↦ fixedPointFun a M P x - a ^ ((1 : ℝ) / M)) =O[𝓝 (a ^ ((1 : ℝ) / M))]
      fun x ↦ (x - a ^ ((1 : ℝ) / M)) ^ (P + 1) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  set C : ℝ := asymptoticErrorConst a M P
  have h1 := hasAsymptoticErrorConst_fixedPointFun ha hM P
  have hpow : (fun x : ℝ ↦ (x - r) ^ (P + 2)) =O[𝓝 r] fun x ↦ (x - r) ^ (P + 1) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨1, zero_lt_one, fun {x} hx ↦ ?_⟩
    rw [Real.dist_eq] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_succ, abs_mul, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.le
  have h2 : (fun x ↦ fixedPointFun a M P x - r - C * (x - r) ^ (P + 1)) =O[𝓝 r]
      fun x ↦ (x - r) ^ (P + 1) :=
    h1.trans hpow
  have h3 : (fun x ↦ C * (x - r) ^ (P + 1)) =O[𝓝 r] fun x ↦ (x - r) ^ (P + 1) :=
    (Asymptotics.isBigO_refl (fun x ↦ (x - r) ^ (P + 1)) (𝓝 r)).const_mul_left C
  refine (h2.add h3).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  ring

/-- Sharpness of convergence order: `fixedPointFun a M P` does not have convergence order
`P + 2` at `r = a ^ (1 / M)`, i.e. `¬ (F(x) - r =O[𝓝 r] (x - r) ^ (P + 2))`. -/
theorem not_hasConvergenceOrderAt_fixedPointFun_succ {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) :
    ¬ ((fun x ↦ fixedPointFun a M P x - a ^ ((1 : ℝ) / M)) =O[𝓝 (a ^ ((1 : ℝ) / M))]
      fun x ↦ (x - a ^ ((1 : ℝ) / M)) ^ (P + 2)) := by
  intro h
  set r : ℝ := a ^ ((1 : ℝ) / M)
  set C : ℝ := asymptoticErrorConst a M P
  have hC_ne : C ≠ 0 := asymptoticErrorConst_ne_zero ha hM P
  have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
  have hsub := h.sub (hasAsymptoticErrorConst_fixedPointFun ha hM P)
  have hlead : (fun x ↦ C * (x - r) ^ (P + 1)) =O[𝓝 r] fun x ↦ (x - r) ^ (P + 2) := by
    refine hsub.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    ring
  rw [Asymptotics.isBigO_iff] at hlead
  obtain ⟨K, hK⟩ := hlead
  rw [Metric.eventually_nhds_iff] at hK
  obtain ⟨δ, hδ_pos, hδ⟩ := hK
  let ε : ℝ := min (δ / 2) (|C| / (2 * (|K| + 1)))
  have hε_pos : 0 < ε := by positivity
  have hdist : dist (r + ε) r < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have hbound := hδ hdist
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_pow, abs_pow, abs_of_pos hε_pos] at hbound
  have hK_le : K * ε ^ (P + 2) ≤ |K| * ε ^ (P + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hε_pos.le _)
  have hle_chain : |C| * ε ^ (P + 1) ≤ (|K| * ε) * ε ^ (P + 1) := by
    calc
      |C| * ε ^ (P + 1) ≤ K * ε ^ (P + 2) := hbound
      _ ≤ |K| * ε ^ (P + 2) := hK_le
      _ = (|K| * ε) * ε ^ (P + 1) := by ring
  have hε_upper : ε ≤ |C| / (2 * (|K| + 1)) := min_le_right _ _
  have hKε_lt : |K| * ε < |C| := by
    have hK1_pos : 0 < |K| + 1 := by positivity
    have h1 : (|K| + 1) * ε ≤ |C| / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hε_upper hK1_pos.le
      have hcalc : (|K| + 1) * (|C| / (2 * (|K| + 1))) = |C| / 2 := by
        field_simp
      linarith
    nlinarith
  have hpow_pos : 0 < ε ^ (P + 1) := pow_pos hε_pos _
  have hstrict : (|K| * ε) * ε ^ (P + 1) < |C| * ε ^ (P + 1) :=
    mul_lt_mul_of_pos_right hKε_lt hpow_pos
  linarith

/-- On any closed interval `U = Icc c d`
containing `r = a ^ (1 / M)` on which `fixedPointFun a M P` maps `U` into `U`, contracts with
constant `L < 1`, and has nonvanishing `(P + 1)`-st derivative, every initial value
`x₀ ∈ U \ {r}` produces an iteration sequence `x_n = fixedPointSeq a M P x₀ n` converging to `r`
with `x_n ≠ r` for all `n` and exact convergence order `P + 1`:
`lim_{n → ∞} (x_{n+1} - r) / (x_n - r)^{P+1} = asymptoticErrorConst a M P ≠ 0`. -/
theorem tendsto_order_of_convergence {a c d L : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hr_mem : a ^ ((1 : ℝ) / M) ∈ Icc c d)
    (hF_maps : MapsTo (fixedPointFun a M P) (Icc c d) (Icc c d))
    (hF_lip : ∀ x ∈ Icc c d, |deriv (fixedPointFun a M P) x| ≤ L)
    (hF_derivP1 : ∀ x ∈ Icc c d, iteratedDeriv (P + 1) (fixedPointFun a M P) x ≠ 0)
    {x₀ : ℝ} (hx₀_mem : x₀ ∈ Icc c d) (hx₀_ne : x₀ ≠ a ^ ((1 : ℝ) / M)) :
    Tendsto (fixedPointSeq a M P x₀) atTop (𝓝 (a ^ ((1 : ℝ) / M))) ∧
      (∀ n : ℕ, fixedPointSeq a M P x₀ n ≠ a ^ ((1 : ℝ) / M)) ∧
      Tendsto (fun n ↦ (fixedPointSeq a M P x₀ (n + 1) - a ^ ((1 : ℝ) / M)) /
        (fixedPointSeq a M P x₀ n - a ^ ((1 : ℝ) / M)) ^ (P + 1))
        atTop (𝓝 (asymptoticErrorConst a M P)) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hcd : c ≤ d := hr_mem.1.trans hr_mem.2
  have hF_diff : Differentiable ℝ (fixedPointFun a M P) :=
    (contDiff_fixedPointFun a M P).differentiable (by simp)
  obtain ⟨xStar, hxStar_mem, hxStar_fp, huniq, htends⟩ :=
    banach_fixedPoint_closed_interval hcd hL0 hL1 (fun x _ ↦ hF_diff x) hF_maps hF_lip
  have hr_eq : r = xStar := huniq r hr_mem (fixedPointFun_root ha hM P)
  have htend_r : Tendsto (fixedPointSeq a M P x₀) atTop (𝓝 r) := by
    rw [hr_eq]
    exact htends x₀ hx₀_mem
  have hmem_all : ∀ n : ℕ, fixedPointSeq a M P x₀ n ∈ Icc c d := by
    intro n
    induction n with
    | zero => exact hx₀_mem
    | succ n ih =>
      rw [fixedPointSeq_succ]
      exact hF_maps ih
  have hne_all : ∀ n : ℕ, fixedPointSeq a M P x₀ n ≠ r := by
    intro n
    induction n with
    | zero => exact hx₀_ne
    | succ n ih =>
      intro hzero
      rw [fixedPointSeq_succ] at hzero
      obtain ⟨ξ, hξ_mem, hrem⟩ := fixedPointFun_sub_root_eq_taylor ha hM P ih
      have hξ_Icc : ξ ∈ Icc c d := uIcc_subset_Icc hr_mem (hmem_all n) (Ioo_subset_Icc_self hξ_mem)
      rw [hzero, sub_self] at hrem
      have hnum_ne : iteratedDeriv (P + 1) (fixedPointFun a M P) ξ *
          (fixedPointSeq a M P x₀ n - r) ^ (P + 1) ≠ 0 :=
        mul_ne_zero (hF_derivP1 ξ hξ_Icc) (pow_ne_zero (P + 1) (sub_ne_zero.mpr ih))
      have hfact_ne : ((P + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact div_ne_zero hnum_ne hfact_ne hrem.symm
  have hex_ξ : ∀ n : ℕ, ∃ ξ ∈ uIoo r (fixedPointSeq a M P x₀ n),
      (fixedPointSeq a M P x₀ (n + 1) - r) /
        (fixedPointSeq a M P x₀ n - r) ^ (P + 1) =
          iteratedDeriv (P + 1) (fixedPointFun a M P) ξ / ((P + 1).factorial : ℝ) := by
    intro n
    obtain ⟨ξ, hξ_mem, hrem⟩ := fixedPointFun_sub_root_eq_taylor ha hM P (hne_all n)
    refine ⟨ξ, hξ_mem, ?_⟩
    rw [fixedPointSeq_succ, hrem]
    change (iteratedDeriv (P + 1) (fixedPointFun a M P) ξ *
        (fixedPointSeq a M P x₀ n - r) ^ (P + 1) / ((P + 1).factorial : ℝ)) /
      (fixedPointSeq a M P x₀ n - r) ^ (P + 1) =
        iteratedDeriv (P + 1) (fixedPointFun a M P) ξ / ((P + 1).factorial : ℝ)
    have hpow_ne : (fixedPointSeq a M P x₀ n - r) ^ (P + 1) ≠ 0 :=
      pow_ne_zero (P + 1) (sub_ne_zero.mpr (hne_all n))
    field_simp
  choose ξ hξ_mem hξ_eq using hex_ξ
  have hξ_tend : Tendsto ξ atTop (𝓝 r) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hxn : Tendsto (fun n ↦ ‖fixedPointSeq a M P x₀ n - r‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend_r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 hxn (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hmem := hξ_mem n
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt r (fixedPointSeq a M P x₀ n) with hle | hgt
    · rw [uIoo_of_le hle] at hmem
      rw [abs_of_pos (sub_pos.mpr hmem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hmem.2]
    · rw [uIoo_of_ge hgt.le] at hmem
      rw [abs_of_neg (sub_neg.mpr hmem.2), abs_of_neg (sub_neg.mpr hgt)]
      linarith [hmem.1]
  have hiter_cont : Continuous (iteratedDeriv (P + 1) (fixedPointFun a M P)) :=
    (contDiff_fixedPointFun a M P).continuous_iteratedDeriv (P + 1) (by exact_mod_cast le_top)
  have hratio_tend : Tendsto
      (fun n ↦ iteratedDeriv (P + 1) (fixedPointFun a M P) (ξ n) / ((P + 1).factorial : ℝ))
      atTop (𝓝 (iteratedDeriv (P + 1) (fixedPointFun a M P) r / ((P + 1).factorial : ℝ))) :=
    (hiter_cont.continuousAt.tendsto.comp hξ_tend).div_const _
  have hconst_eq : iteratedDeriv (P + 1) (fixedPointFun a M P) r / ((P + 1).factorial : ℝ) =
      asymptoticErrorConst a M P := by
    rw [iteratedDeriv_fixedPointFun_root_succ ha hM P, asymptoticErrorConst_def, div_eq_inv_mul]
  refine ⟨htend_r, hne_all, ?_⟩
  simp_rw [hξ_eq]
  rwa [hconst_eq] at hratio_tend

/-- For `a > 0`, `0 < M`, and `0 < P`,
there exists `δ > 0` such that for every `x₀` with `0 < |x₀ - a ^ (1 / M)| ≤ δ`, the sequence
`x_{n+1} = F(x_n)` converges to `a ^ (1 / M)` with exact order `P + 1` and nonzero asymptotic
error constant `asymptoticErrorConst a M P`. -/
theorem exists_basin_tendsto_order_of_convergence {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {P : ℕ} (hP : 0 < P) :
    ∃ δ > 0, ∀ x₀ : ℝ,
      x₀ ≠ a ^ ((1 : ℝ) / M) → |x₀ - a ^ ((1 : ℝ) / M)| ≤ δ →
        Tendsto (fixedPointSeq a M P x₀) atTop (𝓝 (a ^ ((1 : ℝ) / M))) ∧
        (∀ n : ℕ, fixedPointSeq a M P x₀ n ≠ a ^ ((1 : ℝ) / M)) ∧
        Tendsto (fun n ↦ (fixedPointSeq a M P x₀ (n + 1) - a ^ ((1 : ℝ) / M)) /
          (fixedPointSeq a M P x₀ n - a ^ ((1 : ℝ) / M)) ^ (P + 1))
          atTop (𝓝 (asymptoticErrorConst a M P)) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  obtain ⟨δ, hδ_pos, hmaps, hlip, hderivP1⟩ := exists_contraction_interval ha hM hP
  refine ⟨δ, hδ_pos, fun x₀ hx₀_ne hx₀_le ↦ ?_⟩
  rw [abs_le] at hx₀_le
  have hx₀_mem : x₀ ∈ Icc (r - δ) (r + δ) := ⟨by linarith [hx₀_le.1], by linarith [hx₀_le.2]⟩
  have hr_mem : r ∈ Icc (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
  exact tendsto_order_of_convergence ha hM P (by norm_num) (by norm_num) hr_mem hmaps hlip
    hderivP1 hx₀_mem hx₀_ne

/-- Combined main result for `fixedPointFun a M P` around `r = a ^ ((1 : ℝ) / M)` (`a > 0`,
`0 < M`, `0 < P`): `r` is a fixed point, derivatives of orders `1 ≤ k ≤ P` vanish at `r`, the
`(P + 1)`-st derivative at `r` equals `((-1)^P / (a^P)^(1/M)) * ∏ ℓ ∈ Icc 1 P, (1 + ℓ * M)`,
and there exists `δ > 0` such that `fixedPointSeq a M P x₀` converges to `r` for all
`|x₀ - r| ≤ δ`, while for `x₀ ≠ r` in this neighborhood the iterates avoid `r` and achieve exact
convergence order `P + 1` with nonzero asymptotic error constant `asymptoticErrorConst a M P`. -/
theorem main_theorem {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) {P : ℕ} (hP : 0 < P) :
    fixedPointFun a M P (a ^ ((1 : ℝ) / M)) = a ^ ((1 : ℝ) / M) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ P + 1 →
        iteratedDeriv k (fixedPointFun a M P) (a ^ ((1 : ℝ) / M)) =
          if k ≤ P then 0
          else ((-1 : ℝ) ^ P / (a ^ P) ^ ((1 : ℝ) / M)) *
            ∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M)) ∧
      (∃ δ > 0,
        (∀ x₀ : ℝ, |x₀ - a ^ ((1 : ℝ) / M)| ≤ δ →
          Tendsto (fixedPointSeq a M P x₀) atTop (𝓝 (a ^ ((1 : ℝ) / M)))) ∧
        (∀ x₀ : ℝ, x₀ ≠ a ^ ((1 : ℝ) / M) → |x₀ - a ^ ((1 : ℝ) / M)| ≤ δ →
          (∀ n : ℕ, fixedPointSeq a M P x₀ n ≠ a ^ ((1 : ℝ) / M)) ∧
          Tendsto (fun n ↦ (fixedPointSeq a M P x₀ (n + 1) - a ^ ((1 : ℝ) / M)) /
            (fixedPointSeq a M P x₀ n - a ^ ((1 : ℝ) / M)) ^ (P + 1))
            atTop (𝓝 (asymptoticErrorConst a M P)))) ∧
      asymptoticErrorConst a M P ≠ 0 ∧
      ((fun x ↦ fixedPointFun a M P x - a ^ ((1 : ℝ) / M)) =O[𝓝 (a ^ ((1 : ℝ) / M))]
        fun x ↦ (x - a ^ ((1 : ℝ) / M)) ^ (P + 1)) ∧
      ¬ ((fun x ↦ fixedPointFun a M P x - a ^ ((1 : ℝ) / M)) =O[𝓝 (a ^ ((1 : ℝ) / M))]
        fun x ↦ (x - a ^ ((1 : ℝ) / M)) ^ (P + 2)) := by
  refine ⟨fixedPointFun_root ha hM P, ?_, ?_, asymptoticErrorConst_ne_zero ha hM P,
    hasConvergenceOrderAt_fixedPointFun ha hM P,
    not_hasConvergenceOrderAt_fixedPointFun_succ ha hM P⟩
  · intro k hk1 hkP1
    split_ifs with hkP
    · exact iteratedDeriv_fixedPointFun_root_of_le ha hM P hk1 hkP
    · have hk_eq : k = P + 1 := by omega
      subst hk_eq
      exact iteratedDeriv_fixedPointFun_root_succ ha hM P
  · obtain ⟨δ, hδ_pos, hbasin⟩ := exists_basin_tendsto_order_of_convergence ha hM hP
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · intro x₀ hx₀_le
      by_cases hne : x₀ = a ^ ((1 : ℝ) / M)
      · subst hne
        have hconst : ∀ n : ℕ,
            fixedPointSeq a M P (a ^ ((1 : ℝ) / M)) n = a ^ ((1 : ℝ) / M) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [fixedPointSeq_succ, ih]
            exact fixedPointFun_root ha hM P
        have hconst_fun :
            fixedPointSeq a M P (a ^ ((1 : ℝ) / M)) = fun _ ↦ a ^ ((1 : ℝ) / M) :=
          funext hconst
        rw [hconst_fun]
        exact tendsto_const_nhds
      · exact (hbasin x₀ hne hx₀_le).1
    · intro x₀ hx₀_ne hx₀_le
      exact ⟨(hbasin x₀ hx₀_ne hx₀_le).2.1, (hbasin x₀ hx₀_ne hx₀_le).2.2⟩

end Papers.arxiv_2601_22187
