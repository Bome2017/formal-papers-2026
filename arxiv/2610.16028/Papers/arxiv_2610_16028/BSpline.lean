module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chengyu Fan, Nicolas Crouseilles, Jingwei Hu,
"Explicit charge-conserving and modified energy-conserving PIC methods using the SAV approach",
arXiv:2610.16028 (v1), https://arxiv.org/abs/2610.16028v1. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Centered B-Spline Shape Functions, Normalized Primitives, and Periodic Torus Couplings

This module formalizes the one-dimensional uniform staggered mesh nodes, centered recursive
B-spline shape functions $S^m$, normalized primitives $\Phi^m$, closed-form evaluations ($S^1$,
$S^2$, $\Phi^1$), derivative and central-difference identities, Lipschitz bounds, integer-lattice
partitions of unity, and canonical $L$-periodic torus shape functions and quasi-periodic primitives
on `ZMod Nx` from Subsection 2.1 of Fan, Crouseilles, and Hu (`arXiv:2610.16028v1`).

## Main declarations

- **Uniform staggered grid**: `interfaceNode`, `cellCenterNode`, `cellCenterNode_sub_interfaceNode`,
  `cellCenterNode_pred_sub_interfaceNode`.
- **Centered recursive B-splines**: `cardinalBSpline`, `cardinalBSpline_neg`,
  `cardinalBSpline_nonneg`, `cardinalBSpline_eq_zero_of_le_abs`, `integrable_cardinalBSpline`,
  `continuous_cardinalBSpline_succ`, `integral_cardinalBSpline`, `cardinalBSpline_le_one`,
  `hasDerivAt_cardinalBSpline_succ_succ`, `hasDerivAt_cardinalBSpline_sub`,
  `cardinalBSpline_one_eq`, `cardinalBSpline_two_eq`, `tsum_cardinalBSpline_int_shift`,
  `tsum_cardinalBSpline_half_int_shift`.
- **Normalized primitives**: `cardinalBSplinePrim`, `cardinalBSplinePrim_sub_eq_intervalIntegral`,
  `cardinalBSpline_succ_eq_prim_sub`, `cardinalBSpline_eq_prim_sub`,
  `hasDerivAt_cardinalBSplinePrim_succ`, `abs_cardinalBSplinePrim_sub_le`,
  `cardinalBSplinePrim_eq_zero_of_le`, `cardinalBSplinePrim_eq_one_of_ge`,
  `cardinalBSplinePrim_one_eq`.
- **Periodic torus couplings**: `periodicBSpline`, `periodicBSplinePrim`, `periodicBSpline_neg`,
  `periodicBSpline_add_period`, `periodicBSpline_nonneg`, `periodicBSpline_le_one`,
  `periodicBSpline_eq_cardinalBSpline`, `sum_periodicBSpline_interfaceNode`,
  `sum_periodicBSpline_cellCenterNode`, `periodicBSplinePrim_add_period`,
  `periodicBSplinePrim_sub_eq_intervalIntegral`, `hasDerivAt_periodicBSplinePrim_succ`,
  `abs_periodicBSplinePrim_sub_le`, `periodicBSpline_sub_eq_periodicBSplinePrim_diff`.

## Source correspondence

- `main.tex`, Subsection 2.1:
  - Lines 132–133 (periodic grid nodes $x_i$, $x_{i+1/2}$): `interfaceNode`, `cellCenterNode`,
    `cellCenterNode_sub_interfaceNode`, `cellCenterNode_pred_sub_interfaceNode`.
  - Lines 155–173 (`\label{def:rho_J}`, recursive B-spline (2.8)):
    `cardinalBSpline`, `periodicBSpline`, `tsum_cardinalBSpline_int_shift`,
    `tsum_cardinalBSpline_half_int_shift`, `sum_periodicBSpline_interfaceNode`,
    `sum_periodicBSpline_cellCenterNode`.
  - Lines 186–190 (`\label{SmSm-1}`, derivative identity (2.9)):
    `hasDerivAt_cardinalBSpline_succ_succ`, `hasDerivAt_cardinalBSpline_sub`.
  - Lines 191–218 (`\label{Sm-1_prim}`, normalized primitive $\Phi^{m-1}$ and closed forms for
    $S^1$, $S^2$, $\Phi^1$): `cardinalBSplinePrim`, `cardinalBSplinePrim_sub_eq_intervalIntegral`,
    `cardinalBSpline_succ_eq_prim_sub`, `cardinalBSpline_eq_prim_sub`, `cardinalBSpline_one_eq`,
    `cardinalBSpline_two_eq`, `cardinalBSplinePrim_one_eq`.
  - Lines 261–282, 308–317 (`\label{Charge1}`, primitive derivative, Lipschitz bound, and discrete
    Villasenor–Buneman difference identity): `hasDerivAt_cardinalBSplinePrim_succ`,
    `abs_cardinalBSplinePrim_sub_le`, `hasDerivAt_periodicBSplinePrim_succ`,
    `abs_periodicBSplinePrim_sub_le`, `periodicBSpline_sub_eq_periodicBSplinePrim_diff`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2610_16028

section GridNodes

/-- Cell-interface coordinate $x_i = i \Delta x$ on a uniform periodic grid with `Nx` cells. -/
def interfaceNode (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) : ℝ := (i.val : ℝ) * dx
theorem interfaceNode_def (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) :
    interfaceNode dx i = (i.val : ℝ) * dx := rfl
@[simp, grind =] theorem interfaceNode_apply (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) :
    interfaceNode dx i = (i.val : ℝ) * dx := rfl
/-- Cell-center coordinate $x_{i+1/2} = (i + 1/2) \Delta x$ on a periodic grid with `Nx` cells. -/
def cellCenterNode (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) : ℝ := ((i.val : ℝ) + 1 / 2) * dx
theorem cellCenterNode_def (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) :
    cellCenterNode dx i = ((i.val : ℝ) + 1 / 2) * dx := rfl
@[simp, grind =] theorem cellCenterNode_apply (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) :
    cellCenterNode dx i = ((i.val : ℝ) + 1 / 2) * dx := rfl
/-- Each cell center $x_{i+1/2}$ lies $\Delta x / 2$ to the right of the cell interface $x_i$. -/
theorem cellCenterNode_sub_interfaceNode (dx : ℝ) {Nx : ℕ} (i : ZMod Nx) :
    cellCenterNode dx i - interfaceNode dx i = dx / 2 := by
  simp only [cellCenterNode_apply, interfaceNode_apply]; ring
/-- On a nonempty periodic grid (`[NeZero Nx]`), the preceding cell center $x_{(i-1)+1/2}$ is
shifted from $x_i$ by $-\Delta x / 2$ for $i \neq 0$, and wraps by $N_x \Delta x$ at $i = 0$. -/
theorem cellCenterNode_pred_sub_interfaceNode (dx : ℝ) {Nx : ℕ} [NeZero Nx] (i : ZMod Nx) :
    cellCenterNode dx (i - 1) - interfaceNode dx i =
      if i = 0 then -dx / 2 + (Nx : ℝ) * dx else -dx / 2 := by
  have hNx : 1 ≤ Nx := Nat.one_le_iff_ne_zero.mpr (NeZero.ne Nx)
  by_cases hi : i = 0
  · subst hi
    have hpred : ((0 : ZMod Nx) - 1) = ((Nx - 1 : ℕ) : ZMod Nx) := by
      rw [Nat.cast_sub hNx, ZMod.natCast_self, Nat.cast_one]
    have hval : ((0 : ZMod Nx) - 1).val = Nx - 1 := by
      rw [hpred, ZMod.val_natCast_of_lt (Nat.sub_lt_self Nat.zero_lt_one hNx)]
    simp only [ite_true, cellCenterNode_apply, interfaceNode_apply, hval, ZMod.val_zero,
      Nat.cast_zero, Nat.cast_sub hNx, Nat.cast_one]; ring
  · have hge : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero i).mp hi)
    have hpred : i - 1 = ((i.val - 1 : ℕ) : ZMod Nx) := by
      rw [Nat.cast_sub hge, ZMod.natCast_zmod_val, Nat.cast_one]
    have hval : (i - 1).val = i.val - 1 := by
      rw [hpred, ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt i))]
    simp only [ite_eq_right hi, cellCenterNode_apply, interfaceNode_apply, hval,
      Nat.cast_sub hge, Nat.cast_one]; ring
end GridNodes

section CardinalBSpline
/-- Centered cardinal B-spline shape function $S^m$ of degree $m$ on mesh width `dx`, defined
recursively by centered box convolution from the indicator of $(-\Delta x / 2, \Delta x / 2)$. -/
def cardinalBSpline (dx : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if |x| < dx / 2 then 1 else 0
  | m + 1, x => (1 / dx) * ∫ y in (x - dx / 2)..(x + dx / 2), cardinalBSpline dx m y
theorem cardinalBSpline_zero_def (dx x : ℝ) :
    cardinalBSpline dx 0 x = if |x| < dx / 2 then 1 else 0 := rfl
@[simp, grind =] theorem cardinalBSpline_zero_apply (dx x : ℝ) :
    cardinalBSpline dx 0 x = if |x| < dx / 2 then 1 else 0 := rfl
theorem cardinalBSpline_succ_apply (dx : ℝ) (m : ℕ) (x : ℝ) : cardinalBSpline dx (m + 1) x =
    (1 / dx) * ∫ y in (x - dx / 2)..(x + dx / 2), cardinalBSpline dx m y := rfl
/-- Every centered B-spline shape function $S^m$ is an even function on $\mathbb{R}$. -/
theorem cardinalBSpline_neg (dx : ℝ) (m : ℕ) (x : ℝ) :
    cardinalBSpline dx m (-x) = cardinalBSpline dx m x := by
  induction m generalizing x with
  | zero => simp only [cardinalBSpline_zero_apply, abs_neg]
  | succ m ih =>
    rw [cardinalBSpline_succ_apply, cardinalBSpline_succ_apply]; congr 1
    rw [intervalIntegral.integral_congr (fun y _ ↦ (ih y).symm), intervalIntegral.integral_comp_neg,
      (by ring : -(-x + dx / 2) = x - dx / 2), (by ring : -(-x - dx / 2) = x + dx / 2)]
/-- For positive mesh spacing `0 < dx`, every centered B-spline $S^m$ is pointwise nonnegative. -/
theorem cardinalBSpline_nonneg {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (x : ℝ) :
    0 ≤ cardinalBSpline dx m x := by
  induction m generalizing x with
  | zero => rw [cardinalBSpline_zero_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [cardinalBSpline_succ_apply]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ ih y)
/-- Compact support bound: $S^m(x) = 0$ whenever $|x| \ge (m + 1) \Delta x / 2$. -/
theorem cardinalBSpline_eq_zero_of_le_abs {dx : ℝ} (hdx : 0 < dx) (m : ℕ) {x : ℝ}
    (hx : ((m : ℝ) + 1) * dx / 2 ≤ |x|) : cardinalBSpline dx m x = 0 := by
  induction m generalizing x with
  | zero => rw [cardinalBSpline_zero_apply, ite_eq_right]; push Not; simpa using hx
  | succ m ih =>
    rw [cardinalBSpline_succ_apply]; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hdx_le : dx ≤ (((m + 1 : ℕ) : ℝ) + 1) * dx / 2 := by push_cast; nlinarith
    have hcongr : (∫ y in (x - dx / 2)..(x + dx / 2), cardinalBSpline dx m y) =
        ∫ _ in (x - dx / 2)..(x + dx / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ih ?_; rw [uIcc_of_le (by linarith)] at hy
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        rw [abs_of_nonneg (by linarith [hy.1])]; push_cast at hx; linarith [hy.1]
      · rw [abs_of_nonpos hx0] at hx
        rw [abs_of_nonpos (by linarith [hy.2])]; push_cast at hx; linarith [hy.2]
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]
private lemma cardinalBSpline_zero_eq_indicator (dx : ℝ) :
    cardinalBSpline dx 0 = (Ioo (-dx / 2) (dx / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext x; rw [cardinalBSpline_zero_apply, indicator_apply]
  have hmem : x ∈ Ioo (-dx / 2) (dx / 2) ↔ |x| < dx / 2 := by
    rw [mem_Ioo, abs_lt]; exact ⟨fun h ↦ ⟨by linarith [h.1], h.2⟩, fun h ↦ ⟨by linarith [h.1], h.2⟩⟩
  by_cases h : |x| < dx / 2 <;> simp [hmem, h]
private lemma cardinalBSpline_succ_eq_sub_primitive {dx : ℝ} (m : ℕ)
    (hint : Integrable (cardinalBSpline dx m)) (x : ℝ) : cardinalBSpline dx (m + 1) x = (1 / dx) *
      ((∫ y in (0 : ℝ)..(x + dx / 2), cardinalBSpline dx m y) -
        ∫ y in (0 : ℝ)..(x - dx / 2), cardinalBSpline dx m y) := by
  rw [cardinalBSpline_succ_apply]; congr 1
  rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
    hint.intervalIntegrable hint.intervalIntegrable]
private lemma continuous_succ_of_integrable {dx : ℝ} (m : ℕ)
    (hint : Integrable (cardinalBSpline dx m)) : Continuous (cardinalBSpline dx (m + 1)) := by
  have hprim := intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0
  rw [funext (cardinalBSpline_succ_eq_sub_primitive m hint)]
  exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub
    (hprim.comp (continuous_id.sub continuous_const)))
private lemma integrable_and_continuous_succ_cardinalBSpline {dx : ℝ} (hdx : 0 < dx) :
    ∀ m : ℕ, Integrable (cardinalBSpline dx m) ∧ Continuous (cardinalBSpline dx (m + 1))
  | 0 => by
    have hint0 : Integrable (cardinalBSpline dx 0) := by
      rw [cardinalBSpline_zero_eq_indicator]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    exact ⟨hint0, continuous_succ_of_integrable 0 hint0⟩
  | m + 1 => by
    obtain ⟨_, hcont⟩ := integrable_and_continuous_succ_cardinalBSpline hdx m
    have hsupp : HasCompactSupport (cardinalBSpline dx (m + 1)) := by
      refine HasCompactSupport.intro
        (isCompact_Icc (a := -((((m + 1 : ℕ) : ℝ) + 1) * dx / 2))
          (b := (((m + 1 : ℕ) : ℝ) + 1) * dx / 2)) fun x hx ↦
        cardinalBSpline_eq_zero_of_le_abs hdx (m + 1) ?_
      by_contra hlt; push Not at hlt; exact hx ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    have hint : Integrable (cardinalBSpline dx (m + 1)) :=
      hcont.integrable_of_hasCompactSupport hsupp
    exact ⟨hint, continuous_succ_of_integrable (m + 1) hint⟩
/-- Every centered B-spline $S^m$ is Lebesgue integrable on $\mathbb{R}$ when `0 < dx`. -/
theorem integrable_cardinalBSpline {dx : ℝ} (hdx : 0 < dx) (m : ℕ) :
    Integrable (cardinalBSpline dx m) := (integrable_and_continuous_succ_cardinalBSpline hdx m).1
/-- For every $m \in \mathbb{N}$ and `0 < dx`, $S^{m+1}$ is continuous on $\mathbb{R}$. -/
theorem continuous_cardinalBSpline_succ {dx : ℝ} (hdx : 0 < dx) (m : ℕ) :
    Continuous (cardinalBSpline dx (m + 1)) :=
  (integrable_and_continuous_succ_cardinalBSpline hdx m).2
private lemma measurable_cardinalBSpline {dx : ℝ} (hdx : 0 < dx) :
    ∀ m : ℕ, Measurable (cardinalBSpline dx m)
  | 0 => by
    rw [cardinalBSpline_zero_eq_indicator]; exact measurable_const.indicator measurableSet_Ioo
  | m + 1 => (continuous_cardinalBSpline_succ hdx m).measurable
/-- Total mass normalization: $\int_{\mathbb{R}} S^m(x)\,\mathrm{d}x = \Delta x$ for `0 < dx`. -/
theorem integral_cardinalBSpline {dx : ℝ} (hdx : 0 < dx) (m : ℕ) :
    (∫ x : ℝ, cardinalBSpline dx m x) = dx := by
  induction m with
  | zero =>
    rw [cardinalBSpline_zero_eq_indicator, integral_indicator measurableSet_Ioo,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]; ring
  | succ m ih =>
    let I : Set ℝ := Ioc (-dx / 2) (dx / 2)
    have hconv : ∀ x : ℝ, cardinalBSpline dx (m + 1) x =
        (1 / dx) * ∫ u in I, cardinalBSpline dx m (x + u) := fun x ↦ by
      rw [cardinalBSpline_succ_apply]; congr 1
      rw [← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_add_left, (by ring : x + -dx / 2 = x - dx / 2)]
    simp_rw [hconv, integral_const_mul]
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cardinalBSpline dx m (p.1 + p.2))
        (volume.prod (volume.restrict I)) :=
      ((measurable_cardinalBSpline hdx m).comp measurable_add).aestronglyMeasurable
    have hprod : Integrable (fun p : ℝ × ℝ ↦ cardinalBSpline dx m (p.1 + p.2))
        (volume.prod (volume.restrict I)) := by
      rw [integrable_prod_iff' hm]
      refine ⟨Eventually.of_forall fun u ↦ (integrable_cardinalBSpline hdx m).comp_add_right u, ?_⟩
      have hnorm : (fun u : ℝ ↦ ∫ x : ℝ, ‖cardinalBSpline dx m (x + u)‖) = fun _ ↦ dx := by
        ext u; rw [funext fun x ↦ Real.norm_of_nonneg (cardinalBSpline_nonneg hdx m (x + u)),
          integral_add_right_eq_self (cardinalBSpline dx m) u, ih]
      rw [hnorm]; exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    rw [integral_integral_swap hprod,
      funext fun u ↦ (integral_add_right_eq_self (cardinalBSpline dx m) u).trans ih,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; field_simp; ring
/-- Every centered B-spline $S^m$ is bounded above by $1$ when `0 < dx`. -/
theorem cardinalBSpline_le_one {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (x : ℝ) :
    cardinalBSpline dx m x ≤ 1 := by
  induction m generalizing x with
  | zero => rw [cardinalBSpline_zero_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [cardinalBSpline_succ_apply]
    have hle : (∫ y in (x - dx / 2)..(x + dx / 2), cardinalBSpline dx m y) ≤
        ∫ _ in (x - dx / 2)..(x + dx / 2), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (integrable_cardinalBSpline hdx m).intervalIntegrable intervalIntegrable_const
        fun y _ ↦ ih y
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      (by ring : x + dx / 2 - (x - dx / 2) = dx)] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (one_div_mul_cancel hdx.ne')
/-- Derivative identity for $S^{m+2}$: its derivative at $z$ is the centered finite difference of
$S^{m+1}$ across $[z - \Delta x / 2, z + \Delta x / 2]$. -/
theorem hasDerivAt_cardinalBSpline_succ_succ {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (z : ℝ) :
    HasDerivAt (cardinalBSpline dx (m + 2)) ((1 / dx) *
      (cardinalBSpline dx (m + 1) (z + dx / 2) - cardinalBSpline dx (m + 1) (z - dx / 2))) z := by
  have hint := integrable_cardinalBSpline hdx (m + 1)
  have hcont := continuous_cardinalBSpline_succ hdx m
  have hF : ∀ u : ℝ, HasDerivAt (fun w ↦ ∫ y in (0 : ℝ)..w, cardinalBSpline dx (m + 1) y)
      (cardinalBSpline dx (m + 1) u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [funext (cardinalBSpline_succ_eq_sub_primitive (m + 1) hint)]
  exact (((hF (z + dx / 2)).comp_add_const z (dx / 2)).fun_sub
    ((hF (z - dx / 2)).comp_sub_const z (dx / 2))).const_mul (1 / dx)
/-- Differentiating $y \mapsto S^m(\xi - y)$ for $m \ge 2$ yields the staggered central difference
$\frac{1}{\Delta x}(S^{m-1}(\xi - \Delta x / 2 - x) - S^{m-1}(\xi + \Delta x / 2 - x))$. -/
theorem hasDerivAt_cardinalBSpline_sub {dx : ℝ} (hdx : 0 < dx) {m : ℕ} (hm : 2 ≤ m)
    (xi x : ℝ) : HasDerivAt (fun y ↦ cardinalBSpline dx m (xi - y)) ((1 / dx) *
      (cardinalBSpline dx (m - 1) (xi - dx / 2 - x) -
        cardinalBSpline dx (m - 1) (xi + dx / 2 - x))) x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have hcomp := (hasDerivAt_cardinalBSpline_succ_succ hdx k (xi - x)).comp_const_sub xi x
  have hval : -((1 / dx) * (cardinalBSpline dx (k + 1) (xi - x + dx / 2) -
      cardinalBSpline dx (k + 1) (xi - x - dx / 2))) =
      (1 / dx) * (cardinalBSpline dx (k + 2 - 1) (xi - dx / 2 - x) -
        cardinalBSpline dx (k + 2 - 1) (xi + dx / 2 - x)) := by
    change -((1 / dx) * (cardinalBSpline dx (k + 1) (xi - x + dx / 2) -
        cardinalBSpline dx (k + 1) (xi - x - dx / 2))) =
      (1 / dx) * (cardinalBSpline dx (k + 1) (xi - dx / 2 - x) -
        cardinalBSpline dx (k + 1) (xi + dx / 2 - x))
    rw [(by ring : xi - x - dx / 2 = xi - dx / 2 - x),
      (by ring : xi - x + dx / 2 = xi + dx / 2 - x)]; ring
  exact hval ▸ hcomp
end CardinalBSpline

section CardinalBSplinePrim
/-- Normalized primitive $\Phi^m(x) = \frac{1}{\Delta x} \int_{-\infty}^x S^m(y)\,\mathrm{d}y$ of
the degree-$m$ centered B-spline shape function. -/
def cardinalBSplinePrim (dx : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 / dx) * ∫ y in Iic x, cardinalBSpline dx m y
theorem cardinalBSplinePrim_def (dx : ℝ) (m : ℕ) (x : ℝ) :
    cardinalBSplinePrim dx m x = (1 / dx) * ∫ y in Iic x, cardinalBSpline dx m y := rfl
theorem cardinalBSplinePrim_apply (dx : ℝ) (m : ℕ) (x : ℝ) :
    cardinalBSplinePrim dx m x = (1 / dx) * ∫ y in Iic x, cardinalBSpline dx m y := rfl
private lemma cardinalBSplinePrim_sub_of_le {dx : ℝ} (hdx : 0 < dx) (m : ℕ) {x1 x2 : ℝ}
    (hle : x1 ≤ x2) : cardinalBSplinePrim dx m x2 - cardinalBSplinePrim dx m x1 =
      (1 / dx) * ∫ y in x1..x2, cardinalBSpline dx m y := by
  have hint := integrable_cardinalBSpline hdx m
  have hdisj : Disjoint (Iic x1) (Ioc x1 x2) :=
    disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1 hy2.1
  rw [cardinalBSplinePrim_apply, cardinalBSplinePrim_apply, (Iic_union_Ioc_eq_Iic hle).symm,
    setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
    intervalIntegral.integral_of_le hle]; ring
/-- Fundamental interval-integral increment identity for $\Phi^m$:
$\Phi^m(x_2) - \Phi^m(x_1) = \frac{1}{\Delta x} \int_{x_1}^{x_2} S^m(y)\,\mathrm{d}y$. -/
theorem cardinalBSplinePrim_sub_eq_intervalIntegral {dx : ℝ} (hdx : 0 < dx) (m : ℕ)
    (x1 x2 : ℝ) : cardinalBSplinePrim dx m x2 - cardinalBSplinePrim dx m x1 =
      (1 / dx) * ∫ y in x1..x2, cardinalBSpline dx m y := by
  rcases le_total x1 x2 with hle | hle
  · exact cardinalBSplinePrim_sub_of_le hdx m hle
  · rw [intervalIntegral.integral_symm x2 x1]; linarith [cardinalBSplinePrim_sub_of_le hdx m hle]
/-- Recursive primitive difference identity $S^{m+1}(z) = \Phi^m(z + \Delta x / 2) -
\Phi^m(z - \Delta x / 2)$. -/
theorem cardinalBSpline_succ_eq_prim_sub {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (z : ℝ) :
    cardinalBSpline dx (m + 1) z =
      cardinalBSplinePrim dx m (z + dx / 2) - cardinalBSplinePrim dx m (z - dx / 2) :=
  (cardinalBSplinePrim_sub_eq_intervalIntegral hdx m (z - dx / 2) (z + dx / 2)).symm
/-- For every $m \ge 1$ and `0 < dx`, $S^m(z) = \Phi^{m-1}(z + \Delta x / 2) -
\Phi^{m-1}(z - \Delta x / 2)$. -/
theorem cardinalBSpline_eq_prim_sub {dx : ℝ} (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    cardinalBSpline dx m z =
      cardinalBSplinePrim dx (m - 1) (z + dx / 2) -
        cardinalBSplinePrim dx (m - 1) (z - dx / 2) := by
  cases m with
  | zero => omega
  | succ k => exact cardinalBSpline_succ_eq_prim_sub hdx k z
/-- For every $m \in \mathbb{N}$ and `0 < dx`, $\Phi^{m+1}$ has derivative
$\frac{1}{\Delta x} S^{m+1}(x)$ at every $x$. -/
theorem hasDerivAt_cardinalBSplinePrim_succ {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (x : ℝ) :
    HasDerivAt (cardinalBSplinePrim dx (m + 1)) ((1 / dx) * cardinalBSpline dx (m + 1) x) x := by
  have hint := integrable_cardinalBSpline hdx (m + 1)
  have hcont := continuous_cardinalBSpline_succ hdx m
  rw [funext fun u ↦ (by linarith [cardinalBSplinePrim_sub_eq_intervalIntegral hdx (m + 1) 0 u] :
    cardinalBSplinePrim dx (m + 1) u = cardinalBSplinePrim dx (m + 1) 0 +
      (1 / dx) * ∫ y in (0 : ℝ)..u, cardinalBSpline dx (m + 1) y)]
  exact ((intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_mul
    (1 / dx)).const_add (cardinalBSplinePrim dx (m + 1) 0)
/-- Global $\frac{1}{\Delta x}$-Lipschitz estimate for the normalized primitive $\Phi^m$. -/
theorem abs_cardinalBSplinePrim_sub_le {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (x1 x2 : ℝ) :
    |cardinalBSplinePrim dx m x2 - cardinalBSplinePrim dx m x1| ≤ (1 / dx) * |x2 - x1| := by
  rw [cardinalBSplinePrim_sub_eq_intervalIntegral hdx m x1 x2, abs_mul,
    abs_of_pos (one_div_pos.mpr hdx)]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm : ∀ y ∈ uIoc x1 x2, ‖cardinalBSpline dx m y‖ ≤ (1 : ℝ) := fun y _ ↦ by
    rw [Real.norm_of_nonneg (cardinalBSpline_nonneg hdx m y)]; exact cardinalBSpline_le_one hdx m y
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm
/-- Left tail saturation: $\Phi^m(x) = 0$ whenever $x \le -(m + 1) \Delta x / 2$. -/
theorem cardinalBSplinePrim_eq_zero_of_le {dx : ℝ} (hdx : 0 < dx) (m : ℕ) {x : ℝ}
    (hx : x ≤ -(((m : ℝ) + 1) * dx / 2)) : cardinalBSplinePrim dx m x = 0 := by
  rw [cardinalBSplinePrim_apply]
  have hzero : (∫ y in Iic x, cardinalBSpline dx m y) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      cardinalBSpline_eq_zero_of_le_abs hdx m ?_
    have hR : 0 ≤ ((m : ℝ) + 1) * dx / 2 := by positivity
    rw [abs_of_nonpos (by linarith [mem_Iic.mp hy])]; linarith [mem_Iic.mp hy]
  rw [hzero, mul_zero]
/-- Right tail saturation: $\Phi^m(x) = 1$ whenever $x \ge (m + 1) \Delta x / 2$. -/
theorem cardinalBSplinePrim_eq_one_of_ge {dx : ℝ} (hdx : 0 < dx) (m : ℕ) {x : ℝ}
    (hx : ((m : ℝ) + 1) * dx / 2 ≤ x) : cardinalBSplinePrim dx m x = 1 := by
  rw [cardinalBSplinePrim_apply, ← integral_indicator measurableSet_Iic]
  have hind : (Iic x).indicator (cardinalBSpline dx m) = cardinalBSpline dx m := by
    ext y; by_cases hy : y ∈ Iic x
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]; symm
      have hR : 0 ≤ ((m : ℝ) + 1) * dx / 2 := by positivity
      have hgt : x < y := not_le.mp hy
      exact cardinalBSpline_eq_zero_of_le_abs hdx m (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [hind, integral_cardinalBSpline hdx m, one_div_mul_cancel hdx.ne']
end CardinalBSplinePrim

section ClosedForms
private lemma cardinalBSpline_one_nonneg_arg {dx : ℝ} (hdx : 0 < dx) {x : ℝ} (hx : 0 ≤ x) :
    cardinalBSpline dx 1 x = if |x| < dx then 1 - |x / dx| else 0 := by
  by_cases hlt : x < dx
  · have habs : |x| < dx := by rwa [abs_of_nonneg hx]
    rw [ite_eq_left habs, cardinalBSpline_succ_apply]
    have hint0 := integrable_cardinalBSpline hdx 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := dx / 2)
      hint0.intervalIntegrable hint0.intervalIntegrable]
    have hae : ∀ᵐ y ∂volume, y ∈ uIoc (x - dx / 2) (dx / 2) → cardinalBSpline dx 0 y = 1 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (dx / 2))] with y hy hmem
      rw [uIoc_of_le (by linarith)] at hmem; rw [cardinalBSpline_zero_apply,
        ite_eq_left (abs_lt.mpr ⟨by linarith [hmem.1], lt_of_le_of_ne hmem.2 hy⟩)]
    have hcongr : (∫ y in (dx / 2)..(x + dx / 2), cardinalBSpline dx 0 y) =
        ∫ _ in (dx / 2)..(x + dx / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le (by linarith)] at hy
      rw [cardinalBSpline_zero_apply, abs_of_pos (by linarith [hy.1]),
        ite_eq_right (not_lt.mpr hy.1)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, hcongr, intervalIntegral.integral_zero, add_zero,
      abs_of_nonneg (div_nonneg hx hdx.le)]; field_simp; ring
  · rw [ite_eq_right (by rwa [abs_of_nonneg hx])]
    exact cardinalBSpline_eq_zero_of_le_abs hdx 1
      (by rw [abs_of_nonneg hx]; linarith [not_lt.mp hlt])
/-- Closed-form piecewise linear hat formula for the first-order B-spline $S^1$. -/
theorem cardinalBSpline_one_eq {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    cardinalBSpline dx 1 x = if |x| < dx then 1 - |x / dx| else 0 := by
  rcases le_total 0 x with hx | hx
  · exact cardinalBSpline_one_nonneg_arg hdx hx
  · rw [← cardinalBSpline_neg, cardinalBSpline_one_nonneg_arg hdx (neg_nonneg.mpr hx), abs_neg,
      neg_div, abs_neg]
private lemma cardinalBSpline_one_eq_on_Icc {dx : ℝ} (hdx : 0 < dx) {y : ℝ}
    (hy : |y| ≤ dx) : cardinalBSpline dx 1 y = 1 - |y| / dx := by
  rw [cardinalBSpline_one_eq hdx, abs_div, abs_of_pos hdx]
  rcases lt_or_eq_of_le hy with hlt | heq
  · exact ite_eq_left hlt
  · rw [ite_eq_right (by linarith), heq, div_self hdx.ne', sub_self]
private lemma integral_one_add_mul_div {dx : ℝ} (hdx : 0 < dx) (s a b : ℝ) :
    (∫ y in a..b, (1 + s * (y / dx))) =
      (b + s * b ^ 2 / (2 * dx)) - (a + s * a ^ 2 / (2 * dx)) := by
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun u ↦ u + s * u ^ 2 / (2 * dx)) (1 + s * (y / dx)) y := fun y _ ↦ by
    convert (hasDerivAt_id' y).fun_add
      ((((hasDerivAt_id' y).pow 2).const_mul s).div_const (2 * dx)) using 1; field_simp; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add (continuous_const.mul (continuous_id.div_const dx))).intervalIntegrable
      _ _)
/-- Closed-form quadratic evaluation of the normalized primitive $\Phi^1$ of $S^1$. -/
theorem cardinalBSplinePrim_one_eq {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    cardinalBSplinePrim dx 1 x =
      if x < -dx then 0 else if x ≤ 0 then (1 / 2) * (x / dx + 1) ^ 2
      else if x ≤ dx then 1 - (1 / 2) * (1 - x / dx) ^ 2 else 1 := by
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hzero_neg : cardinalBSplinePrim dx 1 (-dx) = 0 :=
    cardinalBSplinePrim_eq_zero_of_le hdx 1 (by linarith)
  by_cases h1 : x < -dx
  · rw [ite_eq_left h1]; exact cardinalBSplinePrim_eq_zero_of_le hdx 1 (by linarith)
  · rw [ite_eq_right h1]; have hge_neg : -dx ≤ x := not_lt.mp h1
    have hmid_int : ∀ b : ℝ, -dx ≤ b → b ≤ 0 →
        (1 / dx) * (∫ y in (-dx)..b, cardinalBSpline dx 1 y) = (1 / 2) * (b / dx + 1) ^ 2 := by
      intro b hb1 hb2
      have hcongr : (∫ y in (-dx)..b, cardinalBSpline dx 1 y) =
          ∫ y in (-dx)..b, (1 + 1 * (y / dx)) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hb1] at hy
        rw [cardinalBSpline_one_eq_on_Icc hdx (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩),
          abs_of_nonpos (hy.2.trans hb2)]; ring
      rw [hcongr, integral_one_add_mul_div hdx 1 (-dx) b]; field_simp; ring
    by_cases h2 : x ≤ 0
    · rw [ite_eq_left h2]
      have hsub := cardinalBSplinePrim_sub_eq_intervalIntegral hdx 1 (-dx) x
      rw [hzero_neg, sub_zero] at hsub; rw [hsub, hmid_int x hge_neg h2]
    · rw [ite_eq_right h2]; have hpos : 0 < x := not_le.mp h2
      have hprim0 : cardinalBSplinePrim dx 1 0 = 1 / 2 := by
        have hsub := cardinalBSplinePrim_sub_eq_intervalIntegral hdx 1 (-dx) 0
        rw [hzero_neg, sub_zero] at hsub; rw [hsub, hmid_int 0 (by linarith) le_rfl]; norm_num
      by_cases h3 : x ≤ dx
      · rw [ite_eq_left h3]
        have hsub := cardinalBSplinePrim_sub_eq_intervalIntegral hdx 1 0 x
        have hcongr : (∫ y in (0 : ℝ)..x, cardinalBSpline dx 1 y) =
            ∫ y in (0 : ℝ)..x, (1 + (-1) * (y / dx)) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hpos.le] at hy
          rw [cardinalBSpline_one_eq_on_Icc hdx
            (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩), abs_of_nonneg hy.1]; ring
        rw [hcongr, integral_one_add_mul_div hdx (-1) 0 x, hprim0] at hsub
        have hcalc : (1 / dx) * ((x + -1 * x ^ 2 / (2 * dx)) - (0 + -1 * 0 ^ 2 / (2 * dx))) =
            1 / 2 - (1 / 2) * (1 - x / dx) ^ 2 := by field_simp; ring
        linarith
      · rw [ite_eq_right h3]
        exact cardinalBSplinePrim_eq_one_of_ge hdx 1 (by linarith [not_le.mp h3])
private lemma cardinalBSpline_two_nonneg_arg {dx : ℝ} (hdx : 0 < dx) {x : ℝ} (hx : 0 ≤ x) :
    cardinalBSpline dx 2 x = if |x| ≤ dx / 2 then 3 / 4 - (x / dx) ^ 2
      else if |x| ≤ 3 * dx / 2 then (1 / 2) * (3 / 2 - |x / dx|) ^ 2 else 0 := by
  rw [cardinalBSpline_succ_eq_prim_sub hdx 1 x, cardinalBSplinePrim_one_eq hdx,
    cardinalBSplinePrim_one_eq hdx, abs_of_nonneg hx, abs_of_nonneg (div_nonneg hx hdx.le)]
  by_cases h1 : x ≤ dx / 2
  · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    field_simp; ring
  · rw [ite_eq_right h1]; have hgt1 : dx / 2 < x := not_le.mp h1
    by_cases h2 : x ≤ 3 * dx / 2
    · rw [ite_eq_left h2, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left (by linarith)]; field_simp; ring
    · rw [ite_eq_right h2, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]; ring
/-- Closed-form piecewise quadratic formula for the second-order B-spline $S^2$. -/
theorem cardinalBSpline_two_eq {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    cardinalBSpline dx 2 x = if |x| ≤ dx / 2 then 3 / 4 - (x / dx) ^ 2
      else if |x| ≤ 3 * dx / 2 then (1 / 2) * (3 / 2 - |x / dx|) ^ 2 else 0 := by
  rcases le_total 0 x with hx | hx
  · exact cardinalBSpline_two_nonneg_arg hdx hx
  · rw [← cardinalBSpline_neg, cardinalBSpline_two_nonneg_arg hdx (neg_nonneg.mpr hx), abs_neg,
      neg_div, abs_neg, neg_sq]

end ClosedForms

section PartitionOfUnity
private lemma tsum_cardinalBSpline_one_int_shift {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    (∑' j : ℤ, cardinalBSpline dx 1 ((j : ℝ) * dx - x)) = 1 := by
  let k : ℤ := ⌊x / dx⌋
  have hk_le : (k : ℝ) * dx ≤ x := (le_div_iff₀ hdx).mp (Int.floor_le (x / dx))
  have hk_lt : x < ((k : ℝ) + 1) * dx := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx))
  have hsupp : ∀ j ∉ ({k, k + 1} : Finset ℤ), cardinalBSpline dx 1 ((j : ℝ) * dx - x) = 0 := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    refine cardinalBSpline_eq_zero_of_le_abs hdx 1 ?_
    rcases (by omega : j ≤ k - 1 ∨ k + 2 ≤ j) with hle | hge
    · have hj_cast : (j : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hle
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
    · have hj_cast : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega : k ≠ k + 1)]
  have hval_k : cardinalBSpline dx 1 ((k : ℝ) * dx - x) = 1 - (x - (k : ℝ) * dx) / dx := by
    rw [cardinalBSpline_one_eq hdx, ite_eq_left (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_div, abs_of_pos hdx, abs_of_nonpos (by linarith)]; ring
  have hval_k1 : cardinalBSpline dx 1 (((k + 1 : ℤ) : ℝ) * dx - x) =
      1 - (((k : ℝ) + 1) * dx - x) / dx := by
    push_cast; rw [cardinalBSpline_one_eq_on_Icc hdx (by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by linarith)]
  rw [hval_k, hval_k1]; field_simp; ring
private lemma exists_finset_int_shift_support {dx : ℝ} (hdx : 0 < dx) (m : ℕ) (a b : ℝ) :
    ∃ S : Finset ℤ, ∀ j ∉ S, ∀ m' ≤ m, ∀ y ∈ Icc a b,
      cardinalBSpline dx m' ((j : ℝ) * dx - y) = 0 := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((max |a| |b| + ((m : ℝ) + 1) * dx / 2) / dx)
  refine ⟨Finset.Icc (-(K : ℤ)) K, fun j hj m' hm' y hy ↦ ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at hj
  have hy_abs : |y| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [hy.1, le_max_left |a| |b|, neg_abs_le a],
     by linarith [hy.2, le_max_right |a| |b|, le_abs_self b]⟩
  have hK_lt : (K : ℝ) < |(j : ℝ)| := by
    rcases hj with hlt | hgt
    · have hneg : (j : ℝ) < -(K : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hpos : (K : ℝ) < (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; exact hpos
  have hB_lt := ((div_lt_iff₀ hdx).mp hK).trans (mul_lt_mul_of_pos_right hK_lt hdx)
  have hm_le : ((m' : ℝ) + 1) * dx / 2 ≤ ((m : ℝ) + 1) * dx / 2 := by
    have : (m' : ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith
  have htri : |(j : ℝ) * dx| - |y| ≤ |(j : ℝ) * dx - y| := abs_sub_abs_le_abs_sub _ _
  rw [abs_mul, abs_of_pos hdx] at htri
  exact cardinalBSpline_eq_zero_of_le_abs hdx m' (by linarith)
/-- Integer-lattice partition of unity: for every $m \ge 1$, `0 < dx`, and $x \in \mathbb{R}$,
$\sum_{j \in \mathbb{Z}} S^m(j \Delta x - x) = 1$. -/
theorem tsum_cardinalBSpline_int_shift {dx : ℝ} (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∑' j : ℤ, cardinalBSpline dx m ((j : ℝ) * dx - x)) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm; induction k generalizing x with
  | zero => exact tsum_cardinalBSpline_one_int_shift hdx x
  | succ k ih =>
    obtain ⟨S, hS⟩ := exists_finset_int_shift_support hdx (k + 2) (x - dx / 2) (x + dx / 2)
    rw [tsum_eq_sum fun j hj ↦ hS j hj (k + 2) le_rfl x ⟨by linarith, by linarith⟩]
    have hterm : ∀ j : ℤ, cardinalBSpline dx (k + 2) ((j : ℝ) * dx - x) = (1 / dx) *
        ∫ y in (x - dx / 2)..(x + dx / 2), cardinalBSpline dx (k + 1) ((j : ℝ) * dx - y) :=
      fun j ↦ by
        rw [cardinalBSpline_succ_apply]; congr 1
        rw [(by ring : (j : ℝ) * dx - x - dx / 2 = (j : ℝ) * dx - (x + dx / 2)),
          (by ring : (j : ℝ) * dx - x + dx / 2 = (j : ℝ) * dx - (x - dx / 2))]
        exact (intervalIntegral.integral_comp_sub_left (f := cardinalBSpline dx (k + 1))
          ((j : ℝ) * dx)).symm
    simp_rw [hterm, ← Finset.mul_sum]
    have hint : ∀ j ∈ S, IntervalIntegrable
        (fun y ↦ cardinalBSpline dx (k + 1) ((j : ℝ) * dx - y))
        volume (x - dx / 2) (x + dx / 2) := fun j _ ↦
      ((continuous_cardinalBSpline_succ hdx k).comp
        (continuous_const.sub continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum hint]
    have hcongr : (∫ y in (x - dx / 2)..(x + dx / 2),
        ∑ j ∈ S, cardinalBSpline dx (k + 1) ((j : ℝ) * dx - y)) =
        ∫ _ in (x - dx / 2)..(x + dx / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le (by linarith)] at hy
      have htsum : (∑' j : ℤ, cardinalBSpline dx (k + 1) ((j : ℝ) * dx - y)) =
          ∑ j ∈ S, cardinalBSpline dx (k + 1) ((j : ℝ) * dx - y) :=
        tsum_eq_sum fun j hj ↦ hS j hj (k + 1) (Nat.le_succ _) y hy
      rw [← htsum, ih y]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      (by ring : x + dx / 2 - (x - dx / 2) = dx), one_div_mul_cancel hdx.ne']
/-- Staggered half-integer partition of unity: for every $m \ge 1$, `0 < dx`, and
$x \in \mathbb{R}$, $\sum_{j \in \mathbb{Z}} S^m((j + 1/2) \Delta x - x) = 1$. -/
theorem tsum_cardinalBSpline_half_int_shift {dx : ℝ} (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) : (∑' j : ℤ, cardinalBSpline dx m (((j : ℝ) + 1 / 2) * dx - x)) = 1 := by
  rw [funext fun j : ℤ ↦ congrArg (cardinalBSpline dx m)
    (by ring : ((j : ℝ) + 1 / 2) * dx - x = (j : ℝ) * dx - (x - dx / 2))]
  exact tsum_cardinalBSpline_int_shift hdx hm (x - dx / 2)

end PartitionOfUnity

section PeriodicBSpline
/-- Canonical $L$-periodic torus B-spline shape function ($L = N_x \Delta x$) obtained by
periodizing `cardinalBSpline dx m` over all period shifts $k N_x \Delta x$ ($k \in \mathbb{Z}$). -/
def periodicBSpline (dx : ℝ) (Nx m : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℤ, cardinalBSpline dx m (z + (k : ℝ) * ((Nx : ℝ) * dx))
theorem periodicBSpline_def (dx : ℝ) (Nx m : ℕ) (z : ℝ) : periodicBSpline dx Nx m z =
    ∑' k : ℤ, cardinalBSpline dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) := rfl
theorem periodicBSpline_apply (dx : ℝ) (Nx m : ℕ) (z : ℝ) : periodicBSpline dx Nx m z =
    ∑' k : ℤ, cardinalBSpline dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) := rfl
/-- Canonical quasi-periodic primitive on the torus of period $L = N_x \Delta x$, constructed by
summing centered increments $\Phi^m(z + k L) - \Phi^m(k L)$ over $k \in \mathbb{Z}$. -/
def periodicBSplinePrim (dx : ℝ) (Nx m : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℤ, (cardinalBSplinePrim dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) -
    cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx)))
theorem periodicBSplinePrim_def (dx : ℝ) (Nx m : ℕ) (z : ℝ) :
    periodicBSplinePrim dx Nx m z = ∑' k : ℤ,
      (cardinalBSplinePrim dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) -
        cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))) := rfl
theorem periodicBSplinePrim_apply (dx : ℝ) (Nx m : ℕ) (z : ℝ) :
    periodicBSplinePrim dx Nx m z = ∑' k : ℤ,
      (cardinalBSplinePrim dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) -
        cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))) := rfl
/-- The periodic B-spline shape function is even for all parameters `dx`, `Nx`, and `m`. -/
theorem periodicBSpline_neg (dx : ℝ) (Nx m : ℕ) (z : ℝ) :
    periodicBSpline dx Nx m (-z) = periodicBSpline dx Nx m z := by
  rw [periodicBSpline_apply, ← (Equiv.neg ℤ).tsum_eq, periodicBSpline_apply]
  refine tsum_congr fun k ↦ ?_; simp only [Equiv.neg_apply]
  rw [(by push_cast; ring :
    -z + ((-k : ℤ) : ℝ) * ((Nx : ℝ) * dx) = -(z + (k : ℝ) * ((Nx : ℝ) * dx))), cardinalBSpline_neg]
private lemma period_pos (Nx : ℕ) [NeZero Nx] {dx : ℝ} (hdx : 0 < dx) : 0 < (Nx : ℝ) * dx := by
  have hNx : (0 : ℝ) < Nx := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nx)); positivity
private lemma exists_nat_periodic_cutoff (Nx : ℕ) [NeZero Nx] {dx : ℝ} (hdx : 0 < dx)
    (m : ℕ) (B : ℝ) : ∃ K : ℕ,
      (∀ k : ℤ, (K : ℤ) < k → ∀ m' ≤ m, ∀ z : ℝ, |z| ≤ B →
        ((m' : ℝ) + 1) * dx / 2 ≤ z + (k : ℝ) * ((Nx : ℝ) * dx)) ∧
      (∀ k : ℤ, k < -(K : ℤ) → ∀ m' ≤ m, ∀ z : ℝ, |z| ≤ B →
        z + (k : ℝ) * ((Nx : ℝ) * dx) ≤ -(((m' : ℝ) + 1) * dx / 2)) := by
  have hL : 0 < (Nx : ℝ) * dx := period_pos Nx hdx
  obtain ⟨K, hK⟩ := exists_nat_gt ((B + ((m : ℝ) + 1) * dx / 2) / ((Nx : ℝ) * dx))
  have hKL : B + ((m : ℝ) + 1) * dx / 2 < (K : ℝ) * ((Nx : ℝ) * dx) := (div_lt_iff₀ hL).mp hK
  refine ⟨K, fun k hk m' hm' z hz ↦ ?_, fun k hk m' hm' z hz ↦ ?_⟩
  · have hm_le : ((m' : ℝ) + 1) * dx / 2 ≤ ((m : ℝ) + 1) * dx / 2 := by
      have : (m' : ℝ) ≤ m := by exact_mod_cast hm'
      nlinarith
    have hkL := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le : (K : ℝ) ≤ k) hL.le
    linarith [(abs_le.mp hz).1]
  · have hm_le : ((m' : ℝ) + 1) * dx / 2 ≤ ((m : ℝ) + 1) * dx / 2 := by
      have : (m' : ℝ) ≤ m := by exact_mod_cast hm'
      nlinarith
    have hkL := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le : (k : ℝ) ≤ -K) hL.le
    linarith [(abs_le.mp hz).2]
private lemma spline_zero_of_tail {dx : ℝ} (hdx : 0 < dx) (m : ℕ) {u : ℝ}
    (h : u ≤ -(((m : ℝ) + 1) * dx / 2) ∨ ((m : ℝ) + 1) * dx / 2 ≤ u) :
    cardinalBSpline dx m u = 0 := by
  have hR : 0 ≤ ((m : ℝ) + 1) * dx / 2 := by positivity
  rcases h with hle | hge
  · exact cardinalBSpline_eq_zero_of_le_abs hdx m (by rw [abs_of_nonpos (by linarith)]; linarith)
  · exact cardinalBSpline_eq_zero_of_le_abs hdx m (by rw [abs_of_nonneg (by linarith)]; linarith)
private lemma exists_finset_periodic_eq_sum (Nx : ℕ) [NeZero Nx] {dx : ℝ} (hdx : 0 < dx)
    (m : ℕ) (B : ℝ) (hB : 0 ≤ B) : ∃ S : Finset ℤ,
      (∀ m' ≤ m, ∀ z : ℝ, |z| ≤ B → periodicBSpline dx Nx m' z =
        ∑ k ∈ S, cardinalBSpline dx m' (z + (k : ℝ) * ((Nx : ℝ) * dx))) ∧
      (∀ m' ≤ m, ∀ z : ℝ, |z| ≤ B → periodicBSplinePrim dx Nx m' z =
        ∑ k ∈ S, (cardinalBSplinePrim dx m' (z + (k : ℝ) * ((Nx : ℝ) * dx)) -
          cardinalBSplinePrim dx m' ((k : ℝ) * ((Nx : ℝ) * dx)))) := by
  obtain ⟨K, hpos, hneg⟩ := exists_nat_periodic_cutoff Nx hdx m B
  have h0B : |(0 : ℝ)| ≤ B := by simpa using hB
  refine ⟨Finset.Icc (-(K : ℤ)) K, fun m' hm' z hz ↦ ?_, fun m' hm' z hz ↦ ?_⟩
  · rw [periodicBSpline_apply]; refine tsum_eq_sum fun k hk ↦ spline_zero_of_tail hdx m' ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    exact hk.imp (fun h ↦ hneg k h m' hm' z hz) (fun h ↦ hpos k h m' hm' z hz)
  · rw [periodicBSplinePrim_apply]; refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt | hgt
    · have h0 := hneg k hlt m' hm' 0 h0B; rw [zero_add] at h0
      rw [cardinalBSplinePrim_eq_zero_of_le hdx m' (hneg k hlt m' hm' z hz),
        cardinalBSplinePrim_eq_zero_of_le hdx m' h0, sub_self]
    · have h0 := hpos k hgt m' hm' 0 h0B; rw [zero_add] at h0
      rw [cardinalBSplinePrim_eq_one_of_ge hdx m' (hpos k hgt m' hm' z hz),
        cardinalBSplinePrim_eq_one_of_ge hdx m' h0, sub_self]
/-- The periodized B-spline shape function is invariant under translation by $L = N_x \Delta x$. -/
theorem periodicBSpline_add_period {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx) (m : ℕ) (z : ℝ) :
    periodicBSpline dx Nx m (z + (Nx : ℝ) * dx) = periodicBSpline dx Nx m z := by
  have hL : 0 < (Nx : ℝ) * dx := period_pos Nx hdx
  obtain ⟨K, hpos, hneg⟩ := exists_nat_periodic_cutoff Nx hdx m (|z| + (Nx : ℝ) * dx)
  have hsupp_rhs : ∀ k ∉ Finset.Icc (-(K : ℤ)) (K + 1),
      cardinalBSpline dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) = 0 := fun k hk ↦ by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    exact spline_zero_of_tail hdx m (hk.imp (fun h ↦ hneg k h m le_rfl z (by linarith))
      (fun h ↦ hpos k (by omega) m le_rfl z (by linarith)))
  have hsupp_lhs : ∀ k ∉ Finset.Icc (-(K : ℤ) - 1) K,
      cardinalBSpline dx m (z + (Nx : ℝ) * dx + (k : ℝ) * ((Nx : ℝ) * dx)) = 0 := fun k hk ↦ by
    rw [(by push_cast; ring : z + (Nx : ℝ) * dx + (k : ℝ) * ((Nx : ℝ) * dx) =
      z + ((k + 1 : ℤ) : ℝ) * ((Nx : ℝ) * dx))]
    exact hsupp_rhs (k + 1) (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  rw [periodicBSpline_apply, periodicBSpline_apply, tsum_eq_sum hsupp_lhs, tsum_eq_sum hsupp_rhs]
  refine Finset.sum_nbij (· + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun j hj ↦ ⟨j - 1, ?_, by ring⟩) (fun k _ ↦ by congr 1; push_cast; ring)
  · simp only [Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega
/-- For `0 < dx`, the periodic B-spline shape function is pointwise nonnegative. -/
theorem periodicBSpline_nonneg {dx : ℝ} (hdx : 0 < dx) (Nx m : ℕ) (z : ℝ) :
    0 ≤ periodicBSpline dx Nx m z := tsum_nonneg fun _ ↦ cardinalBSpline_nonneg hdx m _
/-- When $(m + 1) \Delta x \le N_x \Delta x$, the periodic B-spline agrees with `cardinalBSpline`
on the fundamental symmetric interval $[-N_x \Delta x / 2, N_x \Delta x / 2]$. -/
theorem periodicBSpline_eq_cardinalBSpline {dx : ℝ} {Nx m : ℕ} (hdx : 0 < dx) (hNx : m + 1 ≤ Nx)
    {z : ℝ} (hz : |z| ≤ (Nx : ℝ) * dx / 2) :
    periodicBSpline dx Nx m z = cardinalBSpline dx m z := by
  rw [periodicBSpline_apply, tsum_eq_single (0 : ℤ)]
  · simp
  · intro k hk
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hNx_cast : (m : ℝ) + 1 ≤ (Nx : ℝ) := by exact_mod_cast hNx
    have hL_nonneg : 0 ≤ (Nx : ℝ) * dx := by positivity
    have htri : |(k : ℝ) * ((Nx : ℝ) * dx)| - |z| ≤ |z + (k : ℝ) * ((Nx : ℝ) * dx)| := by
      simpa [sub_neg_eq_add, abs_neg, add_comm] using
        abs_sub_abs_le_abs_sub ((k : ℝ) * ((Nx : ℝ) * dx)) (-z)
    rw [abs_mul, abs_of_nonneg hL_nonneg] at htri
    have hmul := mul_le_mul_of_nonneg_right hk_abs hL_nonneg
    exact cardinalBSpline_eq_zero_of_le_abs hdx m (by nlinarith)
/-- Nodal partition of unity on periodic cell interfaces: for every `0 < dx`, `[NeZero Nx]`,
$m \ge 1$, and $x \in \mathbb{R}$, $\sum_{i \in \mathbb{Z} / N_x \mathbb{Z}}
S^m_{\mathrm{per}}(x_i - x) = 1$. -/
theorem sum_periodicBSpline_interfaceNode {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx) {m : ℕ}
    (hm : 1 ≤ m) (x : ℝ) :
    (∑ i : ZMod Nx, periodicBSpline dx Nx m (interfaceNode dx i - x)) = 1 := by
  have hNx_pos : 0 < Nx := Nat.pos_of_ne_zero (NeZero.ne Nx)
  have hNx_int : (0 : ℤ) < (Nx : ℤ) := by exact_mod_cast hNx_pos
  let B : ℝ := (Nx : ℝ) * dx + |x|
  obtain ⟨K, hpos, hneg⟩ := exists_nat_periodic_cutoff Nx hdx m B
  let SK : Finset ℤ := Finset.Icc (-(K : ℤ) - 1) K
  have hrow : ∀ i : ZMod Nx, periodicBSpline dx Nx m (interfaceNode dx i - x) =
      ∑ k ∈ SK, cardinalBSpline dx m (interfaceNode dx i - x + (k : ℝ) * ((Nx : ℝ) * dx)) :=
    fun i ↦ by
      rw [periodicBSpline_apply]; refine tsum_eq_sum fun k hk ↦ ?_
      simp only [SK, Finset.mem_Icc, not_and_or, not_le] at hk
      have hi_le : |interfaceNode dx i - x| ≤ B := by
        have hival : (i.val : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast (ZMod.val_lt i).le
        have hi_nonneg : 0 ≤ interfaceNode dx i := by rw [interfaceNode_apply]; positivity
        have hi_ub : interfaceNode dx i ≤ (Nx : ℝ) * dx := by
          rw [interfaceNode_apply]; exact mul_le_mul_of_nonneg_right hival hdx.le
        have htri := abs_sub (interfaceNode dx i) x
        rw [abs_of_nonneg hi_nonneg] at htri; dsimp only [B]; linarith
      exact spline_zero_of_tail hdx m (hk.imp (fun h ↦ hneg k (by omega) m le_rfl _ hi_le)
        (fun h ↦ hpos k h m le_rfl _ hi_le))
  simp_rw [hrow]; rw [← Finset.sum_product' (s := (Finset.univ : Finset (ZMod Nx))) (t := SK)]
  let J : Finset ℤ := Finset.Ico ((-(K : ℤ) - 1) * (Nx : ℤ)) (((K : ℤ) + 1) * (Nx : ℤ))
  have hbij : (∑ p ∈ (Finset.univ : Finset (ZMod Nx)) ×ˢ SK,
      cardinalBSpline dx m (interfaceNode dx p.1 - x + (p.2 : ℝ) * ((Nx : ℝ) * dx))) =
      ∑ j ∈ J, cardinalBSpline dx m ((j : ℝ) * dx - x) := by
    refine Finset.sum_nbij (fun p : ZMod Nx × ℤ ↦ (p.1.val : ℤ) + p.2 * (Nx : ℤ))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun j hj ↦ ?_)
      (fun p _ ↦ by rw [interfaceNode_apply]; congr 1; push_cast; ring)
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, SK, Finset.mem_Icc] at hp
      simp only [J, Finset.mem_Ico]
      have hval_lt : (p.1.val : ℤ) < (Nx : ℤ) := by exact_mod_cast ZMod.val_lt p.1
      have hval_ge : (0 : ℤ) ≤ (p.1.val : ℤ) := Nat.cast_nonneg _
      exact ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
    · dsimp only at heq
      have hdiv : ∀ p : ZMod Nx × ℤ, ((p.1.val : ℤ) + p.2 * (Nx : ℤ)) / (Nx : ℤ) = p.2 :=
        fun p ↦ by rw [Int.add_mul_ediv_right _ _ hNx_int.ne',
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ZMod.val_lt p.1), zero_add]
      have hk_eq : p₁.2 = p₂.2 := by rw [← hdiv p₁, heq, hdiv p₂]
      rw [hk_eq] at heq; ext
      · exact ZMod.val_injective Nx (Int.ofNat.inj (add_right_cancel heq))
      · exact hk_eq
    · simp only [Finset.mem_coe, J, Finset.mem_Ico] at hj
      let q : ℤ := j / (Nx : ℤ); let r : ℤ := j % (Nx : ℤ)
      have hr_ge : 0 ≤ r := Int.emod_nonneg j hNx_int.ne'
      have hr_lt : r < (Nx : ℤ) := Int.emod_lt_of_pos j hNx_int
      have hqr : r + (Nx : ℤ) * q = j := Int.emod_add_mul_ediv j (Nx : ℤ)
      have hq_mem : q ∈ SK := by
        simp only [SK, Finset.mem_Icc]
        exact ⟨by by_contra hlt; push Not at hlt; nlinarith [(by omega : q ≤ -(K : ℤ) - 2)],
          by by_contra hgt; push Not at hgt; nlinarith [(by omega : (K : ℤ) + 1 ≤ q)]⟩
      let i : ZMod Nx := (r.toNat : ZMod Nx)
      have hi_val : (i.val : ℤ) = r := by
        simp only [i, ZMod.val_natCast_of_lt (by omega : r.toNat < Nx)]; omega
      exact ⟨(i, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, hq_mem⟩),
        by dsimp only; rw [hi_val]; linarith⟩
  rw [hbij]
  have htsum : (∑' j : ℤ, cardinalBSpline dx m ((j : ℝ) * dx - x)) =
      ∑ j ∈ J, cardinalBSpline dx m ((j : ℝ) * dx - x) := by
    refine tsum_eq_sum fun j hj ↦ spline_zero_of_tail hdx m ?_
    simp only [J, Finset.mem_Ico, not_and_or, not_lt] at hj
    have hxB : |-x| ≤ B := by rw [abs_neg]; dsimp only [B]; linarith [period_pos Nx hdx]
    rcases hj with hlt | hge
    · have hj_real : (j : ℝ) ≤ (-(K : ℝ) - 1) * (Nx : ℝ) := by exact_mod_cast (not_le.mp hlt).le
      have hjd := mul_le_mul_of_nonneg_right hj_real hdx.le
      have hcut := hneg (-(K : ℤ) - 1) (by omega) m le_rfl (-x) hxB; push_cast at hcut
      rw [(by ring : -x + (-(K : ℝ) - 1) * ((Nx : ℝ) * dx) =
        ((-(K : ℝ) - 1) * (Nx : ℝ)) * dx - x)] at hcut; exact Or.inl (by linarith)
    · have hj_real : ((K : ℝ) + 1) * (Nx : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
      have hjd := mul_le_mul_of_nonneg_right hj_real hdx.le
      have hcut := hpos (K + 1) (by omega) m le_rfl (-x) hxB; push_cast at hcut
      rw [(by ring : -x + ((K : ℝ) + 1) * ((Nx : ℝ) * dx) =
        (((K : ℝ) + 1) * (Nx : ℝ)) * dx - x)] at hcut; exact Or.inr (by linarith)
  rw [← htsum, tsum_cardinalBSpline_int_shift hdx hm x]
/-- Nodal partition of unity on periodic cell centers: for every `0 < dx`, `[NeZero Nx]`,
$m \ge 1$, and $x \in \mathbb{R}$, $\sum_{i \in \mathbb{Z} / N_x \mathbb{Z}}
S^m_{\mathrm{per}}(x_{i+1/2} - x) = 1$. -/
theorem sum_periodicBSpline_cellCenterNode {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx) {m : ℕ}
    (hm : 1 ≤ m) (x : ℝ) :
    (∑ i : ZMod Nx, periodicBSpline dx Nx m (cellCenterNode dx i - x)) = 1 := by
  simp_rw [show ∀ i : ZMod Nx, cellCenterNode dx i - x = interfaceNode dx i - (x - dx / 2) from
    fun i ↦ by simp only [cellCenterNode_apply, interfaceNode_apply]; ring]
  exact sum_periodicBSpline_interfaceNode hdx hm (x - dx / 2)
/-- For `0 < dx` and `[NeZero Nx]`, the periodic B-spline shape function is bounded above by $1$. -/
theorem periodicBSpline_le_one {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx) (m : ℕ) (z : ℝ) :
    periodicBSpline dx Nx m z ≤ 1 := by
  cases m with
  | zero =>
    by_cases hex : ∃ k₀ : ℤ, |z + (k₀ : ℝ) * ((Nx : ℝ) * dx)| < dx / 2
    · obtain ⟨k₀, hk₀⟩ := hex; rw [periodicBSpline_apply, tsum_eq_single k₀]
      · exact cardinalBSpline_le_one hdx 0 _
      · intro k hk; rw [cardinalBSpline_zero_apply, ite_eq_right]; intro hlt
        have hNx1 : (1 : ℝ) ≤ (Nx : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Nx)
        have hk_diff : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
        have hL_ge : dx ≤ (Nx : ℝ) * dx := by simpa using mul_le_mul_of_nonneg_right hNx1 hdx.le
        have hdist : dx ≤ |((k : ℝ) - (k₀ : ℝ)) * ((Nx : ℝ) * dx)| := by
          rw [abs_mul, abs_of_pos (period_pos Nx hdx)]
          exact hL_ge.trans (by simpa using
            mul_le_mul_of_nonneg_right hk_diff (period_pos Nx hdx).le)
        have htri := abs_sub (z + (k : ℝ) * ((Nx : ℝ) * dx)) (z + (k₀ : ℝ) * ((Nx : ℝ) * dx))
        rw [(by ring : (z + (k : ℝ) * ((Nx : ℝ) * dx)) - (z + (k₀ : ℝ) * ((Nx : ℝ) * dx)) =
          ((k : ℝ) - (k₀ : ℝ)) * ((Nx : ℝ) * dx))] at htri; linarith
    · push Not at hex
      rw [periodicBSpline_apply, tsum_congr (g := fun _ ↦ (0 : ℝ)) fun k ↦ by
        rw [cardinalBSpline_zero_apply, ite_eq_right (not_lt.mpr (hex k))], tsum_zero]; norm_num
  | succ k =>
    have hsum := sum_periodicBSpline_interfaceNode (Nx := Nx) hdx (Nat.le_add_left 1 k) (-z)
    have hle := Finset.single_le_sum
      (f := fun i : ZMod Nx ↦ periodicBSpline dx Nx (k + 1) (interfaceNode dx i - -z))
      (fun i _ ↦ periodicBSpline_nonneg hdx Nx (k + 1) _) (Finset.mem_univ (0 : ZMod Nx))
    rw [hsum] at hle; simpa [interfaceNode_apply] using hle

private lemma sum_Icc_sub_telescope (f : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b + 1) :
    (∑ k ∈ Finset.Icc a b, (f (k + 1) - f k)) = f (b + 1) - f a := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b + 1 - a = n := ⟨(b + 1 - a).toNat, by omega⟩
  induction n generalizing b with
  | zero => rw [Finset.Icc_eq_empty_of_lt (by omega : b < a), Finset.sum_empty,
      (by omega : b + 1 = a), sub_self]
  | succ n ih =>
    have hins : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ih (b - 1) (by omega) (by omega), (by ring : b - 1 + 1 = b)]; ring
/-- Quasi-periodicity of `periodicBSplinePrim`: advancing by one full period $L = N_x \Delta x$
increases the primitive by exactly $1$. -/
theorem periodicBSplinePrim_add_period {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx) (m : ℕ)
    (z : ℝ) :
    periodicBSplinePrim dx Nx m (z + (Nx : ℝ) * dx) = periodicBSplinePrim dx Nx m z + 1 := by
  have hL : 0 < (Nx : ℝ) * dx := period_pos Nx hdx
  have h0B : |(0 : ℝ)| ≤ |z| + (Nx : ℝ) * dx := by rw [abs_zero]; positivity
  obtain ⟨K, hpos, hneg⟩ := exists_nat_periodic_cutoff Nx hdx m (|z| + (Nx : ℝ) * dx)
  have htail : ∀ w : ℝ, |w| ≤ |z| + (Nx : ℝ) * dx → ∀ k ∉ Finset.Icc (-(K : ℤ) - 1) (K + 1),
      cardinalBSplinePrim dx m (w + (k : ℝ) * ((Nx : ℝ) * dx)) -
        cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx)) = 0 := fun w hw k hk ↦ by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk; rcases hk with hlt | hgt
    · have h0 := hneg k (by omega) m le_rfl 0 h0B; rw [zero_add] at h0
      rw [cardinalBSplinePrim_eq_zero_of_le hdx m (hneg k (by omega) m le_rfl w hw),
        cardinalBSplinePrim_eq_zero_of_le hdx m h0, sub_self]
    · have h0 := hpos k (by omega) m le_rfl 0 h0B; rw [zero_add] at h0
      rw [cardinalBSplinePrim_eq_one_of_ge hdx m (hpos k (by omega) m le_rfl w hw),
        cardinalBSplinePrim_eq_one_of_ge hdx m h0, sub_self]
  let a : ℤ → ℝ := fun k ↦ cardinalBSplinePrim dx m (z + (k : ℝ) * ((Nx : ℝ) * dx)) -
    cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))
  let b : ℤ → ℝ := fun k ↦ cardinalBSplinePrim dx m (((k + 1 : ℤ) : ℝ) * ((Nx : ℝ) * dx)) -
    cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))
  have ha1_supp : ∀ k ∉ Finset.Icc (-(K : ℤ) - 2) K, a (k + 1) = 0 := fun k hk ↦
    htail z (by linarith) (k + 1) (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hb_supp : ∀ k ∉ Finset.Icc (-(K : ℤ) - 1) (K + 1), b k = 0 := fun k hk ↦ by
    have hb_eq : b k = cardinalBSplinePrim dx m ((Nx : ℝ) * dx + (k : ℝ) * ((Nx : ℝ) * dx)) -
        cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx)) := by
      dsimp only [b]; congr 2; push_cast; ring
    rw [hb_eq]; exact htail ((Nx : ℝ) * dx) (by rw [abs_of_pos hL]; linarith [abs_nonneg z]) k hk
  have hsplit : (fun k : ℤ ↦ cardinalBSplinePrim dx m
      (z + (Nx : ℝ) * dx + (k : ℝ) * ((Nx : ℝ) * dx)) -
      cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))) = fun k ↦ a (k + 1) + b k := by
    ext k; dsimp only [a, b]
    rw [(by push_cast; ring : z + (Nx : ℝ) * dx + (k : ℝ) * ((Nx : ℝ) * dx) =
      z + ((k + 1 : ℤ) : ℝ) * ((Nx : ℝ) * dx))]; ring
  rw [periodicBSplinePrim_apply, hsplit,
    (summable_of_ne_finset_zero ha1_supp).tsum_add (summable_of_ne_finset_zero hb_supp)]
  have ha_shift : (∑' k : ℤ, a (k + 1)) = periodicBSplinePrim dx Nx m z := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ a (k + 1)), periodicBSplinePrim_apply]
    exact tsum_congr fun k ↦ by simp only [Equiv.subRight_apply, sub_add_cancel, a]
  rw [ha_shift, tsum_eq_sum hb_supp]; dsimp only [b]
  rw [sum_Icc_sub_telescope (fun k : ℤ ↦ cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx)))
    (-(K : ℤ) - 1) (K + 1) (by omega)]
  have htop_ge := hpos ((K : ℤ) + 1 + 1) (by omega) m le_rfl 0 h0B; rw [zero_add] at htop_ge
  have hbot_le := hneg (-(K : ℤ) - 1) (by omega) m le_rfl 0 h0B; rw [zero_add] at hbot_le
  rw [cardinalBSplinePrim_eq_one_of_ge hdx m htop_ge,
    cardinalBSplinePrim_eq_zero_of_le hdx m hbot_le, sub_zero]
/-- Fundamental interval-integral identity on the periodic torus:
$\Psi^m(x_2) - \Psi^m(x_1) =
\frac{1}{\Delta x} \int_{x_1}^{x_2} S^m_{\mathrm{per}}(y)\,\mathrm{d}y$. -/
theorem periodicBSplinePrim_sub_eq_intervalIntegral {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx)
    (m : ℕ) (x1 x2 : ℝ) : periodicBSplinePrim dx Nx m x2 - periodicBSplinePrim dx Nx m x1 =
      (1 / dx) * ∫ y in x1..x2, periodicBSpline dx Nx m y := by
  let B : ℝ := max |x1| |x2|
  obtain ⟨S, hS, hP⟩ := exists_finset_periodic_eq_sum Nx hdx m B (by positivity)
  rw [hP m le_rfl x2 (le_max_right _ _), hP m le_rfl x1 (le_max_left _ _), ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ℤ,
      (cardinalBSplinePrim dx m (x2 + (k : ℝ) * ((Nx : ℝ) * dx)) -
          cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))) -
        (cardinalBSplinePrim dx m (x1 + (k : ℝ) * ((Nx : ℝ) * dx)) -
          cardinalBSplinePrim dx m ((k : ℝ) * ((Nx : ℝ) * dx))) =
      (1 / dx) * ∫ y in x1..x2, cardinalBSpline dx m (y + (k : ℝ) * ((Nx : ℝ) * dx)) := fun k ↦ by
    rw [sub_sub_sub_cancel_right, cardinalBSplinePrim_sub_eq_intervalIntegral hdx m,
      ← intervalIntegral.integral_comp_add_right]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦
    ((integrable_cardinalBSpline hdx m).comp_add_right _).intervalIntegrable]
  congr 1; refine intervalIntegral.integral_congr fun y hy ↦ (hS m le_rfl y ?_).symm
  rw [abs_le]; rcases le_total x1 x2 with hle | hle
  · rw [uIcc_of_le hle] at hy
    exact ⟨by linarith [hy.1, neg_abs_le x1, le_max_left |x1| |x2|],
      by linarith [hy.2, le_abs_self x2, le_max_right |x1| |x2|]⟩
  · rw [uIcc_of_ge hle] at hy
    exact ⟨by linarith [hy.1, neg_abs_le x2, le_max_right |x1| |x2|],
      by linarith [hy.2, le_abs_self x1, le_max_left |x1| |x2|]⟩
/-- For every $m \in \mathbb{N}$, `0 < dx`, and `[NeZero Nx]`, the quasi-periodic primitive
$\Psi^{m+1}$ has derivative $\frac{1}{\Delta x} S^{m+1}_{\mathrm{per}}(z)$ at every $z$. -/
theorem hasDerivAt_periodicBSplinePrim_succ {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx)
    (m : ℕ) (z : ℝ) : HasDerivAt (periodicBSplinePrim dx Nx (m + 1))
      ((1 / dx) * periodicBSpline dx Nx (m + 1) z) z := by
  let B : ℝ := |z| + 1
  obtain ⟨S, hS, hP⟩ := exists_finset_periodic_eq_sum Nx hdx (m + 1) B (by positivity)
  have hev : (fun w ↦ ∑ k ∈ S,
      (cardinalBSplinePrim dx (m + 1) (w + (k : ℝ) * ((Nx : ℝ) * dx)) -
        cardinalBSplinePrim dx (m + 1) ((k : ℝ) * ((Nx : ℝ) * dx)))) =ᶠ[𝓝 z]
      periodicBSplinePrim dx Nx (m + 1) := by
    filter_upwards [Ioo_mem_nhds (by linarith : z - 1 < z) (by linarith : z < z + 1)] with w hw
    exact (hP (m + 1) le_rfl w
      (abs_le.mpr ⟨by linarith [hw.1, neg_abs_le z], by linarith [hw.2, le_abs_self z]⟩)).symm
  have hderivF := HasDerivAt.fun_sum (u := S) fun k _ ↦
    ((hasDerivAt_cardinalBSplinePrim_succ hdx m
      (z + (k : ℝ) * ((Nx : ℝ) * dx))).comp_add_const z
      ((k : ℝ) * ((Nx : ℝ) * dx))).sub_const
      (cardinalBSplinePrim dx (m + 1) ((k : ℝ) * ((Nx : ℝ) * dx)))
  rw [← Finset.mul_sum, ← hS (m + 1) le_rfl z (by dsimp only [B]; linarith)] at hderivF
  exact hderivF.congr_of_eventuallyEq hev.symm
/-- Global $\frac{1}{\Delta x}$-Lipschitz bound for `periodicBSplinePrim` on the torus. -/
theorem abs_periodicBSplinePrim_sub_le {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx)
    (m : ℕ) (x1 x2 : ℝ) :
    |periodicBSplinePrim dx Nx m x2 - periodicBSplinePrim dx Nx m x1| ≤ (1 / dx) * |x2 - x1| := by
  rw [periodicBSplinePrim_sub_eq_intervalIntegral hdx m x1 x2, abs_mul,
    abs_of_pos (one_div_pos.mpr hdx)]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm : ∀ y ∈ uIoc x1 x2, ‖periodicBSpline dx Nx m y‖ ≤ (1 : ℝ) := fun y _ ↦ by
    rw [Real.norm_of_nonneg (periodicBSpline_nonneg hdx Nx m y)]
    exact periodicBSpline_le_one hdx m y
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm
private lemma periodicBSpline_eq_periodicBSplinePrim_sub {dx : ℝ} {Nx : ℕ} [NeZero Nx]
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (z : ℝ) : periodicBSpline dx Nx m z =
      periodicBSplinePrim dx Nx (m - 1) (z + dx / 2) -
        periodicBSplinePrim dx Nx (m - 1) (z - dx / 2) := by
  let B : ℝ := |z| + dx
  obtain ⟨S, hS, hP⟩ := exists_finset_periodic_eq_sum Nx hdx m B (by positivity)
  have hbp : |z + dx / 2| ≤ B := by
    have h := abs_add_le z (dx / 2); rw [abs_of_pos (half_pos hdx)] at h; dsimp only [B]; linarith
  have hbm : |z - dx / 2| ≤ B := by
    have h := abs_sub z (dx / 2); rw [abs_of_pos (half_pos hdx)] at h; dsimp only [B]; linarith
  rw [hS m le_rfl z (by dsimp only [B]; linarith),
    hP (m - 1) (Nat.sub_le _ _) (z + dx / 2) hbp,
    hP (m - 1) (Nat.sub_le _ _) (z - dx / 2) hbm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cardinalBSpline_eq_prim_sub hdx hm,
    (by ring : z + (k : ℝ) * ((Nx : ℝ) * dx) + dx / 2 = z + dx / 2 + (k : ℝ) * ((Nx : ℝ) * dx)),
    (by ring : z + (k : ℝ) * ((Nx : ℝ) * dx) - dx / 2 = z - dx / 2 + (k : ℝ) * ((Nx : ℝ) * dx))]
  ring
/-- Discrete Villasenor–Buneman continuity identity on the periodic torus `ZMod Nx`: the temporal
increment of $S^m_{\mathrm{per}}(x_i - x)$ equals the staggered cell-center double difference of
$\Psi^{m-1}$, cancelling the quasi-periodic winding jump at the wrap-around interface $i = 0$. -/
theorem periodicBSpline_sub_eq_periodicBSplinePrim_diff {dx : ℝ} {Nx : ℕ} [NeZero Nx]
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (i : ZMod Nx) (xPrev xNext : ℝ) :
    periodicBSpline dx Nx m (interfaceNode dx i - xNext) -
        periodicBSpline dx Nx m (interfaceNode dx i - xPrev) =
      (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xPrev) -
          periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xNext)) -
        (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev) -
          periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext)) := by
  rw [periodicBSpline_eq_periodicBSplinePrim_sub hdx hm,
    periodicBSpline_eq_periodicBSplinePrim_sub hdx hm]
  have hright : ∀ x : ℝ, interfaceNode dx i - x + dx / 2 = cellCenterNode dx i - x := fun x ↦ by
    linarith [cellCenterNode_sub_interfaceNode dx i]
  rw [hright xNext, hright xPrev]; have hpred := cellCenterNode_pred_sub_interfaceNode dx i
  by_cases hi : i = 0
  · rw [ite_eq_left hi] at hpred
    have hleft : ∀ x : ℝ, cellCenterNode dx (i - 1) - x =
        (interfaceNode dx i - x - dx / 2) + (Nx : ℝ) * dx := fun x ↦ by linarith
    rw [hleft xPrev, hleft xNext, periodicBSplinePrim_add_period hdx (m - 1),
      periodicBSplinePrim_add_period hdx (m - 1)]; ring
  · rw [ite_eq_right hi] at hpred
    have hleft : ∀ x : ℝ, cellCenterNode dx (i - 1) - x =
        interfaceNode dx i - x - dx / 2 := fun x ↦ by linarith
    rw [hleft xPrev, hleft xNext]; ring

end PeriodicBSpline
end Papers.arxiv_2610_16028
end
