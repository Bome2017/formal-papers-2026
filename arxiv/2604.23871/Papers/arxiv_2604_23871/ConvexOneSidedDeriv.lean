module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.Slope

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope

/-!
# Convexity via Difference Quotients and One-Sided Derivatives (`arXiv:2604.23871`, §1.2)

Formalization of Section 1.2 of Nikolaj M. Glazunov, *"On optimization on ravine functions.
Minkowski-Cohn moduli surface in Cohn parameterization"*, `arXiv:2604.23871`.

## Main declarations

- **Difference quotients**: `diffQuot`, `diffQuot_def`, `diffQuot_eq_slope`, `diffQuot_comm`,
  `secondDiffQuot`, `secondDiffQuot_def`, `secondDiffQuot_comm_left`, `secondDiffQuot_eq_symm`.
- **Second difference quotient criterion**: `convexOn_Ioo_iff_nonneg_secondDiffQuot`.
- **One-sided derivatives and secant bounds**: `rightDeriv`, `rightDeriv_def`, `leftDeriv`,
  `leftDeriv_def`, `hasDerivWithinAt_Ioi_iff_tendsto_diffQuot`,
  `hasDerivWithinAt_Iio_iff_tendsto_diffQuot`, `tendsto_diffQuot_rightDeriv`,
  `tendsto_diffQuot_leftDeriv`, `convexOn_diffQuot_le_rightDeriv_of_lt`,
  `convexOn_rightDeriv_le_diffQuot_of_lt`, `convexOn_leftDeriv_le_rightDeriv`.
- **Monotonicity characterization of convexity**:
  `convexOn_Ioo_of_continuousOn_of_monotoneOn_rightDeriv`,
  `convexOn_Ioo_of_continuousOn_of_monotoneOn_leftDeriv`,
  `convexOn_Ioo_iff_oneSidedDeriv_monotone`.
- **Sharpness and non-smooth witnesses**: `counterexample_rightDeriv_ge_diffQuot_Ioo`,
  `abs_leftDeriv_lt_rightDeriv_zero`.

## Source correspondence

All references are to Section 1.2 of
`Revine_Functions_Preprint1_v2.tex` (`arXiv:2604.23871`):
- `\label{simd}` (lines 140–145): `diffQuot`, `diffQuot_comm`.
- `\label{sim3d}` (lines 147–151): `secondDiffQuot`, `secondDiffQuot_comm_left`,
  `secondDiffQuot_eq_symm`.
- Lemma 1 (`\label{conf}`, lines 153–160): `convexOn_Ioo_iff_nonneg_secondDiffQuot`.
- `\label{rhsd}` (lines 162–167): `rightDeriv`, `leftDeriv`,
  `hasDerivWithinAt_Ioi_iff_tendsto_diffQuot`, `tendsto_diffQuot_rightDeriv`.
- Repaired secant inequality & `\label{irlhsd}` (lines 169–179):
  `convexOn_diffQuot_le_rightDeriv_of_lt`, `convexOn_rightDeriv_le_diffQuot_of_lt`,
  `convexOn_leftDeriv_le_rightDeriv`, `counterexample_rightDeriv_ge_diffQuot_Ioo`.
- Theorem (lines 181–183): `convexOn_Ioo_iff_oneSidedDeriv_monotone`.

## Formalization Notes

In `arXiv:2604.23871` (lines 169–173), the displayed inequality
`f'(x_0 + 0) ≥ φ₂(f)(x_2, x_0)` omits the ordering restriction `x_2 < x_0` (for `x_2 > x_0`,
convexity gives the reverse inequality `f'(x_0 + 0) ≤ φ₂(f)(x_2, x_0)`, which is strict for
`f(x) = x^2` on `(-1, 1)` at `x_0 = 0`, `x_2 = 1/2`). Both sharp directional inequalities and the
compiling counterexample are formalized here.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_23871

/-! ### First and Second Difference Quotients -/

/-- The first difference quotient $\varphi_2(f)(x_1, x_2) = (f(x_1) - f(x_2)) / (x_1 - x_2)$. -/
def diffQuot (f : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (f x₁ - f x₂) / (x₁ - x₂)

/-- Definitional unfolding of `diffQuot`. -/
lemma diffQuot_def (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    diffQuot f x₁ x₂ = (f x₁ - f x₂) / (x₁ - x₂) := rfl

/-- Identification of `diffQuot` with Mathlib's `slope`. -/
@[simp, grind =]
lemma diffQuot_eq_slope (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    diffQuot f x₁ x₂ = slope f x₂ x₁ := by
  rw [diffQuot_def, slope_def_field]

/-- Symmetry of the first difference quotient: $\varphi_2(f)(x_1, x_2) = \varphi_2(f)(x_2, x_1)$. -/
lemma diffQuot_comm (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    diffQuot f x₁ x₂ = diffQuot f x₂ x₁ := by
  rw [diffQuot_def, diffQuot_def, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- The second difference quotient
$\varphi_3(f)(x_1, x_2, x_3) = (\varphi_2(f)(x_1, x_3) - \varphi_2(f)(x_2, x_3)) / (x_1 - x_2)$. -/
def secondDiffQuot (f : ℝ → ℝ) (x₁ x₂ x₃ : ℝ) : ℝ :=
  (diffQuot f x₁ x₃ - diffQuot f x₂ x₃) / (x₁ - x₂)

/-- Definitional unfolding of `secondDiffQuot`. -/
lemma secondDiffQuot_def (f : ℝ → ℝ) (x₁ x₂ x₃ : ℝ) :
    secondDiffQuot f x₁ x₂ x₃ = (diffQuot f x₁ x₃ - diffQuot f x₂ x₃) / (x₁ - x₂) := rfl

/-- Symmetry of `secondDiffQuot` in its first two arguments. -/
lemma secondDiffQuot_comm_left (f : ℝ → ℝ) (x₁ x₂ x₃ : ℝ) :
    secondDiffQuot f x₁ x₂ x₃ = secondDiffQuot f x₂ x₁ x₃ := by
  rw [secondDiffQuot_def, secondDiffQuot_def, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Explicit symmetric representation of `secondDiffQuot` for pairwise distinct nodes. -/
lemma secondDiffQuot_eq_symm (f : ℝ → ℝ) {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) :
    secondDiffQuot f x₁ x₂ x₃ =
      f x₁ / ((x₁ - x₂) * (x₁ - x₃)) +
        f x₂ / ((x₂ - x₁) * (x₂ - x₃)) +
        f x₃ / ((x₃ - x₁) * (x₃ - x₂)) := by
  simp only [secondDiffQuot_def, diffQuot_def]
  have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  have h13 : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr h₁₃
  have h23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr h₂₃
  have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h31 : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  have h32 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  field_simp [h12, h13, h23, h21, h31, h32]
  ring

/-- A real function $f$ is convex on an open interval $(a, b)$ if and only if its second
difference quotient $\varphi_3(f)(x_1, x_2, x_3)$ is nonnegative for every triple of pairwise
distinct points $x_1, x_2, x_3 \in (a, b)$. -/
theorem convexOn_Ioo_iff_nonneg_secondDiffQuot {a b : ℝ} {f : ℝ → ℝ} :
    ConvexOn ℝ (Set.Ioo a b) f ↔
      ∀ x₁ ∈ Set.Ioo a b, ∀ x₂ ∈ Set.Ioo a b, ∀ x₃ ∈ Set.Ioo a b,
        x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → 0 ≤ secondDiffQuot f x₁ x₂ x₃ := by
  constructor
  · intro hconv x₁ hx₁ x₂ hx₂ x₃ hx₃ h₁₂ h₁₃ h₂₃
    rw [secondDiffQuot_def, diffQuot_eq_slope, diffQuot_eq_slope]
    rcases lt_or_gt_of_ne h₁₂ with hlt | hlt
    · have hslope := hconv.slope_mono hx₃ ⟨hx₁, h₁₃⟩ ⟨hx₂, h₂₃⟩ hlt.le
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hslope) (sub_nonpos.mpr hlt.le)
    · have hslope := hconv.slope_mono hx₃ ⟨hx₂, h₂₃⟩ ⟨hx₁, h₁₃⟩ hlt.le
      exact div_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hlt.le)
  · intro hnonneg
    refine convexOn_of_slope_mono_adjacent (convex_Ioo a b) fun {x y z} hx hz hxy hyz ↦ ?_
    have hy : y ∈ Set.Ioo a b := (convex_Ioo a b).ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
    have hxz : x < z := hxy.trans hyz
    have h3 := hnonneg x hx z hz y hy hxz.ne hxy.ne hyz.ne'
    rw [secondDiffQuot_def, diffQuot_def, diffQuot_def] at h3
    have hneg : x - z < 0 := sub_neg.mpr hxz
    have hnum : (f x - f y) / (x - y) - (f z - f y) / (z - y) ≤ 0 := by
      by_contra! hpos
      exact (div_neg_of_pos_of_neg hpos hneg).not_ge h3
    rw [sub_nonpos] at hnum
    calc (f y - f x) / (y - x)
        = (f x - f y) / (x - y) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ (f z - f y) / (z - y) := hnum

/-! ### One-Sided Derivatives and Secant Bounds -/

/-- The right-hand derivative $f'(x_0 + 0)$ of $f : \mathbb{R} \to \mathbb{R}$ at $x_0$. -/
def rightDeriv (f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  derivWithin f (Set.Ioi x₀) x₀

/-- Definitional unfolding of `rightDeriv`. -/
lemma rightDeriv_def (f : ℝ → ℝ) (x₀ : ℝ) :
    rightDeriv f x₀ = derivWithin f (Set.Ioi x₀) x₀ := rfl

/-- The left-hand derivative $f'(x_0 - 0)$ of $f : \mathbb{R} \to \mathbb{R}$ at $x_0$. -/
def leftDeriv (f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  derivWithin f (Set.Iio x₀) x₀

/-- Definitional unfolding of `leftDeriv`. -/
lemma leftDeriv_def (f : ℝ → ℝ) (x₀ : ℝ) :
    leftDeriv f x₀ = derivWithin f (Set.Iio x₀) x₀ := rfl

/-- Right-hand differentiability at $x_0$ with value $L$ is equivalent to convergence of the first
difference quotient $\varphi_2(f)(x_1, x_0)$ as $x_1 \to x_0^+$. -/
theorem hasDerivWithinAt_Ioi_iff_tendsto_diffQuot {f : ℝ → ℝ} {L x₀ : ℝ} :
    HasDerivWithinAt f L (Set.Ioi x₀) x₀ ↔
      Tendsto (fun x₁ ↦ diffQuot f x₁ x₀) (𝓝[>] x₀) (𝓝 L) := by
  simp only [diffQuot_eq_slope]
  simpa using hasDerivWithinAt_iff_tendsto_slope' (f := f) (f' := L) (s := Set.Ioi x₀)
    (x := x₀) self_notMem_Ioi

/-- Left-hand differentiability at $x_0$ with value $L$ is equivalent to convergence of the first
difference quotient $\varphi_2(f)(x_1, x_0)$ as $x_1 \to x_0^-$. -/
theorem hasDerivWithinAt_Iio_iff_tendsto_diffQuot {f : ℝ → ℝ} {L x₀ : ℝ} :
    HasDerivWithinAt f L (Set.Iio x₀) x₀ ↔
      Tendsto (fun x₁ ↦ diffQuot f x₁ x₀) (𝓝[<] x₀) (𝓝 L) := by
  simp only [diffQuot_eq_slope]
  simpa using hasDerivWithinAt_iff_tendsto_slope' (f := f) (f' := L) (s := Set.Iio x₀)
    (x := x₀) self_notMem_Iio

/-- If $f$ is right-differentiable at $x_0$, then $\varphi_2(f)(x_1, x_0) \to f'(x_0 + 0)$ as
$x_1 \to x_0^+$. -/
theorem tendsto_diffQuot_rightDeriv {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Ioi x₀) x₀) :
    Tendsto (fun x₁ ↦ diffQuot f x₁ x₀) (𝓝[>] x₀) (𝓝 (rightDeriv f x₀)) :=
  hasDerivWithinAt_Ioi_iff_tendsto_diffQuot.mp hf.hasDerivWithinAt

/-- If $f$ is left-differentiable at $x_0$, then $\varphi_2(f)(x_1, x_0) \to f'(x_0 - 0)$ as
$x_1 \to x_0^-$. -/
theorem tendsto_diffQuot_leftDeriv {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Iio x₀) x₀) :
    Tendsto (fun x₁ ↦ diffQuot f x₁ x₀) (𝓝[<] x₀) (𝓝 (leftDeriv f x₀)) :=
  hasDerivWithinAt_Iio_iff_tendsto_diffQuot.mp hf.hasDerivWithinAt

/-- For a convex function on $(a, b)$, any secant slope to the left ($x_2 < x_0$) is bounded above
by the right-hand derivative $f'(x_0 + 0)$. -/
theorem convexOn_diffQuot_le_rightDeriv_of_lt {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) {x₀ x₂ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hx₂ : x₂ ∈ Set.Ioo a b) (hlt : x₂ < x₀) :
    diffQuot f x₂ x₀ ≤ rightDeriv f x₀ := by
  rw [diffQuot_eq_slope, slope_comm, rightDeriv_def]
  have hx₀_int : x₀ ∈ interior (Set.Ioo a b) := by rwa [interior_Ioo]
  exact (hf.slope_le_leftDeriv_of_mem_interior hx₂ hx₀_int hlt).trans
    (hf.leftDeriv_le_rightDeriv_of_mem_interior hx₀_int)

/-- For a convex function on $(a, b)$, any secant slope to the right ($x_0 < x_2$) bounds the
right-hand derivative $f'(x_0 + 0)$ from above. -/
theorem convexOn_rightDeriv_le_diffQuot_of_lt {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) {x₀ x₂ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hx₂ : x₂ ∈ Set.Ioo a b) (hlt : x₀ < x₂) :
    rightDeriv f x₀ ≤ diffQuot f x₂ x₀ := by
  rw [diffQuot_eq_slope, rightDeriv_def]
  have hx₀_int : x₀ ∈ interior (Set.Ioo a b) := by rwa [interior_Ioo]
  exact hf.rightDeriv_le_slope_of_mem_interior hx₀_int hx₂ hlt

/-- For a convex function on $(a, b)$, $f'(x_0 - 0) \le f'(x_0 + 0)$ at every $x_0 \in (a, b)$. -/
theorem convexOn_leftDeriv_le_rightDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    leftDeriv f x₀ ≤ rightDeriv f x₀ := by
  rw [leftDeriv_def, rightDeriv_def]
  exact hf.leftDeriv_le_rightDeriv_of_mem_interior (by rwa [interior_Ioo])

/-- Counterexample showing that for a convex function on $(a, b)$, the inequality
$f'(x_0 + 0) \ge \varphi_2(f)(x_2, x_0)$ fails without the restriction $x_2 < x_0$: for
$f(x) = x^2$ on $(-1, 1)$ at $x_0 = 0$, $x_1 = 1/4$, $x_2 = 1/2$, we have
$f'(0 + 0) = 0 < 1/2 = \varphi_2(f)(1/2, 0)$. -/
theorem counterexample_rightDeriv_ge_diffQuot_Ioo :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) f ∧
      (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ (1 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
        (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      rightDeriv f 0 = 0 ∧ diffQuot f (1 / 2) 0 = 1 / 2 ∧
        ¬ (diffQuot f (1 / 2) 0 ≤ rightDeriv f 0) := by
  intro f
  have hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) f :=
    (Even.convexOn_pow (by decide : Even 2)).subset (Set.subset_univ _)
      (convex_Ioo (-1 : ℝ) 1)
  have hderiv : rightDeriv f 0 = 0 := by
    rw [rightDeriv_def]
    have hd : HasDerivWithinAt f (2 * (0 : ℝ)) (Set.Ioi 0) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
    simpa using hd.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hdq : diffQuot f (1 / 2) 0 = 1 / 2 := by
    simp only [diffQuot_def, f]
    norm_num
  refine ⟨hconv, by norm_num, by norm_num, by norm_num, hderiv, hdq, ?_⟩
  linarith [hderiv, hdq]

/-! ### Convexity Equivalence with Monotone One-Sided Derivatives -/

/-- If a continuous function on $(a, b)$ is right-differentiable with monotone nondecreasing right
derivative on $(a, b)$, then it is convex on $(a, b)$. -/
theorem convexOn_Ioo_of_continuousOn_of_monotoneOn_rightDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableWithinAt ℝ f (Set.Ioi x) x)
    (hmono : MonotoneOn (rightDeriv f) (Set.Ioo a b)) :
    ConvexOn ℝ (Set.Ioo a b) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Ioo a b) fun {u v w} hu hw huv hvw ↦ ?_
  have hv : v ∈ Set.Ioo a b := (convex_Ioo a b).ordConnected.out hu hw ⟨huv.le, hvw.le⟩
  have hsub_uv : Set.Icc u v ⊆ Set.Ioo a b := (convex_Ioo a b).ordConnected.out hu hv
  have hsub_vw : Set.Icc v w ⊆ Set.Ioo a b := (convex_Ioo a b).ordConnected.out hv hw
  let M : ℝ := rightDeriv f v
  have hbound_uv : f v - f u ≤ M * (v - u) := by
    let B : ℝ → ℝ := fun s ↦ f u + M * (s - u)
    have hB_cont : ContinuousOn B (Set.Icc u v) := by fun_prop
    have hB_deriv : ∀ t ∈ Set.Ico u v, HasDerivWithinAt B M (Set.Ici t) t := fun t _ ↦ by
      have hd : HasDerivAt B (M * 1) t :=
        (((hasDerivAt_id t).sub_const u).const_mul M).const_add (f u)
      simpa only [mul_one] using hd.hasDerivWithinAt (s := Set.Ici t)
    have hle := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := rightDeriv f)
      (B := B) (B' := fun _ ↦ M) (hcont.mono hsub_uv)
      (fun t ht ↦ hasDerivWithinAt_Ioi_iff_Ici.mp
        (hdiff t (hsub_uv (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (by simp [B]) hB_cont hB_deriv
      (fun t ht ↦ hmono (hsub_uv (Ico_subset_Icc_self ht)) hv ht.2.le)
      (right_mem_Icc.mpr huv.le)
    dsimp [B] at hle
    linarith
  have hbound_vw : M * (w - v) ≤ f w - f v := by
    let B : ℝ → ℝ := fun s ↦ -f v + (-M) * (s - v)
    have hB_cont : ContinuousOn B (Set.Icc v w) := by fun_prop
    have hB_deriv : ∀ t ∈ Set.Ico v w, HasDerivWithinAt B (-M) (Set.Ici t) t := fun t _ ↦ by
      have hd : HasDerivAt B (-M * 1) t :=
        (((hasDerivAt_id t).sub_const v).const_mul (-M)).const_add (-f v)
      simpa only [mul_one] using hd.hasDerivWithinAt (s := Set.Ici t)
    have hle := image_le_of_deriv_right_le_deriv_boundary (f := -f)
      (f' := fun t ↦ -rightDeriv f t) (B := B) (B' := fun _ ↦ -M) (hcont.neg.mono hsub_vw)
      (fun t ht ↦ (hasDerivWithinAt_Ioi_iff_Ici.mp
        (hdiff t (hsub_vw (Ico_subset_Icc_self ht))).hasDerivWithinAt).neg)
      (by simp [B]) hB_cont hB_deriv
      (fun t ht ↦ neg_le_neg (hmono hv (hsub_vw (Ico_subset_Icc_self ht)) ht.1))
      (right_mem_Icc.mpr hvw.le)
    simp only [Pi.neg_apply, B] at hle
    linarith
  have huv_pos : 0 < v - u := sub_pos.mpr huv
  have hvw_pos : 0 < w - v := sub_pos.mpr hvw
  exact ((div_le_iff₀ huv_pos).mpr hbound_uv).trans ((le_div_iff₀ hvw_pos).mpr hbound_vw)

/-- If a continuous function on $(a, b)$ is left-differentiable with monotone nondecreasing left
derivative on $(a, b)$, then it is convex on $(a, b)$. -/
theorem convexOn_Ioo_of_continuousOn_of_monotoneOn_leftDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableWithinAt ℝ f (Set.Iio x) x)
    (hmono : MonotoneOn (leftDeriv f) (Set.Ioo a b)) :
    ConvexOn ℝ (Set.Ioo a b) f := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hmem_neg {t : ℝ} (ht : t ∈ Set.Ioo (-b) (-a)) : -t ∈ Set.Ioo a b := by
    rcases ht with ⟨ht1, ht2⟩
    exact ⟨by linarith, by linarith⟩
  have hg_cont : ContinuousOn g (Set.Ioo (-b) (-a)) :=
    hcont.comp continuous_neg.continuousOn fun t ht ↦ hmem_neg ht
  have hg_diff_eq : ∀ t ∈ Set.Ioo (-b) (-a),
      HasDerivWithinAt g (-leftDeriv f (-t)) (Set.Ioi t) t := by
    intro t ht
    have hf_d : HasDerivWithinAt f (leftDeriv f (-t)) (Set.Iio (-t)) (-t) :=
      (hdiff (-t) (hmem_neg ht)).hasDerivWithinAt
    have hcomp := hf_d.comp t (hasDerivAt_neg t).hasDerivWithinAt (s := Set.Ioi t)
      (fun y hy ↦ by simpa [Set.mem_Iio, Set.mem_Ioi] using neg_lt_neg hy)
    simpa [g, Function.comp_def, mul_neg_one] using hcomp
  have hg_diff : ∀ t ∈ Set.Ioo (-b) (-a), DifferentiableWithinAt ℝ g (Set.Ioi t) t :=
    fun t ht ↦ (hg_diff_eq t ht).differentiableWithinAt
  have hg_right_eq : ∀ t ∈ Set.Ioo (-b) (-a), rightDeriv g t = -leftDeriv f (-t) := by
    intro t ht
    rw [rightDeriv_def]
    exact (hg_diff_eq t ht).derivWithin (uniqueDiffWithinAt_Ioi t)
  have hg_mono : MonotoneOn (rightDeriv g) (Set.Ioo (-b) (-a)) := by
    intro s hs t ht hst
    rw [hg_right_eq s hs, hg_right_eq t ht]
    exact neg_le_neg (hmono (hmem_neg ht) (hmem_neg hs) (neg_le_neg hst))
  have hg_conv : ConvexOn ℝ (Set.Ioo (-b) (-a)) g :=
    convexOn_Ioo_of_continuousOn_of_monotoneOn_rightDeriv hg_cont hg_diff hg_mono
  refine ⟨convex_Ioo a b, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  have hnegx : -x ∈ Set.Ioo (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hnegy : -y ∈ Set.Ioo (-b) (-a) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hpt := hg_conv.2 hnegx hnegy hc hd hcd
  simpa [g, smul_eq_mul, neg_add, mul_neg, add_comm] using hpt

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is convex on $(a, b)$ if and only if both
one-sided derivatives exist finitely at every point of $(a, b)$ and are monotonically
nondecreasing on $(a, b)$. -/
theorem convexOn_Ioo_iff_oneSidedDeriv_monotone {a b : ℝ} {f : ℝ → ℝ} :
    ConvexOn ℝ (Set.Ioo a b) f ↔
      (∀ x ∈ Set.Ioo a b,
        DifferentiableWithinAt ℝ f (Set.Ioi x) x ∧
          DifferentiableWithinAt ℝ f (Set.Iio x) x) ∧
        MonotoneOn (rightDeriv f) (Set.Ioo a b) ∧
        MonotoneOn (leftDeriv f) (Set.Ioo a b) := by
  constructor
  · intro hconv
    have hint : ∀ x ∈ Set.Ioo a b, x ∈ interior (Set.Ioo a b) := by
      intro x hx; rwa [interior_Ioo]
    refine ⟨fun x hx ↦ ⟨hconv.differentiableWithinAt_Ioi_of_mem_interior (hint x hx),
        hconv.differentiableWithinAt_Iio_of_mem_interior (hint x hx)⟩,
      ?_, ?_⟩
    · rw [show rightDeriv f = fun x ↦ derivWithin f (Set.Ioi x) x from funext fun _ ↦ rfl]
      simpa only [interior_Ioo] using hconv.monotoneOn_rightDeriv
    · rw [show leftDeriv f = fun x ↦ derivWithin f (Set.Iio x) x from funext fun _ ↦ rfl]
      simpa only [interior_Ioo] using hconv.monotoneOn_leftDeriv
  · rintro ⟨hdiff, hmono_right, _⟩
    have hcont : ContinuousOn f (Set.Ioo a b) := by
      intro x hx
      have hcr : ContinuousWithinAt f (Set.Ici x) x :=
        continuousWithinAt_Ioi_iff_Ici.mp (hdiff x hx).1.continuousWithinAt
      have hcl : ContinuousWithinAt f (Set.Iic x) x :=
        continuousWithinAt_Iio_iff_Iic.mp (hdiff x hx).2.continuousWithinAt
      have hca : ContinuousAt f x := by
        rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
        exact hcl.union hcr
      exact hca.continuousWithinAt
    exact convexOn_Ioo_of_continuousOn_of_monotoneOn_rightDeriv hcont
      (fun x hx ↦ (hdiff x hx).1) hmono_right

/-- Concrete non-smooth witness: $x \mapsto |x|$ is convex on $(-1, 1)$ with one-sided
derivatives at $0$ given by $f'(0 - 0) = -1 < 1 = f'(0 + 0)$. -/
theorem abs_leftDeriv_lt_rightDeriv_zero :
    ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) abs ∧
      leftDeriv abs 0 = -1 ∧ rightDeriv abs 0 = 1 ∧
      leftDeriv abs 0 < rightDeriv abs 0 := by
  have hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) abs := by
    refine ⟨convex_Ioo (-1 : ℝ) 1, fun x _ y _ a b ha hb _ ↦ ?_⟩
    calc |a • x + b • y|
        = |a * x + b * y| := by simp [smul_eq_mul]
      _ ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a • |x| + b • |y| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
  have hleft : leftDeriv abs 0 = -1 := by
    rw [leftDeriv_def]
    have hd : HasDerivWithinAt (fun x : ℝ ↦ -x) (-1 : ℝ) (Set.Iio 0) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    have hd_abs : HasDerivWithinAt abs (-1 : ℝ) (Set.Iio 0) 0 :=
      hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy ↦ by
        simp [abs_of_neg (Set.mem_Iio.mp hy)]) (by simp)
    exact hd_abs.derivWithin (uniqueDiffWithinAt_Iio 0)
  have hright : rightDeriv abs 0 = 1 := by
    rw [rightDeriv_def]
    have hd : HasDerivWithinAt (fun x : ℝ ↦ x) (1 : ℝ) (Set.Ioi 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    have hd_abs : HasDerivWithinAt abs (1 : ℝ) (Set.Ioi 0) 0 :=
      hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy ↦ by
        simp [abs_of_pos (Set.mem_Ioi.mp hy)]) (by simp)
    exact hd_abs.derivWithin (uniqueDiffWithinAt_Ioi 0)
  exact ⟨hconv, hleft, hright, by linarith⟩

end Papers.arxiv_2604_23871
