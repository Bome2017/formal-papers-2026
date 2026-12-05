module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, G. Simeonov, Ts.
   Tsachev, "Fast algorithms for interpolation with clamped $L$-splines of order four",
   arXiv:2605.20283, https://arxiv.org/abs/2605.20283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Differential Operators, L-Spline Predicates, and Elliptic Dirichlet Uniqueness

Foundational definitions and analytic uniqueness theory for the fourth-order hyperbolic
differential operator $L_\xi^2 = (d^2/dt^2 - \xi^2)^2$ from Section 1 of
Kounchev--Render--Simeonov--Tsachev (arXiv:2605.20283):

1. **Differential operators $L_\xi$ and $L_\xi^2$**: `diffOpL`, `diffOpLWithin`, `diffOpL2`,
   linearity, congruence, shift equivariance, and local/domain agreement lemmas.
2. **Spline predicates**: `IsLSpline`, `IsInterpolatingLSpline`, `IsNaturalLSpline`, and
   `IsClampedLSpline`, with `_def`/`_iff` characterizations and dot-accessor lemmas.
3. **ODE Dirichlet uniqueness (`eq_zero_of_diffOpL_eq_zero`)**: maximum principle and mean-value
   uniqueness for $L_\xi v = 0$ with homogeneous endpoint values on `[a, b]` for all $\xi \ge 0$.

## Main declarations

* `diffOpL`, `diffOpLWithin`, `diffOpL2`
* `IsLSpline`, `IsInterpolatingLSpline`, `IsNaturalLSpline`, `IsClampedLSpline`
* `eq_zero_of_diffOpL_eq_zero`

## Source correspondence

* `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`, Section 1:
  operators $L_\xi$ and $L_\xi^2$, $L_\xi^2$-splines, interpolating splines, natural boundary
  conditions $L_\xi g(t_1) = L_\xi g(t_n) = 0$, and clamped boundary conditions
  $g'(t_1) = d_1$, $g'(t_n) = d_2$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2605_20283

/-! ### 1. Differential Operators $L_\xi$ and $L_\xi^2$ -/

section DiffOp

/-- Second-order hyperbolic differential operator `L_ξ f = f'' - ξ² f`. -/
noncomputable def diffOpL (xi : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := iteratedDeriv 2 f t - xi ^ 2 * f t

/-- Definitional unfolding of `diffOpL`. -/
theorem diffOpL_def (xi : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL xi f t = iteratedDeriv 2 f t - xi ^ 2 * f t := by rfl

/-- Domain-restricted second-order differential operator `L_ξ` within a set `s`. -/
noncomputable def diffOpLWithin (xi : ℝ) (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin 2 f s t - xi ^ 2 * f t

/-- Definitional unfolding of `diffOpLWithin`. -/
theorem diffOpLWithin_def (xi : ℝ) (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpLWithin xi s f t = iteratedDerivWithin 2 f s t - xi ^ 2 * f t := by rfl

/-- Fourth-order differential operator `L_ξ² = L_ξ ∘ L_ξ`. -/
noncomputable def diffOpL2 (xi : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := diffOpL xi (diffOpL xi f) t

/-- Definitional unfolding of `diffOpL2`. -/
theorem diffOpL2_def (xi : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL2 xi f t = diffOpL xi (diffOpL xi f) t := by rfl

/-- Additivity of `diffOpL` at a `C²` point. -/
theorem diffOpL_add {xi t : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    diffOpL xi (f + g) t = diffOpL xi f t + diffOpL xi g t := by
  simp only [diffOpL, Pi.add_apply, iteratedDeriv_add hf hg]; ring

/-- Subtraction identity for `diffOpL` at a `C²` point. -/
theorem diffOpL_sub {xi t : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    diffOpL xi (f - g) t = diffOpL xi f t - diffOpL xi g t := by
  simp only [diffOpL, Pi.sub_apply, iteratedDeriv_sub hf hg]; ring

/-- Scalar homogeneity of `diffOpL`. -/
@[simp] theorem diffOpL_smul (xi c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL xi (c • f) t = c * diffOpL xi f t := by
  simp only [diffOpL, Pi.smul_apply, smul_eq_mul, iteratedDeriv_const_smul_field]; ring

/-- Constant-multiplication homogeneity of `diffOpL`. -/
@[simp] theorem diffOpL_const_mul (xi c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL xi (fun s ↦ c * f s) t = c * diffOpL xi f t := diffOpL_smul xi c f t

/-- Negation identity for `diffOpL`. -/
@[simp] theorem diffOpL_neg (xi : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL xi (-f) t = -diffOpL xi f t := by
  simp only [diffOpL, Pi.neg_apply, iteratedDeriv_neg]; ring

/-- Congruence of `diffOpL` for locally coinciding functions. -/
theorem diffOpL_congr_of_nhds {xi t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝 t] g) :
    diffOpL xi f t = diffOpL xi g t := by
  simp only [diffOpL, hfg.iteratedDeriv_eq 2, hfg.eq_of_nhds]

/-- Translation equivariance of `diffOpL`. -/
theorem diffOpL_comp_sub_const (xi c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    diffOpL xi (fun u ↦ f (u - c)) s = diffOpL xi f (s - c) := by
  simp only [diffOpL_def, iteratedDeriv_comp_sub_const]

/-- Linearity of `diffOpL` on two `C^∞` functions. -/
theorem diffOpL_lin2 (xi c1 c2 : ℝ) {f1 f2 : ℝ → ℝ} (hf1 : ContDiff ℝ ∞ f1)
    (hf2 : ContDiff ℝ ∞ f2) (s : ℝ) :
    diffOpL xi (fun u ↦ c1 * f1 u + c2 * f2 u) s =
      c1 * diffOpL xi f1 s + c2 * diffOpL xi f2 s := by
  change diffOpL xi ((fun u ↦ c1 * f1 u) + (fun u ↦ c2 * f2 u)) s = _
  rw [diffOpL_add (contDiffAt_const.mul (hf1.contDiffAt.of_le (by decide)))
    (contDiffAt_const.mul (hf2.contDiffAt.of_le (by decide))), diffOpL_const_mul, diffOpL_const_mul]

/-- Congruence of `diffOpLWithin` for functions coinciding on `s`. -/
theorem diffOpLWithin_congr {xi t : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g s) (ht : t ∈ s) : diffOpLWithin xi s f t = diffOpLWithin xi s g t := by
  simp only [diffOpLWithin, iteratedDerivWithin_congr hfg ht, hfg ht]

/-- Additivity of `diffOpLWithin` at a point of a `UniqueDiffOn` set. -/
theorem diffOpLWithin_add {xi t : ℝ} {s : Set ℝ} {f g : ℝ → ℝ} (ht : t ∈ s)
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffWithinAt ℝ 2 f s t) (hg : ContDiffWithinAt ℝ 2 g s t) :
    diffOpLWithin xi s (f + g) t = diffOpLWithin xi s f t + diffOpLWithin xi s g t := by
  simp only [diffOpLWithin, Pi.add_apply, iteratedDerivWithin_add ht hs hf hg]; ring

/-- Subtraction identity for `diffOpLWithin` at a point of a `UniqueDiffOn` set. -/
theorem diffOpLWithin_sub {xi t : ℝ} {s : Set ℝ} {f g : ℝ → ℝ} (ht : t ∈ s)
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffWithinAt ℝ 2 f s t) (hg : ContDiffWithinAt ℝ 2 g s t) :
    diffOpLWithin xi s (f - g) t = diffOpLWithin xi s f t - diffOpLWithin xi s g t := by
  simp only [diffOpLWithin, Pi.sub_apply, iteratedDerivWithin_sub ht hs hf hg]; ring

/-- Scalar homogeneity of `diffOpLWithin`. -/
@[simp] theorem diffOpLWithin_smul (xi c : ℝ) (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpLWithin xi s (c • f) t = c * diffOpLWithin xi s f t := by
  simp only [diffOpLWithin, Pi.smul_apply, smul_eq_mul, iteratedDerivWithin_const_smul_field]; ring

/-- Constant-multiplication homogeneity of `diffOpLWithin`. -/
@[simp] theorem diffOpLWithin_const_mul (xi c : ℝ) (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpLWithin xi s (fun u ↦ c * f u) t = c * diffOpLWithin xi s f t :=
  diffOpLWithin_smul xi c s f t

/-- Negation identity for `diffOpLWithin`. -/
@[simp] theorem diffOpLWithin_neg (xi : ℝ) (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpLWithin xi s (-f) t = -diffOpLWithin xi s f t := by
  simp only [diffOpLWithin, Pi.neg_apply, iteratedDerivWithin_neg]; ring

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]

/-- Local `C²` regularity of `diffOpL xi f` at a `C⁴` point of `f`. -/
theorem contDiffAt_diffOpL {xi t : ℝ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f t) :
    ContDiffAt ℝ 2 (diffOpL xi f) t := by
  change ContDiffAt ℝ 2 (fun s ↦ iteratedDeriv 2 f s - xi ^ 2 * f s) t
  rw [iteratedDeriv_two_eq_deriv_deriv]
  exact ((hf.derivWithin (m := 3) (by decide)).derivWithin (m := 2) (by decide)).sub
    (contDiffAt_const.mul (hf.of_le (by decide)))

/-- Global `C^∞` regularity of `diffOpL xi f` when `f` is `C^∞`. -/
theorem contDiff_diffOpL {xi : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diffOpL xi f) := by
  change ContDiff ℝ ∞ (fun t ↦ iteratedDeriv 2 f t - xi ^ 2 * f t)
  rw [iteratedDeriv_two_eq_deriv_deriv]
  exact ((hf.deriv' (n := ∞)).deriv' (n := ∞)).sub (contDiff_const.mul hf)

/-- Congruence of `diffOpL2` for locally coinciding functions. -/
theorem diffOpL2_congr_of_nhds {xi t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝 t] g) :
    diffOpL2 xi f t = diffOpL2 xi g t :=
  diffOpL_congr_of_nhds <| hfg.eventuallyEq_nhds.mono fun _ hu ↦ diffOpL_congr_of_nhds hu

/-- Additivity of `diffOpL2` at a `C⁴` point. -/
theorem diffOpL2_add {xi t : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f t) (hg : ContDiffAt ℝ 4 g t) :
    diffOpL2 xi (f + g) t = diffOpL2 xi f t + diffOpL2 xi g t := by
  have hev : diffOpL xi (f + g) =ᶠ[𝓝 t] diffOpL xi f + diffOpL xi g :=
    ((hf.eventually (by decide)).and (hg.eventually (by decide))).mono fun _ ⟨h1, h2⟩ ↦
      diffOpL_add (h1.of_le (by decide)) (h2.of_le (by decide))
  rw [diffOpL2_def, diffOpL_congr_of_nhds hev]
  exact diffOpL_add (contDiffAt_diffOpL hf) (contDiffAt_diffOpL hg)

/-- Subtraction identity for `diffOpL2` at a `C⁴` point. -/
theorem diffOpL2_sub {xi t : ℝ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f t) (hg : ContDiffAt ℝ 4 g t) :
    diffOpL2 xi (f - g) t = diffOpL2 xi f t - diffOpL2 xi g t := by
  have hev : diffOpL xi (f - g) =ᶠ[𝓝 t] diffOpL xi f - diffOpL xi g :=
    ((hf.eventually (by decide)).and (hg.eventually (by decide))).mono fun _ ⟨h1, h2⟩ ↦
      diffOpL_sub (h1.of_le (by decide)) (h2.of_le (by decide))
  rw [diffOpL2_def, diffOpL_congr_of_nhds hev]
  exact diffOpL_sub (contDiffAt_diffOpL hf) (contDiffAt_diffOpL hg)

/-- Scalar homogeneity of `diffOpL2`. -/
@[simp] theorem diffOpL2_smul (xi c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL2 xi (c • f) t = c * diffOpL2 xi f t := by
  rw [diffOpL2_def, show diffOpL xi (c • f) = fun s ↦ c * diffOpL xi f s from
    funext (diffOpL_smul xi c f), diffOpL_const_mul, diffOpL2_def]

/-- Constant-multiplication homogeneity of `diffOpL2`. -/
@[simp] theorem diffOpL2_const_mul (xi c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL2 xi (fun s ↦ c * f s) t = c * diffOpL2 xi f t := diffOpL2_smul xi c f t

/-- Negation identity for `diffOpL2`. -/
@[simp] theorem diffOpL2_neg (xi : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffOpL2 xi (-f) t = -diffOpL2 xi f t := by
  rw [diffOpL2_def, show diffOpL xi (-f) = -diffOpL xi f from funext (diffOpL_neg xi f),
    diffOpL_neg, diffOpL2_def]

/-- Domain-restricted operator `diffOpLWithin` agrees with `diffOpL` whenever `s ∈ 𝓝 t`. -/
theorem diffOpLWithin_eq_diffOpL_of_mem_nhds {xi : ℝ} {s : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hs : s ∈ 𝓝 t) : diffOpLWithin xi s f t = diffOpL xi f t := by
  simp only [diffOpLWithin, diffOpL, iteratedDerivWithin, iteratedDeriv]
  rw [← iteratedFDerivWithin_univ (𝕜 := ℝ), ← Set.univ_inter s,
    iteratedFDerivWithin_inter (𝕜 := ℝ) (f := f) (s := Set.univ) (n := 2) hs]

/-- On `[a, b]` with `a < b`, `diffOpLWithin` agrees with `diffOpL` at `C²` points. -/
theorem diffOpLWithin_Icc_eq_diffOpL_of_contDiffAt {xi a b t : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffAt ℝ 2 f t) (ht : t ∈ Set.Icc a b) :
    diffOpLWithin xi (Set.Icc a b) f t = diffOpL xi f t := by
  simp only [diffOpLWithin, diffOpL,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf ht]

/-- On `[a, b]` with `a < b`, `diffOpLWithin` agrees with `diffOpL` for globally `C²` functions. -/
theorem diffOpLWithin_Icc_eq_diffOpL_of_contDiff {xi a b t : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiff ℝ 2 f) (ht : t ∈ Set.Icc a b) :
    diffOpLWithin xi (Set.Icc a b) f t = diffOpL xi f t :=
  diffOpLWithin_Icc_eq_diffOpL_of_contDiffAt hab hf.contDiffAt ht

/-- On a closed panel `[t j.castSucc, t j.succ]`, `diffOpLWithin` restricts cleanly from the full
interval `[t 0, t (Fin.last (m + 1))]`. -/
theorem diffOpLWithin_panel_subset {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Icc (t 0) (t (Fin.last (m + 1)))))
    (j : Fin (m + 1)) {s : ℝ} (hs : s ∈ Set.Icc (t j.castSucc) (t j.succ)) (xi : ℝ) :
    diffOpLWithin xi (Set.Icc (t j.castSucc) (t j.succ)) g s =
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g s := by
  have hJI : Set.Icc (t j.castSucc) (t j.succ) ⊆ Set.Icc (t 0) (t (Fin.last (m + 1))) :=
    Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  simp only [diffOpLWithin, iteratedDerivWithin]
  rw [iteratedFDerivWithin_subset hJI (uniqueDiffOn_Icc (ht j.castSucc_lt_succ))
    (uniqueDiffOn_Icc (ht (Fin.lt_def.mpr (by simp)))) hg hs]

end DiffOp

/-! ### 2. $L_\xi^2$-Spline Predicates and Accessors -/

section SplinePredicates

/-- An `L_ξ²`-spline on knots `t : Fin (m + 2) → ℝ`: `t` is strictly increasing, `g` is `C²` on
`[t 0, t (Fin.last (m + 1))]`, `C⁴` on each open panel, and satisfies `L_ξ² g = 0` there. -/
def IsLSpline {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (g : ℝ → ℝ) : Prop :=
  StrictMono t ∧ ContDiffOn ℝ 2 g (Set.Icc (t 0) (t (Fin.last (m + 1)))) ∧
    (∀ j : Fin (m + 1), ContDiffOn ℝ 4 g (Set.Ioo (t j.castSucc) (t j.succ))) ∧
    (∀ j : Fin (m + 1), ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), diffOpL2 xi g s = 0)

/-- Definitional unfolding of `IsLSpline`. -/
theorem isLSpline_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (g : ℝ → ℝ) : IsLSpline xi t g =
    (StrictMono t ∧ ContDiffOn ℝ 2 g (Set.Icc (t 0) (t (Fin.last (m + 1)))) ∧
      (∀ j : Fin (m + 1), ContDiffOn ℝ 4 g (Set.Ioo (t j.castSucc) (t j.succ))) ∧
      (∀ j : Fin (m + 1), ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), diffOpL2 xi g s = 0)) := by
  rfl

/-- Characterization of `IsLSpline`. -/
@[simp, grind =] theorem isLSpline_iff {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} :
    IsLSpline xi t g ↔ StrictMono t ∧ ContDiffOn ℝ 2 g (Set.Icc (t 0) (t (Fin.last (m + 1)))) ∧
      (∀ j : Fin (m + 1), ContDiffOn ℝ 4 g (Set.Ioo (t j.castSucc) (t j.succ))) ∧
      (∀ j : Fin (m + 1), ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), diffOpL2 xi g s = 0) := by
  rfl

/-- Strict monotonicity of the knot grid of an `L_ξ²`-spline. -/
theorem IsLSpline.strictMono {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsLSpline xi t g) : StrictMono t := by exact hg.1

/-- Global `C²` regularity of an `L_ξ²`-spline on `[t 0, t (Fin.last (m + 1))]`. -/
theorem IsLSpline.contDiffOn_Icc {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsLSpline xi t g) : ContDiffOn ℝ 2 g (Set.Icc (t 0) (t (Fin.last (m + 1)))) := by
  exact hg.2.1

/-- Open-panel `C⁴` regularity of an `L_ξ²`-spline on `(t j.castSucc, t j.succ)`. -/
theorem IsLSpline.contDiffOn_Ioo {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsLSpline xi t g) (j : Fin (m + 1)) :
    ContDiffOn ℝ 4 g (Set.Ioo (t j.castSucc) (t j.succ)) := by exact hg.2.2.1 j

/-- Differential equation `L_ξ² g = 0` on open panel `(t j.castSucc, t j.succ)`. -/
theorem IsLSpline.diffOpL2_eq_zero {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsLSpline xi t g) (j : Fin (m + 1)) {s : ℝ}
    (hs : s ∈ Set.Ioo (t j.castSucc) (t j.succ)) : diffOpL2 xi g s = 0 := by
  exact hg.2.2.2 j s hs

/-- An `L_ξ²`-spline `g` interpolating nodal values `y : Fin (m + 2) → ℝ` at knots `t`. -/
def IsInterpolatingLSpline {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (g : ℝ → ℝ) : Prop :=
  IsLSpline xi t g ∧ ∀ i : Fin (m + 2), g (t i) = y i

/-- Definitional unfolding of `IsInterpolatingLSpline`. -/
theorem isInterpolatingLSpline_def {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (g : ℝ → ℝ) :
    IsInterpolatingLSpline xi t y g = (IsLSpline xi t g ∧ ∀ i : Fin (m + 2), g (t i) = y i) := by
  rfl

/-- Characterization of `IsInterpolatingLSpline`. -/
@[simp, grind =] theorem isInterpolatingLSpline_iff {m : ℕ} {xi : ℝ} {t y : Fin (m + 2) → ℝ}
    {g : ℝ → ℝ} :
    IsInterpolatingLSpline xi t y g ↔ IsLSpline xi t g ∧ ∀ i : Fin (m + 2), g (t i) = y i := by
  rfl

/-- Underlying `IsLSpline` property of an interpolating spline. -/
theorem IsInterpolatingLSpline.isLSpline {m : ℕ} {xi : ℝ} {t y : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsInterpolatingLSpline xi t y g) : IsLSpline xi t g := by exact hg.1

/-- Nodal interpolation property of an interpolating spline. -/
theorem IsInterpolatingLSpline.apply_knot {m : ℕ} {xi : ℝ} {t y : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsInterpolatingLSpline xi t y g) (i : Fin (m + 2)) : g (t i) = y i := by exact hg.2 i

/-- A natural `L_ξ²`-spline satisfies the zero `L_ξ` boundary conditions at the endpoints. -/
def IsNaturalLSpline {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (g : ℝ → ℝ) : Prop :=
  IsLSpline xi t g ∧ diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t 0) = 0 ∧
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t (Fin.last (m + 1))) = 0

/-- Definitional unfolding of `IsNaturalLSpline`. -/
theorem isNaturalLSpline_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (g : ℝ → ℝ) :
    IsNaturalLSpline xi t g = (IsLSpline xi t g ∧
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t 0) = 0 ∧
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t (Fin.last (m + 1))) = 0) := by
  rfl

/-- Characterization of `IsNaturalLSpline`. -/
@[simp, grind =] theorem isNaturalLSpline_iff {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} :
    IsNaturalLSpline xi t g ↔ IsLSpline xi t g ∧
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t 0) = 0 ∧
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t (Fin.last (m + 1))) = 0 := by
  rfl

/-- Underlying `IsLSpline` property of a natural `L_ξ²`-spline. -/
theorem IsNaturalLSpline.isLSpline {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsNaturalLSpline xi t g) : IsLSpline xi t g := by exact hg.1

/-- Left endpoint natural boundary condition `L_ξ g(t 0) = 0`. -/
theorem IsNaturalLSpline.diffOpLWithin_zero {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsNaturalLSpline xi t g) :
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t 0) = 0 := by exact hg.2.1

/-- Right endpoint natural boundary condition `L_ξ g(t (Fin.last (m + 1))) = 0`. -/
theorem IsNaturalLSpline.diffOpLWithin_last {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ}
    (hg : IsNaturalLSpline xi t g) :
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t (Fin.last (m + 1))) = 0 := by
  exact hg.2.2

/-- A clamped `L_ξ²`-spline prescribes the first derivatives `d1` and `d2` at the endpoints. -/
def IsClampedLSpline {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (d1 d2 : ℝ) (g : ℝ → ℝ) : Prop :=
  IsLSpline xi t g ∧ derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t 0) = d1 ∧
    derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1))) = d2

/-- Definitional unfolding of `IsClampedLSpline`. -/
theorem isClampedLSpline_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (d1 d2 : ℝ) (g : ℝ → ℝ) :
    IsClampedLSpline xi t d1 d2 g = (IsLSpline xi t g ∧
      derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t 0) = d1 ∧
      derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1))) = d2) := by
  rfl

/-- Characterization of `IsClampedLSpline`. -/
@[simp, grind =] theorem isClampedLSpline_iff {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {d1 d2 : ℝ}
    {g : ℝ → ℝ} : IsClampedLSpline xi t d1 d2 g ↔ IsLSpline xi t g ∧
      derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t 0) = d1 ∧
      derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1))) = d2 := by
  rfl

/-- Underlying `IsLSpline` property of a clamped `L_ξ²`-spline. -/
theorem IsClampedLSpline.isLSpline {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {d1 d2 : ℝ} {g : ℝ → ℝ}
    (hg : IsClampedLSpline xi t d1 d2 g) : IsLSpline xi t g := by exact hg.1

/-- Left endpoint clamped slope `g'(t 0) = d1`. -/
theorem IsClampedLSpline.derivWithin_zero {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {d1 d2 : ℝ}
    {g : ℝ → ℝ} (hg : IsClampedLSpline xi t d1 d2 g) :
    derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t 0) = d1 := by exact hg.2.1

/-- Right endpoint clamped slope `g'(t (Fin.last (m + 1))) = d2`. -/
theorem IsClampedLSpline.derivWithin_last {m : ℕ} {xi : ℝ} {t : Fin (m + 2) → ℝ} {d1 d2 : ℝ}
    {g : ℝ → ℝ} (hg : IsClampedLSpline xi t d1 d2 g) :
    derivWithin g (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1))) = d2 := by
  exact hg.2.2

end SplinePredicates

/-! ### 3. Elliptic Maximum Principle and ODE Dirichlet Uniqueness -/

section DirichletUniqueness

private lemma le_zero_of_diffOpL_eq_zero_of_pos {xi a b : ℝ} (hxi : 0 < xi) (hab : a < b)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Icc a b))
    (hd1 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ v s)
    (hd2 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv v) s)
    (hva : v a = 0) (hvb : v b = 0) (hL : ∀ s ∈ Set.Ioo a b, diffOpL xi v s = 0) :
    ∀ s ∈ Set.Icc a b, v s ≤ 0 := by
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hv_cont
  by_cases hvc : v c ≤ 0
  · intro s hs; exact (hc_max hs).trans hvc
  · exfalso
    have hvc_pos : 0 < v c := lt_of_not_ge hvc
    have hc_oo : c ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hc_mem.1 fun h ↦ by rw [← h, hva] at hvc_pos; exact lt_irrefl 0 hvc_pos,
       lt_of_le_of_ne hc_mem.2 fun h ↦ by rw [h, hvb] at hvc_pos; exact lt_irrefl 0 hvc_pos⟩
    have hd_zero := (hc_max.isLocalMax (Icc_mem_nhds hc_oo.1 hc_oo.2)).deriv_eq_zero
    have hdd : HasDerivAt (deriv v) (xi ^ 2 * v c) c := by
      rw [← sub_eq_zero.mp (hL c hc_oo), ← show deriv (deriv v) c = iteratedDeriv 2 v c by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hd2 c hc_oo).hasDerivAt
    have hev_deriv : ∀ᶠ t in 𝓝[>] c, 0 < deriv v t := by
      filter_upwards [(hdd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE c)).eventually
          (Ioi_mem_nhds (mul_pos (sq_pos_of_pos hxi) hvc_pos)), self_mem_nhdsWithin] with
        t ht_q (ht_gt : c < t)
      have htc : 0 < t - c := sub_pos.mpr ht_gt
      have hmul := mul_pos (by simpa [slope_def_field, div_eq_inv_mul, hd_zero] using ht_q :
        0 < deriv v t / (t - c)) htc
      rwa [div_mul_cancel₀ _ htc.ne'] at hmul
    obtain ⟨U, hU, hU_prop⟩ :=
      (hev_deriv.and (nhdsWithin_le_nhds (Iio_mem_nhds hc_oo.2))).exists_mem
    obtain ⟨t₀, hct₀, ht₀U⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    let t₁ : ℝ := (c + t₀) / 2
    have hct₁ : c < t₁ := by simp only [t₁]; linarith [show c < t₀ from hct₀]
    have ht₁t₀ : t₁ < t₀ := by simp only [t₁]; linarith [show c < t₀ from hct₀]
    have ht₁b : t₁ < b := (hU_prop t₁ (ht₀U ⟨hct₁, ht₁t₀⟩)).2
    have hsub : Set.Icc c t₁ ⊆ Set.Ioo a b :=
      fun x hx ↦ ⟨hc_oo.1.trans_le hx.1, hx.2.trans_lt ht₁b⟩
    obtain ⟨u, hu_oo, hu_eq⟩ := exists_deriv_eq_slope v hct₁
      (hv_cont.mono fun x hx ↦ ⟨(hsub hx).1.le, (hsub hx).2.le⟩)
      (fun x hx ↦ (hd1 x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableWithinAt)
    have hmul := mul_pos (hu_eq.symm ▸ (hU_prop u (ht₀U ⟨hu_oo.1, hu_oo.2.trans ht₁t₀⟩)).1)
      (sub_pos.mpr hct₁)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hct₁).ne'] at hmul
    exact (hc_max ⟨hc_oo.1.le.trans hct₁.le, ht₁b.le⟩).not_gt (by linarith)

private lemma deriv_eq_of_Ioo {a b x y : ℝ} (hxy : x < y) (hsub : Set.Icc x y ⊆ Set.Ioo a b)
    {v : ℝ → ℝ} (hd2 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv v) s)
    (hL : ∀ s ∈ Set.Ioo a b, diffOpL 0 v s = 0) : deriv v x = deriv v y := by
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (deriv v) hxy
    (fun s hs ↦ (hd2 s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd2 s (hsub ⟨hs.1.le, hs.2.le⟩)).differentiableWithinAt)
  rw [show deriv (deriv v) c = 0 by simpa [diffOpL, show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_one] using hL c (hsub ⟨hc.1.le, hc.2.le⟩)] at hce
  have hmul := congrArg (· * (y - x)) hce.symm
  rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'] at hmul; linarith

private lemma eq_zero_of_diffOpL_zero_eq_zero {a b : ℝ} (hab : a < b)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Icc a b))
    (hd1 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ v s)
    (hd2 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv v) s)
    (hva : v a = 0) (hvb : v b = 0) (hL : ∀ s ∈ Set.Ioo a b, diffOpL 0 v s = 0) :
    ∀ s ∈ Set.Icc a b, v s = 0 := by
  let m0 : ℝ := (a + b) / 2
  have hm0 : m0 ∈ Set.Ioo a b := ⟨by simp only [m0]; linarith, by simp only [m0]; linarith⟩
  let k : ℝ := deriv v m0
  have hderiv_const : ∀ s ∈ Set.Ioo a b, deriv v s = k := fun s hs ↦ by
    rcases lt_trichotomy s m0 with hsm | rfl | hms
    · exact deriv_eq_of_Ioo hsm (fun x hx ↦ ⟨hs.1.trans_le hx.1, hx.2.trans_lt hm0.2⟩) hd2 hL
    · rfl
    · exact (deriv_eq_of_Ioo hms (fun x hx ↦ ⟨hm0.1.trans_le hx.1, hx.2.trans_lt hs.2⟩)
        hd2 hL).symm
  let u : ℝ → ℝ := fun x ↦ v x - k * (x - a)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    hv_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hu_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt u (deriv v x - k) x := fun x hx ↦
    (hd1 x hx).hasDerivAt.sub (by simpa using ((hasDerivAt_id x).sub_const a).const_mul k :
      HasDerivAt (fun y : ℝ ↦ k * (y - a)) k x)
  have hu_zero : ∀ x ∈ Set.Ioo a b, deriv u x = 0 := fun x hx ↦ by
    rw [(hu_deriv x hx).deriv, hderiv_const x hx, sub_self]
  have hk0 : k = 0 := by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope u hab hu_cont
      (fun x hx ↦ ((hu_deriv x hx).differentiableAt).differentiableWithinAt)
    rw [hu_zero c hc, show u b = -k * (b - a) from by simp [u, hvb],
      show u a = 0 from by simp [u, hva], sub_zero] at hce
    have hmul := congrArg (· * (b - a)) hce.symm
    rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hmul
    rcases mul_eq_zero.mp hmul with hk | hba
    · linarith
    · exact False.elim ((sub_pos.mpr hab).ne' hba)
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · exact hva
  · rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · exact hvb
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope u has (hu_cont.mono (Set.Icc_subset_Icc_right
        hs.2)) (fun x hx ↦ ((hu_deriv x ⟨hx.1, hx.2.trans hsb⟩).differentiableAt
          ).differentiableWithinAt)
      rw [hu_zero c ⟨hc.1, hc.2.trans hsb⟩, show u a = 0 from by simp [u, hva], sub_zero] at hce
      have hmul := congrArg (· * (s - a)) hce.symm
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr has).ne'] at hmul; simpa [u, hk0] using hmul

/-- Elliptic maximum principle / ODE Dirichlet uniqueness for `L_ξ v = 0` on `[a, b]` with
`0 ≤ ξ` and homogeneous boundary values `v a = v b = 0`. -/
theorem eq_zero_of_diffOpL_eq_zero {xi a b : ℝ} (hxi : 0 ≤ xi) (hab : a < b)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Icc a b))
    (hd1 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ v s)
    (hd2 : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv v) s)
    (hva : v a = 0) (hvb : v b = 0) (hL : ∀ s ∈ Set.Ioo a b, diffOpL xi v s = 0) :
    ∀ s ∈ Set.Icc a b, v s = 0 := by
  rcases eq_or_lt_of_le hxi with rfl | hxi_pos
  · exact eq_zero_of_diffOpL_zero_eq_zero hab hv_cont hd1 hd2 hva hvb hL
  · have hle := le_zero_of_diffOpL_eq_zero_of_pos hxi_pos hab hv_cont hd1 hd2 hva hvb hL
    have hge := le_zero_of_diffOpL_eq_zero_of_pos hxi_pos hab hv_cont.neg
      (fun s hs ↦ (hd1 s hs).neg) (fun s hs ↦ by
        rw [show deriv (-v) = fun u ↦ -deriv v u from funext fun _ ↦ deriv.neg]
        exact (hd2 s hs).neg)
      (by simp [hva]) (by simp [hvb]) (fun s hs ↦ by rw [diffOpL_neg, hL s hs, neg_zero])
    intro s hs; exact le_antisymm (hle s hs) (by simpa using hge s hs)

end DirichletUniqueness

end Papers.arxiv_2605_20283
