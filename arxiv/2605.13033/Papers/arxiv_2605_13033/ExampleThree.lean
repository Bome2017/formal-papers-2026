module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.DiscreteSubset
public import Papers.arxiv_2605_13033.Definitions
public import Papers.arxiv_2605_13033.ExampleTwo

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Separable Critical Points of the Dirichlet Energy: Example 3

This module formalizes Example 3 (`Σ₃`) from Section 5.3 of Rafael López,
*"Separable surfaces that are critical points of the Dirichlet energy"* (`arXiv:2605.13033`),
under standard Lean axioms, including the explicit separation profiles `f₃`, `g₃`, `h₃`,
the harmonic graph representation `z₃Fun` on `(x₁_ex3, x₂_ex3) × (y₁_ex3, ∞)`, the three
horizontal boundary segments `L₁`, `L₂`, `L₃`, and three source discrepancies.

## Main declarations

* Domain bounds: `x₁_ex3` (`x₁_ex3_def`), `x₂_ex3` (`x₂_ex3_def`), `y₁_ex3` (`y₁_ex3_def`),
  and `z₂_ex3` (`z₂_ex3_def`, `z₂_ex3_pos`).
* Separation profiles and ODE system: `f₃` (`f₃_def`), `g₃Arg` (`g₃Arg_def`), `g₃` (`g₃_def`),
  `h₃` (`h₃_def`), `h₃Inv` (`h₃Inv_def`, `h₃_h₃Inv`), `sq_deriv_f₃`, `deriv_deriv_f₃`,
  `sq_deriv_g₃`, `deriv_deriv_g₃`, `sq_deriv_h₃`, `deriv_deriv_h₃`, and `separation_pde_example3`.
* Harmonic graph and boundary lines: `domain₃` (`domain₃_def`, `mem_domain₃_iff`),
  `z₃Fun` (`z₃Fun_def`), `sigma₃_implicit`, `sigma₃_iff`, `contDiffOn_z₃Fun`,
  `laplacian_z₃Fun_eq_zero`, `harmonicOnNhd_z₃Fun`, `tendsto_z₃Fun_L₁`, `tendsto_z₃Fun_L₂`, and
  `tendsto_z₃Fun_L₃`.
* Source discrepancies: `g₃Arg_neg_on_Ioo_zero_y₁` (`L₁`/`L₂` domain mismatch on `(0, y₁_ex3)`),
  `z₃Fun_strictMono_y`, `tendsto_z₃Fun_atTop_y`, `not_periodic_y_z₃Fun` (non-periodicity in `y`),
  and `not_exists_global_harmonic_graph_sigma₃` (monodromy obstruction around
  `(x₁_ex3, y₁_ex3)`).

## Source correspondence

* Section 5.3, lines 602–636 (equation `\eqref{ex3}` and the Proposition on lines 629–630).

## Formalization Notes

* Section 5.3 (lines 622–623): `L₁` and `L₂` are stated for `0 < y < ∞`, whereas `g₃Arg y < 0` on
  `0 < y < y₁_ex3` (`g₃Arg_neg_on_Ioo_zero_y₁`), so `Σ₃` is only defined on `y > y₁_ex3 > 0`.
* Section 5.3 (line 629): the Proposition states double periodicity (and writes `Σ₂`), whereas for
  each `x ∈ (x₁_ex3, x₂_ex3)`, `y ↦ z₃Fun (pt x y)` is strictly increasing on `(y₁_ex3, ∞)` with
  finite limit `√2 * arctan (exp (-f₃ x + 1 / 2))` as `y → +∞`, hence is not periodic in `y`.
* Section 5.3 (lines 629–630): analytic continuation around `(x₁_ex3, y₁_ex3)` across `L₁` and `L₃`
  has monodromy `4 * z₂_ex3 ≠ 0`, so `Σ₃` does not extend to a single-valued harmonic graph on
  `ℝ² \ S` for any discrete set `S`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_13033

open Real TauCeti.Real Filter Set InnerProductSpace
open scoped ContDiff Topology

section ExampleThree

private lemma sqrt_two_pos : (0 : ℝ) < √2 := by positivity

private lemma sqrt_two_ne_zero' : (√2 : ℝ) ≠ 0 := by positivity

private lemma sqrt_exp_one : √(Real.exp 1) = Real.exp (1 / 2) := by
  refine (Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le).2 ?_
  rw [sq, ← Real.exp_add]; norm_num

private lemma exp_half_gt_one : (1 : ℝ) < Real.exp (1 / 2) :=
  Real.one_lt_exp_iff.mpr (by norm_num)

private lemma exp_neg_half_mem_Ioo : Real.exp (-(1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

private lemma strictMono_tanh' : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by rw [Real.deriv_tanh]; positivity

private lemma artanh_pos_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < Real.artanh t := by
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self ⟨by linarith, ht1⟩)]
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))

/-! ### Domain endpoints for `Σ₃` -/

/-- Left `x`-endpoint `x₁ ≈ -1.45` where `f₃(x) → -∞`. -/
def x₁_ex3 : ℝ := -√2 * Real.arctan (Real.exp (1 / 2))

theorem x₁_ex3_def : x₁_ex3 = -√2 * Real.arctan (Real.exp (1 / 2)) := by rfl

/-- Right `x`-endpoint `x₂ ≈ 0.77` where `f₃(x) → +∞`. -/
def x₂_ex3 : ℝ := √2 * Real.arctan (Real.exp (-(1 / 2)))

theorem x₂_ex3_def : x₂_ex3 = √2 * Real.arctan (Real.exp (-(1 / 2))) := by rfl

/-- Lower `y`-endpoint `y₁ ≈ 0.995` where `coth(y₁ / √2) = √e` and `g₃(y) → +∞`. -/
def y₁_ex3 : ℝ := √2 * Real.artanh (Real.exp (-(1 / 2)))

theorem y₁_ex3_def : y₁_ex3 = √2 * Real.artanh (Real.exp (-(1 / 2))) := by rfl

/-- Height bound `z₂ = π / √2` on the boundary line `L₁`. -/
def z₂_ex3 : ℝ := Real.pi / √2

theorem z₂_ex3_def : z₂_ex3 = Real.pi / √2 := by rfl

theorem x₁_ex3_neg : x₁_ex3 < 0 := by
  rw [x₁_ex3_def]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr sqrt_two_pos)
    (Real.arctan_pos.mpr (Real.exp_pos _))

theorem x₂_ex3_pos : 0 < x₂_ex3 := by
  rw [x₂_ex3_def]
  exact mul_pos sqrt_two_pos (Real.arctan_pos.mpr (Real.exp_pos _))

theorem x₁_ex3_lt_x₂_ex3 : x₁_ex3 < x₂_ex3 := x₁_ex3_neg.trans x₂_ex3_pos

theorem y₁_ex3_pos : 0 < y₁_ex3 := by
  rw [y₁_ex3_def]
  exact mul_pos sqrt_two_pos (artanh_pos_of_mem_Ioo exp_neg_half_mem_Ioo.1 exp_neg_half_mem_Ioo.2)

theorem z₂_ex3_pos : 0 < z₂_ex3 := by rw [z₂_ex3_def]; positivity

private lemma neg_pi_div_two_lt_x₁_div_sqrt_two : -(Real.pi / 2) < x₁_ex3 / √2 := by
  rw [x₁_ex3_def, neg_mul, neg_div, mul_div_cancel_left₀ _ sqrt_two_ne_zero']
  linarith [(Real.arctan_mem_Ioo (Real.exp (1 / 2))).2]

private lemma x₂_div_sqrt_two_lt_pi_div_two : x₂_ex3 / √2 < Real.pi / 2 := by
  rw [x₂_ex3_def, mul_div_cancel_left₀ _ sqrt_two_ne_zero']
  exact (Real.arctan_mem_Ioo (Real.exp (-(1 / 2)))).2

private lemma neg_pi_div_sqrt_two_lt_x₁_ex3 : -(Real.pi / √2) < x₁_ex3 := by
  rw [show -(Real.pi / √2) = √2 * (-(Real.pi / 2)) by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero']; linarith]
  have hlt := mul_lt_mul_of_pos_left neg_pi_div_two_lt_x₁_div_sqrt_two sqrt_two_pos
  simpa [mul_div_cancel₀ _ sqrt_two_ne_zero'] using hlt

private lemma tan_x₁_ex3_div : Real.tan (x₁_ex3 / √2) = -Real.exp (1 / 2) := by
  rw [x₁_ex3_def, neg_mul, neg_div, mul_div_cancel_left₀ _ sqrt_two_ne_zero', Real.tan_neg,
    Real.tan_arctan]

private lemma tan_x₂_ex3_div : Real.tan (x₂_ex3 / √2) = Real.exp (-(1 / 2)) := by
  rw [x₂_ex3_def, mul_div_cancel_left₀ _ sqrt_two_ne_zero', Real.tan_arctan]

private lemma x_div_sqrt_two_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    x / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨neg_pi_div_two_lt_x₁_div_sqrt_two.trans (div_lt_div_of_pos_right hx.1 sqrt_two_pos),
    (div_lt_div_of_pos_right hx.2 sqrt_two_pos).trans x₂_div_sqrt_two_lt_pi_div_two⟩

/-! ### Profile `f₃` -/

private def u₃ (x : ℝ) : ℝ :=
  (1 / Real.cosh (1 / 2)) * Real.tan (x / √2) + Real.tanh (1 / 2)

/-- First separation profile `f₃(x) = 2 * artanh (sech (1/2) * tan (x / √2) + tanh (1/2))`
on `(x₁_ex3, x₂_ex3)`. -/
def f₃ (x : ℝ) : ℝ := 2 * Real.artanh (u₃ x)

theorem f₃_def (x : ℝ) :
    f₃ x = 2 * Real.artanh ((1 / Real.cosh (1 / 2)) * Real.tan (x / √2) + Real.tanh (1 / 2)) := by
  rfl

private lemma u₃_lt_one_of_lt_x₂ {x : ℝ} (hlo : -(Real.pi / 2) < x / √2) (hhi : x < x₂_ex3) :
    u₃ x < 1 := by
  have hx2 : x₂_ex3 / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_pi_div_two_lt_x₁_div_sqrt_two.trans
      (div_lt_div_of_pos_right x₁_ex3_lt_x₂_ex3 sqrt_two_pos), x₂_div_sqrt_two_lt_pi_div_two⟩
  have hmem : x / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hlo, (div_lt_div_of_pos_right hhi sqrt_two_pos).trans x₂_div_sqrt_two_lt_pi_div_two⟩
  have htan : Real.tan (x / √2) < Real.exp (-(1 / 2)) := by
    rw [← tan_x₂_ex3_div]
    exact strictMonoOn_tan hmem hx2 (div_lt_div_of_pos_right hhi sqrt_two_pos)
  have hch := Real.cosh_pos (1 / 2 : ℝ)
  have hsub := Real.cosh_sub_sinh (1 / 2 : ℝ)
  rw [u₃, Real.tanh_eq_sinh_div_cosh, ← sub_pos]
  have heq : 1 - (1 / Real.cosh (1 / 2) * Real.tan (x / √2) +
      Real.sinh (1 / 2) / Real.cosh (1 / 2)) =
      (Real.cosh (1 / 2) - Real.sinh (1 / 2) - Real.tan (x / √2)) / Real.cosh (1 / 2) := by
    field_simp [hch.ne']; ring
  rw [heq]
  exact div_pos (by linarith [hsub, htan]) hch

private lemma neg_one_lt_u₃_of_gt_x₁ {x : ℝ} (hlo : x₁_ex3 < x) (hhi : x / √2 < Real.pi / 2) :
    -1 < u₃ x := by
  have hx1 : x₁_ex3 / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_pi_div_two_lt_x₁_div_sqrt_two,
      (div_lt_div_of_pos_right x₁_ex3_lt_x₂_ex3 sqrt_two_pos).trans x₂_div_sqrt_two_lt_pi_div_two⟩
  have hmem : x / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_pi_div_two_lt_x₁_div_sqrt_two.trans (div_lt_div_of_pos_right hlo sqrt_two_pos), hhi⟩
  have htan : -Real.exp (1 / 2) < Real.tan (x / √2) := by
    rw [← tan_x₁_ex3_div]
    exact strictMonoOn_tan hx1 hmem (div_lt_div_of_pos_right hlo sqrt_two_pos)
  have hch := Real.cosh_pos (1 / 2 : ℝ)
  have hadd := Real.cosh_add_sinh (1 / 2 : ℝ)
  rw [u₃, Real.tanh_eq_sinh_div_cosh, ← sub_pos]
  calc 1 / Real.cosh (1 / 2) * Real.tan (x / √2) +
        Real.sinh (1 / 2) / Real.cosh (1 / 2) - (-1)
      = (Real.tan (x / √2) + (Real.cosh (1 / 2) + Real.sinh (1 / 2))) / Real.cosh (1 / 2) := by
          field_simp [hch.ne']; ring
    _ > 0 := div_pos (by linarith [hadd, htan]) hch

private lemma u₃_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    u₃ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmem := x_div_sqrt_two_mem_Ioo hx
  exact ⟨neg_one_lt_u₃_of_gt_x₁ hx.1 hmem.2, u₃_lt_one_of_lt_x₂ hmem.1 hx.2⟩

private lemma contDiffAt_u₃ {x : ℝ} (hx : x / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {n : ℕ∞ω} : ContDiffAt ℝ n u₃ x := by
  have hcos : Real.cos (x / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
  have htan : ContDiffAt ℝ n (fun t ↦ Real.tan (t / √2)) x := by
    have hsin : ContDiffAt ℝ n (fun t ↦ Real.sin (t / √2)) x :=
      (Real.contDiff_sin.comp (contDiff_id.div_const √2)).contDiffAt
    have hcos_cd : ContDiffAt ℝ n (fun t ↦ Real.cos (t / √2)) x :=
      (Real.contDiff_cos.comp (contDiff_id.div_const √2)).contDiffAt
    exact (hsin.div hcos_cd hcos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Real.tan_eq_sin_div_cos])
  exact (contDiffAt_const.mul htan).add contDiffAt_const

theorem contDiffOn_f₃ : ContDiffOn ℝ ∞ f₃ (Set.Ioo x₁_ex3 x₂_ex3) := fun x hx ↦
  (contDiffAt_const.mul ((contDiffAt_artanh (u₃_mem_Ioo hx)).comp x
    (contDiffAt_u₃ (x_div_sqrt_two_mem_Ioo hx)))).contDiffWithinAt

private lemma cosh_f₃_and_sinh_f₃ {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    Real.cosh (f₃ x) = (1 + u₃ x ^ 2) / (1 - u₃ x ^ 2) ∧
      Real.sinh (f₃ x) = 2 * u₃ x / (1 - u₃ x ^ 2) := by
  have hu := u₃_mem_Ioo hx
  have h1 : 1 - u₃ x ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have hrt : √(1 - u₃ x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith [hu.1, hu.2])
  have hsq : √(1 - u₃ x ^ 2) ^ 2 = 1 - u₃ x ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
  have hsh := Real.sinh_artanh hu
  have hch := Real.cosh_artanh hu
  refine ⟨?_, ?_⟩
  · rw [f₃, Real.cosh_two_mul, hch, hsh, div_pow, div_pow, one_pow, hsq]; field_simp [h1]
  · rw [f₃, Real.sinh_two_mul, hsh, hch]; field_simp [h1, hrt]; rw [hsq]

theorem hasDerivAt_f₃ {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    HasDerivAt f₃ (√2 * Real.cosh (f₃ x - 1 / 2)) x := by
  have hu := u₃_mem_Ioo hx
  have hcos : Real.cos (x / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (x_div_sqrt_two_mem_Ioo hx)).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const √2
  have htan : HasDerivAt (Real.tan ∘ fun t : ℝ ↦ t / √2)
      (1 / Real.cos (x / √2) ^ 2 * (1 / √2)) x :=
    (Real.hasDerivAt_tan hcos).comp x hlin
  have hu_d : HasDerivAt u₃
      ((1 / Real.cosh (1 / 2)) * (1 / Real.cos (x / √2) ^ 2 * (1 / √2))) x :=
    (htan.const_mul (1 / Real.cosh (1 / 2))).add_const (Real.tanh (1 / 2))
  have hf := ((hasDerivAt_artanh hu).comp x hu_d).const_mul (2 : ℝ)
  refine hf.congr_deriv ?_
  have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
  have htan_eq : Real.tan (x / √2) = Real.cosh (1 / 2) * u₃ x - Real.sinh (1 / 2) := by
    rw [u₃, Real.tanh_eq_sinh_div_cosh]; field_simp [hch]; ring
  have hsec : 1 / Real.cos (x / √2) ^ 2 = 1 + Real.tan (x / √2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq (x / √2)]
  have hch_sh := Real.cosh_sq_sub_sinh_sq (1 / 2 : ℝ)
  have h1u : 1 - u₃ x ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  obtain ⟨hcf, hsf⟩ := cosh_f₃_and_sinh_f₃ hx
  rw [Real.cosh_sub, hcf, hsf, hsec, htan_eq]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hch, h1u, sqrt_two_ne_zero']
  rw [h2]
  linear_combination -(2 : ℝ) * hch_sh

theorem deriv_f₃ {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    deriv f₃ x = √2 * Real.cosh (f₃ x - 1 / 2) :=
  (hasDerivAt_f₃ hx).deriv

theorem sq_deriv_f₃ {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    deriv f₃ x ^ 2 = Real.cosh (2 * f₃ x - 1) + 1 := by
  rw [deriv_f₃ hx, mul_pow, Real.sq_sqrt (by norm_num),
    show 2 * f₃ x - 1 = 2 * (f₃ x - 1 / 2) by ring, Real.cosh_two_mul]
  linarith [Real.cosh_sq_sub_sinh_sq (f₃ x - 1 / 2)]

theorem deriv_deriv_f₃ {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    deriv (deriv f₃) x = Real.sinh (2 * f₃ x - 1) := by
  have hev : deriv f₃ =ᶠ[𝓝 x] fun t ↦ √2 * Real.cosh (f₃ t - 1 / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact deriv_f₃ ht
  have hcomp := (((hasDerivAt_f₃ hx).sub_const (1 / 2 : ℝ)).cosh).const_mul √2
  rw [hev.deriv_eq, hcomp.deriv, show 2 * f₃ x - 1 = 2 * (f₃ x - 1 / 2) by ring, Real.sinh_two_mul]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc √2 * (Real.sinh (f₃ x - 1 / 2) * (√2 * Real.cosh (f₃ x - 1 / 2)))
      = (√2 * √2) * Real.sinh (f₃ x - 1 / 2) * Real.cosh (f₃ x - 1 / 2) := by ring
    _ = 2 * Real.sinh (f₃ x - 1 / 2) * Real.cosh (f₃ x - 1 / 2) := by rw [h2]

theorem strictMonoOn_f₃ : StrictMonoOn f₃ (Set.Ioo x₁_ex3 x₂_ex3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo x₁_ex3 x₂_ex3) contDiffOn_f₃.continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [deriv_f₃ hx]
  exact mul_pos sqrt_two_pos (Real.cosh_pos _)

private lemma tendsto_u₃_left :
    Filter.Tendsto u₃ (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) (𝓝[>] (-1)) := by
  rw [tendsto_nhdsWithin_iff]
  have hx1 : u₃ x₁_ex3 = -1 := by
    rw [u₃, tan_x₁_ex3_div, Real.tanh_eq_sinh_div_cosh]
    have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
    have hadd := Real.cosh_add_sinh (1 / 2 : ℝ)
    field_simp [hch]; linarith
  have hcont : ContinuousAt u₃ x₁_ex3 :=
    (contDiffAt_u₃ (n := 0) ⟨neg_pi_div_two_lt_x₁_div_sqrt_two,
      (div_lt_div_of_pos_right x₁_ex3_lt_x₂_ex3 sqrt_two_pos).trans
        x₂_div_sqrt_two_lt_pi_div_two⟩).continuousAt
  refine ⟨hx1 ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  have hev : Set.Ioo x₁_ex3 x₂_ex3 ∈ nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds
      x₁_ex3_lt_x₂_ex3))
  filter_upwards [hev] with x hx using (u₃_mem_Ioo hx).1

private lemma tendsto_u₃_right :
    Filter.Tendsto u₃ (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  have hx2 : u₃ x₂_ex3 = 1 := by
    rw [u₃, tan_x₂_ex3_div, Real.tanh_eq_sinh_div_cosh]
    have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
    have hsub := Real.cosh_sub_sinh (1 / 2 : ℝ)
    field_simp [hch]; linarith
  have hcont : ContinuousAt u₃ x₂_ex3 :=
    (contDiffAt_u₃ (n := 0) ⟨neg_pi_div_two_lt_x₁_div_sqrt_two.trans
      (div_lt_div_of_pos_right x₁_ex3_lt_x₂_ex3 sqrt_two_pos),
      x₂_div_sqrt_two_lt_pi_div_two⟩).continuousAt
  refine ⟨hx2 ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  have hev : Set.Ioo x₁_ex3 x₂_ex3 ∈ nhdsWithin x₂_ex3 (Set.Iio x₂_ex3) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds x₁_ex3_lt_x₂_ex3))
      self_mem_nhdsWithin
  filter_upwards [hev] with x hx using (u₃_mem_Ioo hx).2

theorem tendsto_f₃_left : Filter.Tendsto f₃ (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) Filter.atBot := by
  have hmem : Set.Ioo x₁_ex3 x₂_ex3 ∈ nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds
      x₁_ex3_lt_x₂_ex3))
  have hev : ∀ᶠ x in nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3),
      f₃ x = Real.log ((1 + u₃ x) / (1 - u₃ x)) := by
    filter_upwards [hmem] with x hx
    rw [f₃, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self (u₃_mem_Ioo hx))]; ring
  have h1add : Filter.Tendsto (fun x ↦ 1 + u₃ x) (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_u₃_left.mono_right nhdsWithin_le_nhds)
  have h1sub : Filter.Tendsto (fun x ↦ 1 - u₃ x) (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) (𝓝 2) := by
    simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_u₃_left.mono_right nhdsWithin_le_nhds)
  have hratio : Filter.Tendsto (fun x ↦ (1 + u₃ x) / (1 - u₃ x))
      (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Pi.div_def] using h1add.div h1sub (by norm_num), ?_⟩
    filter_upwards [hmem] with x hx
    have hu := u₃_mem_Ioo hx
    exact div_pos (by linarith [hu.1]) (by linarith [hu.2])
  exact (Real.tendsto_log_nhdsGT_zero.comp hratio).congr' (hev.mono fun _ hx ↦ hx.symm)

theorem tendsto_f₃_right : Filter.Tendsto f₃ (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) Filter.atTop := by
  have hmem : Set.Ioo x₁_ex3 x₂_ex3 ∈ nhdsWithin x₂_ex3 (Set.Iio x₂_ex3) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds x₁_ex3_lt_x₂_ex3))
      self_mem_nhdsWithin
  have hev : ∀ᶠ x in nhdsWithin x₂_ex3 (Set.Iio x₂_ex3),
      f₃ x = Real.log ((1 + u₃ x) / (1 - u₃ x)) := by
    filter_upwards [hmem] with x hx
    rw [f₃, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self (u₃_mem_Ioo hx))]; ring
  have h1sub : Filter.Tendsto (fun x ↦ 1 - u₃ x) (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (tendsto_nhdsWithin_iff.mp tendsto_u₃_right).2.mono fun _ hx ↦ sub_pos.mpr hx⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_u₃_right.mono_right nhdsWithin_le_nhds)
  have h1add : Filter.Tendsto (fun x ↦ 1 + u₃ x) (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_u₃_right.mono_right nhdsWithin_le_nhds)
  have hratio : Filter.Tendsto (fun x ↦ (1 + u₃ x) / (1 - u₃ x))
      (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact h1add.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp h1sub)
  exact (Real.tendsto_log_atTop.comp hratio).congr' (hev.mono fun _ hx ↦ hx.symm)

/-! ### Profile `g₃` -/

/-- Argument `(e * coth(y / √2) - √e) / (√e - coth(y / √2))` inside the logarithm of `g₃`. -/
def g₃Arg (y : ℝ) : ℝ :=
  (Real.exp 1 * (Real.tanh (y / √2))⁻¹ - √(Real.exp 1)) /
    (√(Real.exp 1) - (Real.tanh (y / √2))⁻¹)

theorem g₃Arg_def (y : ℝ) :
    g₃Arg y = (Real.exp 1 * (Real.tanh (y / √2))⁻¹ - √(Real.exp 1)) /
      (√(Real.exp 1) - (Real.tanh (y / √2))⁻¹) := by
  rfl

/-- Second separation profile `g₃(y) = log ((e * coth(y / √2) - √e) / (√e - coth(y / √2)))`
on `(y₁_ex3, ∞)`. -/
def g₃ (y : ℝ) : ℝ := Real.log (g₃Arg y)

theorem g₃_def (y : ℝ) : g₃ y = Real.log (g₃Arg y) := by rfl

private lemma tanh_y₁_ex3_div : Real.tanh (y₁_ex3 / √2) = Real.exp (-(1 / 2)) := by
  rw [y₁_ex3_def, mul_div_cancel_left₀ _ sqrt_two_ne_zero',
    Real.tanh_artanh ⟨by linarith [exp_neg_half_mem_Ioo.1], exp_neg_half_mem_Ioo.2⟩]

private lemma inv_tanh_y₁_ex3_div : (Real.tanh (y₁_ex3 / √2))⁻¹ = Real.exp (1 / 2) := by
  rw [tanh_y₁_ex3_div, Real.exp_neg, inv_inv]

private lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  simpa using strictMono_tanh' ht

private lemma inv_tanh_gt_one {y : ℝ} (hy : 0 < y) : 1 < (Real.tanh (y / √2))⁻¹ := by
  have ht0 := tanh_pos_of_pos (div_pos hy sqrt_two_pos)
  exact (one_lt_inv₀ ht0).mpr (Real.tanh_lt_one _)

private lemma inv_tanh_mem_Ioo_of_gt_y₁ {y : ℝ} (hy : y₁_ex3 < y) :
    (Real.tanh (y / √2))⁻¹ ∈ Set.Ioo (1 : ℝ) (Real.exp (1 / 2)) := by
  have hy0 : 0 < y := y₁_ex3_pos.trans hy
  refine ⟨inv_tanh_gt_one hy0, ?_⟩
  rw [← inv_tanh_y₁_ex3_div]
  exact (inv_lt_inv₀ (tanh_pos_of_pos (div_pos hy0 sqrt_two_pos))
    (tanh_pos_of_pos (div_pos y₁_ex3_pos sqrt_two_pos))).mpr
    (strictMono_tanh' (div_lt_div_of_pos_right hy sqrt_two_pos))

private lemma exp_one_mul_inv_tanh_sub_sqrt_pos {y : ℝ} (hy : 0 < y) :
    0 < Real.exp 1 * (Real.tanh (y / √2))⁻¹ - √(Real.exp 1) := by
  have hv := inv_tanh_gt_one hy
  rw [sqrt_exp_one, show Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) by
    rw [← Real.exp_add]; norm_num]
  nlinarith [Real.exp_pos (1 / 2 : ℝ), exp_half_gt_one]

/-- **Boundary-domain discrepancy (`L₁`, `L₂`)**: for every `y ∈ (0, y₁_ex3)`, `g₃Arg y < 0`, so
the logarithmic profile `g₃` is not defined on `(0, y₁_ex3)` contrary to the `0 < y < ∞` bounds
stated for `L₁` and `L₂`. -/
theorem g₃Arg_neg_on_Ioo_zero_y₁ {y : ℝ} (hy : y ∈ Set.Ioo 0 y₁_ex3) : g₃Arg y < 0 := by
  have hnum := exp_one_mul_inv_tanh_sub_sqrt_pos hy.1
  have hv_gt : Real.exp (1 / 2) < (Real.tanh (y / √2))⁻¹ := by
    rw [← inv_tanh_y₁_ex3_div]
    exact (inv_lt_inv₀ (tanh_pos_of_pos (div_pos y₁_ex3_pos sqrt_two_pos))
      (tanh_pos_of_pos (div_pos hy.1 sqrt_two_pos))).mpr
      (strictMono_tanh' (div_lt_div_of_pos_right hy.2 sqrt_two_pos))
  have hden : √(Real.exp 1) - (Real.tanh (y / √2))⁻¹ < 0 := by rw [sqrt_exp_one]; linarith
  exact div_neg_of_pos_of_neg hnum hden

theorem g₃Arg_pos_on_Ioi_y₁ {y : ℝ} (hy : y₁_ex3 < y) : 0 < g₃Arg y := by
  have hnum := exp_one_mul_inv_tanh_sub_sqrt_pos (y₁_ex3_pos.trans hy)
  have hv_lt := (inv_tanh_mem_Ioo_of_gt_y₁ hy).2
  have hden : 0 < √(Real.exp 1) - (Real.tanh (y / √2))⁻¹ := by rw [sqrt_exp_one]; linarith
  exact div_pos hnum hden

private lemma contDiffAt_inv_tanh {y : ℝ} (hy : 0 < y) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun t ↦ (Real.tanh (t / √2))⁻¹) y :=
  (Real.contDiff_tanh.comp (contDiff_id.div_const √2)).contDiffAt.inv
    (tanh_pos_of_pos (div_pos hy sqrt_two_pos)).ne'

theorem contDiffOn_g₃ : ContDiffOn ℝ ∞ g₃ (Set.Ioi y₁_ex3) := fun y hy ↦ by
  have hy0 : 0 < y := y₁_ex3_pos.trans hy
  have hinv := contDiffAt_inv_tanh (n := ∞) hy0
  have hnum : ContDiffAt ℝ ∞
      (fun t ↦ Real.exp 1 * (Real.tanh (t / √2))⁻¹ - √(Real.exp 1)) y :=
    (contDiffAt_const.mul hinv).sub contDiffAt_const
  have hden : ContDiffAt ℝ ∞ (fun t ↦ √(Real.exp 1) - (Real.tanh (t / √2))⁻¹) y :=
    contDiffAt_const.sub hinv
  have hden_ne : √(Real.exp 1) - (Real.tanh (y / √2))⁻¹ ≠ 0 := by
    rw [sqrt_exp_one]; linarith [(inv_tanh_mem_Ioo_of_gt_y₁ hy).2]
  exact ((hnum.div hden hden_ne).log (g₃Arg_pos_on_Ioi_y₁ hy).ne').contDiffWithinAt

private lemma hasDerivAt_inv_tanh {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ (Real.tanh (t / √2))⁻¹)
      (-((Real.tanh (y / √2))⁻¹ ^ 2 - 1) / √2) y := by
  have ht : Real.tanh (y / √2) ≠ 0 := (tanh_pos_of_pos (div_pos hy sqrt_two_pos)).ne'
  have hd : HasDerivAt (fun t ↦ Real.tanh (t / √2))
      (1 / Real.cosh (y / √2) ^ 2 * (1 / √2)) y := by
    have hc := (Real.hasDerivAt_tanh (y / √2)).comp y ((hasDerivAt_id y).div_const √2)
    exact hc.congr_deriv (by ring)
  refine (hd.inv ht).congr_deriv ?_
  have hc : Real.cosh (y / √2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, ht, sqrt_two_ne_zero']
  linear_combination Real.cosh_sq_sub_sinh_sq (y / √2)

theorem hasDerivAt_g₃ {y : ℝ} (hy : y₁_ex3 < y) :
    HasDerivAt g₃ (-√2 * Real.sinh (g₃ y - 1 / 2)) y := by
  have hy0 : 0 < y := y₁_ex3_pos.trans hy
  set e := Real.exp (1 / 2)
  set v := (Real.tanh (y / √2))⁻¹
  have he : e ≠ 0 := (Real.exp_pos _).ne'
  have he1 : Real.exp 1 = e ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hsqe : √(Real.exp 1) = e := sqrt_exp_one
  have hv_mem := inv_tanh_mem_Ioo_of_gt_y₁ hy
  have hnum_pos : 0 < e * v - 1 := by nlinarith [hv_mem.1, exp_half_gt_one]
  have hden_pos : 0 < e - v := by linarith [hv_mem.2]
  have hv_d := hasDerivAt_inv_tanh hy0
  have hnum_d : HasDerivAt (fun t ↦ Real.exp 1 * (Real.tanh (t / √2))⁻¹ - √(Real.exp 1))
      (Real.exp 1 * (-((Real.tanh (y / √2))⁻¹ ^ 2 - 1) / √2)) y :=
    (hv_d.const_mul (Real.exp 1)).sub_const √(Real.exp 1)
  have hden_d : HasDerivAt (fun t ↦ √(Real.exp 1) - (Real.tanh (t / √2))⁻¹)
      (-(-((Real.tanh (y / √2))⁻¹ ^ 2 - 1) / √2)) y :=
    (hv_d.neg.const_add √(Real.exp 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sub_eq_add_neg _ _)
  have hden_ne : √(Real.exp 1) - v ≠ 0 := by rw [hsqe]; exact hden_pos.ne'
  have hdiv : HasDerivAt g₃Arg _ y := hnum_d.div hden_d hden_ne
  have hg : HasDerivAt g₃ _ y := hdiv.log (g₃Arg_pos_on_Ioi_y₁ hy).ne'
  refine hg.congr_deriv ?_
  have hexp : Real.exp (g₃ y - 1 / 2) = (e * v - 1) / (e - v) := by
    rw [Real.exp_sub, g₃, Real.exp_log (g₃Arg_pos_on_Ioi_y₁ hy), g₃Arg, hsqe, he1]
    dsimp only [v]; field_simp [hden_pos.ne', he]; ring
  have hsh : Real.sinh (g₃ y - 1 / 2) =
      (e ^ 2 - 1) * (v ^ 2 - 1) / (2 * (e * v - 1) * (e - v)) := by
    rw [Real.sinh_eq, Real.exp_neg, hexp, inv_div]
    field_simp [hnum_pos.ne', hden_pos.ne']; ring
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsh, g₃Arg_def]
  dsimp only [v]; rw [hsqe, he1]
  have hquot_ne : (e ^ 2 * (Real.tanh (y / √2))⁻¹ - e) / (e - (Real.tanh (y / √2))⁻¹) ≠ 0 :=
    div_ne_zero (by rw [← he1, ← hsqe]; exact (exp_one_mul_inv_tanh_sub_sqrt_pos hy0).ne')
      hden_pos.ne'
  field_simp [hden_pos.ne', hnum_pos.ne', he, sqrt_two_ne_zero', hquot_ne]
  rw [h2]; ring

theorem deriv_g₃ {y : ℝ} (hy : y₁_ex3 < y) :
    deriv g₃ y = -√2 * Real.sinh (g₃ y - 1 / 2) :=
  (hasDerivAt_g₃ hy).deriv

theorem sq_deriv_g₃ {y : ℝ} (hy : y₁_ex3 < y) :
    deriv g₃ y ^ 2 = Real.cosh (2 * g₃ y - 1) - 1 := by
  rw [deriv_g₃ hy, mul_pow, neg_sq, Real.sq_sqrt (by norm_num),
    show 2 * g₃ y - 1 = 2 * (g₃ y - 1 / 2) by ring, Real.cosh_two_mul]
  linarith [Real.cosh_sq_sub_sinh_sq (g₃ y - 1 / 2)]

theorem deriv_deriv_g₃ {y : ℝ} (hy : y₁_ex3 < y) :
    deriv (deriv g₃) y = Real.sinh (2 * g₃ y - 1) := by
  have hev : deriv g₃ =ᶠ[𝓝 y] fun t ↦ -√2 * Real.sinh (g₃ t - 1 / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht; exact deriv_g₃ ht
  have hcomp := (((hasDerivAt_g₃ hy).sub_const (1 / 2 : ℝ)).sinh).const_mul (-√2)
  rw [hev.deriv_eq, hcomp.deriv, show 2 * g₃ y - 1 = 2 * (g₃ y - 1 / 2) by ring, Real.sinh_two_mul]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc -√2 * (Real.cosh (g₃ y - 1 / 2) * (-√2 * Real.sinh (g₃ y - 1 / 2)))
      = (√2 * √2) * Real.sinh (g₃ y - 1 / 2) * Real.cosh (g₃ y - 1 / 2) := by ring
    _ = 2 * Real.sinh (g₃ y - 1 / 2) * Real.cosh (g₃ y - 1 / 2) := by rw [h2]

private lemma half_lt_g₃ {y : ℝ} (hy : y₁_ex3 < y) : 1 / 2 < g₃ y := by
  have hv := inv_tanh_mem_Ioo_of_gt_y₁ hy
  have harg : √(Real.exp 1) < g₃Arg y := by
    rw [g₃Arg, sqrt_exp_one, lt_div_iff₀ (by linarith [hv.2])]
    have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    nlinarith [hv.1, exp_half_gt_one, he]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ = Real.log (√(Real.exp 1)) := by rw [sqrt_exp_one]
    _ < Real.log (g₃Arg y) := Real.log_lt_log (Real.sqrt_pos.mpr (Real.exp_pos 1)) harg

theorem strictAntiOn_g₃ : StrictAntiOn g₃ (Set.Ioi y₁_ex3) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi y₁_ex3) contDiffOn_g₃.continuousOn fun y hy ↦ ?_
  rw [interior_Ioi] at hy; rw [deriv_g₃ hy]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr sqrt_two_pos)
    (Real.sinh_pos_iff.mpr (sub_pos.mpr (half_lt_g₃ hy)))

theorem tendsto_g₃_right_y₁ :
    Filter.Tendsto g₃ (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) Filter.atTop := by
  have hinv_tend : Filter.Tendsto (fun y ↦ (Real.tanh (y / √2))⁻¹)
      (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) (𝓝 (Real.exp (1 / 2))) := by
    have hc := (contDiffAt_inv_tanh (n := 0) y₁_ex3_pos).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi y₁_ex3))
    simpa [inv_tanh_y₁_ex3_div] using hc
  have hnum : Filter.Tendsto (fun y ↦ Real.exp 1 * (Real.tanh (y / √2))⁻¹ - √(Real.exp 1))
      (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3))
      (𝓝 (Real.exp 1 * Real.exp (1 / 2) - Real.exp (1 / 2))) := by
    rw [sqrt_exp_one]
    exact (tendsto_const_nhds.mul hinv_tend).sub tendsto_const_nhds
  have hnum_pos : 0 < Real.exp 1 * Real.exp (1 / 2) - Real.exp (1 / 2) := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.one_lt_exp_iff.mpr (one_pos : (0 : ℝ) < 1)]
  have hden : Filter.Tendsto (fun y ↦ √(Real.exp 1) - (Real.tanh (y / √2))⁻¹)
      (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff, sqrt_exp_one]
    refine ⟨by simpa using (tendsto_const_nhds (x := Real.exp (1 / 2))).sub hinv_tend, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y (hy : y₁_ex3 < y)
    exact sub_pos.mpr (inv_tanh_mem_Ioo_of_gt_y₁ hy).2
  have harg : Filter.Tendsto g₃Arg (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) Filter.atTop := by
    have hdiv := hnum.pos_mul_atTop hnum_pos (tendsto_inv_nhdsGT_zero.comp hden)
    exact hdiv.congr fun y ↦ by simp [g₃Arg, div_eq_mul_inv]
  exact Real.tendsto_log_atTop.comp harg

theorem tendsto_g₃_atTop : Filter.Tendsto g₃ Filter.atTop (𝓝 (1 / 2)) := by
  have hinv_tend : Filter.Tendsto (fun y ↦ (Real.tanh (y / √2))⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (Real.tendsto_tanh_atTop.comp
      (Filter.tendsto_id.atTop_div_const sqrt_two_pos)).inv₀ one_ne_zero
  have harg_tend : Filter.Tendsto g₃Arg Filter.atTop (𝓝 (Real.exp (1 / 2))) := by
    have hlim : Filter.Tendsto
        (fun y ↦ (Real.exp 1 * (Real.tanh (y / √2))⁻¹ - √(Real.exp 1)) /
          (√(Real.exp 1) - (Real.tanh (y / √2))⁻¹))
        Filter.atTop (𝓝 ((Real.exp 1 * 1 - √(Real.exp 1)) / (√(Real.exp 1) - 1))) :=
      ((tendsto_const_nhds (x := Real.exp 1)).mul hinv_tend |>.sub tendsto_const_nhds).div
        ((tendsto_const_nhds (x := √(Real.exp 1))).sub hinv_tend)
        (by rw [sqrt_exp_one]; linarith [exp_half_gt_one])
    have heq : (Real.exp 1 * 1 - √(Real.exp 1)) / (√(Real.exp 1) - 1) = Real.exp (1 / 2) := by
      have hne : √(Real.exp 1) - 1 ≠ 0 := by rw [sqrt_exp_one]; linarith [exp_half_gt_one]
      rw [div_eq_iff hne, sqrt_exp_one]
      have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      rw [he]; ring
    rw [heq] at hlim
    exact hlim.congr fun _ ↦ rfl
  have hlog := (Real.continuousAt_log (Real.exp_pos (1 / 2 : ℝ)).ne').tendsto.comp harg_tend
  rw [Real.log_exp] at hlog
  exact hlog

/-! ### Profile `h₃` and the separation PDE -/

/-- Third separation profile `h₃(z) = log (tan (z / √2)) - 1` on `(0, z₂_ex3)`. -/
def h₃ (z : ℝ) : ℝ := Real.log (Real.tan (z / √2)) - 1

theorem h₃_def (z : ℝ) : h₃ z = Real.log (Real.tan (z / √2)) - 1 := by rfl

/-- Explicit inverse of `h₃` on `ℝ`, given by `z(w) = √2 * arctan (exp (w + 1))`. -/
def h₃Inv (w : ℝ) : ℝ := √2 * Real.arctan (Real.exp (w + 1))

theorem h₃Inv_def (w : ℝ) : h₃Inv w = √2 * Real.arctan (Real.exp (w + 1)) := by rfl

private lemma z_div_sqrt_two_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) :
    z / √2 ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨div_pos hz.1 sqrt_two_pos, ?_⟩
  have hz2 : z < Real.pi / √2 := by simpa [z₂_ex3_def] using hz.2
  have hpi : Real.pi / √2 = Real.pi / 2 * √2 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero']; rw [h2]
  rw [div_lt_iff₀ sqrt_two_pos]
  linarith [hz2, hpi]

private lemma tan_z_div_pos {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) : 0 < Real.tan (z / √2) := by
  have hm := z_div_sqrt_two_mem_Ioo hz
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hm.1 (by linarith [hm.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩)

theorem contDiffOn_h₃ : ContDiffOn ℝ ∞ h₃ (Set.Ioo 0 z₂_ex3) := fun z hz ↦ by
  have hm := z_div_sqrt_two_mem_Ioo hz
  have hcos : Real.cos (z / √2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩).ne'
  have htan : ContDiffAt ℝ ∞ (fun t ↦ Real.tan (t / √2)) z := by
    have hsin : ContDiffAt ℝ ∞ (fun t ↦ Real.sin (t / √2)) z :=
      (Real.contDiff_sin.comp (contDiff_id.div_const √2)).contDiffAt
    have hcos_cd : ContDiffAt ℝ ∞ (fun t ↦ Real.cos (t / √2)) z :=
      (Real.contDiff_cos.comp (contDiff_id.div_const √2)).contDiffAt
    exact (hsin.div hcos_cd hcos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Real.tan_eq_sin_div_cos])
  exact ((htan.log (tan_z_div_pos hz).ne').sub contDiffAt_const).contDiffWithinAt

theorem hasDerivAt_h₃ {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) :
    HasDerivAt h₃ (√2 * Real.cosh (h₃ z + 1)) z := by
  have hm := z_div_sqrt_two_mem_Ioo hz
  have hcos : Real.cos (z / √2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) z := by
    simpa [one_div] using (hasDerivAt_id z).div_const √2
  have htan : HasDerivAt (Real.tan ∘ fun t : ℝ ↦ t / √2)
      (1 / Real.cos (z / √2) ^ 2 * (1 / √2)) z :=
    (Real.hasDerivAt_tan hcos).comp z hlin
  have htpos := tan_z_div_pos hz
  refine ((htan.log htpos.ne').sub_const (1 : ℝ)).congr_deriv ?_
  have hexp : Real.exp (h₃ z + 1) = Real.tan (z / √2) := by
    rw [h₃, sub_add_cancel, Real.exp_log htpos]
  rw [Real.cosh_eq, Real.exp_neg, hexp]
  have hsec : 1 / Real.cos (z / √2) ^ 2 = 1 + Real.tan (z / √2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq (z / √2)]
  rw [hsec]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [htpos.ne', sqrt_two_ne_zero']
  simp only [Function.comp_def, div_eq_mul_inv, mul_comm z]
  rw [h2]; ring

theorem deriv_h₃ {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) :
    deriv h₃ z = √2 * Real.cosh (h₃ z + 1) :=
  (hasDerivAt_h₃ hz).deriv

theorem sq_deriv_h₃ {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) :
    deriv h₃ z ^ 2 = 1 + Real.cosh (2 * h₃ z + 2) := by
  rw [deriv_h₃ hz, mul_pow, Real.sq_sqrt (by norm_num),
    show 2 * h₃ z + 2 = 2 * (h₃ z + 1) by ring, Real.cosh_two_mul]
  linarith [Real.cosh_sq_sub_sinh_sq (h₃ z + 1)]

theorem deriv_deriv_h₃ {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) :
    deriv (deriv h₃) z = Real.sinh (2 * h₃ z + 2) := by
  have hev : deriv h₃ =ᶠ[𝓝 z] fun t ↦ √2 * Real.cosh (h₃ t + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht; exact deriv_h₃ ht
  have hcomp := (((hasDerivAt_h₃ hz).add_const (1 : ℝ)).cosh).const_mul √2
  rw [hev.deriv_eq, hcomp.deriv, show 2 * h₃ z + 2 = 2 * (h₃ z + 1) by ring, Real.sinh_two_mul]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc √2 * (Real.sinh (h₃ z + 1) * (√2 * Real.cosh (h₃ z + 1)))
      = (√2 * √2) * Real.sinh (h₃ z + 1) * Real.cosh (h₃ z + 1) := by ring
    _ = 2 * Real.sinh (h₃ z + 1) * Real.cosh (h₃ z + 1) := by rw [h2]

theorem strictMonoOn_h₃ : StrictMonoOn h₃ (Set.Ioo 0 z₂_ex3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 z₂_ex3) contDiffOn_h₃.continuousOn fun z hz ↦ ?_
  rw [interior_Ioo] at hz; rw [deriv_h₃ hz]
  exact mul_pos sqrt_two_pos (Real.cosh_pos _)

theorem h₃Inv_mem_Ioo (w : ℝ) : h₃Inv w ∈ Set.Ioo 0 z₂_ex3 := by
  rw [h₃Inv, z₂_ex3_def]
  refine ⟨mul_pos sqrt_two_pos (Real.arctan_pos.mpr (Real.exp_pos _)), ?_⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [lt_div_iff₀ sqrt_two_pos, mul_assoc, mul_comm (Real.arctan _), ← mul_assoc, h2]
  have hlt := (Real.arctan_mem_Ioo (Real.exp (w + 1))).2
  linarith

theorem h₃_h₃Inv (w : ℝ) : h₃ (h₃Inv w) = w := by
  rw [h₃, h₃Inv, mul_div_cancel_left₀ _ sqrt_two_ne_zero', Real.tan_arctan, Real.log_exp]; ring

theorem h₃Inv_h₃ {z : ℝ} (hz : z ∈ Set.Ioo 0 z₂_ex3) : h₃Inv (h₃ z) = z := by
  rw [h₃Inv, h₃, sub_add_cancel, Real.exp_log (tan_z_div_pos hz),
    Real.arctan_tan (by linarith [z_div_sqrt_two_mem_Ioo hz |>.1, Real.pi_pos])
      (z_div_sqrt_two_mem_Ioo hz).2]
  exact mul_div_cancel₀ z sqrt_two_ne_zero'

/-- Separation ODE identities for the third explicit harmonic surface
(`k = 2`, `r = a = d₁ = d₂ = c₁ = 1`). -/
theorem separation_pde_example3 {x y z : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3)
    (hy : y ∈ Set.Ioi y₁_ex3) (hz : z ∈ Set.Ioo 0 z₂_ex3) (hsum : f₃ x + g₃ y + h₃ z = 0) :
    deriv f₃ x ^ 2 = Real.cosh (2 * f₃ x - 1) + 1 ∧
      deriv g₃ y ^ 2 = Real.cosh (2 * g₃ y - 1) - 1 ∧
      deriv h₃ z ^ 2 = 1 + Real.cosh (2 * h₃ z + 2) ∧
      (deriv (deriv f₃) x + deriv (deriv g₃) y) * deriv h₃ z ^ 2 +
        (deriv f₃ x ^ 2 + deriv g₃ y ^ 2) * deriv (deriv h₃) z = 0 := by
  refine ⟨sq_deriv_f₃ hx, sq_deriv_g₃ hy, sq_deriv_h₃ hz, ?_⟩
  rw [deriv_deriv_f₃ hx, deriv_deriv_g₃ hy, sq_deriv_f₃ hx, sq_deriv_g₃ hy, sq_deriv_h₃ hz,
    deriv_deriv_h₃ hz]
  have hrel : 2 * h₃ z + 2 = -((2 * f₃ x - 1) + (2 * g₃ y - 1)) := by linarith
  rw [hrel, Real.sinh_neg, Real.cosh_neg, Real.sinh_add, Real.cosh_add]
  have hA := Real.cosh_sq_sub_sinh_sq (2 * f₃ x - 1)
  have hB := Real.cosh_sq_sub_sinh_sq (2 * g₃ y - 1)
  linear_combination -Real.sinh (2 * f₃ x - 1) * hB - Real.sinh (2 * g₃ y - 1) * hA

/-! ### The harmonic surface `Σ₃` on `domain₃` and boundary lines `L₁, L₂, L₃` -/

/-- Planar domain `(x₁_ex3, x₂_ex3) × (y₁_ex3, ∞)` on which `Σ₃` is defined as a graph. -/
def domain₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 ∧ p 1 ∈ Set.Ioi y₁_ex3}

theorem domain₃_def :
    domain₃ = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 ∧ p 1 ∈ Set.Ioi y₁_ex3} := by
  rfl

theorem mem_domain₃_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ domain₃ ↔ p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 ∧ p 1 ∈ Set.Ioi y₁_ex3 := Iff.rfl

theorem isOpen_domain₃ : IsOpen domain₃ :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous)

/-- Explicit height function `z₃Fun(x, y) = √2 * arctan (exp (-f₃ x - g₃ y + 1))` for `Σ₃`. -/
def z₃Fun (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √2 * Real.arctan (Real.exp (-f₃ (p 0) - g₃ (p 1) + 1))

theorem z₃Fun_def (p : EuclideanSpace ℝ (Fin 2)) :
    z₃Fun p = √2 * Real.arctan (Real.exp (-f₃ (p 0) - g₃ (p 1) + 1)) := by rfl

theorem contDiffOn_z₃Fun : ContDiffOn ℝ ∞ z₃Fun domain₃ := fun p hp ↦ by
  have hp0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt (x := p)
  have hp1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt (x := p)
  have hf : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ f₃ (q 0)) p :=
    ContDiffAt.comp (g := f₃) p (contDiffOn_f₃.contDiffAt (isOpen_Ioo.mem_nhds hp.1)) hp0
  have hg : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g₃ (q 1)) p :=
    ContDiffAt.comp (g := g₃) p (contDiffOn_g₃.contDiffAt (isOpen_Ioi.mem_nhds hp.2)) hp1
  exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p
    (Real.contDiff_exp.contDiffAt.comp p
      ((hf.neg.sub hg).add contDiffAt_const)))).contDiffWithinAt

theorem laplacian_z₃Fun_eq_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ domain₃) :
    Laplacian.laplacian z₃Fun p = 0 := by
  let ψ : ℝ → ℝ := fun w ↦ √2 * Real.arctan (Real.exp (-w + 1))
  have hψ : ∀ w : ℝ, HasDerivAt ψ (-(1 / √2) / Real.cosh (w + (-1))) w := fun w ↦ by
    have hcomp := (((hasDerivAt_neg w).add_const (1 : ℝ)).exp.arctan).const_mul √2
    refine hcomp.congr_deriv ?_
    have hexp : Real.exp (-w + 1) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [Real.cosh_eq, show -(w + (-1)) = -w + 1 by ring,
      show w + (-1) = -(-w + 1) by ring, Real.exp_neg]
    have hpos : Real.exp (-w + 1) + (Real.exp (-w + 1))⁻¹ ≠ 0 := by positivity
    field_simp [hexp, sqrt_two_ne_zero', hpos]
    rw [h2]
  refine laplacian_sep_cosh_eq_zero isOpen_Ioo isOpen_Ioi (-1 : ℝ) (1 : ℝ)
    (contDiffOn_f₃.of_le (by simp)) (contDiffOn_g₃.of_le (by simp)) hψ
    (fun x hx ↦ by simpa [sub_eq_add_neg] using sq_deriv_f₃ hx)
    (fun x hx ↦ by simpa [sub_eq_add_neg] using deriv_deriv_f₃ hx)
    (fun y hy ↦ by simpa [sub_eq_add_neg] using sq_deriv_g₃ hy)
    (fun y hy ↦ by simpa [sub_eq_add_neg] using deriv_deriv_g₃ hy)
    (contDiffOn_z₃Fun.of_le (by simp)) (fun q _ _ ↦ by simp [ψ, z₃Fun_def]; ring_nf) hp

theorem harmonicOnNhd_z₃Fun : HarmonicOnNhd z₃Fun domain₃ :=
  (laplacian_eq_zero_iff_harmonicOnNhd isOpen_domain₃).mp
    ⟨contDiffOn_z₃Fun.of_le (by simp), fun _ hp ↦ laplacian_z₃Fun_eq_zero hp⟩

theorem sigma₃_implicit {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ domain₃) :
    z₃Fun p ∈ Set.Ioo 0 z₂_ex3 ∧ HarmonicAt z₃Fun p ∧
      f₃ (p 0) + g₃ (p 1) + h₃ (z₃Fun p) = 0 := by
  have hz : z₃Fun p = h₃Inv (-(f₃ (p 0) + g₃ (p 1))) := by
    rw [z₃Fun, show -f₃ (p 0) - g₃ (p 1) + 1 = -(f₃ (p 0) + g₃ (p 1)) + 1 by ring, h₃Inv]
  refine ⟨?_, harmonicOnNhd_z₃Fun p hp, ?_⟩
  · rw [hz]; exact h₃Inv_mem_Ioo _
  · rw [hz, h₃_h₃Inv]; ring

theorem sigma₃_iff {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ domain₃) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 z₂_ex3) : f₃ (p 0) + g₃ (p 1) + h₃ z = 0 ↔ z = z₃Fun p := by
  constructor
  · intro h
    have heq : h₃ z = -(f₃ (p 0) + g₃ (p 1)) := by linarith
    rw [← h₃Inv_h₃ hz, heq]; simp [z₃Fun_def, h₃Inv_def]; ring_nf
  · rintro rfl; exact (sigma₃_implicit hp).2.2

theorem tendsto_z₃Fun_L₁ {y : ℝ} (hy : y ∈ Set.Ioi y₁_ex3) :
    (∀ x ∈ Set.Ioo x₁_ex3 x₂_ex3, pt x y ∈ domain₃) ∧
      Filter.Tendsto (fun x ↦ z₃Fun (pt x y)) (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) (𝓝 z₂_ex3) := by
  refine ⟨fun x hx ↦ by rw [mem_domain₃_iff, pt_zero, pt_one]; exact ⟨hx, hy⟩, ?_⟩
  have hexp : Filter.Tendsto (fun x ↦ Real.exp (-f₃ x - g₃ y + 1))
      (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) Filter.atTop := by
    have h1 : Filter.Tendsto (fun x ↦ -f₃ x + (-g₃ y + 1))
        (nhdsWithin x₁_ex3 (Set.Ioi x₁_ex3)) Filter.atTop :=
      (Filter.tendsto_neg_atBot_atTop.comp tendsto_f₃_left).atTop_add tendsto_const_nhds
    exact Real.tendsto_exp_atTop.comp (h1.congr fun x ↦ by ring)
  have hlim := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp hexp).const_mul √2
  have hz : √2 * (Real.pi / 2) = z₂_ex3 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [z₂_ex3_def]; field_simp [sqrt_two_ne_zero']; rw [h2]
  rw [hz] at hlim
  exact hlim.congr fun _ ↦ by simp [z₃Fun_def]

theorem tendsto_z₃Fun_L₂ {y : ℝ} (hy : y ∈ Set.Ioi y₁_ex3) :
    (∀ x ∈ Set.Ioo x₁_ex3 x₂_ex3, pt x y ∈ domain₃) ∧
      Filter.Tendsto (fun x ↦ z₃Fun (pt x y)) (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) (𝓝 0) := by
  refine ⟨fun x hx ↦ by rw [mem_domain₃_iff, pt_zero, pt_one]; exact ⟨hx, hy⟩, ?_⟩
  have hsum : Filter.Tendsto (fun x ↦ -f₃ x - g₃ y + 1)
      (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) Filter.atBot := by
    have h1 : Filter.Tendsto (fun x ↦ -f₃ x + (-g₃ y + 1))
        (nhdsWithin x₂_ex3 (Set.Iio x₂_ex3)) Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_f₃_right).atBot_add tendsto_const_nhds
    exact h1.congr fun x ↦ by ring
  have hlim := ((Real.continuous_arctan.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp hsum)).const_mul √2)
  simpa [z₃Fun_def] using hlim

theorem tendsto_z₃Fun_L₃ {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    (∀ y ∈ Set.Ioi y₁_ex3, pt x y ∈ domain₃) ∧
      Filter.Tendsto (fun y ↦ z₃Fun (pt x y)) (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) (𝓝 0) := by
  refine ⟨fun y hy ↦ by rw [mem_domain₃_iff, pt_zero, pt_one]; exact ⟨hx, hy⟩, ?_⟩
  have hsum : Filter.Tendsto (fun y ↦ -f₃ x - g₃ y + 1)
      (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) Filter.atBot := by
    have h1 : Filter.Tendsto (fun y ↦ (-f₃ x + 1) + -g₃ y)
        (nhdsWithin y₁_ex3 (Set.Ioi y₁_ex3)) Filter.atBot :=
      tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp tendsto_g₃_right_y₁)
    exact h1.congr fun y ↦ by ring
  have hlim := ((Real.continuous_arctan.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp hsum)).const_mul √2)
  simpa [z₃Fun_def] using hlim

/-! ### Erratum 2: `y`-monotonicity and non-periodicity in `y` -/

theorem z₃Fun_strictMono_y {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    (∀ y ∈ Set.Ioi y₁_ex3, pt x y ∈ domain₃) ∧
      StrictMonoOn (fun y ↦ z₃Fun (pt x y)) (Set.Ioi y₁_ex3) := by
  refine ⟨fun y hy ↦ by rw [mem_domain₃_iff, pt_zero, pt_one]; exact ⟨hx, hy⟩,
    fun _ hy₁ _ hy₂ hlt ↦ ?_⟩
  simp only [z₃Fun_def, pt_zero, pt_one]
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (Real.exp_lt_exp.mpr
    (by linarith [strictAntiOn_g₃ hy₁ hy₂ hlt]))) sqrt_two_pos

theorem tendsto_z₃Fun_atTop_y {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    (∀ y ∈ Set.Ioi y₁_ex3, pt x y ∈ domain₃) ∧
      Filter.Tendsto (fun y ↦ z₃Fun (pt x y)) Filter.atTop
        (𝓝 (√2 * Real.arctan (Real.exp (-f₃ x + 1 / 2)))) := by
  refine ⟨fun y hy ↦ by rw [mem_domain₃_iff, pt_zero, pt_one]; exact ⟨hx, hy⟩, ?_⟩
  have hsum : Filter.Tendsto (fun y ↦ -f₃ x - g₃ y + 1) Filter.atTop (𝓝 (-f₃ x + 1 / 2)) := by
    have h := ((tendsto_const_nhds (x := -f₃ x)).sub tendsto_g₃_atTop).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show -f₃ x - 1 / 2 + 1 = -f₃ x + 1 / 2 by ring] at h
    exact h
  have hlim := (Real.continuous_arctan.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp hsum)).const_mul √2
  exact hlim.congr fun _ ↦ by simp [z₃Fun_def]

/-- **Non-periodicity in `y`**: for every `x ∈ (x₁_ex3, x₂_ex3)`, `y ↦ z₃Fun (pt x y)` is
strictly increasing on `(y₁_ex3, ∞)` and therefore cannot be periodic in `y` for any `T ≠ 0`. -/
theorem not_periodic_y_z₃Fun {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) {T : ℝ} (hT : T ≠ 0) :
    ¬ (∀ y > y₁_ex3, y + T > y₁_ex3 → z₃Fun (pt x (y + T)) = z₃Fun (pt x y)) := by
  intro hper
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · let y := y₁_ex3 + 1 - T
    have hy1 : y₁_ex3 < y := by linarith
    have hy2 : y₁_ex3 < y + T := by linarith
    exact ((z₃Fun_strictMono_y hx).2 hy2 hy1 (by linarith)).ne (hper y hy1 hy2)
  · let y := y₁_ex3 + 1
    have hy1 : y₁_ex3 < y := by linarith
    have hy2 : y₁_ex3 < y + T := by linarith
    exact ((z₃Fun_strictMono_y hx).2 hy1 hy2 (by linarith)).ne' (hper y hy1 hy2)

/-! ### Erratum 3: Monodromy obstruction around `(x₁_ex3, y₁_ex3)` -/

private def w₁₃ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z₂_ex3 - √2 * Real.arctan ((1 + u₃ (p 0)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0))))

private def w₃ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √2 * Real.arctan (Real.exp (-f₃ (p 0) + 1) *
    ((√(Real.exp 1) - (Real.tanh (p 1 / √2))⁻¹) /
      (Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1))))

private lemma one_sub_u₃_pos_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3) :
    0 < 1 - u₃ x := by
  have hlo : -(Real.pi / 2) < x / √2 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show -(Real.pi / 2) = -(Real.pi / √2) / √2 by
      field_simp [sqrt_two_ne_zero']; linarith]
    exact div_lt_div_of_pos_right hx.1 sqrt_two_pos
  exact sub_pos.mpr (u₃_lt_one_of_lt_x₂ hlo hx.2)

private lemma x_div_mem_of_ex3_strip {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3) :
    x / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, (div_lt_div_of_pos_right hx.2 sqrt_two_pos).trans x₂_div_sqrt_two_lt_pi_div_two⟩
  rw [show -(Real.pi / 2) = -(Real.pi / √2) / √2 by field_simp [sqrt_two_ne_zero']; linarith]
  exact div_lt_div_of_pos_right hx.1 sqrt_two_pos

private lemma w₁₃_eq_z₃Fun {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    w₁₃ p = z₃Fun p := by
  have hu := u₃_mem_Ioo hx
  have h1p : 0 < 1 + u₃ (p 0) := by linarith [hu.1]
  have h1m : 0 < 1 - u₃ (p 0) := by linarith [hu.2]
  have he : 0 < Real.exp (1 - g₃ (p 1)) := Real.exp_pos _
  have hpos : 0 < Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0)) / (1 + u₃ (p 0)) :=
    div_pos (mul_pos he h1m) h1p
  have hinv := Real.arctan_inv_of_pos hpos
  rw [inv_div] at hinv
  have hexp_f : Real.exp (-f₃ (p 0)) = (1 - u₃ (p 0)) / (1 + u₃ (p 0)) := by
    rw [f₃, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hu),
      show -(2 * (1 / 2 * Real.log ((1 + u₃ (p 0)) / (1 - u₃ (p 0))))) =
        Real.log (((1 + u₃ (p 0)) / (1 - u₃ (p 0)))⁻¹) by rw [Real.log_inv]; ring,
      Real.exp_log (inv_pos.mpr (div_pos h1p h1m)), inv_div]
  have hexp_sum : Real.exp (-f₃ (p 0) - g₃ (p 1) + 1) =
      Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0)) / (1 + u₃ (p 0)) := by
    rw [show -f₃ (p 0) - g₃ (p 1) + 1 = (1 - g₃ (p 1)) + (-f₃ (p 0)) by ring, Real.exp_add,
      hexp_f]; ring
  rw [w₁₃, hinv, z₃Fun_def, hexp_sum, z₂_ex3_def]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [sqrt_two_ne_zero']; rw [h2]; ring

private lemma u₃_reflect_x₁ {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3)
    (hx' : 2 * x₁_ex3 - x ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3) :
    (1 + u₃ (2 * x₁_ex3 - x)) / (1 - u₃ (2 * x₁_ex3 - x)) =
      -((1 + u₃ x) / (1 - u₃ x)) := by
  have hm := x_div_mem_of_ex3_strip hx
  have hm' := x_div_mem_of_ex3_strip hx'
  have hx1_m : x₁_ex3 / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_pi_div_two_lt_x₁_div_sqrt_two,
      (div_lt_div_of_pos_right x₁_ex3_lt_x₂_ex3 sqrt_two_pos).trans x₂_div_sqrt_two_lt_pi_div_two⟩
  set e := Real.exp (1 / 2)
  have he : e ≠ 0 := (Real.exp_pos _).ne'
  have hca : Real.cos (x₁_ex3 / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hx1_m).ne'
  have hcb : Real.cos (x / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hm).ne'
  have hcb' : Real.cos ((2 * x₁_ex3 - x) / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hm').ne'
  have hsa : Real.sin (x₁_ex3 / √2) = -e * Real.cos (x₁_ex3 / √2) := by
    have ht := tan_x₁_ex3_div
    rw [Real.tan_eq_sin_div_cos] at ht
    field_simp [hca] at ht ⊢; exact ht
  have halg : ∀ t : ℝ, Real.cos (t / √2) ≠ 0 →
      (1 + u₃ t) / (1 - u₃ t) =
        (Real.sin (t / √2) + e * Real.cos (t / √2)) /
          (e⁻¹ * Real.cos (t / √2) - Real.sin (t / √2)) := fun t hct ↦ by
    have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
    have hadd := Real.cosh_add_sinh (1 / 2 : ℝ)
    have hsub := Real.cosh_sub_sinh (1 / 2 : ℝ)
    dsimp only [e]
    rw [u₃, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos, ← Real.exp_neg]
    field_simp [hch, hct]
    rw [← hadd, ← hsub]; ring
  have h1m := one_sub_u₃_pos_of_Ioo hx
  have hden_b : e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2) ≠ 0 := by
    have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
    have hsub := Real.cosh_sub_sinh (1 / 2 : ℝ)
    intro h0; apply h1m.ne'
    rw [u₃, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
    field_simp [hch, hcb]
    dsimp only [e] at h0; rw [← Real.exp_neg] at h0
    have hEq : Real.cosh (1 / 2) * Real.cos (x / √2) -
        (Real.sin (x / √2) + Real.cos (x / √2) * Real.sinh (1 / 2)) =
        (Real.cosh (1 / 2) - Real.sinh (1 / 2)) * Real.cos (x / √2) - Real.sin (x / √2) := by ring
    rw [hEq, hsub, h0]; ring
  have hsin' : Real.sin ((2 * x₁_ex3 - x) / √2) =
      Real.sin (2 * (x₁_ex3 / √2)) * Real.cos (x / √2) -
        Real.cos (2 * (x₁_ex3 / √2)) * Real.sin (x / √2) := by
    rw [show (2 * x₁_ex3 - x) / √2 = 2 * (x₁_ex3 / √2) - x / √2 by ring, Real.sin_sub]
  have hcos' : Real.cos ((2 * x₁_ex3 - x) / √2) =
      Real.cos (2 * (x₁_ex3 / √2)) * Real.cos (x / √2) +
        Real.sin (2 * (x₁_ex3 / √2)) * Real.sin (x / √2) := by
    rw [show (2 * x₁_ex3 - x) / √2 = 2 * (x₁_ex3 / √2) - x / √2 by ring, Real.cos_sub]
  have hcos2a : Real.cos (2 * (x₁_ex3 / √2)) =
      Real.cos (x₁_ex3 / √2) ^ 2 - Real.sin (x₁_ex3 / √2) ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (x₁_ex3 / √2)]
  have hnum' : Real.sin ((2 * x₁_ex3 - x) / √2) + e * Real.cos ((2 * x₁_ex3 - x) / √2) =
      -(Real.cos (x₁_ex3 / √2) ^ 2 * (1 + e ^ 2) *
        (Real.sin (x / √2) + e * Real.cos (x / √2))) := by
    rw [hsin', hcos', Real.sin_two_mul, hcos2a, hsa]; ring
  have hden' : e⁻¹ * Real.cos ((2 * x₁_ex3 - x) / √2) - Real.sin ((2 * x₁_ex3 - x) / √2) =
      Real.cos (x₁_ex3 / √2) ^ 2 * (1 + e ^ 2) *
        (e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2)) := by
    rw [hsin', hcos', Real.sin_two_mul, hcos2a, hsa]; field_simp [he]; ring
  have hc2 : Real.cos (x₁_ex3 / √2) ^ 2 * (1 + e ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hca) (by positivity)
  rw [halg (2 * x₁_ex3 - x) hcb', halg x hcb, hnum', hden']
  field_simp [hc2, hden_b]

private lemma w₁₃_eq_reflect {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₁_ex3)
    (hx' : 2 * x₁_ex3 - p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    w₁₃ p = 2 * z₂_ex3 - z₃Fun (pt (2 * x₁_ex3 - p 0) (p 1)) := by
  have hx_strip : p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3 := ⟨hx.1, hx.2.trans x₁_ex3_lt_x₂_ex3⟩
  have hx'_strip : 2 * x₁_ex3 - p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3 :=
    ⟨neg_pi_div_sqrt_two_lt_x₁_ex3.trans hx'.1, hx'.2⟩
  have hrefl := u₃_reflect_x₁ hx_strip hx'_strip
  have hw := w₁₃_eq_z₃Fun (p := pt (2 * x₁_ex3 - p 0) (p 1)) (by simpa [pt_zero] using hx')
  simp only [w₁₃, pt_zero, pt_one] at hw ⊢
  rw [show (1 + u₃ (p 0)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0))) =
      -((1 + u₃ (2 * x₁_ex3 - p 0)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (2 * x₁_ex3 - p 0)))) by
    have h1 := (one_sub_u₃_pos_of_Ioo hx_strip).ne'
    have h2 := (one_sub_u₃_pos_of_Ioo hx'_strip).ne'
    have he := (Real.exp_pos (1 - g₃ (p 1))).ne'
    rw [show (1 + u₃ (p 0)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0))) =
        (Real.exp (1 - g₃ (p 1)))⁻¹ * ((1 + u₃ (p 0)) / (1 - u₃ (p 0))) by field_simp [h1, he],
      show (1 + u₃ (2 * x₁_ex3 - p 0)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (2 * x₁_ex3 - p 0))) =
        (Real.exp (1 - g₃ (p 1)))⁻¹ * ((1 + u₃ (2 * x₁_ex3 - p 0)) /
          (1 - u₃ (2 * x₁_ex3 - p 0))) by field_simp [h2, he],
      hrefl]; ring,
    Real.arctan_neg]
  linarith

private lemma w₃_eq_z₃Fun {p : EuclideanSpace ℝ (Fin 2)} (hy : p 1 ∈ Set.Ioi y₁_ex3) :
    w₃ p = z₃Fun p := by
  have hg := Real.exp_log (g₃Arg_pos_on_Ioi_y₁ hy)
  have harg : (√(Real.exp 1) - (Real.tanh (p 1 / √2))⁻¹) /
      (Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1)) = Real.exp (-g₃ (p 1)) := by
    rw [Real.exp_neg, g₃, hg, g₃Arg, inv_div]
  rw [w₃, harg, ← Real.exp_add, z₃Fun_def]; ring_nf

private lemma w₃_eq_reflect {p : EuclideanSpace ℝ (Fin 2)} (hy : p 1 ∈ Set.Ioo 0 y₁_ex3) :
    w₃ p = -z₃Fun (pt (p 0) (2 * y₁_ex3 - p 1)) := by
  have hy' : 2 * y₁_ex3 - p 1 ∈ Set.Ioi y₁_ex3 := by
    change y₁_ex3 < 2 * y₁_ex3 - p 1; linarith [hy.2]
  have hw := w₃_eq_z₃Fun (p := pt (p 0) (2 * y₁_ex3 - p 1)) (by simpa [pt_one] using hy')
  rw [← hw]
  simp only [w₃, pt_zero, pt_one]
  rw [← mul_neg, ← Real.arctan_neg]
  congr 2; rw [← mul_neg]; congr 1
  set e := Real.exp (1 / 2)
  have he : e ≠ 0 := (Real.exp_pos _).ne'
  have he1 : Real.exp 1 = e ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hsqe : √(Real.exp 1) = e := sqrt_exp_one
  have hchb_eq : Real.cosh (y₁_ex3 / √2) = e * Real.sinh (y₁_ex3 / √2) := by
    have ht := tanh_y₁_ex3_div
    rw [Real.tanh_eq_sinh_div_cosh, Real.exp_neg] at ht
    field_simp [(Real.cosh_pos _).ne', he] at ht ⊢; linear_combination -ht
  have hsht : Real.sinh (p 1 / √2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (div_pos hy.1 sqrt_two_pos)).ne'
  have hsht' : Real.sinh ((2 * y₁_ex3 - p 1) / √2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (div_pos (by linarith [hy.2, y₁_ex3_pos]) sqrt_two_pos)).ne'
  have hden1 : Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1) ≠ 0 :=
    (exp_one_mul_inv_tanh_sub_sqrt_pos hy.1).ne'
  rw [hsqe, he1] at hden1 ⊢
  simp_rw [Real.tanh_eq_sinh_div_cosh, inv_div] at hden1 ⊢
  have hden1' : e * Real.cosh (p 1 / √2) - Real.sinh (p 1 / √2) ≠ 0 := by
    intro h0; apply hden1; field_simp [hsht]; linear_combination e * h0
  have hsh' : Real.sinh ((2 * y₁_ex3 - p 1) / √2) =
      Real.sinh (2 * (y₁_ex3 / √2)) * Real.cosh (p 1 / √2) -
        Real.cosh (2 * (y₁_ex3 / √2)) * Real.sinh (p 1 / √2) := by
    rw [show (2 * y₁_ex3 - p 1) / √2 = 2 * (y₁_ex3 / √2) - p 1 / √2 by ring, Real.sinh_sub]
  have hch' : Real.cosh ((2 * y₁_ex3 - p 1) / √2) =
      Real.cosh (2 * (y₁_ex3 / √2)) * Real.cosh (p 1 / √2) -
        Real.sinh (2 * (y₁_ex3 / √2)) * Real.sinh (p 1 / √2) := by
    rw [show (2 * y₁_ex3 - p 1) / √2 = 2 * (y₁_ex3 / √2) - p 1 / √2 by ring, Real.cosh_sub]
  have hch2 : Real.cosh (2 * (y₁_ex3 / √2)) =
      Real.cosh (y₁_ex3 / √2) ^ 2 + Real.sinh (y₁_ex3 / √2) ^ 2 := by
    rw [Real.cosh_two_mul, show Real.cosh (y₁_ex3 / √2) ^ 2 + Real.sinh (y₁_ex3 / √2) ^ 2 =
      2 * Real.cosh (y₁_ex3 / √2) ^ 2 - 1 by
        linarith [Real.cosh_sq_sub_sinh_sq (y₁_ex3 / √2)]]
  set A := Real.sinh (y₁_ex3 / √2) ^ 2 * (e ^ 2 - 1)
  have hA : A ≠ 0 := by
    have hsb := (Real.sinh_pos_iff.mpr (div_pos y₁_ex3_pos sqrt_two_pos)).ne'
    have he2 : 1 < e ^ 2 := by rw [← he1]; exact Real.one_lt_exp_iff.mpr one_pos
    exact mul_ne_zero (pow_ne_zero 2 hsb) (sub_pos.mpr he2).ne'
  have hnum'_eq : e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) - Real.cosh ((2 * y₁_ex3 - p 1) / √2) =
      A * (Real.cosh (p 1 / √2) - e * Real.sinh (p 1 / √2)) := by
    rw [hsh', hch', Real.sinh_two_mul, hch2, hchb_eq]; dsimp only [A]; ring
  have hden'_eq : e ^ 2 * Real.cosh ((2 * y₁_ex3 - p 1) / √2) -
      e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) =
      A * (e * (e * Real.cosh (p 1 / √2) - Real.sinh (p 1 / √2))) := by
    rw [hsh', hch', Real.sinh_two_mul, hch2, hchb_eq]; dsimp only [A]; ring
  rw [show (e - Real.cosh (p 1 / √2) / Real.sinh (p 1 / √2)) /
      (e ^ 2 * (Real.cosh (p 1 / √2) / Real.sinh (p 1 / √2)) - e) =
      -(Real.cosh (p 1 / √2) - e * Real.sinh (p 1 / √2)) /
        (e * (e * Real.cosh (p 1 / √2) - Real.sinh (p 1 / √2))) by
    field_simp [hsht, he, hden1']; ring,
    show (e - Real.cosh ((2 * y₁_ex3 - p 1) / √2) / Real.sinh ((2 * y₁_ex3 - p 1) / √2)) /
      (e ^ 2 * (Real.cosh ((2 * y₁_ex3 - p 1) / √2) / Real.sinh ((2 * y₁_ex3 - p 1) / √2)) - e) =
      (e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) - Real.cosh ((2 * y₁_ex3 - p 1) / √2)) /
        (e ^ 2 * Real.cosh ((2 * y₁_ex3 - p 1) / √2) -
          e * Real.sinh ((2 * y₁_ex3 - p 1) / √2)) by
    have hden2' : e ^ 2 * Real.cosh ((2 * y₁_ex3 - p 1) / √2) -
        e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) ≠ 0 := by
      rw [hden'_eq]; exact mul_ne_zero hA (mul_ne_zero he hden1')
    field_simp [hsht', hden2'],
    hnum'_eq, hden'_eq, mul_div_mul_left _ _ hA, neg_div]

private lemma w₁₃_harmonicOnNhd (ε : ℝ)
    (hε1 : ε ≤ x₂_ex3 - x₁_ex3) (hε2 : ε ≤ x₁_ex3 + Real.pi / √2) :
    HarmonicOnNhd w₁₃
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Ioo (x₁_ex3 - ε) (x₁_ex3 + ε) ∧ p 1 ∈ Set.Ioi y₁_ex3} := by
  let U := {p : EuclideanSpace ℝ (Fin 2) |
    p 0 ∈ Set.Ioo (x₁_ex3 - ε) (x₁_ex3 + ε) ∧ p 1 ∈ Set.Ioi y₁_ex3}
  have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous)
  have hU_strip : ∀ p ∈ U, p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3 := fun p hp ↦
    ⟨by linarith [hp.1.1, hε2], by linarith [hp.1.2, hε1]⟩
  have hU_cd : ContDiffOn ℝ ∞ w₁₃ U := fun p hp ↦ by
    have hp0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt (x := p)
    have hp1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt (x := p)
    have hu_cd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ u₃ (q 0)) p :=
      ContDiffAt.comp (g := u₃) p (contDiffAt_u₃ (x_div_mem_of_ex3_strip (hU_strip p hp))) hp0
    have hg_cd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g₃ (q 1)) p :=
      ContDiffAt.comp (g := g₃) p (contDiffOn_g₃.contDiffAt (isOpen_Ioi.mem_nhds hp.2)) hp1
    have hnum_cd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 + u₃ (q 0)) p :=
      contDiffAt_const.add hu_cd
    have hden_cd : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 - g₃ (q 1)) * (1 - u₃ (q 0))) p :=
      (Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.sub hg_cd)).mul
        (contDiffAt_const.sub hu_cd)
    have hden_ne : Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0)) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (one_sub_u₃_pos_of_Ioo (hU_strip p hp)).ne'
    exact (contDiffAt_const.sub (contDiffAt_const.mul
      (Real.contDiff_arctan.contDiffAt.comp p (hnum_cd.div hden_cd hden_ne)))).contDiffWithinAt
  refine harmonicOnNhd_of_contDiffOn_of_eq_zero_coord_ne hU hU_cd 0 x₁_ex3 fun p hp hne ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let Φ := planeAffineIso (-1) 1 (by norm_num) (by norm_num) false (pt (2 * x₁_ex3) 0)
    have hΦ : ∀ q, Φ q = pt (2 * x₁_ex3 - q 0) (q 1) := fun q ↦ by
      simp only [Φ, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
    let V := U ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 < x₁_ex3}
    have hV : IsOpen V := hU.inter (isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous)
    have hV_sub : V ⊆ Φ ⁻¹' domain₃ := fun q hq ↦ by
      have hqlt : q 0 < x₁_ex3 := hq.2
      rw [Set.mem_preimage, hΦ, mem_domain₃_iff, pt_zero, pt_one]
      exact ⟨⟨by linarith, by linarith [hq.1.1.1, hε1]⟩, hq.1.2⟩
    have hev : (fun q ↦ 2 * z₂_ex3 + (-1 : ℝ) * z₃Fun (Φ q)) =ᶠ[𝓝 p] w₁₃ := by
      filter_upwards [hV.mem_nhds ⟨hp, hlt⟩] with q hq
      have hqlt : q 0 < x₁_ex3 := hq.2
      rw [hΦ, w₁₃_eq_reflect ⟨(hU_strip q hq.1).1, hqlt⟩
        ⟨by linarith, by linarith [hq.1.1.1, hε1]⟩]
      ring
    exact (harmonicAt_congr_nhds hev).1
      (harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φ (2 * z₂_ex3) (-1) p (hV_sub ⟨hp, hlt⟩))
  · have hev : z₃Fun =ᶠ[𝓝 p] w₁₃ := by
      filter_upwards [(hU.inter (isOpen_Ioi.preimage
        (EuclideanSpace.proj 0).continuous)).mem_nhds ⟨hp, hgt⟩] with q hq
      have hqgt : x₁_ex3 < q 0 := hq.2
      exact (w₁₃_eq_z₃Fun ⟨hqgt, (hU_strip q hq.1).2⟩).symm
    exact (harmonicAt_congr_nhds hev).1
      (harmonicOnNhd_z₃Fun p ⟨⟨hgt, (hU_strip p hp).2⟩, hp.2⟩)

private lemma w₃_harmonicOnNhd :
    HarmonicOnNhd w₃
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 ∧ p 1 ∈ Set.Ioo 0 (2 * y₁_ex3)} := by
  let U := {p : EuclideanSpace ℝ (Fin 2) |
    p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 ∧ p 1 ∈ Set.Ioo 0 (2 * y₁_ex3)}
  have hU : IsOpen U := isOpen_rect_Ioo
  have hU_cd : ContDiffOn ℝ ∞ w₃ U := fun p hp ↦ by
    have hp0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt (x := p)
    have hp1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt (x := p)
    have hf_cd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ f₃ (q 0)) p :=
      ContDiffAt.comp (g := f₃) p (contDiffOn_f₃.contDiffAt (isOpen_Ioo.mem_nhds hp.1)) hp0
    have hv_cd : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (Real.tanh (q 1 / √2))⁻¹) p :=
      ContDiffAt.comp (g := fun t ↦ (Real.tanh (t / √2))⁻¹) p
        (contDiffAt_inv_tanh (n := ∞) hp.2.1) hp1
    have hnum_cd : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ √(Real.exp 1) - (Real.tanh (q 1 / √2))⁻¹) p :=
      contDiffAt_const.sub hv_cd
    have hden_cd : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp 1 * (Real.tanh (q 1 / √2))⁻¹ - √(Real.exp 1)) p :=
      (contDiffAt_const.mul hv_cd).sub contDiffAt_const
    have hden_ne := (exp_one_mul_inv_tanh_sub_sqrt_pos hp.2.1).ne'
    exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p
      ((Real.contDiff_exp.contDiffAt.comp p (hf_cd.neg.add contDiffAt_const)).mul
        (hnum_cd.div hden_cd hden_ne)))).contDiffWithinAt
  refine harmonicOnNhd_of_contDiffOn_of_eq_zero_coord_ne hU hU_cd 1 y₁_ex3 fun p hp hne ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let Φ := planeAffineIso 1 (-1) (by norm_num) (by norm_num) false (pt 0 (2 * y₁_ex3))
    have hΦ : ∀ q, Φ q = pt (q 0) (2 * y₁_ex3 - q 1) := fun q ↦ by
      simp only [Φ, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
    let V := U ∩ {q : EuclideanSpace ℝ (Fin 2) | q 1 < y₁_ex3}
    have hV : IsOpen V := hU.inter (isOpen_Iio.preimage (EuclideanSpace.proj 1).continuous)
    have hV_sub : V ⊆ Φ ⁻¹' domain₃ := fun q hq ↦ by
      have hqlt : q 1 < y₁_ex3 := hq.2
      rw [Set.mem_preimage, hΦ, mem_domain₃_iff, pt_zero, pt_one]
      exact ⟨hq.1.1, by change y₁_ex3 < 2 * y₁_ex3 - q 1; linarith⟩
    have hev : (fun q ↦ 0 + (-1 : ℝ) * z₃Fun (Φ q)) =ᶠ[𝓝 p] w₃ := by
      filter_upwards [hV.mem_nhds ⟨hp, hlt⟩] with q hq
      have hqlt : q 1 < y₁_ex3 := hq.2
      rw [hΦ, w₃_eq_reflect ⟨hq.1.2.1, hqlt⟩]; ring
    exact (harmonicAt_congr_nhds hev).1
      (harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φ 0 (-1) p (hV_sub ⟨hp, hlt⟩))
  · have hev : z₃Fun =ᶠ[𝓝 p] w₃ := by
      filter_upwards [(hU.inter (isOpen_Ioi.preimage
        (EuclideanSpace.proj 1).continuous)).mem_nhds ⟨hp, hgt⟩] with q hq
      have hqgt : y₁_ex3 < q 1 := hq.2
      exact (w₃_eq_z₃Fun hqgt).symm
    exact (harmonicAt_congr_nhds hev).1 (harmonicOnNhd_z₃Fun p ⟨hp.1, hgt⟩)

private lemma mem_ball_pt_coords {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp : p ∈ Metric.ball c r) : |p 0 - c 0| < r ∧ |p 1 - c 1| < r := by
  have hdist : ‖p - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have h0 : |p 0 - c 0| ≤ ‖p - c‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - c) (0 : Fin 2)
  have h1 : |p 1 - c 1| ≤ ‖p - c‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - c) (1 : Fin 2)
  exact ⟨h0.trans_lt hdist, h1.trans_lt hdist⟩

/-- **Monodromy obstruction around `(x₁_ex3, y₁_ex3)`**: analytic continuation around
`(x₁_ex3, y₁_ex3)` across `L₁` and `L₃` produces a monodromy jump `4 * z₂_ex3 ≠ 0`, so there is
no discrete set `S ⊆ ℝ²` and harmonic function `u` on `ℝ² \ S` agreeing with `z₃Fun` on
`domain₃ \ S`. -/
theorem not_exists_global_harmonic_graph_sigma₃ :
    ¬ ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsDiscrete S ∧ HarmonicOnNhd u Sᶜ ∧ Set.EqOn u z₃Fun (domain₃ \ S) := by
  rintro ⟨S, u, hSd, hu, hagree⟩
  obtain ⟨S', hS'c, hS'd, hu', hagree'⟩ := reduce_isDiscrete_harmonic
    isOpen_domain₃ hSd hu contDiffOn_z₃Fun.continuousOn hagree
  let ε := min (min (x₂_ex3 - x₁_ex3) (x₁_ex3 + Real.pi / √2)) y₁_ex3
  have hε0 : 0 < ε := lt_min (lt_min (sub_pos.mpr x₁_ex3_lt_x₂_ex3)
    (by linarith [neg_pi_div_sqrt_two_lt_x₁_ex3])) y₁_ex3_pos
  have hε1 : ε ≤ x₂_ex3 - x₁_ex3 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ x₁_ex3 + Real.pi / √2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ y₁_ex3 := min_le_right _ _
  let Q₄ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo x₁_ex3 (x₁_ex3 + ε) ∧ p 1 ∈ Set.Ioo y₁_ex3 (y₁_ex3 + ε)}
  let Q₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (x₁_ex3 - ε) x₁_ex3 ∧ p 1 ∈ Set.Ioo y₁_ex3 (y₁_ex3 + ε)}
  let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo x₁_ex3 (x₁_ex3 + ε) ∧ p 1 ∈ Set.Ioo (y₁_ex3 - ε) y₁_ex3}
  let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (x₁_ex3 - ε) x₁_ex3 ∧ p 1 ∈ Set.Ioo (y₁_ex3 - ε) y₁_ex3}
  have hQ₄_dom : Q₄ ⊆ domain₃ := fun p hp ↦ ⟨⟨hp.1.1, by linarith [hp.1.2, hε1]⟩, hp.2.1⟩
  have hu_Q₄ : Set.EqOn u z₃Fun (Q₄ \ S') := fun _ hp ↦ hagree' ⟨hQ₄_dom hp.1, hp.2⟩
  let B₁ := Metric.ball (pt x₁_ex3 (y₁_ex3 + ε / 2)) (ε / 2)
  let B₃ := Metric.ball (pt (x₁_ex3 + ε / 2) y₁_ex3) (ε / 2)
  have hB₁_mem : ∀ p ∈ B₁, p 0 ∈ Set.Ioo (x₁_ex3 - ε) (x₁_ex3 + ε) ∧
      p 1 ∈ Set.Ioo y₁_ex3 (y₁_ex3 + ε) := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := mem_ball_pt_coords hp; rw [pt_zero] at h0; rw [pt_one] at h1
    rw [abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB₃_mem : ∀ p ∈ B₃, p 0 ∈ Set.Ioo x₁_ex3 (x₁_ex3 + ε) ∧
      p 1 ∈ Set.Ioo (y₁_ex3 - ε) (y₁_ex3 + ε) := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := mem_ball_pt_coords hp; rw [pt_zero] at h0; rw [pt_one] at h1
    rw [abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hw₁₃_B₁ : HarmonicOnNhd w₁₃ B₁ := (w₁₃_harmonicOnNhd ε hε1 hε2).mono fun p hp ↦
    ⟨(hB₁_mem p hp).1, (hB₁_mem p hp).2.1⟩
  have hw₃_B₃ : HarmonicOnNhd w₃ B₃ := w₃_harmonicOnNhd.mono fun p hp ↦
    ⟨⟨(hB₃_mem p hp).1.1, by linarith [(hB₃_mem p hp).1.2, hε1]⟩,
      ⟨by linarith [(hB₃_mem p hp).2.1, hε3], by linarith [(hB₃_mem p hp).2.2, hε3]⟩⟩
  have hB₁_rad : ∀ t : ℝ, |t| < ε / 2 → pt (x₁_ex3 + t) (y₁_ex3 + ε / 2) ∈ B₁ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : pt (x₁_ex3 + t) (y₁_ex3 + ε / 2) - pt x₁_ex3 (y₁_ex3 + ε / 2) =
        t • EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp
    have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
    simpa [hsub, norm_smul, hnorm] using ht
  have hB₃_rad : ∀ t : ℝ, |t| < ε / 2 → pt (x₁_ex3 + ε / 2) (y₁_ex3 + t) ∈ B₃ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : pt (x₁_ex3 + ε / 2) (y₁_ex3 + t) - pt (x₁_ex3 + ε / 2) y₁_ex3 =
        t • EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp
    have hnorm : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
    simpa [hsub, norm_smul, hnorm] using ht
  let Φx := planeAffineIso (-1) 1 (by norm_num) (by norm_num) false (pt (2 * x₁_ex3) 0)
  let Φy := planeAffineIso 1 (-1) (by norm_num) (by norm_num) false (pt 0 (2 * y₁_ex3))
  let Φxy := planeAffineIso (-1) (-1) (by norm_num) (by norm_num) false
    (pt (2 * x₁_ex3) (2 * y₁_ex3))
  have hΦx : ∀ p, Φx p = pt (2 * x₁_ex3 - p 0) (p 1) := fun p ↦ by
    simp only [Φx, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  have hΦy : ∀ p, Φy p = pt (p 0) (2 * y₁_ex3 - p 1) := fun p ↦ by
    simp only [Φy, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  have hΦxy : ∀ p, Φxy p = pt (2 * x₁_ex3 - p 0) (2 * y₁_ex3 - p 1) := fun p ↦ by
    simp only [Φxy, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp <;> ring
  have hQ₃_sub : Q₃ ⊆ Φx ⁻¹' domain₃ := fun p hp ↦ by
    rw [Set.mem_preimage, hΦx, mem_domain₃_iff, pt_zero, pt_one]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1, hε1]⟩, hp.2.1⟩
  have hQ₁_sub : Q₁ ⊆ Φy ⁻¹' domain₃ := fun p hp ↦ by
    rw [Set.mem_preimage, hΦy, mem_domain₃_iff, pt_zero, pt_one, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨⟨hp.1.1, by linarith [hp.1.2, hε1]⟩, by linarith [hp.2.2]⟩
  have hQ₂_sub : Q₂ ⊆ Φxy ⁻¹' domain₃ := fun p hp ↦ by
    rw [Set.mem_preimage, hΦxy, mem_domain₃_iff, pt_zero, pt_one, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1, hε1]⟩, by linarith [hp.2.2]⟩
  let f₃_q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 2 * z₂_ex3 + (-1 : ℝ) * z₃Fun (Φx p)
  let f₁_q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 0 + (-1 : ℝ) * z₃Fun (Φy p)
  let f₂_a : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -2 * z₂_ex3 + (1 : ℝ) * z₃Fun (Φxy p)
  let f₂_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 2 * z₂_ex3 + (1 : ℝ) * z₃Fun (Φxy p)
  have hu_Q₃ : Set.EqOn u f₃_q (Q₃ \ S') := analytic_continue_across_ball hS'c hS'd hu'
    Metric.isOpen_ball (convex_ball _ _) hw₁₃_B₁ isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φx (2 * z₂_ex3) (-1)).mono hQ₃_sub)
    (Metric.isOpen_ball.inter
      ((isOpen_Ioi (a := x₁_ex3)).preimage (EuclideanSpace.proj 0).continuous))
    ⟨pt (x₁_ex3 + ε / 4) (y₁_ex3 + ε / 2),
      hB₁_rad (ε / 4) (by rw [abs_of_pos (by positivity)]; linarith), by simp; linarith⟩
    Set.inter_subset_left
    (fun p hp ↦ by
      have hm := hB₁_mem p hp.1; have hgt : x₁_ex3 < p 0 := hp.2
      exact ⟨⟨hgt, hm.1.2⟩, hm.2⟩)
    (Metric.isOpen_ball.inter
      ((isOpen_Iio (a := x₁_ex3)).preimage (EuclideanSpace.proj 0).continuous))
    ⟨pt (x₁_ex3 - ε / 4) (y₁_ex3 + ε / 2),
      by rw [show x₁_ex3 - ε / 4 = x₁_ex3 + -(ε / 4) by ring]
         exact hB₁_rad (-(ε / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith),
      by simp; linarith⟩
    Set.inter_subset_left
    (fun p hp ↦ by
      have hm := hB₁_mem p hp.1; have hlt : p 0 < x₁_ex3 := hp.2
      exact ⟨⟨hm.1.1, hlt⟩, hm.2⟩)
    (fun p hp ↦ w₁₃_eq_z₃Fun ⟨hp.2, by linarith [(hB₁_mem p hp.1).1.2, hε1]⟩)
    (fun p hp ↦ by
      have hm := hB₁_mem p hp.1; have hplt : p 0 < x₁_ex3 := hp.2
      rw [w₁₃_eq_reflect ⟨by linarith [hm.1.1, hε2], hplt⟩
        ⟨by linarith, by linarith [hm.1.1, hε1]⟩, ← hΦx]
      simp [f₃_q]; ring)
    hu_Q₄
  have hu_Q₁ : Set.EqOn u f₁_q (Q₁ \ S') := analytic_continue_across_ball hS'c hS'd hu'
    Metric.isOpen_ball (convex_ball _ _) hw₃_B₃ isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φy 0 (-1)).mono hQ₁_sub)
    (Metric.isOpen_ball.inter
      ((isOpen_Ioi (a := y₁_ex3)).preimage (EuclideanSpace.proj 1).continuous))
    ⟨pt (x₁_ex3 + ε / 2) (y₁_ex3 + ε / 4),
      hB₃_rad (ε / 4) (by rw [abs_of_pos (by positivity)]; linarith), by simp; linarith⟩
    Set.inter_subset_left
    (fun p hp ↦ by
      have hm := hB₃_mem p hp.1; have hgt : y₁_ex3 < p 1 := hp.2
      exact ⟨hm.1, ⟨hgt, hm.2.2⟩⟩)
    (Metric.isOpen_ball.inter
      ((isOpen_Iio (a := y₁_ex3)).preimage (EuclideanSpace.proj 1).continuous))
    ⟨pt (x₁_ex3 + ε / 2) (y₁_ex3 - ε / 4),
      by rw [show y₁_ex3 - ε / 4 = y₁_ex3 + -(ε / 4) by ring]
         exact hB₃_rad (-(ε / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith),
      by simp; linarith⟩
    Set.inter_subset_left
    (fun p hp ↦ by
      have hm := hB₃_mem p hp.1; have hlt : p 1 < y₁_ex3 := hp.2
      exact ⟨hm.1, ⟨hm.2.1, hlt⟩⟩)
    (fun _ hp ↦ w₃_eq_z₃Fun hp.2)
    (fun p hp ↦ by
      have hm := hB₃_mem p hp.1; have hplt : p 1 < y₁_ex3 := hp.2
      rw [w₃_eq_reflect ⟨by linarith [hm.2.1, hε3], hplt⟩, ← hΦy]
      simp [f₁_q])
    hu_Q₄
  have hu_Q₂_a : Set.EqOn u f₂_a (Q₂ \ S') := analytic_continue_across_ball hS'c hS'd hu'
    (Metric.isOpen_ball.preimage Φy.continuous)
    ((convex_ball _ _).affine_preimage Φy.toAffineMap)
    (harmonicOnNhd_affine_combo hw₁₃_B₁ Φy 0 (-1))
    isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φxy (-2 * z₂_ex3) 1).mono hQ₂_sub)
    ((Metric.isOpen_ball.inter
      ((isOpen_Ioi (a := x₁_ex3)).preimage (EuclideanSpace.proj 0).continuous)).preimage
      Φy.continuous)
    ⟨Φy.symm (pt (x₁_ex3 + ε / 4) (y₁_ex3 + ε / 2)), by
      simp only [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply, Set.mem_inter_iff]
      exact ⟨hB₁_rad (ε / 4) (by rw [abs_of_pos (by positivity)]; linarith), by simp; linarith⟩⟩
    (Set.preimage_mono Set.inter_subset_left)
    (fun p hp ↦ by
      have hm := hB₁_mem (Φy p) hp.1; rw [hΦy, pt_zero, pt_one] at hm
      have hgt : x₁_ex3 < (Φy p) 0 := hp.2; rw [hΦy, pt_zero] at hgt
      exact ⟨⟨hgt, hm.1.2⟩, ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩⟩)
    ((Metric.isOpen_ball.inter
      ((isOpen_Iio (a := x₁_ex3)).preimage (EuclideanSpace.proj 0).continuous)).preimage
      Φy.continuous)
    ⟨Φy.symm (pt (x₁_ex3 - ε / 4) (y₁_ex3 + ε / 2)), by
      simp only [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply, Set.mem_inter_iff]
      refine ⟨?_, by simp; linarith⟩
      rw [show x₁_ex3 - ε / 4 = x₁_ex3 + -(ε / 4) by ring]
      exact hB₁_rad (-(ε / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)⟩
    (Set.preimage_mono Set.inter_subset_left)
    (fun p hp ↦ by
      have hm := hB₁_mem (Φy p) hp.1; rw [hΦy, pt_zero, pt_one] at hm
      have hlt : (Φy p) 0 < x₁_ex3 := hp.2; rw [hΦy, pt_zero] at hlt
      exact ⟨⟨hm.1.1, hlt⟩, ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩⟩)
    (fun p hp ↦ by
      have hm := hB₁_mem (Φy p) hp.1; have hgt : x₁_ex3 < (Φy p) 0 := hp.2
      rw [zero_add, neg_one_mul, w₁₃_eq_z₃Fun ⟨hgt, by linarith [hm.1.2, hε1]⟩]
      simp [f₁_q])
    (fun p hp ↦ by
      have hm := hB₁_mem (Φy p) hp.1; have hlt : (Φy p) 0 < x₁_ex3 := hp.2
      rw [zero_add, neg_one_mul,
        w₁₃_eq_reflect ⟨by linarith [hm.1.1, hε2], hlt⟩
          ⟨by linarith, by linarith [hm.1.1, hε1]⟩,
        hΦy, pt_zero, pt_one]
      simp [f₂_a, hΦxy]; ring)
    hu_Q₁
  have hu_Q₂_b : Set.EqOn u f₂_b (Q₂ \ S') := analytic_continue_across_ball hS'c hS'd hu'
    (Metric.isOpen_ball.preimage Φx.continuous)
    ((convex_ball _ _).affine_preimage Φx.toAffineMap)
    (harmonicOnNhd_affine_combo hw₃_B₃ Φx (2 * z₂_ex3) (-1))
    isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φxy (2 * z₂_ex3) 1).mono hQ₂_sub)
    ((Metric.isOpen_ball.inter
      ((isOpen_Ioi (a := y₁_ex3)).preimage (EuclideanSpace.proj 1).continuous)).preimage
      Φx.continuous)
    ⟨Φx.symm (pt (x₁_ex3 + ε / 2) (y₁_ex3 + ε / 4)), by
      simp only [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply, Set.mem_inter_iff]
      exact ⟨hB₃_rad (ε / 4) (by rw [abs_of_pos (by positivity)]; linarith), by simp; linarith⟩⟩
    (Set.preimage_mono Set.inter_subset_left)
    (fun p hp ↦ by
      have hm := hB₃_mem (Φx p) hp.1; rw [hΦx, pt_zero, pt_one] at hm
      have hgt : y₁_ex3 < (Φx p) 1 := hp.2; rw [hΦx, pt_one] at hgt
      exact ⟨⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩, ⟨hgt, hm.2.2⟩⟩)
    ((Metric.isOpen_ball.inter
      ((isOpen_Iio (a := y₁_ex3)).preimage (EuclideanSpace.proj 1).continuous)).preimage
      Φx.continuous)
    ⟨Φx.symm (pt (x₁_ex3 + ε / 2) (y₁_ex3 - ε / 4)), by
      simp only [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply, Set.mem_inter_iff]
      refine ⟨?_, by simp; linarith⟩
      rw [show y₁_ex3 - ε / 4 = y₁_ex3 + -(ε / 4) by ring]
      exact hB₃_rad (-(ε / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)⟩
    (Set.preimage_mono Set.inter_subset_left)
    (fun p hp ↦ by
      have hm := hB₃_mem (Φx p) hp.1; rw [hΦx, pt_zero, pt_one] at hm
      have hlt : (Φx p) 1 < y₁_ex3 := hp.2; rw [hΦx, pt_one] at hlt
      exact ⟨⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩, ⟨hm.2.1, hlt⟩⟩)
    (fun p hp ↦ by
      have hm := hB₃_mem (Φx p) hp.1; have hgt : y₁_ex3 < (Φx p) 1 := hp.2
      rw [w₃_eq_z₃Fun hgt])
    (fun p hp ↦ by
      have hm := hB₃_mem (Φx p) hp.1; have hlt : (Φx p) 1 < y₁_ex3 := hp.2
      rw [w₃_eq_reflect ⟨by linarith [hm.2.1, hε3], hlt⟩, hΦx, pt_zero, pt_one]
      simp [f₂_b, hΦxy])
    hu_Q₃
  obtain ⟨q, hqQ₂, hqS'⟩ := exists_mem_diff_of_open_nonempty hS'd (isOpen_rect_Ioo : IsOpen Q₂)
    ⟨pt (x₁_ex3 - ε / 2) (y₁_ex3 - ε / 2), by
      simp only [Set.mem_ofPred_eq, pt_zero, pt_one, Set.mem_Ioo]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have ha := hu_Q₂_a ⟨hqQ₂, hqS'⟩
  have hb := hu_Q₂_b ⟨hqQ₂, hqS'⟩
  have hz_eq : -2 * z₂_ex3 + (1 : ℝ) * z₃Fun (Φxy q) = 2 * z₂_ex3 + (1 : ℝ) * z₃Fun (Φxy q) :=
    ha.symm.trans hb
  linarith [z₂_ex3_pos]

end ExampleThree

end Papers.arxiv_2605_13033

end

end

