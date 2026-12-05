module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi, Felipe Lara, "Weakly
   Quasar-Convex Optimization", arXiv:2610.10927, https://arxiv.org/abs/2610.10927v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi and Felipe Lara,
"Weakly Quasar-Convex Optimization", arXiv:2610.10927 (v1),
https://arxiv.org/abs/2610.10927v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_10927/README.md.
-/

public import Papers.arxiv_2610_10927.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Separation Examples and Proximal Point Witness for Weakly Quasar-Convex Optimization

Explicit one-dimensional and planar separation examples demonstrating that weakly quasar-convex
functions strictly contain the union of weakly convex and quasar-convex functions, together with a
continuously differentiable radial function and a planar composite objective satisfying local
quadratic growth with `μ > ρ` for the proximal point method.

## Main declarations

- `NonsmoothOptimization.sexticWQCExample`, `NonsmoothOptimization.sexticWQCExample_nonneg`,
  `NonsmoothOptimization.argminUniv_sexticWQCExample`,
  `NonsmoothOptimization.tendsto_sexticWQCExample_atTop`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_sexticWQCExample`,
  `NonsmoothOptimization.not_isQuasarConvex_sexticWQCExample`
- `NonsmoothOptimization.cuspAngularProfile`,
  `NonsmoothOptimization.not_isWeaklyConvexOn_cuspAngularProfile`,
  `NonsmoothOptimization.strictlyLargeCone`, `NonsmoothOptimization.convex_strictlyLargeCone`,
  `NonsmoothOptimization.isClosed_strictlyLargeCone`,
  `NonsmoothOptimization.zero_mem_strictlyLargeCone`
- `NonsmoothOptimization.strictlyLargeExample`,
  `NonsmoothOptimization.argminOn_strictlyLargeExample`,
  `NonsmoothOptimization.continuousAt_strictlyLargeExample_zero`,
  `NonsmoothOptimization.continuousOn_strictlyLargeExample`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_isWeaklyConvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_quasiconvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_isStarQuasiconvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_isQuasarConvexOn_strictlyLargeExample`
- `NonsmoothOptimization.radialQGExample`, `NonsmoothOptimization.radialQGExampleDeriv`,
  `NonsmoothOptimization.contDiff_radialQGExample`,
  `NonsmoothOptimization.argminUniv_radialQGExample`,
  `NonsmoothOptimization.radialQGExample_ge_one_of_abs_ge_one`,
  `NonsmoothOptimization.isWeaklyConvex_radialQGExample`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_radialQGExample`,
  `NonsmoothOptimization.hasLocalQuadraticGrowth_radialQGExample`,
  `NonsmoothOptimization.not_quasiconvexOn_radialQGExample`,
  `NonsmoothOptimization.not_isStarQuasiconvex_radialQGExample`,
  `NonsmoothOptimization.not_isQuasarConvex_radialQGExample`
- `NonsmoothOptimization.sectorA`, `NonsmoothOptimization.sectorB`, `NonsmoothOptimization.sectorC`,
  `NonsmoothOptimization.sectorD`, `NonsmoothOptimization.strictlyLargeCone_union_sectors`,
  `NonsmoothOptimization.sectorA_union_sectors`, `NonsmoothOptimization.ppmApplicationExample`,
  `NonsmoothOptimization.continuous_ppmApplicationExample`,
  `NonsmoothOptimization.lowerSemicontinuous_coe_ppmApplicationExample`,
  `NonsmoothOptimization.isProper_coe_ppmApplicationExample`,
  `NonsmoothOptimization.argminUniv_ppmApplicationExample`,
  `NonsmoothOptimization.hasLocalQuadraticGrowth_ppmApplicationExample`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_ppmApplicationExample`,
  `NonsmoothOptimization.not_isWeaklyConvex_ppmApplicationExample`,
  `NonsmoothOptimization.not_quasiconvexOn_ppmApplicationExample`,
  `NonsmoothOptimization.not_isStarQuasiconvex_ppmApplicationExample`,
  `NonsmoothOptimization.not_isQuasarConvex_ppmApplicationExample`,
  `NonsmoothOptimization.exists_nonzero_ppmApplicationExample_lt_one`

## Source correspondence

Read against `arXiv:2610.10927v1`:
- `\label{example:02}`: `NonsmoothOptimization.sexticWQCExample`,
  `NonsmoothOptimization.sexticWQCExample_nonneg`,
  `NonsmoothOptimization.argminUniv_sexticWQCExample`,
  `NonsmoothOptimization.tendsto_sexticWQCExample_atTop`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_sexticWQCExample`,
  `NonsmoothOptimization.not_isQuasarConvex_sexticWQCExample`
- `\label{exam:large}`: `NonsmoothOptimization.cuspAngularProfile`,
  `NonsmoothOptimization.not_isWeaklyConvexOn_cuspAngularProfile`,
  `NonsmoothOptimization.strictlyLargeCone`, `NonsmoothOptimization.strictlyLargeExample`,
  `NonsmoothOptimization.argminOn_strictlyLargeExample`,
  `NonsmoothOptimization.continuousAt_strictlyLargeExample_zero`,
  `NonsmoothOptimization.continuousOn_strictlyLargeExample`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_isWeaklyConvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_quasiconvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_isStarQuasiconvexOn_strictlyLargeExample`,
  `NonsmoothOptimization.not_isQuasarConvexOn_strictlyLargeExample`
- `\label{exam:qg-radial}`, `\label{eq:phi-def}`: `NonsmoothOptimization.radialQGExample`,
  `NonsmoothOptimization.radialQGExampleDeriv`,
  `NonsmoothOptimization.contDiff_radialQGExample`,
  `NonsmoothOptimization.argminUniv_radialQGExample`,
  `NonsmoothOptimization.radialQGExample_ge_one_of_abs_ge_one`,
  `NonsmoothOptimization.isWeaklyConvex_radialQGExample`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_radialQGExample`,
  `NonsmoothOptimization.hasLocalQuadraticGrowth_radialQGExample`,
  `NonsmoothOptimization.not_quasiconvexOn_radialQGExample`,
  `NonsmoothOptimization.not_isStarQuasiconvex_radialQGExample`,
  `NonsmoothOptimization.not_isQuasarConvex_radialQGExample`
- `\label{exam:qg-application}`: `NonsmoothOptimization.sectorA`,
  `NonsmoothOptimization.sectorB`, `NonsmoothOptimization.sectorC`,
  `NonsmoothOptimization.sectorD`, `NonsmoothOptimization.strictlyLargeCone_union_sectors`,
  `NonsmoothOptimization.sectorA_union_sectors`, `NonsmoothOptimization.ppmApplicationExample`,
  `NonsmoothOptimization.ppmApplicationExample_of_mem_strictlyLargeCone`,
  `NonsmoothOptimization.ppmApplicationExample_of_mem_sectorB`,
  `NonsmoothOptimization.ppmApplicationExample_of_mem_sectorC`,
  `NonsmoothOptimization.ppmApplicationExample_of_mem_sectorD`,
  `NonsmoothOptimization.continuous_ppmApplicationExample`,
  `NonsmoothOptimization.lowerSemicontinuous_coe_ppmApplicationExample`,
  `NonsmoothOptimization.isProper_coe_ppmApplicationExample`,
  `NonsmoothOptimization.argminUniv_ppmApplicationExample`,
  `NonsmoothOptimization.hasLocalQuadraticGrowth_ppmApplicationExample`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_ppmApplicationExample`,
  `NonsmoothOptimization.not_isWeaklyConvex_ppmApplicationExample`,
  `NonsmoothOptimization.not_quasiconvexOn_ppmApplicationExample`,
  `NonsmoothOptimization.not_isStarQuasiconvex_ppmApplicationExample`,
  `NonsmoothOptimization.not_isQuasarConvex_ppmApplicationExample`,
  `NonsmoothOptimization.exists_nonzero_ppmApplicationExample_lt_one`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace NonsmoothOptimization

/-! ### One-Dimensional Sextic Weakly Quasar-Convex Separation Witness -/

section SexticExample

/-- Sextic polynomial `x ^ 6 - 2 * x ^ 4 + (11 / 10) * x ^ 2` witnessing that
`(5 / 2, 1 / 2)`-weak quasar-convexity does not imply quasar-convexity for any `γ ∈ (0, 1]`. -/
noncomputable def sexticWQCExample (x : ℝ) : ℝ := x ^ 6 - 2 * x ^ 4 + (11 / 10 : ℝ) * x ^ 2

theorem sexticWQCExample_def (x : ℝ) :
    sexticWQCExample x = x ^ 6 - 2 * x ^ 4 + (11 / 10 : ℝ) * x ^ 2 := rfl

@[simp] theorem sexticWQCExample_zero : sexticWQCExample 0 = 0 := by
  rw [sexticWQCExample_def]; norm_num

/-- Factored form `sexticWQCExample x = x ^ 2 * ((x ^ 2 - 1) ^ 2 + 1 / 10)`. -/
theorem sexticWQCExample_eq_mul (x : ℝ) :
    sexticWQCExample x = x ^ 2 * ((x ^ 2 - 1) ^ 2 + 1 / 10) := by
  rw [sexticWQCExample_def]; ring

/-- Nonnegativity of `sexticWQCExample` on `ℝ`. -/
theorem sexticWQCExample_nonneg : ∀ x : ℝ, 0 ≤ sexticWQCExample x := fun x ↦ by
  rw [sexticWQCExample_eq_mul]; positivity

/-- Strict positivity of `sexticWQCExample` away from `0`. -/
theorem sexticWQCExample_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < sexticWQCExample x := by
  rw [sexticWQCExample_eq_mul]; exact mul_pos (sq_pos_of_ne_zero hx) (by positivity)

/-- Continuity of `sexticWQCExample`. -/
theorem continuous_sexticWQCExample : Continuous sexticWQCExample := by
  change Continuous (fun x : ℝ ↦ x ^ 6 - 2 * x ^ 4 + (11 / 10 : ℝ) * x ^ 2); fun_prop

/-- Unique global minimizer of `sexticWQCExample` at `0`. -/
theorem argminUniv_sexticWQCExample : argminUniv sexticWQCExample = {0} := by
  ext x; rw [mem_argminUniv_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hx0 ↦ ?_, fun hx y ↦ ?_⟩
  · have hle := hx 0; rw [sexticWQCExample_zero] at hle
    linarith [sexticWQCExample_pos_of_ne_zero hx0]
  · rw [hx, sexticWQCExample_zero]; exact sexticWQCExample_nonneg y

/-- Coercivity of `sexticWQCExample` along `Bornology.cobounded ℝ`. -/
theorem tendsto_sexticWQCExample_atTop :
    Tendsto sexticWQCExample (Bornology.cobounded ℝ) atTop := by
  have hlow : ∀ x : ℝ, (1 / 10 : ℝ) * ‖x‖ ^ 2 ≤ sexticWQCExample x := fun x ↦ by
    rw [sexticWQCExample_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 - 1)]
  exact tendsto_atTop_mono hlow <| ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul_atTop (by norm_num)

/-- `sexticWQCExample` is `(5 / 2, 1 / 2)`-weakly quasar-convex with respect to `0`, proved via
completing the square in `u = x ^ 2` and the degree-`6` Bernstein expansion of the discriminant
polynomial. -/
theorem isWeaklyQuasarConvex_sexticWQCExample :
    IsWeaklyQuasarConvex (5 / 2) (1 / 2) sexticWQCExample 0 := by
  refine isWeaklyQuasarConvex_iff.2
    ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ?_, fun x lam hlam ↦ ?_⟩
  · rw [argminUniv_sexticWQCExample]; rfl
  · simp only [zero_add, smul_eq_mul, sexticWQCExample_zero, mul_zero, sub_zero,
      Real.norm_eq_abs, sq_abs]
    let B₂ : ℝ := (91 / 120 : ℝ) * (3 - 2 * lam)
    let B₄ : ℝ := -7 + 12 * lam - 8 * lam ^ 2 + 2 * lam ^ 3
    let B₆ : ℝ := 1 / 2 + (1 - lam) + (1 - lam) ^ 2 + (1 - lam) ^ 3 +
      (1 - lam) ^ 4 + (1 - lam) ^ 5
    let P : ℝ := 124 * lam ^ 6 - 810 * lam ^ 5 + 2016 * lam ^ 4 - 2270 * lam ^ 3 +
      1020 * lam ^ 2 - 112 * lam + 63
    have hlam0 : 0 ≤ lam := hlam.1
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.2 hlam.2
    have hB₆ : 1 / 2 ≤ B₆ := by
      dsimp [B₆]; linarith [show 0 ≤ (1 - lam) + (1 - lam) ^ 2 + (1 - lam) ^ 3 +
        (1 - lam) ^ 4 + (1 - lam) ^ 5 by positivity]
    have hP_eq : P = 63 * (1 - lam) ^ 6 + 6 * (133 / 3) * lam * (1 - lam) ^ 5 +
        15 * (281 / 3) * lam ^ 2 * (1 - lam) ^ 4 + 20 * (195 / 2) * lam ^ 3 * (1 - lam) ^ 3 +
        15 * (1151 / 15) * lam ^ 4 * (1 - lam) ^ 2 + 6 * (155 / 3) * lam ^ 5 * (1 - lam) +
        31 * lam ^ 6 := by dsimp [P]; ring
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hdisc : 4 * B₆ * (B₆ * (x ^ 2) ^ 2 + B₄ * x ^ 2 + B₂) =
        (2 * B₆ * x ^ 2 + B₄) ^ 2 + P / 60 := by dsimp [B₂, B₄, B₆, P]; ring
    have hquad : 0 ≤ B₆ * (x ^ 2) ^ 2 + B₄ * x ^ 2 + B₂ := by
      nlinarith [sq_nonneg (2 * B₆ * x ^ 2 + B₄)]
    have hgap : (1 - 1 / 2 * lam) * sexticWQCExample x +
        (1 / 2 * (5 / 2) / 2) * lam * (1 - lam / (2 - 1 / 2)) * x ^ 2 -
        sexticWQCExample ((1 - lam) * x) =
        x ^ 2 * lam * (B₆ * (x ^ 2) ^ 2 + B₄ * x ^ 2 + B₂) := by
      rw [sexticWQCExample_def, sexticWQCExample_def]; dsimp [B₂, B₄, B₆]; ring
    linarith [mul_nonneg (mul_nonneg (sq_nonneg x) hlam0) hquad]

/-- `sexticWQCExample` is not `γ`-quasar-convex at `0` for any `γ ∈ (0, 1]`. -/
theorem not_isQuasarConvex_sexticWQCExample :
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ¬ IsQuasarConvex γ sexticWQCExample 0 := by
  intro γ hγ hqc
  have hineq := (isQuasarConvex_iff.1 hqc).2.2 1 (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [zero_add, smul_eq_mul, sexticWQCExample_zero, mul_zero] at hineq
  have h1 : sexticWQCExample 1 = 1 / 10 := by rw [sexticWQCExample_def]; norm_num
  have hhalf : sexticWQCExample (1 / 2) = 53 / 320 := by rw [sexticWQCExample_def]; norm_num
  rw [show (1 - 1 / 2 : ℝ) * 1 = 1 / 2 by norm_num, h1, hhalf] at hineq
  linarith [hγ.1]

end SexticExample

/-! ### Planar Cone Example Strictly Larger Than Weak Convexity and Quasar-Convexity -/

section StrictlyLargeExample

/-- Cusp angular factor `s ↦ 2 - √|s|` used on `[-1, 1]` to break weak convexity. -/
noncomputable def cuspAngularProfile (s : ℝ) : ℝ := 2 - Real.sqrt |s|

theorem cuspAngularProfile_def (s : ℝ) : cuspAngularProfile s = 2 - Real.sqrt |s| := rfl

@[simp] theorem cuspAngularProfile_zero : cuspAngularProfile 0 = 2 := by
  rw [cuspAngularProfile_def]; simp

/-- Evenness of `cuspAngularProfile`. -/
theorem cuspAngularProfile_neg (s : ℝ) : cuspAngularProfile (-s) = cuspAngularProfile s := by
  rw [cuspAngularProfile_def, cuspAngularProfile_def, abs_neg]

/-- Absolute-value invariance of `cuspAngularProfile`. -/
theorem cuspAngularProfile_abs (s : ℝ) : cuspAngularProfile |s| = cuspAngularProfile s := by
  rw [cuspAngularProfile_def, cuspAngularProfile_def, abs_abs]

/-- Global upper bound `cuspAngularProfile s ≤ 2`. -/
theorem cuspAngularProfile_le_two (s : ℝ) : cuspAngularProfile s ≤ 2 := by
  rw [cuspAngularProfile_def]; linarith [Real.sqrt_nonneg |s|]

/-- Continuity of `cuspAngularProfile`. -/
theorem continuous_cuspAngularProfile : Continuous cuspAngularProfile := by
  change Continuous (fun s : ℝ ↦ 2 - Real.sqrt |s|)
  exact continuous_const.sub (Real.continuous_sqrt.comp continuous_abs)

/-- Range bounds `1 ≤ cuspAngularProfile s ≤ 2` on `[-1, 1]`. -/
theorem cuspAngularProfile_bounds {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    1 ≤ cuspAngularProfile s ∧ cuspAngularProfile s ≤ 2 := by
  refine ⟨?_, cuspAngularProfile_le_two s⟩
  rw [cuspAngularProfile_def]
  have hsqrt : Real.sqrt |s| ≤ 1 := Real.sqrt_le_one.2 (abs_le.2 hs)
  linarith

private lemma cusp_midpoint_contradiction {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℝ} (hc : 0 < c)
    (hineq : c * Real.sqrt ((1 / (ρ / c + 1)) ^ 2) ≤ (ρ / 2) * ((1 / (ρ / c + 1)) ^ 2) ^ 2) :
    False := by
  set t : ℝ := 1 / (ρ / c + 1)
  have ht_pos : 0 < t := by positivity
  rw [Real.sqrt_sq ht_pos.le] at hineq
  have hmul := mul_le_mul_of_nonneg_right hineq (by positivity : 0 ≤ (ρ / c + 1) ^ 4)
  have hl : c * t * (ρ / c + 1) ^ 4 = c * (ρ / c + 1) ^ 3 := by dsimp [t]; field_simp
  have hr : (ρ / 2) * (t ^ 2) ^ 2 * (ρ / c + 1) ^ 4 = ρ / 2 := by dsimp [t]; field_simp
  rw [hl, hr] at hmul
  have hcube : 1 + 3 * (ρ / c) ≤ (ρ / c + 1) ^ 3 := by
    nlinarith [sq_nonneg (ρ / c), div_nonneg hρ hc.le]
  have hlin : c * (1 + 3 * (ρ / c)) = c + 3 * ρ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hcube hc.le]

/-- `cuspAngularProfile` fails to be `ρ`-weakly convex on `[-1, 1]` for every `ρ ≥ 0`. -/
theorem not_isWeaklyConvexOn_cuspAngularProfile :
    ∀ ρ ≥ 0, ¬ IsWeaklyConvexOn ρ (Set.Icc (-1 : ℝ) 1) cuspAngularProfile := by
  intro ρ hρ hwc
  let s : ℝ := (1 / (ρ + 1)) ^ 2
  have hs_pos : 0 < s := by positivity
  have hinv_nn : 0 ≤ 1 / (ρ + 1) := by positivity
  have hinv_le : 1 / (ρ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hs_le : s ≤ 1 := by dsimp [s]; nlinarith
  have hconv := (isWeaklyConvexOn_iff.1 hwc).2
    (show (-s) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show s ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, hs_le⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_neg, neg_add_cancel, Real.norm_eq_abs, sq_abs, norm_neg] at hconv
  rw [cuspAngularProfile_zero, cuspAngularProfile_neg, cuspAngularProfile_def,
    abs_of_pos hs_pos] at hconv
  have h0sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0sq, mul_zero, add_zero] at hconv
  exact cusp_midpoint_contradiction hρ one_pos <| by
    have : 1 * Real.sqrt s ≤ (ρ / 2) * s ^ 2 := by linarith
    simpa [s] using this

/-- Closed planar sector `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0}`. -/
def strictlyLargeCone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0}

theorem strictlyLargeCone_def :
    strictlyLargeCone = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0} :=
  rfl

@[simp, grind =] theorem mem_strictlyLargeCone_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ strictlyLargeCone ↔ 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0 := Iff.rfl

/-- Convexity of `strictlyLargeCone`. -/
theorem convex_strictlyLargeCone : Convex ℝ strictlyLargeCone := by
  intro x hx y hy a b ha hb _
  rw [mem_strictlyLargeCone_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Closedness of `strictlyLargeCone`. -/
theorem isClosed_strictlyLargeCone : IsClosed strictlyLargeCone := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le hc0.neg hc1).inter (isClosed_le hc1 hc0))

/-- Origin membership in `strictlyLargeCone`. -/
theorem zero_mem_strictlyLargeCone : (0 : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
  simp [mem_strictlyLargeCone_iff]

private lemma ne_zero_of_fst_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) : x ≠ 0 :=
  fun h ↦ hx (by simp [h])

private lemma fst_pos_of_mem_strictlyLargeCone_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ strictlyLargeCone) (hx0 : x ≠ 0) : 0 < x 0 := by
  rw [mem_strictlyLargeCone_iff] at hx
  refine lt_of_le_of_ne hx.1 fun h ↦ hx0 ?_
  ext i; fin_cases i
  · exact h.symm
  · change x 1 = 0; linarith [hx.2.1, hx.2.2]

private lemma div_mem_Icc_of_mem_strictlyLargeCone {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ strictlyLargeCone) (hx0 : x ≠ 0) : x 1 / x 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos := fst_pos_of_mem_strictlyLargeCone_ne_zero hx hx0
  rw [mem_strictlyLargeCone_iff] at hx
  exact ⟨(le_div_iff₀ hpos).2 (by linarith [hx.2.1]), (div_le_iff₀ hpos).2 (by linarith [hx.2.2])⟩

private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma cusp_plane_not_isWeaklyConvexOn {K : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ} (hc : 0 < c)
    (hmem : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      !₂[1, -s] ∈ K ∧ !₂[1, s] ∈ K ∧
        h !₂[1, -s] = c * cuspAngularProfile (-s) ∧
        h !₂[1, s] = c * cuspAngularProfile s ∧
        h !₂[1, 0] = c * cuspAngularProfile 0) :
    ∀ ρ ≥ 0, ¬ IsWeaklyConvexOn ρ K h := by
  intro ρ hρ hwc
  let s : ℝ := (1 / (ρ / c + 1)) ^ 2
  have hs_pos : 0 < s := by positivity
  have hinv_nn : 0 ≤ 1 / (ρ / c + 1) := by positivity
  have hinv_le : 1 / (ρ / c + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [div_nonneg hρ hc.le]) (by positivity)
  have hs_le : s ≤ 1 := by dsimp [s]; nlinarith
  obtain ⟨hp_mem, hq_mem, hp_eq, hq_eq, hm_eq⟩ := hmem s ⟨hs_pos, hs_le⟩
  have hmid : (1 / 2 : ℝ) • (!₂[1, -s] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • !₂[1, s] = !₂[1, 0] := by
    ext i; fin_cases i <;> simp; ring
  have hconv := (isWeaklyConvexOn_iff.1 hwc).2 hp_mem hq_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  rw [hmid, hp_eq, hq_eq, hm_eq, norm_sq_eucl2, norm_sq_eucl2, norm_sq_eucl2] at hconv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hconv
  rw [cuspAngularProfile_zero, cuspAngularProfile_neg, cuspAngularProfile_def,
    abs_of_pos hs_pos] at hconv
  have h10 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hns : (-s) ^ 2 = s ^ 2 := by ring
  rw [h10, hns] at hconv
  exact cusp_midpoint_contradiction hρ hc
    (by simpa [s] using show c * Real.sqrt s ≤ (ρ / 2) * s ^ 2 from by linarith)

/-- Planar objective equal to `0` at the origin and `sexticWQCExample (x 0) * cuspAngularProfile
(x 1 / x 0)` away from the origin. -/
noncomputable def strictlyLargeExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) 0
    (sexticWQCExample (x 0) * cuspAngularProfile (x 1 / x 0))

theorem strictlyLargeExample_def (x : EuclideanSpace ℝ (Fin 2)) :
    strictlyLargeExample x =
      @ite _ (x = 0) (Classical.propDecidable _) 0
        (sexticWQCExample (x 0) * cuspAngularProfile (x 1 / x 0)) := rfl

@[simp] theorem strictlyLargeExample_zero : strictlyLargeExample 0 = 0 := by
  rw [strictlyLargeExample_def]; exact ite_eq_left rfl

/-- Evaluation of `strictlyLargeExample` away from `0`. -/
theorem strictlyLargeExample_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    strictlyLargeExample x = sexticWQCExample (x 0) * cuspAngularProfile (x 1 / x 0) := by
  rw [strictlyLargeExample_def]; exact ite_eq_right hx

private lemma strictlyLargeExample_nonneg_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ strictlyLargeCone) : 0 ≤ strictlyLargeExample x := by
  by_cases hx0 : x = 0
  · rw [hx0, strictlyLargeExample_zero]
  · rw [strictlyLargeExample_of_ne_zero hx0]
    have hbounds := cuspAngularProfile_bounds (div_mem_Icc_of_mem_strictlyLargeCone hx hx0)
    exact mul_nonneg (sexticWQCExample_nonneg _) (by linarith [hbounds.1])

/-- Unique constrained global minimizer of `strictlyLargeExample` on `strictlyLargeCone` at `0`. -/
theorem argminOn_strictlyLargeExample :
    argminOn strictlyLargeCone strictlyLargeExample = {0} := by
  ext x; rw [mem_argminOn_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ by_contra fun hx0 ↦ ?_, ?_⟩
  · have hle := hmin 0 zero_mem_strictlyLargeCone
    rw [strictlyLargeExample_zero, strictlyLargeExample_of_ne_zero hx0] at hle
    have hsext :=
      sexticWQCExample_pos_of_ne_zero (fst_pos_of_mem_strictlyLargeCone_ne_zero hx hx0).ne'
    have hbounds := cuspAngularProfile_bounds (div_mem_Icc_of_mem_strictlyLargeCone hx hx0)
    nlinarith
  · rintro rfl
    exact ⟨zero_mem_strictlyLargeCone, fun y hy ↦ by
      rw [strictlyLargeExample_zero]; exact strictlyLargeExample_nonneg_of_mem hy⟩

/-- Continuity of `strictlyLargeExample` at the origin `0`. -/
theorem continuousAt_strictlyLargeExample_zero : ContinuousAt strictlyLargeExample 0 := by
  let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ((x 0 ^ 2 - 1) ^ 2 + 1 / 10) *
      (2 * |x 0| ^ 2 + |x 0| * Real.sqrt |x 0| * Real.sqrt |x 1|)
  have hbound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖strictlyLargeExample x‖ ≤ B x := fun x ↦ by
    by_cases hx0 : x = 0
    · rw [hx0, strictlyLargeExample_zero, norm_zero]; dsimp [B]; norm_num
    · rw [strictlyLargeExample_of_ne_zero hx0, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sexticWQCExample_nonneg _), sexticWQCExample_eq_mul]
      by_cases h0 : x 0 = 0
      · simp [h0, B]
      · have hsqrt_div : Real.sqrt (|x 1 / x 0|) = Real.sqrt |x 1| / Real.sqrt |x 0| := by
          rw [abs_div, Real.sqrt_div (abs_nonneg _)]
        have hcusp : |cuspAngularProfile (x 1 / x 0)| ≤
            2 + Real.sqrt |x 1| / Real.sqrt |x 0| := by
          rw [cuspAngularProfile_def, ← hsqrt_div]
          calc |2 - Real.sqrt (|x 1 / x 0|)|
              ≤ |2| + |Real.sqrt (|x 1 / x 0|)| := abs_sub 2 _
            _ = 2 + Real.sqrt (|x 1 / x 0|) := by
                rw [abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsqrt_pos : 0 < Real.sqrt |x 0| := Real.sqrt_pos.2 (abs_pos.2 h0)
        have hmul_eq : x 0 ^ 2 * (2 + Real.sqrt |x 1| / Real.sqrt |x 0|) =
            2 * |x 0| ^ 2 + |x 0| * Real.sqrt |x 0| * Real.sqrt |x 1| := by
          have hsq : |x 0| = Real.sqrt |x 0| * Real.sqrt |x 0| :=
            (Real.mul_self_sqrt (abs_nonneg _)).symm
          rw [mul_add, ← sq_abs (x 0)]
          calc |x 0| ^ 2 * 2 + |x 0| ^ 2 * (Real.sqrt |x 1| / Real.sqrt |x 0|)
              = 2 * |x 0| ^ 2 +
                  (|x 0| * (Real.sqrt |x 0| * Real.sqrt |x 0|)) *
                    (Real.sqrt |x 1| / Real.sqrt |x 0|) := by
                  rw [sq]; nth_rw 4 [hsq]; ring
            _ = 2 * |x 0| ^ 2 + |x 0| * Real.sqrt |x 0| * Real.sqrt |x 1| := by
                  field_simp [hsqrt_pos.ne']
        have hcoef_nn : 0 ≤ (x 0 ^ 2 - 1) ^ 2 + 1 / 10 := by positivity
        calc x 0 ^ 2 * ((x 0 ^ 2 - 1) ^ 2 + 1 / 10) * |cuspAngularProfile (x 1 / x 0)|
            = ((x 0 ^ 2 - 1) ^ 2 + 1 / 10) * (x 0 ^ 2 * |cuspAngularProfile (x 1 / x 0)|) := by
              ring
          _ ≤ ((x 0 ^ 2 - 1) ^ 2 + 1 / 10) * (x 0 ^ 2 * (2 + Real.sqrt |x 1| / Real.sqrt |x 0|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcusp (sq_nonneg _)) hcoef_nn
          _ = B x := by rw [hmul_eq]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hBcont : Continuous B :=
    (((hc0.pow 2).sub continuous_const).pow 2 |>.add continuous_const).mul
      ((continuous_const.mul (hc0.abs.pow 2)).add
        ((hc0.abs.mul (Real.continuous_sqrt.comp hc0.abs)).mul
          (Real.continuous_sqrt.comp hc1.abs)))
  have hB0 : B 0 = 0 := by dsimp [B]; simp
  rw [ContinuousAt, strictlyLargeExample_zero]
  exact squeeze_zero_norm hbound (by rw [← hB0]; exact (hBcont.continuousAt (x := 0)).tendsto)

/-- Continuity of `strictlyLargeExample` on `strictlyLargeCone`. -/
theorem continuousOn_strictlyLargeExample :
    ContinuousOn strictlyLargeExample strictlyLargeCone := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact continuousAt_strictlyLargeExample_zero.continuousWithinAt
  · have hpos := fst_pos_of_mem_strictlyLargeCone_ne_zero hx hx0
    have hc0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      (PiLp.continuous_apply 2 _ 0).continuousAt
    have hc1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      (PiLp.continuous_apply 2 _ 1).continuousAt
    have hcont_g : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        sexticWQCExample (y 0) * cuspAngularProfile (y 1 / y 0)) x :=
      (continuous_sexticWQCExample.continuousAt.comp hc0).mul
        (continuous_cuspAngularProfile.continuousAt.comp (hc1.div hc0 hpos.ne'))
    have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        sexticWQCExample (y 0) * cuspAngularProfile (y 1 / y 0)) =ᶠ[𝓝 x]
        strictlyLargeExample := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      exact (strictlyLargeExample_of_ne_zero hy).symm
    exact (hcont_g.congr hev).continuousWithinAt

/-- `strictlyLargeExample` is `(5, 1 / 2)`-weakly quasar-convex on `strictlyLargeCone` at `0`. -/
theorem isWeaklyQuasarConvexOn_strictlyLargeExample :
    IsWeaklyQuasarConvexOn 5 (1 / 2) strictlyLargeCone strictlyLargeExample 0 := by
  have hmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminOn strictlyLargeCone strictlyLargeExample := by
    rw [argminOn_strictlyLargeExample]; rfl
  refine isWeaklyQuasarConvexOn_iff.2 ⟨by norm_num, ⟨by norm_num, by norm_num⟩, hmin,
    fun x hx lam hlam ↦ ?_⟩
  refine ⟨convex_strictlyLargeCone zero_mem_strictlyLargeCone hx hlam.1 (sub_nonneg.2 hlam.2)
    (add_sub_cancel _ _), ?_⟩
  simp only [smul_zero, zero_add, strictlyLargeExample_zero, mul_zero, sub_zero]
  by_cases hx0 : x = 0
  · subst hx0; simp [strictlyLargeExample_zero]
  by_cases hlam1 : lam = 1
  · subst hlam1; simp only [sub_self, zero_smul, strictlyLargeExample_zero]
    have hnn := strictlyLargeExample_nonneg_of_mem hx
    nlinarith [sq_nonneg ‖x‖]
  have h1lam_pos : 0 < 1 - lam := sub_pos.2 (lt_of_le_of_ne hlam.2 hlam1)
  have hsmul_ne : (1 - lam) • x ≠ 0 := smul_ne_zero h1lam_pos.ne' hx0
  have hpos := fst_pos_of_mem_strictlyLargeCone_ne_zero hx hx0
  have hratio : ((1 - lam) • x) 1 / ((1 - lam) • x) 0 = x 1 / x 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [h1lam_pos.ne', hpos.ne']
  rw [strictlyLargeExample_of_ne_zero hsmul_ne, strictlyLargeExample_of_ne_zero hx0, hratio,
    PiLp.smul_apply, smul_eq_mul]
  have hbounds := cuspAngularProfile_bounds (div_mem_Icc_of_mem_strictlyLargeCone hx hx0)
  have hsext := (isWeaklyQuasarConvex_iff.1 isWeaklyQuasarConvex_sexticWQCExample).2.2.2
    (x 0) lam hlam
  simp only [zero_add, smul_eq_mul, sexticWQCExample_zero, mul_zero, sub_zero,
    Real.norm_eq_abs, sq_abs] at hsext
  have hmul := mul_le_mul_of_nonneg_right hsext (by linarith [hbounds.1] :
    0 ≤ cuspAngularProfile (x 1 / x 0))
  have hquad_nn : 0 ≤ lam * (1 - lam / (2 - 1 / 2)) :=
    mul_nonneg hlam.1 (by
      have hdiv : lam / (2 - 1 / 2 : ℝ) = (2 / 3) * lam := by ring
      linarith [hlam.2])
  have hx0_le : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by rw [norm_sq_eucl2]; linarith [sq_nonneg (x 1)]
  have h1 : x 0 ^ 2 * cuspAngularProfile (x 1 / x 0) ≤ ‖x‖ ^ 2 * 2 :=
    mul_le_mul hx0_le hbounds.2 (by linarith [hbounds.1]) (sq_nonneg ‖x‖)
  nlinarith

/-- `strictlyLargeExample` is not `ρ`-weakly convex on `strictlyLargeCone` for any `ρ ≥ 0`. -/
theorem not_isWeaklyConvexOn_strictlyLargeExample :
    ∀ ρ ≥ 0, ¬ IsWeaklyConvexOn ρ strictlyLargeCone strictlyLargeExample := by
  refine cusp_plane_not_isWeaklyConvexOn (by norm_num : (0 : ℝ) < 1 / 10) fun s hs ↦ ?_
  have hp_mem : (!₂[1, -s] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; change 0 ≤ (1 : ℝ) ∧ -(1 : ℝ) ≤ -s ∧ -s ≤ 1
    exact ⟨by norm_num, by linarith [hs.2], by linarith [hs.1]⟩
  have hq_mem : (!₂[1, s] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; change 0 ≤ (1 : ℝ) ∧ -(1 : ℝ) ≤ s ∧ s ≤ 1
    exact ⟨by norm_num, by linarith [hs.1], by linarith [hs.2]⟩
  have hm_mem : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; simp
  have h1 : sexticWQCExample 1 = 1 / 10 := by rw [sexticWQCExample_def]; norm_num
  refine ⟨hp_mem, hq_mem, ?_, ?_, ?_⟩
  · rw [strictlyLargeExample_of_ne_zero (ne_zero_of_fst_ne_zero (by norm_num))]
    change sexticWQCExample 1 * cuspAngularProfile (-s / 1) = (1 / 10) * cuspAngularProfile (-s)
    rw [h1, div_one]
  · rw [strictlyLargeExample_of_ne_zero (ne_zero_of_fst_ne_zero (by norm_num))]
    change sexticWQCExample 1 * cuspAngularProfile (s / 1) = (1 / 10) * cuspAngularProfile s
    rw [h1, div_one]
  · rw [strictlyLargeExample_of_ne_zero (ne_zero_of_fst_ne_zero (by norm_num))]
    change sexticWQCExample 1 * cuspAngularProfile (0 / 1) = (1 / 10) * cuspAngularProfile 0
    rw [h1, zero_div]

private lemma strictlyLargeExample_ray_vals :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone ∧
    strictlyLargeExample !₂[1, 0] = 32 / 160 ∧
    strictlyLargeExample !₂[1 / 2, 0] = 53 / 160 := by
  refine ⟨by rw [mem_strictlyLargeCone_iff]; norm_num, ?_, ?_⟩
  · rw [strictlyLargeExample_of_ne_zero (ne_zero_of_fst_ne_zero (by norm_num))]
    change sexticWQCExample 1 * cuspAngularProfile (0 / 1) = 32 / 160
    rw [zero_div, cuspAngularProfile_zero, sexticWQCExample_def]; norm_num
  · rw [strictlyLargeExample_of_ne_zero (ne_zero_of_fst_ne_zero (by norm_num))]
    change sexticWQCExample (1 / 2) * cuspAngularProfile (0 / (1 / 2)) = 53 / 160
    rw [zero_div, cuspAngularProfile_zero, sexticWQCExample_def]; norm_num

/-- `strictlyLargeExample` is not star quasi-convex on `strictlyLargeCone` at `0`. -/
theorem not_isStarQuasiconvexOn_strictlyLargeExample :
    ¬ IsStarQuasiconvexOn strictlyLargeCone strictlyLargeExample 0 := by
  intro hsqc
  obtain ⟨h1_mem, h1_val, hh_val⟩ := strictlyLargeExample_ray_vals
  have hineq := ((isStarQuasiconvexOn_iff.1 hsqc).2 !₂[1, 0] h1_mem (1 / 2)
    ⟨by norm_num, by norm_num⟩).2
  have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
      (1 - 1 / 2 : ℝ) • !₂[1, 0] = !₂[1 / 2, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  rw [hmid, hh_val, strictlyLargeExample_zero, h1_val] at hineq
  norm_num at hineq

/-- `strictlyLargeExample` is not quasi-convex on `strictlyLargeCone`. -/
theorem not_quasiconvexOn_strictlyLargeExample :
    ¬ QuasiconvexOn ℝ strictlyLargeCone strictlyLargeExample := fun hqc ↦
  not_isStarQuasiconvexOn_strictlyLargeExample (hqc.isStarQuasiconvexOn zero_mem_strictlyLargeCone)

/-- `strictlyLargeExample` is not `γ`-quasar-convex on `strictlyLargeCone` at `0` for any
`γ ∈ (0, 1]`. -/
theorem not_isQuasarConvexOn_strictlyLargeExample :
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ¬ IsQuasarConvexOn γ strictlyLargeCone strictlyLargeExample 0 := by
  intro γ hγ hqc
  obtain ⟨h1_mem, h1_val, hh_val⟩ := strictlyLargeExample_ray_vals
  have hineq := ((isQuasarConvexOn_iff.1 hqc).2.2 !₂[1, 0] h1_mem (1 / 2)
    ⟨by norm_num, by norm_num⟩).2
  have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
      (1 - 1 / 2 : ℝ) • !₂[1, 0] = !₂[1 / 2, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  rw [hmid, hh_val, strictlyLargeExample_zero, h1_val] at hineq
  linarith [hγ.1]

end StrictlyLargeExample

/-! ### Smooth Radial Piecewise-Quadratic Witness with `μ > ρ` -/

section RadialQGExample

/-- Even piecewise-quadratic radial profile used to achieve local quadratic growth `μ = 2`
together with global `1 / 4`-weak convexity while failing quasiconvexity and quasar-convexity. -/
noncomputable def radialQGExample (t : ℝ) : ℝ :=
  let s := |t|
  if s ≤ 1 then s ^ 2
  else if s ≤ 13 then 1 + 2 * (s - 1) - (1 / 8 : ℝ) * (s - 1) ^ 2
  else 7 - (s - 13) + (s - 13) ^ 2

theorem radialQGExample_def (t : ℝ) :
    radialQGExample t =
      let s := |t|
      if s ≤ 1 then s ^ 2
      else if s ≤ 13 then 1 + 2 * (s - 1) - (1 / 8 : ℝ) * (s - 1) ^ 2
      else 7 - (s - 13) + (s - 13) ^ 2 := rfl

@[simp] theorem radialQGExample_zero : radialQGExample 0 = 0 := by
  rw [radialQGExample_def]; norm_num

/-- Evenness of `radialQGExample`. -/
theorem radialQGExample_neg (t : ℝ) : radialQGExample (-t) = radialQGExample t := by
  rw [radialQGExample_def, radialQGExample_def]; simp only [abs_neg]

/-- Evaluation of `radialQGExample` on `|t| ≤ 1`. -/
theorem radialQGExample_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    radialQGExample t = t ^ 2 := by
  rw [radialQGExample_def]; simp only [ite_eq_left ht, sq_abs]

/-- Evaluation of `radialQGExample` on `[0, 1]`. -/
theorem radialQGExample_of_mem_Icc_zero_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    radialQGExample t = t ^ 2 :=
  radialQGExample_of_abs_le_one (abs_le.2 ⟨by linarith, ht1⟩)

/-- Evaluation of `radialQGExample` on `[1, 13]`. -/
theorem radialQGExample_of_mem_Icc_one_thirteen {t : ℝ} (ht1 : 1 ≤ t) (ht13 : t ≤ 13) :
    radialQGExample t = 1 + 2 * (t - 1) - (1 / 8 : ℝ) * (t - 1) ^ 2 := by
  rw [radialQGExample_def]; dsimp only
  rw [abs_of_nonneg (by linarith)]
  by_cases h : t ≤ 1
  · have ht_eq : t = 1 := le_antisymm h ht1
    subst ht_eq; norm_num
  · rw [ite_eq_right h, ite_eq_left ht13]

/-- Evaluation of `radialQGExample` on `[13, ∞)`. -/
theorem radialQGExample_of_ge_thirteen {t : ℝ} (ht13 : 13 ≤ t) :
    radialQGExample t = 7 - (t - 13) + (t - 13) ^ 2 := by
  rw [radialQGExample_def]; dsimp only
  rw [abs_of_nonneg (by linarith), ite_eq_right (by linarith)]
  by_cases h : t ≤ 13
  · have ht_eq : t = 13 := le_antisymm h ht13
    subst ht_eq; norm_num
  · rw [ite_eq_right h]

/-- Continuous derivative of `radialQGExample`. -/
noncomputable def radialQGExampleDeriv (t : ℝ) : ℝ :=
  let s := |t|
  let d := if s ≤ 1 then 2 * s else if s ≤ 13 then 2 - (1 / 4 : ℝ) * (s - 1) else -1 + 2 * (s - 13)
  if 0 ≤ t then d else -d

theorem radialQGExampleDeriv_def (t : ℝ) :
    radialQGExampleDeriv t =
      let s := |t|
      let d :=
        if s ≤ 1 then 2 * s else if s ≤ 13 then 2 - (1 / 4 : ℝ) * (s - 1) else -1 + 2 * (s - 13)
      if 0 ≤ t then d else -d := rfl

private lemma radialQGExampleDeriv_neg (t : ℝ) :
    radialQGExampleDeriv (-t) = -radialQGExampleDeriv t := by
  rw [radialQGExampleDeriv_def, radialQGExampleDeriv_def]; dsimp only; rw [abs_neg]
  by_cases ht : t = 0
  · subst ht; norm_num
  · by_cases ht0 : 0 ≤ t
    · rw [ite_eq_left ht0, ite_eq_right (by linarith [lt_of_le_of_ne ht0 (Ne.symm ht)] : ¬ 0 ≤ -t)]
    · rw [ite_eq_right ht0, ite_eq_left (by linarith : 0 ≤ -t), neg_neg]

private lemma continuous_radialQGExampleDeriv : Continuous radialQGExampleDeriv := by
  have h1 : Continuous (fun s : ℝ ↦
      if s ≤ 13 then 2 - (1 / 4 : ℝ) * (s - 1) else -1 + 2 * (s - 13)) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun s hs ↦ by rw [hs]; norm_num
  have hpos : Continuous (fun s : ℝ ↦
      if s ≤ 1 then 2 * s else if s ≤ 13 then 2 - (1 / 4 : ℝ) * (s - 1) else -1 + 2 * (s - 13)) :=
    Continuous.if_le (by fun_prop) h1 continuous_id continuous_const
      fun s hs ↦ by rw [hs]; norm_num
  have habs := hpos.comp continuous_abs
  exact Continuous.if_le habs habs.neg continuous_const continuous_id
    fun t ht ↦ by rw [← ht]; simp

private lemma hasDerivAt_piece2 (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + 2 * (x - 1) - (1 / 8 : ℝ) * (x - 1) ^ 2)
      (2 - (1 / 4 : ℝ) * (t - 1)) t := by
  have hd := ((hasDerivAt_id t).sub_const 1).const_mul 2 |>.const_add 1 |>.sub
    ((HasDerivAt.fun_pow ((hasDerivAt_id t).sub_const 1) 2).const_mul (1 / 8 : ℝ))
  convert hd using 1
  · ext x; simp
  · simp; ring

private lemma hasDerivAt_piece3 (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 7 - (x - 13) + (x - 13) ^ 2) (-1 + 2 * (t - 13)) t := by
  have hd := ((hasDerivAt_const t (7 : ℝ)).sub ((hasDerivAt_id t).sub_const 13)).add
    (HasDerivAt.fun_pow ((hasDerivAt_id t).sub_const 13) 2)
  convert hd using 1
  · ext x; simp
  · simp

private lemma hasDerivAt_radialQGExample_nonneg {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt radialQGExample (radialQGExampleDeriv t) t := by
  rw [radialQGExampleDeriv_def]; dsimp only; rw [ite_eq_left ht, abs_of_nonneg ht]
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · rw [ite_eq_left ht1.le]
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using HasDerivAt.fun_pow (hasDerivAt_id t) 2
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < t) ht1] with x hx
    exact radialQGExample_of_abs_le_one (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  · rw [ite_eq_left le_rfl, mul_one]
    have hleft : HasDerivWithinAt radialQGExample 2 (Iic 1) 1 := by
      have hpow : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) 2 (Icc 0 1) 1 := by
        simpa using (HasDerivAt.fun_pow (hasDerivAt_id (1 : ℝ)) 2).hasDerivWithinAt
      exact (hpow.congr (fun x hx ↦ radialQGExample_of_mem_Icc_zero_one hx.1 hx.2)
        (by rw [radialQGExample_of_mem_Icc_zero_one zero_le_one le_rfl])).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1))
    have hright : HasDerivWithinAt radialQGExample 2 (Ici 1) 1 := by
      have hq : HasDerivWithinAt (fun x : ℝ ↦ 1 + 2 * (x - 1) - (1 / 8 : ℝ) * (x - 1) ^ 2)
          2 (Icc 1 13) 1 := by simpa using (hasDerivAt_piece2 1).hasDerivWithinAt
      exact (hq.congr (fun x hx ↦ radialQGExample_of_mem_Icc_one_thirteen hx.1 hx.2)
        (by rw [radialQGExample_of_mem_Icc_one_thirteen le_rfl
          (by norm_num)])).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (1 : ℝ) < 13))
    exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rcases lt_trichotomy t 13 with ht13 | rfl | ht13
    · rw [ite_eq_right ht1.not_ge, ite_eq_left ht13.le]
      refine (hasDerivAt_piece2 t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht1 ht13] with x hx
      exact radialQGExample_of_mem_Icc_one_thirteen hx.1.le hx.2.le
    · rw [ite_eq_right (by norm_num : ¬ (13 : ℝ) ≤ 1), ite_eq_left le_rfl]
      norm_num
      have hleft : HasDerivWithinAt radialQGExample (-1) (Iic 13) 13 := by
        have hq : HasDerivWithinAt (fun x : ℝ ↦ 1 + 2 * (x - 1) - (1 / 8 : ℝ) * (x - 1) ^ 2)
            (-1) (Icc 1 13) 13 := by
          convert (hasDerivAt_piece2 13).hasDerivWithinAt using 1; norm_num
        exact (hq.congr (fun x hx ↦ radialQGExample_of_mem_Icc_one_thirteen hx.1 hx.2)
          (by rw [radialQGExample_of_mem_Icc_one_thirteen (by norm_num)
            le_rfl])).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (1 : ℝ) < 13))
      have hright : HasDerivWithinAt radialQGExample (-1) (Ici 13) 13 := by
        have hq : HasDerivWithinAt (fun x : ℝ ↦ 7 - (x - 13) + (x - 13) ^ 2) (-1) (Ici 13) 13 := by
          convert (hasDerivAt_piece3 13).hasDerivWithinAt using 1; norm_num
        exact hq.congr (fun x hx ↦ radialQGExample_of_ge_thirteen hx)
          (by rw [radialQGExample_of_ge_thirteen le_rfl])
      exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    · rw [ite_eq_right (by linarith : ¬ t ≤ 1), ite_eq_right ht13.not_ge]
      refine (hasDerivAt_piece3 t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht13] with x hx
      exact radialQGExample_of_ge_thirteen hx.le

/-- Derivative characterization of `radialQGExample` on `ℝ`. -/
theorem hasDerivAt_radialQGExample (t : ℝ) :
    HasDerivAt radialQGExample (radialQGExampleDeriv t) t := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_radialQGExample_nonneg ht
  · have hcomp := (hasDerivAt_radialQGExample_nonneg (by linarith : 0 ≤ -t)).comp t
      (hasDerivAt_neg t)
    change HasDerivAt (fun x : ℝ ↦ radialQGExample (-x)) (radialQGExampleDeriv (-t) * -1) t at hcomp
    rw [show (fun x : ℝ ↦ radialQGExample (-x)) = radialQGExample from funext radialQGExample_neg,
      radialQGExampleDeriv_neg t, mul_neg_one, neg_neg] at hcomp
    exact hcomp

/-- Continuous differentiability (`C^1`) of `radialQGExample`. -/
theorem contDiff_radialQGExample : ContDiff ℝ 1 radialQGExample := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_radialQGExample t).differentiableAt, ?_⟩
  simpa [deriv_eq hasDerivAt_radialQGExample] using continuous_radialQGExampleDeriv

/-- Lower bound `1 ≤ radialQGExample t` whenever `1 ≤ |t|`. -/
theorem radialQGExample_ge_one_of_abs_ge_one : ∀ t : ℝ, 1 ≤ |t| → 1 ≤ radialQGExample t := by
  intro t ht
  rw [radialQGExample_def]; dsimp only
  by_cases h1 : |t| ≤ 1
  · rw [ite_eq_left h1]; nlinarith [abs_nonneg t]
  · rw [ite_eq_right h1]
    by_cases h13 : |t| ≤ 13
    · rw [ite_eq_left h13]; nlinarith [show 1 ≤ |t| from ht]
    · rw [ite_eq_right h13]; nlinarith [sq_nonneg (|t| - 13 - 1 / 2)]

/-- Nonnegativity of `radialQGExample` on `ℝ`. -/
theorem radialQGExample_nonneg (t : ℝ) : 0 ≤ radialQGExample t := by
  by_cases h1 : |t| ≤ 1
  · rw [radialQGExample_of_abs_le_one h1]; positivity
  · linarith [radialQGExample_ge_one_of_abs_ge_one t (by linarith)]

/-- Strict positivity of `radialQGExample` away from `0`. -/
theorem radialQGExample_pos_of_ne_zero {t : ℝ} (ht : t ≠ 0) : 0 < radialQGExample t := by
  by_cases h1 : |t| ≤ 1
  · rw [radialQGExample_of_abs_le_one h1]; exact sq_pos_of_ne_zero ht
  · linarith [radialQGExample_ge_one_of_abs_ge_one t (by linarith)]

/-- Unique global minimizer of `radialQGExample` at `0`. -/
theorem argminUniv_radialQGExample : argminUniv radialQGExample = {0} := by
  ext t; rw [mem_argminUniv_iff, Set.mem_singleton_iff]
  refine ⟨fun ht ↦ by_contra fun ht0 ↦ ?_, fun ht y ↦ ?_⟩
  · have hle := ht 0; rw [radialQGExample_zero] at hle
    linarith [radialQGExample_pos_of_ne_zero ht0]
  · rw [ht, radialQGExample_zero]; exact radialQGExample_nonneg y

/-- Global `1 / 4`-weak convexity of `radialQGExample` on `ℝ`. -/
theorem isWeaklyConvex_radialQGExample : IsWeaklyConvex (1 / 4) radialQGExample := by
  rw [isWeaklyConvex_iff]
  let ψ : ℝ → ℝ := fun t ↦ radialQGExample t + (1 / 4 : ℝ) / 2 * ‖t‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ radialQGExampleDeriv t + (1 / 4 : ℝ) * t
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) / 2 * ‖x‖ ^ 2) ((1 / 4 : ℝ) * t) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) / 2 * x ^ 2) ((1 / 4 : ℝ) * t) t := by
        convert (HasDerivAt.fun_pow (hasDerivAt_id t) 2).const_mul ((1 / 4 : ℝ) / 2) using 1
        · ext x; simp
        · simp; ring
      simpa only [Real.norm_eq_abs, sq_abs] using hp
    exact (hasDerivAt_radialQGExample t).add hq
  have hpos_eval : ∀ t : ℝ, 0 ≤ t →
      ψ' t = if t ≤ 1 then (9 / 4 : ℝ) * t else if t ≤ 13 then 9 / 4 else (9 / 4 : ℝ) * t - 27 := by
    intro t ht
    dsimp [ψ']; rw [radialQGExampleDeriv_def]; dsimp only
    rw [ite_eq_left ht, abs_of_nonneg ht]; split_ifs <;> ring
  have hpos_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ' t := fun t ht ↦ by
    rw [hpos_eval t ht]; split_ifs <;> linarith
  have hpos_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ψ' s ≤ ψ' t := fun s t hs hst ↦ by
    rw [hpos_eval s hs, hpos_eval t (hs.trans hst)]; split_ifs <;> linarith
  have hodd : ∀ t : ℝ, ψ' (-t) = -ψ' t := fun t ↦ by
    dsimp [ψ']; rw [radialQGExampleDeriv_neg]; ring
  have hmono : Monotone (deriv ψ) := fun s t hst ↦ by
    rw [(hderiv s).deriv, (hderiv t).deriv]
    by_cases hs : 0 ≤ s
    · exact hpos_mono s t hs hst
    · by_cases ht : 0 ≤ t
      · exact (show ψ' s ≤ 0 by linarith [hpos_nn (-s) (by linarith), hodd s]).trans (hpos_nn t ht)
      · linarith [hpos_mono (-t) (-s) (by linarith) (by linarith), hodd s, hodd t]
  exact hmono.convexOn_univ_of_deriv fun t ↦ (hderiv t).differentiableAt

/-- For every `ρ ≥ 1 / 4`, `radialQGExample` is `(ρ, 1)`-weakly quasar-convex with respect to
`0`. -/
theorem isWeaklyQuasarConvex_radialQGExample :
    ∀ ρ ≥ (1 / 4 : ℝ), IsWeaklyQuasarConvex ρ 1 radialQGExample 0 := by
  intro ρ hρ
  have hmin : (0 : ℝ) ∈ argminUniv radialQGExample := by rw [argminUniv_radialQGExample]; rfl
  exact (isWeaklyConvex_radialQGExample.isWeaklyQuasarConvex (by norm_num) hmin).mono_rho hρ

/-- For every `ζ ∈ (0, 1)`, `radialQGExample` satisfies `2`-local quadratic growth on the
`ζ`-sublevel set at `0`. -/
theorem hasLocalQuadraticGrowth_radialQGExample :
    ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, HasLocalQuadraticGrowth 2 ζ radialQGExample 0 := by
  intro ζ hζ
  refine hasLocalQuadraticGrowth_iff.2 ⟨hζ.1, fun t ht ↦ ?_⟩
  rw [mem_zetaSublevel_iff, radialQGExample_zero, zero_add] at ht
  have habs : |t| < 1 := by
    by_contra hge; push Not at hge
    linarith [radialQGExample_ge_one_of_abs_ge_one t hge, hζ.2]
  rw [radialQGExample_of_abs_le_one habs.le, radialQGExample_zero, sub_zero, sub_zero,
    Real.norm_eq_abs, sq_abs]
  norm_num

private lemma radialQGExample_witness_vals :
    radialQGExample 9 = 9 ∧ radialQGExample (27 / 2) = 27 / 4 :=
  ⟨by rw [radialQGExample_of_mem_Icc_one_thirteen (by norm_num) (by norm_num)]; norm_num,
   by rw [radialQGExample_of_ge_thirteen (by norm_num)]; norm_num⟩

/-- `radialQGExample` is not star quasi-convex at `0`. -/
theorem not_isStarQuasiconvex_radialQGExample : ¬ IsStarQuasiconvex radialQGExample 0 := by
  intro hsqc
  obtain ⟨h9, h135⟩ := radialQGExample_witness_vals
  have hineq := (isStarQuasiconvex_iff.1 hsqc) (27 / 2) (1 / 3) ⟨by norm_num, by norm_num⟩
  have hmid : (1 / 3 : ℝ) • (0 : ℝ) + (1 - 1 / 3 : ℝ) • (27 / 2 : ℝ) = 9 := by
    simp only [smul_eq_mul]; norm_num
  rw [hmid, h9, radialQGExample_zero, h135] at hineq
  norm_num at hineq

/-- `radialQGExample` is not quasiconvex on `ℝ`. -/
theorem not_quasiconvexOn_radialQGExample : ¬ QuasiconvexOn ℝ Set.univ radialQGExample := fun hqc ↦
  not_isStarQuasiconvex_radialQGExample (hqc.isStarQuasiconvexOn (mem_univ (0 : ℝ)))

/-- `radialQGExample` is not `γ`-quasar-convex at `0` for any `γ ∈ (0, 1]`. -/
theorem not_isQuasarConvex_radialQGExample :
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ¬ IsQuasarConvex γ radialQGExample 0 := by
  intro γ hγ hqc
  obtain ⟨h9, h135⟩ := radialQGExample_witness_vals
  have hineq := (isQuasarConvex_iff.1 hqc).2.2 (27 / 2) (1 / 3) ⟨by norm_num, by norm_num⟩
  have hmid : (1 / 3 : ℝ) • (0 : ℝ) + (1 - 1 / 3 : ℝ) • (27 / 2 : ℝ) = 9 := by
    simp only [smul_eq_mul]; norm_num
  rw [hmid, h9, radialQGExample_zero, h135] at hineq
  linarith [hγ.1]

end RadialQGExample

/-! ### Planar Proximal Point Application Witness with `μ > ρ` -/

section PPMApplicationExample

/-- First closed quadrant-bisecting sector `{x | 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0}` (identical to
`strictlyLargeCone`). -/
def sectorA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0}

theorem sectorA_def :
    sectorA = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0} := rfl

@[simp, grind =] theorem mem_sectorA_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorA ↔ 0 ≤ x 0 ∧ -x 0 ≤ x 1 ∧ x 1 ≤ x 0 := Iff.rfl

/-- `sectorA` coincides with `strictlyLargeCone`. -/
theorem sectorA_eq_strictlyLargeCone : sectorA = strictlyLargeCone := rfl

/-- Second closed sector `{x | 0 ≤ x 1 ∧ -x 1 ≤ x 0 ∧ x 0 ≤ x 1}`. -/
def sectorB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ -x 1 ≤ x 0 ∧ x 0 ≤ x 1}

theorem sectorB_def :
    sectorB = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ -x 1 ≤ x 0 ∧ x 0 ≤ x 1} := rfl

@[simp, grind =] theorem mem_sectorB_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorB ↔ 0 ≤ x 1 ∧ -x 1 ≤ x 0 ∧ x 0 ≤ x 1 := Iff.rfl

/-- Third closed sector `{x | x 0 ≤ 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ -x 0}`. -/
def sectorC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ -x 0}

theorem sectorC_def :
    sectorC = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ -x 0} := rfl

@[simp, grind =] theorem mem_sectorC_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorC ↔ x 0 ≤ 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ -x 0 := Iff.rfl

/-- Fourth closed sector `{x | x 1 ≤ 0 ∧ x 1 ≤ x 0 ∧ x 0 ≤ -x 1}`. -/
def sectorD : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 ≤ 0 ∧ x 1 ≤ x 0 ∧ x 0 ≤ -x 1}

theorem sectorD_def :
    sectorD = {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0 ∧ x 1 ≤ x 0 ∧ x 0 ≤ -x 1} := rfl

@[simp, grind =] theorem mem_sectorD_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorD ↔ x 1 ≤ 0 ∧ x 1 ≤ x 0 ∧ x 0 ≤ -x 1 := Iff.rfl

/-- Closedness of `sectorA`. -/
theorem isClosed_sectorA : IsClosed sectorA := isClosed_strictlyLargeCone

/-- Closedness of `sectorB`. -/
theorem isClosed_sectorB : IsClosed sectorB := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const hc1).inter
    ((isClosed_le hc1.neg hc0).inter (isClosed_le hc0 hc1))

/-- Closedness of `sectorC`. -/
theorem isClosed_sectorC : IsClosed sectorC := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le hc0 continuous_const).inter
    ((isClosed_le hc0 hc1).inter (isClosed_le hc1 hc0.neg))

/-- Closedness of `sectorD`. -/
theorem isClosed_sectorD : IsClosed sectorD := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le hc1 continuous_const).inter
    ((isClosed_le hc1 hc0).inter (isClosed_le hc0 hc1.neg))

/-- The four closed sectors cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem strictlyLargeCone_union_sectors :
    strictlyLargeCone ∪ sectorB ∪ sectorC ∪ sectorD = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_strictlyLargeCone_iff,
    mem_sectorB_iff, mem_sectorC_iff, mem_sectorD_iff]
  rcases le_total |x 1| |x 0| with h | h
  · rcases le_total 0 (x 0) with hx0 | hx0
    · left; left; left
      have habs := abs_le.1 (by rwa [abs_of_nonneg hx0] at h)
      exact ⟨hx0, habs.1, habs.2⟩
    · left; right
      have habs := abs_le.1 (by rwa [abs_of_nonpos hx0] at h)
      exact ⟨hx0, by linarith, by linarith⟩
  · rcases le_total 0 (x 1) with hx1 | hx1
    · left; left; right
      have habs := abs_le.1 (by rwa [abs_of_nonneg hx1] at h)
      exact ⟨hx1, habs.1, habs.2⟩
    · right
      have habs := abs_le.1 (by rwa [abs_of_nonpos hx1] at h)
      exact ⟨hx1, by linarith, by linarith⟩

/-- The four closed sectors `sectorA`, `sectorB`, `sectorC`, `sectorD` cover
`EuclideanSpace ℝ (Fin 2)`. -/
theorem sectorA_union_sectors : sectorA ∪ sectorB ∪ sectorC ∪ sectorD = Set.univ :=
  sectorA_eq_strictlyLargeCone ▸ strictlyLargeCone_union_sectors

/-- Global planar objective combining `radialQGExample` in the `ℓ^∞` radial norm with
`cuspAngularProfile` in the angular ratio, satisfying `(1 / 2, 1)`-weak quasar-convexity and
`1`-local quadratic growth (`μ > ρ`) while failing weak convexity, quasiconvexity, star
quasiconvexity, and quasar-convexity. -/
noncomputable def ppmApplicationExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) 0
    (radialQGExample (max |x 0| |x 1|) *
      cuspAngularProfile (min |x 0| |x 1| / max |x 0| |x 1|))

theorem ppmApplicationExample_def (x : EuclideanSpace ℝ (Fin 2)) :
    ppmApplicationExample x =
      @ite _ (x = 0) (Classical.propDecidable _) 0
        (radialQGExample (max |x 0| |x 1|) *
          cuspAngularProfile (min |x 0| |x 1| / max |x 0| |x 1|)) := rfl

@[simp] theorem ppmApplicationExample_zero : ppmApplicationExample 0 = 0 := by
  rw [ppmApplicationExample_def]; exact ite_eq_left rfl

private lemma max_abs_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < max |x 0| |x 1| := by
  by_contra hle; push Not at hle
  have h0 : x 0 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have h1 : x 1 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  exact hx (by ext i; fin_cases i <;> assumption)

private lemma min_div_max_mem_Icc (x : EuclideanSpace ℝ (Fin 2)) :
    min |x 0| |x 1| / max |x 0| |x 1| ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · have hm : 0 < max |x 0| |x 1| := max_abs_pos_of_ne_zero hx
    exact ⟨le_trans (by norm_num) (div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hm.le),
      (div_le_one hm).2 min_le_max⟩

/-- Sector evaluation of `ppmApplicationExample` on `strictlyLargeCone \ {0}`. -/
theorem ppmApplicationExample_of_mem_strictlyLargeCone {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ strictlyLargeCone) (hx0 : x ≠ 0) :
    ppmApplicationExample x = radialQGExample (x 0) * cuspAngularProfile (x 1 / x 0) := by
  rw [ppmApplicationExample_def, ite_eq_right hx0]
  rw [mem_strictlyLargeCone_iff] at hx
  have hle : |x 1| ≤ |x 0| := by rw [abs_of_nonneg hx.1]; exact abs_le.2 ⟨hx.2.1, hx.2.2⟩
  have hdiv : |x 1| / x 0 = |x 1 / x 0| := by rw [abs_div, abs_of_nonneg hx.1]
  rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg hx.1, hdiv, cuspAngularProfile_abs]

/-- Sector evaluation of `ppmApplicationExample` on `sectorB \ {0}`. -/
theorem ppmApplicationExample_of_mem_sectorB {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorB) (hx0 : x ≠ 0) :
    ppmApplicationExample x = radialQGExample (x 1) * cuspAngularProfile (x 0 / x 1) := by
  rw [ppmApplicationExample_def, ite_eq_right hx0]
  rw [mem_sectorB_iff] at hx
  have hle : |x 0| ≤ |x 1| := by rw [abs_of_nonneg hx.1]; exact abs_le.2 ⟨hx.2.1, hx.2.2⟩
  have hdiv : |x 0| / x 1 = |x 0 / x 1| := by rw [abs_div, abs_of_nonneg hx.1]
  rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg hx.1, hdiv, cuspAngularProfile_abs]

/-- Sector evaluation of `ppmApplicationExample` on `sectorC \ {0}`. -/
theorem ppmApplicationExample_of_mem_sectorC {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorC) (hx0 : x ≠ 0) :
    ppmApplicationExample x = radialQGExample (-x 0) * cuspAngularProfile (x 1 / (-x 0)) := by
  rw [ppmApplicationExample_def, ite_eq_right hx0]
  rw [mem_sectorC_iff] at hx
  have hle : |x 1| ≤ |x 0| := by
    rw [abs_of_nonpos hx.1]; exact abs_le.2 ⟨by linarith [hx.2.1], hx.2.2⟩
  have hdiv : |x 1| / (-x 0) = |x 1 / (-x 0)| := by
    rw [abs_div, abs_of_nonneg (by linarith [hx.1] : 0 ≤ -x 0)]
  rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos hx.1, hdiv, cuspAngularProfile_abs]

/-- Sector evaluation of `ppmApplicationExample` on `sectorD \ {0}`. -/
theorem ppmApplicationExample_of_mem_sectorD {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorD) (hx0 : x ≠ 0) :
    ppmApplicationExample x = radialQGExample (-x 1) * cuspAngularProfile (x 0 / (-x 1)) := by
  rw [ppmApplicationExample_def, ite_eq_right hx0]
  rw [mem_sectorD_iff] at hx
  have hle : |x 0| ≤ |x 1| := by
    rw [abs_of_nonpos hx.1]; exact abs_le.2 ⟨by linarith [hx.2.1], hx.2.2⟩
  have hdiv : |x 0| / (-x 1) = |x 0 / (-x 1)| := by
    rw [abs_div, abs_of_nonneg (by linarith [hx.1] : 0 ≤ -x 1)]
  rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos hx.1, hdiv, cuspAngularProfile_abs]

/-- Continuity of `ppmApplicationExample` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_ppmApplicationExample : Continuous ppmApplicationExample := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hmax : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ max |x 0| |x 1|) :=
    hc0.abs.max hc1.abs
  have hmin : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ min |x 0| |x 1|) :=
    hc0.abs.min hc1.abs
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    have hbound : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖ppmApplicationExample y‖ ≤ 2 * radialQGExample (max |y 0| |y 1|) := fun y ↦ by
      by_cases hy0 : y = 0
      · rw [hy0, ppmApplicationExample_zero, norm_zero]; simp
      · rw [ppmApplicationExample_def, ite_eq_right hy0]
        have hbounds := cuspAngularProfile_bounds (min_div_max_mem_Icc y)
        have hnn := radialQGExample_nonneg (max |y 0| |y 1|)
        have hc_nn : 0 ≤ cuspAngularProfile (min |y 0| |y 1| / max |y 0| |y 1|) := by
          linarith [hbounds.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hc_nn]
        nlinarith [hbounds.2]
    have hBcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        2 * radialQGExample (max |y 0| |y 1|)) :=
      continuous_const.mul (contDiff_radialQGExample.continuous.comp hmax)
    have hB0 : (2 : ℝ) * radialQGExample
        (max |(0 : EuclideanSpace ℝ (Fin 2)) 0| |(0 : EuclideanSpace ℝ (Fin 2)) 1|) = 0 := by simp
    have hBtend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
        2 * radialQGExample (max |y 0| |y 1|)) (𝓝 0) (𝓝 0) := by
      rw [← hB0]; exact (hBcont.continuousAt (x := 0)).tendsto
    rw [ContinuousAt, ppmApplicationExample_zero]
    exact squeeze_zero_norm hbound hBtend
  · have hm_pos : 0 < max |x 0| |x 1| := max_abs_pos_of_ne_zero hx0
    have hcont_g : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          radialQGExample (max |y 0| |y 1|) *
            cuspAngularProfile (min |y 0| |y 1| / max |y 0| |y 1|)) x :=
      (contDiff_radialQGExample.continuous.continuousAt.comp hmax.continuousAt).mul
        (continuous_cuspAngularProfile.continuousAt.comp
          (hmin.continuousAt.div hmax.continuousAt hm_pos.ne'))
    have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        radialQGExample (max |y 0| |y 1|) *
          cuspAngularProfile (min |y 0| |y 1| / max |y 0| |y 1|)) =ᶠ[𝓝 x]
        ppmApplicationExample := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      rw [ppmApplicationExample_def, ite_eq_right hy]
    exact hcont_g.congr hev

/-- Lower semicontinuity of the extended-real lift of `ppmApplicationExample`. -/
theorem lowerSemicontinuous_coe_ppmApplicationExample :
    LowerSemicontinuous (fun x ↦ (ppmApplicationExample x : EReal)) :=
  (continuous_coe_real_ereal.comp continuous_ppmApplicationExample).lowerSemicontinuous

/-- Properness of the extended-real lift of `ppmApplicationExample`. -/
theorem isProper_coe_ppmApplicationExample :
    TauCeti.IsProper (fun x ↦ (ppmApplicationExample x : EReal)) :=
  TauCeti.isProper_coe ppmApplicationExample

private lemma ppmApplicationExample_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ppmApplicationExample x := by
  by_cases hx0 : x = 0
  · rw [hx0, ppmApplicationExample_zero]
  · rw [ppmApplicationExample_def, ite_eq_right hx0]
    exact mul_nonneg (radialQGExample_nonneg _)
      (by linarith [(cuspAngularProfile_bounds (min_div_max_mem_Icc x)).1])

private lemma ppmApplicationExample_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < ppmApplicationExample x := by
  rw [ppmApplicationExample_def, ite_eq_right hx]
  have hm : 0 < max |x 0| |x 1| := max_abs_pos_of_ne_zero hx
  have hr : 0 < radialQGExample (max |x 0| |x 1|) := radialQGExample_pos_of_ne_zero hm.ne'
  have hc : 1 ≤ cuspAngularProfile (min |x 0| |x 1| / max |x 0| |x 1|) :=
    (cuspAngularProfile_bounds (min_div_max_mem_Icc x)).1
  nlinarith

/-- Unique global minimizer of `ppmApplicationExample` at `0`. -/
theorem argminUniv_ppmApplicationExample : argminUniv ppmApplicationExample = {0} := by
  ext x; rw [mem_argminUniv_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hx0 ↦ ?_, fun hx y ↦ ?_⟩
  · have hle := hx 0; rw [ppmApplicationExample_zero] at hle
    linarith [ppmApplicationExample_pos_of_ne_zero hx0]
  · rw [hx, ppmApplicationExample_zero]; exact ppmApplicationExample_nonneg y

/-- `ppmApplicationExample` satisfies `1`-local quadratic growth at `0` for every
`ζ ∈ (0, 1)`. -/
theorem hasLocalQuadraticGrowth_ppmApplicationExample :
    ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, HasLocalQuadraticGrowth 1 ζ ppmApplicationExample 0 := by
  intro ζ hζ
  refine hasLocalQuadraticGrowth_iff.2 ⟨hζ.1, fun x hx ↦ ?_⟩
  rw [mem_zetaSublevel_iff, ppmApplicationExample_zero, zero_add] at hx
  by_cases hx0 : x = 0
  · subst hx0; simp [ppmApplicationExample_zero]
  · let m : ℝ := max |x 0| |x 1|
    have hm_pos : 0 < m := max_abs_pos_of_ne_zero hx0
    have hc_ge : 1 ≤ cuspAngularProfile (min |x 0| |x 1| / m) :=
      (cuspAngularProfile_bounds (min_div_max_mem_Icc x)).1
    have hrad_le : radialQGExample m ≤ ppmApplicationExample x := by
      rw [ppmApplicationExample_def, ite_eq_right hx0]
      nlinarith [radialQGExample_nonneg m]
    have hm_lt : m < 1 := by
      by_contra hge; push Not at hge
      linarith [radialQGExample_ge_one_of_abs_ge_one m (by rwa [abs_of_pos hm_pos]), hrad_le, hζ.2]
    have hrad_eq : radialQGExample m = m ^ 2 :=
      radialQGExample_of_abs_le_one (by rw [abs_of_pos hm_pos]; exact hm_lt.le)
    have hnorm_le : ‖x - 0‖ ^ 2 ≤ 2 * m ^ 2 := by
      rw [sub_zero, norm_sq_eucl2]
      have h0 : x 0 ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h1 : x 1 ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs (x 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith
    have hm_sq_le : m ^ 2 ≤ ppmApplicationExample x := hrad_eq ▸ hrad_le
    rw [sub_zero] at hnorm_le
    rw [ppmApplicationExample_zero, sub_zero]
    linarith

/-- `ppmApplicationExample` is `(1 / 2, 1)`-weakly quasar-convex on `EuclideanSpace ℝ (Fin 2)`
with respect to `0`. -/
theorem isWeaklyQuasarConvex_ppmApplicationExample :
    IsWeaklyQuasarConvex (1 / 2) 1 ppmApplicationExample 0 := by
  have hmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminUniv ppmApplicationExample := by
    rw [argminUniv_ppmApplicationExample]; rfl
  refine isWeaklyQuasarConvex_iff.2 ⟨by norm_num, ⟨by norm_num, by norm_num⟩, hmin,
    fun x lam hlam ↦ ?_⟩
  rw [smul_zero, zero_add, ppmApplicationExample_zero, mul_zero, zero_add, sub_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_mul, one_mul]
  by_cases hx0 : x = 0
  · subst hx0; simp [ppmApplicationExample_zero]
  by_cases hlam1 : lam = 1
  · subst hlam1; simp only [sub_self, zero_smul, ppmApplicationExample_zero]
    have hnn := ppmApplicationExample_nonneg x
    nlinarith [sq_nonneg ‖x‖]
  have h1lam_pos : 0 < 1 - lam := sub_pos.2 (lt_of_le_of_ne hlam.2 hlam1)
  have hsmul_ne : (1 - lam) • x ≠ 0 := smul_ne_zero h1lam_pos.ne' hx0
  let m : ℝ := max |x 0| |x 1|
  let r : ℝ := min |x 0| |x 1|
  have hm_pos : 0 < m := max_abs_pos_of_ne_zero hx0
  have hmax_smul : max |((1 - lam) • x) 0| |((1 - lam) • x) 1| = (1 - lam) * m := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h1lam_pos]
    exact (mul_max_of_nonneg _ _ h1lam_pos.le).symm
  have hmin_smul : min |((1 - lam) • x) 0| |((1 - lam) • x) 1| = (1 - lam) * r := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h1lam_pos]
    exact (mul_min_of_nonneg _ _ h1lam_pos.le).symm
  have hdiv_smul : ((1 - lam) * r) / ((1 - lam) * m) = r / m := by
    field_simp [h1lam_pos.ne', hm_pos.ne']
  rw [ppmApplicationExample_def, ppmApplicationExample_def, ite_eq_right hsmul_ne,
    ite_eq_right hx0, hmax_smul, hmin_smul, hdiv_smul]
  have hbounds := cuspAngularProfile_bounds (min_div_max_mem_Icc x)
  have hrad :=
    (isWeaklyQuasarConvex_iff.1 (isWeaklyQuasarConvex_radialQGExample (1 / 4) le_rfl)).2.2.2
      m lam hlam
  simp only [zero_add, smul_eq_mul, radialQGExample_zero, mul_zero, sub_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_mul, Real.norm_eq_abs, sq_abs] at hrad
  have hmul := mul_le_mul_of_nonneg_right hrad
    (by linarith [hbounds.1] : 0 ≤ cuspAngularProfile (r / m))
  have hm_sq_le : m ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eucl2]
    rcases max_choice |x 0| |x 1| with h | h <;> dsimp [m] <;> rw [h, sq_abs]
    · linarith [sq_nonneg (x 1)]
    · linarith [sq_nonneg (x 0)]
  have hquad_nn : 0 ≤ lam * (1 - lam) := mul_nonneg hlam.1 (sub_nonneg.2 hlam.2)
  have h1 : m ^ 2 * cuspAngularProfile (r / m) ≤ ‖x‖ ^ 2 * 2 :=
    mul_le_mul hm_sq_le hbounds.2 (by linarith [hbounds.1]) (sq_nonneg ‖x‖)
  nlinarith

/-- `ppmApplicationExample` is not `ρ`-weakly convex on `EuclideanSpace ℝ (Fin 2)` for any
`ρ ≥ 0`. -/
theorem not_isWeaklyConvex_ppmApplicationExample :
    ∀ ρ ≥ 0, ¬ IsWeaklyConvex ρ ppmApplicationExample := by
  refine cusp_plane_not_isWeaklyConvexOn one_pos fun s hs ↦ ?_
  have hp_mem : (!₂[1, -s] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; change 0 ≤ (1 : ℝ) ∧ -(1 : ℝ) ≤ -s ∧ -s ≤ 1
    exact ⟨by norm_num, by linarith [hs.2], by linarith [hs.1]⟩
  have hq_mem : (!₂[1, s] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; change 0 ≤ (1 : ℝ) ∧ -(1 : ℝ) ≤ s ∧ s ≤ 1
    exact ⟨by norm_num, by linarith [hs.1], by linarith [hs.2]⟩
  have hm_mem : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; simp
  have hrad1 : radialQGExample 1 = 1 := by
    rw [radialQGExample_of_abs_le_one (by norm_num)]; norm_num
  refine ⟨mem_univ _, mem_univ _, ?_, ?_, ?_⟩
  · rw [ppmApplicationExample_of_mem_strictlyLargeCone hp_mem
      (ne_zero_of_fst_ne_zero (by norm_num))]
    change radialQGExample 1 * cuspAngularProfile (-s / 1) = 1 * cuspAngularProfile (-s)
    rw [hrad1, div_one]
  · rw [ppmApplicationExample_of_mem_strictlyLargeCone hq_mem
      (ne_zero_of_fst_ne_zero (by norm_num))]
    change radialQGExample 1 * cuspAngularProfile (s / 1) = 1 * cuspAngularProfile s
    rw [hrad1, div_one]
  · rw [ppmApplicationExample_of_mem_strictlyLargeCone hm_mem
      (ne_zero_of_fst_ne_zero (by norm_num))]
    change radialQGExample 1 * cuspAngularProfile (0 / 1) = 1 * cuspAngularProfile 0
    rw [hrad1, zero_div]

private lemma ppmApplicationExample_ray_vals :
    ppmApplicationExample !₂[9, 0] = 18 ∧
    ppmApplicationExample !₂[27 / 2, 0] = 27 / 2 := by
  obtain ⟨h9, h135⟩ := radialQGExample_witness_vals
  have h9_mem : (!₂[9, 0] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; norm_num
  have h135_mem : (!₂[27 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; norm_num
  refine ⟨?_, ?_⟩
  · rw [ppmApplicationExample_of_mem_strictlyLargeCone h9_mem
      (ne_zero_of_fst_ne_zero (by norm_num))]
    change radialQGExample 9 * cuspAngularProfile (0 / 9) = 18
    rw [h9, zero_div, cuspAngularProfile_zero]; norm_num
  · rw [ppmApplicationExample_of_mem_strictlyLargeCone h135_mem
      (ne_zero_of_fst_ne_zero (by norm_num))]
    change radialQGExample (27 / 2) * cuspAngularProfile (0 / (27 / 2)) = 27 / 2
    rw [h135, zero_div, cuspAngularProfile_zero]; norm_num

/-- `ppmApplicationExample` is not star quasi-convex at `0`. -/
theorem not_isStarQuasiconvex_ppmApplicationExample :
    ¬ IsStarQuasiconvex ppmApplicationExample 0 := by
  intro hsqc
  obtain ⟨h9, h135⟩ := ppmApplicationExample_ray_vals
  have hineq := (isStarQuasiconvex_iff.1 hsqc) !₂[27 / 2, 0] (1 / 3)
    ⟨by norm_num, by norm_num⟩
  have hmid : (1 / 3 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
      (1 - 1 / 3 : ℝ) • !₂[27 / 2, 0] = !₂[9, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  rw [hmid, h9, ppmApplicationExample_zero, h135] at hineq
  norm_num at hineq

/-- `ppmApplicationExample` is not quasiconvex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_quasiconvexOn_ppmApplicationExample :
    ¬ QuasiconvexOn ℝ Set.univ ppmApplicationExample := fun hqc ↦
  not_isStarQuasiconvex_ppmApplicationExample (hqc.isStarQuasiconvexOn (mem_univ 0))

/-- `ppmApplicationExample` is not `γ`-quasar-convex at `0` for any `γ ∈ (0, 1]`. -/
theorem not_isQuasarConvex_ppmApplicationExample :
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ¬ IsQuasarConvex γ ppmApplicationExample 0 := by
  intro γ hγ hqc
  obtain ⟨h9, h135⟩ := ppmApplicationExample_ray_vals
  have hineq := (isQuasarConvex_iff.1 hqc).2.2 !₂[27 / 2, 0] (1 / 3)
    ⟨by norm_num, by norm_num⟩
  have hmid : (1 / 3 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
      (1 - 1 / 3 : ℝ) • !₂[27 / 2, 0] = !₂[9, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  rw [hmid, h9, ppmApplicationExample_zero, h135] at hineq
  linarith [hγ.1]

/-- Explicit nonzero initial point `x₀ = !₂[1 / 2, 1 / 4]` lying strictly below the sublevel
threshold `ppmApplicationExample x₀ < 1`. -/
theorem exists_nonzero_ppmApplicationExample_lt_one :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 ∧ ppmApplicationExample x₀ < 1 := by
  refine ⟨!₂[1 / 2, 1 / 4], ne_zero_of_fst_ne_zero (by norm_num), ?_⟩
  have hmem : (!₂[1 / 2, 1 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]; norm_num
  rw [ppmApplicationExample_of_mem_strictlyLargeCone hmem (ne_zero_of_fst_ne_zero (by norm_num))]
  change radialQGExample (1 / 2) * cuspAngularProfile ((1 / 4) / (1 / 2)) < 1
  rw [radialQGExample_of_abs_le_one (by norm_num)]
  have hle2 := cuspAngularProfile_le_two ((1 / 4) / (1 / 2))
  nlinarith

end PPMApplicationExample

end NonsmoothOptimization
