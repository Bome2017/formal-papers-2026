module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
   Dionisio-Félix Yáñez, "Data dependent Shepard approximation through and adaptive modification
   of the shape parameter", arXiv:2606.20332, https://arxiv.org/abs/2606.20332. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kernels, Adaptive Weights, and Exponential Bounds for Data-Dependent Shepard Interpolation

Formalization of the foundational sections of José Kuruc, Juan Ruiz-Álvarez, Bo Wang, and
Dionisio F. Yáñez, *Data dependent Shepard approximation through an adaptive modification of the
shape parameter* (`arXiv:2606.20332`, `main_arxiv.tex`), covering
Sections 1–2 and Appendix A:

1. **Cutoff operator and radial basis kernels**: the positive-part cutoff `posPart` and the radial
   basis profiles from Table 1 (`gaussianRBF`, `maternC2RBF`, `maternC4RBF`, `wendlandC2RBF`,
   `wendlandC4RBF`) together with the inverse multiquadric `imqRBF` from Appendix A.2 (note that
   the IMQ row in Table 1 is commented out in the TeX source), their nonnegativity, positivity,
   compact support, continuity, antitonicity on `[0, ∞)`, connection to `Wendland.wendlandPhi31`,
   and discrete-delta concentration as `ε → ∞`.
2. **Shepard operators**: normalized weighted averages `shepardInterp`, classical radial Shepard
   `classicalShepardInterp`, and data-dependent adaptive Shepard `adaptiveShepardInterp`, with
   constant reproduction, convex-hull (no-oscillation) enclosure, and compact-support nodal
   interpolation.
3. **Adaptive shape parameter and smoothness indicators**: the Gaussian-like decay function
   `decayWeight`, adaptive shape parameter `adaptiveShape`, and `harmonicMean`, proving the
   harmonic-mean identity, sharp bounds, the P1 smooth-region convergence rate, and the P2
   wrong-side trigger lemma.
4. **Appendix A exponential decay bounds**: the `ExpDecayBound` predicate and exponential upper
   bounds (with sharp constants and counterexamples where the source constants or claims require
   adjustment) across all six radial kernels.

## Main declarations

* `AdaptiveShepard.posPart`, `AdaptiveShepard.posPart_def`, `AdaptiveShepard.posPart_nonneg`,
  `AdaptiveShepard.posPart_of_nonneg`, `AdaptiveShepard.posPart_of_nonpos`,
  `AdaptiveShepard.posPart_le_one_of_nonneg`, `AdaptiveShepard.posPart_mono`.
* `AdaptiveShepard.gaussianRBF`, `AdaptiveShepard.maternC2RBF`, `AdaptiveShepard.maternC4RBF`,
  `AdaptiveShepard.wendlandC2RBF`, `AdaptiveShepard.wendlandC4RBF`, `AdaptiveShepard.imqRBF`,
  together with `_def`, `_zero`, positivity/nonnegativity, compact-support vanishing, continuity,
  antitonicity on `Set.Ici 0`, `AdaptiveShepard.wendlandC2RBF_eq_mul_wendlandPhi31`,
  `AdaptiveShepard.contDiff_wendlandC2RBF_abs`, and `ε → ∞` discrete-delta limits.
* `AdaptiveShepard.shepardInterp`, `AdaptiveShepard.classicalShepardInterp`,
  `AdaptiveShepard.adaptiveShepardInterp`,
  `AdaptiveShepard.classicalShepardInterp_eq_adaptiveShepardInterp`,
  `AdaptiveShepard.shepardInterp_const_eq`, `AdaptiveShepard.shepardInterp_mem_Icc`,
  `AdaptiveShepard.adaptiveShepardInterp_eq_at_node`.
* `AdaptiveShepard.decayWeight`, `AdaptiveShepard.adaptiveShape`, `AdaptiveShepard.harmonicMean`,
  `AdaptiveShepard.min_le_harmonicMean`, `AdaptiveShepard.harmonicMean_le_max`,
  `AdaptiveShepard.le_adaptiveShape`, `AdaptiveShepard.adaptiveShape_le`,
  `AdaptiveShepard.adaptiveShape_sub_smooth_limit_le`,
  `AdaptiveShepard.adaptiveShape_sub_smooth_limit_isBigO`,
  `AdaptiveShepard.not_adaptiveShape_sub_self_isBigO`,
  `AdaptiveShepard.adaptiveShape_eq_harmonicMean`,
  `AdaptiveShepard.mul_le_adaptiveShape_of_log_le`.
* `AdaptiveShepard.ExpDecayBound`, `AdaptiveShepard.ExpDecayBound_def`,
  `AdaptiveShepard.expDecayBound_gaussianRBF_p2`,
  `AdaptiveShepard.expDecayBound_gaussianRBF_repaired`,
  `AdaptiveShepard.not_expDecayBound_gaussianRBF_one`,
  `AdaptiveShepard.not_expDecayBound_imqRBF`,
  `AdaptiveShepard.expDecayBound_maternC2RBF_repaired`,
  `AdaptiveShepard.not_expDecayBound_maternC2RBF_one`,
  `AdaptiveShepard.expDecayBound_maternC4RBF`,
  `AdaptiveShepard.expDecayBound_wendlandC2RBF`,
  `AdaptiveShepard.expDecayBound_wendlandC2RBF_sharp`,
  `AdaptiveShepard.expDecayBound_wendlandC4RBF`,
  `AdaptiveShepard.expDecayBound_wendlandC4RBF_sharp`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2606.20332`):
* Section 1 (`\eqref{shepard1}`, `\eqref{shepard2}`, Table 1 `\label{tabla1nucleos}`):
  `AdaptiveShepard.shepardInterp`, `AdaptiveShepard.classicalShepardInterp`,
  `AdaptiveShepard.gaussianRBF`, `AdaptiveShepard.maternC2RBF`, `AdaptiveShepard.maternC4RBF`,
  `AdaptiveShepard.wendlandC2RBF`, `AdaptiveShepard.wendlandC4RBF`.
* Section 2 (`\eqref{int_shepard}`, `\eqref{tildegamma_new}`, `\eqref{gx}`, `\ref{P1sm1d_new}`,
  `\ref{P2sm1d_new}`, Proposition `\label{prop1}`, cutoff `(·)_+`):
  `AdaptiveShepard.adaptiveShepardInterp`, `AdaptiveShepard.decayWeight`,
  `AdaptiveShepard.adaptiveShape`, `AdaptiveShepard.harmonicMean`, `AdaptiveShepard.posPart`,
  `AdaptiveShepard.adaptiveShape_sub_smooth_limit_isBigO`,
  `AdaptiveShepard.adaptiveShape_eq_harmonicMean`,
  `AdaptiveShepard.mul_le_adaptiveShape_of_log_le`.
* Appendix A (`\label{apendice}`, `\eqref{eq:expbound}`): `AdaptiveShepard.imqRBF`,
  `AdaptiveShepard.ExpDecayBound`, and the kernel-by-kernel bounds in Subsections A.1–A.4.

-/

@[expose] public section

open Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

/-! ### 1. Positive-Part Cutoff and Radial Basis Kernels -/

/-- The positive-part cutoff operator `(x)_+ = max x 0` on `ℝ`. -/
def posPart (x : ℝ) : ℝ :=
  max x 0

/-- Definitional unfolding of `AdaptiveShepard.posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 :=
  rfl

/-- `posPart x` is always nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

/-- On `0 ≤ x`, `posPart x` equals `x`. -/
@[simp, grind =]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_left hx

/-- On `x ≤ 0`, `posPart x` equals `0`. -/
@[simp, grind =]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_right hx

/-- For `0 ≤ r`, the shifted cutoff `posPart (1 - r)` is at most `1`. -/
theorem posPart_le_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : posPart (1 - r) ≤ 1 :=
  max_le (sub_le_self 1 hr) zero_le_one

/-- `posPart` is monotone on `ℝ`. -/
theorem posPart_mono : Monotone posPart :=
  fun _ _ h ↦ max_le_max_right 0 h

/-- `posPart` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_posPart : Continuous posPart :=
  continuous_id.max continuous_const

/-- The Gaussian radial basis kernel `r ↦ exp (-r ^ 2)`. -/
noncomputable def gaussianRBF (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2)

/-- Definitional unfolding of `AdaptiveShepard.gaussianRBF`. -/
theorem gaussianRBF_def (r : ℝ) : gaussianRBF r = Real.exp (-r ^ 2) :=
  rfl

/-- Value of `gaussianRBF` at `0`. -/
@[simp, grind =]
theorem gaussianRBF_zero : gaussianRBF 0 = 1 := by
  simp [gaussianRBF]

/-- `gaussianRBF` is strictly positive everywhere on `ℝ`. -/
theorem gaussianRBF_pos (r : ℝ) : 0 < gaussianRBF r :=
  Real.exp_pos _

/-- `gaussianRBF` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_gaussianRBF : Continuous gaussianRBF := by
  unfold gaussianRBF
  fun_prop

/-- `gaussianRBF` is antitone on `[0, ∞)`. -/
theorem antitoneOn_gaussianRBF : AntitoneOn gaussianRBF (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hle
  dsimp only [gaussianRBF]
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hr₁ hle 2))

/-- The Matérn `C^2` radial basis kernel `r ↦ exp (-r) * (1 + r)`. -/
noncomputable def maternC2RBF (r : ℝ) : ℝ :=
  Real.exp (-r) * (1 + r)

/-- Definitional unfolding of `AdaptiveShepard.maternC2RBF`. -/
theorem maternC2RBF_def (r : ℝ) : maternC2RBF r = Real.exp (-r) * (1 + r) :=
  rfl

/-- Value of `maternC2RBF` at `0`. -/
@[simp, grind =]
theorem maternC2RBF_zero : maternC2RBF 0 = 1 := by
  simp [maternC2RBF]

/-- `maternC2RBF` is strictly positive on `[0, ∞)`. -/
theorem maternC2RBF_pos {r : ℝ} (hr : 0 ≤ r) : 0 < maternC2RBF r :=
  mul_pos (Real.exp_pos _) (by linarith)

/-- `maternC2RBF` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_maternC2RBF : Continuous maternC2RBF := by
  unfold maternC2RBF
  fun_prop

/-- `maternC2RBF` is antitone on `[0, ∞)`. -/
theorem antitoneOn_maternC2RBF : AntitoneOn maternC2RBF (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_maternC2RBF.continuousOn ?_ ?_
  · refine Differentiable.differentiableOn ?_
    unfold maternC2RBF
    fun_prop
  · intro r hr
    rw [interior_Ici] at hr
    have hderiv : HasDerivAt maternC2RBF (-r * Real.exp (-r)) r := by
      unfold maternC2RBF
      convert ((hasDerivAt_neg r).exp).mul ((hasDerivAt_id' r).const_add 1) using 1
      ring
    rw [hderiv.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (Real.exp_pos _).le

/-- The Matérn `C^4` radial basis kernel `r ↦ exp (-r) * (3 + 3 * r + r ^ 2)`. -/
noncomputable def maternC4RBF (r : ℝ) : ℝ :=
  Real.exp (-r) * (3 + 3 * r + r ^ 2)

/-- Definitional unfolding of `AdaptiveShepard.maternC4RBF`. -/
theorem maternC4RBF_def (r : ℝ) : maternC4RBF r = Real.exp (-r) * (3 + 3 * r + r ^ 2) :=
  rfl

/-- Value of `maternC4RBF` at `0`. -/
@[simp, grind =]
theorem maternC4RBF_zero : maternC4RBF 0 = 3 := by
  simp [maternC4RBF]

/-- `maternC4RBF` is strictly positive everywhere on `ℝ`. -/
theorem maternC4RBF_pos (r : ℝ) : 0 < maternC4RBF r := by
  refine mul_pos (Real.exp_pos _) ?_
  nlinarith [sq_nonneg (r + 3 / 2)]

/-- `maternC4RBF` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_maternC4RBF : Continuous maternC4RBF := by
  unfold maternC4RBF
  fun_prop

/-- `maternC4RBF` is antitone on `[0, ∞)`. -/
theorem antitoneOn_maternC4RBF : AntitoneOn maternC4RBF (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_maternC4RBF.continuousOn ?_ ?_
  · refine Differentiable.differentiableOn ?_
    unfold maternC4RBF
    fun_prop
  · intro r hr
    rw [interior_Ici] at hr
    have hderiv : HasDerivAt maternC4RBF (-r * (1 + r) * Real.exp (-r)) r := by
      unfold maternC4RBF
      have hpoly : HasDerivAt (fun s : ℝ ↦ 3 + 3 * s + s ^ 2) (3 + 2 * r) r := by
        convert ((hasDerivAt_const r (3 : ℝ)).add ((hasDerivAt_id' r).const_mul 3)).add
          ((hasDerivAt_id' r).pow 2) using 1
        ring
      convert ((hasDerivAt_neg r).exp).mul hpoly using 1
      ring
    rw [hderiv.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (by linarith [hr.le]))
      (Real.exp_pos _).le

/-- The Wendland `C^2` radial basis kernel `r ↦ (posPart (1 - r)) ^ 4 * (4 * r + 1)`. -/
def wendlandC2RBF (r : ℝ) : ℝ :=
  posPart (1 - r) ^ 4 * (4 * r + 1)

/-- Definitional unfolding of `AdaptiveShepard.wendlandC2RBF`. -/
theorem wendlandC2RBF_def (r : ℝ) : wendlandC2RBF r = posPart (1 - r) ^ 4 * (4 * r + 1) :=
  rfl

/-- Value of `wendlandC2RBF` at `0`. -/
@[simp, grind =]
theorem wendlandC2RBF_zero : wendlandC2RBF 0 = 1 := by
  simp [wendlandC2RBF]

/-- `wendlandC2RBF` vanishes identically for `1 ≤ r`. -/
@[simp, grind =]
theorem wendlandC2RBF_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandC2RBF r = 0 := by
  simp [wendlandC2RBF, sub_nonpos.mpr hr]

/-- `wendlandC2RBF` is nonnegative on `[0, ∞)`. -/
theorem wendlandC2RBF_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ wendlandC2RBF r :=
  mul_nonneg (pow_nonneg (posPart_nonneg _) 4) (by linarith)

/-- `wendlandC2RBF` is strictly positive on `[0, 1)`. -/
theorem wendlandC2RBF_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < wendlandC2RBF r := by
  rw [wendlandC2RBF, posPart_of_nonneg (sub_nonneg.mpr hr1.le)]
  exact mul_pos (pow_pos (sub_pos.mpr hr1) 4) (by linarith)

/-- `wendlandC2RBF` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_wendlandC2RBF : Continuous wendlandC2RBF := by
  unfold wendlandC2RBF
  fun_prop

private lemma antitoneOn_Ici_of_Icc_one {f : ℝ → ℝ} (hnonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hsupp : ∀ r, 1 ≤ r → f r = 0) (hIcc : AntitoneOn f (Set.Icc 0 1)) :
    AntitoneOn f (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rcases le_or_gt 1 r₂ with h1r₂ | hr₂1
  · rw [hsupp r₂ h1r₂]
    exact hnonneg r₁ hr₁
  · exact hIcc ⟨hr₁, hle.trans hr₂1.le⟩ ⟨hr₂, hr₂1.le⟩ hle

/-- `wendlandC2RBF` is antitone on `[0, ∞)`. -/
theorem antitoneOn_wendlandC2RBF : AntitoneOn wendlandC2RBF (Set.Ici 0) := by
  refine antitoneOn_Ici_of_Icc_one (fun _ hr ↦ wendlandC2RBF_nonneg hr)
    (fun _ hr ↦ wendlandC2RBF_of_one_le hr) ?_
  let p : ℝ → ℝ := fun r ↦ (1 - r) ^ 4 * (4 * r + 1)
  have hp_eq : EqOn wendlandC2RBF p (Set.Icc 0 1) := fun r hr ↦ by
    simp [wendlandC2RBF, p, sub_nonneg.mpr hr.2]
  have hp_anti : AntitoneOn p (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
    intro r hr
    rw [interior_Icc] at hr
    have hderiv : HasDerivAt p (-20 * r * (1 - r) ^ 3) r := by
      dsimp only [p]
      convert ((((hasDerivAt_id' r).const_sub 1).pow 4)).mul
        (((hasDerivAt_id' r).const_mul 4).add_const 1) using 1
      norm_num
      ring
    rw [hderiv.deriv]
    have hr1 : -(20 * r) ≤ 0 := by linarith [hr.1]
    have hr2 : 0 ≤ (1 - r) ^ 3 := pow_nonneg (sub_nonneg.mpr hr.2.le) 3
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hr1 hr2]
  exact hp_anti.congr hp_eq.symm

/-- Bridge to `Wendland.wendlandPhi31`: `wendlandC2RBF r = 20 * Wendland.wendlandPhi31 r` on `ℝ`. -/
theorem wendlandC2RBF_eq_mul_wendlandPhi31 (r : ℝ) :
    wendlandC2RBF r = 20 * Wendland.wendlandPhi31 r := by
  rw [Wendland.wendlandPhi31_eq, wendlandC2RBF_def, posPart_def]
  ring

/-- Global `C^2(ℝ)` regularity of `r ↦ wendlandC2RBF |r|` via
`Wendland.contDiff_wendlandPhi31_abs`. -/
theorem contDiff_wendlandC2RBF_abs : ContDiff ℝ 2 (fun r : ℝ ↦ wendlandC2RBF |r|) := by
  have heq : (fun r : ℝ ↦ wendlandC2RBF |r|) = fun r : ℝ ↦ 20 * Wendland.wendlandPhi31 |r| :=
    funext fun r ↦ wendlandC2RBF_eq_mul_wendlandPhi31 |r|
  rw [heq]
  exact contDiff_const.mul Wendland.contDiff_wendlandPhi31_abs

/-- The Wendland `C^4` radial basis kernel
`r ↦ (posPart (1 - r)) ^ 6 * (35 * r ^ 2 + 18 * r + 3)`. -/
def wendlandC4RBF (r : ℝ) : ℝ :=
  posPart (1 - r) ^ 6 * (35 * r ^ 2 + 18 * r + 3)

/-- Definitional unfolding of `AdaptiveShepard.wendlandC4RBF`. -/
theorem wendlandC4RBF_def (r : ℝ) :
    wendlandC4RBF r = posPart (1 - r) ^ 6 * (35 * r ^ 2 + 18 * r + 3) :=
  rfl

/-- Value of `wendlandC4RBF` at `0`. -/
@[simp, grind =]
theorem wendlandC4RBF_zero : wendlandC4RBF 0 = 3 := by
  simp [wendlandC4RBF]

/-- `wendlandC4RBF` vanishes identically for `1 ≤ r`. -/
@[simp, grind =]
theorem wendlandC4RBF_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandC4RBF r = 0 := by
  simp [wendlandC4RBF, sub_nonpos.mpr hr]

/-- `wendlandC4RBF` is nonnegative everywhere on `ℝ`. -/
theorem wendlandC4RBF_nonneg (r : ℝ) : 0 ≤ wendlandC4RBF r := by
  refine mul_nonneg (pow_nonneg (posPart_nonneg _) 6) ?_
  nlinarith [sq_nonneg (35 * r + 9)]

/-- `wendlandC4RBF` is strictly positive for `r < 1`. -/
theorem wendlandC4RBF_pos {r : ℝ} (hr : r < 1) : 0 < wendlandC4RBF r := by
  rw [wendlandC4RBF, posPart_of_nonneg (sub_nonneg.mpr hr.le)]
  refine mul_pos (pow_pos (sub_pos.mpr hr) 6) ?_
  nlinarith [sq_nonneg (35 * r + 9)]

/-- `wendlandC4RBF` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_wendlandC4RBF : Continuous wendlandC4RBF := by
  unfold wendlandC4RBF
  fun_prop

/-- `wendlandC4RBF` is antitone on `[0, ∞)`. -/
theorem antitoneOn_wendlandC4RBF : AntitoneOn wendlandC4RBF (Set.Ici 0) := by
  refine antitoneOn_Ici_of_Icc_one (fun r _ ↦ wendlandC4RBF_nonneg r)
    (fun _ hr ↦ wendlandC4RBF_of_one_le hr) ?_
  let p : ℝ → ℝ := fun r ↦ (1 - r) ^ 6 * (35 * r ^ 2 + 18 * r + 3)
  have hp_eq : EqOn wendlandC4RBF p (Set.Icc 0 1) := fun r hr ↦ by
    simp [wendlandC4RBF, p, sub_nonneg.mpr hr.2]
  have hp_anti : AntitoneOn p (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
    intro r hr
    rw [interior_Icc] at hr
    have hderiv : HasDerivAt p (-56 * r * (5 * r + 1) * (1 - r) ^ 5) r := by
      dsimp only [p]
      have hpoly : HasDerivAt (fun s : ℝ ↦ 35 * s ^ 2 + 18 * s + 3) (70 * r + 18) r := by
        convert (((hasDerivAt_id' r).pow 2).const_mul 35 |>.add
          ((hasDerivAt_id' r).const_mul 18)).add_const 3 using 1
        ring
      convert ((((hasDerivAt_id' r).const_sub 1).pow 6)).mul hpoly using 1
      norm_num
      ring
    rw [hderiv.deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg (sub_nonneg.mpr hr.2.le) 5)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) (by linarith [hr.1])
  exact hp_anti.congr hp_eq.symm

/-- The inverse multiquadric (IMQ) radial basis kernel `r ↦ (1 + r ^ 2) ^ (-(1 / 2 : ℝ))`. -/
noncomputable def imqRBF (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `AdaptiveShepard.imqRBF`. -/
theorem imqRBF_def (r : ℝ) : imqRBF r = (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Value of `imqRBF` at `0`. -/
@[simp, grind =]
theorem imqRBF_zero : imqRBF 0 = 1 := by
  simp [imqRBF]

/-- `imqRBF` is strictly positive everywhere on `ℝ`. -/
theorem imqRBF_pos (r : ℝ) : 0 < imqRBF r := by
  rw [imqRBF]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `imqRBF` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_imqRBF : Continuous imqRBF := by
  unfold imqRBF
  refine Continuous.rpow (by fun_prop) continuous_const fun r ↦ ?_
  exact Or.inl (by positivity)

/-- `imqRBF` is antitone on `[0, ∞)`. -/
theorem antitoneOn_imqRBF : AntitoneOn imqRBF (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hle
  dsimp only [imqRBF]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  gcongr

/-! #### Origin normalization and discrete-delta concentration as `ε → ∞` -/

/-- Normalized `gaussianRBF` at `0` equals `1`. -/
theorem gaussianRBF_mul_zero_div (ε : ℝ) : gaussianRBF (ε * 0) / gaussianRBF 0 = 1 := by
  simp

/-- Normalized `maternC2RBF` at `0` equals `1`. -/
theorem maternC2RBF_mul_zero_div (ε : ℝ) : maternC2RBF (ε * 0) / maternC2RBF 0 = 1 := by
  simp

/-- Normalized `maternC4RBF` at `0` equals `1`. -/
theorem maternC4RBF_mul_zero_div (ε : ℝ) : maternC4RBF (ε * 0) / maternC4RBF 0 = 1 := by
  simp

/-- Normalized `wendlandC2RBF` at `0` equals `1`. -/
theorem wendlandC2RBF_mul_zero_div (ε : ℝ) : wendlandC2RBF (ε * 0) / wendlandC2RBF 0 = 1 := by
  simp

/-- Normalized `wendlandC4RBF` at `0` equals `1`. -/
theorem wendlandC4RBF_mul_zero_div (ε : ℝ) : wendlandC4RBF (ε * 0) / wendlandC4RBF 0 = 1 := by
  simp

/-- Normalized `imqRBF` at `0` equals `1`. -/
theorem imqRBF_mul_zero_div (ε : ℝ) : imqRBF (ε * 0) / imqRBF 0 = 1 := by
  simp

/-- Compact support vanishing for `wendlandC2RBF (ε * r)` when `1 ≤ ε * r`. -/
theorem wendlandC2RBF_mul_eq_zero_of_one_le {ε r : ℝ} (h : 1 ≤ ε * r) :
    wendlandC2RBF (ε * r) = 0 :=
  wendlandC2RBF_of_one_le h

/-- Compact support vanishing for `wendlandC4RBF (ε * r)` when `1 ≤ ε * r`. -/
theorem wendlandC4RBF_mul_eq_zero_of_one_le {ε r : ℝ} (h : 1 ≤ ε * r) :
    wendlandC4RBF (ε * r) = 0 :=
  wendlandC4RBF_of_one_le h

/-- As `ε → ∞`, `gaussianRBF (ε * r) → 0` for every `r > 0`. -/
theorem tendsto_gaussianRBF_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ gaussianRBF (ε * r)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ ↦ ε * r) atTop atTop :=
    tendsto_id.atTop_mul_const hr
  have hsq : Tendsto (fun ε : ℝ ↦ -(ε * r) ^ 2) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmul)
  exact Real.tendsto_exp_atBot.comp hsq

private lemma maternC2RBF_le_exp (x : ℝ) :
    maternC2RBF x ≤ 2 * Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x) := by
  have hadd := Real.add_one_le_exp ((x - 1) / 2)
  have hexp : (1 + x) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp ((1 / 2 : ℝ) * x) := by
    have harg : (x - 1) / 2 = -(1 / 2 : ℝ) + (1 / 2 : ℝ) * x := by ring
    rw [harg, Real.exp_add] at hadd
    linarith
  have hmul : 2 * Real.exp (-x) * ((1 + x) / 2) ≤
      2 * Real.exp (-x) * (Real.exp (-(1 / 2 : ℝ)) * Real.exp ((1 / 2 : ℝ) * x)) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [maternC2RBF_def]
  calc
    Real.exp (-x) * (1 + x) = 2 * Real.exp (-x) * ((1 + x) / 2) := by ring
    _ ≤ 2 * Real.exp (-x) * (Real.exp (-(1 / 2 : ℝ)) * Real.exp ((1 / 2 : ℝ) * x)) := hmul
    _ = 2 * Real.exp (-(1 / 2 : ℝ)) * (Real.exp (-x) * Real.exp ((1 / 2 : ℝ) * x)) := by ring
    _ = 2 * Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma maternC4RBF_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    maternC4RBF x ≤ 8 * Real.exp (-(1 / 2 : ℝ) * x) := by
  have htaylor := Real.sum_le_exp_of_nonneg (x := x / 2) (by linarith) 3
  have hexp : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using htaylor
  have hpoly : 3 + 3 * x + x ^ 2 ≤ 8 * Real.exp (x / 2) := by nlinarith
  have hmul : Real.exp (-x) * (3 + 3 * x + x ^ 2) ≤ Real.exp (-x) * (8 * Real.exp (x / 2)) :=
    mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
  rw [maternC4RBF_def]
  calc
    Real.exp (-x) * (3 + 3 * x + x ^ 2) ≤ Real.exp (-x) * (8 * Real.exp (x / 2)) := hmul
    _ = 8 * (Real.exp (-x) * Real.exp (x / 2)) := by ring
    _ = 8 * Real.exp (-(1 / 2 : ℝ) * x) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma tendsto_of_nonneg_exp_bound {φ : ℝ → ℝ} {C₁ C₂ r : ℝ} (hC₂ : 0 < C₂) (hr : 0 < r)
    (hnonneg : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hbound : ∀ x, 0 ≤ x → φ x ≤ C₁ * Real.exp (-C₂ * x)) :
    Tendsto (fun ε : ℝ ↦ φ (ε * r)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ ↦ C₁ * Real.exp (-C₂ * (ε * r))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun ε : ℝ ↦ -C₂ * (ε * r)) atTop atBot :=
      (tendsto_id.atTop_mul_const hr).const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hC₂)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ε hε
    exact hnonneg (ε * r) (mul_nonneg hε hr.le)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ε hε
    exact hbound (ε * r) (mul_nonneg hε hr.le)

/-- As `ε → ∞`, `maternC2RBF (ε * r) → 0` for every `r > 0`. -/
theorem tendsto_maternC2RBF_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ maternC2RBF (ε * r)) atTop (𝓝 0) :=
  tendsto_of_nonneg_exp_bound (by norm_num) hr (fun _ hx ↦ (maternC2RBF_pos hx).le)
    fun x _ ↦ maternC2RBF_le_exp x

/-- As `ε → ∞`, `maternC4RBF (ε * r) → 0` for every `r > 0`. -/
theorem tendsto_maternC4RBF_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ maternC4RBF (ε * r)) atTop (𝓝 0) :=
  tendsto_of_nonneg_exp_bound (by norm_num) hr (fun x _ ↦ (maternC4RBF_pos x).le)
    fun _ hx ↦ maternC4RBF_le_exp_of_nonneg hx

/-- As `ε → ∞`, `wendlandC2RBF (ε * r) → 0` for every `r > 0`. -/
theorem tendsto_wendlandC2RBF_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ wendlandC2RBF (ε * r)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / r)] with ε hε
  have h1 : 1 ≤ ε * r := (div_le_iff₀ hr).mp hε
  exact (wendlandC2RBF_of_one_le h1).symm

/-- As `ε → ∞`, `wendlandC4RBF (ε * r) → 0` for every `r > 0`. -/
theorem tendsto_wendlandC4RBF_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ wendlandC4RBF (ε * r)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / r)] with ε hε
  have h1 : 1 ≤ ε * r := (div_le_iff₀ hr).mp hε
  exact (wendlandC4RBF_of_one_le h1).symm

/-- As `ε → ∞`, `imqRBF (ε * r) → 0` for every `r > 0`. -/
theorem tendsto_imqRBF_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ imqRBF (ε * r)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ ↦ ε * r) atTop atTop := tendsto_id.atTop_mul_const hr
  have hsq : Tendsto (fun ε : ℝ ↦ 1 + (ε * r) ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmul)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hsq

/-! ### 2. Classical and Data-Dependent Shepard Interpolation Operators -/

section ShepardGeneral

variable {ι E : Type*}

/-- Normalized weighted average `s(x) = (∑ i ∈ s, w i x * y i) / ∑ i ∈ s, w i x` defining
Shepard-type interpolation. -/
noncomputable def shepardInterp (s : Finset ι) (w : ι → E → ℝ) (y : ι → ℝ) (x : E) : ℝ :=
  (∑ i ∈ s, w i x * y i) / ∑ i ∈ s, w i x

/-- Definitional unfolding of `AdaptiveShepard.shepardInterp`. -/
theorem shepardInterp_def (s : Finset ι) (w : ι → E → ℝ) (y : ι → ℝ) (x : E) :
    shepardInterp s w y x = (∑ i ∈ s, w i x * y i) / ∑ i ∈ s, w i x :=
  rfl

/-- Constant-data reproduction: if `y` equals `c` on `s` and the total weight at `x` is nonzero,
then `shepardInterp s w y x = c`. -/
theorem shepardInterp_eq_of_const {s : Finset ι} {w : ι → E → ℝ} {y : ι → ℝ} {x : E} {c : ℝ}
    (hsum : ∑ i ∈ s, w i x ≠ 0) (hy : ∀ i ∈ s, y i = c) :
    shepardInterp s w y x = c := by
  rw [shepardInterp_def]
  have hnum : (∑ i ∈ s, w i x * y i) = (∑ i ∈ s, w i x) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hy i hi]
  rw [hnum, mul_div_cancel_left₀ c hsum]

/-- Specialization of constant reproduction to the constant function `fun _ ↦ c`. -/
theorem shepardInterp_const_eq {s : Finset ι} {w : ι → E → ℝ} {x : E}
    (hsum : ∑ i ∈ s, w i x ≠ 0) (c : ℝ) :
    shepardInterp s w (fun _ ↦ c) x = c :=
  shepardInterp_eq_of_const hsum fun _ _ ↦ rfl

/-- Convex-hull / no-oscillation property: for nonnegative weights with strictly positive total
weight, `shepardInterp s w y x` lies in `[a, b]` whenever every value `y i` for `i ∈ s` lies in
`[a, b]`. -/
theorem shepardInterp_mem_Icc {s : Finset ι} {w : ι → E → ℝ} {y : ι → ℝ} {x : E}
    {a b : ℝ} (hsum : 0 < ∑ i ∈ s, w i x) (hw : ∀ i ∈ s, 0 ≤ w i x)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc a b) :
    shepardInterp s w y x ∈ Set.Icc a b := by
  rw [shepardInterp_def, Set.mem_Icc, le_div_iff₀ hsum, div_le_iff₀ hsum]
  refine ⟨?_, ?_⟩
  · calc
      a * ∑ i ∈ s, w i x = ∑ i ∈ s, w i x * a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm a (w i x)
      _ ≤ ∑ i ∈ s, w i x * y i :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hy i hi).1 (hw i hi)
  · calc
      ∑ i ∈ s, w i x * y i ≤ ∑ i ∈ s, w i x * b :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hy i hi).2 (hw i hi)
      _ = b * ∑ i ∈ s, w i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm (w i x) b

end ShepardGeneral

section ShepardRadial

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Classical radial Shepard interpolant with constant shape parameter `ε`. -/
noncomputable def classicalShepardInterp (s : Finset ι) (node : ι → E) (y : ι → ℝ) (φ : ℝ → ℝ)
    (ε : ℝ) (x : E) : ℝ :=
  shepardInterp s (fun i z ↦ φ (ε * ‖z - node i‖)) y x

/-- Definitional unfolding of `AdaptiveShepard.classicalShepardInterp`. -/
theorem classicalShepardInterp_def (s : Finset ι) (node : ι → E) (y : ι → ℝ) (φ : ℝ → ℝ)
    (ε : ℝ) (x : E) :
    classicalShepardInterp s node y φ ε x =
      shepardInterp s (fun i z ↦ φ (ε * ‖z - node i‖)) y x :=
  rfl

/-- Data-dependent adaptive Shepard interpolant with nodewise shape parameters `ε_node i`. -/
noncomputable def adaptiveShepardInterp (s : Finset ι) (node : ι → E) (y : ι → ℝ) (φ : ℝ → ℝ)
    (ε_node : ι → ℝ) (x : E) : ℝ :=
  shepardInterp s (fun i z ↦ φ (ε_node i * ‖z - node i‖)) y x

/-- Definitional unfolding of `AdaptiveShepard.adaptiveShepardInterp`. -/
theorem adaptiveShepardInterp_def (s : Finset ι) (node : ι → E) (y : ι → ℝ) (φ : ℝ → ℝ)
    (ε_node : ι → ℝ) (x : E) :
    adaptiveShepardInterp s node y φ ε_node x =
      shepardInterp s (fun i z ↦ φ (ε_node i * ‖z - node i‖)) y x :=
  rfl

/-- Classical Shepard interpolation is the constant-parameter specialization
`ε_node := fun _ ↦ ε` of adaptive Shepard interpolation. -/
theorem classicalShepardInterp_eq_adaptiveShepardInterp (s : Finset ι) (node : ι → E)
    (y : ι → ℝ) (φ : ℝ → ℝ) (ε : ℝ) (x : E) :
    classicalShepardInterp s node y φ ε x =
      adaptiveShepardInterp s node y φ (fun _ ↦ ε) x :=
  rfl

/-- Compact-support nodal interpolation: if `j ∈ s`, `φ 0 ≠ 0`, and every other node `i ∈ s`
(`i ≠ j`) contributes zero weight at `node j`, then `adaptiveShepardInterp` recovers `y j`. -/
theorem adaptiveShepardInterp_eq_at_node {s : Finset ι} {node : ι → E} {y : ι → ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {j : ι} (hj : j ∈ s) (hφ0 : φ 0 ≠ 0)
    (hoff : ∀ i ∈ s, i ≠ j → φ (ε_node i * ‖node j - node i‖) = 0) :
    adaptiveShepardInterp s node y φ ε_node (node j) = y j := by
  classical
  rw [adaptiveShepardInterp_def, shepardInterp_def]
  have hnum : (∑ i ∈ s, φ (ε_node i * ‖node j - node i‖) * y i) = φ 0 * y j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [hoff i hi hne]
    · intro hnot
      exact absurd hj hnot
  have hden : (∑ i ∈ s, φ (ε_node i * ‖node j - node i‖)) = φ 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      exact hoff i hi hne
    · intro hnot
      exact absurd hj hnot
  rw [hnum, hden, mul_div_cancel_left₀ (y j) hφ0]

/-- Compact-support nodal interpolation specialization when `φ` vanishes on `[1, ∞)` and all
other nodes `i ≠ j` lie at scaled distance `≥ 1` from `node j`. -/
theorem adaptiveShepardInterp_eq_at_node_of_support {s : Finset ι} {node : ι → E} {y : ι → ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {j : ι} (hj : j ∈ s) (hφ0 : φ 0 ≠ 0)
    (hsupp : ∀ r : ℝ, 1 ≤ r → φ r = 0)
    (hsep : ∀ i ∈ s, i ≠ j → 1 ≤ ε_node i * ‖node j - node i‖) :
    adaptiveShepardInterp s node y φ ε_node (node j) = y j :=
  adaptiveShepardInterp_eq_at_node hj hφ0 fun i hi hne ↦ hsupp _ (hsep i hi hne)

end ShepardRadial

/-! ### 3. Adaptive Shape Parameter and Smoothness-Indicator Properties -/

/-- Decaying composition function `g(x) = exp (-(C * x) ^ t)` used to adapt the shape
parameter. -/
noncomputable def decayWeight (C t x : ℝ) : ℝ :=
  Real.exp (-((C * x) ^ t))

/-- Definitional unfolding of `AdaptiveShepard.decayWeight`. -/
theorem decayWeight_def (C t x : ℝ) : decayWeight C t x = Real.exp (-((C * x) ^ t)) :=
  rfl

/-- `decayWeight` is strictly positive everywhere. -/
theorem decayWeight_pos (C t x : ℝ) : 0 < decayWeight C t x :=
  Real.exp_pos _

/-- When `t ≠ 0`, `decayWeight C t 0 = 1`. -/
@[simp, grind =]
theorem decayWeight_zero_right {C t : ℝ} (ht : t ≠ 0) : decayWeight C t 0 = 1 := by
  simp [decayWeight, Real.zero_rpow ht]

/-- For `C ≥ 0` and `x ≥ 0`, `decayWeight C t x ≤ 1`. -/
theorem decayWeight_le_one {C t x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) : decayWeight C t x ≤ 1 := by
  rw [decayWeight_def, Real.exp_le_one_iff, neg_nonpos]
  exact Real.rpow_nonneg (mul_nonneg hC hx) t

/-- For `C ≥ 0` and `t ≥ 0`, `decayWeight C t` is antitone on `[0, ∞)`. -/
theorem antitoneOn_decayWeight {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) :
    AntitoneOn (decayWeight C t) (Set.Ici 0) := by
  intro x hx y _ hle
  rw [decayWeight_def, decayWeight_def, Real.exp_le_exp, neg_le_neg_iff]
  exact Real.rpow_le_rpow (mul_nonneg hC hx) (mul_le_mul_of_nonneg_left hle hC) ht

/-- Adaptive shape parameter `ε̃ = ε / (c + decayWeight C t I_val)`. -/
noncomputable def adaptiveShape (ε c C t I_val : ℝ) : ℝ :=
  ε / (c + decayWeight C t I_val)

/-- Definitional unfolding of `AdaptiveShepard.adaptiveShape`. -/
theorem adaptiveShape_def (ε c C t I_val : ℝ) :
    adaptiveShape ε c C t I_val = ε / (c + decayWeight C t I_val) :=
  rfl

/-- Harmonic mean `H(x, y) = 2 * x * y / (x + y)` of two real numbers. -/
noncomputable def harmonicMean (x y : ℝ) : ℝ :=
  2 * x * y / (x + y)

/-- Definitional unfolding of `AdaptiveShepard.harmonicMean`. -/
theorem harmonicMean_def (x y : ℝ) : harmonicMean x y = 2 * x * y / (x + y) :=
  rfl

/-- Symmetry of the harmonic mean. -/
theorem harmonicMean_comm (x y : ℝ) : harmonicMean x y = harmonicMean y x := by
  rw [harmonicMean_def, harmonicMean_def]
  ring

/-- Positivity of the harmonic mean of two positive numbers. -/
theorem harmonicMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < harmonicMean x y := by
  rw [harmonicMean_def]
  positivity

/-- Lower bound `min x y ≤ harmonicMean x y` for positive `x, y`. -/
theorem min_le_harmonicMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : min x y ≤ harmonicMean x y := by
  rw [harmonicMean_def, le_div_iff₀ (add_pos hx hy)]
  have h1 : x * min x y ≤ x * y := mul_le_mul_of_nonneg_left (min_le_right x y) hx.le
  have h2 : min x y * y ≤ x * y := mul_le_mul_of_nonneg_right (min_le_left x y) hy.le
  linarith

/-- Upper bound `harmonicMean x y ≤ max x y` for positive `x, y`. -/
theorem harmonicMean_le_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : harmonicMean x y ≤ max x y := by
  rw [harmonicMean_def, div_le_iff₀ (add_pos hx hy)]
  have h1 : x * y ≤ x * max x y := mul_le_mul_of_nonneg_left (le_max_right x y) hx.le
  have h2 : x * y ≤ max x y * y := mul_le_mul_of_nonneg_right (le_max_left x y) hy.le
  linarith

/-- Uniform lower bound `ε / (1 + c) ≤ adaptiveShape ε c C t v` when `ε ≥ 0`, `c > 0`, `C ≥ 0`,
and `v ≥ 0` (valid for any `t : ℝ`). -/
theorem le_adaptiveShape {ε c C t v : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : 0 ≤ v) :
    ε / (1 + c) ≤ adaptiveShape ε c C t v := by
  rw [adaptiveShape_def]
  have hden_pos : 0 < c + decayWeight C t v := add_pos hc (decayWeight_pos C t v)
  have hg_le : decayWeight C t v ≤ 1 := decayWeight_le_one hC hv
  have hden_le : c + decayWeight C t v ≤ 1 + c := by linarith
  exact div_le_div_of_nonneg_left hε hden_pos hden_le

/-- Uniform upper bound `adaptiveShape ε c C t v ≤ ε / c` when `ε ≥ 0` and `c > 0`
(valid for any `C, t, v : ℝ`). -/
theorem adaptiveShape_le {ε c C t v : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    adaptiveShape ε c C t v ≤ ε / c := by
  rw [adaptiveShape_def]
  have hle : c ≤ c + decayWeight C t v := le_add_of_nonneg_right (decayWeight_pos C t v).le
  exact div_le_div_of_nonneg_left hε hc hle

/-- Non-asymptotic smooth-region deviation bound around `ε / (1 + c)`:
`|adaptiveShape ε c C t v - ε / (1 + c)| ≤ |ε| * C ^ t / (c * (1 + c)) * v ^ t`. -/
theorem adaptiveShape_sub_smooth_limit_le {ε c C t v : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hv : 0 ≤ v) :
    |adaptiveShape ε c C t v - ε / (1 + c)| ≤
      |ε| * C ^ t / (c * (1 + c)) * v ^ t := by
  have hg_pos : 0 < decayWeight C t v := decayWeight_pos C t v
  have hg_le : decayWeight C t v ≤ 1 := decayWeight_le_one hC hv
  have hden_pos : 0 < c + decayWeight C t v := add_pos hc hg_pos
  have hc1_pos : 0 < 1 + c := by linarith
  have hdiff : adaptiveShape ε c C t v - ε / (1 + c) =
      ε * (1 - decayWeight C t v) / ((c + decayWeight C t v) * (1 + c)) := by
    rw [adaptiveShape_def]
    field_simp [hden_pos.ne', hc1_pos.ne']
    ring
  have hnum_nonneg : 0 ≤ 1 - decayWeight C t v := sub_nonneg.mpr hg_le
  have hnum_le : 1 - decayWeight C t v ≤ (C * v) ^ t := by
    have hadd := Real.add_one_le_exp (-((C * v) ^ t))
    rw [decayWeight_def]
    linarith
  have hden_ge : c * (1 + c) ≤ (c + decayWeight C t v) * (1 + c) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg_pos.le) hc1_pos.le
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hnum_nonneg,
    abs_of_pos (mul_pos hden_pos hc1_pos)]
  calc
    |ε| * (1 - decayWeight C t v) / ((c + decayWeight C t v) * (1 + c))
        ≤ |ε| * (C * v) ^ t / ((c + decayWeight C t v) * (1 + c)) := by
          gcongr
    _ ≤ |ε| * (C * v) ^ t / (c * (1 + c)) := by
          refine div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg ε) (Real.rpow_nonneg
            (mul_nonneg hC hv) t)) (mul_pos hc hc1_pos) hden_ge
    _ = |ε| * C ^ t / (c * (1 + c)) * v ^ t := by
          rw [Real.mul_rpow hC hv]
          ring

/-- Repaired smooth-region asymptotic: when `I =O[𝓝[>] 0] (fun h ↦ h ^ m)` with `I ≥ 0`
eventually on `𝓝[>] 0`, `C ≥ 0`, and `t ≥ 0`,
`adaptiveShape ε c C t (I h) - ε / (1 + c) =O[𝓝[>] 0] (fun h ↦ h ^ (m * t))`. -/
theorem adaptiveShape_sub_smooth_limit_isBigO {ε c C t m : ℝ} {I : ℝ → ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hI_nonneg : ∀ᶠ h in 𝓝[>] 0, 0 ≤ I h)
    (hI_bigO : I =O[𝓝[>] 0] fun h : ℝ ↦ h ^ m) :
    (fun h ↦ adaptiveShape ε c C t (I h) - ε / (1 + c)) =O[𝓝[>] 0]
      fun h : ℝ ↦ h ^ (m * t) := by
  obtain ⟨M, hM⟩ := hI_bigO.bound
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  refine Asymptotics.IsBigO.of_bound (|ε| * C ^ t / (c * (1 + c)) * M' ^ t) ?_
  filter_upwards [hM, hI_nonneg, self_mem_nhdsWithin] with h hMh hIh hpos
  have hpos' : 0 < h := hpos
  have hpow_pos : 0 ≤ h ^ m := Real.rpow_nonneg hpos'.le m
  have hI_le : I h ≤ M' * h ^ m := by
    have hnorm_I : ‖I h‖ = I h := Real.norm_of_nonneg hIh
    have hnorm_pow : ‖h ^ m‖ = h ^ m := Real.norm_of_nonneg hpow_pos
    rw [hnorm_I, hnorm_pow] at hMh
    exact hMh.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hpow_pos)
  have hIt_le : I h ^ t ≤ M' ^ t * h ^ (m * t) := by
    calc
      I h ^ t ≤ (M' * h ^ m) ^ t := Real.rpow_le_rpow hIh hI_le ht
      _ = M' ^ t * (h ^ m) ^ t := Real.mul_rpow hM'_nonneg hpow_pos
      _ = M' ^ t * h ^ (m * t) := by rw [← Real.rpow_mul hpos'.le]
  have hbound := adaptiveShape_sub_smooth_limit_le (ε := ε) (t := t) hc hC hIh
  have hcoeff_nonneg : 0 ≤ |ε| * C ^ t / (c * (1 + c)) := by positivity
  have hrhs_nonneg : 0 ≤ h ^ (m * t) := Real.rpow_nonneg hpos'.le (m * t)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  calc
    |adaptiveShape ε c C t (I h) - ε / (1 + c)|
        ≤ |ε| * C ^ t / (c * (1 + c)) * I h ^ t := hbound
    _ ≤ |ε| * C ^ t / (c * (1 + c)) * (M' ^ t * h ^ (m * t)) :=
        mul_le_mul_of_nonneg_left hIt_le hcoeff_nonneg
    _ = |ε| * C ^ t / (c * (1 + c)) * M' ^ t * h ^ (m * t) := by ring

/-- Counterexample to the unshifted smooth-region asymptotic: for any fixed `c > 0` and `ε ≠ 0`,
even with `I h = h ^ m`, `adaptiveShape ε c C t (I h) - ε` is not `O(h ^ (m * t))` as
`h → 0⁺`. -/
theorem not_adaptiveShape_sub_self_isBigO {ε c C t m : ℝ} (hε : ε ≠ 0) (hc : 0 < c)
    (hC : 0 < C) (ht : 1 ≤ t) (hm : 0 < m) :
    ¬ ((fun h : ℝ ↦ adaptiveShape ε c C t (h ^ m) - ε) =O[𝓝[>] 0]
        fun h : ℝ ↦ h ^ (m * t)) := by
  intro hbigO
  have hI_nonneg : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h ^ m := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact Real.rpow_nonneg (Set.mem_Ioi.mp hh).le m
  have hI_bigO : (fun h : ℝ ↦ h ^ m) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ m :=
    Asymptotics.isBigO_refl _ _
  have hshift := adaptiveShape_sub_smooth_limit_isBigO (ε := ε) (t := t) hc hC.le (by linarith)
    hI_nonneg hI_bigO
  have hconst : (fun _ : ℝ ↦ ε / (1 + c) - ε) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ (m * t) := by
    have hdiff := hbigO.sub hshift
    refine hdiff.congr_left fun h ↦ ?_
    ring
  have htend : Tendsto (fun h : ℝ ↦ h ^ (m * t)) (𝓝[>] 0) (𝓝 0) := by
    have hmt : 0 < m * t := mul_pos hm (by linarith)
    have hcont : ContinuousWithinAt (fun h : ℝ ↦ h ^ (m * t)) (Set.Ioi 0) 0 :=
      (continuousAt_id.rpow_const (Or.inr hmt.le)).continuousWithinAt
    simpa [Real.zero_rpow hmt.ne'] using hcont.tendsto
  have hlim0 : Tendsto (fun _ : ℝ ↦ ε / (1 + c) - ε) (𝓝[>] 0) (𝓝 0) :=
    hconst.trans_tendsto htend
  have hlimc : Tendsto (fun _ : ℝ ↦ ε / (1 + c) - ε) (𝓝[>] 0) (𝓝 (ε / (1 + c) - ε)) :=
    tendsto_const_nhds
  have heq0 : ε / (1 + c) - ε = 0 := tendsto_nhds_unique hlimc hlim0
  have hc1 : (1 + c) ≠ 0 := by linarith
  have hzero : c * ε = 0 := by
    have h1 : ε / (1 + c) - ε = -(c * ε) / (1 + c) := by
      field_simp [hc1]
      ring
    rw [h1, div_eq_zero_iff] at heq0
    rcases heq0 with hneg | hden
    · linarith
    · exact absurd hden hc1
  rcases mul_eq_zero.mp hzero with hc0 | hε0
  · exact hc.ne' hc0
  · exact hε hε0

/-- Harmonic-mean representation: for `c > 0`, `adaptiveShape` equals
`(ε / 2) * harmonicMean c⁻¹ (Real.exp ((C * I_val) ^ t))`. -/
theorem adaptiveShape_eq_harmonicMean {ε c C t I_val : ℝ} (hc : 0 < c) :
    adaptiveShape ε c C t I_val =
      (ε / 2) * harmonicMean c⁻¹ (Real.exp ((C * I_val) ^ t)) := by
  rw [adaptiveShape_def, decayWeight_def, harmonicMean_def, Real.exp_neg]
  have hexp_pos : 0 < Real.exp ((C * I_val) ^ t) := Real.exp_pos _
  have hsum_pos : 0 < c⁻¹ + Real.exp ((C * I_val) ^ t) := add_pos (inv_pos.mpr hc) hexp_pos
  have hden_pos : 0 < c + (Real.exp ((C * I_val) ^ t))⁻¹ :=
    add_pos hc (inv_pos.mpr hexp_pos)
  field_simp [hc.ne', hexp_pos.ne', hsum_pos.ne', hden_pos.ne']
  ring

/-- Wrong-side adaptive-shape lower bound: if `I_val` is large enough that
`Real.log (1 / (κ⁻¹ - c)) ≤ (C * I_val) ^ t` (with `0 < c < κ⁻¹`, e.g. `1 < κ` and `c < κ⁻¹`),
then `κ * ε ≤ adaptiveShape ε c C t I_val`. -/
theorem mul_le_adaptiveShape_of_log_le {ε c C t κ I_val : ℝ} (hε : 0 ≤ ε)
    (hc : 0 < c) (hcκ : c < κ⁻¹)
    (hlog : Real.log (1 / (κ⁻¹ - c)) ≤ (C * I_val) ^ t) :
    κ * ε ≤ adaptiveShape ε c C t I_val := by
  have hdiff_pos : 0 < κ⁻¹ - c := sub_pos.mpr hcκ
  have hneg_log : -((C * I_val) ^ t) ≤ Real.log (κ⁻¹ - c) := by
    rw [one_div, Real.log_inv] at hlog
    linarith
  have hg_le : decayWeight C t I_val ≤ κ⁻¹ - c := by
    rw [decayWeight_def]
    calc
      Real.exp (-((C * I_val) ^ t)) ≤ Real.exp (Real.log (κ⁻¹ - c)) :=
        Real.exp_le_exp.mpr hneg_log
      _ = κ⁻¹ - c := Real.exp_log hdiff_pos
  have hden_le : c + decayWeight C t I_val ≤ κ⁻¹ := by linarith
  have hden_pos : 0 < c + decayWeight C t I_val := add_pos hc (decayWeight_pos C t I_val)
  have hinv_le : κ ≤ (c + decayWeight C t I_val)⁻¹ := by
    calc
      κ = (κ⁻¹)⁻¹ := (inv_inv κ).symm
      _ ≤ (c + decayWeight C t I_val)⁻¹ := inv_anti₀ hden_pos hden_le
  rw [adaptiveShape_def, div_eq_mul_inv, mul_comm ε]
  exact mul_le_mul_of_nonneg_right hinv_le hε

/-! ### 4. Appendix A Exponential Decay Bounds -/

/-- Exponential decay predicate for a radial profile `φ`:
`C₁ > 0`, `C₂ > 0`, `p ≥ 1`, `φ` is antitone on `[0, ∞)`, and `φ lam ≤ C₁ * exp (-C₂ * lam ^ p)`
for all `lam ≥ 0`. -/
def ExpDecayBound (φ : ℝ → ℝ) (C₁ C₂ p : ℝ) : Prop :=
  0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ p ∧ AntitoneOn φ (Set.Ici 0) ∧
    ∀ lam : ℝ, 0 ≤ lam → φ lam ≤ C₁ * Real.exp (-C₂ * lam ^ p)

/-- Definitional unfolding of `AdaptiveShepard.ExpDecayBound`. -/
theorem ExpDecayBound_def (φ : ℝ → ℝ) (C₁ C₂ p : ℝ) :
    ExpDecayBound φ C₁ C₂ p ↔
      0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ p ∧ AntitoneOn φ (Set.Ici 0) ∧
        ∀ lam : ℝ, 0 ≤ lam → φ lam ≤ C₁ * Real.exp (-C₂ * lam ^ p) :=
  Iff.rfl

/-- Evaluation of `ExpDecayBound` at a scaled nonnegative distance `ε * r`. -/
theorem ExpDecayBound.apply_mul {φ : ℝ → ℝ} {C₁ C₂ p ε r : ℝ} (h : ExpDecayBound φ C₁ C₂ p)
    (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    φ (ε * r) ≤ C₁ * Real.exp (-C₂ * (ε * r) ^ p) :=
  h.2.2.2.2 (ε * r) (mul_nonneg hε hr)

/-- Gaussian kernel exponential decay bound with natural exponent `p = 2`:
`ExpDecayBound gaussianRBF 1 1 2`. -/
theorem expDecayBound_gaussianRBF_p2 : ExpDecayBound gaussianRBF 1 1 2 := by
  refine ⟨one_pos, one_pos, by norm_num, antitoneOn_gaussianRBF, fun lam _ ↦ ?_⟩
  rw [gaussianRBF_def]
  norm_num [Real.rpow_two]

/-- Repaired Gaussian kernel exponential decay bound with `p = 1, C₂ = 1`: completing the
square `lam - lam ^ 2 ≤ 1 / 4` yields `C₁ = Real.exp (1 / 4)`. -/
theorem expDecayBound_gaussianRBF_repaired :
    ExpDecayBound gaussianRBF (Real.exp (1 / 4)) 1 1 := by
  refine ⟨Real.exp_pos _, one_pos, le_rfl, antitoneOn_gaussianRBF, fun lam _ ↦ ?_⟩
  rw [gaussianRBF_def, Real.rpow_one, neg_one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (lam - 1 / 2)]

/-- Counterexample showing `ExpDecayBound gaussianRBF 1 1 1` fails on `0 < lam < 1`
(witnessed at `lam = 1 / 2`). -/
theorem not_expDecayBound_gaussianRBF_one : ¬ ExpDecayBound gaussianRBF 1 1 1 := by
  intro ⟨_, _, _, _, hbound⟩
  have h := hbound (1 / 2) (by norm_num)
  rw [gaussianRBF_def, Real.rpow_one, one_mul, neg_one_mul, Real.exp_le_exp] at h
  norm_num at h

/-- Nonexistence of any exponential decay bound for `imqRBF`: for all `C₁, C₂, p : ℝ`,
`¬ ExpDecayBound imqRBF C₁ C₂ p`. -/
theorem not_expDecayBound_imqRBF (C₁ C₂ p : ℝ) : ¬ ExpDecayBound imqRBF C₁ C₂ p := by
  intro ⟨hC₁, hC₂, hp, _, hbound⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  set K : ℝ := (2 / (C₂ * p * Real.exp 1)) ^ (2 / p)
  set lam : ℝ := max 1 (2 * C₁ * K + 1)
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  have h_imq := hbound lam hlam0
  have h_sq_le : 1 + lam ^ 2 ≤ (2 * lam) ^ 2 := by nlinarith
  have h_imq_ge : (2 * lam)⁻¹ ≤ imqRBF lam := by
    rw [imqRBF_def]
    calc
      (2 * lam)⁻¹ = ((2 * lam) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (2 * lam) 2, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one, mul_inv]
        ring
      _ ≤ (1 + lam ^ 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h_sq_le (by norm_num)
  have h_poly := Real.rpow_mul_exp_neg_mul_rpow_le hC₂ hp_pos h2_pos hlam0
  have h_lam2 : lam ^ (2 : ℝ) = lam ^ (2 : ℕ) := Real.rpow_natCast lam 2
  rw [h_lam2] at h_poly
  have h_mul : lam / 2 ≤ C₁ * K := by
    calc
      lam / 2 = lam ^ 2 * (2 * lam)⁻¹ := by
        field_simp [hlam_pos.ne']
      _ ≤ lam ^ 2 * imqRBF lam :=
        mul_le_mul_of_nonneg_left h_imq_ge (sq_nonneg lam)
      _ ≤ lam ^ 2 * (C₁ * Real.exp (-C₂ * lam ^ p)) :=
        mul_le_mul_of_nonneg_left h_imq (sq_nonneg lam)
      _ = C₁ * (lam ^ 2 * Real.exp (-C₂ * lam ^ p)) := by ring
      _ ≤ C₁ * K := mul_le_mul_of_nonneg_left h_poly hC₁.le
  have hlam_gt : 2 * C₁ * K < lam := by
    have hle : 2 * C₁ * K + 1 ≤ lam := le_max_right _ _
    linarith
  linarith

/-- Repaired Matérn `C^2` exponential decay bound:
`ExpDecayBound maternC2RBF (2 * Real.exp (-(1 / 2 : ℝ))) (1 / 2) 1`. -/
theorem expDecayBound_maternC2RBF_repaired :
    ExpDecayBound maternC2RBF (2 * Real.exp (-(1 / 2 : ℝ))) (1 / 2) 1 := by
  refine ⟨by positivity, by norm_num, le_rfl, antitoneOn_maternC2RBF, fun lam _ ↦ ?_⟩
  simpa [Real.rpow_one] using maternC2RBF_le_exp lam

/-- Counterexample showing `ExpDecayBound maternC2RBF 1 (1 / 2) 1` fails (witnessed at
`lam = 1`). -/
theorem not_expDecayBound_maternC2RBF_one : ¬ ExpDecayBound maternC2RBF 1 (1 / 2) 1 := by
  intro ⟨_, _, _, _, hbound⟩
  have h := hbound 1 zero_le_one
  rw [maternC2RBF_def, Real.rpow_one, one_mul, mul_one, Real.exp_neg, Real.exp_neg] at h
  have h1 : (2 : ℝ) * (Real.exp 1)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : (2 : ℝ) ≤ Real.exp 1 * (Real.exp (1 / 2 : ℝ))⁻¹ := by
    calc
      (2 : ℝ) = Real.exp 1 * (2 * (Real.exp 1)⁻¹) := by field_simp [hexp_pos.ne']
      _ ≤ Real.exp 1 * (Real.exp (1 / 2 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left h1 hexp_pos.le
  have h3 : Real.exp 1 * (Real.exp (1 / 2 : ℝ))⁻¹ = Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [h3] at h2
  have hsq : (4 : ℝ) ≤ Real.exp 1 := by
    have hmul := mul_self_le_mul_self (by norm_num) h2
    have h4 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  linarith [Real.exp_one_lt_d9]

/-- Matérn `C^4` exponential decay bound: `ExpDecayBound maternC4RBF 8 (1 / 2) 1`. -/
theorem expDecayBound_maternC4RBF : ExpDecayBound maternC4RBF 8 (1 / 2) 1 := by
  refine ⟨by norm_num, by norm_num, le_rfl, antitoneOn_maternC4RBF, fun lam hlam ↦ ?_⟩
  simpa [Real.rpow_one] using maternC4RBF_le_exp_of_nonneg hlam

private lemma expDecayBound_of_compact_bound {φ : ℝ → ℝ} {M C₂ : ℝ} (hM : 0 < M) (hC₂ : 0 < C₂)
    (hanti : AntitoneOn φ (Set.Ici 0)) (hsupp : ∀ lam : ℝ, 1 ≤ lam → φ lam = 0)
    (hle : ∀ lam : ℝ, 0 ≤ lam → lam < 1 → φ lam ≤ M) :
    ExpDecayBound φ (M * Real.exp C₂) C₂ 1 := by
  refine ⟨mul_pos hM (Real.exp_pos C₂), hC₂, le_rfl, hanti, fun lam hlam ↦ ?_⟩
  rcases le_or_gt 1 lam with h1 | hlt
  · rw [hsupp lam h1]
    positivity
  · rw [Real.rpow_one]
    have h1_le : (1 : ℝ) ≤ Real.exp C₂ * Real.exp (-C₂ * lam) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc
      φ lam ≤ M := hle lam hlam hlt
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (Real.exp C₂ * Real.exp (-C₂ * lam)) := mul_le_mul_of_nonneg_left h1_le hM.le
      _ = M * Real.exp C₂ * Real.exp (-C₂ * lam) := by ring

/-- Sharp exponential decay bound for `wendlandC2RBF`: for every `C₂ > 0`,
`ExpDecayBound wendlandC2RBF (Real.exp C₂) C₂ 1`. -/
theorem expDecayBound_wendlandC2RBF_sharp {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ExpDecayBound wendlandC2RBF (Real.exp C₂) C₂ 1 := by
  have h := expDecayBound_of_compact_bound one_pos hC₂ antitoneOn_wendlandC2RBF
    (fun _ hr ↦ wendlandC2RBF_of_one_le hr) fun lam hlam _ ↦ by
      simpa using antitoneOn_wendlandC2RBF le_rfl hlam hlam
  simpa using h

/-- Polynomial-envelope exponential decay bound for `wendlandC2RBF`: for every `C₂ > 0`,
`ExpDecayBound wendlandC2RBF (5 * Real.exp C₂) C₂ 1`. -/
theorem expDecayBound_wendlandC2RBF {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ExpDecayBound wendlandC2RBF (5 * Real.exp C₂) C₂ 1 :=
  expDecayBound_of_compact_bound (by norm_num) hC₂ antitoneOn_wendlandC2RBF
    (fun _ hr ↦ wendlandC2RBF_of_one_le hr) fun lam hlam hlt ↦ by
      rw [wendlandC2RBF_def]
      have h1 : posPart (1 - lam) ^ 4 ≤ 1 := pow_le_one₀ (posPart_nonneg _)
        (posPart_le_one_of_nonneg hlam)
      have h2 : 4 * lam + 1 ≤ 5 := by linarith
      nlinarith [pow_nonneg (posPart_nonneg (1 - lam)) 4]

/-- Sharp exponential decay bound for `wendlandC4RBF`: for every `C₂ > 0`,
`ExpDecayBound wendlandC4RBF (3 * Real.exp C₂) C₂ 1`. -/
theorem expDecayBound_wendlandC4RBF_sharp {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ExpDecayBound wendlandC4RBF (3 * Real.exp C₂) C₂ 1 :=
  expDecayBound_of_compact_bound (by norm_num) hC₂ antitoneOn_wendlandC4RBF
    (fun _ hr ↦ wendlandC4RBF_of_one_le hr) fun lam hlam _ ↦ by
      simpa using antitoneOn_wendlandC4RBF le_rfl hlam hlam

/-- Polynomial-envelope exponential decay bound for `wendlandC4RBF`: for every `C₂ > 0`,
`ExpDecayBound wendlandC4RBF (56 * Real.exp C₂) C₂ 1`. -/
theorem expDecayBound_wendlandC4RBF {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ExpDecayBound wendlandC4RBF (56 * Real.exp C₂) C₂ 1 :=
  expDecayBound_of_compact_bound (by norm_num) hC₂ antitoneOn_wendlandC4RBF
    (fun _ hr ↦ wendlandC4RBF_of_one_le hr) fun lam hlam hlt ↦ by
      rw [wendlandC4RBF_def]
      have h1 : posPart (1 - lam) ^ 6 ≤ 1 := pow_le_one₀ (posPart_nonneg _)
        (posPart_le_one_of_nonneg hlam)
      have h2 : 35 * lam ^ 2 + 18 * lam + 3 ≤ 56 := by nlinarith
      nlinarith [pow_nonneg (posPart_nonneg (1 - lam)) 6]

end AdaptiveShepard

end Papers.arxiv_2606_20332

end
