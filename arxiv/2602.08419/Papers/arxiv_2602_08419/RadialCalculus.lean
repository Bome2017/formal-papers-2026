module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Functions, Differential Calculus, and $L^p$ Integrability

This module formalizes the foundational properties of radial functions on Euclidean and inner
product spaces, their radial gradient and Laplacian calculus, $L^p$ integrability thresholds and
exact integrals for radial power laws on the unit ball, and the geometric and $L^p$ properties of
punctured domains and closed annuli.

## Main declarations

- `Papers.arxiv_2602_08419.isRadialFunction_comp_norm`,
  `Papers.arxiv_2602_08419.isRadialFunction_iff_exists_fun`,
  `Papers.arxiv_2602_08419.isRadialFunction_iff_exists_nonneg_fun`,
  `Papers.arxiv_2602_08419.isRadialFunction_iff_comp_linearIsometryEquiv`:
  characterizations of radial functions via univariate radial profiles and orthogonal invariance.
- `Papers.arxiv_2602_08419.hasGradientAt_comp_norm`,
  `Papers.arxiv_2602_08419.gradient_comp_norm`,
  `Papers.arxiv_2602_08419.gradient_norm_rpow`,
  `Papers.arxiv_2602_08419.laplacian_comp_norm`,
  `Papers.arxiv_2602_08419.laplacian_norm_rpow`:
  radial gradient and Laplacian identities away from the origin.
- `Papers.arxiv_2602_08419.harmonicOnNhd_norm_rpow_zero`,
  `Papers.arxiv_2602_08419.harmonicOnNhd_norm_rpow_compl_zero_iff`,
  `Papers.arxiv_2602_08419.harmonicOnNhd_inv_norm_compl_zero_finThree`,
  `Papers.arxiv_2602_08419.harmonicOnNhd_log_norm_compl_zero_iff`,
  `Papers.arxiv_2602_08419.harmonicOnNhd_log_norm_compl_zero_finTwo`:
  harmonicity of radial power functions and the two-dimensional logarithm away from the origin.
- `Papers.arxiv_2602_08419.memLp_norm_rpow_closedBall_one_iff`,
  `Papers.arxiv_2602_08419.memLp_two_norm_rpow_closedBall_one_iff`,
  `Papers.arxiv_2602_08419.memLp_two_norm_rpow_closedBall_one_finTwo_iff`,
  `Papers.arxiv_2602_08419.not_memLp_two_inv_norm_closedBall_one_finTwo`,
  `Papers.arxiv_2602_08419.memLp_log_norm_closedBall_one`,
  `Papers.arxiv_2602_08419.memLp_two_log_norm_closedBall_one_finTwo`,
  `Papers.arxiv_2602_08419.memLp_two_norm_rpow_closedBall_one_finThree_iff`,
  `Papers.arxiv_2602_08419.memLp_two_inv_norm_closedBall_one_finThree`,
  `Papers.arxiv_2602_08419.setIntegral_closedBall_one_norm_rpow`,
  `Papers.arxiv_2602_08419.lpNorm_closedBall_one_norm_rpow`:
  $L^p$ integrability criterion and exact integral evaluation on the closed unit ball.
- `Papers.arxiv_2602_08419.puncturedDomain`, `Papers.arxiv_2602_08419.annulus`,
  `Papers.arxiv_2602_08419.isClosed_puncturedDomain`,
  `Papers.arxiv_2602_08419.isClosed_annulus`, `Papers.arxiv_2602_08419.isCompact_annulus`,
  `Papers.arxiv_2602_08419.measurableSet_puncturedDomain`,
  `Papers.arxiv_2602_08419.measurableSet_annulus`,
  `Papers.arxiv_2602_08419.nonempty_annulus`, `Papers.arxiv_2602_08419.measure_annulus_pos`,
  `Papers.arxiv_2602_08419.memLp_norm_rpow_annulus`,
  `Papers.arxiv_2602_08419.memLp_log_norm_annulus`:
  punctured domains, closed annuli, topological/measure properties, and $L^p$ membership.

## Source correspondence

Corresponds to `rmn_jmlr.tex` (`arXiv:2602.08419v2`), Sections 3.1
and 3.2 (Definition 1, Corollary 2, Proposition 3, Remark 4):

- `\label{subsec:radial_functions}` (radial definition and $O(d)$ invariance):
  `isRadialFunction_comp_norm`, `isRadialFunction_iff_exists_fun`,
  `isRadialFunction_iff_exists_nonneg_fun`, `isRadialFunction_iff_comp_linearIsometryEquiv`.
- `\label{eq:radial_gradient}`: `hasGradientAt_comp_norm`, `gradient_comp_norm`,
  `gradient_norm_rpow`.
- `\label{eq:radial_laplacian}`: `laplacian_comp_norm`.
- `\label{eq:laplacian_power}` and Corollary 2: `laplacian_norm_rpow`,
  `harmonicOnNhd_norm_rpow_zero`, `harmonicOnNhd_norm_rpow_compl_zero_iff`,
  `harmonicOnNhd_inv_norm_compl_zero_finThree`, `harmonicOnNhd_log_norm_compl_zero_iff`,
  `harmonicOnNhd_log_norm_compl_zero_finTwo`.
- `\label{subsec:integrability}` and `\label{prop:integrability}` (Proposition 3):
  `memLp_norm_rpow_closedBall_one_iff`, `memLp_two_norm_rpow_closedBall_one_iff`,
  `memLp_two_norm_rpow_closedBall_one_finTwo_iff`, `not_memLp_two_inv_norm_closedBall_one_finTwo`,
  `memLp_log_norm_closedBall_one`, `memLp_two_log_norm_closedBall_one_finTwo`,
  `memLp_two_norm_rpow_closedBall_one_finThree_iff`, `memLp_two_inv_norm_closedBall_one_finThree`,
  `setIntegral_closedBall_one_norm_rpow`, `lpNorm_closedBall_one_norm_rpow`.
- `\label{rem:punctured_domains}` and `\label{def:radial_muntz_space}` (Remark 4, annular domain):
  `puncturedDomain`, `puncturedDomain_def`, `mem_puncturedDomain_iff`, `annulus`, `annulus_def`,
  `mem_annulus_iff`, `annulus_eq_inter_closedBall`, `annulus_subset_closedBall`,
  `annulus_subset_puncturedDomain`, `annulus_subset_compl_zero`,
  `puncturedDomain_subset_compl_zero`, `isClosed_puncturedDomain`, `isClosed_annulus`,
  `isCompact_annulus`, `measurableSet_puncturedDomain`, `measurableSet_annulus`,
  `nonempty_annulus`, `measure_annulus_pos`, `continuousOn_norm_rpow_annulus`,
  `continuousOn_log_norm_annulus`, `memLp_of_continuousOn_annulus`, `memLp_norm_rpow_annulus`,
  `memLp_log_norm_annulus`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08419

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section RadialFunctions

/-- Any composition `x ↦ h ‖x‖` of a univariate function with the norm is a radial function. -/
theorem isRadialFunction_comp_norm {E : Type*} [NormedAddCommGroup E] (h : ℝ → ℝ) :
    Function.IsRadial (fun x : E ↦ h ‖x‖) :=
  fun {_ _} hxy ↦ congrArg h hxy

/-- A real-valued function on a normed group is radial if and only if it factors through the
norm via a function `h : ℝ → ℝ`. -/
theorem isRadialFunction_iff_exists_fun {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} :
    Function.IsRadial f ↔ ∃ h : ℝ → ℝ, ∀ x : E, f x = h ‖x‖ := by
  classical
  refine ⟨fun hf ↦ ?_, ?_⟩
  · refine ⟨fun r ↦ if hr : ∃ x : E, ‖x‖ = r then f hr.choose else 0, fun x ↦ ?_⟩
    dsimp only
    split_ifs with hx
    · exact hf hx.choose_spec.symm
    · exact absurd ⟨x, rfl⟩ hx
  · rintro ⟨h, hh⟩ x y hxy
    rw [hh x, hh y]
    exact congrArg h hxy

/-- A real-valued function on a normed group is radial if and only if it factors through the
norm via a function on `[0, ∞)`. -/
theorem isRadialFunction_iff_exists_nonneg_fun {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} :
    Function.IsRadial f ↔
      ∃ h : Set.Ici (0 : ℝ) → ℝ, ∀ x : E, f x = h ⟨‖x‖, Set.mem_Ici.mpr (norm_nonneg x)⟩ := by
  rw [isRadialFunction_iff_exists_fun]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun r ↦ h r.1, hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨fun r ↦ if hr : 0 ≤ r then h ⟨r, Set.mem_Ici.mpr hr⟩ else 0, fun x ↦ ?_⟩
    dsimp only
    split_ifs with hx
    · exact hh x
    · exact absurd (norm_nonneg x) hx

/-- A real-valued function on a real inner product space is radial if and only if it is
invariant under all linear isometric self-equivalences. -/
theorem isRadialFunction_iff_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} :
    Function.IsRadial f ↔ ∀ (O : E ≃ₗᵢ[ℝ] E) (x : E), f (O x) = f x := by
  refine ⟨fun hf O x ↦ hf (O.norm_map x), fun hO {x y} hxy ↦ ?_⟩
  have hx : x ∈ Metric.sphere (0 : E) ‖x‖ := mem_sphere_zero_iff_norm.mpr rfl
  have hy : y ∈ Metric.sphere (0 : E) ‖x‖ := mem_sphere_zero_iff_norm.mpr hxy.symm
  obtain ⟨O, hOx⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hx hy
  exact (hO O x).symm.trans (congrArg f hOx)

end RadialFunctions

section RadialCalculus

/-- Away from the origin, a radial function `y ↦ h ‖y‖` with `h` differentiable at `‖x‖` has
gradient `(h' ‖x‖ / ‖x‖) • x`. -/
theorem hasGradientAt_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hh : DifferentiableAt ℝ h ‖x‖) :
    HasGradientAt (fun y : E ↦ h ‖y‖) ((deriv h ‖x‖ / ‖x‖) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp :
      HasFDerivAt (fun y : E ↦ h ‖y‖) (deriv h ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hh.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  convert hcomp using 1
  ext v
  simp [div_eq_mul_inv, mul_assoc]

/-- Away from the origin, the gradient of a radial function `y ↦ h ‖y‖` with `h` differentiable
at `‖x‖` is `(h' ‖x‖ / ‖x‖) • x`. -/
theorem gradient_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hh : DifferentiableAt ℝ h ‖x‖) :
    gradient (fun y : E ↦ h ‖y‖) x = (deriv h ‖x‖ / ‖x‖) • x :=
  (hasGradientAt_comp_norm hx hh).gradient

/-- Away from the origin, the gradient of `y ↦ ‖y‖ ^ μ` is `(μ * ‖x‖ ^ (μ - 2)) • x`. -/
theorem gradient_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : ℝ) {x : E} (hx : x ≠ 0) :
    gradient (fun y : E ↦ ‖y‖ ^ μ) x = (μ * ‖x‖ ^ (μ - 2)) • x := by
  rw [(hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient]
  convert TauCeti.hasFDerivAt_norm_rpow_of_ne μ hx using 1
  ext v
  simp

/-- Away from the origin, the Laplacian of a `C²` radial function `y ↦ h ‖y‖` on a
finite-dimensional real inner product space `E` is
`h'' ‖x‖ + (dim E - 1) * h' ‖x‖ / ‖x‖`. -/
theorem laplacian_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hh : ContDiffAt ℝ 2 h ‖x‖) :
    Laplacian.laplacian (fun y : E ↦ h ‖y‖) x =
      deriv (deriv h) ‖x‖ + ((Module.finrank ℝ E : ℝ) - 1) * deriv h ‖x‖ / ‖x‖ :=
  hh.laplacian_comp_norm hx

/-- Away from the origin, the Laplacian of `y ↦ ‖y‖ ^ μ` on a finite-dimensional real inner
product space `E` is `μ * (μ + dim E - 2) * ‖x‖ ^ (μ - 2)`. -/
theorem laplacian_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (μ : ℝ) {x : E} (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : E ↦ ‖y‖ ^ μ) x =
      μ * (μ + (Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (μ - 2) :=
  TauCeti.laplacian_norm_rpow_of_ne μ hx

/-- The constant radial power `x ↦ ‖x‖ ^ (0 : ℝ)` is harmonic everywhere on `ℝ^d`. -/
theorem harmonicOnNhd_norm_rpow_zero (d : ℕ) :
    InnerProductSpace.HarmonicOnNhd
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (0 : ℝ)) Set.univ := by
  simpa only [Real.rpow_zero] using InnerProductSpace.harmonicOnNhd_const (1 : ℝ)

/-- For `d ≥ 1`, the radial power `x ↦ ‖x‖ ^ μ` is harmonic on `ℝ^d \ {0}` if and only if
`μ = 0` or `μ = 2 - d`. -/
theorem harmonicOnNhd_norm_rpow_compl_zero_iff {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ μ) ({0}ᶜ) ↔
      μ = 0 ∨ μ = 2 - (d : ℝ) := by
  refine ⟨fun hharm ↦ ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero)
    have hlap : Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ μ) e₀ = 0 :=
      (hharm e₀ he₀_ne).2.self_of_nhds
    rw [laplacian_norm_rpow μ he₀_ne, finrank_euclideanSpace_fin, he₀_norm, Real.one_rpow,
      mul_one] at hlap
    rcases mul_eq_zero.mp hlap with hμ | hμ
    · exact Or.inl hμ
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact (harmonicOnNhd_norm_rpow_zero d).mono (Set.subset_univ _)
    · intro x hx
      have hdim : (2 - (d : ℝ)) =
          2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
        simp
      simpa only [hdim] using
        TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := EuclideanSpace ℝ (Fin d)) hx

/-- The Coulomb/Newtonian potential `x ↦ ‖x‖⁻¹` is harmonic on `ℝ³ \ {0}`. -/
theorem harmonicOnNhd_inv_norm_compl_zero_finThree :
    InnerProductSpace.HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) ({0}ᶜ) := by
  have h : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-1 : ℝ) := by
    ext x
    exact (Real.rpow_neg_one ‖x‖).symm
  rw [h]
  exact (harmonicOnNhd_norm_rpow_compl_zero_iff (by norm_num : 1 ≤ 3) (-1)).mpr
    (Or.inr (by norm_num))

/-- For `d ≥ 1`, the radial logarithm `x ↦ Real.log ‖x‖` is harmonic on `ℝ^d \ {0}` if and only
if `d = 2`. -/
theorem harmonicOnNhd_log_norm_compl_zero_iff {d : ℕ} (hd : 1 ≤ d) :
    InnerProductSpace.HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) ({0}ᶜ) ↔
      d = 2 := by
  refine ⟨fun hharm ↦ ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero)
    have hlap : Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) e₀ = 0 :=
      (hharm e₀ he₀_ne).2.self_of_nhds
    rw [TauCeti.laplacian_log_norm_of_ne he₀_ne, finrank_euclideanSpace_fin, he₀_norm, one_pow,
      div_one] at hlap
    have hd2 : (d : ℝ) = (2 : ℕ) := by norm_num; linarith
    exact Nat.cast_injective hd2
  · rintro rfl
    intro x hx
    refine ⟨(Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hx)).comp x (contDiffAt_norm ℝ hx), ?_⟩
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [TauCeti.laplacian_log_norm_of_ne hy, finrank_euclideanSpace_fin]
    simp

/-- The radial logarithm `x ↦ Real.log ‖x‖` is harmonic on `ℝ² \ {0}`. -/
theorem harmonicOnNhd_log_norm_compl_zero_finTwo :
    InnerProductSpace.HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖) ({0}ᶜ) :=
  (harmonicOnNhd_log_norm_compl_zero_iff (by norm_num : 1 ≤ 2)).mpr rfl

end RadialCalculus

section UnitBallLp

private lemma restrict_closedBall_eq_ball {d : ℕ} (r : ℝ) (hr : r ≠ 0) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.closedBall 0 r) =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.ball 0 r) := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Metric.closedBall_sdiff_ball, Measure.addHaar_sphere_of_ne_zero volume 0 hr]
  · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]

private lemma memLp_iff_integrable_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞} (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    MemLp f p μ ↔ Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0.ne' hptop hf]
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ p.toReal) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).comp_aestronglyMeasurable hf.norm
  have heq : ∀ x, ‖‖f x‖ ^ p.toReal‖ₑ = ‖f x‖ₑ ^ p.toReal := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  refine ⟨fun hlt ↦ ⟨hmeas, ?_⟩, fun hint ↦ ?_⟩
  · simpa only [HasFiniteIntegral, heq] using hlt
  · simpa only [HasFiniteIntegral, heq] using hint.2

/-- On the closed unit ball `B₁` in `ℝ^d` (`d ≥ 1`), for `0 < p < ∞`, the radial power
`x ↦ ‖x‖ ^ α` belongs to `L^p(B₁)` if and only if `-d / p < α`. -/
theorem memLp_norm_rpow_closedBall_one_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : 0 < p)
    (hptop : p ≠ ⊤) (α : ℝ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α) p
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) ↔ -(d : ℝ) / p.toReal < α := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  have hf_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α)
      (volume.restrict (Metric.closedBall 0 1)) :=
    ((continuous_norm.measurable.pow_const α).aestronglyMeasurable).restrict
  rw [memLp_iff_integrable_norm_rpow hp0 hptop hf_meas,
    restrict_closedBall_eq_ball 1 one_ne_zero]
  change IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖‖x‖ ^ α‖ ^ p.toReal)
    (Metric.ball 0 1) volume ↔ _
  have hcongr :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖‖x‖ ^ α‖ ^ p.toReal)
        (Metric.ball 0 1) volume ↔
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ α) ^ p.toReal)
        (Metric.ball 0 1) volume := by
    refine integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_ball
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) α)]
  rw [hcongr, integrableOn_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun r : ℝ ↦ (r ^ α) ^ p.toReal)]
  have hrad :
      IntegrableOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        (y ^ α) ^ p.toReal) (Ioo 0 1) ↔
      IntegrableOn (fun y : ℝ ↦ y ^ (α * p.toReal + (d : ℝ) - 1)) (Ioo 0 1) := by
    refine integrableOn_congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hy.1.le, ← Real.rpow_add hy.1, Nat.cast_sub hd, Nat.cast_one]
    ring_nf
  rw [hrad, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- On the closed unit ball `B₁` in `ℝ^d` (`d ≥ 1`), `x ↦ ‖x‖ ^ α` belongs to `L²(B₁)` if and
only if `-d / 2 < α`. -/
theorem memLp_two_norm_rpow_closedBall_one_iff {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α) 2
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) ↔ -(d : ℝ) / 2 < α := by
  simpa using memLp_norm_rpow_closedBall_one_iff hd (p := 2) (by norm_num) (by norm_num) α

/-- In dimension `d = 2`, `x ↦ ‖x‖ ^ α` belongs to `L²(B₁)` if and only if `-1 < α`. -/
theorem memLp_two_norm_rpow_closedBall_one_finTwo_iff (α : ℝ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ α) 2
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) ↔ -1 < α := by
  simpa using memLp_two_norm_rpow_closedBall_one_iff (by norm_num : 1 ≤ 2) α

/-- In dimension `d = 2`, the inverse norm `x ↦ ‖x‖⁻¹` does not belong to `L²(B₁)`. -/
theorem not_memLp_two_inv_norm_closedBall_one_finTwo :
    ¬ MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹) 2
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) := by
  have h : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-1 : ℝ) := by
    ext x
    exact (Real.rpow_neg_one ‖x‖).symm
  rw [h, memLp_two_norm_rpow_closedBall_one_finTwo_iff]
  linarith

private lemma norm_log_le_inv_mul_rpow_neg {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) :
    ‖Real.log r‖ ≤ c⁻¹ * r ^ (-c) := by
  have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos, ← Real.log_inv]
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hrpow_pos : 0 < r⁻¹ ^ c := Real.rpow_pos_of_pos hinv_pos c
  calc
    Real.log r⁻¹ = c⁻¹ * (c * Real.log r⁻¹) := by field_simp [hc.ne']
    _ = c⁻¹ * Real.log (r⁻¹ ^ c) := by rw [Real.log_rpow hinv_pos c]
    _ ≤ c⁻¹ * (r⁻¹ ^ c - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrpow_pos) (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * r⁻¹ ^ c := by gcongr; linarith
    _ = c⁻¹ * r ^ (-c) := by rw [Real.rpow_neg_eq_inv_rpow]

/-- On the closed unit ball `B₁` in `ℝ^d` (`d ≥ 1`), for every `0 < p < ∞`, the radial logarithm
`x ↦ Real.log ‖x‖` belongs to `L^p(B₁)`. -/
theorem memLp_log_norm_closedBall_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : 0 < p)
    (hptop : p ≠ ⊤) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) p
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  set c : ℝ := (d : ℝ) / (2 * p.toReal)
  have hc : 0 < c := by positivity
  have hα : -(d : ℝ) / p.toReal < -c := by
    have hc_lt : c < (d : ℝ) / p.toReal := by
      dsimp only [c]
      rw [div_lt_div_iff₀ (by positivity) hq]
      nlinarith
    simpa only [neg_div] using neg_lt_neg hc_lt
  have hdom : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ c⁻¹ * ‖x‖ ^ (-c)) p
      (volume.restrict (Metric.closedBall 0 1)) :=
    ((memLp_norm_rpow_closedBall_one_iff hd hp0 hptop (-c)).mpr hα).const_mul c⁻¹
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖)
      (volume.restrict (Metric.closedBall 0 1)) :=
    ((Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable).restrict
  refine hdom.mono' hmeas ?_
  rw [restrict_closedBall_eq_ball 1 one_ne_zero]
  have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [← Metric.sphere_zero]
    exact Measure.addHaar_sphere volume 0 0
  have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume.restrict (Metric.ball 0 1), x ≠ 0 := by
    rw [ae_iff]
    push Not
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
  filter_upwards [ae_restrict_mem measurableSet_ball, hne0] with x hx hx0
  exact norm_log_le_inv_mul_rpow_neg (norm_pos_iff.mpr hx0) (mem_ball_zero_iff.mp hx) hc

/-- In dimension `d = 2`, the radial logarithm `x ↦ Real.log ‖x‖` belongs to `L²(B₁)`. -/
theorem memLp_two_log_norm_closedBall_one_finTwo :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖) 2
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) :=
  memLp_log_norm_closedBall_one (by norm_num : 1 ≤ 2) (by norm_num) (by norm_num)

/-- In dimension `d = 3`, `x ↦ ‖x‖ ^ α` belongs to `L²(B₁)` if and only if `-3 / 2 < α`. -/
theorem memLp_two_norm_rpow_closedBall_one_finThree_iff (α : ℝ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ α) 2
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) ↔ -(3 : ℝ) / 2 < α := by
  simpa using memLp_two_norm_rpow_closedBall_one_iff (by norm_num : 1 ≤ 3) α

/-- In dimension `d = 3`, the Coulomb potential `x ↦ ‖x‖⁻¹` belongs to `L²(B₁)`. -/
theorem memLp_two_inv_norm_closedBall_one_finThree :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) 2
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) := by
  have h : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-1 : ℝ) := by
    ext x
    exact (Real.rpow_neg_one ‖x‖).symm
  rw [h, memLp_two_norm_rpow_closedBall_one_finThree_iff]
  norm_num

/-- Exact integral of `|‖x‖ ^ α| ^ p` over the closed unit ball `B₁` in `ℝ^d` (`d ≥ 1`) for `p > 0`
and `α > -d / p`. -/
theorem setIntegral_closedBall_one_norm_rpow {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {α : ℝ}
    (hα : -(d : ℝ) / p < α) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |‖x‖ ^ α| ^ p =
      ((d : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) /
        (α * p + d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hαp : 0 < α * p + (d : ℝ) := by
    have := (div_lt_iff₀ hp).mp hα
    linarith
  have habs : (fun x : EuclideanSpace ℝ (Fin d) ↦ |‖x‖ ^ α| ^ p) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ α) ^ p := by
    ext x
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) α)]
  have hint_rad : IntegrableOn (fun y : ℝ ↦ y ^ (α * p + (d : ℝ) - 1)) (Ioo 0 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ α) ^ p)
      (Metric.ball 0 1) volume := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun r : ℝ ↦ (r ^ α) ^ p)]
    refine hint_rad.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le,
      ← Real.rpow_add hy.1, Nat.cast_sub hd, Nat.cast_one]
    ring_nf
  rw [habs, restrict_closedBall_eq_ball 1 one_ne_zero,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball]
  have hsphere : ∀ s ∈ Ioo (0 : ℝ) 1,
      s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ α) ^ p ∂volume.toSphere) =
        ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          s ^ (α * p + (d : ℝ) - 1) := by
    intro s hs
    have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ α) ^ p = (s ^ α) ^ p := by
      intro θ
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere θ, mul_one]
    simp_rw [hnorm]
    rw [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
      smul_eq_mul, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le, Nat.cast_sub hd,
      Nat.cast_one]
    calc
      s ^ ((d : ℝ) - 1) *
          ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * s ^ (α * p))
          = ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
              (s ^ (α * p) * s ^ ((d : ℝ) - 1)) := by
            ring
      _ = ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
            s ^ (α * p + (d : ℝ) - 1) := by
            rw [← Real.rpow_add hs.1, add_sub_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < α * p + (d : ℝ) - 1))]
  have h1 : α * p + (d : ℝ) - 1 + 1 = α * p + (d : ℝ) := by ring
  rw [h1, Real.one_rpow, Real.zero_rpow hαp.ne', sub_zero, mul_one_div]

/-- Exact $L^p$ norm of `x ↦ ‖x‖ ^ α` on the closed unit ball `B₁` in `ℝ^d` (`d ≥ 1`) for
`0 < p < ∞` and `α > -d / p`. -/
theorem lpNorm_closedBall_one_norm_rpow {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : 0 < p)
    (hptop : p ≠ ⊤) {α : ℝ} (hα : -(d : ℝ) / p.toReal < α) :
    MeasureTheory.lpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α) p
      (MeasureTheory.volume.restrict (Metric.closedBall 0 1)) =
      (((d : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) /
        (α * p.toReal + d)) ^ p.toReal⁻¹ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  have hf_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α)
      (volume.restrict (Metric.closedBall 0 1)) :=
    ((continuous_norm.measurable.pow_const α).aestronglyMeasurable).restrict
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0.ne' hptop hf_meas]
  congr 1
  simpa only [Real.norm_eq_abs] using setIntegral_closedBall_one_norm_rpow hd hq hα

end UnitBallLp

section DomainsAndAnnuli

/-- The punctured exterior domain `Ω_ε = {x ∈ ℝ^d : ε ≤ ‖x‖}` excluding an `ε`-ball around the
origin. -/
def puncturedDomain (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ε ≤ ‖x‖}

/-- Definitional equality for `puncturedDomain`. -/
lemma puncturedDomain_def (d : ℕ) (ε : ℝ) :
    puncturedDomain d ε = {x | ε ≤ ‖x‖} := rfl

/-- Membership characterization for `puncturedDomain`. -/
@[simp, grind =]
lemma mem_puncturedDomain_iff {d : ℕ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ puncturedDomain d ε ↔ ε ≤ ‖x‖ := Iff.rfl

/-- The closed annulus `A_{a,b} = {x ∈ ℝ^d : a ≤ ‖x‖ ∧ ‖x‖ ≤ b}` between radii `a` and `b`. -/
def annulus (d : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

/-- Definitional equality for `annulus`. -/
lemma annulus_def (d : ℕ) (a b : ℝ) :
    annulus d a b = {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := rfl

/-- Membership characterization for `annulus`. -/
@[simp, grind =]
lemma mem_annulus_iff {d : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ annulus d a b ↔ a ≤ ‖x‖ ∧ ‖x‖ ≤ b := Iff.rfl

/-- An annulus `A_{a,b}` is the intersection of the punctured domain `Ω_a` and the closed ball
`closedBall 0 b`. -/
lemma annulus_eq_inter_closedBall (d : ℕ) (a b : ℝ) :
    annulus d a b = puncturedDomain d a ∩ Metric.closedBall 0 b := by
  ext x
  simp

/-- Every annulus `A_{a,b}` is contained in `closedBall 0 b`. -/
lemma annulus_subset_closedBall (d : ℕ) (a b : ℝ) :
    annulus d a b ⊆ Metric.closedBall 0 b := by
  intro x hx
  exact mem_closedBall_zero_iff.mpr hx.2

/-- Every annulus `A_{a,b}` is contained in `puncturedDomain d a`. -/
lemma annulus_subset_puncturedDomain (d : ℕ) (a b : ℝ) :
    annulus d a b ⊆ puncturedDomain d a :=
  fun _ hx ↦ hx.1

/-- For `ε > 0`, the punctured domain `Ω_ε` does not contain the origin. -/
lemma puncturedDomain_subset_compl_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    puncturedDomain d ε ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx hx0
  rw [mem_puncturedDomain_iff, Set.mem_singleton_iff.mp hx0, norm_zero] at hx
  linarith

/-- For `a > 0`, the annulus `A_{a,b}` does not contain the origin. -/
lemma annulus_subset_compl_zero {d : ℕ} {a b : ℝ} (ha : 0 < a) :
    annulus d a b ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
  (annulus_subset_puncturedDomain d a b).trans (puncturedDomain_subset_compl_zero ha)

/-- Every punctured domain `Ω_ε` is closed in `ℝ^d`. -/
theorem isClosed_puncturedDomain (d : ℕ) (ε : ℝ) :
    IsClosed (puncturedDomain d ε) :=
  isClosed_le continuous_const continuous_norm

/-- Every annulus `A_{a,b}` is closed in `ℝ^d`. -/
theorem isClosed_annulus (d : ℕ) (a b : ℝ) :
    IsClosed (annulus d a b) := by
  rw [annulus_eq_inter_closedBall]
  exact (isClosed_puncturedDomain d a).inter Metric.isClosed_closedBall

/-- Every annulus `A_{a,b}` is compact in `ℝ^d`. -/
theorem isCompact_annulus (d : ℕ) (a b : ℝ) :
    IsCompact (annulus d a b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_annulus d a b)
    (Metric.isBounded_closedBall.subset (annulus_subset_closedBall d a b))

/-- Every punctured domain `Ω_ε` is Borel measurable in `ℝ^d`. -/
theorem measurableSet_puncturedDomain (d : ℕ) (ε : ℝ) :
    MeasurableSet (puncturedDomain d ε) :=
  (isClosed_puncturedDomain d ε).measurableSet

/-- Every annulus `A_{a,b}` is Borel measurable in `ℝ^d`. -/
theorem measurableSet_annulus (d : ℕ) (a b : ℝ) :
    MeasurableSet (annulus d a b) :=
  (isClosed_annulus d a b).measurableSet

/-- In dimension `d ≥ 1`, the annulus `A_{a,b}` is nonempty whenever `0 ≤ b` and `a ≤ b`. -/
theorem nonempty_annulus {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hb0 : 0 ≤ b) (hab : a ≤ b) :
    (annulus d a b).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨b • e₀, ?_⟩
  rw [mem_annulus_iff, norm_smul, Real.norm_of_nonneg hb0, he₀, mul_one]
  exact ⟨hab, le_rfl⟩

/-- In dimension `d ≥ 1`, every non-degenerate annulus `A_{a,b}` with `0 < a < b` has strictly
positive Lebesgue measure. -/
theorem measure_annulus_pos {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < MeasureTheory.volume (annulus d a b) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hr₀ : 0 < (a + b) / 2 := by linarith
  have hδ : 0 < (b - a) / 2 := by linarith
  have hsub : Metric.ball (((a + b) / 2) • e₀) ((b - a) / 2) ⊆ annulus d a b := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcenter : ‖((a + b) / 2) • e₀‖ = (a + b) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le, he₀, mul_one]
    rw [mem_annulus_iff]
    refine ⟨?_, ?_⟩
    · have htri : (a + b) / 2 ≤ ‖y - ((a + b) / 2) • e₀‖ + ‖y‖ := by
        simpa [hcenter, norm_sub_rev] using norm_le_norm_sub_add (((a + b) / 2) • e₀) y
      linarith
    · have htri : ‖y‖ ≤ ‖y - ((a + b) / 2) • e₀‖ + (a + b) / 2 := by
        simpa [hcenter] using norm_le_norm_sub_add y (((a + b) / 2) • e₀)
      linarith
  exact (Metric.measure_ball_pos volume (((a + b) / 2) • e₀) hδ).trans_le (measure_mono hsub)

/-- For `a > 0`, every real power `x ↦ ‖x‖ ^ α` is continuous on the annulus `A_{a,b}`. -/
theorem continuousOn_norm_rpow_annulus {d : ℕ} {a b : ℝ} (ha : 0 < a) (α : ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α) (annulus d a b) :=
  continuous_norm.continuousOn.rpow_const fun _ hx ↦ Or.inl (ha.trans_le hx.1).ne'

/-- For `a > 0`, the radial logarithm `x ↦ Real.log ‖x‖` is continuous on the annulus `A_{a,b}`. -/
theorem continuousOn_log_norm_annulus {d : ℕ} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) (annulus d a b) :=
  continuous_norm.continuousOn.log fun _ hx ↦ (ha.trans_le hx.1).ne'

/-- Any function continuous on the compact annulus `A_{a,b}` belongs to `L^p(A_{a,b})` for every
exponent `p : ℝ≥0∞`. -/
theorem memLp_of_continuousOn_annulus {d : ℕ} {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (annulus d a b)) (p : ℝ≥0∞) :
    MeasureTheory.MemLp f p (MeasureTheory.volume.restrict (annulus d a b)) := by
  have hcomp : IsCompact (annulus d a b) := isCompact_annulus d a b
  have hmeas : MeasurableSet (annulus d a b) := hcomp.isClosed.measurableSet
  have : IsFiniteMeasure (volume.restrict (annulus d a b)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hcomp.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf
  exact MeasureTheory.MemLp.of_bound (hf.aestronglyMeasurable hmeas) C
    ((MeasureTheory.ae_restrict_mem hmeas).mono fun _ hx ↦ hC _ hx)

/-- For `a > 0` and any real exponent `α`, `x ↦ ‖x‖ ^ α` belongs to `L^p(A_{a,b})` for every
`p : ℝ≥0∞`. -/
theorem memLp_norm_rpow_annulus {d : ℕ} {a b : ℝ} (ha : 0 < a) (α : ℝ) (p : ℝ≥0∞) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α) p
      (MeasureTheory.volume.restrict (annulus d a b)) :=
  memLp_of_continuousOn_annulus (continuousOn_norm_rpow_annulus ha α) p

/-- For `a > 0`, `x ↦ Real.log ‖x‖` belongs to `L^p(A_{a,b})` for every `p : ℝ≥0∞`. -/
theorem memLp_log_norm_annulus {d : ℕ} {a b : ℝ} (ha : 0 < a) (p : ℝ≥0∞) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) p
      (MeasureTheory.volume.restrict (annulus d a b)) :=
  memLp_of_continuousOn_annulus (continuousOn_log_norm_annulus ha) p

end DomainsAndAnnuli

end Papers.arxiv_2602_08419

end
