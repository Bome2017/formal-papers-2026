module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.HelmholtzKernel3D
public import PaperLib.NumericalAnalysis.BoundaryElement.MaxwellPlaneWave
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuous Boundary Integral Operators and Hyper-Singularity Cancellation

Formalization of the Cauchy principal value on $\mathbb{R}^3$, continuous magnetic-field and
single-layer operators $K^{(\kappa)}, K^{(0)}, K_{\mathrm{ext}}^{(\kappa)}, T^{(\kappa)},
T_{\mathrm{ext}}^{(\kappa)}$, tangential cross-gradient formulation of the scalar single-layer
potential, and exact hyper-singularity cancellation in the Müller combination
(`arXiv:2608.08314v1`).

## Main declarations

* `Papers.arxiv_2608_08314.crossVec3C_add_right`,
  `Papers.arxiv_2608_08314.crossVec3C_sub_right`,
  `Papers.arxiv_2608_08314.crossVec3C_smul_right`.
* `Papers.arxiv_2608_08314.cauchyPV3CAt`, `Papers.arxiv_2608_08314.HasCauchyPVAt`,
  `Papers.arxiv_2608_08314.hasCauchyPVAt_of_integrable`,
  `Papers.arxiv_2608_08314.hasCauchyPVAt_of_disjoint_support`,
  `Papers.arxiv_2608_08314.cauchyPV3CAt_sub`.
* `Papers.arxiv_2608_08314.mfieOp`, `Papers.arxiv_2608_08314.mfieOpStatic`,
  `Papers.arxiv_2608_08314.mfieOpExt`, `Papers.arxiv_2608_08314.mfieOp_sub_static`,
  `Papers.arxiv_2608_08314.mfieOp_sub_static_of_disjoint`,
  `Papers.arxiv_2608_08314.norm_mfieOpExt_le`,
  `Papers.arxiv_2608_08314.isBigO_mfieOpExt`.
* `Papers.arxiv_2608_08314.tangentCrossDir`,
  `Papers.arxiv_2608_08314.inner_normal_tangentCrossDir`,
  `Papers.arxiv_2608_08314.tangentialCrossGrad`,
  `Papers.arxiv_2608_08314.tangentialCrossGrad_apply`,
  `Papers.arxiv_2608_08314.tangentialCrossGrad_eq_crossVec3C_classicalGradScalar3C`,
  `Papers.arxiv_2608_08314.tangentialCrossGrad_add`,
  `Papers.arxiv_2608_08314.tangentialCrossGrad_congr`.
* `Papers.arxiv_2608_08314.singleLayerVecPot`, `Papers.arxiv_2608_08314.singleLayerScalarPot`,
  `Papers.arxiv_2608_08314.singleLayerOp`,
  `Papers.arxiv_2608_08314.singleLayerScalarPotExt`,
  `Papers.arxiv_2608_08314.singleLayerOpExt`,
  `Papers.arxiv_2608_08314.singleLayerOp_mueller_comb_eq_ext`,
  `Papers.arxiv_2608_08314.norm_singleLayerVecPot_le`,
  `Papers.arxiv_2608_08314.norm_singleLayerScalarPotExt_le`,
  `Papers.arxiv_2608_08314.isBigO_singleLayerOpExt`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section II.A, lines 125–129: `cauchyPV3CAt`, `HasCauchyPVAt`, `mfieOp`.
  * Section III.A, lines 402–406: `singleLayerVecPot`, `singleLayerScalarPot`, `singleLayerOp`.
  * Section V.A, lines 680–684: `mfieOpStatic`, `mfieOpExt`,
    `mfieOp_sub_static`, `mfieOp_sub_static_of_disjoint`, `norm_mfieOpExt_le`, `isBigO_mfieOpExt`.
  * Section V.B, lines 721–735: `singleLayerScalarPotExt`, `singleLayerOpExt`,
    `singleLayerOp_mueller_comb_eq_ext`, `norm_singleLayerVecPot_le`,
    `norm_singleLayerScalarPotExt_le`, `isBigO_singleLayerOpExt`.

## Formalization notes

Because the Newtonian single-layer potential on a 2D surface $\Gamma \subset \mathbb{R}^3$ with
nonzero surface divergence has a jump in its normal derivative across $\Gamma$, the scalar-potential
operator $n(x) \times \nabla \Phi(x)$ is formalized intrinsically via `tangentialCrossGrad`, whose
$j$-th component is the directional derivative along the tangential vector $e_j \times n(x) \perp
n(x)$. For any ambient-differentiable potential, `tangentialCrossGrad` coincides with
`crossVec3C (realToVec3C (n x)) (classicalGradScalar3C φ x)`, while on genuine 2D surfaces such as
the flat unit disk (see `Papers.arxiv_2608_08314.SingleLayerWitnesses`) the tangential hypotheses
of `singleLayerOp_mueller_comb_eq_ext` hold even though 3D ambient differentiability fails.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Algebraic, Continuity, and Measurability Helpers -/

/-- Right-additivity of `crossVec3C`. -/
theorem crossVec3C_add_right (u v w : Vec3C) :
    crossVec3C u (v + w) = crossVec3C u v + crossVec3C u w := by
  ext j; fin_cases j <;> simp <;> ring

/-- Right-subtractivity of `crossVec3C`. -/
theorem crossVec3C_sub_right (u v w : Vec3C) :
    crossVec3C u (v - w) = crossVec3C u v - crossVec3C u w := by
  ext j; fin_cases j <;> simp <;> ring

private lemma crossVec3C_add_left (u v w : Vec3C) :
    crossVec3C (u + v) w = crossVec3C u w + crossVec3C v w := by
  ext j; fin_cases j <;> simp <;> ring

/-- Right-homogeneity of `crossVec3C`. -/
theorem crossVec3C_smul_right (c : ℂ) (u v : Vec3C) :
    crossVec3C u (c • v) = c • crossVec3C u v := by
  ext j; fin_cases j <;> simp <;> ring

private lemma continuous_crossVec3C :
    Continuous (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦ ?_)
  have hc (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.1 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have hd (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases j
  · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))
  · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))
  · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))

private lemma aestronglyMeasurable_crossVec3C {σ : Measure Euclid3} {f g : Euclid3 → Vec3C}
    (hf : Measurable f) (hg : AEStronglyMeasurable g σ) :
    AEStronglyMeasurable (fun y ↦ crossVec3C (f y) (g y)) σ :=
  continuous_crossVec3C.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg)

private lemma measurable_realToVec3C_sub (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ realToVec3C (x - y)) :=
  ((PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦
    Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ j).comp (continuous_const.sub continuous_id)))).measurable

private lemma measurable_helmholtzGreenGrad (κ : ℂ) (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ helmholtzGreenGrad κ x y) := by
  rw [show (fun y ↦ helmholtzGreenGrad κ x y) = fun y ↦
      (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        ((1 + Complex.I * κ * (‖x - y‖ : ℂ)) * Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)))) •
        realToVec3C (x - y) from funext fun y ↦ helmholtzGreenGrad_def κ x y]
  have hn : Measurable (fun y : Euclid3 ↦ (‖x - y‖ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm).measurable
  have hs : Measurable (fun y : Euclid3 ↦
      -(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        ((1 + Complex.I * κ * (‖x - y‖ : ℂ)) *
          Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)))) :=
    ((measurable_const.div (measurable_const.mul (hn.pow_const 3))).neg).mul
      ((measurable_const.add (measurable_const.mul hn)).mul (measurable_const.mul hn).cexp)
  exact hs.smul (measurable_realToVec3C_sub x)

private lemma measurable_staticGreenGrad (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ staticGreenGrad x y) := by
  simpa only [helmholtzGreenGrad_zero] using measurable_helmholtzGreenGrad 0 x

private lemma measurable_extractedGreenGrad (κ : ℂ) (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ extractedGreenGrad κ x y) := by
  rw [show (fun y ↦ extractedGreenGrad κ x y) =
      fun y ↦ helmholtzGreenGrad κ x y - staticGreenGrad x y from
    funext fun y ↦ (helmholtzGreenGrad_sub_staticGreenGrad κ x y).symm]
  exact (measurable_helmholtzGreenGrad κ x).sub (measurable_staticGreenGrad x)

private lemma measurable_helmholtzGreen (κ : ℂ) (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ helmholtzGreen κ x y) := by
  rw [show (fun y ↦ helmholtzGreen κ x y) = fun y ↦
      Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) from
    funext fun y ↦ helmholtzGreen_def κ x y]
  have hn : Measurable (fun y : Euclid3 ↦ (‖x - y‖ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm).measurable
  exact (measurable_const.mul hn).cexp.div (measurable_const.mul hn)

private lemma measurable_staticGreen (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ staticGreen x y) := by
  simpa only [helmholtzGreen_zero] using measurable_helmholtzGreen 0 x

private lemma measurable_extractedGreen (κ : ℂ) (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ extractedGreen κ x y) := by
  rw [show (fun y ↦ extractedGreen κ x y) = fun y ↦ helmholtzGreen κ x y - staticGreen x y from
    funext fun y ↦ (helmholtzGreen_sub_staticGreen κ x y).symm]
  exact (measurable_helmholtzGreen κ x).sub (measurable_staticGreen x)

/-! ### Section 1: Cauchy Principal Value on $\mathbb{R}^3$ -/

section CauchyPrincipalValue

/-- Cauchy principal value of $f : \mathbb{R}^3 \to \mathbb{C}^3$ at $x$ with respect to $\sigma$:
$\lim_{\varepsilon \to 0^+} \int_{\|x - y\| > \varepsilon} f(y)\,d\sigma(y)$. -/
noncomputable def cauchyPV3CAt (σ : Measure Euclid3) (x : Euclid3) (f : Euclid3 → Vec3C) :
    Vec3C :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦
    ∫ y in {y : Euclid3 | ε < ‖x - y‖}, f y ∂σ

/-- Definitional expansion of `cauchyPV3CAt`. -/
lemma cauchyPV3CAt_def (σ : Measure Euclid3) (x : Euclid3) (f : Euclid3 → Vec3C) :
    cauchyPV3CAt σ x f =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦
        ∫ y in {y : Euclid3 | ε < ‖x - y‖}, f y ∂σ := by
  rfl

/-- Convergence predicate asserting that the Cauchy principal value of `f` at `x` equals `L`. -/
def HasCauchyPVAt (σ : Measure Euclid3) (x : Euclid3) (f : Euclid3 → Vec3C) (L : Vec3C) :
    Prop :=
  Filter.Tendsto (fun ε ↦ ∫ y in {y : Euclid3 | ε < ‖x - y‖}, f y ∂σ)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L)

/-- Equivalence characterization of `HasCauchyPVAt`. -/
lemma hasCauchyPVAt_iff (σ : Measure Euclid3) (x : Euclid3) (f : Euclid3 → Vec3C) (L : Vec3C) :
    HasCauchyPVAt σ x f L ↔
      Filter.Tendsto (fun ε ↦ ∫ y in {y : Euclid3 | ε < ‖x - y‖}, f y ∂σ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L) := by
  rfl

/-- If the Cauchy principal value converges to `L`, then `cauchyPV3CAt` equals `L`. -/
theorem cauchyPV3CAt_eq_of_tendsto {σ : Measure Euclid3} {x : Euclid3} {f : Euclid3 → Vec3C}
    {L : Vec3C} (hL : HasCauchyPVAt σ x f L) :
    cauchyPV3CAt σ x f = L :=
  hL.limUnder_eq

private lemma measurableSet_annulus_gt (x : Euclid3) (ε : ℝ) :
    MeasurableSet {y : Euclid3 | ε < ‖x - y‖} :=
  measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable

/-- Any `σ`-integrable vector field with `σ {x} = 0` has Cauchy principal value `∫ y, f y ∂σ`. -/
theorem hasCauchyPVAt_of_integrable {σ : Measure Euclid3} {x : Euclid3} {f : Euclid3 → Vec3C}
    (hf : Integrable f σ) (hx : σ {x} = 0) :
    HasCauchyPVAt σ x f (∫ y, f y ∂σ) := by
  rw [hasCauchyPVAt_iff]
  rw [show (fun ε : ℝ ↦ ∫ y in {y : Euclid3 | ε < ‖x - y‖}, f y ∂σ) =
      fun ε : ℝ ↦ ∫ y, ({y : Euclid3 | ε < ‖x - y‖}).indicator f y ∂σ from
    funext fun ε ↦ (integral_indicator (measurableSet_annulus_gt x ε)).symm]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖) ?_ ?_ hf.norm ?_
  · exact Filter.Eventually.of_forall fun ε ↦
      hf.aestronglyMeasurable.indicator (measurableSet_annulus_gt x ε)
  · exact Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun y ↦
      norm_indicator_le_norm_self f y
  · have hne : ∀ᵐ y ∂σ, y ≠ x := by rw [ae_iff]; convert hx using 2; ext y; simp
    filter_upwards [hne] with y hy
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < ‖x - y‖ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (norm_sub_pos_iff.mpr hy.symm))
    exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ (indicator_of_mem hε f).symm)

/-- For `Integrable f σ` and `σ {x} = 0`, `cauchyPV3CAt σ x f` equals `∫ y, f y ∂σ`. -/
theorem cauchyPV3CAt_eq_integral_of_integrable {σ : Measure Euclid3} {x : Euclid3}
    {f : Euclid3 → Vec3C} (hf : Integrable f σ) (hx : σ {x} = 0) :
    cauchyPV3CAt σ x f = ∫ y, f y ∂σ :=
  cauchyPV3CAt_eq_of_tendsto (hasCauchyPVAt_of_integrable hf hx)

/-- If `f` vanishes `σ`-a.e. inside a ball around `x`, then the Cauchy principal value at `x`
equals `∫ y, f y ∂σ` without requiring `σ {x} = 0`. -/
theorem hasCauchyPVAt_of_disjoint_support {σ : Measure Euclid3} {x : Euclid3}
    {f : Euclid3 → Vec3C} (hsupp : ∃ δ > 0, ∀ᵐ y ∂σ, f y = 0 ∨ δ ≤ ‖x - y‖) :
    HasCauchyPVAt σ x f (∫ y, f y ∂σ) := by
  rcases hsupp with ⟨δ, hδ, hsupp⟩
  rw [hasCauchyPVAt_iff]
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  refine tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ ?_)
  symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (hsupp.mono fun y hy hnot ↦ ?_)
  rcases hy with h0 | hle
  · exact h0
  · exact absurd (lt_of_lt_of_le hε hle) hnot

/-- Disjoint-support equality `cauchyPV3CAt σ x f = ∫ y, f y ∂σ`. -/
theorem cauchyPV3CAt_eq_integral_of_disjoint_support {σ : Measure Euclid3} {x : Euclid3}
    {f : Euclid3 → Vec3C} (hsupp : ∃ δ > 0, ∀ᵐ y ∂σ, f y = 0 ∨ δ ≤ ‖x - y‖) :
    cauchyPV3CAt σ x f = ∫ y, f y ∂σ :=
  cauchyPV3CAt_eq_of_tendsto (hasCauchyPVAt_of_disjoint_support hsupp)

/-- Additivity of convergent Cauchy principal values. -/
theorem hasCauchyPVAt_add {σ : Measure Euclid3} {x : Euclid3} {f g : Euclid3 → Vec3C}
    {Lf Lg : Vec3C} (hf : HasCauchyPVAt σ x f Lf) (hg : HasCauchyPVAt σ x g Lg)
    (hf_int : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn f {y : Euclid3 | ε < ‖x - y‖} σ)
    (hg_int : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn g {y : Euclid3 | ε < ‖x - y‖} σ) :
    HasCauchyPVAt σ x (fun y ↦ f y + g y) (Lf + Lg) := by
  rw [hasCauchyPVAt_iff] at hf hg ⊢
  exact (hf.add hg).congr' ((hf_int.and hg_int).mono fun ε hε ↦ (integral_add hε.1 hε.2).symm)

/-- Subtraction linearity of convergent Cauchy principal values. -/
theorem hasCauchyPVAt_sub {σ : Measure Euclid3} {x : Euclid3} {f g : Euclid3 → Vec3C}
    {Lf Lg : Vec3C} (hf : HasCauchyPVAt σ x f Lf) (hg : HasCauchyPVAt σ x g Lg)
    (hf_int : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn f {y : Euclid3 | ε < ‖x - y‖} σ)
    (hg_int : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn g {y : Euclid3 | ε < ‖x - y‖} σ) :
    HasCauchyPVAt σ x (fun y ↦ f y - g y) (Lf - Lg) := by
  rw [hasCauchyPVAt_iff] at hf hg ⊢
  exact (hf.sub hg).congr' ((hf_int.and hg_int).mono fun ε hε ↦ (integral_sub hε.1 hε.2).symm)

/-- Subtraction linearity of `cauchyPV3CAt` on convergent principal values. -/
theorem cauchyPV3CAt_sub {σ : Measure Euclid3} {x : Euclid3} {f g : Euclid3 → Vec3C}
    {Lf Lg : Vec3C} (hf : HasCauchyPVAt σ x f Lf) (hg : HasCauchyPVAt σ x g Lg)
    (hf_int : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn f {y : Euclid3 | ε < ‖x - y‖} σ)
    (hg_int : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn g {y : Euclid3 | ε < ‖x - y‖} σ) :
    cauchyPV3CAt σ x (fun y ↦ f y - g y) = cauchyPV3CAt σ x f - cauchyPV3CAt σ x g := by
  rw [cauchyPV3CAt_eq_of_tendsto (hasCauchyPVAt_sub hf hg hf_int hg_int),
    cauchyPV3CAt_eq_of_tendsto hf, cauchyPV3CAt_eq_of_tendsto hg]

end CauchyPrincipalValue

/-! ### Section 2: Continuous MFIE Operators $K^{(\kappa)}, K^{(0)}, K_{\mathrm{ext}}^{(\kappa)}$ -/

section MFIEOperators

/-- Continuous magnetic-field boundary integral operator $K^{(\kappa)}$. -/
noncomputable def mfieOp (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  crossVec3C (realToVec3C (n x))
    (cauchyPV3CAt σ x fun y ↦ crossVec3C (helmholtzGreenGrad κ x y) (j y))

/-- Definitional expansion of `mfieOp`. -/
lemma mfieOp_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    mfieOp σ n κ j x =
      crossVec3C (realToVec3C (n x))
        (cauchyPV3CAt σ x fun y ↦ crossVec3C (helmholtzGreenGrad κ x y) (j y)) := by
  rfl

/-- Static ($\kappa = 0$) MFIE operator $K^{(0)}$. -/
noncomputable def mfieOpStatic (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (j : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  mfieOp σ n 0 j x

/-- Definitional expansion of `mfieOpStatic`. -/
lemma mfieOpStatic_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    mfieOpStatic σ n j x = mfieOp σ n 0 j x := by
  rfl

/-- Static MFIE representation in terms of `staticGreenGrad`. -/
lemma mfieOpStatic_eq (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    mfieOpStatic σ n j x =
      crossVec3C (realToVec3C (n x))
        (cauchyPV3CAt σ x fun y ↦ crossVec3C (staticGreenGrad x y) (j y)) := by
  simp only [mfieOpStatic_def, mfieOp_def, helmholtzGreenGrad_zero]

/-- Static-extracted MFIE operator $K_{\mathrm{ext}}^{(\kappa)}$. -/
noncomputable def mfieOpExt (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  crossVec3C (realToVec3C (n x)) (∫ y, crossVec3C (extractedGreenGrad κ x y) (j y) ∂σ)

/-- Definitional expansion of `mfieOpExt`. -/
lemma mfieOpExt_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    mfieOpExt σ n κ j x =
      crossVec3C (realToVec3C (n x)) (∫ y, crossVec3C (extractedGreenGrad κ x y) (j y) ∂σ) := by
  rfl

/-- Norm bound $\|u \times v\|_2 \le 2 \|u\|_2 \|v\|_2$ on `Vec3C`. -/
theorem norm_crossVec3C_le (u v : Vec3C) : ‖crossVec3C u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have h := MeasureTheory.norm_crossVec3C_le u v
  have hnonneg : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  linarith

private lemma norm_staticGreenGrad_le {x y : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hxy : δ ≤ ‖x - y‖) :
    ‖staticGreenGrad x y‖ ≤ 1 / (4 * Real.pi * δ ^ 2) := by
  have hR : 0 < ‖x - y‖ := lt_of_lt_of_le hδ hxy
  rw [staticGreenGrad_def, norm_smul, norm_realToVec3C, norm_neg, norm_div, norm_one,
    norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hR,
    show 1 / (4 * Real.pi * ‖x - y‖ ^ 3) * ‖x - y‖ = 1 / (4 * Real.pi * ‖x - y‖ ^ 2) by
      field_simp [hR.ne', Real.pi_ne_zero]]
  gcongr

private lemma integrable_cross_extractedGreenGrad {σ : Measure Euclid3} (κ : ℝ)
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) (x : Euclid3) :
    Integrable (fun y ↦ crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)) σ := by
  refine (hj.norm.const_mul (κ ^ 2 / (8 * Real.pi))).mono'
    (aestronglyMeasurable_crossVec3C (measurable_extractedGreenGrad (κ : ℂ) x)
      hj.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  calc ‖crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)‖
      ≤ ‖extractedGreenGrad (κ : ℂ) x y‖ * ‖j y‖ := MeasureTheory.norm_crossVec3C_le _ _
    _ ≤ (κ ^ 2 / (8 * Real.pi)) * ‖j y‖ := by
        gcongr; exact norm_extractedGreenGrad_le_all κ x y

private lemma integrableOn_cross_staticGreenGrad {σ : Measure Euclid3}
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) (x : Euclid3) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (j y))
      {y : Euclid3 | ε < ‖x - y‖} σ := by
  refine (hj.integrableOn.norm.const_mul (1 / (4 * Real.pi * ε ^ 2))).mono'
    ((aestronglyMeasurable_crossVec3C (measurable_staticGreenGrad x)
      hj.aestronglyMeasurable).restrict)
    (ae_restrict_of_forall_mem (measurableSet_annulus_gt x ε) fun y hy ↦ ?_)
  calc ‖crossVec3C (staticGreenGrad x y) (j y)‖
      ≤ ‖staticGreenGrad x y‖ * ‖j y‖ := MeasureTheory.norm_crossVec3C_le _ _
    _ ≤ (1 / (4 * Real.pi * ε ^ 2)) * ‖j y‖ := by
        gcongr; exact norm_staticGreenGrad_le hε (le_of_lt hy)

/-- Static extraction identity for the MFIE operator:
$K^{(\kappa)} j(x) - K^{(0)} j(x) = K_{\mathrm{ext}}^{(\kappa)} j(x)$ when $\sigma(\{x\}) = 0$,
`j` is $\sigma$-integrable, and the static Cauchy principal value exists at `x`. -/
theorem mfieOp_sub_static (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℝ)
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) (x : Euclid3) (hx : σ {x} = 0)
    (hstat : ∃ L, HasCauchyPVAt σ x (fun y ↦ crossVec3C (staticGreenGrad x y) (j y)) L) :
    mfieOp σ n (κ : ℂ) j x - mfieOpStatic σ n j x = mfieOpExt σ n (κ : ℂ) j x := by
  rcases hstat with ⟨L, hL⟩
  let fStat : Euclid3 → Vec3C := fun y ↦ crossVec3C (staticGreenGrad x y) (j y)
  let fExt : Euclid3 → Vec3C := fun y ↦ crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)
  let fHelm : Euclid3 → Vec3C := fun y ↦ crossVec3C (helmholtzGreenGrad (κ : ℂ) x y) (j y)
  have hfExt_int : Integrable fExt σ := integrable_cross_extractedGreenGrad κ hj x
  have hExt_pv : HasCauchyPVAt σ x fExt (∫ y, fExt y ∂σ) :=
    hasCauchyPVAt_of_integrable hfExt_int hx
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hfStat_on : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn fStat {y : Euclid3 | ε < ‖x - y‖} σ :=
    hpos.mono fun ε hε ↦ integrableOn_cross_staticGreenGrad hj x hε
  have hfExt_on : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn fExt {y : Euclid3 | ε < ‖x - y‖} σ :=
    Filter.Eventually.of_forall fun _ ↦ hfExt_int.integrableOn
  have hsum : (fun y ↦ fStat y + fExt y) = fHelm := by
    ext y; dsimp only [fStat, fExt, fHelm]
    rw [← crossVec3C_add_left, ← helmholtzGreenGrad_sub_staticGreenGrad, add_sub_cancel]
  have hHelm_pv : HasCauchyPVAt σ x fHelm (L + ∫ y, fExt y ∂σ) := by
    rw [← hsum]; exact hasCauchyPVAt_add hL hExt_pv hfStat_on hfExt_on
  rw [mfieOp_def, mfieOpStatic_eq, mfieOpExt_def, ← crossVec3C_sub_right]
  congr 1
  change cauchyPV3CAt σ x fHelm - cauchyPV3CAt σ x fStat = ∫ y, fExt y ∂σ
  rw [cauchyPV3CAt_eq_of_tendsto hHelm_pv, cauchyPV3CAt_eq_of_tendsto hL, add_sub_cancel_left]

/-- Static extraction identity for the MFIE operator without any principal-value existence
or $\sigma(\{x\}) = 0$ assumption when `j` vanishes $\sigma$-a.e. inside a ball around `x`. -/
theorem mfieOp_sub_static_of_disjoint (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℝ)
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) (x : Euclid3)
    (hsupp : ∃ δ > 0, ∀ᵐ y ∂σ, j y = 0 ∨ δ ≤ ‖x - y‖) :
    mfieOp σ n (κ : ℂ) j x - mfieOpStatic σ n j x = mfieOpExt σ n (κ : ℂ) j x := by
  rcases hsupp with ⟨δ, hδ, hsupp⟩
  let fStat : Euclid3 → Vec3C := fun y ↦ crossVec3C (staticGreenGrad x y) (j y)
  let fExt : Euclid3 → Vec3C := fun y ↦ crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)
  let fHelm : Euclid3 → Vec3C := fun y ↦ crossVec3C (helmholtzGreenGrad (κ : ℂ) x y) (j y)
  have hsupp_stat : ∃ δ' > 0, ∀ᵐ y ∂σ, fStat y = 0 ∨ δ' ≤ ‖x - y‖ :=
    ⟨δ, hδ, hsupp.mono fun y hy ↦ hy.imp (fun h0 ↦ by simp [fStat, h0]) id⟩
  have hsupp_helm : ∃ δ' > 0, ∀ᵐ y ∂σ, fHelm y = 0 ∨ δ' ≤ ‖x - y‖ :=
    ⟨δ, hδ, hsupp.mono fun y hy ↦ hy.imp (fun h0 ↦ by simp [fHelm, h0]) id⟩
  have hfExt_int : Integrable fExt σ := integrable_cross_extractedGreenGrad κ hj x
  have hfStat_int : Integrable fStat σ := by
    refine (hj.norm.const_mul (1 / (4 * Real.pi * δ ^ 2))).mono'
      (aestronglyMeasurable_crossVec3C (measurable_staticGreenGrad x) hj.aestronglyMeasurable)
      (hsupp.mono fun y hy ↦ ?_)
    rcases hy with h0 | hle
    · simp [fStat, h0]
    · calc ‖fStat y‖ ≤ ‖staticGreenGrad x y‖ * ‖j y‖ := MeasureTheory.norm_crossVec3C_le _ _
        _ ≤ (1 / (4 * Real.pi * δ ^ 2)) * ‖j y‖ := by
            gcongr; exact norm_staticGreenGrad_le hδ hle
  have hsum : (fun y ↦ fStat y + fExt y) = fHelm := by
    ext y; dsimp only [fStat, fExt, fHelm]
    rw [← crossVec3C_add_left, ← helmholtzGreenGrad_sub_staticGreenGrad, add_sub_cancel]
  have hfHelm_int : Integrable fHelm σ := by rw [← hsum]; exact hfStat_int.add hfExt_int
  rw [mfieOp_def, mfieOpStatic_eq, mfieOpExt_def, ← crossVec3C_sub_right]
  congr 1
  change cauchyPV3CAt σ x fHelm - cauchyPV3CAt σ x fStat = ∫ y, fExt y ∂σ
  rw [cauchyPV3CAt_eq_integral_of_disjoint_support hsupp_helm,
    cauchyPV3CAt_eq_integral_of_disjoint_support hsupp_stat, ← integral_sub hfHelm_int hfStat_int]
  congr 1; ext y; rw [← hsum]; simp

/-- Uniform low-frequency norm bound for `mfieOpExt`:
$\|K_{\mathrm{ext}}^{(\kappa)} j(x)\|_2 \le
2 \|n(x)\|_2 \frac{\kappa^2}{8\pi} \int \|j\|_2\,d\sigma$. -/
theorem norm_mfieOpExt_le (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℝ)
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) (x : Euclid3) :
    ‖mfieOpExt σ n (κ : ℂ) j x‖ ≤
      2 * ‖n x‖ * (κ ^ 2 / (8 * Real.pi)) * ∫ y, ‖j y‖ ∂σ := by
  have h1 : ‖∫ y, crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y) ∂σ‖ ≤
      ∫ y, ‖crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)‖ ∂σ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ y, ‖crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)‖ ∂σ ≤
      ∫ y, (κ ^ 2 / (8 * Real.pi)) * ‖j y‖ ∂σ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hj.norm.const_mul _) (Filter.Eventually.of_forall fun y ↦ ?_)
    calc ‖crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y)‖
        ≤ ‖extractedGreenGrad (κ : ℂ) x y‖ * ‖j y‖ := MeasureTheory.norm_crossVec3C_le _ _
      _ ≤ (κ ^ 2 / (8 * Real.pi)) * ‖j y‖ := by
          gcongr; exact norm_extractedGreenGrad_le_all κ x y
  calc ‖mfieOpExt σ n (κ : ℂ) j x‖
      = ‖crossVec3C (realToVec3C (n x))
          (∫ y, crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y) ∂σ)‖ := rfl
    _ ≤ 2 * ‖realToVec3C (n x)‖ *
          ‖∫ y, crossVec3C (extractedGreenGrad (κ : ℂ) x y) (j y) ∂σ‖ :=
        norm_crossVec3C_le _ _
    _ ≤ 2 * ‖n x‖ * ∫ y, (κ ^ 2 / (8 * Real.pi)) * ‖j y‖ ∂σ := by
        rw [norm_realToVec3C]; gcongr; exact h1.trans h2
    _ = 2 * ‖n x‖ * (κ ^ 2 / (8 * Real.pi)) * ∫ y, ‖j y‖ ∂σ := by
        rw [integral_const_mul]; ring

/-- Low-frequency quadratic scaling $(K_{\mathrm{ext}}^{(\omega / c)} j)(x) = \mathcal{O}(\omega^2)$
as $\omega \to 0^+$. -/
theorem isBigO_mfieOpExt (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c : ℝ} (hc : 0 < c)
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) (x : Euclid3) :
    (fun ω : ℝ ↦ mfieOpExt σ n ((ω / c : ℝ) : ℂ) j x) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ 2 := by
  refine Asymptotics.IsBigO.of_bound
    (2 * ‖n x‖ / (8 * Real.pi * c ^ 2) * ∫ y, ‖j y‖ ∂σ) ?_
  filter_upwards with ω
  have hle := norm_mfieOpExt_le σ n (ω / c) hj x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
  calc ‖mfieOpExt σ n ((ω / c : ℝ) : ℂ) j x‖
      ≤ 2 * ‖n x‖ * ((ω / c) ^ 2 / (8 * Real.pi)) * ∫ y, ‖j y‖ ∂σ := hle
    _ = (2 * ‖n x‖ / (8 * Real.pi * c ^ 2) * ∫ y, ‖j y‖ ∂σ) * ω ^ 2 := by
        field_simp [hc.ne', Real.pi_ne_zero]

end MFIEOperators

/-! ### Section 3: Intrinsic Tangential Cross-Gradient and Single-Layer Operators -/

section TangentialCrossGradient

private lemma fderiv_eq_dot_classicalGradScalar3C {φ : Euclid3 → ℂ} {x : Euclid3}
    (h : Euclid3) :
    fderiv ℝ φ x h = dotVec3C (classicalGradScalar3C φ x) (realToVec3C h) := by
  have hsum : h = ∑ j : Fin 3, h j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum]
  rw [map_sum]
  simp only [map_smul, Complex.real_smul, dotVec3C_def, classicalGradScalar3C_apply,
    partialDerivComplex_apply, realToVec3C_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Tangential direction $e_j \times n \in \mathbb{R}^3$ orthogonal to the normal vector $n$. -/
noncomputable def tangentCrossDir (n : Euclid3) (j : Fin 3) : Euclid3 :=
  WithLp.toLp 2 ((EuclideanSpace.single j (1 : ℝ)).ofLp ⨯₃ n.ofLp)

/-- Explicit cross-product formula for `tangentCrossDir`. -/
theorem tangentCrossDir_eq (n : Euclid3) (j : Fin 3) :
    tangentCrossDir n j = WithLp.toLp 2 ((EuclideanSpace.single j (1 : ℝ)).ofLp ⨯₃ n.ofLp) := by
  rfl

/-- Every tangential cross-gradient direction `tangentCrossDir n j` is orthogonal to `n`. -/
theorem inner_normal_tangentCrossDir (n : Euclid3) (j : Fin 3) :
    inner ℝ n (tangentCrossDir n j) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;>
    simp [tangentCrossDir, cross_apply, EuclideanSpace.single] <;> ring

/-- Intrinsic tangential cross-gradient $n \times \nabla \varphi(x)$, whose $j$-th component is
the directional derivative of $\varphi$ at $x$ along the tangential direction $e_j \times n$. -/
noncomputable def tangentialCrossGrad (n : Euclid3) (φ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ deriv (fun t : ℝ ↦ φ (x + t • tangentCrossDir n j)) 0

/-- Coordinate evaluation of `tangentialCrossGrad`. -/
@[simp, grind =] theorem tangentialCrossGrad_apply (n : Euclid3) (φ : Euclid3 → ℂ) (x : Euclid3)
    (j : Fin 3) :
    tangentialCrossGrad n φ x j = deriv (fun t : ℝ ↦ φ (x + t • tangentCrossDir n j)) 0 := by
  rfl

/-- For any ambient-differentiable scalar field `φ` at `x`, `tangentialCrossGrad` coincides with
the classical cross-gradient $n \times \nabla \varphi(x)$. -/
theorem tangentialCrossGrad_eq_crossVec3C_classicalGradScalar3C {φ : Euclid3 → ℂ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (n : Euclid3) :
    tangentialCrossGrad n φ x = crossVec3C (realToVec3C n) (classicalGradScalar3C φ x) := by
  ext j
  rw [tangentialCrossGrad_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • tangentCrossDir n j) (tangentCrossDir n j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (tangentCrossDir n j)).const_add x
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • tangentCrossDir n j) := by
    simpa using hφ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • tangentCrossDir n j))
      (fderiv ℝ φ x (tangentCrossDir n j)) 0 :=
    hφ0.comp_hasDerivAt 0 hline
  rw [hcomp.deriv, fderiv_eq_dot_classicalGradScalar3C, dotVec3C_def, Fin.sum_univ_three]
  fin_cases j <;>
    simp [tangentCrossDir, cross_apply, EuclideanSpace.single] <;> ring

/-- Additivity of `tangentialCrossGrad` on fields differentiable along every tangential line
through `x`. -/
theorem tangentialCrossGrad_add (n : Euclid3) {φ ψ : Euclid3 → ℂ} {x : Euclid3}
    (hφ : ∀ j : Fin 3, DifferentiableAt ℝ (fun t : ℝ ↦ φ (x + t • tangentCrossDir n j)) 0)
    (hψ : ∀ j : Fin 3, DifferentiableAt ℝ (fun t : ℝ ↦ ψ (x + t • tangentCrossDir n j)) 0) :
    tangentialCrossGrad n (fun z ↦ φ z + ψ z) x =
      tangentialCrossGrad n φ x + tangentialCrossGrad n ψ x := by
  ext j
  simp only [tangentialCrossGrad_apply, PiLp.add_apply]
  exact ((hφ j).hasDerivAt.add (hψ j).hasDerivAt).deriv

/-- Congruence of `tangentialCrossGrad` under germ equality along every tangential line through
`x`. -/
theorem tangentialCrossGrad_congr (n : Euclid3) {φ ψ : Euclid3 → ℂ} {x : Euclid3}
    (h : ∀ j : Fin 3, (fun t : ℝ ↦ φ (x + t • tangentCrossDir n j)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ ψ (x + t • tangentCrossDir n j))) :
    tangentialCrossGrad n φ x = tangentialCrossGrad n ψ x := by
  ext j
  simp only [tangentialCrossGrad_apply]
  exact (h j).deriv_eq

end TangentialCrossGradient

section SingleLayerOperators

/-- Vector-potential part of $T^{(\kappa)}$:
$-i\kappa\, n(x) \times \int G^{(\kappa)}(x, y)\, j(y)\,d\sigma(y)$. -/
noncomputable def singleLayerVecPot (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  (-Complex.I * κ) • crossVec3C (realToVec3C (n x)) (∫ y, helmholtzGreen κ x y • j y ∂σ)

/-- Definitional expansion of `singleLayerVecPot`. -/
lemma singleLayerVecPot_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    singleLayerVecPot σ n κ j x =
      (-Complex.I * κ) • crossVec3C (realToVec3C (n x))
        (∫ y, helmholtzGreen κ x y • j y ∂σ) := by rfl

/-- Scalar-potential part of $T^{(\kappa)}$:
$\frac{1}{i\kappa} n(x) \times \nabla_x
\int G^{(\kappa)}(x, y)\, \mathrm{div}_\Gamma j(y)\,d\sigma(y)$,
formulated intrinsically via `tangentialCrossGrad`. -/
noncomputable def singleLayerScalarPot (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (divJ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  (1 / (Complex.I * κ)) •
    tangentialCrossGrad (n x) (fun z ↦ ∫ y, helmholtzGreen κ z y * divJ y ∂σ) x

/-- Definitional expansion of `singleLayerScalarPot`. -/
lemma singleLayerScalarPot_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (divJ : Euclid3 → ℂ) (x : Euclid3) :
    singleLayerScalarPot σ n κ divJ x =
      (1 / (Complex.I * κ)) •
        tangentialCrossGrad (n x) (fun z ↦ ∫ y, helmholtzGreen κ z y * divJ y ∂σ) x := by rfl

/-- On an ambient-differentiable scalar potential, `singleLayerScalarPot` agrees with the classical
ambient cross-gradient formula. -/
theorem singleLayerScalarPot_eq_cross_classicalGrad (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (divJ : Euclid3 → ℂ) {x : Euclid3}
    (hφ : DifferentiableAt ℝ (fun z ↦ ∫ y, helmholtzGreen κ z y * divJ y ∂σ) x) :
    singleLayerScalarPot σ n κ divJ x =
      (1 / (Complex.I * κ)) •
        crossVec3C (realToVec3C (n x))
          (classicalGradScalar3C (fun z ↦ ∫ y, helmholtzGreen κ z y * divJ y ∂σ) x) := by
  rw [singleLayerScalarPot_def, tangentialCrossGrad_eq_crossVec3C_classicalGradScalar3C hφ]

/-- Complete continuous single-layer operator $T^{(\kappa)}$. -/
noncomputable def singleLayerOp (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (divJ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  singleLayerVecPot σ n κ j x + singleLayerScalarPot σ n κ divJ x

/-- Definitional expansion of `singleLayerOp`. -/
lemma singleLayerOp_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (divJ : Euclid3 → ℂ) (x : Euclid3) :
    singleLayerOp σ n κ j divJ x =
      singleLayerVecPot σ n κ j x + singleLayerScalarPot σ n κ divJ x := by rfl

/-- Static-extracted scalar-potential part of $T_{\mathrm{ext}}^{(\kappa)}$. -/
noncomputable def singleLayerScalarPotExt (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (divJ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  (1 / (Complex.I * κ)) •
    crossVec3C (realToVec3C (n x)) (∫ y, divJ y • extractedGreenGrad κ x y ∂σ)

/-- Definitional expansion of `singleLayerScalarPotExt`. -/
lemma singleLayerScalarPotExt_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (divJ : Euclid3 → ℂ) (x : Euclid3) :
    singleLayerScalarPotExt σ n κ divJ x =
      (1 / (Complex.I * κ)) •
        crossVec3C (realToVec3C (n x)) (∫ y, divJ y • extractedGreenGrad κ x y ∂σ) := by rfl

/-- Static-extracted single-layer operator $T_{\mathrm{ext}}^{(\kappa)}$. -/
noncomputable def singleLayerOpExt (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (divJ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  singleLayerVecPot σ n κ j x + singleLayerScalarPotExt σ n κ divJ x

/-- Definitional expansion of `singleLayerOpExt`. -/
lemma singleLayerOpExt_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (divJ : Euclid3 → ℂ) (x : Euclid3) :
    singleLayerOpExt σ n κ j divJ x =
      singleLayerVecPot σ n κ j x + singleLayerScalarPotExt σ n κ divJ x := by rfl

private lemma norm_helmholtzGreen_eq_static {κ : ℝ} {x y : Euclid3} :
    ‖helmholtzGreen (κ : ℂ) x y‖ = ‖staticGreen x y‖ := by
  rw [helmholtzGreen_def, staticGreen_def, norm_div, norm_div, norm_one,
    show -Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ) = ((-(κ * ‖x - y‖) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_extractedGreen_le_all (κ : ℝ) (x y : Euclid3) :
    ‖extractedGreen (κ : ℂ) x y‖ ≤ |κ| / (4 * Real.pi) := by
  by_cases hxy : x = y
  · subst hxy; rw [extractedGreen_self, norm_zero]; positivity
  · have hR : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    rw [extractedGreen_def, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      abs_of_pos hR]
    have hexp : ‖Complex.exp (-Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) - 1‖ ≤ |κ| * ‖x - y‖ := by
      have harg : Complex.exp (-Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) =
          Complex.exp (Complex.I * ((-(κ * ‖x - y‖) : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [harg]
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hR] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(κ * ‖x - y‖))
    calc ‖Complex.exp (-Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) - 1‖ / (4 * Real.pi * ‖x - y‖)
        ≤ (|κ| * ‖x - y‖) / (4 * Real.pi * ‖x - y‖) := by gcongr
      _ = |κ| / (4 * Real.pi) := by field_simp [hR.ne', Real.pi_ne_zero]

private lemma norm_extractedGreen_sub_le (κ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖(Complex.exp (-Complex.I * (κ : ℂ) * (r₁ : ℂ)) - 1) / (4 * (Real.pi : ℂ) * (r₁ : ℂ)) -
      (Complex.exp (-Complex.I * (κ : ℂ) * (r₂ : ℂ)) - 1) / (4 * (Real.pi : ℂ) * (r₂ : ℂ))‖ ≤
      (κ ^ 2 / (8 * Real.pi)) * |r₁ - r₂| := by
  let φ : ℝ → ℂ := fun t ↦
    (Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) - 1) / (4 * (Real.pi : ℂ) * (t : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ (-extractedGradFactor ((κ : ℂ) * (t : ℂ)) /
        (4 * (Real.pi : ℂ) * (t : ℂ) ^ 2)) t := by
    intro t (ht : 0 < t)
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hcast : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (κ : ℂ) * (s : ℂ))
        (-Complex.I * (κ : ℂ)) t := by simpa using hcast.const_mul (-Complex.I * (κ : ℂ))
    have hden : HasDerivAt (fun s : ℝ ↦ 4 * (Real.pi : ℂ) * (s : ℂ))
        (4 * (Real.pi : ℂ)) t := by simpa using hcast.const_mul (4 * (Real.pi : ℂ))
    have hden_ne : 4 * (Real.pi : ℂ) * (t : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) htC
    convert (harg.cexp.sub_const 1).div hden hden_ne using 1
    rw [extractedGradFactor_def]; field_simp [hpi, htC]; ring
  have hmvt := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t (ht : 0 < t) ↦ by
      rw [(hderiv t ht).deriv, norm_div, norm_neg, norm_mul, norm_mul, norm_pow,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos ht, ← Complex.ofReal_mul]
      calc ‖extractedGradFactor ((κ * t : ℝ) : ℂ)‖ / (4 * Real.pi * t ^ 2)
          ≤ ((κ * t) ^ 2 / 2) / (4 * Real.pi * t ^ 2) := by
            gcongr; exact norm_extractedGradFactor_le (κ * t)
        _ = κ ^ 2 / (8 * Real.pi) := by field_simp [ht.ne', Real.pi_ne_zero]; ring)
    hr₂ hr₁
  simpa only [φ, Real.norm_eq_abs] using hmvt

private lemma integrable_extractedGreen_mul {σ : Measure Euclid3} (κ : ℝ)
    {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (z : Euclid3) :
    Integrable (fun y ↦ extractedGreen (κ : ℂ) z y * divJ y) σ := by
  refine (hdiv.norm.const_mul (|κ| / (4 * Real.pi))).mono'
    ((measurable_extractedGreen (κ : ℂ) z).aestronglyMeasurable.mul hdiv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]; gcongr; exact norm_extractedGreen_le_all κ z y

private lemma integrable_smul_extractedGreenGrad {σ : Measure Euclid3} (κ : ℝ)
    {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (x : Euclid3) :
    Integrable (fun y ↦ divJ y • extractedGreenGrad (κ : ℂ) x y) σ := by
  refine (hdiv.norm.const_mul (κ ^ 2 / (8 * Real.pi))).mono'
    (hdiv.aestronglyMeasurable.smul
      (measurable_extractedGreenGrad (κ : ℂ) x).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, mul_comm (κ ^ 2 / (8 * Real.pi))]
  gcongr; exact norm_extractedGreenGrad_le_all κ x y

private noncomputable def realToVec3CLM : Euclid3 →L[ℝ] Vec3C :=
  { toLinearMap :=
      { toFun := realToVec3C
        map_add' := fun a b ↦ by ext j; simp
        map_smul' := fun r a ↦ by ext j; simp }
    cont := (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)) }

private lemma realToVec3CLM_apply (a : Euclid3) : realToVec3CLM a = realToVec3C a := rfl

private noncomputable def dotVec3CLM (w : Vec3C) : Vec3C →L[ℂ] ℂ :=
  ∑ j : Fin 3, ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).smulRight (w j))

private lemma dotVec3CLM_apply (w v : Vec3C) : dotVec3CLM w v = dotVec3C v w := by
  simp only [dotVec3CLM, dotVec3C_def, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private lemma differentiableAt_extractedGreen (κ : ℝ) {x y : Euclid3} (hxy : x ≠ y) :
    DifferentiableAt ℝ (fun p ↦ extractedGreen (κ : ℂ) p y) x := by
  have hn : DifferentiableAt ℝ (fun p : Euclid3 ↦ ‖p - y‖) x :=
    (differentiableAt_id.sub_const y).norm ℝ (sub_ne_zero.mpr hxy)
  have hnC : DifferentiableAt ℝ (fun p : Euclid3 ↦ (‖p - y‖ : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hn
  have hden : 4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
  rw [show (fun p : Euclid3 ↦ extractedGreen (κ : ℂ) p y) = fun p : Euclid3 ↦
      (Complex.exp (-Complex.I * (κ : ℂ) * (‖p - y‖ : ℂ)) - 1) *
        (4 * (Real.pi : ℂ) * (‖p - y‖ : ℂ))⁻¹ from funext fun p ↦ by
      rw [extractedGreen_def, div_eq_mul_inv]]
  have hnum : DifferentiableAt ℝ
      (fun p : Euclid3 ↦ Complex.exp (-Complex.I * (κ : ℂ) * (‖p - y‖ : ℂ)) - 1) x :=
    (((differentiableAt_const (-Complex.I * (κ : ℂ))).mul hnC).cexp).sub_const 1
  have hdenD : DifferentiableAt ℝ (fun p : Euclid3 ↦ 4 * (Real.pi : ℂ) * (‖p - y‖ : ℂ)) x :=
    (differentiableAt_const (4 * (Real.pi : ℂ))).mul hnC
  exact hnum.mul (hdenD.inv hden)

private lemma hasFDerivAt_extractedGreen_integral {σ : Measure Euclid3} [NullSingletonClass σ]
    (κ : ℝ) {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (x : Euclid3) :
    HasFDerivAt (fun z ↦ ∫ y, extractedGreen (κ : ℂ) z y * divJ y ∂σ)
      ((dotVec3CLM (∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ) |>.restrictScalars ℝ).comp
        realToVec3CLM) x := by
  let gInt : Vec3C := ∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ
  let L : Euclid3 →L[ℝ] ℂ := (dotVec3CLM gInt).restrictScalars ℝ |>.comp realToVec3CLM
  let φ : Euclid3 → ℂ := fun z ↦ ∫ y, extractedGreen (κ : ℂ) z y * divJ y ∂σ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let F : Euclid3 → Euclid3 → ℂ := fun h y ↦
    (‖h‖⁻¹ : ℝ) • ((extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y -
      dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)) * divJ y)
  have hL : ∀ h : Euclid3, L h =
      ∫ y, dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h) * divJ y ∂σ := by
    intro h
    change dotVec3CLM gInt (realToVec3CLM h) = _
    rw [realToVec3CLM_apply, dotVec3CLM_apply, dotVec3C_comm, ← dotVec3CLM_apply]
    dsimp only [gInt]
    rw [← (dotVec3CLM (realToVec3C h)).integral_comp_comm
      (integrable_smul_extractedGreenGrad κ hdiv x)]
    congr 1; ext y; rw [dotVec3CLM_apply, dotVec3C_smul_left, mul_comm]
  have hL_int : ∀ h : Euclid3,
      Integrable (fun y ↦ dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h) * divJ y)
        σ := fun h ↦ by
    have hdot := ((dotVec3CLM (realToVec3C h)).integrable_comp
      (integrable_smul_extractedGreenGrad κ hdiv x))
    refine hdot.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [dotVec3CLM_apply, dotVec3C_smul_left, dotVec3C_comm, mul_comm]
  have htend : Tendsto (fun h : Euclid3 ↦ ∫ y, ‖F h y‖ ∂σ) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hzero : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂σ := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (κ ^ 2 / (4 * Real.pi)) * ‖divJ y‖) ?_ ?_ (hdiv.norm.const_mul _) ?_
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      have hdotm :
          Measurable (fun y ↦ dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)) := by
        rw [show (fun y ↦ dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)) =
            fun y ↦ dotVec3CLM (realToVec3C h) (extractedGreenGrad (κ : ℂ) x y) from
          funext fun y ↦ (dotVec3CLM_apply _ _).symm]
        exact (dotVec3CLM (realToVec3C h)).continuous.measurable.comp
          (measurable_extractedGreenGrad (κ : ℂ) x)
      have hsub : AEStronglyMeasurable
          (fun y ↦ extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y -
            dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)) σ :=
        (((measurable_extractedGreen (κ : ℂ) (x + h)).sub
          (measurable_extractedGreen (κ : ℂ) x)).sub hdotm).aestronglyMeasurable
      exact ((hsub.mul hdiv.aestronglyMeasurable).const_smul (‖h‖⁻¹ : ℝ)).norm
    · refine (eventually_mem_nhdsWithin (a := (0 : Euclid3)) (s := {0}ᶜ)).mono
        fun h (hh : h ≠ 0) ↦ ?_
      have hne : ∀ᵐ y ∂σ, y ≠ x ∧ y ≠ x + h := by
        have h1 : ∀ᵐ y ∂σ, y ≠ x := by rw [ae_iff]; simp [measure_singleton]
        have h2 : ∀ᵐ y ∂σ, y ≠ x + h := by rw [ae_iff]; simp [measure_singleton]
        exact h1.and h2
      filter_upwards [hne] with y ⟨hyx, hyxh⟩
      have hr1 : 0 < ‖(x + h) - y‖ := norm_sub_pos_iff.mpr hyxh.symm
      have hr2 : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx.symm
      have hdiff1 : ‖extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y‖ ≤
          (κ ^ 2 / (8 * Real.pi)) * ‖h‖ := by
        calc ‖extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y‖
            ≤ (κ ^ 2 / (8 * Real.pi)) * |‖(x + h) - y‖ - ‖x - y‖| := by
              rw [extractedGreen_def _ (x + h) y, extractedGreen_def _ x y]
              exact norm_extractedGreen_sub_le κ hr1 hr2
          _ ≤ (κ ^ 2 / (8 * Real.pi)) * ‖h‖ := by
              gcongr
              simpa [add_sub_right_comm] using abs_norm_sub_norm_le ((x + h) - y) (x - y)
      have hdiff2 : ‖dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)‖ ≤
          (κ ^ 2 / (8 * Real.pi)) * ‖h‖ := by
        calc ‖dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)‖
            ≤ ‖extractedGreenGrad (κ : ℂ) x y‖ * ‖realToVec3C h‖ := norm_dotVec3C_le _ _
          _ ≤ (κ ^ 2 / (8 * Real.pi)) * ‖h‖ := by
              rw [norm_realToVec3C]; gcongr; exact norm_extractedGreenGrad_le_all κ x y
      have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhn.le), norm_mul]
      calc ‖h‖⁻¹ * (‖extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y -
              dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)‖ * ‖divJ y‖)
          ≤ ‖h‖⁻¹ * ((‖extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y‖ +
              ‖dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)‖) * ‖divJ y‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖h‖⁻¹ * (((κ ^ 2 / (8 * Real.pi)) * ‖h‖ + (κ ^ 2 / (8 * Real.pi)) * ‖h‖) *
              ‖divJ y‖) := by gcongr
        _ = (κ ^ 2 / (4 * Real.pi)) * ‖divJ y‖ := by field_simp [hhn.ne']; ring
    · have hne : ∀ᵐ y ∂σ, y ≠ x := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with y hy
      have hd : DifferentiableAt ℝ (fun p ↦ extractedGreen (κ : ℂ) p y) x :=
        differentiableAt_extractedGreen κ hy.symm
      have hfd : HasFDerivAt (fun p ↦ extractedGreen (κ : ℂ) p y)
          (fderiv ℝ (fun p ↦ extractedGreen (κ : ℂ) p y) x) x := hd.hasFDerivAt
      have hadd_t : Tendsto (fun h : Euclid3 ↦ x + h) (𝓝 0) (𝓝 x) :=
        Continuous.tendsto' (continuous_const.add continuous_id) 0 x (add_zero x)
      have ht := (hasFDerivAt_iff_tendsto.mp hfd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) hadd_t)
      have hlim0 : Tendsto (fun h : Euclid3 ↦ ‖h‖⁻¹ *
          ‖extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y -
            dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)‖)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        refine ht.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
        simp only [Function.comp_apply, add_sub_cancel_left]
        rw [fderiv_eq_dot_classicalGradScalar3C h, classicalGradScalar3C_extractedGreen _ hy.symm]
      have hlim1 : Tendsto (fun h : Euclid3 ↦ ‖h‖⁻¹ *
          ‖extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y -
            dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)‖ * ‖divJ y‖)
          (nhdsWithin 0 {0}ᶜ) (nhds (0 * ‖divJ y‖)) := hlim0.mul_const _
      rw [zero_mul] at hlim1
      refine hlim1.congr' ((eventually_mem_nhdsWithin (a := (0 : Euclid3)) (s := {0}ᶜ)).mono
        fun h (_hh : h ≠ 0) ↦ ?_)
      have hhn : 0 ≤ ‖h‖⁻¹ := inv_nonneg.mpr (norm_nonneg h)
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hhn, norm_mul, mul_assoc]
  have hev : ∀ᶠ h : Euclid3 in 𝓝 0, h ≠ 0 → ∫ y, ‖F h y‖ ∂σ ≤ ε := by
    have hlt := htend.eventually (ge_mem_nhds hε)
    rwa [eventually_nhdsWithin_iff] at hlt
  filter_upwards [hev] with h hh
  by_cases hh0 : h = 0
  · subst hh0; simp
  · have hint_sub : φ (x + h) - φ x - L h = ∫ y,
        (extractedGreen (κ : ℂ) (x + h) y - extractedGreen (κ : ℂ) x y -
          dotVec3C (extractedGreenGrad (κ : ℂ) x y) (realToVec3C h)) * divJ y ∂σ := by
      dsimp only [φ]
      rw [hL h]
      have hsub1 : (∫ y, extractedGreen (κ : ℂ) (x + h) y * divJ y ∂σ -
          ∫ y, extractedGreen (κ : ℂ) x y * divJ y ∂σ) =
          ∫ y, (extractedGreen (κ : ℂ) (x + h) y * divJ y -
            extractedGreen (κ : ℂ) x y * divJ y) ∂σ :=
        (integral_sub (integrable_extractedGreen_mul κ hdiv (x + h))
          (integrable_extractedGreen_mul κ hdiv x)).symm
      have hint_diff : Integrable
          (fun y ↦ extractedGreen (κ : ℂ) (x + h) y * divJ y -
            extractedGreen (κ : ℂ) x y * divJ y) σ :=
        (integrable_extractedGreen_mul κ hdiv (x + h)).sub
          (integrable_extractedGreen_mul κ hdiv x)
      rw [hsub1, ← integral_sub hint_diff (hL_int h)]
      congr 1; ext y; ring
    have hscaled : (‖h‖⁻¹ : ℝ) • (φ (x + h) - φ x - L h) = ∫ y, F h y ∂σ := by
      rw [hint_sub, ← integral_smul]
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hbd : ‖h‖⁻¹ * ‖φ (x + h) - φ x - L h‖ ≤ ε := by
      calc ‖h‖⁻¹ * ‖φ (x + h) - φ x - L h‖
          = ‖(‖h‖⁻¹ : ℝ) • (φ (x + h) - φ x - L h)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhn.le)]
        _ = ‖∫ y, F h y ∂σ‖ := by rw [hscaled]
        _ ≤ ∫ y, ‖F h y‖ ∂σ := norm_integral_le_integral_norm _
        _ ≤ ε := hh hh0
    calc ‖φ (x + h) - φ x - L h‖
        = ‖h‖ * (‖h‖⁻¹ * ‖φ (x + h) - φ x - L h‖) := by field_simp [hhn.ne']
      _ ≤ ‖h‖ * ε := by gcongr
      _ = ε * ‖h‖ := mul_comm _ _

private lemma classicalGradScalar3C_extractedGreen_integral {σ : Measure Euclid3}
    [NullSingletonClass σ] (κ : ℝ) {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (x : Euclid3) :
    classicalGradScalar3C (fun z ↦ ∫ y, extractedGreen (κ : ℂ) z y * divJ y ∂σ) x =
      ∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ := by
  have hfd := hasFDerivAt_extractedGreen_integral κ hdiv x
  ext j
  rw [classicalGradScalar3C_apply, partialDerivComplex_apply, hfd.fderiv]
  change dotVec3CLM (∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ)
      (realToVec3CLM (EuclideanSpace.single j (1 : ℝ))) = _
  rw [realToVec3CLM_apply, dotVec3CLM_apply, dotVec3C_def]
  simp only [realToVec3C_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro m _ hmj
    simp [EuclideanSpace.single, hmj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma inv_mul_one_div_I_div {c ω : ℂ} (hc : c ≠ 0) (hω : ω ≠ 0) :
    c⁻¹ * (1 / (Complex.I * (ω / c))) = 1 / (Complex.I * ω) := by
  field_simp [hc, hω, Complex.I_ne_zero]

/-- Exact hyper-singularity cancellation in the Müller single-layer combination:
since $c_k^{-1} \cdot \frac{1}{i(\omega/c_k)} = \frac{1}{i\omega}$ is independent of $c_k$, the
static tangential scalar-potential cross-gradient cancels identically between interior and exterior
operators under purely tangential integrability and differentiability hypotheses. -/
theorem singleLayerOp_mueller_comb_eq_ext {σ : Measure Euclid3} [NullSingletonClass σ]
    (n : Euclid3 → Euclid3) {c₀ c₁ ω : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hω : ω ≠ 0)
    (j : Euclid3 → Vec3C) {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (x : Euclid3)
    (hstat_int : ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divJ y) σ)
    (hstat_diff : ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divJ y ∂σ) 0) :
    -(c₁⁻¹ : ℂ) • singleLayerOp σ n ((ω / c₁ : ℝ) : ℂ) j divJ x +
        (c₀⁻¹ : ℂ) • singleLayerOp σ n ((ω / c₀ : ℝ) : ℂ) j divJ x =
      -(c₁⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) j divJ x +
        (c₀⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) j divJ x := by
  have hgrad (κ : ℝ) :
      tangentialCrossGrad (n x) (fun z ↦ ∫ y, helmholtzGreen (κ : ℂ) z y * divJ y ∂σ) x =
        tangentialCrossGrad (n x) (fun z ↦ ∫ y, staticGreen z y * divJ y ∂σ) x +
          crossVec3C (realToVec3C (n x)) (∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ) := by
    let φStat : Euclid3 → ℂ := fun z ↦ ∫ y, staticGreen z y * divJ y ∂σ
    let φExt : Euclid3 → ℂ := fun z ↦ ∫ y, extractedGreen (κ : ℂ) z y * divJ y ∂σ
    have hev : ∀ d : Fin 3,
        (fun t : ℝ ↦ ∫ y, helmholtzGreen (κ : ℂ) (x + t • tangentCrossDir (n x) d) y *
            divJ y ∂σ) =ᶠ[𝓝 0]
          fun t : ℝ ↦ φStat (x + t • tangentCrossDir (n x) d) +
            φExt (x + t • tangentCrossDir (n x) d) := by
      intro d
      filter_upwards [hstat_int d] with t ht
      rw [← integral_add ht (integrable_extractedGreen_mul κ hdiv _)]
      congr 1; ext y; rw [← add_mul, ← helmholtzGreen_sub_staticGreen, add_sub_cancel]
    have hfdExt := hasFDerivAt_extractedGreen_integral κ hdiv x
    have hExt_diff : ∀ d : Fin 3,
        DifferentiableAt ℝ (fun t : ℝ ↦ φExt (x + t • tangentCrossDir (n x) d)) 0 := by
      intro d
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • tangentCrossDir (n x) d)
          (tangentCrossDir (n x) d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (tangentCrossDir (n x) d)).const_add x
      have hExt0 : HasFDerivAt φExt (fderiv ℝ φExt x) (x + (0 : ℝ) • tangentCrossDir (n x) d) := by
        simpa using hfdExt.differentiableAt.hasFDerivAt
      exact (hExt0.comp_hasDerivAt 0 hline).differentiableAt
    calc tangentialCrossGrad (n x) (fun z ↦ ∫ y, helmholtzGreen (κ : ℂ) z y * divJ y ∂σ) x
        = tangentialCrossGrad (n x) (fun z ↦ φStat z + φExt z) x :=
            tangentialCrossGrad_congr (n x) hev
      _ = tangentialCrossGrad (n x) φStat x + tangentialCrossGrad (n x) φExt x :=
            tangentialCrossGrad_add (n x) hstat_diff hExt_diff
      _ = tangentialCrossGrad (n x) φStat x +
            crossVec3C (realToVec3C (n x)) (∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ) := by
            rw [tangentialCrossGrad_eq_crossVec3C_classicalGradScalar3C hfdExt.differentiableAt,
              classicalGradScalar3C_extractedGreen_integral (σ := σ) κ hdiv x]
  let gStat : Vec3C :=
    tangentialCrossGrad (n x) (fun z ↦ ∫ y, staticGreen z y * divJ y ∂σ) x
  have hcomb (c : ℝ) (hc : c ≠ 0) :
      (c⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c : ℝ) : ℂ) divJ x =
        (1 / (Complex.I * (ω : ℂ))) • gStat +
          (c⁻¹ : ℂ) • singleLayerScalarPotExt σ n ((ω / c : ℝ) : ℂ) divJ x := by
    rw [singleLayerScalarPot_def, singleLayerScalarPotExt_def, hgrad (ω / c), smul_add, smul_add,
      smul_smul, smul_smul, Complex.ofReal_div,
      inv_mul_one_div_I_div (Complex.ofReal_ne_zero.mpr hc) (Complex.ofReal_ne_zero.mpr hω)]
  have h0 := hcomb c₀ hc₀
  have h1 := hcomb c₁ hc₁
  have hS :
      -(c₁⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c₁ : ℝ) : ℂ) divJ x +
          (c₀⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c₀ : ℝ) : ℂ) divJ x =
        -(c₁⁻¹ : ℂ) • singleLayerScalarPotExt σ n ((ω / c₁ : ℝ) : ℂ) divJ x +
          (c₀⁻¹ : ℂ) • singleLayerScalarPotExt σ n ((ω / c₀ : ℝ) : ℂ) divJ x := by
    rw [neg_smul, neg_smul, h1, h0]
    abel
  rw [singleLayerOp_def, singleLayerOp_def, singleLayerOpExt_def, singleLayerOpExt_def]
  rw [smul_add, smul_add]
  calc
    -(c₁⁻¹ : ℂ) • singleLayerVecPot σ n ((ω / c₁ : ℝ) : ℂ) j x +
        (-(c₁⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c₁ : ℝ) : ℂ) divJ x) +
        ((c₀⁻¹ : ℂ) • singleLayerVecPot σ n ((ω / c₀ : ℝ) : ℂ) j x +
          (c₀⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c₀ : ℝ) : ℂ) divJ x)
        = (-(c₁⁻¹ : ℂ) • singleLayerVecPot σ n ((ω / c₁ : ℝ) : ℂ) j x +
            (c₀⁻¹ : ℂ) • singleLayerVecPot σ n ((ω / c₀ : ℝ) : ℂ) j x) +
          (-(c₁⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c₁ : ℝ) : ℂ) divJ x +
            (c₀⁻¹ : ℂ) • singleLayerScalarPot σ n ((ω / c₀ : ℝ) : ℂ) divJ x) := by abel
    _ = (-(c₁⁻¹ : ℂ) • singleLayerVecPot σ n ((ω / c₁ : ℝ) : ℂ) j x +
            (c₀⁻¹ : ℂ) • singleLayerVecPot σ n ((ω / c₀ : ℝ) : ℂ) j x) +
          (-(c₁⁻¹ : ℂ) • singleLayerScalarPotExt σ n ((ω / c₁ : ℝ) : ℂ) divJ x +
            (c₀⁻¹ : ℂ) • singleLayerScalarPotExt σ n ((ω / c₀ : ℝ) : ℂ) divJ x) := by rw [hS]
    _ = -(c₁⁻¹ : ℂ) • (singleLayerVecPot σ n ((ω / c₁ : ℝ) : ℂ) j x +
            singleLayerScalarPotExt σ n ((ω / c₁ : ℝ) : ℂ) divJ x) +
          (c₀⁻¹ : ℂ) • (singleLayerVecPot σ n ((ω / c₀ : ℝ) : ℂ) j x +
            singleLayerScalarPotExt σ n ((ω / c₀ : ℝ) : ℂ) divJ x) := by
          rw [smul_add, smul_add]; abel

/-- Uniform $\mathcal{O}(\omega)$ bound on the single-layer vector potential:
$\|T_{\mathrm{vec}}^{(\kappa)} j(x)\|_2 \le
|\kappa| \|n(x)\|_2 \int |G^{(0)}(x,y)| \|j(y)\|_2\,d\sigma$. -/
theorem norm_singleLayerVecPot_le (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℝ)
    {j : Euclid3 → Vec3C} (hj : AEStronglyMeasurable j σ) (x : Euclid3) :
    ‖singleLayerVecPot σ n (κ : ℂ) j x‖ ≤
      |κ| * ‖n x‖ * ∫ y, ‖staticGreen x y • j y‖ ∂σ := by
  have hint_norm : ‖∫ y, helmholtzGreen (κ : ℂ) x y • j y ∂σ‖ ≤
      ∫ y, ‖staticGreen x y • j y‖ ∂σ := by
    by_cases hInt : Integrable (fun y ↦ staticGreen x y • j y) σ
    · calc ‖∫ y, helmholtzGreen (κ : ℂ) x y • j y ∂σ‖
          ≤ ∫ y, ‖helmholtzGreen (κ : ℂ) x y • j y‖ ∂σ := norm_integral_le_integral_norm _
        _ = ∫ y, ‖staticGreen x y • j y‖ ∂σ := by
            congr 1; ext y; rw [norm_smul, norm_smul, norm_helmholtzGreen_eq_static]
    · have hnot : ¬ Integrable (fun y ↦ helmholtzGreen (κ : ℂ) x y • j y) σ := by
        intro hH
        apply hInt
        refine (hH.norm).mono' ((measurable_staticGreen x).aestronglyMeasurable.smul hj)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [norm_smul, norm_smul, norm_helmholtzGreen_eq_static]
      rw [integral_undef hnot, norm_zero]
      exact integral_nonneg fun _ ↦ norm_nonneg _
  rw [singleLayerVecPot_def, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  calc |κ| * ‖crossVec3C (realToVec3C (n x)) (∫ y, helmholtzGreen (κ : ℂ) x y • j y ∂σ)‖
      ≤ |κ| * (‖realToVec3C (n x)‖ * ‖∫ y, helmholtzGreen (κ : ℂ) x y • j y ∂σ‖) := by
        gcongr; exact MeasureTheory.norm_crossVec3C_le _ _
    _ ≤ |κ| * (‖n x‖ * ∫ y, ‖staticGreen x y • j y‖ ∂σ) := by
        rw [norm_realToVec3C]; gcongr
    _ = |κ| * ‖n x‖ * ∫ y, ‖staticGreen x y • j y‖ ∂σ := by ring

/-- Uniform $\mathcal{O}(\omega)$ bound on the static-extracted single-layer scalar potential:
$\|T_{\mathrm{ext}, \mathrm{scal}}^{(\kappa)} \mathrm{div}_\Gamma j(x)\|_2 \le
\|n(x)\|_2 \frac{|\kappa|}{8\pi} \int |\mathrm{div}_\Gamma j|\,d\sigma$. -/
theorem norm_singleLayerScalarPotExt_le (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℝ)
    {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (x : Euclid3) :
    ‖singleLayerScalarPotExt σ n (κ : ℂ) divJ x‖ ≤
      ‖n x‖ * (|κ| / (8 * Real.pi)) * ∫ y, ‖divJ y‖ ∂σ := by
  by_cases hκ : κ = 0
  · subst hκ
    simp only [Complex.ofReal_zero, mul_zero, div_zero, singleLayerScalarPotExt_def, zero_smul,
      norm_zero, abs_zero, zero_div]
    positivity
  · have h1 : ‖∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ‖ ≤
        ∫ y, ‖divJ y • extractedGreenGrad (κ : ℂ) x y‖ ∂σ := norm_integral_le_integral_norm _
    have h2 : ∫ y, ‖divJ y • extractedGreenGrad (κ : ℂ) x y‖ ∂σ ≤
        ∫ y, (κ ^ 2 / (8 * Real.pi)) * ‖divJ y‖ ∂σ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hdiv.norm.const_mul _) (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [norm_smul, mul_comm (κ ^ 2 / (8 * Real.pi))]
      gcongr; exact norm_extractedGreenGrad_le_all κ x y
    rw [singleLayerScalarPotExt_def, norm_smul, norm_div, norm_one, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, one_div]
    calc |κ|⁻¹ * ‖crossVec3C (realToVec3C (n x))
            (∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ)‖
        ≤ |κ|⁻¹ * (‖realToVec3C (n x)‖ * ‖∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ‖) := by
          gcongr; exact MeasureTheory.norm_crossVec3C_le _ _
      _ ≤ |κ|⁻¹ * (‖n x‖ * ((κ ^ 2 / (8 * Real.pi)) * ∫ y, ‖divJ y‖ ∂σ)) := by
          rw [norm_realToVec3C]; gcongr
          calc ‖∫ y, divJ y • extractedGreenGrad (κ : ℂ) x y ∂σ‖
              ≤ ∫ y, (κ ^ 2 / (8 * Real.pi)) * ‖divJ y‖ ∂σ := h1.trans h2
            _ = (κ ^ 2 / (8 * Real.pi)) * ∫ y, ‖divJ y‖ ∂σ := integral_const_mul _ _
      _ = ‖n x‖ * (|κ| / (8 * Real.pi)) * ∫ y, ‖divJ y‖ ∂σ := by
          have hsq : κ ^ 2 = |κ| ^ 2 := (sq_abs κ).symm
          rw [hsq]; field_simp [abs_ne_zero.mpr hκ, Real.pi_ne_zero]

/-- Low-frequency linear scaling $(T_{\mathrm{ext}}^{(\omega / c)} j)(x) = \mathcal{O}(\omega)$
as $\omega \to 0^+$. -/
theorem isBigO_singleLayerOpExt (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c : ℝ}
    (hc : 0 < c) {j : Euclid3 → Vec3C} (hj : AEStronglyMeasurable j σ)
    {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ) (x : Euclid3) :
    (fun ω : ℝ ↦ singleLayerOpExt σ n ((ω / c : ℝ) : ℂ) j divJ x) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω := by
  refine Asymptotics.IsBigO.of_bound
    (‖n x‖ / c * (∫ y, ‖staticGreen x y • j y‖ ∂σ + (∫ y, ‖divJ y‖ ∂σ) / (8 * Real.pi))) ?_
  filter_upwards with ω
  have hv := norm_singleLayerVecPot_le σ n (ω / c) hj x
  have hs := norm_singleLayerScalarPotExt_le σ n (ω / c) hdiv x
  rw [Real.norm_eq_abs, singleLayerOpExt_def]
  calc ‖singleLayerVecPot σ n ((ω / c : ℝ) : ℂ) j x +
          singleLayerScalarPotExt σ n ((ω / c : ℝ) : ℂ) divJ x‖
      ≤ ‖singleLayerVecPot σ n ((ω / c : ℝ) : ℂ) j x‖ +
          ‖singleLayerScalarPotExt σ n ((ω / c : ℝ) : ℂ) divJ x‖ := norm_add_le _ _
    _ ≤ |ω / c| * ‖n x‖ * ∫ y, ‖staticGreen x y • j y‖ ∂σ +
          ‖n x‖ * (|ω / c| / (8 * Real.pi)) * ∫ y, ‖divJ y‖ ∂σ := add_le_add hv hs
    _ = (‖n x‖ / c * (∫ y, ‖staticGreen x y • j y‖ ∂σ + (∫ y, ‖divJ y‖ ∂σ) / (8 * Real.pi))) *
          |ω| := by
        rw [abs_div, abs_of_pos hc]; field_simp [hc.ne', Real.pi_ne_zero]

end SingleLayerOperators

end Papers.arxiv_2608_08314
