module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Complex

/-!
# Right Half-Plane Hardy Space `H_2(ℂ_+)` and Continuous-Time LTI Systems

Formalization of the continuous-time `H_2(ℂ_+)` portion of Section 3.2 of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`):
the Hardy–Hilbert space `HalfPlaneHardy` over `Complex.openRightHalfPlane` via the Paley–Wiener
Laplace isomorphism, its boundary integral inner product, its `RKHS` structure with the Cauchy
kernel `ζ(s, w) = (s + conj w)⁻¹` (`eq:kerh2c`), linear independence and strict positive
definiteness of Cauchy kernel slices, and continuous-time SISO LTI transfer functions `eq:transfun`
along with their Cauchy-kernel pole expansions (`§3.2`).

## Main declarations

- `HalfPlaneHardy`: wrapper around `Lp ℂ 2 (volume.restrict (Set.Ioi 0))` with Laplace transform
  evaluation `HalfPlaneHardy.laplace`, boundary trace `HalfPlaneHardy.boundary`,
  `HalfPlaneHardy.inner_eq_boundaryIntegral`, and `HalfPlaneHardy.ofIsInHalfPlaneHardy`.
- `HalfPlaneHardy.instRKHS`: `RKHS ℂ HalfPlaneHardy ↥Complex.openRightHalfPlane ℂ`.
- `cauchyKer`, `scalarKer_halfPlaneHardy_eq`, `scalarKer_halfPlaneHardy_apply`,
  `cauchyKer_linearIndependent`, `halfPlaneHardy_isStrictlyPosDefKernel`.
- `ltiTransferFn`, `ltiTransferFn_diagonal`, `ltiTransferFn_eq_sum_cauchyKer`,
  `ltiTransferFn_mem_genModelSpace_of_diagonal`.

## Source correspondence

From `sections/preliminaries.tex` (`§3.2`, lines 181–225):
- `eq:ss`, `eq:statROM`, `eq:transfun`: `ltiTransferFn`.
- `H_2(ℂ_+)` inner product and `eq:kerh2c`: `HalfPlaneHardy`,
  `HalfPlaneHardy.inner_eq_boundaryIntegral`, `scalarKer_halfPlaneHardy_apply`.
- Partial-fraction Cauchy expansion: `ltiTransferFn_diagonal`, `ltiTransferFn_eq_sum_cauchyKer`.
-/

@[expose] public section
noncomputable section

open Complex InnerProductSpace MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section HalfPlaneCarrier

/-- Unilateral half-line Lebesgue measure `volume.restrict (Set.Ioi 0)` on `(0, ∞)`. -/
abbrev halfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

/-- Continuous-time Hardy–Hilbert space `H_2(ℂ_+)` realized via the Paley–Wiener Laplace
isometry from `L²(0, ∞)` (`§3.2`). -/
@[ext]
structure HalfPlaneHardy where
  /-- Time-domain `L²(0, ∞)` representative under the unilateral Laplace transform. -/
  timeFun : Lp ℂ 2 halfLineMeasure

namespace HalfPlaneHardy

instance instNormedAddCommGroup : NormedAddCommGroup HalfPlaneHardy where
  add u v := ⟨u.timeFun + v.timeFun⟩
  zero := ⟨0⟩
  neg u := ⟨-u.timeFun⟩
  sub u v := ⟨u.timeFun - v.timeFun⟩
  nsmul k u := ⟨k • u.timeFun⟩
  zsmul k u := ⟨k • u.timeFun⟩
  add_assoc u v w := HalfPlaneHardy.ext (add_assoc u.timeFun v.timeFun w.timeFun)
  zero_add u := HalfPlaneHardy.ext (zero_add u.timeFun)
  add_zero u := HalfPlaneHardy.ext (add_zero u.timeFun)
  nsmul_zero u := HalfPlaneHardy.ext (zero_nsmul u.timeFun)
  nsmul_succ k u := HalfPlaneHardy.ext (succ_nsmul u.timeFun k)
  zsmul_zero' u := HalfPlaneHardy.ext (zero_zsmul u.timeFun)
  zsmul_succ' k u := HalfPlaneHardy.ext (SubNegMonoid.zsmul_succ' k u.timeFun)
  zsmul_neg' k u := HalfPlaneHardy.ext (SubNegMonoid.zsmul_neg' k u.timeFun)
  sub_eq_add_neg u v := HalfPlaneHardy.ext (sub_eq_add_neg u.timeFun v.timeFun)
  neg_add_cancel u := HalfPlaneHardy.ext (neg_add_cancel u.timeFun)
  add_comm u v := HalfPlaneHardy.ext (add_comm u.timeFun v.timeFun)
  norm u := ‖u.timeFun‖
  dist u v := dist u.timeFun v.timeFun
  dist_self u := dist_self u.timeFun
  dist_comm u v := dist_comm u.timeFun v.timeFun
  dist_triangle u v w := dist_triangle u.timeFun v.timeFun w.timeFun
  eq_of_dist_eq_zero {u v} h := HalfPlaneHardy.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.timeFun v.timeFun = ‖-u.timeFun + v.timeFun‖
    rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instSMul : SMul ℂ HalfPlaneHardy where
  smul c u := ⟨c • u.timeFun⟩

instance instNormedSpace : NormedSpace ℂ HalfPlaneHardy where
  one_smul u := HalfPlaneHardy.ext (one_smul ℂ u.timeFun)
  mul_smul a b u := HalfPlaneHardy.ext (mul_smul a b u.timeFun)
  smul_zero a := HalfPlaneHardy.ext (smul_zero a)
  smul_add a u v := HalfPlaneHardy.ext (smul_add a u.timeFun v.timeFun)
  add_smul a b u := HalfPlaneHardy.ext (add_smul a b u.timeFun)
  zero_smul u := HalfPlaneHardy.ext (zero_smul ℂ u.timeFun)
  norm_smul_le a u := norm_smul_le a u.timeFun

instance instInner : Inner ℂ HalfPlaneHardy where
  inner u v := ⟪u.timeFun, v.timeFun⟫_ℂ

instance instInnerProductSpace : InnerProductSpace ℂ HalfPlaneHardy where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.timeFun
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.timeFun v.timeFun
  add_left u v w := InnerProductSpace.add_left u.timeFun v.timeFun w.timeFun
  smul_left u v a := InnerProductSpace.smul_left u.timeFun v.timeFun a

/-- Linear isometric equivalence between `HalfPlaneHardy` and `L²(0, ∞)`. -/
def toLpEquiv : HalfPlaneHardy ≃ₗᵢ[ℂ] Lp ℂ 2 halfLineMeasure where
  toFun u := u.timeFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace HalfPlaneHardy :=
  toLpEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Construct a `HalfPlaneHardy` element from a square-integrable function on `(0, ∞)`. -/
def ofTimeFun (σ : ℝ → ℂ) (hσ : MemLp σ 2 halfLineMeasure) : HalfPlaneHardy :=
  ⟨hσ.toLp σ⟩

/-- Unilateral Laplace transform evaluation of `G : HalfPlaneHardy` on `ℂ_+`. -/
def laplace (G : HalfPlaneHardy) (s : ℂ) : ℂ :=
  Complex.halfPlaneLaplace (G.timeFun : ℝ → ℂ) s

/-- Extended Laplace transform including the `L²` boundary trace on `iℝ`. -/
def boundary (G : HalfPlaneHardy) (s : ℂ) : ℂ :=
  Complex.halfPlaneLaplaceExt (G.timeFun : ℝ → ℂ) s

@[simp]
theorem laplace_zero (s : ℂ) : (0 : HalfPlaneHardy).laplace s = 0 := by
  have h0 : ((0 : HalfPlaneHardy).timeFun : ℝ → ℂ) =ᵐ[halfLineMeasure] (0 : ℝ → ℂ) :=
    Lp.coeFn_zero ℂ 2 halfLineMeasure
  rw [laplace, Complex.halfPlaneLaplace_congr_ae h0, Complex.halfPlaneLaplace_zero]

theorem laplace_add (F G : HalfPlaneHardy) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    (F + G).laplace s = F.laplace s + G.laplace s := by
  have had : ((F + G).timeFun : ℝ → ℂ) =ᵐ[halfLineMeasure]
      (F.timeFun : ℝ → ℂ) + (G.timeFun : ℝ → ℂ) := Lp.coeFn_add F.timeFun G.timeFun
  rw [laplace, Complex.halfPlaneLaplace_congr_ae had,
    Complex.halfPlaneLaplace_add (Lp.memLp F.timeFun) (Lp.memLp G.timeFun) hs]
  rfl

theorem laplace_smul (c : ℂ) (G : HalfPlaneHardy) (s : ℂ) :
    (c • G).laplace s = c * G.laplace s := by
  have hsm : ((c • G).timeFun : ℝ → ℂ) =ᵐ[halfLineMeasure] c • (G.timeFun : ℝ → ℂ) :=
    Lp.coeFn_smul c G.timeFun
  rw [laplace, Complex.halfPlaneLaplace_congr_ae hsm, Complex.halfPlaneLaplace_smul]
  rfl

theorem laplace_neg (G : HalfPlaneHardy) (s : ℂ) :
    (-G).laplace s = -G.laplace s := by
  simpa using laplace_smul (-1 : ℂ) G s

theorem laplace_sub (F G : HalfPlaneHardy) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    (F - G).laplace s = F.laplace s - G.laplace s := by
  rw [sub_eq_add_neg, laplace_add F (-G) hs, laplace_neg, ← sub_eq_add_neg]

theorem laplace_ofTimeFun {σ : ℝ → ℂ} (hσ : MemLp σ 2 halfLineMeasure) :
    (ofTimeFun σ hσ).laplace = Complex.halfPlaneLaplace σ :=
  Complex.halfPlaneLaplace_congr_ae (hσ.coeFn_toLp)

theorem boundary_eq_laplace {G : HalfPlaneHardy} {s : ℂ}
    (hs : s ∈ Complex.openRightHalfPlane) : G.boundary s = G.laplace s :=
  Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hs

/-- Every `G : HalfPlaneHardy` has a complex-differentiable Laplace transform on `ℂ_+`. -/
theorem differentiableOn_laplace (G : HalfPlaneHardy) :
    DifferentiableOn ℂ G.laplace Complex.openRightHalfPlane :=
  Complex.differentiableOn_halfPlaneLaplace (Lp.memLp G.timeFun)

/-- Every `G : HalfPlaneHardy` has an analytic Laplace transform on `ℂ_+`. -/
theorem analyticOnNhd_laplace (G : HalfPlaneHardy) :
    AnalyticOnNhd ℂ G.laplace Complex.openRightHalfPlane :=
  (differentiableOn_laplace G).analyticOnNhd Complex.isOpen_openRightHalfPlane

private lemma norm_sq_eq_integral_timeFun (G : HalfPlaneHardy) :
    ‖G‖ ^ 2 = ∫ t in Set.Ioi (0 : ℝ), ‖(G.timeFun : ℝ → ℂ) t‖ ^ 2 := by
  have h1 : ⟪G.timeFun, G.timeFun⟫_ℂ = (‖G.timeFun‖ ^ 2 : ℂ) := by
    simp
  have h2 : ⟪G.timeFun, G.timeFun⟫_ℂ =
      ∫ t in Set.Ioi (0 : ℝ), ((‖(G.timeFun : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [integral_complex_ofReal] at h2
  have hre := congrArg Complex.re (h1.symm.trans h2)
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- Sharp pointwise evaluation bound on `ℂ_+`: `‖G(s)‖ ≤ (2 Re s)^(-1/2) * ‖G‖`. -/
theorem norm_laplace_le (G : HalfPlaneHardy) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    ‖G.laplace s‖ ≤ (2 * s.re) ^ (-(1 / 2 : ℝ)) * ‖G‖ := by
  have hcs := Complex.norm_halfPlaneLaplace_le (Lp.memLp G.timeFun) hs
  have hnorm : (∫ t in Set.Ioi (0 : ℝ), ‖(G.timeFun : ℝ → ℂ) t‖ ^ 2) ^ (1 / 2 : ℝ) = ‖G‖ := by
    rw [← norm_sq_eq_integral_timeFun G, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg G)]
  rw [hnorm] at hcs
  exact hcs

/-- The boundary extension `G.boundary` lies in `Complex.IsInHalfPlaneHardy`. -/
theorem isInHalfPlaneHardy_boundary (G : HalfPlaneHardy) :
    Complex.IsInHalfPlaneHardy G.boundary :=
  Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp G.timeFun)

/-- Plancherel norm identity on the imaginary axis:
`‖G‖^2 = (2π)⁻¹ ∫_{-∞}^∞ ‖G(iω)‖^2 dω` (`§3.2`). -/
theorem norm_sq_eq_boundaryIntegral (G : HalfPlaneHardy) :
    ‖G‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖G.boundary (Complex.I * (ω : ℂ))‖ ^ 2 := by
  rw [norm_sq_eq_integral_timeFun G,
    ← Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt (Lp.memLp G.timeFun),
    Complex.halfPlaneHardyNormSq_eq_integral]
  rfl

/-- Polarization boundary inner product on the imaginary axis (`§3.2`):
`⟪F, G⟫_ℂ = (2π)⁻¹ ∫_{-∞}^∞ conj (F(iω)) G(iω) dω`. -/
theorem inner_eq_boundaryIntegral (F G : HalfPlaneHardy) :
    ⟪F, G⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω : ℝ, star (F.boundary (Complex.I * (ω : ℂ))) *
          G.boundary (Complex.I * (ω : ℂ)) := by
  have hpol := Complex.integral_halfPlaneLaplaceExt_mul_star_boundary
    (Lp.memLp G.timeFun) (Lp.memLp F.timeFun)
  have hL : ⟪F, G⟫_ℂ = ∫ t in Set.Ioi (0 : ℝ),
      (G.timeFun : ℝ → ℂ) t * star ((F.timeFun : ℝ → ℂ) t) := by
    change ⟪F.timeFun, G.timeFun⟫_ℂ = _
    rw [L2.inner_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [RCLike.inner_apply]
  rw [hL, ← hpol]
  congr 1
  · simp
  · refine integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)

/-- Paley–Wiener converse representation: every `F ∈ H_2(ℂ_+)` comes from a unique
`G : HalfPlaneHardy` matching `F` on `ℂ_+` and boundary a.e. (`§3.2`). -/
theorem existsUnique_ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : Complex.IsInHalfPlaneHardy F) :
    ∃! G : HalfPlaneHardy,
      (∀ s ∈ Complex.openRightHalfPlane, G.laplace s = F s) ∧
      ‖G‖ ^ 2 = Complex.halfPlaneHardyNormSq F ∧
      (∀ᵐ ω : ℝ, G.boundary (Complex.I * (ω : ℂ)) = F (Complex.I * (ω : ℂ))) := by
  obtain ⟨σ, hσ, hrep, hnorm, hbdry, _⟩ := Complex.paleyWiener_converse hF
  refine ⟨ofTimeFun σ hσ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rw [laplace_ofTimeFun hσ, hrep s hs]
  · rw [norm_sq_eq_integral_timeFun]
    exact (integral_congr_ae (hσ.coeFn_toLp.mono fun t ht ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)).trans hnorm.symm
  · let u : ℝ → ℂ := ((ofTimeFun σ hσ).timeFun : ℝ → ℂ)
    have hu_mem : MemLp u 2 halfLineMeasure := Lp.memLp _
    have hu_ae : u =ᵐ[halfLineMeasure] σ := hσ.coeFn_toLp
    have hf : Complex.IsInHalfPlaneHardy (Complex.halfPlaneLaplaceExt u) :=
      Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hu_mem
    have hg : Complex.IsInHalfPlaneHardy (Complex.halfPlaneLaplaceExt σ) :=
      Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ
    let f : ℝ → ℂ := fun ω ↦ Complex.halfPlaneLaplaceExt u (Complex.I * (ω : ℂ))
    let g : ℝ → ℂ := fun ω ↦ Complex.halfPlaneLaplaceExt σ (Complex.I * (ω : ℂ))
    have hfg_cross_int : Integrable (fun ω : ℝ ↦ f ω * star (g ω)) volume := by
      refine (((hf.integrable_sq_boundary.add hg.integrable_sq_boundary).const_mul
        (1 / 2 : ℝ)).mono' (hf.aestronglyMeasurable_boundary.mul
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable
            hg.aestronglyMeasurable_boundary)) ?_)
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only [Pi.add_apply]
      rw [norm_mul, norm_star]
      change ‖f ω‖ * ‖g ω‖ ≤ 1 / 2 * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2)
      nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
    have hfg_diff_int : Integrable (fun ω : ℝ ↦ ‖f ω - g ω‖ ^ 2) volume := by
      refine (((hf.integrable_sq_boundary.const_mul 2).add
        (hg.integrable_sq_boundary.const_mul 2)).mono'
        ((hf.aestronglyMeasurable_boundary.sub hg.aestronglyMeasurable_boundary).norm.pow 2)
        (ae_of_all _ fun ω ↦ ?_))
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖f ω - g ω‖ ^ 2 ≤ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2
      have htri : ‖f ω - g ω‖ ≤ ‖f ω‖ + ‖g ω‖ := norm_sub_le (f ω) (g ω)
      nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω - g ω),
        norm_nonneg (f ω), norm_nonneg (g ω)]
    have hpt : ∀ ω : ℝ, ‖f ω - g ω‖ ^ 2 =
        ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 - 2 * (f ω * star (g ω)).re := fun ω ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      simp [Complex.mul_re]
    have hpol : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (f ω * star (g ω)).re =
        ∫ t in Set.Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
      have h1 := Complex.integral_halfPlaneLaplaceExt_mul_star_boundary hu_mem hσ
      have h1_re : ((((2 * Real.pi : ℝ) : ℂ)⁻¹) * ∫ ω : ℝ, f ω * star (g ω)).re =
          (∫ t in Set.Ioi (0 : ℝ), u t * star (σ t)).re := by
        simpa [f, g, Complex.ofReal_inv] using congrArg Complex.re h1
      have hL : ((((2 * Real.pi : ℝ) : ℂ)⁻¹) * ∫ ω : ℝ, f ω * star (g ω)).re =
          (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (f ω * star (g ω)).re := by
        rw [Complex.mul_re]
        have him : (((2 * Real.pi : ℝ) : ℂ)⁻¹).im = 0 := by
          rw [← Complex.ofReal_inv]
          rfl
        have hre_c : (((2 * Real.pi : ℝ) : ℂ)⁻¹).re = (2 * Real.pi)⁻¹ := by
          rw [← Complex.ofReal_inv]
          rfl
        rw [him, zero_mul, sub_zero, hre_c, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hfg_cross_int]
        rfl
      have hR : (∫ t in Set.Ioi (0 : ℝ), u t * star (σ t)).re =
          ∫ t in Set.Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
        have hint_u : IntegrableOn (fun t : ℝ ↦ u t * star (σ t)) (Set.Ioi 0) :=
          hu_mem.integrable_mul hσ.star
        have hcomm := Complex.reCLM.integral_comp_comm hint_u
        change (∫ t in Set.Ioi (0 : ℝ), u t * star (σ t)).re = _
        rw [← Complex.reCLM_apply, ← hcomm]
        refine integral_congr_ae (hu_ae.mono fun t ht ↦ ?_)
        dsimp only
        rw [Complex.reCLM_apply, ht, Complex.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      exact hL.symm.trans (h1_re.trans hR)
    have hnorm_f : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖f ω‖ ^ 2 =
        ∫ t in Set.Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
      rw [← Complex.halfPlaneHardyNormSq_eq_integral,
        Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt hu_mem]
      exact integral_congr_ae (hu_ae.mono fun t ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)
    have hnorm_g : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖g ω‖ ^ 2 =
        ∫ t in Set.Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
      rw [← Complex.halfPlaneHardyNormSq_eq_integral,
        Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt hσ]
    have hint0 : ∫ ω : ℝ, ‖f ω - g ω‖ ^ 2 = 0 := by
      have hcross_re : Integrable (fun ω : ℝ ↦ 2 * (f ω * star (g ω)).re) volume :=
        (Complex.reCLM.integrable_comp hfg_cross_int).const_mul 2
      have hsum_int : ∫ ω : ℝ, (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) =
          (∫ ω : ℝ, ‖f ω‖ ^ 2) + ∫ ω : ℝ, ‖g ω‖ ^ 2 :=
        integral_add hf.integrable_sq_boundary hg.integrable_sq_boundary
      have hsub_int : ∫ ω : ℝ, ((‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) - 2 * (f ω * star (g ω)).re) =
          (∫ ω : ℝ, (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2)) - ∫ ω : ℝ, 2 * (f ω * star (g ω)).re :=
        integral_sub (hf.integrable_sq_boundary.add hg.integrable_sq_boundary) hcross_re
      have hconst_int : ∫ ω : ℝ, 2 * (f ω * star (g ω)).re =
          2 * ∫ ω : ℝ, (f ω * star (g ω)).re :=
        integral_const_mul 2 _
      have hscale : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖f ω - g ω‖ ^ 2 = 0 := by
        calc (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖f ω - g ω‖ ^ 2
            = (2 * Real.pi)⁻¹ * ∫ ω : ℝ,
                ((‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) - 2 * (f ω * star (g ω)).re) := by
              congr 1
              exact integral_congr_ae (ae_of_all _ hpt)
          _ = (2 * Real.pi)⁻¹ * ((∫ ω : ℝ, ‖f ω‖ ^ 2) + (∫ ω : ℝ, ‖g ω‖ ^ 2) -
                2 * ∫ ω : ℝ, (f ω * star (g ω)).re) := by
              rw [hsub_int, hsum_int, hconst_int]
          _ = (2 * Real.pi)⁻¹ * (∫ ω : ℝ, ‖f ω‖ ^ 2) +
                (2 * Real.pi)⁻¹ * (∫ ω : ℝ, ‖g ω‖ ^ 2) -
                2 * ((2 * Real.pi)⁻¹ * (∫ ω : ℝ, (f ω * star (g ω)).re)) := by ring
          _ = 0 := by rw [hnorm_f, hnorm_g, hpol]; ring
      exact (mul_eq_zero.mp hscale).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    have hfg_ae : ∀ᵐ ω : ℝ, f ω = g ω := by
      have hz := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hfg_diff_int).mp hint0
      filter_upwards [hz] with ω hω
      rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hω
      exact hω
    filter_upwards [hfg_ae, hbdry] with ω hω₁ hω₂
    exact hω₁.trans hω₂.symm
  · rintro G' ⟨hG', _, _⟩
    ext1
    have hae : (G'.timeFun : ℝ → ℂ) =ᵐ[halfLineMeasure]
        ((ofTimeFun σ hσ).timeFun : ℝ → ℂ) := by
      refine Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq (Lp.memLp G'.timeFun)
        (Lp.memLp (ofTimeFun σ hσ).timeFun) fun s hs ↦ ?_
      change G'.laplace s = (ofTimeFun σ hσ).laplace s
      rw [hG' s hs, laplace_ofTimeFun hσ, hrep s hs]
    exact Lp.ext hae

instance instRKHS : RKHS ℂ HalfPlaneHardy ↥Complex.openRightHalfPlane ℂ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun G s ↦ G.laplace s.1
          map_add' := fun F G ↦ by
            ext s
            exact laplace_add F G s.2
          map_smul' := fun c G ↦ by
            ext s
            exact laplace_smul c G s.1 }
      cont := by
        refine continuous_pi fun s ↦ ?_
        let evalS : HalfPlaneHardy →L[ℂ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun G ↦ G.laplace s.1
              map_add' := fun F G ↦ laplace_add F G s.2
              map_smul' := fun c G ↦ laplace_smul c G s.1 }
            ((2 * s.1.re) ^ (-(1 / 2 : ℝ))) fun G ↦ norm_laplace_le G s.2
        exact evalS.continuous }
  coeCLM_injective := by
    intro F G hFG
    ext1
    refine Lp.ext (Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq
      (Lp.memLp F.timeFun) (Lp.memLp G.timeFun) fun s hs ↦ ?_)
    exact congrFun hFG ⟨s, hs⟩

@[simp]
theorem coe_apply (G : HalfPlaneHardy) (s : ↥Complex.openRightHalfPlane) :
    (G : ↥Complex.openRightHalfPlane → ℂ) s = G.laplace s.1 := rfl

end HalfPlaneHardy

section CauchyKernel

/-- Time-domain kernel function `t ↦ exp (-conj w * t)` for `w ∈ ℂ_+`. -/
def cauchyTimeFun (w : ↥Complex.openRightHalfPlane) (t : ℝ) : ℂ :=
  Complex.exp (-star (w : ℂ) * (t : ℂ))

/-- `cauchyTimeFun w` belongs to `L²(0, ∞)` for every `w ∈ ℂ_+`. -/
theorem memLp_cauchyTimeFun (w : ↥Complex.openRightHalfPlane) :
    MemLp (cauchyTimeFun w) 2 halfLineMeasure := by
  have hw0 : 0 < w.1.re := Complex.mem_openRightHalfPlane_iff.mp w.2
  have hcont : Continuous (cauchyTimeFun w) := by
    change Continuous fun t : ℝ ↦ Complex.exp (-star (w : ℂ) * (t : ℂ))
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hsq : (fun t : ℝ ↦ ‖cauchyTimeFun w t‖ ^ 2) =
      fun t : ℝ ↦ Real.exp ((-2 * w.1.re) * t) := by
    ext t
    rw [cauchyTimeFun, Complex.norm_exp, ← Real.exp_nat_mul]
    simp only [neg_mul, Complex.mul_re, Complex.neg_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re, Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero, Nat.cast_ofNat]
    ring_nf
  rw [hsq]
  exact integrableOn_exp_mul_Ioi (a := -2 * w.1.re) (by linarith) 0

/-- Cauchy kernel time-domain slice `t ↦ exp (-conj w * t)` in `HalfPlaneHardy` (`eq:kerh2c`). -/
def cauchyKer (w : ↥Complex.openRightHalfPlane) : HalfPlaneHardy :=
  HalfPlaneHardy.ofTimeFun (cauchyTimeFun w) (memLp_cauchyTimeFun w)

theorem inner_cauchyKer (w : ↥Complex.openRightHalfPlane) (G : HalfPlaneHardy) :
    ⟪cauchyKer w, G⟫_ℂ = G.laplace w.1 := by
  change ⟪(memLp_cauchyTimeFun w).toLp (cauchyTimeFun w), G.timeFun⟫_ℂ =
    Complex.halfPlaneLaplace (G.timeFun : ℝ → ℂ) w.1
  rw [L2.inner_def, Complex.halfPlaneLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cauchyTimeFun w).coeFn_toLp] with t ht
  rw [ht, cauchyTimeFun, RCLike.inner_apply, Complex.star_def, ← Complex.exp_conj]
  simp [mul_comm]

theorem scalarKer_halfPlaneHardy_eq (w : ↥Complex.openRightHalfPlane) :
    RKHS.scalarKer HalfPlaneHardy w = cauchyKer w := by
  refine ext_inner_right ℂ fun G ↦ ?_
  rw [RKHS.inner_scalarKer_left, HalfPlaneHardy.coe_apply, inner_cauchyKer]

theorem laplace_cauchyKer (w : ↥Complex.openRightHalfPlane) {s : ℂ}
    (hs : s ∈ Complex.openRightHalfPlane) :
    (cauchyKer w).laplace s = (s + star w.1)⁻¹ := by
  rw [cauchyKer, HalfPlaneHardy.laplace_ofTimeFun (memLp_cauchyTimeFun w),
    Complex.halfPlaneLaplace_def]
  have heq : (fun t : ℝ ↦ cauchyTimeFun w t * Complex.exp (-s * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(s + star w.1) * (t : ℂ)) := by
    ext t
    rw [cauchyTimeFun, ← Complex.exp_add]
    congr 1
    ring
  have hre : (-(s + star w.1)).re < 0 := by
    have hs0 : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
    have hw0 : 0 < w.1.re := Complex.mem_openRightHalfPlane_iff.mp w.2
    simp only [Complex.neg_re, Complex.add_re, Complex.star_def, Complex.conj_re]
    linarith
  have hne : s + star w.1 ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
    linarith [Complex.mem_openRightHalfPlane_iff.mp hs,
      Complex.mem_openRightHalfPlane_iff.mp w.2]
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun heq t,
    integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg, one_div]

/-- Explicit Cauchy reproducing kernel formula `ζ(s, w) = (s + conj w)⁻¹` (`eq:kerh2c`). -/
theorem scalarKer_halfPlaneHardy_apply (w s : ↥Complex.openRightHalfPlane) :
    RKHS.scalarKer HalfPlaneHardy w s = (s.1 + star w.1)⁻¹ := by
  rw [scalarKer_halfPlaneHardy_eq, HalfPlaneHardy.coe_apply]
  exact laplace_cauchyKer w s.2

private lemma laplace_finsetSum {n : ℕ} (S : Finset (Fin n)) (f : Fin n → HalfPlaneHardy)
    {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    (∑ j ∈ S, f j).laplace s = ∑ j ∈ S, (f j).laplace s := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HalfPlaneHardy.laplace_add _ _ hs, ih]

/-- Pairwise distinct centers in `ℂ_+` yield linearly independent Cauchy kernel slices. -/
theorem cauchyKer_linearIndependent {n : ℕ} {w : Fin n → ↥Complex.openRightHalfPlane}
    (hw : Function.Injective w) :
    LinearIndependent ℂ (fun j : Fin n ↦ cauchyKer (w j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  have hsum : ∀ s ∈ Complex.openRightHalfPlane,
      ∑ j : Fin n, c j * (s + star (w j).1)⁻¹ = 0 := fun s hs ↦ by
    have h0 := congrArg (fun f : HalfPlaneHardy ↦ f.laplace s) hc
    rw [HalfPlaneHardy.laplace_zero, laplace_finsetSum Finset.univ _ hs] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
    rw [HalfPlaneHardy.laplace_smul, laplace_cauchyKer (w j) hs]
  let Q : Fin n → Polynomial ℂ := fun j ↦
    ∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (star (w i).1))
  let P : Polynomial ℂ := ∑ j : Fin n, Polynomial.C (c j) * Q j
  have hP_eval : ∀ s ∈ Complex.openRightHalfPlane, P.eval s = 0 := fun s hs ↦ by
    have hne : ∀ i : Fin n, s + star (w i).1 ≠ 0 := fun i h0 ↦ by
      have hr := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
      linarith [Complex.mem_openRightHalfPlane_iff.mp hs,
        Complex.mem_openRightHalfPlane_iff.mp (w i).2]
    have hmul : (∏ i : Fin n, (s + star (w i).1)) *
        ∑ j : Fin n, c j * (s + star (w j).1)⁻¹ = P.eval s := by
      rw [Finset.mul_sum]
      have hPs : P.eval s = ∑ j : Fin n, (Polynomial.C (c j) * Q j).eval s :=
        map_sum (Polynomial.evalRingHom s) (fun j ↦ Polynomial.C (c j) * Q j) Finset.univ
      rw [hPs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ s + star (w i).1) (Finset.mem_univ j)]
      calc ((s + star (w j).1) * ∏ i ∈ Finset.univ.erase j, (s + star (w i).1)) *
            (c j * (s + star (w j).1)⁻¹)
          = (c j * ∏ i ∈ Finset.univ.erase j, (s + star (w i).1)) *
              ((s + star (w j).1) * (s + star (w j).1)⁻¹) := by ring
        _ = c j * ∏ i ∈ Finset.univ.erase j, (s + star (w i).1) := by
              rw [mul_inv_cancel₀ (hne j), mul_one]
    rw [← hmul, hsum s hs, mul_zero]
  have hP_zero : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : (Set.range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))) ⊆ {s : ℂ | P.IsRoot s} := by
      rintro _ ⟨k, rfl⟩
      exact hP_eval ((k + 1 : ℕ) : ℂ) (by
        rw [Complex.mem_openRightHalfPlane_iff]
        norm_cast
        exact Nat.succ_pos k)
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b h ↦ ?_)
    exact_mod_cast Nat.succ_injective (by simpa using h)
  have hev := congrArg (Polynomial.eval (-star (w j₀).1)) hP_zero
  have hPw : P.eval (-star (w j₀).1) =
      ∑ j : Fin n, (Polynomial.C (c j) * Q j).eval (-star (w j₀).1) :=
    map_sum (Polynomial.evalRingHom (-star (w j₀).1))
      (fun j ↦ Polynomial.C (c j) * Q j) Finset.univ
  rw [Polynomial.eval_zero, hPw] at hev
  have hsingle : ∑ j : Fin n, (Polynomial.C (c j) * Q j).eval (-star (w j₀).1) =
      c j₀ * ∏ i ∈ Finset.univ.erase j₀, (-star (w j₀).1 + star (w i).1) := by
    rw [Finset.sum_eq_single j₀]
    · simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
    · intro j _ hj0
      have hj0_mem : j₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
      rw [Finset.prod_eq_zero hj0_mem (by ring), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  rw [hsingle, mul_eq_zero] at hev
  refine hev.resolve_right (Finset.prod_ne_zero_iff.mpr fun i hi h0 ↦ ?_)
  have hin : i ≠ j₀ := (Finset.mem_erase.mp hi).1
  have hst : star (w i).1 = star (w j₀).1 := eq_of_sub_eq_zero (by linear_combination h0)
  have hw_eq : w i = w j₀ := Subtype.ext (star_injective hst)
  exact hin (hw hw_eq)

/-- The Cauchy kernel `ζ(s, w) = (s + conj w)⁻¹` is strictly positive definite on `ℂ_+`. -/
theorem halfPlaneHardy_isStrictlyPosDefKernel :
    IsStrictlyPosDefKernel (fun s w : ↥Complex.openRightHalfPlane ↦
      RKHS.scalarKer HalfPlaneHardy w s) := by
  intro n x hx c hc
  have hli := cauchyKer_linearIndependent hx
  let v : HalfPlaneHardy := ∑ j : Fin n, c j • cauchyKer (x j)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hz := Fintype.linearIndependent_iff.mp hli c hv0
    exact hc (funext hz)
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hnorm_eq : (‖v‖ ^ 2 : ℝ) =
      (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j *
        RKHS.scalarKer HalfPlaneHardy (x j) (x i)).re := by
    have hre : (‖v‖ ^ 2 : ℝ) = (⟪v, v⟫_ℂ).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v
    have hinn : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j *
        RKHS.scalarKer HalfPlaneHardy (x j) (x i) := by
      dsimp only [v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, ← scalarKer_halfPlaneHardy_eq (x i),
        RKHS.inner_scalarKer_left, ← scalarKer_halfPlaneHardy_eq (x j)]
      ring
    rw [hre, hinn]
  exact hnorm_eq ▸ hpos

end CauchyKernel

section ContinuousLTI

/-- Continuous-time SISO LTI transfer function `G(s) = cᵀ (s I - A)⁻¹ b` (`eq:transfun`). -/
def ltiTransferFn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ) (s : ℂ) : ℂ :=
  dotProduct c ((s • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b)

theorem ltiTransferFn_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ) (s : ℂ) :
    ltiTransferFn A b c s = dotProduct c ((s • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b) :=
  rfl

/-- Partial-fraction expansion of the transfer function for diagonalizable `A = P diag(μ) P⁻¹`
away from its eigenvalues `μ` (`§3.2`). -/
theorem ltiTransferFn_diagonal {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det)
    {μ : Fin n → ℂ} (hA : A = P * Matrix.diagonal μ * P⁻¹) (b c : Fin n → ℂ)
    {s : ℂ} (hs : ∀ k : Fin n, s ≠ μ k) :
    ltiTransferFn A b c s =
      ∑ k : Fin n, ((Pᵀ *ᵥ c) k * (P⁻¹ *ᵥ b) k) * (s - μ k)⁻¹ := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ s - μ k)
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ (s - μ k)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (hs i))
    · rfl
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hmul_P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hfac : s • (1 : Matrix (Fin n) (Fin n) ℂ) - A = P * D * P⁻¹ := by
    rw [hA]
    have h1 : s • (1 : Matrix (Fin n) (Fin n) ℂ) = P * Matrix.diagonal (fun _ ↦ s) * P⁻¹ := by
      have hs1 : s • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ ↦ s) := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      calc s • (1 : Matrix (Fin n) (Fin n) ℂ)
          = s • (P * 1 * P⁻¹) := by rw [Matrix.mul_one, hP_mul]
        _ = (s • (P * 1)) * P⁻¹ := (Matrix.smul_mul s (P * 1) P⁻¹).symm
        _ = (P * (s • 1)) * P⁻¹ := by rw [← Matrix.mul_smul]
        _ = P * Matrix.diagonal (fun _ ↦ s) * P⁻¹ := by rw [hs1]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, D]
    split_ifs <;> ring
  have hrinv : (P * D * P⁻¹) * (P * Dinv * P⁻¹) = 1 := by
    calc (P * D * P⁻¹) * (P * Dinv * P⁻¹)
        = P * (D * (P⁻¹ * P) * Dinv) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (D * 1 * Dinv) * P⁻¹ := by rw [hmul_P]
      _ = P * (D * Dinv) * P⁻¹ := by rw [Matrix.mul_one]
      _ = P * 1 * P⁻¹ := by rw [hDDinv]
      _ = 1 := by rw [Matrix.mul_one, hP_mul]
  have hinv : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ = P * Dinv * P⁻¹ := by
    rw [hfac]
    exact Matrix.inv_eq_right_inv hrinv
  rw [ltiTransferFn_def, hinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (c ᵥ* P) k = (Pᵀ *ᵥ c) k := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec, Matrix.mulVec_diagonal]
  ring

/-- Cauchy-kernel realization in `HalfPlaneHardy` for a diagonalizable Hurwitz LTI system with
eigenvalues `μ k ∈ openLeftHalfPlane`, using mirror poles `λ_k = -conj μ_k ∈ ℂ_+` (`§3.2`, note
`λ_k = -μ_k` when `μ_k` is real). -/
theorem ltiTransferFn_eq_sum_cauchyKer {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) {μ : Fin n → ℂ} (hA : A = P * Matrix.diagonal μ * P⁻¹)
    (hμ : ∀ k : Fin n, μ k ∈ Complex.openLeftHalfPlane) (b c : Fin n → ℂ) :
    let lam : Fin n → ↥Complex.openRightHalfPlane :=
      fun k ↦ ⟨-star (μ k), Complex.neg_star_mem_openRightHalfPlane_iff.mpr (hμ k)⟩
    let γ : Fin n → ℂ := fun k ↦ (Pᵀ *ᵥ c) k * (P⁻¹ *ᵥ b) k
    ∀ s ∈ Complex.openRightHalfPlane,
      ltiTransferFn A b c s = (∑ k : Fin n, γ k • cauchyKer (lam k)).laplace s := by
  intro lam γ s hs
  have hne : ∀ k : Fin n, s ≠ μ k := fun k h0 ↦ by
    have hs0 : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
    have hμ0 : (μ k).re < 0 := Complex.mem_openLeftHalfPlane_iff.mp (hμ k)
    rw [h0] at hs0
    linarith
  rw [ltiTransferFn_diagonal hP hA b c hne, laplace_finsetSum Finset.univ _ hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [HalfPlaneHardy.laplace_smul, laplace_cauchyKer (lam k) hs]
  have hden : s + star (lam k).1 = s - μ k := by
    simp only [lam, star_neg, star_star]
    ring
  rw [hden]

/-- When the eigenvalues `μ` are pairwise distinct and Hurwitz, the Cauchy-kernel model
`∑ γ_k ζ_{-conj μ_k}` lies in `genModelSpace HalfPlaneHardy openRightHalfPlane n` (`§3.2`). -/
theorem sum_cauchyKer_mem_genModelSpace {n : ℕ} {μ : Fin n → ℂ} (hμ_inj : Function.Injective μ)
    (hμ : ∀ k : Fin n, μ k ∈ Complex.openLeftHalfPlane) (γ : Fin n → ℂ) :
    (∑ k : Fin n, γ k • cauchyKer ⟨-star (μ k),
      Complex.neg_star_mem_openRightHalfPlane_iff.mpr (hμ k)⟩) ∈
        genModelSpace HalfPlaneHardy Complex.openRightHalfPlane n := by
  let lam : Fin n → ↥Complex.openRightHalfPlane :=
    fun k ↦ ⟨-star (μ k), Complex.neg_star_mem_openRightHalfPlane_iff.mpr (hμ k)⟩
  refine ⟨lam, fun i j hij ↦ hμ_inj ?_, ?_⟩
  · have hval : -star (μ i) = -star (μ j) := congrArg Subtype.val hij
    exact star_injective (neg_inj.mp hval)
  · refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [← scalarKer_halfPlaneHardy_eq (lam k)]
    exact Submodule.subset_span ⟨k, rfl⟩

end ContinuousLTI

section Witness

/-- Non-vacuity witness: the unit-pole Cauchy slice `ζ_1(s) = (s + 1)⁻¹` has squared norm `1 / 2`
in `HalfPlaneHardy`. -/
theorem norm_sq_cauchyKer_one :
    ‖cauchyKer ⟨1, by simp [Complex.mem_openRightHalfPlane_iff]⟩‖ ^ 2 = (2 : ℝ)⁻¹ := by
  let w : ↥Complex.openRightHalfPlane := ⟨1, by simp [Complex.mem_openRightHalfPlane_iff]⟩
  have h1 : (‖cauchyKer w‖ ^ 2 : ℂ) = ⟪cauchyKer w, cauchyKer w⟫_ℂ := by
    simp
  rw [← Complex.ofReal_pow] at h1
  rw [inner_cauchyKer, laplace_cauchyKer w w.2] at h1
  have h2 : ((‖cauchyKer w‖ ^ 2 : ℝ) : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    refine h1.trans ?_
    norm_num [w]
  exact Complex.ofReal_injective h2

end Witness

end HalfPlaneCarrier

end Papers.arxiv_2610_28224
