module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStar
public import Papers.arxiv_2611_11442.WhitneyCovering

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Nečas Estimate on Open Cubes

Formalizes Lemma `lem:cube_necas` (Section 3.2, `main.tex`)
from Xin--Xie--Gong (`arXiv:2611.11442v2`):

* `isBounded_openCube`, `volume_openCube_pos`: basic measure-theoretic properties of `openCube`.
* `isStarShapedWrtBall_openCube`: every nonempty open cube `openCube c ℓ` (`ℓ > 0`) is
  star-shaped with respect to `ball c (ℓ / 2)`.
* `cubeNecasConst`: dimension-only Nečas constant obtained via a single application of
  `TauCeti.PDE.exists_bogovskii_starShaped` to the unit cube `openCube 0 1`.
* `integral_sub_average_sq_le_cubeNecasConst`, `norm_sub_average_le_cubeNecasConst`,
  `lem_cube_necas`: uniform local Nečas estimate
  `‖r - r_U‖_{L²(U)} ≤ C_d ‖∇r‖_{-1, U}` on any open cube `U = openCube c ℓ`
  (`ℓ > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section OpenCubeGeometry

variable {d : ℕ}

/-- Every `openCube c ℓ` is bounded in `ℝ^d`. -/
theorem isBounded_openCube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    IsBounded (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) :=
  (isBounded_closedCube c ℓ).subset (openCube_subset_closedCube c ℓ)

/-- When `ℓ > 0`, `openCube c ℓ` has strictly positive finite Lebesgue measure. -/
theorem volume_openCube_pos {c : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < (volume (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
  ENNReal.toReal_pos
    (((openCube c ℓ).isOpen.measure_pos volume (openCube_nonempty c hℓ)).ne')
    (isBounded_openCube c ℓ).measure_lt_top.ne

/-- Every open cube `openCube c ℓ` (`ℓ > 0`) is star-shaped with respect to
`ball c (ℓ / 2)`. -/
theorem isStarShapedWrtBall_openCube {c : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsStarShapedWrtBall (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) c (ℓ / 2) := by
  rw [isStarShapedWrtBall_iff]
  refine ⟨half_pos hℓ, fun x hx ↦ mem_openCube_iff.mpr fun j ↦ ?_,
    fun y hy z hz t ht ↦ mem_openCube_iff.mpr fun j ↦ ?_⟩
  · have hi : |x j - c j| ≤ ‖x - c‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) j
    exact hi.trans_lt (mem_ball_iff_norm.mp hx)
  · have hyi : |y j - c j| < ℓ / 2 := mem_openCube_iff.mp hy j
    have hzi : |z j - c j| < ℓ / 2 := by
      have hi : |z j - c j| ≤ ‖z - c‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - c) j
      exact hi.trans_lt (mem_ball_iff_norm.mp hz)
    have hsub : ((1 - t) • y + t • z) j - c j =
        (1 - t) * (y j - c j) + t * (z j - c j) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    have htri : |(1 - t) * (y j - c j) + t * (z j - c j)| ≤
        (1 - t) * |y j - c j| + t * |z j - c j| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    refine htri.trans_lt ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hyi
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa using hzi
      · have h1 : (1 - t) * |y j - c j| < (1 - t) * (ℓ / 2) :=
          mul_lt_mul_of_pos_left hyi (sub_pos.mpr ht1)
        have h2 : t * |z j - c j| < t * (ℓ / 2) :=
          mul_lt_mul_of_pos_left hzi ht0
        linarith

end OpenCubeGeometry

section ScalingHelpers

variable {d : ℕ}

private lemma mem_openCube_affine_iff (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y : EuclideanSpace ℝ (Fin d)) :
    c + ℓ • y ∈ (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) ↔
      y ∈ (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d))) := by
  simp only [mem_openCube_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_sub_cancel_left, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos hℓ]
  refine forall_congr' fun i ↦ ?_
  rw [show ℓ / 2 = ℓ * (1 / 2) by ring, mul_lt_mul_iff_right₀ hℓ]

private lemma mem_openCube_inv_affine_iff (c : EuclideanSpace ℝ (Fin d))
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ℓ⁻¹ • (x - c) ∈
        (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d))) ↔
      x ∈ (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) := by
  have h := mem_openCube_affine_iff c hℓ (ℓ⁻¹ • (x - c))
  simpa [smul_smul, hℓ.ne'] using h.symm

private def cubeAffineHomeo (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun y := c + ℓ • y
  invFun x := ℓ⁻¹ • (x - c)
  left_inv y := by simp [hℓ.ne']
  right_inv x := by simp [smul_sub, smul_smul, hℓ.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma setIntegral_openCube_eq (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))), f x =
      ℓ ^ d *
        ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
            Set (EuclideanSpace ℝ (Fin d))),
          f (c + ℓ • y) := by
  have h1 : ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∫ z, (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + z) := by
    rw [← integral_indicator (openCube c ℓ).isOpen.measurableSet,
      integral_add_left_eq_self ((openCube c ℓ : Set _).indicator f) c]
  have h2 : ∫ z, (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + z) =
      ℓ ^ d *
        ∫ y, (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + ℓ • y) := by
    have hsm := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun z ↦ (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + z)) ℓ
      (hR := hℓ.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsm
    have hpow : (ℓ ^ d) * (ℓ ^ d)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero d hℓ.ne')
    calc ∫ z, (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + z)
        = ℓ ^ d * ((ℓ ^ d)⁻¹ *
            ∫ z, (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + z)) := by
            rw [← mul_assoc, hpow, one_mul]
      _ = ℓ ^ d *
            ∫ y, (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f
              (c + ℓ • y) := by
            rw [← hsm]
  have h3 :
      (fun y ↦ (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))).indicator f (c + ℓ • y)) =
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
          Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ f (c + ℓ • y)) := by
    ext y
    by_cases hy : y ∈ (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set _)
    · have hy' : c + ℓ • y ∈ (openCube c ℓ : Set _) :=
        (mem_openCube_affine_iff c hℓ y).2 hy
      simp [hy, hy']
    · have hy' : c + ℓ • y ∉ (openCube c ℓ : Set _) :=
        fun h ↦ hy ((mem_openCube_affine_iff c hℓ y).1 h)
      simp [hy, hy']
  rw [h1, h2, h3,
    integral_indicator (openCube (0 : EuclideanSpace ℝ (Fin d)) 1).isOpen.measurableSet]

private lemma integral_comp_inv_affine (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f (ℓ⁻¹ • (x - c)) = ℓ ^ d * ∫ y, f y := by
  have h1 : ∫ x, f (ℓ⁻¹ • (x - c)) = ∫ z, f (ℓ⁻¹ • z) :=
    integral_sub_right_eq_self (fun z ↦ f (ℓ⁻¹ • z)) c
  have h2 := Measure.integral_comp_inv_smul_of_nonneg (μ := volume) f hℓ.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h2
  exact h1.trans h2

private lemma measurable_affine_cube (c : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ c + ℓ • y) := by
  fun_prop

private lemma map_restrict_openCube_affine (c : EuclideanSpace ℝ (Fin d))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))).map
        (fun y ↦ c + ℓ • y) ≤
      ENNReal.ofReal ((ℓ ^ d)⁻¹) •
        volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))) := by
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := openCube (0 : EuclideanSpace ℝ (Fin d)) 1
  let U : Set (EuclideanSpace ℝ (Fin d)) := openCube c ℓ
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ c + ℓ • y
  have hT_meas : Measurable T := measurable_affine_cube c ℓ
  have hvol_T : volume.map T = ENNReal.ofReal ((ℓ ^ d)⁻¹) • volume := by
    have hcomp : T = (fun z ↦ c + z) ∘ (fun y ↦ ℓ • y) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add c) (measurable_const_smul ℓ),
      Measure.map_addHaar_smul volume hℓ.ne', finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hℓ.le d)),
      Measure.map_smul _ (hf := (measurable_const_add c).aemeasurable),
      map_add_left_eq_self volume c]
  refine le_of_eq ?_
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hT_meas hs, Measure.restrict_apply (hs.preimage hT_meas),
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hpre : T ⁻¹' s ∩ U₀ = T ⁻¹' (s ∩ U) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun _ ↦ (mem_openCube_affine_iff c hℓ y).symm
  rw [hpre, ← Measure.map_apply hT_meas (hs.inter (openCube c ℓ).isOpen.measurableSet),
    hvol_T, smul_apply, smul_eq_mul]

private def cubePullback (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))) :=
  Lp.compOfMapLeSmul ℝ (measurable_affine_cube c ℓ)
    ENNReal.ofReal_ne_top (map_restrict_openCube_affine c hℓ)

private lemma coeFn_cubePullback (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))))) :
    (cubePullback c hℓ g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict
        (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ) (c + ℓ • y) :=
  Lp.coeFn_compOfMapLeSmul (measurable_affine_cube c ℓ)
    ENNReal.ofReal_ne_top (map_restrict_openCube_affine c hℓ) g

private lemma lp_finset_sum_ae {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private def testVecCoordCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) : 𝓓(Ω, EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin d, TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) (φ i)

private lemma testFunction_finset_sum_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ((∑ i ∈ s, f i : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma divergence_testVecCoordCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    TestFunction.divergenceCLM (testVecCoordCLM φ) x =
      ∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) := by
  unfold testVecCoordCLM
  rw [map_sum, testFunction_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TestFunction.divergenceCLM_postcompCLM_toSpanSingleton,
    TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top]

private lemma sobolevDivH10L_ofTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) :
    sobolevDivH10L (sobolevH10VecOfTest Ω φ) =
      testFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 2
        (TestFunction.divergenceCLM (testVecCoordCLM φ)) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  simp_rw [sobolevH10VecInclL_apply, sobolevH10VecOfTest_apply]
  apply Lp.ext
  have hsum_ae := lp_finset_sum_ae (Finset.univ : Finset (Fin d)) (fun i : Fin d ↦
    w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 (φ i)))
  have hcomp_ae : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω,
      (w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 (φ i)) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
      lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hp := w1pPartialDerivL_apply_ae i (W1p.ofTestFunctionₗ volume Ω 2 (φ i))
    have hgr := W1p.gradient_ofTestFunctionₗ (mu := (volume : Measure _)) (Omega := Ω) (p := 2)
      (φ i)
    have hg_ae : ∀ᵐ x ∂volume.restrict Ω,
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ i)) x =
          _root_.gradient (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [hgr]
      exact gradientTestFunctionLp_apply_ae 2 (φ i)
    filter_upwards [hp, hg_ae] with x hpx hgx
    rw [hpx, hgx, inner_gradient_left]
    exact ((φ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv.symm
  filter_upwards [hsum_ae, ae_all_iff.2 hcomp_ae,
    testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
      (TestFunction.divergenceCLM (testVecCoordCLM φ))] with x h1 h2 h3
  rw [h1, h3, divergence_testVecCoordCLM]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

private lemma norm_sobolevGradL_ofTest_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) :
    ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω φ))‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
  rw [norm_sobolevGradL_sq_eq]
  simp_rw [sobolevH10VecInclL_apply, sobolevH10VecOfTest_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_norm_sq_w1pPartialDerivL_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hp := w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume Ω 2 (φ i))
  have hgr := W1p.gradient_ofTestFunctionₗ (mu := (volume : Measure _)) (Omega := Ω) (p := 2)
    (φ i)
  have hg_ae : ∀ᵐ x ∂volume.restrict Ω,
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ i)) x =
        _root_.gradient (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [hgr]
    exact gradientTestFunctionLp_apply_ae 2 (φ i)
  have hae : (fun x ↦ ‖w1pPartialDerivL j
      (W1p.ofTestFunctionₗ volume Ω 2 (φ i)) x‖ ^ 2) =ᵐ[volume.restrict Ω]
      (fun x ↦ (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ))) ^ 2) := by
    filter_upwards [hp, hg_ae] with x hpx hgx
    rw [hpx, hgx, inner_gradient_left,
      ((φ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      have hsub :=
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) (φ i) :
          𝓓(Ω, ℝ)).tsupport_subset
      rw [← congrFun
        (TestFunction.coe_lineDerivCLM (φ i) (EuclideanSpace.single j (1 : ℝ))) x]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem)
    simp [h0]

private def scaleTestFun (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) : 𝓓(openCube c ℓ, ℝ) where
  toFun x := φ (ℓ⁻¹ • (x - c))
  contDiff' := φ.contDiff.comp (by fun_prop)
  hasCompactSupport' := by
    change HasCompactSupport
      ((φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (cubeAffineHomeo c hℓ).symm)
    exact φ.hasCompactSupport.comp_homeomorph (cubeAffineHomeo c hℓ).symm
  tsupport_subset' := by
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      (cubeAffineHomeo c hℓ) '' tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    have hK_compact : IsCompact K :=
      φ.hasCompactSupport.image (cubeAffineHomeo c hℓ).continuous
    have hsupp : Function.support (fun x ↦ φ (ℓ⁻¹ • (x - c))) ⊆ K := by
      intro x hx
      refine ⟨ℓ⁻¹ • (x - c), subset_tsupport _ hx, ?_⟩
      change c + ℓ • (ℓ⁻¹ • (x - c)) = x
      simp [smul_smul, hℓ.ne']
    have hts : tsupport (fun x ↦ φ (ℓ⁻¹ • (x - c))) ⊆ K :=
      closure_minimal hsupp hK_compact.isClosed
    refine hts.trans ?_
    rintro x ⟨y, hy, rfl⟩
    exact (mem_openCube_affine_iff c hℓ y).2 (φ.tsupport_subset hy)

private lemma scaleTestFun_apply (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    scaleTestFun c hℓ φ x = φ (ℓ⁻¹ • (x - c)) := rfl

private lemma lineDeriv_scaleTestFun (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (x v : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (scaleTestFun c hℓ φ : EuclideanSpace ℝ (Fin d) → ℝ) x v =
      ℓ⁻¹ * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        (ℓ⁻¹ • (x - c)) v := by
  have hdiff_aff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ℓ⁻¹ • (z - c))
      ((ℓ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ℓ⁻¹ • (z - c))
        ((ℓ⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - 0)) x :=
      ((hasFDerivAt_id (x : EuclideanSpace ℝ (Fin d))).sub
        (hasFDerivAt_const c x)).const_smul ℓ⁻¹
    simpa only [sub_zero] using h1
  have hdiff_φ : HasFDerivAt (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ⁻¹ • (x - c)))
      (ℓ⁻¹ • (x - c)) :=
    (φ.contDiff.differentiable (by simp) _).hasFDerivAt
  have hcomp := hdiff_φ.comp x hdiff_aff
  have hcoe : (scaleTestFun c hℓ φ : EuclideanSpace ℝ (Fin d) → ℝ) =
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ fun z ↦ ℓ⁻¹ • (z - c) := rfl
  rw [hcoe, hcomp.hasLineDerivAt v |>.lineDeriv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [(φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]

private lemma norm_sobolevGradL_scaleTestFun_sq (c : EuclideanSpace ℝ (Fin d))
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : Fin d → 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest (openCube c ℓ)
        (fun i ↦ scaleTestFun c hℓ (φ i))))‖ ^ 2 =
      ℓ ^ d * ℓ⁻¹ ^ 2 *
        ‖sobolevGradL (sobolevH10VecInclL
          (sobolevH10VecOfTest (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) φ))‖ ^ 2 := by
  rw [norm_sobolevGradL_ofTest_sq, norm_sobolevGradL_ofTest_sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt :
      (fun x ↦ (lineDeriv ℝ (scaleTestFun c hℓ (φ i) : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ))) ^ 2) =
      fun x ↦ ℓ⁻¹ ^ 2 *
        (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ⁻¹ • (x - c))
          (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
    ext x
    rw [lineDeriv_scaleTestFun, mul_pow]
  rw [hpt, integral_const_mul,
    integral_comp_inv_affine c hℓ (f := fun y ↦
      lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) y
        (EuclideanSpace.single j (1 : ℝ)) ^ 2)]
  ring

private lemma integral_sobolevDivH10L_ofTest_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : Fin d → 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (sobolevDivH10L (sobolevH10VecOfTest Ω ψ) :
        EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  rw [sobolevDivH10L_ofTest,
    integral_congr_ae (testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
      (TestFunction.divergenceCLM (testVecCoordCLM ψ)))]
  simp_rw [divergence_testVecCoordCLM]
  have hint_i : ∀ i : Fin d,
      Integrable (fun x ↦ lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦ by
    let dψ : 𝓓(Ω, ℝ) :=
      TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (ψ i)
    have hcoe : (fun x ↦ lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ))) = (dψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      funext fun x ↦ (TestFunction.coe_lineDerivCLM (ψ i) _ ▸ rfl)
    rw [hcoe]
    exact (dψ.continuous.integrable_of_hasCompactSupport dψ.hasCompactSupport).restrict
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsupp : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) =
      ∫ x, lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hsub :=
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (ψ i) :
        𝓓(Ω, ℝ)).tsupport_subset
    rw [← congrFun (TestFunction.coe_lineDerivCLM (ψ i) (EuclideanSpace.single i (1 : ℝ))) x]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem)
  rw [hsupp, TestFunction.integral_lineDeriv_eq_zero (ψ i) (EuclideanSpace.single i (1 : ℝ))]

private lemma inner_sub_const_sobolevDivH10L_ofTest
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (r : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (m : ℝ) (ψ : Fin d → 𝓓(Ω, ℝ)) :
    ⟪r, sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ =
      ⟪r - Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) m,
        sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ := by
  let mc : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) m
  let divψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    sobolevDivH10L (sobolevH10VecOfTest Ω ψ)
  have hconst_orth : ⟪mc, divψ⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hcm := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) m
    have hae : (fun x ↦ ⟪(mc : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (divψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ m * (divψ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      filter_upwards [hcm] with x hx
      rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul, integral_sobolevDivH10L_ofTest_eq_zero ψ,
      mul_zero]
  calc ⟪r, divψ⟫_ℝ = ⟪r, divψ⟫_ℝ - ⟪mc, divψ⟫_ℝ := by
          rw [hconst_orth, sub_zero]
    _ = ⟪r - mc, divψ⟫_ℝ := (inner_sub_left r mc divψ).symm

private lemma inner_sobolevDivH10L_scaleTestFun_aux (c : EuclideanSpace ℝ (Fin d))
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : Fin d → 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    ⟪g, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
        (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ =
      ℓ ^ d * ℓ⁻¹ *
        ⟪cubePullback c hℓ g,
          sobolevDivH10L
            (sobolevH10VecOfTest (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) φ)⟫_ℝ := by
  let ψ : Fin d → 𝓓(openCube c ℓ, ℝ) := fun i ↦ scaleTestFun c hℓ (φ i)
  have hLHS : ⟪g, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ) ψ)⟫_ℝ =
      ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
        (g : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (ℓ⁻¹ * ∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ)
            (ℓ⁻¹ • (x - c)) (EuclideanSpace.single i (1 : ℝ))) := by
    rw [sobolevDivH10L_ofTest ψ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := openCube c ℓ) 2
      (TestFunction.divergenceCLM (testVecCoordCLM ψ))] with x hx
    rw [hx, divergence_testVecCoordCLM, RCLike.inner_apply, conj_trivial, mul_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact lineDeriv_scaleTestFun c hℓ (φ i) x (EuclideanSpace.single i (1 : ℝ))
  have hRHS :
      ⟪cubePullback c hℓ g,
        sobolevDivH10L
          (sobolevH10VecOfTest (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) φ)⟫_ℝ =
      ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
          Set (EuclideanSpace ℝ (Fin d))),
        (g : EuclideanSpace ℝ (Fin d) → ℝ) (c + ℓ • y) *
          (∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) y
            (EuclideanSpace.single i (1 : ℝ))) := by
    rw [sobolevDivH10L_ofTest φ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cubePullback c hℓ g,
      testFunctionLp_apply_ae (mu := volume) (Omega := openCube 0 1) 2
        (TestFunction.divergenceCLM (testVecCoordCLM φ))] with y hy1 hy2
    rw [hy1, hy2, divergence_testVecCoordCLM, RCLike.inner_apply, conj_trivial, mul_comm]
  change ⟪g, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ) ψ)⟫_ℝ =
    ℓ ^ d * ℓ⁻¹ * ⟪cubePullback c hℓ g,
      sobolevDivH10L (sobolevH10VecOfTest (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) φ)⟫_ℝ
  rw [hLHS, hRHS, setIntegral_openCube_eq c hℓ]
  have hsimpl : ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
        Set (EuclideanSpace ℝ (Fin d))),
      (g : EuclideanSpace ℝ (Fin d) → ℝ) (c + ℓ • y) *
        (ℓ⁻¹ * ∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ)
          (ℓ⁻¹ • ((c + ℓ • y) - c)) (EuclideanSpace.single i (1 : ℝ))) =
      ℓ⁻¹ * ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
          Set (EuclideanSpace ℝ (Fin d))),
        (g : EuclideanSpace ℝ (Fin d) → ℝ) (c + ℓ • y) *
          (∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) y
            (EuclideanSpace.single i (1 : ℝ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hinv : ℓ⁻¹ • ((c + ℓ • y) - c) = y := by
      simp [add_sub_cancel_left, smul_smul, hℓ.ne']
    dsimp only
    rw [hinv]
    ring
  rw [hsimpl]
  ring

end ScalingHelpers

section CubeNecasConstant

private def unitCubeBogovskii {d : ℕ} (hd : 0 < d) :
    Lp ℝ 2 (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    SobolevH10Vec (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (exists_bogovskii_starShaped hd (isBounded_openCube 0 1)
    (isStarShapedWrtBall_openCube zero_lt_one)).choose

private lemma unitCubeBogovskii_div {d : ℕ} (hd : 0 < d)
    (g : Lp ℝ 2 (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
        Set (EuclideanSpace ℝ (Fin d))), (g : EuclideanSpace ℝ (Fin d) → ℝ) y = 0) :
    sobolevDivH10L (unitCubeBogovskii hd g) = g :=
  (exists_bogovskii_starShaped hd (isBounded_openCube 0 1)
    (isStarShapedWrtBall_openCube zero_lt_one)).choose_spec.choose_spec.1 g hg

/-- Dimension-only positive constant in the local Nečas inequality on open cubes
(`lem:cube_necas`), obtained from a single application of
`TauCeti.PDE.exists_bogovskii_starShaped` to the unit cube `openCube 0 1`. -/
def cubeNecasConst (d : ℕ) : ℝ :=
  if hd : 0 < d then
    max ‖(exists_bogovskii_starShaped hd (isBounded_openCube 0 1)
      (isStarShapedWrtBall_openCube zero_lt_one)).choose‖ 1
  else 1

/-- Unfolding identity for `cubeNecasConst`. -/
theorem cubeNecasConst_def (d : ℕ) :
    cubeNecasConst d =
      if hd : 0 < d then
        max ‖(exists_bogovskii_starShaped hd (isBounded_openCube 0 1)
          (isStarShapedWrtBall_openCube zero_lt_one)).choose‖ 1
      else 1 := by
  unfold cubeNecasConst
  rfl

/-- `cubeNecasConst d` is strictly positive for every dimension `d`. -/
theorem cubeNecasConst_pos (d : ℕ) : 0 < cubeNecasConst d := by
  rw [cubeNecasConst_def]
  split_ifs
  · exact lt_of_lt_of_le one_pos (le_max_right _ _)
  · exact one_pos

private lemma norm_sobolevGradL_incl_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL w)‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  have h1 := norm_sobolevH1Vec_sq_eq (sobolevH10VecInclL w)
  have h2 := norm_sobolevH10VecInclL w
  rw [h2] at h1
  linarith [sq_nonneg ‖sobolevH1VecValueL (sobolevH10VecInclL w)‖]

end CubeNecasConstant

section MainLemma

variable {d : ℕ}

private lemma continuous_inner_divH10L
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Continuous (fun u : SobolevH10Vec Ω ↦ ‖⟪g₀, sobolevDivH10L u⟫_ℝ‖) :=
  ((innerSL ℝ g₀).comp (sobolevDivH10L (Ω := Ω))).continuous.norm

private lemma continuous_gradInclL
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Continuous (fun u : SobolevH10Vec Ω ↦ ‖sobolevGradL (sobolevH10VecInclL u)‖) :=
  (sobolevGradL.comp (sobolevH10VecInclL (Ω := Ω))).continuous.norm

private lemma sobolevH10Vec_density_fn_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : SobolevH10Vec Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ : Fin d → 𝓓(Ω, ℝ),
      f (sobolevH10VecOfTest Ω φ) ≤ g (sobolevH10VecOfTest Ω φ))
    (w : SobolevH10Vec Ω) :
    f w ≤ g w := by
  let S : Set (SobolevH10Vec Ω) := {v | f v ≤ g v}
  have hS : IsClosed S := isClosed_le hf hg
  have hsub : Set.range (sobolevH10VecOfTest Ω) ⊆ S := by
    rintro _ ⟨φ, rfl⟩
    exact h φ
  have hcl := hS.closure_subset_iff.mpr hsub
  rw [(denseRange_sobolevH10VecOfTest Ω).closure_eq] at hcl
  exact hcl (Set.mem_univ w)

private lemma sobolevH10Vec_density_inner_grad_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (A B : ℝ)
    (h : ∀ φ : Fin d → 𝓓(Ω, ℝ),
      A * ‖⟪g₀, sobolevDivH10L (sobolevH10VecOfTest Ω φ)⟫_ℝ‖ ≤
        B * ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω φ))‖)
    (w : SobolevH10Vec Ω) :
    A * ‖⟪g₀, sobolevDivH10L w⟫_ℝ‖ ≤ B * ‖sobolevGradL (sobolevH10VecInclL w)‖ :=
  sobolevH10Vec_density_fn_le
    (continuous_const.mul (continuous_inner_divH10L g₀))
    (continuous_const.mul (continuous_gradInclL Ω))
    h w

private lemma cube_test_algebra (ℓ : ℝ) (hℓ : 0 < ℓ) (d : ℕ) (a₁ a₂ b₁ b₂ N : ℝ)
    (hN : 0 ≤ N)
    (hdual : |a₁| ≤ N * b₁)
    (ha : a₁ = ℓ ^ d * ℓ⁻¹ * a₂)
    (hb : b₁ ^ 2 = ℓ ^ d * ℓ⁻¹ ^ 2 * b₂ ^ 2) :
    Real.sqrt (ℓ ^ d) * |a₂| ≤ N * |b₂| := by
  have hsq0 : (ℓ ^ d * ℓ⁻¹ * a₂) ^ 2 ≤ N ^ 2 * (ℓ ^ d * ℓ⁻¹ ^ 2 * b₂ ^ 2) := by
    rw [← ha, ← hb, ← sq_abs a₁, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdual 2
  have hfactor_pos : 0 < ℓ ^ d * ℓ⁻¹ ^ 2 :=
    mul_pos (pow_pos hℓ d) (pow_pos (inv_pos.mpr hℓ) 2)
  have hsq' : (ℓ ^ d * ℓ⁻¹ ^ 2) * (ℓ ^ d * a₂ ^ 2) ≤
      (ℓ ^ d * ℓ⁻¹ ^ 2) * (N ^ 2 * b₂ ^ 2) := by
    calc (ℓ ^ d * ℓ⁻¹ ^ 2) * (ℓ ^ d * a₂ ^ 2)
        = (ℓ ^ d * ℓ⁻¹ * a₂) ^ 2 := by ring
      _ ≤ N ^ 2 * (ℓ ^ d * ℓ⁻¹ ^ 2 * b₂ ^ 2) := hsq0
      _ = (ℓ ^ d * ℓ⁻¹ ^ 2) * (N ^ 2 * b₂ ^ 2) := by ring
  have hle_sq : (Real.sqrt (ℓ ^ d) * |a₂|) ^ 2 ≤ (N * |b₂|) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg hℓ.le d), sq_abs, sq_abs]
    exact le_of_mul_le_mul_left hsq' hfactor_pos
  exact le_of_sq_le_sq hle_sq (mul_nonneg hN (abs_nonneg _))

private lemma cube_test_ineq (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : Fin d → 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (hsub : ⟪r, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
        (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ =
      ⟪g, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
        (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ) :
    Real.sqrt (ℓ ^ d) *
        ‖⟪cubePullback c hℓ g, sobolevDivH10L
          (sobolevH10VecOfTest (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) φ)⟫_ℝ‖ ≤
      gradNegNorm (openCube c ℓ) r *
        ‖sobolevGradL (sobolevH10VecInclL
          (sobolevH10VecOfTest (openCube (0 : EuclideanSpace ℝ (Fin d)) 1) φ))‖ := by
  have hdual := abs_inner_sobolevDivH10L_le (openCube c ℓ) r
    (sobolevH10VecOfTest (openCube c ℓ) (fun i ↦ scaleTestFun c hℓ (φ i)))
  have hlin := inner_sobolevDivH10L_scaleTestFun_aux c hℓ g φ
  have hgrd := norm_sobolevGradL_scaleTestFun_sq c hℓ φ
  have hres := cube_test_algebra ℓ hℓ d _ _ _ _ (gradNegNorm (openCube c ℓ) r)
    (gradNegNorm_nonneg (openCube c ℓ) r) hdual (hsub.trans hlin) hgrd
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hres

private lemma inner_self_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : y = x) : ⟪x, y⟫_ℝ = ‖x‖ ^ 2 := by
  rw [h, real_inner_self_eq_norm_sq]

private lemma bogovskii_norm_finish (d : ℕ) (ℓ norm_g₀ norm_grad C N norm_g : ℝ)
    (hℓ : 0 < ℓ) (hC : 0 < C) (hN : 0 ≤ N) (hg₀ : 0 ≤ norm_g₀)
    (hnorm_sq : norm_g ^ 2 = ℓ ^ d * norm_g₀ ^ 2)
    (hineq : Real.sqrt (ℓ ^ d) * norm_g₀ ^ 2 ≤ N * norm_grad)
    (hgrad : norm_grad ≤ C * norm_g₀) :
    norm_g ≤ C * N := by
  rcases eq_or_lt_of_le hg₀ with hg₀_zero | hg₀_pos
  · have hsq0 : norm_g ^ 2 = 0 := by
      rw [hnorm_sq, ← hg₀_zero, zero_pow two_ne_zero, mul_zero]
    rw [sq_eq_zero_iff.mp hsq0]
    exact mul_nonneg hC.le hN
  · have hmul : (Real.sqrt (ℓ ^ d) * norm_g₀) * norm_g₀ ≤ (C * N) * norm_g₀ := by
      calc (Real.sqrt (ℓ ^ d) * norm_g₀) * norm_g₀
          = Real.sqrt (ℓ ^ d) * norm_g₀ ^ 2 := by ring
        _ ≤ N * norm_grad := hineq
        _ ≤ N * (C * norm_g₀) := mul_le_mul_of_nonneg_left hgrad hN
        _ = (C * N) * norm_g₀ := by ring
    have hle : Real.sqrt (ℓ ^ d) * norm_g₀ ≤ C * N :=
      le_of_mul_le_mul_right hmul hg₀_pos
    have hle_sq : norm_g ^ 2 ≤ (C * N) ^ 2 := by
      rw [hnorm_sq]
      calc ℓ ^ d * norm_g₀ ^ 2
          = (Real.sqrt (ℓ ^ d) * norm_g₀) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (pow_nonneg hℓ.le d)]
        _ ≤ (C * N) ^ 2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hg₀) hle 2
    exact le_of_sq_le_sq hle_sq (mul_nonneg hC.le hN)

private lemma norm_unitCubeBogovskii_le {d : ℕ} (hd : 0 < d) :
    ‖unitCubeBogovskii hd‖ ≤ cubeNecasConst d := by
  rw [cubeNecasConst_def]
  split_ifs
  exact le_max_left _ _

private lemma exists_unitCubeBogovskii {d : ℕ} (hd : 0 < d)
    (g₀ : Lp ℝ 2 (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))))
    (hg₀_int0 : ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
        Set (EuclideanSpace ℝ (Fin d))),
      (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) y = 0) :
    ∃ w : SobolevH10Vec (openCube (0 : EuclideanSpace ℝ (Fin d)) 1),
      sobolevDivH10L w = g₀ ∧ ‖w‖ ≤ cubeNecasConst d * ‖g₀‖ :=
  ⟨unitCubeBogovskii hd g₀, unitCubeBogovskii_div hd g₀ hg₀_int0,
    ((unitCubeBogovskii hd).le_opNorm g₀).trans
      (mul_le_mul_of_nonneg_right (norm_unitCubeBogovskii_le hd) (norm_nonneg g₀))⟩

private lemma cube_density_ineq (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))))
    (g₀ : Lp ℝ 2 (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))))
    (hg₀_eq : g₀ = cubePullback c hℓ g)
    (hg_sub : ∀ φ : Fin d → 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ),
      ⟪r, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
          (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ =
        ⟪g, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
          (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ)
    (w : SobolevH10Vec (openCube (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Real.sqrt (ℓ ^ d) * ‖⟪g₀, sobolevDivH10L w⟫_ℝ‖ ≤
      gradNegNorm (openCube c ℓ) r * ‖sobolevGradL (sobolevH10VecInclL w)‖ :=
  sobolevH10Vec_density_inner_grad_le g₀ (Real.sqrt (ℓ ^ d)) (gradNegNorm (openCube c ℓ) r)
    (fun φ ↦ by
      have hc := cube_test_ineq c hℓ r g φ (hg_sub φ)
      rwa [← hg₀_eq] at hc) w

private lemma norm_sub_average_le_cubeNecasConst_pos (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))))
    (g₀ : Lp ℝ 2 (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))))
    (hg₀_eq : g₀ = cubePullback c hℓ g)
    (hg_sub : ∀ φ : Fin d → 𝓓(openCube (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ),
      ⟪r, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
          (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ =
        ⟪g, sobolevDivH10L (sobolevH10VecOfTest (openCube c ℓ)
          (fun i ↦ scaleTestFun c hℓ (φ i)))⟫_ℝ)
    (hg₀_int0 : ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
        Set (EuclideanSpace ℝ (Fin d))),
      (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) y = 0)
    (hg_norm_sq : ‖g‖ ^ 2 = ℓ ^ d * ‖g₀‖ ^ 2) :
    ‖g‖ ≤ cubeNecasConst d * gradNegNorm (openCube c ℓ) r := by
  obtain ⟨w, hw_div, hw_norm⟩ := exists_unitCubeBogovskii hd g₀ hg₀_int0
  have hw_ineq := cube_density_ineq c hℓ r g g₀ hg₀_eq hg_sub w
  have hw_grad : ‖sobolevGradL (sobolevH10VecInclL w)‖ ≤ cubeNecasConst d * ‖g₀‖ :=
    (norm_sobolevGradL_incl_le w).trans hw_norm
  have hw_inner : ⟪g₀, sobolevDivH10L w⟫_ℝ = ‖g₀‖ ^ 2 := inner_self_of_eq hw_div
  have hw_ineq' : Real.sqrt (ℓ ^ d) * ‖g₀‖ ^ 2 ≤
      gradNegNorm (openCube c ℓ) r * ‖sobolevGradL (sobolevH10VecInclL w)‖ := by
    have hLHS : ‖⟪g₀, sobolevDivH10L w⟫_ℝ‖ = ‖g₀‖ ^ 2 := by
      rw [hw_inner, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖g₀‖)]
    rw [← hLHS]
    exact hw_ineq
  exact bogovskii_norm_finish d ℓ ‖g₀‖ ‖sobolevGradL (sobolevH10VecInclL w)‖
    (cubeNecasConst d) (gradNegNorm (openCube c ℓ) r) ‖g‖
    hℓ (cubeNecasConst_pos d) (gradNegNorm_nonneg (openCube c ℓ) r)
    (norm_nonneg g₀) hg_norm_sq hw_ineq' hw_grad

/-- **Local Nečas estimate on an open cube** with explicit constant `cubeNecasConst d`, for any
finite-measure presentation of `openCube c ℓ`. -/
theorem norm_sub_average_le_cubeNecasConst
    (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    [IsFiniteMeasure (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))))]
    (r : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖r - Lp.const 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))))
        (⨍ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
          (r : EuclideanSpace ℝ (Fin d) → ℝ) x)‖ ≤
      cubeNecasConst d * gradNegNorm (openCube c ℓ) r := by
  let m : ℝ := ⨍ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
    (r : EuclideanSpace ℝ (Fin d) → ℝ) x
  let mc : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.const 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) m
  let g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) := r - mc
  change ‖g‖ ≤ cubeNecasConst d * gradNegNorm (openCube c ℓ) r
  have : IsFiniteMeasure (volume.restrict
      (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using (isBounded_openCube 0 1).measure_lt_top⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hg0 : g = 0 := by
      apply Lp.ext
      have hm : m = (r : EuclideanSpace ℝ (Fin 0) → ℝ) 0 := by
        have hconst : (fun x : EuclideanSpace ℝ (Fin 0) ↦
            (r : EuclideanSpace ℝ (Fin 0) → ℝ) x) =
            fun _ ↦ (r : EuclideanSpace ℝ (Fin 0) → ℝ) 0 := by
          ext x
          exact congrArg _ (Subsingleton.elim x 0)
        change ⨍ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin 0))),
          (r : EuclideanSpace ℝ (Fin 0) → ℝ) x = (r : EuclideanSpace ℝ (Fin 0) → ℝ) 0
        rw [hconst, setAverage_const
          (((openCube c ℓ).isOpen.measure_pos volume (openCube_nonempty c hℓ)).ne')
          (isBounded_openCube c ℓ).measure_lt_top.ne]
      have hcm := Lp.coeFn_const 2
        (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin 0)))) m
      have hcz := Lp.coeFn_zero ℝ 2
        (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin 0))))
      filter_upwards [Lp.coeFn_sub r mc, hcm, hcz] with x hxsub hxconst hx0
      dsimp only [g]
      rw [hxsub, Pi.sub_apply, hxconst, Function.const_apply, hm, hx0, Pi.zero_apply,
        Subsingleton.elim x 0, sub_self]
    rw [hg0, norm_zero]
    exact mul_nonneg (cubeNecasConst_pos 0).le (gradNegNorm_nonneg (openCube c ℓ) r)
  · have hg_int0 : ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
        (g : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      have hint_r : Integrable (r : EuclideanSpace ℝ (Fin d) → ℝ)
          (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) :=
        (Lp.memLp r).integrable one_le_two
      have hint_m : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ m)
          (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) :=
        integrable_const m
      have hcm := Lp.coeFn_const 2
        (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) m
      have hae : (g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ (r : EuclideanSpace ℝ (Fin d) → ℝ) x - m := by
        filter_upwards [Lp.coeFn_sub r mc, hcm] with x hx1 hx2
        dsimp only [g]
        rw [hx1, Pi.sub_apply, hx2, Function.const_apply]
      rw [integral_congr_ae hae, integral_sub hint_r hint_m, integral_const,
        Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
      have hvol_pos : 0 < (volume (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
        volume_openCube_pos hℓ
      have hm_eq : m = (volume (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ *
          ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
            (r : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        simp [m, setAverage_eq, smul_eq_mul, Measure.real_def]
      rw [hm_eq, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul, sub_self]
    let g₀ : Lp ℝ 2 (volume.restrict
        (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 : Set (EuclideanSpace ℝ (Fin d)))) :=
      cubePullback c hℓ g
    have hg₀_int0 : ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
          Set (EuclideanSpace ℝ (Fin d))),
        (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := by
      rw [integral_congr_ae (coeFn_cubePullback c hℓ g)]
      have hsc := setIntegral_openCube_eq c hℓ (g : EuclideanSpace ℝ (Fin d) → ℝ)
      rw [hg_int0] at hsc
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero d hℓ.ne') hsc.symm
    have hg_norm_sq : ‖g‖ ^ 2 = ℓ ^ d * ‖g₀‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq g, ← Lp.integral_norm_sq_eq_norm_sq g₀]
      have hae_g : ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
            ‖(g : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 =
          ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
            (g : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      have hae_g₀ : ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
              Set (EuclideanSpace ℝ (Fin d))),
            ‖(g₀ : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ^ 2 =
          ∫ y in (openCube (0 : EuclideanSpace ℝ (Fin d)) 1 :
              Set (EuclideanSpace ℝ (Fin d))),
            (g : EuclideanSpace ℝ (Fin d) → ℝ) (c + ℓ • y) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_cubePullback c hℓ g] with y hy
        rw [hy, Real.norm_eq_abs, sq_abs]
      rw [hae_g, hae_g₀]
      exact setIntegral_openCube_eq c hℓ
        (fun x ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2)
    exact norm_sub_average_le_cubeNecasConst_pos hd c hℓ r g g₀ rfl
      (fun φ ↦ inner_sub_const_sobolevDivH10L_ofTest r m (fun i ↦ scaleTestFun c hℓ (φ i)))
      hg₀_int0 hg_norm_sq

/-- Integral form of the local Nečas estimate on an open cube `openCube c ℓ` (`ℓ > 0`). -/
theorem integral_sub_average_sq_le_cubeNecasConst
    (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
        ((r : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ⨍ y in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
            (r : EuclideanSpace ℝ (Fin d) → ℝ) y) ^ 2 ≤
      (cubeNecasConst d * gradNegNorm (openCube c ℓ) r) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using (isBounded_openCube c ℓ).measure_lt_top⟩
  let m : ℝ := ⨍ y in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
    (r : EuclideanSpace ℝ (Fin d) → ℝ) y
  let mc : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.const 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) m
  let g : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) := r - mc
  have hcm := Lp.coeFn_const 2
    (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))) m
  have hae : (fun x ↦ ‖(g : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) =ᵐ[
      volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ((r : EuclideanSpace ℝ (Fin d) → ℝ) x - m) ^ 2 := by
    filter_upwards [Lp.coeFn_sub r mc, hcm] with x hx1 hx2
    dsimp only [g]
    rw [hx1, Pi.sub_apply, hx2, Function.const_apply, Real.norm_eq_abs, sq_abs]
  rw [← integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq g]
  exact pow_le_pow_left₀ (norm_nonneg g) (norm_sub_average_le_cubeNecasConst c hℓ r) 2

/-- **Local Nečas estimate on an open cube** (`lem:cube_necas`):
for every open cube `U = openCube c ℓ` (`ℓ > 0`) and every `r ∈ L²(U)`,
`‖r - r_U‖_{L²(U)} ≤ C_d ‖∇r‖_{-1, U}`, with `C_d > 0` depending only on `d`. -/
theorem lem_cube_necas (d : ℕ) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (c : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (_hℓ : 0 < ℓ)
        (r : Lp ℝ 2 (volume.restrict (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))))),
        Real.sqrt (∫ x in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
          ((r : EuclideanSpace ℝ (Fin d) → ℝ) x -
            ⨍ y in (openCube c ℓ : Set (EuclideanSpace ℝ (Fin d))),
              (r : EuclideanSpace ℝ (Fin d) → ℝ) y) ^ 2) ≤
          C_d * gradNegNorm (openCube c ℓ) r :=
  ⟨cubeNecasConst d, cubeNecasConst_pos d, fun c ℓ hℓ r ↦
    (Real.sqrt_le_sqrt (integral_sub_average_sq_le_cubeNecasConst c hℓ r)).trans_eq
      (Real.sqrt_sq (mul_nonneg (cubeNecasConst_pos d).le
        (gradNegNorm_nonneg (openCube c ℓ) r)))⟩

end MainLemma

end Papers.arxiv_2611_11442
