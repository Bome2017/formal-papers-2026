module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14322.Defs
public import PaperLib.Analysis.RetardedLayerPotential.OutgoingWaves
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.PDE.Green.FluxDivergence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Vector Potential, Curl Identity, Stokes Disk Flux, and Asymptotic Expansion

Equations (1)–(6) in Sec. 2 of Zhogolev et al. (`arXiv:2609.14322v1`): $C^\infty$/Helmholtz PDE
for `retardedVectorPotential`, $\Phi_{12} = I_1 L_{12}$, pointwise curl, Stokes on flat disks,
and the $o(R^{-2})$ expansion of `fluxKernelF`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open MeasureTheory Complex Real InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace

/-! ### Auxiliary linear maps, smoothness helpers, and compact-interval reduction -/

private def realToVec3CCLM : Euclid3 →L[ℝ] Vec3C :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 3 ↦
      Complex.ofRealCLM.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ))
private lemma realToVec3CCLM_apply (u : Euclid3) : realToVec3CCLM u = realToVec3C u := by
  ext j; simp [realToVec3CCLM, realToVec3C_apply]
private def lsmulVec3C (v : Vec3C) : ℂ →L[ℝ] Vec3C :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
private lemma lsmulVec3C_apply (v : Vec3C) (c : ℂ) : lsmulVec3C v c = c • v := rfl
private def fderivCoord (m i : Fin 3) : (Euclid3 →L[ℝ] Vec3C) →L[ℝ] ℂ :=
  ((EuclideanSpace.proj m : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ Vec3C (EuclideanSpace.single i 1))
private def curlFromFDeriv : (Euclid3 →L[ℝ] Vec3C) →L[ℝ] Vec3C :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 3 ↦ match j with
      | 0 => fderivCoord 2 1 - fderivCoord 1 2
      | 1 => fderivCoord 0 2 - fderivCoord 2 0
      | 2 => fderivCoord 1 0 - fderivCoord 0 1)

private lemma curlFromFDeriv_fderiv {Φ : Euclid3 → Vec3C} {x : Euclid3}
    (hΦ : DifferentiableAt ℝ Φ x) : classicalCurlVec3C Φ x = curlFromFDeriv (fderiv ℝ Φ x) := by
  have hc (i m : Fin 3) :
      partialDerivComplex i (fun y ↦ Φ y m) x = fderiv ℝ Φ x (EuclideanSpace.single i 1) m := by
    let pm : Vec3C →L[ℝ] ℂ := (EuclideanSpace.proj m : Vec3C →L[ℂ] ℂ).restrictScalars ℝ
    change partialDerivComplex i (pm ∘ Φ) x = _
    rw [partialDerivComplex_apply, (pm.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv]; rfl
  ext m; fin_cases m
  · change classicalCurlVec3C Φ x 0 = _; rw [classicalCurlVec3C_apply_zero, hc 1 2, hc 2 1]
    simp [curlFromFDeriv, fderivCoord]
  · change classicalCurlVec3C Φ x 1 = _; rw [classicalCurlVec3C_apply_one, hc 2 0, hc 0 2]
    simp [curlFromFDeriv, fderivCoord]
  · change classicalCurlVec3C Φ x 2 = _; rw [classicalCurlVec3C_apply_two, hc 0 1, hc 1 0]
    simp [curlFromFDeriv, fderivCoord]

private abbrev intervalDom : Type := Set.Icc (0 : ℝ) (2 * Real.pi)
private lemma hembIcc : MeasurableEmbedding (Subtype.val : intervalDom → ℝ) :=
  MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
private def intervalMeas : Measure intervalDom := volume.comap Subtype.val
private lemma intervalMeas_map :
    Measure.map Subtype.val intervalMeas = volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [intervalMeas, hembIcc.map_comap, Subtype.range_coe]
private instance instIsFiniteMeasureIntervalMeas : IsFiniteMeasure intervalMeas := ⟨by
  rw [← Set.preimage_univ (f := (Subtype.val : intervalDom → ℝ)), ← hembIcc.map_apply,
    intervalMeas_map, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
private lemma intervalIntegral_eq_intervalMeas {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : ℝ → G) : (∫ t in (0 : ℝ)..(2 * Real.pi), f t) =
      ∫ y : intervalDom, f y.1 ∂intervalMeas := by
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc,
    ← intervalMeas_map, hembIcc.integral_map]

private lemma contDiffOn_helmholtzGreen_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ} {n : WithTop ℕ∞} {f g : E → Euclid3} {s : Set E}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) (hne : ∀ x ∈ s, f x ≠ g x) :
    ContDiffOn ℝ n (fun x ↦ helmholtzGreen k ‖f x - g x‖) s := by
  have hnormR : ContDiffOn ℝ n (fun x ↦ ‖f x - g x‖) s := fun x hx ↦
    (contDiffAt_norm ℝ (sub_ne_zero.mpr (hne x hx))).comp_contDiffWithinAt x (hf.sub hg x hx)
  have hn : ContDiffOn ℝ n (fun x ↦ (‖f x - g x‖ : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hnormR
  have hexp : ContDiffOn ℝ n (fun x ↦ Complex.exp (Complex.I * (k : ℂ) * (‖f x - g x‖ : ℂ))) s :=
    Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hn)
  exact (hexp.mul (hn.inv fun x hx ↦ Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x hx))))).congr
    fun x _ ↦ by simp [helmholtzGreen_def, div_eq_mul_inv]
private lemma continuousOn_helmholtzGreen_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ} {f g : E → Euclid3} {s : Set E} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hne : ∀ x ∈ s, f x ≠ g x) :
    ContinuousOn (fun x ↦ helmholtzGreen k ‖f x - g x‖) s :=
  (contDiffOn_helmholtzGreen_comp (contDiffOn_zero.mpr hf) (contDiffOn_zero.mpr hg)
    hne).continuousOn

private def loopJet (γ₁ : ℝ → Euclid3) (y : intervalDom) : Euclid3 × Euclid3 :=
  (γ₁ y.1, deriv γ₁ y.1)
private lemma continuous_loopJet {γ₁ : ℝ → Euclid3} (hγ₁ : ContDiff ℝ 1 γ₁) :
    Continuous (loopJet γ₁) := (hγ₁.continuous.comp continuous_subtype_val).prodMk
  ((hγ₁.continuous_deriv le_rfl).comp continuous_subtype_val)
private def retardedKernel (k : ℝ) (q : Euclid3 × (Euclid3 × Euclid3)) : Vec3C :=
  helmholtzGreen k ‖q.1 - q.2.1‖ • realToVec3C q.2.2
private lemma isOpen_ne_fst_snd : IsOpen ({q : Euclid3 × (Euclid3 × Euclid3) | q.1 ≠ q.2.1}) :=
  isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)
private lemma contDiffOn_retardedKernel (k : ℝ) :
    ContDiffOn ℝ ∞ (retardedKernel k) {q | q.1 ≠ q.2.1} := by
  refine (contDiffOn_helmholtzGreen_comp contDiff_fst.contDiffOn
    (contDiff_fst.comp contDiff_snd).contDiffOn fun _ hq ↦ hq).smul ?_
  simp_rw [← realToVec3CCLM_apply]
  exact (realToVec3CCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
private lemma real_smul_vec3C (c : ℝ) (v : Vec3C) : (c : ℝ) • v = (c : ℂ) • v := by
  ext j; simp [Complex.real_smul]
private lemma retardedVectorPotential_eq_integral (μ₀ I₁ k : ℝ) (γ₁ : ℝ → Euclid3) :
    retardedVectorPotential μ₀ I₁ k γ₁ = fun r ↦ ∫ y : intervalDom,
      (μ₀ * I₁ / (4 * Real.pi) : ℝ) • retardedKernel k (r, loopJet γ₁ y) ∂intervalMeas := by
  funext r; rw [retardedVectorPotential_def, ← real_smul_vec3C, intervalIntegral_eq_intervalMeas,
    ← integral_smul]; rfl
private lemma intervalIntegrable_retardedIntegrand (k : ℝ) {γ₁ : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) {r : Euclid3} (hr : r ∉ γ₁ '' Set.Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun φ₁ ↦ helmholtzGreen k ‖r - γ₁ φ₁‖ • realToVec3C (deriv γ₁ φ₁))
      volume 0 (2 * Real.pi) := by
  have h1 := continuousOn_helmholtzGreen_comp (k := k) continuousOn_const
    hγ₁.continuous.continuousOn fun φ₁ hφ₁ hEq ↦ hr ⟨φ₁, hφ₁, hEq.symm⟩
  rw [← Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h1
  refine (h1.smul ?_).intervalIntegrable; simp_rw [← realToVec3CCLM_apply]
  exact (realToVec3CCLM.continuous.comp (hγ₁.continuous_deriv le_rfl)).continuousOn

/-! ### Item 1: Identification with the outgoing Helmholtz kernel -/

/-- The retarded Green kernel equals `4 * Real.pi` times the outgoing Helmholtz kernel. -/
theorem helmholtzGreen_eq_outgoingHelmholtzKernel (k : ℝ) (x y : Euclid3) :
    helmholtzGreen k ‖x - y‖ =
      (4 * Real.pi : ℂ) * TauCeti.outgoingHelmholtzKernel 1 x y (-k) := by
  by_cases hr : ‖x - y‖ = 0
  · simp [hr, helmholtzGreen_def, TauCeti.outgoingHelmholtzKernel_def]
  · rw [helmholtzGreen_def, TauCeti.outgoingHelmholtzKernel_def,
      show -Complex.I * ((-k / 1 : ℝ) : ℂ) * (‖x - y‖ : ℂ) =
        Complex.I * (k : ℂ) * (‖x - y‖ : ℂ) by push_cast; ring]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hr]

/-! ### Item 2: Smoothness and Helmholtz equation for `retardedVectorPotential` (Eqs. 1–2) -/

/-- Coordinate evaluation of `retardedVectorPotential` on any `C¹` loop `γ₁` away from `r`. -/
theorem retardedVectorPotential_apply (μ₀ I₁ k : ℝ) {γ₁ : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) {r : Euclid3} (hr : r ∉ γ₁ '' Set.Icc 0 (2 * Real.pi)) (j : Fin 3) :
    retardedVectorPotential μ₀ I₁ k γ₁ r j = ((μ₀ * I₁ / (4 * Real.pi) : ℝ) : ℂ) *
      ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), helmholtzGreen k ‖r - γ₁ φ₁‖ * (deriv γ₁ φ₁ j : ℂ) := by
  let pj : Vec3C →L[ℝ] ℂ := (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ
  rw [retardedVectorPotential_def, PiLp.smul_apply, smul_eq_mul]; congr 1
  change pj (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
    helmholtzGreen k ‖r - γ₁ φ₁‖ • realToVec3C (deriv γ₁ φ₁)) = _
  rw [← pj.intervalIntegral_comp_comm (intervalIntegrable_retardedIntegrand k hγ₁ hr)]
  exact intervalIntegral.integral_congr fun φ₁ _ ↦ by simp [pj, realToVec3C_apply]

/-- Smoothness of `retardedVectorPotential` on any set disjoint from the source loop trace. -/
theorem contDiffOn_retardedVectorPotential (μ₀ I₁ k : ℝ) {γ₁ : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) {U : Set Euclid3}
    (hdisj : Disjoint U (γ₁ '' Set.Icc 0 (2 * Real.pi))) :
    ContDiffOn ℝ ∞ (retardedVectorPotential μ₀ I₁ k γ₁) U := by
  rw [retardedVectorPotential_eq_integral]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := intervalMeas) (n := (⊤ : ℕ∞))
    (integrable_const _) (continuous_loopJet hγ₁) isOpen_ne_fst_snd (contDiffOn_retardedKernel k)
    fun r hr y hEq ↦ hdisj.notMem_of_mem_left hr ⟨y.1, y.2, hEq.symm⟩

/-- Homogeneous vector Helmholtz equation for `retardedVectorPotential` off the loop trace. -/
theorem helmholtz_retardedVectorPotential (μ₀ I₁ k : ℝ) {γ₁ : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) {r : Euclid3} (hr : r ∉ γ₁ '' Set.Icc 0 (2 * Real.pi)) :
    Δ (retardedVectorPotential μ₀ I₁ k γ₁) r +
      ((k : ℂ) ^ 2) • retardedVectorPotential μ₀ I₁ k γ₁ r = 0 := by
  have hrW : ∀ y : intervalDom, (r, loopJet γ₁ y) ∈ ({q | q.1 ≠ q.2.1} : Set _) :=
    fun y hEq ↦ hr ⟨y.1, y.2, hEq.symm⟩
  have hlap := TauCeti.laplacian_integral_smul_of_contDiffOn
    (integrable_const (μ := intervalMeas) (μ₀ * I₁ / (4 * Real.pi))) (continuous_loopJet hγ₁)
    isOpen_ne_fst_snd ((contDiffOn_retardedKernel k).of_le (WithTop.coe_le_coe.mpr le_top)) hrW
  have hslice (y : intervalDom) : Δ (fun z ↦ retardedKernel k (z, loopJet γ₁ y)) r =
      -((k : ℂ) ^ 2 • retardedKernel k (r, loopJet γ₁ y)) := by
    have hcd_out : ContDiffAt ℝ 2
        (fun z ↦ TauCeti.outgoingHelmholtzKernel 1 z (loopJet γ₁ y).1 (-k)) r :=
      ((TauCeti.contDiffOn_outgoingHelmholtzKernel 1 (loopJet γ₁ y).1 (-k)).contDiffAt
        (isOpen_compl_singleton.mem_nhds (hrW y))).of_le (WithTop.coe_le_coe.mpr le_top)
    let Lpi := lsmulVec3C ((4 * Real.pi : ℂ) • realToVec3C (loopJet γ₁ y).2)
    have hFfn : (fun z ↦ retardedKernel k (z, loopJet γ₁ y)) =
        Lpi ∘ (fun z ↦ TauCeti.outgoingHelmholtzKernel 1 z (loopJet γ₁ y).1 (-k)) := by
      ext z j; simp [Lpi, lsmulVec3C_apply, retardedKernel,
        helmholtzGreen_eq_outgoingHelmholtzKernel]; ring
    have hw := TauCeti.laplacian_outgoingHelmholtzKernel (c := 1) one_pos (hrW y) (-k)
    rw [show (((-k / 1 : ℝ) : ℂ) ^ 2) = (k : ℂ) ^ 2 by push_cast; ring] at hw
    rw [hFfn, hcd_out.laplacian_CLM_comp_left]; ext j
    simp [Lpi, lsmulVec3C_apply, eq_neg_of_add_eq_zero_left hw, retardedKernel,
      helmholtzGreen_eq_outgoingHelmholtzKernel]; ring
  rw [retardedVectorPotential_eq_integral, hlap]; simp_rw [hslice, smul_neg, integral_neg,
    smul_comm (μ₀ * I₁ / (4 * Real.pi) : ℝ) ((k : ℂ) ^ 2), integral_smul, neg_add_cancel]

/-! ### Item 3: Magnetic flux and double-contour mutual inductance (Eqs. 3–4) -/

/-- Magnetic flux equals source current times mutual inductance for disjoint `C¹` loops. -/
theorem loopMagneticFlux_eq_mul_mutualInductanceLoops (μ₀ I₁ k : ℝ) {γ₁ γ₂ : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (_hγ₂ : ContDiff ℝ 1 γ₂) (hdisj :
      ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ φ₂ ∈ Set.Icc 0 (2 * Real.pi), γ₂ φ₂ ≠ γ₁ φ₁) :
    loopMagneticFlux μ₀ I₁ k γ₁ γ₂ = (I₁ : ℂ) * mutualInductanceLoops μ₀ k γ₁ γ₂ := by
  rw [loopMagneticFlux_def, mutualInductanceLoops_def, ← mul_assoc,
    ← intervalIntegral.integral_const_mul ((I₁ : ℂ) * ((μ₀ / (4 * Real.pi) : ℝ) : ℂ))]
  refine intervalIntegral.integral_congr fun φ₂ hφ₂ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hφ₂
  have hint := intervalIntegrable_retardedIntegrand k hγ₁
    fun ⟨φ₁, hφ₁, hEq⟩ ↦ hdisj φ₁ hφ₁ φ₂ hφ₂ hEq.symm
  rw [retardedVectorPotential_def, dotVec3C_smul_left,
    ← dotVec3CRightCLM_apply (realToVec3C (deriv γ₂ φ₂)),
    ← (dotVec3CRightCLM (realToVec3C (deriv γ₂ φ₂))).intervalIntegral_comp_comm hint,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun φ₁ _ ↦ by
    rw [dotVec3CRightCLM_apply, dotVec3C_smul_left, dotVec3C_realToVec3C]; push_cast; ring

/-! ### Item 4: Curl of the retarded vector potential (Eqs. 3–5) -/

private lemma hasFDerivAt_helmholtzGreen (k : ℝ) {x y : Euclid3} (hxy : x ≠ y) :
    HasFDerivAt (fun z ↦ helmholtzGreen k ‖z - y‖)
      (fluxKernelF k ‖x - y‖ • (Complex.ofRealCLM.comp (innerSL ℝ (x - y)))) x := by
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hr_ne : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hdiff).ne'
  have hnorm_r : HasFDerivAt (fun z : Euclid3 ↦ ‖z - y‖) (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x :=
    ((TauCeti.hasFDerivAt_norm_of_ne hdiff).comp x
      ((hasFDerivAt_id x).sub_const y)).congr_fderiv (by ext w; simp)
  let ψ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (k : ℂ) * w) * w⁻¹
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * w))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)))
      (‖x - y‖ : ℂ) := by
    simpa [mul_comm] using ((hasDerivAt_id (‖x - y‖ : ℂ)).const_mul (Complex.I * (k : ℂ))).cexp
  have hψ : HasDerivAt ψ ((‖x - y‖ : ℂ) * fluxKernelF k ‖x - y‖) (‖x - y‖ : ℂ) :=
    (hexp.mul (hasDerivAt_inv hr_ne)).congr_deriv (by rw [fluxKernelF_def]; field_simp; ring)
  rw [show (fun z : Euclid3 ↦ helmholtzGreen k ‖z - y‖) = ψ ∘ fun z ↦ (‖z - y‖ : ℂ) by
    ext z; simp [ψ, helmholtzGreen_def, div_eq_mul_inv]]
  exact ((hψ.hasFDerivAt.restrictScalars ℝ).comp x
    (Complex.ofRealCLM.hasFDerivAt.comp x hnorm_r)).congr_fderiv
    (by ext w; simp [smul_eq_mul]; field_simp)

/-- Pointwise curl of `z ↦ helmholtzGreen k ‖z - y‖ • realToVec3C v` for `x ≠ y`. -/
theorem classicalCurlVec3C_helmholtzGreen_smul (k : ℝ) {x y : Euclid3} (hxy : x ≠ y)
    (v : Euclid3) :
    classicalCurlVec3C (fun z ↦ helmholtzGreen k ‖z - y‖ • realToVec3C v) x =
      fluxKernelF k ‖x - y‖ • crossVec3C (realToVec3C (x - y)) (realToVec3C v) := by
  have hd : HasFDerivAt (fun z ↦ helmholtzGreen k ‖z - y‖ • realToVec3C v)
      ((lsmulVec3C (realToVec3C v)).comp
        (fluxKernelF k ‖x - y‖ • (Complex.ofRealCLM.comp (innerSL ℝ (x - y))))) x :=
    (lsmulVec3C (realToVec3C v)).hasFDerivAt.comp x (hasFDerivAt_helmholtzGreen k hxy)
  rw [curlFromFDeriv_fderiv hd.differentiableAt, hd.fderiv]; ext m; fin_cases m <;>
    simp [curlFromFDeriv, fderivCoord, lsmulVec3C_apply, EuclideanSpace.inner_single_right,
      realToVec3C_apply, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two] <;> ring

/-- Pointwise curl of `retardedVectorPotential` outside the source loop trace. -/
theorem classicalCurlVec3C_retardedVectorPotential (μ₀ I₁ k : ℝ) {γ₁ : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) {r : Euclid3} (hr : r ∉ γ₁ '' Set.Icc 0 (2 * Real.pi)) :
    classicalCurlVec3C (retardedVectorPotential μ₀ I₁ k γ₁) r =
      ((μ₀ * I₁ / (4 * Real.pi) : ℝ) : ℂ) • ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        fluxKernelF k ‖r - γ₁ φ₁‖ • realToVec3C (cross3 (r - γ₁ φ₁) (deriv γ₁ φ₁)) := by
  have hF : ContDiffOn ℝ 1 (retardedKernel k) {q | q.1 ≠ q.2.1} :=
    (contDiffOn_retardedKernel k).of_le (WithTop.coe_le_coe.mpr le_top)
  have hrW : ∀ y : intervalDom, (r, loopJet γ₁ y) ∈ ({q | q.1 ≠ q.2.1} : Set _) :=
    fun y hEq ↦ hr ⟨y.1, y.2, hEq.symm⟩
  let c : ℝ := μ₀ * I₁ / (4 * Real.pi)
  have hfA := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (integrable_const (μ := intervalMeas) c) (continuous_loopJet hγ₁) isOpen_ne_fst_snd hF hrW
  have hintD : Integrable (fun y : intervalDom ↦
      c • fderiv ℝ (fun z ↦ retardedKernel k (z, loopJet γ₁ y)) r) intervalMeas :=
    TauCeti.integrable_smul_of_continuousOn (integrable_const c) (continuous_loopJet hγ₁)
      ((ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF)
        isOpen_ne_fst_snd).continuousOn) hrW
  rw [retardedVectorPotential_eq_integral, curlFromFDeriv_fderiv hfA.differentiableAt, hfA.fderiv,
    ← curlFromFDeriv.integral_comp_comm hintD]
  simp only [map_smul, integral_smul, c]; rw [real_smul_vec3C, intervalIntegral_eq_intervalMeas]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  have hne : r ≠ γ₁ y.1 := hrW y
  have hFd : DifferentiableAt ℝ (fun z ↦ retardedKernel k (z, loopJet γ₁ y)) r :=
    ((lsmulVec3C (realToVec3C (loopJet γ₁ y).2)).hasFDerivAt.comp r
      (hasFDerivAt_helmholtzGreen k hne)).differentiableAt
  rw [← curlFromFDeriv_fderiv hFd, show (fun z ↦ retardedKernel k (z, loopJet γ₁ y)) =
      fun z ↦ helmholtzGreen k ‖z - γ₁ y.1‖ • realToVec3C (deriv γ₁ y.1) from rfl,
    classicalCurlVec3C_helmholtzGreen_smul k hne, realToVec3C_cross3]

/-! ### Item 5: Stokes' theorem on flat circular disks (Eq. 4, first equality) -/

private lemma lagrange_cross_inner (e₁ e₂ a v : Euclid3) :
    ⟪a, e₁⟫_ℝ * ⟪v, e₂⟫_ℝ - ⟪a, e₂⟫_ℝ * ⟪v, e₁⟫_ℝ = ⟪cross3 e₁ e₂, cross3 a v⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Stokes' theorem equating flat-disk flux and double-contour mutual inductance. -/
theorem mutualInductanceDiskFlux_eq_mutualInductanceLoops (μ₀ k a₂ α : ℝ) (ha₂ : 0 < a₂)
    {γ₁ : ℝ → Euclid3} (hγ₁ : ContDiff ℝ 1 γ₁) (R e₁ e₂ : Euclid3)
    (hdisj : ∀ z ∈ Metric.closedBall (0 : ℂ) a₂,
      ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), R + z.re • e₁ + z.im • e₂ ≠ γ₁ φ₁) :
    mutualInductanceDiskFlux μ₀ k a₂ γ₁ (fun z ↦ R + z.re • e₁ + z.im • e₂) (cross3 e₁ e₂) =
      mutualInductanceLoops μ₀ k γ₁ (fun t ↦
        R + (circleMap 0 a₂ (t - α)).re • e₁ + (circleMap 0 a₂ (t - α)).im • e₂) := by
  let L : ℂ →L[ℝ] Euclid3 := Complex.reCLM.smulRight e₁ + Complex.imCLM.smulRight e₂
  let ι : ℂ → Euclid3 := fun z ↦ R + L z
  have hι_eq (z : ℂ) : ι z = R + z.re • e₁ + z.im • e₂ := by simp [ι, L, add_assoc]
  have hι_cd : ContDiff ℝ ∞ ι := contDiff_const.add L.contDiff
  let γ₂₀ : ℝ → Euclid3 := fun t ↦ ι (circleMap 0 a₂ t)
  have hγ₂₀_deriv (t : ℝ) : deriv γ₂₀ t = L (deriv (circleMap 0 a₂) t) :=
    ((L.hasFDerivAt.comp_hasDerivAt t (differentiable_circleMap 0 a₂ t).hasDerivAt).const_add
      R).deriv
  have hγ₂_deriv (t : ℝ) :
      deriv (fun s ↦ ι (circleMap 0 a₂ (s - α))) t = L (deriv (circleMap 0 a₂) (t - α)) := by
    have hc := (differentiable_circleMap 0 a₂ (t - α)).hasDerivAt.scomp t
      ((hasDerivAt_id t).sub_const α)
    rw [one_smul] at hc; exact ((L.hasFDerivAt.comp_hasDerivAt t hc).const_add R).deriv
  let hfun : ℝ → ℂ := fun t ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
    helmholtzGreen k ‖γ₂₀ t - γ₁ φ₁‖ * ((⟪deriv γ₁ φ₁, deriv γ₂₀ t⟫_ℝ : ℝ) : ℂ)
  rw [mutualInductanceDiskFlux_def, mutualInductanceLoops_def]; simp_rw [← hι_eq]
  rw [show (∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        helmholtzGreen k ‖ι (circleMap 0 a₂ (φ₂ - α)) - γ₁ φ₁‖ *
          ((⟪deriv γ₁ φ₁, deriv (fun s ↦ ι (circleMap 0 a₂ (s - α))) φ₂⟫_ℝ : ℝ) : ℂ)) =
      ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), hfun (φ₂ - α) from
      intervalIntegral.integral_congr fun φ₂ _ ↦ intervalIntegral.integral_congr fun φ₁ _ ↦
        by rw [hγ₂_deriv, hγ₂₀_deriv], intervalIntegral.integral_comp_sub_right hfun α,
    show 2 * Real.pi - α = (0 - α) + 2 * Real.pi by ring,
    Function.Periodic.intervalIntegral_add_eq (fun t ↦ by
      simp only [hfun, γ₂₀, periodic_circleMap 0 a₂ t, hγ₂₀_deriv, deriv_circleMap]) (0 - α) 0,
    zero_add]
  congr 1; dsimp only [hfun]
  let F₁ : ℂ × ℝ → ℂ := fun p ↦ fluxKernelF k ‖ι p.1 - γ₁ p.2‖ *
    ((⟪cross3 e₁ e₂, cross3 (ι p.1 - γ₁ p.2) (deriv γ₁ p.2)⟫_ℝ : ℝ) : ℂ)
  let F₂ : ℝ × ℝ → ℂ := fun p ↦ helmholtzGreen k ‖γ₂₀ p.1 - γ₁ p.2‖ *
    ((⟪deriv γ₁ p.2, deriv γ₂₀ p.1⟫_ℝ : ℝ) : ℂ)
  have hF₁_int : Integrable F₁ ((volume.restrict (Metric.ball (0 : ℂ) a₂)).prod
      (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hdiff : Continuous fun p : ℂ × ℝ ↦ ι p.1 - γ₁ p.2 :=
      (hι_cd.continuous.comp continuous_fst).sub (hγ₁.continuous.comp continuous_snd)
    have hnum : Continuous fun p : ℂ × ℝ ↦
        (Complex.I * (k : ℂ) * (‖ι p.1 - γ₁ p.2‖ : ℂ) - 1) *
          Complex.exp (Complex.I * (k : ℂ) * (‖ι p.1 - γ₁ p.2‖ : ℂ)) := by fun_prop
    have hfk : ContinuousOn (fun p : ℂ × ℝ ↦ fluxKernelF k ‖ι p.1 - γ₁ p.2‖)
        (Metric.closedBall (0 : ℂ) a₂ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      simp_rw [fluxKernelF_def]
      exact hnum.continuousOn.div ((Complex.continuous_ofReal.comp hdiff.norm).pow 3).continuousOn
        fun p (hp : p ∈ Metric.closedBall (0 : ℂ) a₂ ×ˢ Set.Icc 0 (2 * Real.pi)) ↦
          pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
            (sub_ne_zero.mpr (hι_eq p.1 ▸ hdisj p.1 hp.1 p.2 hp.2))))
    have hd : Continuous fun p : ℂ × ℝ ↦ deriv γ₁ p.2 :=
      (hγ₁.continuous_deriv le_rfl).comp continuous_snd
    have hcross : Continuous fun p : ℂ × ℝ ↦
        ⟪cross3 e₁ e₂, cross3 (ι p.1 - γ₁ p.2) (deriv γ₁ p.2)⟫_ℝ := by
      simp_rw [← lagrange_cross_inner]
      exact ((hdiff.inner continuous_const).mul (hd.inner continuous_const)).sub
        ((hdiff.inner continuous_const).mul (hd.inner continuous_const))
    rw [Measure.prod_restrict]
    exact ((hfk.mul (Complex.continuous_ofReal.comp hcross).continuousOn).integrableOn_compact
      ((isCompact_closedBall 0 a₂).prod isCompact_Icc)).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Set.Ioc_subset_Icc_self)
  have hF₂_int : Integrable F₂ ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
      (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hgk := continuousOn_helmholtzGreen_comp (k := k)
      (s := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi))
      ((hι_cd.continuous.comp (continuous_circleMap 0 a₂)).comp continuous_fst).continuousOn
      (hγ₁.continuous.comp continuous_snd).continuousOn fun p hp ↦ by
        simpa only [Function.comp_apply, hι_eq] using
          hdisj (circleMap 0 a₂ p.1) (circleMap_mem_closedBall 0 ha₂.le p.1) p.2 hp.2
    have h2 : Continuous fun p : ℝ × ℝ ↦ deriv γ₂₀ p.1 := by
      simp_rw [hγ₂₀_deriv]
      exact L.continuous.comp ((Complex.continuous_deriv_circleMap 0 a₂).comp continuous_fst)
    rw [Measure.prod_restrict]
    exact ((hgk.mul (Complex.continuous_ofReal.comp (((hγ₁.continuous_deriv le_rfl).comp
      continuous_snd).inner h2)).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  conv_lhs => rw [MeasureTheory.integral_integral_swap hF₁_int]
  conv_rhs => rw [MeasureTheory.integral_integral_swap hF₂_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ₁ hφ₁ ↦ ?_
  let y := γ₁ φ₁; let v := deriv γ₁ φ₁; let U : Set ℂ := {z : ℂ | ι z ≠ y}
  let P : ℂ → ℂ := fun z ↦ helmholtzGreen k ‖ι z - y‖ * ((⟪v, e₁⟫_ℝ : ℝ) : ℂ)
  let Q : ℂ → ℂ := fun z ↦ helmholtzGreen k ‖ι z - y‖ * ((⟪v, e₂⟫_ℝ : ℝ) : ℂ)
  have hclosedBall_sub : Metric.closedBall (0 : ℂ) a₂ ⊆ U :=
    fun z hz hEq ↦ hdisj z hz φ₁ (Set.Ioc_subset_Icc_self hφ₁) (hι_eq z ▸ hEq)
  have hker_cd : ContDiffOn ℝ 1 (fun z ↦ helmholtzGreen k ‖ι z - y‖) U :=
    contDiffOn_helmholtzGreen_comp (hι_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      contDiffOn_const fun z (hz : ι z ≠ y) ↦ hz
  have hgreen := (PaperLib.Green.green_ac_winding_banach (P := P) (Q := Q)
    (by positivity : (0 : ℝ) < 2 * Real.pi)
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 a₂ 0 (2 * Real.pi)) (by simp [circleMap])
    (isOpen_ne_fun hι_cd.continuous continuous_const)
    (by rintro z ⟨t, _, rfl⟩; exact hclosedBall_sub (circleMap_mem_closedBall 0 ha₂.le t))
    (hker_cd.mul contDiffOn_const) (hker_cd.mul contDiffOn_const) fun z hz ↦
      TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist ha₂.le
        (lt_of_not_ge fun hle ↦ hz (hclosedBall_sub (Metric.mem_closedBall.mpr hle)))).2.2
  have hcirc_eq : (∫ φ₂ in Set.Ioc 0 (2 * Real.pi), F₂ (φ₂, φ₁)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.vectorCirculationFun P Q (circleMap 0 a₂) t := by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [PaperLib.Green.vectorCirculationFun_apply, Complex.real_smul, Complex.real_smul]
      simp only [F₂, P, Q, γ₂₀, y, v, hγ₂₀_deriv, L, add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        inner_add_right, inner_smul_right]; push_cast; ring
  have hcurl_eq : ∀ z ∈ Metric.ball (0 : ℂ) a₂, PaperLib.Green.vectorCurl P Q z = F₁ (z, φ₁) := by
    intro z hz
    have hψ : HasFDerivAt (fun w ↦ helmholtzGreen k ‖ι w - y‖)
        ((fluxKernelF k ‖ι z - y‖ • (Complex.ofRealCLM.comp (innerSL ℝ (ι z - y)))).comp L) z :=
      (hasFDerivAt_helmholtzGreen k (hclosedBall_sub
        (Metric.ball_subset_closedBall hz))).comp z (L.hasFDerivAt.const_add R)
    rw [PaperLib.Green.vectorCurl_apply, (hψ.mul_const _).fderiv, (hψ.mul_const _).fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, show L 1 = e₁ by simp [L], show L Complex.I = e₂ by simp [L],
      smul_eq_mul]; dsimp only [F₁, y, v]
    rw [← lagrange_cross_inner e₁ e₂ (ι z - γ₁ φ₁) (deriv γ₁ φ₁)]; push_cast; ring
  have hww : (fun z ↦ TauCeti.Green.windingWeight (circleMap 0 a₂) 0 (2 * Real.pi) z •
        PaperLib.Green.vectorCurl P Q z) =
      (Metric.ball (0 : ℂ) a₂).indicator (PaperLib.Green.vectorCurl P Q) := by
    ext z; rw [TauCeti.Green.Examples.windingWeight_circleMap ha₂ z]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) a₂ <;> simp [hz]
  rw [hcirc_eq, hgreen, hww, setIntegral_indicator measurableSet_ball,
    Set.inter_eq_right.mpr (Metric.ball_subset_closedBall.trans hclosedBall_sub)]
  exact (setIntegral_congr_fun measurableSet_ball hcurl_eq).symm

/-- Stokes' theorem specialization for parallel circular loops. -/
theorem mutualInductanceDiskFlux_parallelDisk_eq (μ₀ k a₂ : ℝ) (ha₂ : 0 < a₂)
    {γ₁ : ℝ → Euclid3} (hγ₁ : ContDiff ℝ 1 γ₁) (R : Euclid3)
    (hdisj : ∀ z ∈ Metric.closedBall (0 : ℂ) a₂,
      ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), parallelDiskMap R z ≠ γ₁ φ₁) :
    mutualInductanceDiskFlux μ₀ k a₂ γ₁ (parallelDiskMap R) (euc3 0 0 1) =
      mutualInductanceLoops μ₀ k γ₁ (parallelLoop2 a₂ R) := by
  have hmap : (fun z : ℂ ↦ R + z.re • euc3 1 0 0 + z.im • euc3 0 1 0) = parallelDiskMap R := by
    ext z i; rw [parallelDiskMap_def, euc3_eq_basis_sum z.re z.im 0]; simp [add_assoc]
  have h := mutualInductanceDiskFlux_eq_mutualInductanceLoops μ₀ k a₂ 0 ha₂ hγ₁ R (euc3 1 0 0)
    (euc3 0 1 0) fun z hz φ₁ hφ₁ ↦ (congrFun hmap z).symm ▸ hdisj z hz φ₁ hφ₁
  rwa [show cross3 (euc3 1 0 0) (euc3 0 1 0) = euc3 0 0 1 by ext i; fin_cases i <;> simp, hmap,
    show (fun t : ℝ ↦ R + (circleMap 0 a₂ (t - 0)).re • euc3 1 0 0 +
      (circleMap 0 a₂ (t - 0)).im • euc3 0 1 0) = parallelLoop2 a₂ R by
      ext t i; rw [← parallelDiskMap_circleMap, ← hmap, sub_zero]] at h

/-- Stokes' theorem specialization for orthogonal circular loops. -/
theorem mutualInductanceDiskFlux_orthoDisk_eq (μ₀ k a₂ : ℝ) (ha₂ : 0 < a₂)
    {γ₁ : ℝ → Euclid3} (hγ₁ : ContDiff ℝ 1 γ₁) (R : Euclid3)
    (hdisj : ∀ z ∈ Metric.closedBall (0 : ℂ) a₂,
      ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), orthoDiskMap R z ≠ γ₁ φ₁) :
    mutualInductanceDiskFlux μ₀ k a₂ γ₁ (orthoDiskMap R) (euc3 1 0 0) =
      mutualInductanceLoops μ₀ k γ₁ (orthoLoop2 a₂ R) := by
  have hmap : (fun z : ℂ ↦ R + z.re • euc3 0 1 0 + z.im • euc3 0 0 1) = orthoDiskMap R := by
    ext z i; rw [orthoDiskMap_def, euc3_eq_basis_sum 0 z.re z.im]; simp [add_assoc]
  have h := mutualInductanceDiskFlux_eq_mutualInductanceLoops μ₀ k a₂ (Real.pi / 2) ha₂ hγ₁ R
    (euc3 0 1 0) (euc3 0 0 1) fun z hz φ₁ hφ₁ ↦ (congrFun hmap z).symm ▸ hdisj z hz φ₁ hφ₁
  rwa [show cross3 (euc3 0 1 0) (euc3 0 0 1) = euc3 1 0 0 by ext i; fin_cases i <;> simp, hmap,
    show (fun t : ℝ ↦ R + (circleMap 0 a₂ (t - Real.pi / 2)).re • euc3 0 1 0 +
      (circleMap 0 a₂ (t - Real.pi / 2)).im • euc3 0 0 1) = orthoLoop2 a₂ R by
      ext t i; rw [← orthoDiskMap_circleMap, ← hmap]] at h

/-! ### Item 6: Closed-form Taylor sum and asymptotic expansion of $f(r)$ (Eq. 6) -/

/-- Exact exponential `HasSum` representation of `fluxKernelTaylorSum` when `Rvec ≠ 0`. -/
theorem hasSum_fluxKernelTaylorSum (k : ℝ) {Rvec : Euclid3} (hR : Rvec ≠ 0) (dr : Euclid3) :
    HasSum (fun n : ℕ ↦ ((Complex.I * (k : ℂ)) ^ (n + 2) / ((n + 1).factorial : ℂ) /
        (‖Rvec‖ : ℂ) ^ (n + 1)) * (⟪Rvec, dr⟫_ℝ : ℂ) ^ (n + 1))
      (Complex.I * (k : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (⟪‖Rvec‖⁻¹ • Rvec, dr⟫_ℝ : ℂ)) - 1)) := by
  let w : ℂ := Complex.I * (k : ℂ) * (⟪‖Rvec‖⁻¹ • Rvec, dr⟫_ℝ : ℂ)
  have hexp : HasSum (fun m : ℕ ↦ w ^ m / (m.factorial : ℂ)) (Complex.exp w) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w
  have hshift := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ w ^ m / (m.factorial : ℂ)) 1).2 hexp
  rw [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one] at hshift
  refine (hshift.mul_left (Complex.I * (k : ℂ))).congr_fun fun n ↦ ?_
  have hin : (⟪‖Rvec‖⁻¹ • Rvec, dr⟫_ℝ : ℂ) = (⟪Rvec, dr⟫_ℝ : ℂ) / (‖Rvec‖ : ℂ) := by
    rw [inner_smul_left, conj_trivial, Complex.ofReal_mul, Complex.ofReal_inv]; ring
  simp only [w, hin, mul_pow, div_pow]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hR)]; ring

/-- Closed-form evaluation of `fluxKernelTaylorSum` for nonzero `Rvec`. -/
theorem fluxKernelTaylorSum_eq (k : ℝ) {Rvec : Euclid3} (hR : Rvec ≠ 0) (dr : Euclid3) :
    fluxKernelTaylorSum k Rvec dr = Complex.I * (k : ℂ) *
      (Complex.exp (Complex.I * (k : ℂ) * (⟪‖Rvec‖⁻¹ • Rvec, dr⟫_ℝ : ℂ)) - 1) :=
  fluxKernelTaylorSum_def k Rvec dr ▸ (hasSum_fluxKernelTaylorSum k hR dr).tsum_eq

private lemma norm_cexp_I_mul (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
private lemma norm_cexp_I_mul_sub_cexp_I_mul_le (k θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (θ₁ : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (θ₂ : ℂ))‖ ≤ |k| * |θ₁ - θ₂| := by
  have hf (t : ℝ) := ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp
  simpa [← mul_assoc, Complex.ofReal_mul, Real.norm_eq_abs, one_mul, ← mul_sub, abs_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1) (x := k * θ₂) (y := k * θ₁)
      (fun t _ ↦ (hf t).differentiableAt)
      (fun t _ ↦ by rw [(hf t).deriv, norm_mul, norm_cexp_I_mul]; simp) trivial trivial

/-- Uniform `O(R⁻³)` remainder bound for the Taylor expansion of `fluxKernelF` around `R • Rhat`
for unit vectors `‖Rhat‖ = 1` and displacements `‖dr‖ ≤ M` with `2 * M ≤ R`. -/
theorem norm_fluxKernelF_expansion_sub_le (k : ℝ) {M R : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R)
    (hRM : 2 * M ≤ R) {Rhat dr : Euclid3} (hRhat : ‖Rhat‖ = 1) (hdr : ‖dr‖ ≤ M) :
    ‖fluxKernelF k ‖R • Rhat + dr‖ -
      ((1 - Complex.I * (k : ℂ) * (R : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        (fluxKernelQuasistatic ‖R • Rhat + dr‖ : ℂ) +
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ) ^ 2 *
          fluxKernelTaylorSum k (R • Rhat) dr)‖ ≤
      (8 * k ^ 2 * M ^ 2 + 84 * |k| * M + 16) / R ^ 3 := by
  set r : ℝ := ‖R • Rhat + dr‖; set d : ℝ := ⟪Rhat, dr⟫_ℝ
  let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hne (t : ℝ) : ‖e t‖ = 1 := by
    simpa [e, mul_assoc, Complex.ofReal_mul] using norm_cexp_I_mul (k * t)
  set c₀ := Complex.I * (k : ℂ) * e R
  have hnormRR : ‖R • Rhat‖ = R := by
    rw [norm_smul, hRhat, mul_one, Real.norm_of_nonneg hR_pos.le]
  have htay : fluxKernelTaylorSum k (R • Rhat) dr = Complex.I * (k : ℂ) * (e d - 1) := by
    have hRv : R • Rhat ≠ 0 := smul_ne_zero hR_pos.ne' (norm_ne_zero_iff.mp (by simp [hRhat]))
    rw [fluxKernelTaylorSum_eq k hRv dr, hnormRR, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
  have hd_le : |d| ≤ ‖dr‖ := (abs_real_inner_le_norm Rhat dr).trans (by rw [hRhat, one_mul])
  have hr_lo : R / 2 ≤ r := by linarith [norm_sub_norm_le (R • Rhat) (-dr), norm_neg dr,
    hnormRR, show ‖R • Rhat - -dr‖ = r by simp [r, sub_neg_eq_add]]
  have hr_hi : r ≤ 3 * R / 2 := by linarith [norm_add_le (R • Rhat) dr, hnormRR]
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hR_pos) hr_lo
  have hr_sub_R : |r - R| ≤ M := by
    simpa [r, hnormRR] using
      (abs_norm_sub_norm_le (R • Rhat + dr) (R • Rhat)).trans (by simpa using hdr)
  have hr_sub_Rd : |r - (R + d)| ≤ M ^ 2 / R := by
    have hsum_ge : R ≤ r + (R + d) := by linarith [(abs_le.mp (hd_le.trans hdr)).1]
    have hdiff_sq : (r - (R + d)) * (r + (R + d)) = ‖dr‖ ^ 2 - d ^ 2 := by
      rw [show (r - (R + d)) * (r + (R + d)) = r ^ 2 - (R + d) ^ 2 by ring]; dsimp only [r, d]
      rw [norm_add_sq_real, hnormRR, real_inner_smul_left]; ring
    have hnn : 0 ≤ r - (R + d) := nonneg_of_mul_nonneg_left (hdiff_sq.symm ▸ sub_nonneg.mpr
      (sq_abs d ▸ pow_le_pow_left₀ (abs_nonneg d) hd_le 2)) (lt_of_lt_of_le hR_pos hsum_ge)
    rw [abs_of_nonneg hnn, le_div_iff₀ hR_pos]; linarith [mul_le_mul_of_nonneg_left hsum_ge hnn,
      pow_le_pow_left₀ (norm_nonneg dr) hdr 2, sq_nonneg d]
  have hr3_ge : R ^ 3 / 8 ≤ r ^ 3 := by linarith [pow_le_pow_left₀ (half_pos hR_pos).le hr_lo 3]
  have hinv_diff : |R / r ^ 3 - 1 / R ^ 2| ≤ 38 * M / R ^ 3 := by
    rw [show R / r ^ 3 - 1 / R ^ 2 = (R - r) * (R ^ 2 + R * r + r ^ 2) / (r ^ 3 * R ^ 2) by
        field_simp [hr_pos.ne', hR_pos.ne']; ring, abs_div, abs_mul, abs_of_pos (by positivity :
        0 < R ^ 2 + R * r + r ^ 2), abs_of_pos (by positivity : 0 < r ^ 3 * R ^ 2), show
        38 * M / R ^ 3 = (M * (19 / 4 * R ^ 2)) / (R ^ 5 / 8) by field_simp [hR_pos.ne']; ring]
    exact div_le_div₀ (by positivity) (mul_le_mul (by simpa only [abs_sub_comm] using hr_sub_R)
      (by nlinarith [hr_hi, hR_pos.le, hr_pos.le]) (by positivity) hM) (by positivity)
      (by nlinarith [hr3_ge, sq_nonneg R])
  have hsplit : fluxKernelF k r - ((1 - Complex.I * (k : ℂ) * (R : ℂ)) * e R *
        (fluxKernelQuasistatic r : ℂ) + e R / (R : ℂ) ^ 2 * fluxKernelTaylorSum k (R • Rhat) dr) =
      c₀ * (((R / r ^ 3 : ℝ) : ℂ) * (e (r - R) - e d)) +
        c₀ * (((R / r ^ 3 - 1 / R ^ 2 : ℝ) : ℂ) * (e d - 1)) +
        (Complex.I * (k : ℂ) * ((r - R : ℝ) : ℂ) * e r - (e r - e R)) / (r : ℂ) ^ 3 := by
    have her_eq : Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) = e R * e (r - R) := by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [fluxKernelF_def, fluxKernelQuasistatic_def, htay, her_eq,
      show e r = e R * e (r - R) from her_eq]; dsimp only [c₀, e]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', Complex.ofReal_ne_zero.mpr hR_pos.ne']
    ring
  have hc₀ : ‖c₀‖ = |k| := by dsimp only [c₀]; simp [hne R]
  have hb1 : ‖c₀ * (((R / r ^ 3 : ℝ) : ℂ) * (e (r - R) - e d))‖ ≤ 8 * k ^ 2 * M ^ 2 / R ^ 3 := by
    have hcexp : ‖e (r - R) - e d‖ ≤ |k| * (M ^ 2 / R) :=
      (norm_cexp_I_mul_sub_cexp_I_mul_le k (r - R) d).trans
        (mul_le_mul_of_nonneg_left (by rw [sub_sub]; exact hr_sub_Rd) (abs_nonneg k))
    have hinv : R / r ^ 3 ≤ 8 / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [hr3_ge]
    rw [norm_mul, hc₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show 8 * k ^ 2 * M ^ 2 / R ^ 3 = |k| * ((8 / R ^ 2) * (|k| * (M ^ 2 / R))) by
        rw [← sq_abs k]; ring]; gcongr
  have hb2 : ‖c₀ * (((R / r ^ 3 - 1 / R ^ 2 : ℝ) : ℂ) * (e d - 1))‖ ≤ 76 * |k| * M / R ^ 3 := by
    have hed1 : ‖e d - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hne d]; norm_num)
    rw [norm_mul, hc₀, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 76 * |k| * M / R ^ 3 = |k| * ((38 * M / R ^ 3) * 2) by ring]; gcongr
  have hb3 : ‖(Complex.I * (k : ℂ) * ((r - R : ℝ) : ℂ) * e r - (e r - e R)) / (r : ℂ) ^ 3‖ ≤
      (8 * |k| * M + 16) / R ^ 3 := by
    have h1 : ‖Complex.I * (k : ℂ) * ((r - R : ℝ) : ℂ) * e r‖ = |k| * |r - R| := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hne r,
        mul_one]
    have h2 : ‖e r - e R‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hne r, hne R]; norm_num)
    have hnum := (norm_sub_le _ _).trans
      (add_le_add (h1 ▸ mul_le_mul_of_nonneg_left hr_sub_R (abs_nonneg k)) h2)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hr3_ge).trans_eq (by ring))
  rw [hsplit]; exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring))

/-- Exact `O(R⁻³)` bound for the `fluxKernelF` expansion. -/
theorem fluxKernelF_expansion_isBigO (k : ℝ) {Rhat : Euclid3} (hRhat : ‖Rhat‖ = 1)
    (dr : Euclid3) :
    (fun R : ℝ ↦ fluxKernelF k ‖R • Rhat + dr‖ -
      ((1 - Complex.I * (k : ℂ) * (R : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        (fluxKernelQuasistatic ‖R • Rhat + dr‖ : ℂ) +
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ) ^ 2 *
          fluxKernelTaylorSum k (R • Rhat) dr))
      =O[Filter.atTop] (fun R : ℝ ↦ (R ^ 3)⁻¹) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨8 * k ^ 2 * ‖dr‖ ^ 2 + 84 * |k| * ‖dr‖ + 16, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (max 0 (2 * ‖dr‖))] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hR_pos.le 3)), ← div_eq_mul_inv]
  exact norm_fluxKernelF_expansion_sub_le k (norm_nonneg dr)
    hR_pos ((le_max_right 0 _).trans hR.le) hRhat le_rfl

/-- Exact `o(R⁻²)` asymptotic expansion of `fluxKernelF` around `R`. -/
theorem fluxKernelF_expansion_isLittleO (k : ℝ) {Rhat : Euclid3} (hRhat : ‖Rhat‖ = 1)
    (dr : Euclid3) :
    (fun R : ℝ ↦ fluxKernelF k ‖R • Rhat + dr‖ -
      ((1 - Complex.I * (k : ℂ) * (R : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        (fluxKernelQuasistatic ‖R • Rhat + dr‖ : ℂ) +
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ) ^ 2 *
          fluxKernelTaylorSum k (R • Rhat) dr))
      =o[Filter.atTop] (fun R : ℝ ↦ (R ^ 2)⁻¹) := by
  refine (fluxKernelF_expansion_isBigO k hRhat dr).trans_isLittleO
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Filter.eventually_gt_atTop (max 0 c⁻¹)] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (R ^ 3)⁻¹ = R⁻¹ * (R ^ 2)⁻¹ by field_simp [hR_pos.ne']]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_comm₀ hR_pos hc).mpr (lt_of_le_of_lt (le_max_right _ _) hR).le) (by positivity)

end Papers.arxiv_2609_14322

end
