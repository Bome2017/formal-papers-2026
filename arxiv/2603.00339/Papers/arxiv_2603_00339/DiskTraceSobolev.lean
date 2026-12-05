module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import Papers.arxiv_2603_00339.PeriodicSobolev
public import Papers.arxiv_2603_00339.LipschitzTraceEmbedding
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
import PaperLib.Analysis.EllipticBoundarySystems.ShearChart
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Disk Boundary Trace Sobolev Embedding (`H^{1/2}(S(0, 1)) ↪ L^p(S(0, 1))`)

This module formalizes Section 2, Proposition 2.1 (`\label{th:ineg-sob1}`, `\eqref{in-12}`,
`\eqref{in-13}`) and Remark 2.1 (`\label{rem21}`) of Benameur, Elhechmi, and Benhenda
(`arXiv:2603.00339`).

## Main results

- `traceToLp2Pi`, `traceToLp2Pi_apply_ae`, `norm_traceToLp2Pi`,
  `eLpNorm_diskSurfaceMeasure_eq_traceToLp2Pi`: continuous real-linear pullback of
  `L²(S(0, 1), σ)` along `circleParam` into `L²_{2π}`.
- `summable_diskTrace_half_sobolev`, `diskTraceToH12`, `norm_diskTraceToH12_le_w1p`,
  `norm_diskTraceToH12_le_quot`, `boundaryTraceToH12L`: direct polar-coordinate `H^{1/2}`
  Fourier bound for the disk boundary trace, factoring through the quotient space
  `TauCeti.PDE.BoundaryTraceSpace unitDisk` with operator norm at most `1`.
- `diskSobC1`, `diskSobC2`, `curlyC`, `lambdaConst`, `lambdaConstGeThree`: explicit universal
  embedding constants.
- `disk_trace_Lp_embedding`, `diskH12ToLpL`, `opNorm_diskH12ToLpL_le`: Proposition 2.1,
  continuous embedding `H^{1/2}(S(0, 1)) ↪ L^p(S(0, 1))` for all `2 ≤ p < ∞` with explicit
  constant `lambdaConst p`.
- `disk_trace_Lp_embedding_ge_three`: Remark 2.1(1), simplified embedding constant
  `lambdaConstGeThree p` for all `3 ≤ p < ∞`.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology Gradient ContDiff InnerProductSpace Distributions

namespace Papers.arxiv_2603_00339

local instance instFactTwoPiPosDisk : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 0: Real normed-space structure on `PeriodicSobolev2Pi` -/

section RealScalarStructure

private lemma real_smul_lp2Pi (r : ℝ) (f : Lp2Pi 2) : (r : ℂ) • f = r • f :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_smul (r : ℂ) f, Lp.coeFn_smul r f] with t h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

instance (s : ℝ) : SMul ℝ (PeriodicSobolev2Pi s) := ⟨fun r f ↦ (r : ℂ) • f⟩

@[simp]
theorem PeriodicSobolev2Pi.toLp_real_smul {s : ℝ} (r : ℝ) (f : PeriodicSobolev2Pi s) :
    (r • f).toLp = (r : ℂ) • f.toLp := (rfl)

instance (s : ℝ) : Module ℝ (PeriodicSobolev2Pi s) :=
  (PeriodicSobolev2Pi.toLp_injective s).module ℝ
    ⟨⟨PeriodicSobolev2Pi.toLp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun r f ↦ by
      change ((r : ℂ) • f).toLp = r • f.toLp
      rw [PeriodicSobolev2Pi.toLp_smul, real_smul_lp2Pi])

instance (s : ℝ) : NormedSpace ℝ (PeriodicSobolev2Pi s) where
  norm_smul_le r f := by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖
    rw [norm_smul, Complex.norm_real]

end RealScalarStructure

/-! ### Part 1: Pullback `L²(S(0, 1), σ) →L[ℝ] L²_{2π}` and Polar-Coordinate `H^{1/2}` Bound -/

section TraceToLp2Pi

private lemma ae_comp_circleParam {p : EuclideanSpace ℝ (Fin 2) → Prop}
    (hp : ∀ᵐ x ∂diskSurfaceMeasure, p x) :
    ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)), p (circleParam t) := by
  have hc_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  rw [diskSurfaceMeasure_eq_map_haarAddCircle] at hp
  have h1 := ae_of_ae_map measurable_circleParam.aemeasurable hp
  exact ((Measure.absolutelyContinuous_smul hc_ne).ae_eq (by
    filter_upwards [h1] with t ht
    exact propext ⟨fun _ ↦ ht, fun _ ↦ trivial⟩)).mono fun t ht ↦ by
    have : True = p (circleParam t) := ht
    exact this ▸ trivial

private lemma eLpNorm_two_comp_circleParam (f : MeasureTheory.Lp ℝ 2 diskSurfaceMeasure) :
    MeasureTheory.eLpNorm (fun t : AddCircle (2 * Real.pi) ↦ (f (circleParam t) : ℂ)) 2
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
        MeasureTheory.eLpNorm (f : EuclideanSpace ℝ (Fin 2) → ℝ) 2 diskSurfaceMeasure := by
  have h := eLpNorm_comp_circleParam (Lp.aestronglyMeasurable f) (by norm_num : (0 : ℝ) < 2)
  rw [ENNReal.ofReal_ofNat, ← Real.sqrt_eq_rpow] at h
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le),
    inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]

private lemma memLp_two_comp_circleParam (f : MeasureTheory.Lp ℝ 2 diskSurfaceMeasure) :
    MemLp (fun t : AddCircle (2 * Real.pi) ↦ (f (circleParam t) : ℂ)) 2
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  rw [memLp_iff, eLpNorm_two_comp_circleParam]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)

/-- Continuous real-linear pullback of `L²(S(0, 1), σ)` along `circleParam` into `L²_{2π}`. -/
def traceToLp2Pi : MeasureTheory.Lp ℝ 2 diskSurfaceMeasure →L[ℝ] Lp2Pi 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_two_comp_circleParam f).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_two_comp_circleParam (f + g)),
          Lp.coeFn_add ((memLp_two_comp_circleParam f).toLp _)
            ((memLp_two_comp_circleParam g).toLp _),
          MemLp.coeFn_toLp (memLp_two_comp_circleParam f),
          MemLp.coeFn_toLp (memLp_two_comp_circleParam g),
          ae_comp_circleParam (Lp.coeFn_add f g)] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, Complex.ofReal_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_two_comp_circleParam (c • f)),
          Lp.coeFn_smul c ((memLp_two_comp_circleParam f).toLp _),
          MemLp.coeFn_toLp (memLp_two_comp_circleParam f),
          ae_comp_circleParam (Lp.coeFn_smul c f)] with t h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_mul] }
    (Real.sqrt (2 * Real.pi))⁻¹
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_two_comp_circleParam f)),
        eLpNorm_two_comp_circleParam, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))])

/-- Almost-everywhere evaluation of `traceToLp2Pi`. -/
theorem traceToLp2Pi_apply_ae (f : MeasureTheory.Lp ℝ 2 diskSurfaceMeasure) :
    ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)),
      (traceToLp2Pi f : AddCircle (2 * Real.pi) → ℂ) t = (f (circleParam t) : ℂ) :=
  MemLp.coeFn_toLp (memLp_two_comp_circleParam f)

/-- Exact `L²` norm scaling of `traceToLp2Pi`. -/
theorem norm_traceToLp2Pi (f : MeasureTheory.Lp ℝ 2 diskSurfaceMeasure) :
    ‖traceToLp2Pi f‖ = (Real.sqrt (2 * Real.pi))⁻¹ * ‖f‖ := by
  change ‖(memLp_two_comp_circleParam f).toLp _‖ = _
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_two_comp_circleParam f)),
    eLpNorm_two_comp_circleParam, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- Exact `L^p` seminorm transfer between `diskSurfaceMeasure` and `traceToLp2Pi`. -/
theorem eLpNorm_diskSurfaceMeasure_eq_traceToLp2Pi
    (f : MeasureTheory.Lp ℝ 2 diskSurfaceMeasure) {p : ℝ} (hp : 0 < p) :
    MeasureTheory.eLpNorm (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ENNReal.ofReal p)
        diskSurfaceMeasure =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p)) *
        MeasureTheory.eLpNorm (traceToLp2Pi f : AddCircle (2 * Real.pi) → ℂ)
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  have hae : (fun t : AddCircle (2 * Real.pi) ↦ (f (circleParam t) : ℂ)) =ᵐ[
      AddCircle.haarAddCircle (T := 2 * Real.pi)]
      (traceToLp2Pi f : AddCircle (2 * Real.pi) → ℂ) :=
    Filter.EventuallyEq.symm (traceToLp2Pi_apply_ae f)
  rw [eLpNorm_comp_circleParam (Lp.aestronglyMeasurable f) hp, eLpNorm_congr_ae hae]

end TraceToLp2Pi

section PolarFourierBound

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∑ i ∈ s, ∫ x in a..b, f i x = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    simp_rw [Finset.sum_insert hk]
    exact (intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t))
      (intervalIntegrable_finset_sum t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).symm

private def mkContinuousBound {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (C : ℝ) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) : E →L[ℝ] F :=
  L.mkContinuous C h

private lemma mkContinuousBound_norm_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) :
    ‖mkContinuousBound L C h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le L hC h

private def circleParamPerp (t : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(circleParam t 1), circleParam t 0]

private lemma circleParamPerp_coe (t : ℝ) :
    circleParamPerp (t : AddCircle (2 * Real.pi)) =
      WithLp.toLp 2 ![-Real.sin t, Real.cos t] := by
  ext i
  fin_cases i <;> simp [circleParamPerp]

private lemma continuous_circleParamPerp : Continuous circleParamPerp := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have heq : circleParamPerp = fun t ↦ (-(circleParam t 1)) • e0 + (circleParam t 0) • e1 := by
    ext t i; fin_cases i <;> simp [circleParamPerp, e0, e1]
  rw [heq]
  exact (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_circleParam).neg.smul
    continuous_const).add
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_circleParam).smul
      continuous_const)

private lemma norm_circleParamPerp (t : AddCircle (2 * Real.pi)) : ‖circleParamPerp t‖ = 1 := by
  have h1 : ‖circleParam t‖ ^ 2 = 1 := by rw [norm_circleParam t, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  have h2 : ‖circleParamPerp t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [circleParamPerp, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    simp only [Real.norm_eq_abs, sq_abs] at h1
    linarith
  nlinarith [norm_nonneg (circleParamPerp t)]

private lemma inner_circleParam_sq_add_perp_sq (v : EuclideanSpace ℝ (Fin 2))
    (t : AddCircle (2 * Real.pi)) :
    ⟪v, circleParam t⟫_ℝ ^ 2 + ⟪v, circleParamPerp t⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ‖circleParam t‖ ^ 2 = 1 := by rw [norm_circleParam t, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, circleParamPerp, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith

private lemma hasDerivAt_circleParam_real (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ circleParam (s : AddCircle (2 * Real.pi)))
      (circleParamPerp (t : AddCircle (2 * Real.pi))) t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hfun : (fun s : ℝ ↦ circleParam (s : AddCircle (2 * Real.pi))) =
      fun s : ℝ ↦ Real.cos s • e0 + Real.sin s • e1 := by
    ext s i; rw [circleParam_coe]; fin_cases i <;> simp [e0, e1]
  have hperp : circleParamPerp (t : AddCircle (2 * Real.pi)) =
      (-Real.sin t) • e0 + Real.cos t • e1 := by
    ext i; rw [circleParamPerp_coe]; fin_cases i <;> simp [e0, e1]
  rw [hfun, hperp]
  exact ((Real.hasDerivAt_cos t).smul_const e0).add ((Real.hasDerivAt_sin t).smul_const e1)

private lemma hasDerivAt_radial (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (t : AddCircle (2 * Real.pi)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (s • circleParam t))
      ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ r := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hlin : HasDerivAt (fun s : ℝ ↦ s • circleParam t) ((1 : ℝ) • circleParam t) r :=
    (hasDerivAt_id r).smul_const (circleParam t)
  rw [one_smul] at hlin
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt r hlin
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  exact hcomp

private lemma hasDerivAt_angular (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (r • circleParam (s : AddCircle (2 * Real.pi))))
      (r * ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (r • circleParam (t : AddCircle (2 * Real.pi))),
        circleParamPerp (t : AddCircle (2 * Real.pi))⟫_ℝ) t := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (r • circleParam (t : AddCircle (2 * Real.pi))) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_circleParam_real t).const_smul r)
  rw [map_smul, smul_eq_mul] at hcomp
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  exact hcomp

private lemma continuous_gradient_testFun (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Continuous (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
    (φ.contDiff.continuous_fderiv (by simp))

private lemma exists_norm_gradient_bound (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤ M := by
  have hsupp : HasCompactSupport (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  obtain ⟨C, hC⟩ := (continuous_gradient_testFun φ).bounded_above_of_compact_support hsupp
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

private lemma continuous_fourierCoeff_param (k : ℤ) {G : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hG : Continuous (Function.uncurry G)) {M : ℝ} (hM : ∀ r t, |G r t| ≤ M) :
    Continuous (fun r : ℝ ↦ fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (G r t : ℂ)) k) := by
  have hGr : ∀ r, Continuous (G r) := fun r ↦ hG.comp (continuous_const.prodMk continuous_id)
  have hGt : ∀ t, Continuous (fun r ↦ G r t) := fun t ↦
    hG.comp (continuous_id.prodMk continuous_const)
  refine MeasureTheory.continuous_of_dominated
    (F := fun r t ↦ fourier (T := 2 * Real.pi) (-k) t • (G r t : ℂ)) (bound := fun _ ↦ M)
    (fun r ↦ ((fourier (-k)).continuous.smul
      (Complex.continuous_ofReal.comp (hGr r))).aestronglyMeasurable)
    (fun r ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hM r t)
    (integrable_const M)
    (Filter.Eventually.of_forall fun t ↦
      (Complex.continuous_ofReal.comp (hGt t)).const_smul (fourier (T := 2 * Real.pi) (-k) t))

private lemma bessel_finset_continuous (g : AddCircle (2 * Real.pi) → ℂ) (hg : Continuous g)
    (F : Finset ℤ) :
    ∑ k ∈ F, ‖fourierCoeff g k‖ ^ 2 ≤
      ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hmem : MemLp g 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    MemLp.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun t ↦ hC t (mem_univ t))
  let f : Lp2Pi 2 := hmem.toLp g
  have hparseval := hasSum_sq_fourierCoeff_lp2Pi f
  have hcoeff : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k := fun k ↦
    congr_fun (fourierCoeff_congr_ae (MemLp.coeFn_toLp hmem)) k
  have hsum_le : ∑ k ∈ F, ‖fourierCoeff f k‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    (hparseval.summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)).trans_eq hparseval.tsum_eq
  have hnorm_sq : ‖f‖ ^ 2 =
      ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hre := congr_arg Complex.re (L2.inner_def (μ := AddCircle.haarAddCircle) f f)
    have hself : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
    rw [hself] at hre
    rw [hre]
    change Complex.reCLM (∫ a : AddCircle (2 * Real.pi), ⟪f a, f a⟫_ℂ ∂AddCircle.haarAddCircle) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with t ht
    change (⟪f t, f t⟫_ℂ).re = ‖g t‖ ^ 2
    rw [ht]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (g t)
  simpa only [hcoeff, hnorm_sq] using hsum_le

private lemma testFun_restrict_w1p_norm_sq (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    let u := TauCeti.W1p.restrictL (le_top : unitDisk ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    ‖TauCeti.W1p.value u‖ ^ 2 = ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2 ∧
    ‖TauCeti.W1p.gradient u‖ ^ 2 =
      ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
  intro u
  have hval_ae : TauCeti.W1p.value u =ᵐ[volume.restrict (unitDisk : Set _)]
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hgrad_ae : TauCeti.W1p.gradient u =ᵐ[volume.restrict (unitDisk : Set _)]
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae le_top _).trans
      (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ))
  constructor
  · have h := L2.inner_def (𝕜 := ℝ) (TauCeti.W1p.value u) (TauCeti.W1p.value u)
    rw [real_inner_self_eq_norm_sq] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  · have h := L2.inner_def (𝕜 := ℝ) (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient u)
    rw [real_inner_self_eq_norm_sq] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq]

private lemma mode_zero_bound_testFun (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) 0‖ ^ 2 ≤
      (3 / (2 * Real.pi)) * (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2) +
        (1 / (2 * Real.pi)) *
          (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
            ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) := by
  let g : AddCircle (2 * Real.pi) → ℂ := fun t ↦ (φ (circleParam t) : ℂ)
  have h0_le : ‖fourierCoeff g 0‖ ^ 2 ≤
      ∫ t : AddCircle (2 * Real.pi), (φ (circleParam t)) ^ 2
        ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hb := bessel_finset_continuous g
      (Complex.continuous_ofReal.comp (φ.contDiff.continuous.comp continuous_circleParam)) {0}
    simpa only [Finset.sum_singleton, g, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hb
  let F : ℝ → AddCircle (2 * Real.pi) → ℝ := fun r t ↦
    r * (3 * (φ (r • circleParam t)) ^ 2 +
      ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t)‖ ^ 2)
  have hF_cont : Continuous (Function.uncurry F) := by
    have hsmul : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ p.1 • circleParam p.2) :=
      continuous_fst.smul (continuous_circleParam.comp continuous_snd)
    exact continuous_fst.mul ((continuous_const.mul ((φ.contDiff.continuous.comp hsmul).pow 2)).add
      (((continuous_gradient_testFun φ).comp hsmul).norm.pow 2))
  have hpt : ∀ t : AddCircle (2 * Real.pi), (φ (circleParam t)) ^ 2 ≤ ∫ r in (0 : ℝ)..1, F r t := by
    intro t
    let h : ℝ → ℝ := fun r ↦ r ^ 2 * (φ (r • circleParam t)) ^ 2
    let h' : ℝ → ℝ := fun r ↦
      2 * r * (φ (r • circleParam t)) ^ 2 +
        2 * r ^ 2 * φ (r • circleParam t) *
          ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' r) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have h2 : HasDerivAt (fun s : ℝ ↦ (φ (s • circleParam t)) ^ 2)
          (2 * φ (r • circleParam t) *
            ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ) r := by
        convert (hasDerivAt_radial φ t r).pow 2 using 1; ring
      convert h1.mul h2 using 1; dsimp only [h']; ring
    have hh'_cont : Continuous h' := by
      have hsmul : Continuous (fun r : ℝ ↦ r • circleParam t) :=
        continuous_id.smul continuous_const
      exact ((continuous_const.mul continuous_id).mul
        ((φ.contDiff.continuous.comp hsmul).pow 2)).add
        (((continuous_const.mul (continuous_id.pow 2)).mul
          (φ.contDiff.continuous.comp hsmul)).mul
          (((continuous_gradient_testFun φ).comp hsmul).inner continuous_const))
    have hftc : ∫ r in (0 : ℝ)..1, h' r = (φ (circleParam t)) ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hh'_cont.intervalIntegrable 0 1)]
      simp [h]
    rw [← hftc]
    refine intervalIntegral.integral_mono_on zero_le_one (hh'_cont.intervalIntegrable 0 1)
      ((hF_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1) fun r hr ↦ ?_
    have hcs : |⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ| ≤
        ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t)‖ := by
      simpa only [norm_circleParam t, mul_one] using
        abs_real_inner_le_norm (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t))
          (circleParam t)
    set a := φ (r • circleParam t)
    set b := ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ
    set gn := ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t)‖
    have hb2 : b ^ 2 ≤ gn ^ 2 := by
      simpa only [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg b) hcs
    have h2ab : 2 * r * a * b ≤ a ^ 2 + gn ^ 2 := by
      have h1 : 2 * r * a * b ≤ a ^ 2 + (r * b) ^ 2 := by nlinarith [sq_nonneg (a - r * b)]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      have h2 : (r * b) ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
      linarith
    dsimp only [h', F]; nlinarith [hr.1]
  have hint_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      hF_cont.continuousOn
    have : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    refine Integrable.mono' (integrable_const C) hF_cont.aestronglyMeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact hC p ⟨Set.Ioo_subset_Icc_self hp, Set.mem_univ _⟩
  have hF_ioo : (fun t : AddCircle (2 * Real.pi) ↦ ∫ r in (0 : ℝ)..1, F r t) =
      fun t ↦ ∫ r in Set.Ioo (0 : ℝ) 1, F r t := by
    ext t; rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hint_le : ∫ t : AddCircle (2 * Real.pi), (φ (circleParam t)) ^ 2
        ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤
      ∫ r in Set.Ioo (0 : ℝ) 1,
        ∫ t : AddCircle (2 * Real.pi), F r t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hlhs : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t)) ^ 2)
        (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      ((φ.contDiff.continuous.comp continuous_circleParam).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrhs : Integrable (fun t : AddCircle (2 * Real.pi) ↦ ∫ r in (0 : ℝ)..1, F r t)
        (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
      rw [hF_ioo]; exact hint_prod.integral_prod_right
    refine (integral_mono hlhs hrhs hpt).trans_eq ?_
    rw [hF_ioo]; exact (integral_integral_swap hint_prod).symm
  have hball : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := isCompact_closedBall 0 1
  have hsub : (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 1 := by
    rw [unitDisk_coe]; exact Metric.ball_subset_closedBall
  have hint_phi : IntegrableOn (fun x ↦ (φ x) ^ 2)
      (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((φ.contDiff.continuous.pow 2).continuousOn.integrableOn_compact hball).mono_set hsub
  have hint_grad : IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)
      (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (((continuous_gradient_testFun φ).norm.pow 2).continuousOn.integrableOn_compact hball).mono_set
      hsub
  have hpolar_f : IntegrableOn (fun x ↦ 3 * (φ x) ^ 2 +
      ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)
      (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (hint_phi.const_mul 3).add hint_grad
  have hpolar := integral_unitDisk_polar hpolar_f
  have hswap_eq : ∫ r in Set.Ioo (0 : ℝ) 1,
        ∫ t : AddCircle (2 * Real.pi), F r t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) =
      (2 * Real.pi)⁻¹ * (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        (3 * (φ x) ^ 2 + ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)) := by
    have hpull : ∀ r : ℝ,
        ∫ t : AddCircle (2 * Real.pi), F r t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) =
          r * ∫ t : AddCircle (2 * Real.pi),
            (3 * (φ (r • circleParam t)) ^ 2 +
              ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t)‖ ^ 2)
            ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := fun r ↦ by
      simp only [F, integral_const_mul]
    simp_rw [hpull]
    rw [hpolar, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hsplit : (2 * Real.pi)⁻¹ * (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        (3 * (φ x) ^ 2 + ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)) =
      (3 / (2 * Real.pi)) * (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2) +
        (1 / (2 * Real.pi)) *
          (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
            ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) := by
    conv_lhs => rw [integral_add (hint_phi.const_mul 3) hint_grad, integral_const_mul]
    ring
  linarith

private lemma hasDerivAt_radial_fourierCoeff
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (k : ℤ) (r₀ : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (r • circleParam t) : ℂ)) k)
      (fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
        (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r₀ • circleParam t), circleParam t⟫_ℝ : ℂ)) k)
      r₀ := by
  obtain ⟨M, _, hM⟩ := exists_norm_gradient_bound φ
  let F : ℝ → AddCircle (2 * Real.pi) → ℂ := fun r t ↦
    fourier (T := 2 * Real.pi) (-k) t • (φ (r • circleParam t) : ℂ)
  let F' : ℝ → AddCircle (2 * Real.pi) → ℂ := fun r t ↦
    fourier (T := 2 * Real.pi) (-k) t •
      (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ : ℂ)
  have hF_cont : ∀ r, Continuous (F r) := fun r ↦
    (fourier (-k)).continuous.smul
      (Complex.continuous_ofReal.comp
        (φ.contDiff.continuous.comp (continuous_circleParam.const_smul r)))
  have hF'_cont : Continuous (F' r₀) :=
    (fourier (-k)).continuous.smul
      (Complex.continuous_ofReal.comp
        (((continuous_gradient_testFun φ).comp (continuous_circleParam.const_smul r₀)).inner
          continuous_circleParam))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := AddCircle.haarAddCircle (T := 2 * Real.pi))
    (F := F) (F' := F') (bound := fun _ ↦ M)
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Filter.Eventually.of_forall fun r ↦ (hF_cont r).aestronglyMeasurable)
    ((hF_cont r₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t r _ ↦ by
      dsimp only [F']
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans <| by rw [norm_circleParam t, mul_one]; exact hM _)
    (integrable_const M)
    (Filter.Eventually.of_forall fun t r _ ↦ by
      dsimp only [F, F']
      have h1 := (hasDerivAt_radial φ t r).ofReal_comp
      simpa only [smul_eq_mul] using h1.const_mul (fourier (T := 2 * Real.pi) (-k) t : ℂ))).2

private lemma fourierCoeff_angular_ibp
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (k : ℤ) (r : ℝ) :
    (Complex.I * (k : ℂ)) *
        fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (r • circleParam t) : ℂ)) k =
      (r : ℂ) *
        fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
          (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
            circleParamPerp t⟫_ℝ : ℂ)) k := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfourier_eq : ∀ x : ℝ,
      (fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) : ℂ) =
        Complex.exp (-(Complex.I * (k : ℂ)) * (x : ℂ)) := fun x ↦ by
    rw [fourier_coe_apply]; congr 1; field_simp [hpiC]; push_cast; ring
  let w : ℝ → ℂ := fun x ↦
    (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam (x : AddCircle (2 * Real.pi))),
      circleParamPerp (x : AddCircle (2 * Real.pi))⟫_ℝ : ℂ)
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-(Complex.I * (k : ℂ)) * (x : ℂ))
  let v : ℝ → ℂ := fun x ↦ (φ (r • circleParam (x : AddCircle (2 * Real.pi))) : ℂ)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (-(Complex.I * (k : ℂ)) * u x) x := fun x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (k : ℂ)) * (s : ℂ))
        (-(Complex.I * (k : ℂ))) x := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        ((hasDerivAt_id x).ofReal_comp).const_mul (-(Complex.I * (k : ℂ)))
    simpa only [u, mul_comm] using hlin.cexp
  have hv_deriv : ∀ x : ℝ, HasDerivAt v ((r : ℂ) * w x) x := fun x ↦ by
    simpa only [v, w, Complex.ofReal_mul] using (hasDerivAt_angular φ r x).ofReal_comp
  have hu_cont : Continuous u :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcirc_cont : Continuous (fun x : ℝ ↦ circleParam (x : AddCircle (2 * Real.pi))) :=
    continuous_circleParam.comp (AddCircle.continuous_mk' _)
  have hperp_cont : Continuous (fun x : ℝ ↦ circleParamPerp (x : AddCircle (2 * Real.pi))) :=
    continuous_circleParamPerp.comp (AddCircle.continuous_mk' _)
  have hv_cont : Continuous v :=
    Complex.continuous_ofReal.comp (φ.contDiff.continuous.comp (hcirc_cont.const_smul r))
  have hw_cont : Continuous w := Complex.continuous_ofReal.comp
    (((continuous_gradient_testFun φ).comp (hcirc_cont.const_smul r)).inner hperp_cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont.continuousOn hv_cont.continuousOn (fun x _ ↦ hu_deriv x) (fun x _ ↦ hv_deriv x)
    ((continuous_const.mul hu_cont).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_const.mul hw_cont).intervalIntegrable 0 (2 * Real.pi))
  have hcoe : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      ((0 : ℝ) : AddCircle (2 * Real.pi)) := by simp
  have hu_per : u (2 * Real.pi) = u 0 := by
    dsimp only [u]; rw [← hfourier_eq (2 * Real.pi), ← hfourier_eq 0, hcoe]
  have hv_per : v (2 * Real.pi) = v 0 := by dsimp only [v]; rw [hcoe]
  rw [hu_per, hv_per, sub_self, zero_sub] at hibp
  have hlhs_int : ∫ x in (0 : ℝ)..(2 * Real.pi), (-(Complex.I * (k : ℂ)) * u x) * v x =
      -(Complex.I * (k : ℂ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * v x := by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  have hrhs_int : ∫ x in (0 : ℝ)..(2 * Real.pi), u x * ((r : ℂ) * w x) =
      (r : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * w x := by
    have : (fun x ↦ u x * ((r : ℂ) * w x)) = fun x ↦ (r : ℂ) * (u x * w x) := by ext x; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hlhs_int, hrhs_int, neg_mul, neg_neg] at hibp
  have hcongr (g : ℝ → ℂ) :
      ∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) • g x =
        ∫ x in (0 : ℝ)..(2 * Real.pi), u x * g x :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [smul_eq_mul, hfourier_eq]
  rw [hcongr v, hcongr w, Complex.real_smul, Complex.real_smul]
  linear_combination ((1 / (2 * Real.pi) : ℝ) : ℂ) * (-hibp)

private lemma continuous_radial_grad_coeff
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (k : ℤ) :
    Continuous (fun r : ℝ ↦ fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
      (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ : ℂ)) k) := by
  obtain ⟨M, _, hM⟩ := exists_norm_gradient_bound φ
  have hsmul : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ p.1 • circleParam p.2) :=
    continuous_fst.smul (continuous_circleParam.comp continuous_snd)
  refine continuous_fourierCoeff_param k
    (((continuous_gradient_testFun φ).comp hsmul).inner
      (continuous_circleParam.comp continuous_snd))
    (M := M) fun r t ↦ (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_circleParam t, mul_one]; exact hM _

private lemma continuous_angular_grad_coeff
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (k : ℤ) :
    Continuous (fun r : ℝ ↦ fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
      (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
        circleParamPerp t⟫_ℝ : ℂ)) k) := by
  obtain ⟨M, _, hM⟩ := exists_norm_gradient_bound φ
  have hsmul : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ p.1 • circleParam p.2) :=
    continuous_fst.smul (continuous_circleParam.comp continuous_snd)
  refine continuous_fourierCoeff_param k
    (((continuous_gradient_testFun φ).comp hsmul).inner
      (continuous_circleParamPerp.comp continuous_snd))
    (M := M) fun r t ↦ (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_circleParamPerp t, mul_one]; exact hM _

private lemma nonzero_mode_bound_testFun
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) {k : ℤ} (hk : k ≠ 0) :
    |(k : ℝ)| * ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..1,
        r * (‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
              (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
                circleParam t⟫_ℝ : ℂ)) k‖ ^ 2 +
            ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
              (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
                circleParamPerp t⟫_ℝ : ℂ)) k‖ ^ 2) := by
  let c : ℝ → ℂ := fun r ↦
    fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (r • circleParam t) : ℂ)) k
  let a : ℝ → ℂ := fun r ↦
    fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
      (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ : ℂ)) k
  let b : ℝ → ℂ := fun r ↦
    fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
      (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParamPerp t⟫_ℝ : ℂ)) k
  have hc0 : c 0 = 0 := by
    have hfun : (fun t : AddCircle (2 * Real.pi) ↦ (φ ((0 : ℝ) • circleParam t) : ℂ)) =
        fun _ ↦ (φ 0 : ℂ) := by ext t; simp
    change fourierCoeff _ k = 0
    rw [hfun, fourierCoeff_const, Pi.single_eq_of_ne hk]
  have hc1 : c 1 = fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k := by
    simp [c]
  have hc_deriv : ∀ r, HasDerivAt c (a r) r := fun r ↦ hasDerivAt_radial_fourierCoeff φ k r
  have ha_cont : Continuous a := continuous_radial_grad_coeff φ k
  have hb_cont : Continuous b := continuous_angular_grad_coeff φ k
  have hc_cont : Continuous c := continuous_iff_continuousAt.mpr fun r ↦ (hc_deriv r).continuousAt
  let h : ℝ → ℝ := fun r ↦ |(k : ℝ)| * ‖c r‖ ^ 2
  let h' : ℝ → ℝ := fun r ↦ |(k : ℝ)| * (2 * ((c r).re * (a r).re + (c r).im * (a r).im))
  have hh_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' r) r := fun r _ ↦ by
    have hre : HasDerivAt (fun s ↦ (c s).re) (a r).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hc_deriv r)
    have him : HasDerivAt (fun s ↦ (c s).im) (a r).im r :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hc_deriv r)
    have hsq : HasDerivAt (fun s ↦ ‖c s‖ ^ 2)
        (2 * ((c r).re * (a r).re + (c r).im * (a r).im)) r := by
      have heq : (fun s ↦ ‖c s‖ ^ 2) = fun s ↦ (c s).re ^ 2 + (c s).im ^ 2 := by
        ext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]; convert (hre.pow 2).add (him.pow 2) using 1; ring
    exact hsq.const_mul |(k : ℝ)|
  have hh'_cont : Continuous h' :=
    continuous_const.mul (continuous_const.mul
      (((Complex.continuous_re.comp hc_cont).mul (Complex.continuous_re.comp ha_cont)).add
        ((Complex.continuous_im.comp hc_cont).mul (Complex.continuous_im.comp ha_cont))))
  have hftc : ∫ r in (0 : ℝ)..1, h' r = |(k : ℝ)| * ‖c 1‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv (hh'_cont.intervalIntegrable 0 1)]
    simp [h, hc0]
  rw [← hc1, ← hftc]
  refine intervalIntegral.integral_mono_on zero_le_one (hh'_cont.intervalIntegrable 0 1)
    ((continuous_id.mul ((ha_cont.norm.pow 2).add (hb_cont.norm.pow 2))).intervalIntegrable 0 1)
    fun r hr ↦ ?_
  have hibp_norm : |(k : ℝ)| * ‖c r‖ = r * ‖b r‖ := by
    have h := congr_arg norm (fourierCoeff_angular_ibp φ k r)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.1] at h
    exact h
  have hcs_c : (c r).re * (a r).re + (c r).im * (a r).im ≤ ‖c r‖ * ‖a r‖ := by
    have hsq_c : ‖c r‖ ^ 2 = (c r).re ^ 2 + (c r).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq_a : ‖a r‖ ^ 2 = (a r).re ^ 2 + (a r).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : ((c r).re * (a r).re + (c r).im * (a r).im) ^ 2 ≤ (‖c r‖ * ‖a r‖) ^ 2 := by
      rw [mul_pow, hsq_c, hsq_a]
      nlinarith [sq_nonneg ((c r).re * (a r).im - (c r).im * (a r).re)]
    nlinarith [mul_nonneg (norm_nonneg (c r)) (norm_nonneg (a r))]
  dsimp only [h']
  calc
    |(k : ℝ)| * (2 * ((c r).re * (a r).re + (c r).im * (a r).im))
      ≤ |(k : ℝ)| * (2 * (‖c r‖ * ‖a r‖)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 2 * (|(k : ℝ)| * ‖c r‖) * ‖a r‖ := by ring
    _ = 2 * (r * ‖b r‖) * ‖a r‖ := by rw [hibp_norm]
    _ ≤ r * (‖a r‖ ^ 2 + ‖b r‖ ^ 2) := by nlinarith [hr.1, sq_nonneg (‖a r‖ - ‖b r‖)]

private lemma nonzero_modes_sum_bound_testFun
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (F : Finset ℤ) (h0 : (0 : ℤ) ∉ F) :
    ∑ k ∈ F, |(k : ℝ)| *
        ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 ≤
      (1 / (2 * Real.pi)) *
        (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) := by
  let term : ℤ → ℝ → ℝ := fun k r ↦
    r * (‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
          (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
            circleParam t⟫_ℝ : ℂ)) k‖ ^ 2 +
        ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦
          (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
            circleParamPerp t⟫_ℝ : ℂ)) k‖ ^ 2)
  have hterm_cont : ∀ k : ℤ, Continuous (term k) := fun k ↦
    continuous_id.mul
      (((continuous_radial_grad_coeff φ k).norm.pow 2).add
        ((continuous_angular_grad_coeff φ k).norm.pow 2))
  have hsum_le :
      ∑ k ∈ F, |(k : ℝ)| *
          ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 ≤
        ∫ r in (0 : ℝ)..1, ∑ k ∈ F, term k r := by
    calc
      ∑ k ∈ F, |(k : ℝ)| *
            ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2
        ≤ ∑ k ∈ F, ∫ r in (0 : ℝ)..1, term k r :=
          Finset.sum_le_sum fun k hk ↦ nonzero_mode_bound_testFun φ (fun h ↦ h0 (h ▸ hk))
      _ = ∫ r in (0 : ℝ)..1, ∑ k ∈ F, term k r :=
          intervalIntegral_finset_sum F term fun k _ ↦ (hterm_cont k).intervalIntegrable 0 1
  let G : ℝ → ℝ := fun r ↦
    r * ∫ t : AddCircle (2 * Real.pi),
      ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t)‖ ^ 2
      ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))
  have hG_cont : Continuous G := by
    obtain ⟨M, _, hM⟩ := exists_norm_gradient_bound φ
    exact continuous_id.mul (MeasureTheory.continuous_of_dominated
      (bound := fun _ ↦ M ^ 2)
      (fun r ↦ (((continuous_gradient_testFun φ).comp
        (continuous_circleParam.const_smul r)).norm.pow 2).aestronglyMeasurable)
      (fun r ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)
      (integrable_const (M ^ 2))
      (Filter.Eventually.of_forall fun t ↦
        ((continuous_gradient_testFun φ).comp (continuous_id.smul continuous_const)).norm.pow 2))
  have hpt_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∑ k ∈ F, term k r ≤ G r := fun r hr ↦ by
    dsimp only [term, G]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hr.1
    have hcont1 : Continuous (fun t : AddCircle (2 * Real.pi) ↦
        (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((continuous_gradient_testFun φ).comp
          (continuous_circleParam.const_smul r)).inner continuous_circleParam)
    have hcont2 : Continuous (fun t : AddCircle (2 * Real.pi) ↦
        (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParamPerp t⟫_ℝ : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((continuous_gradient_testFun φ).comp
          (continuous_circleParam.const_smul r)).inner continuous_circleParamPerp)
    have hi1 : Integrable (fun t : AddCircle (2 * Real.pi) ↦
        ‖(⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t), circleParam t⟫_ℝ : ℂ)‖ ^ 2)
        (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      (hcont1.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun t : AddCircle (2 * Real.pi) ↦
        ‖(⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (r • circleParam t),
          circleParamPerp t⟫_ℝ : ℂ)‖ ^ 2)
        (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      (hcont2.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (add_le_add (bessel_finset_continuous _ hcont1 F)
      (bessel_finset_continuous _ hcont2 F)).trans_eq ?_
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact inner_circleParam_sq_add_perp_sq _ t
  have hint_mono : ∫ r in (0 : ℝ)..1, ∑ k ∈ F, term k r ≤ ∫ r in (0 : ℝ)..1, G r :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_sum_finset F term fun k _ ↦ hterm_cont k).intervalIntegrable 0 1)
      (hG_cont.intervalIntegrable 0 1) hpt_le
  have hsub : (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 1 := by
    rw [unitDisk_coe]; exact Metric.ball_subset_closedBall
  have hint_grad : IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)
      (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (((continuous_gradient_testFun φ).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set hsub
  have hpolar := integral_unitDisk_polar hint_grad
  have hG_eq : ∫ r in (0 : ℝ)..1, G r =
      (1 / (2 * Real.pi)) *
        (∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    dsimp only [G]
    rw [hpolar, one_div, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  linarith

private lemma finset_half_sobolev_bound_testFun
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (F : Finset ℤ) :
    let u := TauCeti.W1p.restrictL (le_top : unitDisk ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (traceToLp2Pi (diskTraceL u)) k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  intro u
  have htr_ae : (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [diskTraceL_apply]
    exact TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
      isBoundedLipschitzDomain_unitDisk φ.contDiff.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
  have hcoeff_eq : ∀ k : ℤ,
      fourierCoeff (traceToLp2Pi (diskTraceL u)) k =
        fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k := fun k ↦
    congr_fun (fourierCoeff_congr_ae <| by
      filter_upwards [traceToLp2Pi_apply_ae (diskTraceL u), ae_comp_circleParam htr_ae]
        with t h1 h2
      rw [h1, h2]) k
  simp_rw [hcoeff_eq]
  have hsplit_le :
      ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
          ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 ≤
        ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) 0‖ ^ 2 +
          Real.sqrt 2 * ∑ k ∈ F.erase 0, |(k : ℝ)| *
            ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 := by
    have herase_le :
        ∑ k ∈ F.erase 0, (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
            ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 ≤
          Real.sqrt 2 * ∑ k ∈ F.erase 0, |(k : ℝ)| *
            ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        nlinarith [sq_abs (k : ℝ)]
      have hw : (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * |(k : ℝ)| := by
        rw [← Real.sqrt_eq_rpow]
        calc
          Real.sqrt (1 + (k : ℝ) ^ 2) ≤ Real.sqrt (2 * (k : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 2 * Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 2 * |(k : ℝ)| := by rw [Real.sqrt_sq_eq_abs]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    by_cases hmem0 : (0 : ℤ) ∈ F
    · rw [← Finset.add_sum_erase _ _ hmem0]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, one_mul]
      linarith
    · rw [Finset.erase_eq_of_notMem hmem0]
      rw [Finset.erase_eq_of_notMem hmem0] at herase_le
      linarith [sq_nonneg
        ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) 0‖]
  have h0_bd := mode_zero_bound_testFun φ
  have hnz_bd := nonzero_modes_sum_bound_testFun φ (F.erase 0) (Finset.notMem_erase 0 F)
  have hnorm_eq := testFun_restrict_w1p_norm_sq φ
  have hw1p := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc1_le : 3 / (2 * Real.pi) ≤ 1 := (div_le_one Real.two_pi_pos).mpr (by linarith)
  have hc2_le : (1 + Real.sqrt 2) / (2 * Real.pi) ≤ 1 :=
    (div_le_one Real.two_pi_pos).mpr (by linarith)
  set Ival := ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2
  set Igrad := ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
    ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2
  have hv_nn : 0 ≤ Ival := setIntegral_nonneg unitDisk.isOpen.measurableSet fun x _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ Igrad := setIntegral_nonneg unitDisk.isOpen.measurableSet fun x _ ↦ sq_nonneg _
  have hnz_scaled :
      Real.sqrt 2 * ∑ k ∈ F.erase 0, |(k : ℝ)| *
          ‖fourierCoeff (fun t : AddCircle (2 * Real.pi) ↦ (φ (circleParam t) : ℂ)) k‖ ^ 2 ≤
        (Real.sqrt 2 / (2 * Real.pi)) * Igrad := by
    simpa only [← mul_assoc, mul_one_div] using
      mul_le_mul_of_nonneg_left hnz_bd (Real.sqrt_nonneg 2)
  have hring : (1 / (2 * Real.pi)) * Igrad + (Real.sqrt 2 / (2 * Real.pi)) * Igrad =
      ((1 + Real.sqrt 2) / (2 * Real.pi)) * Igrad := by ring
  have hval_le : (3 / (2 * Real.pi)) * Ival ≤ Ival := by nlinarith
  have hgrad_le : ((1 + Real.sqrt 2) / (2 * Real.pi)) * Igrad ≤ Igrad := by nlinarith
  linarith [hsplit_le, h0_bd, hnz_scaled, hring, hval_le, hgrad_le, hw1p, hnorm_eq.1, hnorm_eq.2]

private lemma continuous_fourierCoeff_trace (k : ℤ) :
    Continuous (fun u : TauCeti.W1p volume unitDisk 2 ↦
      fourierCoeff (traceToLp2Pi (diskTraceL u)) k) := by
  have h1 : Continuous (fun f : Lp2Pi 2 ↦ fourierCoeff f k) := by
    have heq : (fun f : Lp2Pi 2 ↦ fourierCoeff f k) = fun f ↦ fourierTransformL2 f k := by
      ext f; exact (fourierTransformL2_apply f k).symm
    rw [heq]
    exact (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).continuous.comp fourierTransformL2.continuous
  exact h1.comp (traceToLp2Pi.continuous.comp diskTraceL.continuous)

private lemma finset_half_sobolev_bound (u : TauCeti.W1p volume unitDisk 2) (F : Finset ℤ) :
    ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (traceToLp2Pi (diskTraceL u)) k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hdense := TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_euclid zero_lt_two
    isBoundedLipschitzDomain_unitDisk
  have hlhs_cont : Continuous (fun v : TauCeti.W1p volume unitDisk 2 ↦
      ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (traceToLp2Pi (diskTraceL v)) k‖ ^ 2) :=
    continuous_sum_finset F _ fun k _ ↦
      continuous_const.mul (((continuous_fourierCoeff_trace k).norm).pow 2)
  exact hdense.induction_on u (isClosed_le hlhs_cont (continuous_norm.pow 2))
    fun φ ↦ finset_half_sobolev_bound_testFun φ F

/-- Every function in `W^{1,2}(D(0, 1))` has boundary trace in `H^{1/2}_{2π}`. -/
theorem summable_diskTrace_half_sobolev (u : TauCeti.W1p volume unitDisk 2) :
    Summable (fun k : ℤ ↦
      (1 + (k : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (traceToLp2Pi (diskTraceL u)) k‖ ^ 2) :=
  summable_of_sum_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
    (fun F ↦ finset_half_sobolev_bound u F)

/-- The boundary trace of `u ∈ W^{1,2}(D(0, 1))` viewed as an element of `H^{1/2}_{2π}`. -/
def diskTraceToH12 (u : TauCeti.W1p volume unitDisk 2) : PeriodicSobolev2Pi (1 / 2) where
  toLp := traceToLp2Pi (diskTraceL u)
  summable_weighted := summable_diskTrace_half_sobolev u

/-- Underlying `L²_{2π}` function of `diskTraceToH12 u`. -/
@[simp]
theorem diskTraceToH12_toLp (u : TauCeti.W1p volume unitDisk 2) :
    (diskTraceToH12 u).toLp = traceToLp2Pi (diskTraceL u) := (rfl)

/-- The `H^{1/2}_{2π}` norm of the disk trace is bounded by the `W^{1,2}(D(0, 1))` norm. -/
theorem norm_diskTraceToH12_le_w1p (u : TauCeti.W1p volume unitDisk 2) :
    ‖diskTraceToH12 u‖ ≤ ‖u‖ := by
  have hsq : ‖diskTraceToH12 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_periodicSobolev2Pi_eq_tsum, diskTraceToH12_toLp]
    exact (summable_diskTrace_half_sobolev u).tsum_le_of_sum_le
      (fun F ↦ finset_half_sobolev_bound u F)
  nlinarith [norm_nonneg (diskTraceToH12 u), norm_nonneg u]

private def diskTraceToH12Linear :
    TauCeti.W1p volume unitDisk 2 →ₗ[ℝ] PeriodicSobolev2Pi (1 / 2) where
  toFun := diskTraceToH12
  map_add' u v := PeriodicSobolev2Pi.ext <| by
    simp only [diskTraceToH12_toLp, PeriodicSobolev2Pi.toLp_add, map_add]
  map_smul' c u := PeriodicSobolev2Pi.ext <| by
    simp only [RingHom.id_apply, diskTraceToH12_toLp, PeriodicSobolev2Pi.toLp_real_smul,
      map_smul, real_smul_lp2Pi]

private def diskTraceToH12L :
    TauCeti.W1p volume unitDisk 2 →L[ℝ] PeriodicSobolev2Pi (1 / 2) :=
  mkContinuousBound diskTraceToH12Linear 1 fun u ↦ by
    change ‖diskTraceToH12 u‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact norm_diskTraceToH12_le_w1p u

private lemma w1p0Submodule_le_ker_diskTraceToH12L :
    (TauCeti.w1p0Submodule volume unitDisk 2).toSubmodule ≤ diskTraceToH12L.ker := by
  intro u hu
  change diskTraceToH12L u = 0
  apply PeriodicSobolev2Pi.ext
  change traceToLp2Pi (diskTraceL u) = 0
  have htr : diskTraceL u = 0 := by
    rw [diskTraceL_apply]
    exact (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero zero_lt_two
      isBoundedLipschitzDomain_unitDisk u).mp hu
  rw [htr, map_zero]

/-- Continuous linear lift of the disk trace from `H^{1/2}(∂D(0, 1))` to `H^{1/2}_{2π}`. -/
def boundaryTraceToH12L :
    TauCeti.PDE.BoundaryTraceSpace unitDisk →L[ℝ] PeriodicSobolev2Pi (1 / 2) :=
  (TauCeti.w1p0Submodule volume unitDisk 2).toSubmodule.liftQL
    diskTraceToH12L w1p0Submodule_le_ker_diskTraceToH12L

/-- Action of `boundaryTraceToH12L` on quotient trace classes. -/
@[simp]
theorem boundaryTraceToH12L_apply (u : TauCeti.W1p volume unitDisk 2) :
    boundaryTraceToH12L (TauCeti.PDE.boundaryTraceQuotL unitDisk u) = diskTraceToH12 u := by
  rw [TauCeti.PDE.boundaryTraceQuotL_apply, boundaryTraceToH12L, Submodule.liftQL_apply]
  rfl

/-- `boundaryTraceToH12L` has operator norm at most `1`. -/
theorem opNorm_boundaryTraceToH12L_le : ‖boundaryTraceToH12L‖ ≤ 1 := by
  rw [boundaryTraceToH12L]
  exact (Submodule.norm_liftQL_le _ _ _).trans (mkContinuousBound_norm_le _ zero_le_one _)

/-- Pointwise norm bound for `boundaryTraceToH12L`. -/
theorem norm_boundaryTraceToH12L_le (φ : TauCeti.PDE.BoundaryTraceSpace unitDisk) :
    ‖boundaryTraceToH12L φ‖ ≤ ‖φ‖ :=
  (ContinuousLinearMap.le_opNorm _ φ).trans <|
    (mul_le_mul_of_nonneg_right opNorm_boundaryTraceToH12L_le (norm_nonneg φ)).trans_eq (one_mul _)

/-- The `H^{1/2}_{2π}` norm of the disk trace is bounded by the quotient trace norm on
`H^{1/2}(∂D(0, 1))`. -/
theorem norm_diskTraceToH12_le_quot (u : TauCeti.W1p volume unitDisk 2) :
    ‖diskTraceToH12 u‖ ≤ ‖TauCeti.PDE.boundaryTraceQuotL unitDisk u‖ := by
  rw [← boundaryTraceToH12L_apply u]
  exact norm_boundaryTraceToH12L_le _

end PolarFourierBound

/-! ### Part 2: Proposition 2.1 (`\label{th:ineg-sob1}`) and Remark 2.1 (`\label{rem21}`) -/

section DiskSobolevEmbedding

private lemma periodicSobC2_pos : 0 < periodicSobC2 := by
  by_contra hle
  push Not at hle
  have h1 := one_le_tildeRConst_periodic (p := 5 / 2) (by norm_num)
  rw [tildeRConst_def] at h1
  have hpow0 : periodicSobC2 ^ ((5 / 2 : ℝ) - 2) = 0 := by
    rw [show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0, Real.zero_rpow (by norm_num)]
    · rw [Real.rpow_def_of_neg hlt, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
        Real.cos_pi_div_two, mul_zero]
  rw [hpow0, mul_zero, zero_mul, Real.zero_rpow (by norm_num)] at h1
  linarith

private lemma periodicSobC1_pos : 0 < periodicSobC1 := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · have h1 := one_le_tildeRConst_periodic (p := 3) (by norm_num)
    rw [tildeRConst_def, h0, zero_mul, zero_mul, zero_mul, Real.zero_rpow (by norm_num)] at h1
    linarith
  · have hC2 := periodicSobC2_pos
    let M : ℝ := (-periodicSobC1) * 3 * max 1 periodicSobC2 * 3
    let K : ℝ := max 1 M
    have hK_ge1 : 1 ≤ K := le_max_left _ _
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
    let δ : ℝ := min (1 / 2) (1 / (16 * K ^ 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    let p : ℝ := 2 + δ
    have hp_gt2 : 2 < p := by dsimp only [p]; linarith
    have hp_le3 : p ≤ 3 := by dsimp only [p]; linarith
    have hp_pos : 0 < p := by linarith
    have hp_sub : p - 2 = δ := by dsimp only [p]; ring
    have h1 := one_le_tildeRConst_periodic hp_gt2; rw [tildeRConst_def] at h1
    set B : ℝ := periodicSobC1 * (p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)
    have hB_neg : B < 0 := by
      have hpos : 0 < (p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) := by
        rw [hp_sub]; positivity
      have : B = periodicSobC1 * ((p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) := by
        dsimp only [B]; ring
      rw [this]; exact mul_neg_of_neg_of_pos hlt hpos
    have hnegB_pos : 0 < -B := neg_pos.mpr hB_neg
    have hpow_eq : B ^ (1 / p) = (-B) ^ (1 / p) * Real.cos (Real.pi / p) := by
      rw [Real.rpow_def_of_neg hB_neg, Real.rpow_def_of_pos hnegB_pos, Real.log_neg_eq_log,
        one_div_mul_eq_div]
    have hcos_le : Real.cos (Real.pi / p) ≤ δ := by
      have harg_nn : 0 ≤ Real.pi / 2 - Real.pi / p := by
        linarith [div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hp_gt2.le]
      calc
        Real.cos (Real.pi / p) = Real.sin (Real.pi / 2 - Real.pi / p) :=
          (Real.sin_pi_div_two_sub _).symm
        _ ≤ Real.pi / 2 - Real.pi / p := Real.sin_le harg_nn
        _ = Real.pi * δ / (2 * p) := by dsimp only [p]; field_simp [hp_pos.ne']; ring
        _ ≤ 4 * δ / (2 * p) :=
            div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four]) (by linarith)
        _ ≤ 4 * δ / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = δ := by ring
    have hnegB_le : -B ≤ K / δ := by
      have hC2_pow : periodicSobC2 ^ δ ≤ max 1 periodicSobC2 :=
        (Real.rpow_le_rpow hC2.le (le_max_right _ _) hδ_pos.le).trans <|
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)).trans_eq
            (Real.rpow_one _)
      have hp_pow : p ^ (δ / 2) ≤ 3 :=
        (Real.rpow_le_rpow hp_pos.le hp_le3 (by positivity)).trans <|
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
      have hB_rew : -B = (-periodicSobC1) * (p / δ) * periodicSobC2 ^ δ * p ^ (δ / 2) := by
        dsimp only [B]; rw [hp_sub]; ring
      rw [hB_rew]
      have h1 : 0 ≤ -periodicSobC1 := (neg_pos.mpr hlt).le
      have h2 : p / δ ≤ 3 / δ := div_le_div_of_nonneg_right hp_le3 hδ_pos.le
      have h3 : 0 ≤ periodicSobC2 ^ δ := Real.rpow_nonneg hC2.le _
      have h4 : 0 ≤ p ^ (δ / 2) := Real.rpow_nonneg hp_pos.le _
      have hstep : (-periodicSobC1) * (p / δ) * periodicSobC2 ^ δ * p ^ (δ / 2) ≤ M / δ :=
        (by gcongr : (-periodicSobC1) * (p / δ) * periodicSobC2 ^ δ * p ^ (δ / 2) ≤
          (-periodicSobC1) * (3 / δ) * max 1 periodicSobC2 * 3).trans_eq (by dsimp only [M]; ring)
      exact hstep.trans (div_le_div_of_nonneg_right (le_max_right 1 M) hδ_pos.le)
    have hnegB_rpow_le : (-B) ^ (1 / p) ≤ K / Real.sqrt δ := by
      calc
        (-B) ^ (1 / p) ≤ (K / δ) ^ (1 / p) :=
          Real.rpow_le_rpow hnegB_pos.le hnegB_le (by positivity)
        _ ≤ (K / δ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ((one_le_div hδ_pos).mpr (by linarith))
            (one_div_le_one_div_of_le zero_lt_two hp_gt2.le)
        _ = Real.sqrt K / Real.sqrt δ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_div hK_pos.le]
        _ ≤ K / Real.sqrt δ :=
            div_le_div_of_nonneg_right ((Real.sqrt_le_left hK_pos.le).mpr (by nlinarith))
              (Real.sqrt_nonneg δ)
    have hcos_nn : 0 ≤ Real.cos (Real.pi / p) := Real.cos_nonneg_of_mem_Icc
      ⟨by have : 0 < Real.pi / p := div_pos Real.pi_pos hp_pos; linarith [Real.pi_pos],
        div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hp_gt2.le⟩
    have hsqrt_le : Real.sqrt δ ≤ 1 / (4 * K) := Real.sqrt_le_iff.mpr
      ⟨by positivity, (min_le_right _ _).trans_eq (by ring : 1 / (16 * K ^ 2) = (1 / (4 * K)) ^ 2)⟩
    have hB_lt1 : B ^ (1 / p) < 1 := by
      rw [hpow_eq]
      calc
        (-B) ^ (1 / p) * Real.cos (Real.pi / p) ≤ (K / Real.sqrt δ) * δ :=
            mul_le_mul hnegB_rpow_le hcos_le hcos_nn (by positivity)
        _ = K * Real.sqrt δ := by
            field_simp [(Real.sqrt_pos.mpr hδ_pos).ne']; linarith [Real.mul_self_sqrt hδ_pos.le]
        _ ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left hsqrt_le hK_pos.le
        _ = 1 / 4 := by field_simp [hK_pos.ne']
        _ < 1 := by norm_num
    linarith

/-- First universal constant in the explicit disk boundary Sobolev embedding. -/
def diskSobC1 : ℝ := 8 * Real.pi * periodicSobC1

/-- Second universal constant in the explicit disk boundary Sobolev embedding. -/
def diskSobC2 : ℝ := max 1 (24 * Real.pi * periodicSobC1) * (2 * periodicSobC2)

/-- Combined universal constant `2 max(C₁, C₂)` for the simplified `p ≥ 3` bound. -/
def curlyC : ℝ := 2 * max diskSobC1 diskSobC2

/-- Explicit embedding constant `λ_p` for `H^{1/2}(S(0, 1)) ↪ L^p(S(0, 1))`. -/
def lambdaConst (p : ℝ) : ℝ :=
  if p ≤ 2 then Real.sqrt (2 * Real.pi)
  else (diskSobC1 * (p / (p - 2)) * diskSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p)

/-- Simplified embedding constant for `p ≥ 3`. -/
def lambdaConstGeThree (p : ℝ) : ℝ :=
  (curlyC ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p)

/-- Definitional unfolding of `diskSobC1`. -/
theorem diskSobC1_def : diskSobC1 = 8 * Real.pi * periodicSobC1 := (rfl)

/-- Definitional unfolding of `diskSobC2`. -/
theorem diskSobC2_def :
    diskSobC2 = max 1 (24 * Real.pi * periodicSobC1) * (2 * periodicSobC2) := (rfl)

/-- Definitional unfolding of `curlyC`. -/
theorem curlyC_def : curlyC = 2 * max diskSobC1 diskSobC2 := (rfl)

/-- Definitional unfolding of `lambdaConst`. -/
theorem lambdaConst_def (p : ℝ) :
    lambdaConst p =
      if p ≤ 2 then Real.sqrt (2 * Real.pi)
      else (diskSobC1 * (p / (p - 2)) * diskSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p) :=
  (rfl)

/-- Definitional unfolding of `lambdaConstGeThree`. -/
theorem lambdaConstGeThree_def (p : ℝ) :
    lambdaConstGeThree p = (curlyC ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p) := (rfl)

/-- `diskSobC1` is strictly positive. -/
theorem diskSobC1_pos : 0 < diskSobC1 := by
  rw [diskSobC1_def]; have h1 := periodicSobC1_pos; positivity

/-- `diskSobC2` is strictly positive. -/
theorem diskSobC2_pos : 0 < diskSobC2 := by
  rw [diskSobC2_def]
  have h1 : 0 < max 1 (24 * Real.pi * periodicSobC1) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2 := periodicSobC2_pos
  positivity

/-- `curlyC` is strictly positive. -/
theorem curlyC_pos : 0 < curlyC := by
  rw [curlyC_def]
  exact mul_pos zero_lt_two (lt_of_lt_of_le diskSobC1_pos (le_max_left _ _))

/-- Formula for `lambdaConst p` when `p > 2`. -/
theorem lambdaConst_of_gt_two {p : ℝ} (hp : 2 < p) :
    lambdaConst p =
      (diskSobC1 * (p / (p - 2)) * diskSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p) := by
  rw [lambdaConst_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hp (not_lt.mpr h)

/-- Formula for `lambdaConst p` when `p ≤ 2`. -/
theorem lambdaConst_of_le_two {p : ℝ} (hp : p ≤ 2) :
    lambdaConst p = Real.sqrt (2 * Real.pi) := by
  rw [lambdaConst_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- `lambdaConst p` is strictly positive for all `p ≥ 2`. -/
theorem lambdaConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < lambdaConst p := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [lambdaConst_of_le_two le_rfl]; exact Real.sqrt_pos.mpr Real.two_pi_pos
  · rw [lambdaConst_of_gt_two hgt]
    have hp0 : 0 < p := by linarith
    have hp2 : 0 < p - 2 := by linarith
    have h1 := diskSobC1_pos
    have h2 := diskSobC2_pos
    exact Real.rpow_pos_of_pos (by positivity) _

/-- `lambdaConstGeThree p` is strictly positive for all `p ≥ 3`. -/
theorem lambdaConstGeThree_pos {p : ℝ} (hp : 3 ≤ p) : 0 < lambdaConstGeThree p := by
  rw [lambdaConstGeThree_def]
  have hp0 : 0 < p := by linarith
  have hC := curlyC_pos
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `p`-th power identity for `lambdaConstGeThree`. -/
theorem lambdaConstGeThree_rpow {p : ℝ} (hp : 3 ≤ p) :
    lambdaConstGeThree p ^ p = curlyC ^ (p - 2) * p ^ ((p - 2) / 2) := by
  rw [lambdaConstGeThree_def]
  have hp0 : 0 < p := by linarith
  have hC := curlyC_pos
  have hbase : 0 ≤ curlyC ^ (p - 2) * p ^ ((p - 2) / 2) := by positivity
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma sharp_const_eq {p : ℝ} (hp : 2 < p) :
    (2 * Real.pi) ^ (1 / p) * (2 * tildeRConst periodicSobC1 periodicSobC2 p) =
      (diskSobC1 * (p / (p - 2)) * (2 * periodicSobC2) ^ (p - 2) * p ^ ((p - 2) / 2)) ^
        (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hC1 := periodicSobC1_pos
  have hC2 := periodicSobC2_pos
  have hR_pos : 0 < tildeRConst periodicSobC1 periodicSobC2 p := tildeRConst_pos hC1 hC2 hp
  have hlhs_nn : 0 ≤ (2 * Real.pi) ^ (1 / p) * (2 * tildeRConst periodicSobC1 periodicSobC2 p) :=
    by positivity
  have hbase_nn : 0 ≤ periodicSobC1 * (p / (p - 2)) * periodicSobC2 ^ (p - 2) *
      p ^ ((p - 2) / 2) := by positivity
  have hpow :
      ((2 * Real.pi) ^ (1 / p) * (2 * tildeRConst periodicSobC1 periodicSobC2 p)) ^ p =
        diskSobC1 * (p / (p - 2)) * (2 * periodicSobC2) ^ (p - 2) * p ^ ((p - 2) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hR_pos.le,
      ← Real.rpow_mul Real.two_pi_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      tildeRConst_def, ← Real.rpow_mul hbase_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
      diskSobC1_def]
    have h2p_split : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
      conv_lhs => rw [show p = 2 + (p - 2) by ring]
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    have h2C2 : (2 : ℝ) ^ (p - 2) * periodicSobC2 ^ (p - 2) = (2 * periodicSobC2) ^ (p - 2) :=
      (Real.mul_rpow (by norm_num) hC2.le).symm
    rw [h2p_split]
    calc
      2 * Real.pi * (4 * (2 : ℝ) ^ (p - 2) *
          (periodicSobC1 * (p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)))
        = 8 * Real.pi * periodicSobC1 * (p / (p - 2)) *
            ((2 : ℝ) ^ (p - 2) * periodicSobC2 ^ (p - 2)) * p ^ ((p - 2) / 2) := by ring
      _ = 8 * Real.pi * periodicSobC1 * (p / (p - 2)) * (2 * periodicSobC2) ^ (p - 2) *
            p ^ ((p - 2) / 2) := by rw [h2C2]
  rw [← hpow, ← Real.rpow_mul hlhs_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma disk_trace_Lp_embedding_sharp_gt_two {p : ℝ} (hp : 2 < p)
    (u : TauCeti.W1p volume unitDisk 2) :
    MeasureTheory.MemLp (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure ∧
      (MeasureTheory.eLpNorm (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
          (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤
        (diskSobC1 * (p / (p - 2)) * (2 * periodicSobC2) ^ (p - 2) * p ^ ((p - 2) / 2)) ^
            (1 / p) *
          ‖TauCeti.PDE.boundaryTraceQuotL unitDisk u‖ := by
  have hp0 : 0 < p := by linarith
  have hper := periodicSobolev2Pi_half_memLp_and_eLpNorm_le hp (diskTraceToH12 u)
  rw [diskTraceToH12_toLp] at hper
  have heq := eLpNorm_diskSurfaceMeasure_eq_traceToLp2Pi (diskTraceL u) hp0
  have hmem : MeasureTheory.MemLp (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure := by
    rw [memLp_iff, heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hper.1.eLpNorm_lt_top
  refine ⟨hmem, ?_⟩
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h1 : (2 * Real.pi) ^ (1 / p) *
      (MeasureTheory.eLpNorm (traceToLp2Pi (diskTraceL u) : AddCircle (2 * Real.pi) → ℂ)
        (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi))).toReal ≤
      ((2 * Real.pi) ^ (1 / p) * (2 * tildeRConst periodicSobC1 periodicSobC2 p)) *
        ‖diskTraceToH12 u‖ := by
    have := mul_le_mul_of_nonneg_left hper.2 (Real.rpow_nonneg Real.two_pi_pos.le (1 / p))
    linarith
  rw [sharp_const_eq hp] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (norm_diskTraceToH12_le_quot u) ?_)
  have hp2 : 0 < p - 2 := by linarith
  have hC1 := diskSobC1_pos
  have hC2 := periodicSobC2_pos
  positivity

private lemma disk_trace_Lp_embedding_two (u : TauCeti.W1p volume unitDisk 2) :
    MeasureTheory.MemLp (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal 2) diskSurfaceMeasure ∧
      (MeasureTheory.eLpNorm (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
          (ENNReal.ofReal 2) diskSurfaceMeasure).toReal ≤
        lambdaConst 2 * ‖TauCeti.PDE.boundaryTraceQuotL unitDisk u‖ := by
  rw [ENNReal.ofReal_ofNat, lambdaConst_of_le_two le_rfl]
  refine ⟨Lp.memLp (diskTraceL u), ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hnorm_eq : ‖diskTraceL u‖ = Real.sqrt (2 * Real.pi) * ‖traceToLp2Pi (diskTraceL u)‖ := by
    rw [norm_traceToLp2Pi, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  rw [← Lp.norm_def, hnorm_eq]
  have hle1 : ‖traceToLp2Pi (diskTraceL u)‖ ≤ ‖diskTraceToH12 u‖ :=
    norm_toLp_le_periodicSobolev2Pi (by norm_num) (diskTraceToH12 u)
  exact mul_le_mul_of_nonneg_left (hle1.trans (norm_diskTraceToH12_le_quot u)) hsqrt_pos.le

/-- Continuous embedding `H^{1/2}(S(0, 1)) ↪ L^p(S(0, 1))` for all `2 ≤ p < ∞` with explicit
constant `lambdaConst p`. -/
theorem disk_trace_Lp_embedding {p : ℝ} (hp : 2 ≤ p) (u : TauCeti.W1p volume unitDisk 2) :
    MeasureTheory.MemLp (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure ∧
      (MeasureTheory.eLpNorm (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
          (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤
        lambdaConst p * ‖TauCeti.PDE.boundaryTraceQuotL unitDisk u‖ := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact disk_trace_Lp_embedding_two u
  · obtain ⟨hmem, hle⟩ := disk_trace_Lp_embedding_sharp_gt_two hgt u
    refine ⟨hmem, hle.trans ?_⟩
    rw [lambdaConst_of_gt_two hgt]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hp0 : 0 < p := by linarith
    have hp2 : 0 < p - 2 := by linarith
    have hC1 := diskSobC1_pos
    have hC2 := periodicSobC2_pos
    have h2C2_le : 2 * periodicSobC2 ≤ diskSobC2 := by
      rw [diskSobC2_def]
      exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    gcongr

private lemma diskTrace_memLp {p : ℝ} (hp : 2 ≤ p) (u : TauCeti.W1p volume unitDisk 2) :
    MeasureTheory.MemLp (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure :=
  (disk_trace_Lp_embedding hp u).1

private def diskTraceToLpFun {p : ℝ} (hp : 2 ≤ p) (u : TauCeti.W1p volume unitDisk 2) :
    MeasureTheory.Lp ℝ (ENNReal.ofReal p) diskSurfaceMeasure :=
  (diskTrace_memLp hp u).toLp (diskTraceL u)

private lemma diskTraceToLpFun_ae {p : ℝ} (hp : 2 ≤ p) (u : TauCeti.W1p volume unitDisk 2) :
    (diskTraceToLpFun hp u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  MemLp.coeFn_toLp (diskTrace_memLp hp u)

private lemma diskTraceToLpFun_add {p : ℝ} (hp : 2 ≤ p)
    (u v : TauCeti.W1p volume unitDisk 2) :
    diskTraceToLpFun hp (u + v) = diskTraceToLpFun hp u + diskTraceToLpFun hp v := by
  have hadd : (diskTraceL (u + v) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) +
        (diskTraceL v : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [map_add]; exact Lp.coeFn_add (diskTraceL u) (diskTraceL v)
  refine Lp.ext ?_
  filter_upwards [diskTraceToLpFun_ae hp (u + v),
    Lp.coeFn_add (diskTraceToLpFun hp u) (diskTraceToLpFun hp v),
    diskTraceToLpFun_ae hp u, diskTraceToLpFun_ae hp v, hadd] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]

private lemma diskTraceToLpFun_smul {p : ℝ} (hp : 2 ≤ p) (c : ℝ)
    (u : TauCeti.W1p volume unitDisk 2) :
    diskTraceToLpFun hp (c • u) = c • diskTraceToLpFun hp u := by
  have hsmul : (diskTraceL (c • u) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      c • (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [map_smul]; exact Lp.coeFn_smul c (diskTraceL u)
  refine Lp.ext ?_
  filter_upwards [diskTraceToLpFun_ae hp (c • u),
    Lp.coeFn_smul c (diskTraceToLpFun hp u), diskTraceToLpFun_ae hp u, hsmul] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

private def diskTraceToLpLinear {p : ℝ} (hp : 2 ≤ p) :
    TauCeti.W1p volume unitDisk 2 →ₗ[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) diskSurfaceMeasure where
  toFun := diskTraceToLpFun hp
  map_add' := diskTraceToLpFun_add hp
  map_smul' := diskTraceToLpFun_smul hp

private lemma norm_diskTraceToLpLinear_le {p : ℝ} (hp : 2 ≤ p)
    (u : TauCeti.W1p volume unitDisk 2) :
    ‖diskTraceToLpLinear hp u‖ ≤ lambdaConst p * ‖u‖ := by
  change ‖diskTraceToLpFun hp u‖ ≤ lambdaConst p * ‖u‖
  rw [Lp.norm_def, eLpNorm_congr_ae (diskTraceToLpFun_ae hp u)]
  exact (disk_trace_Lp_embedding hp u).2.trans
    (mul_le_mul_of_nonneg_left (norm_boundaryTraceQuotL_le unitDisk u)
      (lambdaConst_pos hp).le)

private def diskTraceToLpL {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    TauCeti.W1p volume unitDisk 2 →L[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) diskSurfaceMeasure :=
  mkContinuousBound (diskTraceToLpLinear hp) (lambdaConst p) (norm_diskTraceToLpLinear_le hp)

private lemma w1p0Submodule_le_ker_diskTraceToLpL {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    (TauCeti.w1p0Submodule volume unitDisk 2).toSubmodule ≤ (diskTraceToLpL hp).ker := by
  intro u hu
  change diskTraceToLpL hp u = 0
  have htr : diskTraceL u = 0 := by
    rw [diskTraceL_apply]
    exact (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero zero_lt_two
      isBoundedLipschitzDomain_unitDisk u).mp hu
  have h0 : (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure] 0 := by
    rw [htr]; exact Lp.coeFn_zero ℝ 2 diskSurfaceMeasure
  have hae : (diskTraceToLpL hp u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) := diskTraceToLpFun_ae hp u
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero ℝ (ENNReal.ofReal p) diskSurfaceMeasure, h0] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Continuous linear embedding `H^{1/2}(∂D(0, 1)) →L[ℝ] L^p(S(0, 1), σ)` for `2 ≤ p < ∞`. -/
def diskH12ToLpL {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    TauCeti.PDE.BoundaryTraceSpace unitDisk →L[ℝ]
      MeasureTheory.Lp ℝ (ENNReal.ofReal p) diskSurfaceMeasure :=
  (TauCeti.w1p0Submodule volume unitDisk 2).toSubmodule.liftQL
    (diskTraceToLpL hp) (w1p0Submodule_le_ker_diskTraceToLpL hp)

/-- Almost-everywhere evaluation of `diskH12ToLpL` on quotient trace classes. -/
theorem diskH12ToLpL_apply_ae {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p volume unitDisk 2) :
    (diskH12ToLpL hp (TauCeti.PDE.boundaryTraceQuotL unitDisk u) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  have heq : diskH12ToLpL hp (TauCeti.PDE.boundaryTraceQuotL unitDisk u) =
      diskTraceToLpFun hp u := by
    rw [TauCeti.PDE.boundaryTraceQuotL_apply, diskH12ToLpL, Submodule.liftQL_apply]
    rfl
  rw [heq]
  exact diskTraceToLpFun_ae hp u

/-- Operator norm bound `‖diskH12ToLpL hp‖ ≤ lambdaConst p`. -/
theorem opNorm_diskH12ToLpL_le {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖diskH12ToLpL hp‖ ≤ lambdaConst p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (lambdaConst_pos hp).le fun φ ↦ ?_
  obtain ⟨u, rfl⟩ := TauCeti.PDE.boundaryTraceQuotL_surjective unitDisk φ
  rw [Lp.norm_def, eLpNorm_congr_ae (diskH12ToLpL_apply_ae hp u)]
  exact (disk_trace_Lp_embedding hp u).2

/-- Simplified disk trace `L^p` embedding bound for all `p ≥ 3`. -/
theorem disk_trace_Lp_embedding_ge_three {p : ℝ} (hp : 3 ≤ p)
    (u : TauCeti.W1p volume unitDisk 2) :
    (MeasureTheory.eLpNorm (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤
      lambdaConstGeThree p * ‖TauCeti.PDE.boundaryTraceQuotL unitDisk u‖ := by
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp_sub : 1 ≤ p - 2 := by linarith
  have hsharp := (disk_trace_Lp_embedding_sharp_gt_two hp2 u).2
  refine hsharp.trans ?_
  rw [lambdaConstGeThree_def]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hC1 := diskSobC1_pos
  have hC2 := periodicSobC2_pos
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hratio : p / (p - 2) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  set A : ℝ := max 1 (24 * Real.pi * periodicSobC1)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have h3C1_le_A : 3 * diskSobC1 ≤ A := by
    rw [diskSobC1_def]
    have heq : 3 * (8 * Real.pi * periodicSobC1) = 24 * Real.pi * periodicSobC1 := by ring
    rw [heq]; exact le_max_right _ _
  have hA_le_pow : A ≤ A ^ (p - 2) := by
    conv_lhs => rw [← Real.rpow_one A]
    exact Real.rpow_le_rpow_of_exponent_le hA_ge1 hp_sub
  have hC2_le : diskSobC2 ≤ curlyC := by
    rw [curlyC_def]
    linarith [diskSobC2_pos, le_max_right diskSobC1 diskSobC2]
  have hcoeff :
      diskSobC1 * (p / (p - 2)) * (2 * periodicSobC2) ^ (p - 2) ≤ curlyC ^ (p - 2) := by
    calc
      diskSobC1 * (p / (p - 2)) * (2 * periodicSobC2) ^ (p - 2)
        ≤ diskSobC1 * 3 * (2 * periodicSobC2) ^ (p - 2) := by gcongr
      _ = (3 * diskSobC1) * (2 * periodicSobC2) ^ (p - 2) := by ring
      _ ≤ A * (2 * periodicSobC2) ^ (p - 2) := by gcongr
      _ ≤ A ^ (p - 2) * (2 * periodicSobC2) ^ (p - 2) := by gcongr
      _ = (A * (2 * periodicSobC2)) ^ (p - 2) :=
          (Real.mul_rpow hA_pos.le (by positivity)).symm
      _ = diskSobC2 ^ (p - 2) := by rw [diskSobC2_def]
      _ ≤ curlyC ^ (p - 2) := Real.rpow_le_rpow diskSobC2_pos.le hC2_le (by linarith)
  exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

end DiskSobolevEmbedding

end Papers.arxiv_2603_00339

end
