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

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Trace Embeddings on 2D Lipschitz Domains and Unit-Disk Geometry

This module formalizes the preliminary boundary trace embedding of Section 2 (Lemma 2.1,
`\label{lem02}`, equations `\eqref{eq-in1}` and `\eqref{eq-in11}`) of Benameur, Elhechmi, and
Benhenda (arXiv:2603.00339), together with the canonical unit-disk geometry, Euclidean surface
measure, and measure-preserving circle parametrization bridge reused by downstream modules.

## Main results

- `norm_boundaryTraceQuotL_le` and `opNorm_boundaryTraceQuotL_le`: the canonical quotient trace
  operator `H¹(Ω) → H^{1/2}(∂Ω)` has operator norm at most `1`.
- `exists_lipschitz_trace_Lp_embedding`: for every bounded Lipschitz domain `Ω ⊂ ℝ²` and every
  finite `p ≥ 2`, the Euclidean boundary trace maps `W^{1,2}(Ω)` continuously into `Lᵖ(∂Ω, σ)`,
  factoring through the quotient norm on `H^{1/2}(∂Ω)`.
- `unitDisk`, `unitCircle`, `diskSurfaceMeasure`, `diskTraceL`, `circleParam`: canonical objects
  for the planar unit disk `D(0, 1) ⊂ ℝ²` and its boundary `S(0, 1)`.
- `diskSurfaceMeasure_eq_map_haarAddCircle`, `diskSurfaceMeasure_univ`,
  `eLpNorm_comp_circleParam`, `integral_diskSurfaceMeasure_eq`, `integral_unitDisk_polar`:
  measure-preserving bridge between `diskSurfaceMeasure` and `AddCircle.haarAddCircle`, plus
  polar integration on `unitDisk`.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology Gradient ContDiff InnerProductSpace Distributions

namespace Papers.arxiv_2603_00339

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Quotient trace bound and Lemma 2.1 (`H^{1/2}(∂Ω) ↪ Lᵖ(∂Ω)`) -/

section TraceEmbedding

/-- The quotient trace map `H¹(Ω) → H^{1/2}(∂Ω)` is non-expansive. -/
theorem norm_boundaryTraceQuotL_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.W1p volume Ω 2) :
    ‖TauCeti.PDE.boundaryTraceQuotL Ω u‖ ≤ ‖u‖ := by
  rw [TauCeti.PDE.boundaryTraceQuotL_apply]
  exact Submodule.Quotient.norm_mk_le _ u

/-- The operator norm of the quotient trace map `H¹(Ω) → H^{1/2}(∂Ω)` is at most `1`. -/
theorem opNorm_boundaryTraceQuotL_le (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    ‖TauCeti.PDE.boundaryTraceQuotL Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_boundaryTraceQuotL_le Ω u

private abbrev SplitPlane : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))

private lemma finrank_splitPlane : Module.finrank ℝ SplitPlane = 2 := by
  change Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) = 2
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 1))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private lemma finrank_fin1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
  rw [finrank_euclideanSpace_fin]

private lemma measurePreserving_euclideanSplitEquiv_surface_2d
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    MeasurePreserving (TauCeti.PDE.euclideanSplitEquiv zero_lt_two)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
        (frontier (TauCeti.PDE.euclideanSplitEquiv zero_lt_two ''
          (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) := by
  let e := TauCeti.PDE.euclideanSplitEquiv zero_lt_two
  have hmp_all : MeasurePreserving e
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane) := by
    rw [finrank_fin1]
    refine ⟨e.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs]
    have hpre : e ⁻¹' s = e.symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
        rw [← hyx, Set.mem_preimage, e.apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact e.symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : e ⁻¹' frontier (e '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    change e ⁻¹' frontier (e.toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    rw [← e.toHomeomorph.image_frontier]
    exact e.injective.preimage_image _
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private lemma contDiff_smoothPow (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) {p ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun x : SplitPlane ↦ ((φ x) ^ 2 + ε ^ 2) ^ (p / 2)) := by
  have hφ : ContDiff ℝ 1 (φ : SplitPlane → ℝ) := φ.contDiff.of_le (by simp)
  exact ((hφ.pow 2).add contDiff_const).rpow_const_of_ne (fun x ↦ ne_of_gt (by positivity))

private lemma gradient_smoothPow (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) {p ε : ℝ} (hε : 0 < ε)
    (x : SplitPlane) :
    ∇ (fun y : SplitPlane ↦ ((φ y) ^ 2 + ε ^ 2) ^ (p / 2)) x =
      (p * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * φ x) • ∇ (φ : SplitPlane → ℝ) x := by
  have hφ_diff : DifferentiableAt ℝ (φ : SplitPlane → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hf_φ : HasFDerivAt (φ : SplitPlane → ℝ)
      ((InnerProductSpace.toDual ℝ SplitPlane) (∇ (φ : SplitPlane → ℝ) x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hφ_diff.hasGradientAt
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * φ x) (φ x) := by
    simpa using (hasDerivAt_pow 2 (φ x)).add_const (ε ^ 2)
  have hbase_pos : 0 < (φ x) ^ 2 + ε ^ 2 := by positivity
  have hcomp : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (p / 2))
      ((p / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (2 * φ x)) (φ x) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      hsq.rpow_const (p := p / 2) (Or.inl hbase_pos.ne')
  have hfull : HasFDerivAt (fun y : SplitPlane ↦ ((φ y) ^ 2 + ε ^ 2) ^ (p / 2))
      (((p / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (2 * φ x)) •
        (InnerProductSpace.toDual ℝ SplitPlane) (∇ (φ : SplitPlane → ℝ) x)) x :=
    hcomp.comp_hasFDerivAt x hf_φ
  have hgrad : HasGradientAt (fun y : SplitPlane ↦ ((φ y) ^ 2 + ε ^ 2) ^ (p / 2))
      ((p * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * φ x) • ∇ (φ : SplitPlane → ℝ) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    convert hfull using 2
    ring
  exact hgrad.gradient

private lemma norm_gradient_smoothPow_le (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) {p ε : ℝ}
    (hp : 2 ≤ p) (hε : 0 < ε) (x : SplitPlane) :
    ‖∇ (fun y : SplitPlane ↦ ((φ y) ^ 2 + ε ^ 2) ^ (p / 2)) x‖ ≤
      p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖ := by
  rw [gradient_smoothPow φ hε x, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < (φ x) ^ 2 + ε ^ 2 := by positivity
  have hp0 : 0 ≤ p := by linarith
  have hrpow_pos : 0 ≤ ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) := Real.rpow_nonneg hpos.le _
  have habs_eq : |p * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * φ x| =
      p * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * |φ x| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hrpow_pos]
  rw [habs_eq]
  have hφ_le : |φ x| ≤ ((φ x) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc |φ x| = Real.sqrt ((φ x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((φ x) ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hmul : ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * ((φ x) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) =
      ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  calc p * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * |φ x| * ‖∇ (φ : SplitPlane → ℝ) x‖
      ≤ p * ((φ x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * ((φ x) ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) *
          ‖∇ (φ : SplitPlane → ℝ) x‖ := by gcongr
    _ = p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖ := by
        rw [mul_assoc p, hmul]

private lemma abs_rpow_le_smoothPow {t p ε : ℝ} (hp : 0 ≤ p) :
    |t| ^ p ≤ (t ^ 2 + ε ^ 2) ^ (p / 2) := by
  have h1 : |t| ^ p = (t ^ 2) ^ (p / 2) := by
    rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
    congr 1; ring
  rw [h1]
  exact Real.rpow_le_rpow (sq_nonneg t) (by linarith [sq_nonneg ε]) (by linarith)

private lemma exists_subcritical_embedding_split
    {U : Opens SplitPlane} {L : ℝ≥0}
    (hU : (U : Set SplitPlane).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (U : Set SplitPlane))
    {q : ℝ} :
    ∃ C : ℝ≥0, ∀ u : TauCeti.W1p volume U 2,
      eLpNorm (TauCeti.W1p.value u) (ENNReal.ofReal q) (volume.restrict (U : Set SplitPlane)) ≤
        C * ‖u‖ₑ := by
  apply TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
    (p := 2) (s := ENNReal.ofReal q) ENNReal.ofReal_ne_top _ hU hb
  rw [finrank_splitPlane]
  have hpos : (0 : ℝ≥0∞) < (ENNReal.ofReal q)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have h2 : ((2 : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by norm_num
  rw [h2, add_comm]
  exact ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr (by norm_num)) hpos.ne'

private lemma setIntegral_abs_rpow_eq_toReal_eLpNorm
    {U : Opens SplitPlane} (φ : 𝓓((⊤ : Opens SplitPlane), ℝ))
    {q : ℝ} (hq : 0 < q) :
    ∫ x in (U : Set SplitPlane), |φ x| ^ q =
      (eLpNorm (φ : SplitPlane → ℝ) (ENNReal.ofReal q)
        (volume.restrict (U : Set SplitPlane))).toReal ^ q := by
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_eLpNorm' hq_ne ENNReal.ofReal_ne_top φ.continuous.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq.ne', Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg (φ x)) q)
    (φ.continuous.abs.rpow_const (fun _ ↦ Or.inr hq.le)).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

private lemma smooth_frontier_Lp_eps_bound
    {U : Opens SplitPlane} {L : ℝ≥0}
    (hU : (U : Set SplitPlane).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (U : Set SplitPlane))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) :
    Integrable (fun x ↦ |φ x| ^ p)
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
        (frontier (U : Set SplitPlane))) ∧
    ∫ x, |φ x| ^ p ∂((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] :
        Measure SplitPlane).restrict (frontier (U : Set SplitPlane))) ≤
      ‖TauCeti.W1p.frontierTrace (Ω := U) (p := 1) (by simp) hU hb‖ *
        ((∫ x in (U : Set SplitPlane), ((φ x) ^ 2 + ε ^ 2) ^ (p / 2)) +
          ∫ x in (U : Set SplitPlane),
            p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖) := by
  let σ : Measure SplitPlane :=
    (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
      (frontier (U : Set SplitPlane))
  let T₁ := TauCeti.W1p.frontierTrace (Ω := U) (p := 1) (by simp) hU hb
  let g : SplitPlane → ℝ := fun x ↦ ((φ x) ^ 2 + ε ^ 2) ^ (p / 2)
  have hp_pos : 0 < p := by linarith
  have hg_cd : ContDiff ℝ 1 g := contDiff_smoothPow φ hε
  obtain ⟨G, hG_val, hG_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := U) (p := 1)
      isOpen_univ hg_cd.contDiffOn hb.isCompact_closure subset_closure (subset_univ _)
  have hT1_ae : T₁ G =ᵐ[σ] g :=
    TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (Ω := U) (p := 1) (by simp) hU hb
      hg_cd.continuous.continuousOn hG_val
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ Real.rpow_nonneg (by positivity) _
  have hg_int_σ : Integrable g σ := by
    refine (L1.integrable_coeFn (T₁ G)).norm.congr ?_
    filter_upwards [hT1_ae] with x hx
    rw [hx, Real.norm_of_nonneg (hg_nonneg x)]
  have hφp_int_σ : Integrable (fun x ↦ |φ x| ^ p) σ :=
    hg_int_σ.mono'
      (φ.continuous.abs.rpow_const (fun _ ↦ Or.inr hp_pos.le)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_rpow_le_smoothPow hp_pos.le)
  refine ⟨hφp_int_σ, ?_⟩
  have hlhs : ∫ x, |φ x| ^ p ∂σ ≤ ‖T₁ G‖ := by
    calc ∫ x, |φ x| ^ p ∂σ
        ≤ ∫ x, g x ∂σ :=
          integral_mono hφp_int_σ hg_int_σ (fun x ↦ abs_rpow_le_smoothPow hp_pos.le)
      _ = ∫ x, ‖T₁ G x‖ ∂σ := by
          refine integral_congr_ae ?_
          filter_upwards [hT1_ae] with x hx
          rw [hx, Real.norm_of_nonneg (hg_nonneg x)]
      _ = ‖T₁ G‖ := (L1.norm_eq_integral_norm (T₁ G)).symm
  have hval_norm : ‖TauCeti.W1p.value G‖ = ∫ x in (U : Set SplitPlane), g x := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hG_val] with x hx
    rw [hx, Real.norm_of_nonneg (hg_nonneg x)]
  have hgrad_cont : Continuous (∇ (φ : SplitPlane → ℝ)) :=
    (InnerProductSpace.toDual ℝ SplitPlane).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_bound_int : Integrable
      (fun x ↦ p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖)
      (volume.restrict (U : Set SplitPlane)) := by
    have h1 : Continuous (fun x : SplitPlane ↦
        p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖) :=
      (continuous_const.mul
        (((φ.continuous.pow 2).add continuous_const).rpow_const
          (fun _ ↦ Or.inr (by linarith)))).mul hgrad_cont.norm
    exact (h1.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hgrad_norm : ‖TauCeti.W1p.gradient G‖ ≤
      ∫ x in (U : Set SplitPlane),
        p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_mono_ae (L1.integrable_coeFn (TauCeti.W1p.gradient G)).norm hgrad_bound_int ?_
    filter_upwards [hG_grad] with x hx
    rw [hx]
    exact norm_gradient_smoothPow_le φ hp hε x
  calc ∫ x, |φ x| ^ p ∂σ
      ≤ ‖T₁ G‖ := hlhs
    _ ≤ ‖T₁‖ * ‖G‖ := T₁.le_opNorm G
    _ ≤ ‖T₁‖ * (‖TauCeti.W1p.value G‖ + ‖TauCeti.W1p.gradient G‖) := by
        gcongr; exact TauCeti.W1p.norm_le_norm_value_add_norm_gradient G
    _ ≤ ‖T₁‖ * ((∫ x in (U : Set SplitPlane), g x) +
          ∫ x in (U : Set SplitPlane),
            p * ((φ x) ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖) := by
        rw [hval_norm]; gcongr

private lemma smooth_frontier_Lp_limit_bound
    {U : Opens SplitPlane} {L : ℝ≥0}
    (hU : (U : Set SplitPlane).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (U : Set SplitPlane))
    {p : ℝ} (hp : 2 ≤ p) (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) :
    Integrable (fun x ↦ |φ x| ^ p)
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
        (frontier (U : Set SplitPlane))) ∧
    ∫ x, |φ x| ^ p ∂((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] :
        Measure SplitPlane).restrict (frontier (U : Set SplitPlane))) ≤
      ‖TauCeti.W1p.frontierTrace (Ω := U) (p := 1) (by simp) hU hb‖ *
        ((∫ x in (U : Set SplitPlane), |φ x| ^ p) +
          ∫ x in (U : Set SplitPlane),
            p * |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖) := by
  refine ⟨(smooth_frontier_Lp_eps_bound hU hb hp zero_lt_one φ).1, ?_⟩
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εSeq n := fun n ↦ by positivity
  have hε_le_one : ∀ n, εSeq n ≤ 1 := fun n ↦ by
    dsimp [εSeq]; rw [div_le_one (by positivity)]; linarith
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgrad_cont : Continuous (∇ (φ : SplitPlane → ℝ)) :=
    (InnerProductSpace.toDual ℝ SplitPlane).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hb1_cont : Continuous (fun x : SplitPlane ↦ ((φ x) ^ 2 + 1) ^ (p / 2)) :=
    ((φ.continuous.pow 2).add continuous_const).rpow_const (fun _ ↦ Or.inr (by linarith))
  have hb2_cont : Continuous (fun x : SplitPlane ↦
      p * ((φ x) ^ 2 + 1) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖) :=
    (continuous_const.mul
      (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith)))).mul hgrad_cont.norm
  have h_dom1 : Tendsto
      (fun n ↦ ∫ x in (U : Set SplitPlane), ((φ x) ^ 2 + (εSeq n) ^ 2) ^ (p / 2))
      atTop (𝓝 (∫ x in (U : Set SplitPlane), |φ x| ^ p)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ ((φ x) ^ 2 + 1) ^ (p / 2))
      (fun n ↦ (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable)
      ((hb1_cont.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have hsq : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
      (ae_of_all _ fun x ↦ ?_)
    have hlim := ((tendsto_const_nhds (x := (φ x) ^ 2).add (hε_tendsto.pow 2)).rpow_const
      (p := p / 2) (Or.inr (by linarith)))
    have heq : ((φ x) ^ 2 + 0 ^ 2) ^ (p / 2) = |φ x| ^ p := by
      rw [zero_pow two_ne_zero, add_zero, ← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    rwa [heq] at hlim
  have h_dom2 : Tendsto
      (fun n ↦ ∫ x in (U : Set SplitPlane),
        p * ((φ x) ^ 2 + (εSeq n) ^ 2) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖)
      atTop (𝓝 (∫ x in (U : Set SplitPlane),
        p * |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ p * ((φ x) ^ 2 + 1) ^ ((p - 1) / 2) * ‖∇ (φ : SplitPlane → ℝ) x‖)
      (fun n ↦ ((continuous_const.mul (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith)))).mul hgrad_cont.norm).aestronglyMeasurable)
      ((hb2_cont.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
        have hr : ((φ x) ^ 2 + (εSeq n) ^ 2) ^ ((p - 1) / 2) ≤ ((φ x) ^ 2 + 1) ^ ((p - 1) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        have hnn : 0 ≤ ‖∇ (φ : SplitPlane → ℝ) x‖ := norm_nonneg _
        have hp0 : 0 ≤ p := by linarith
        gcongr)
      (ae_of_all _ fun x ↦ ?_)
    have hlim := (tendsto_const_nhds (x := p).mul
      ((tendsto_const_nhds (x := (φ x) ^ 2).add (hε_tendsto.pow 2)).rpow_const
        (p := (p - 1) / 2) (Or.inr (by linarith)))).mul
      (tendsto_const_nhds (x := ‖∇ (φ : SplitPlane → ℝ) x‖))
    have heq : ((φ x) ^ 2 + 0 ^ 2) ^ ((p - 1) / 2) = |φ x| ^ (p - 1) := by
      rw [zero_pow two_ne_zero, add_zero, ← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    rwa [heq] at hlim
  exact ge_of_tendsto (tendsto_const_nhds.mul (h_dom1.add h_dom2))
    (Eventually.of_forall fun n ↦ (smooth_frontier_Lp_eps_bound hU hb hp (hε_pos n) φ).2)

private lemma gradient_restrictL_ofTestFunctionₗ_ae
    {U : Opens SplitPlane} (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) :
    TauCeti.W1p.gradient
        (TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
      volume.restrict (U : Set SplitPlane)] ∇ (φ : SplitPlane → ℝ) := by
  have h1 := TauCeti.W1p.gradient_restrictL_ae (le_top : U ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have h1' : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens SplitPlane) 2 φ) =
      TauCeti.gradientTestFunctionLp (mu := volume) (Omega := (⊤ : Opens SplitPlane)) 2 φ :=
    TauCeti.W1p.gradient_ofTestFunctionₗ φ
  have h2 : ∀ᵐ x ∂volume,
      TauCeti.gradientTestFunctionLp (mu := volume) (Omega := (⊤ : Opens SplitPlane)) 2 φ x =
        ∇ (φ : SplitPlane → ℝ) x := by
    simpa using TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := (⊤ : Opens SplitPlane)) 2 φ
  filter_upwards [h1, ae_restrict_of_ae h2] with x hx1 hx2
  rw [hx1, h1', hx2]

private lemma toReal_le_mul_norm_of_le_mul_enorm {E : Type*} [SeminormedAddCommGroup E]
    {a : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) {u : E} (h : a ≤ ENNReal.ofReal C * ‖u‖ₑ) :
    a.toReal ≤ C * ‖u‖ :=
  (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) h).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm])

private lemma toReal_le_coe_mul_norm_of_le_mul_enorm {E : Type*} [SeminormedAddCommGroup E]
    {a : ℝ≥0∞} {C : ℝ≥0} {u : E} (h : a ≤ (C : ℝ≥0∞) * ‖u‖ₑ) :
    a.toReal ≤ (C : ℝ) * ‖u‖ :=
  (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm])

private lemma tendstoInMeasure_of_tendsto_Lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → Lp ℝ 2 μ} {G : Lp ℝ 2 μ} (hF : Tendsto F atTop (𝓝 G)) :
    TendstoInMeasure μ (fun n ↦ (F n : α → ℝ)) atTop (G : α → ℝ) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
  have hsub : Tendsto (fun n ↦ F n - G) atTop (𝓝 0) := by
    simpa using hF.sub_const G
  have hdist : Tendsto (fun n ↦ ‖F n - G‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, eNorm_zero] using
      (continuous_eNorm.tendsto (0 : Lp ℝ 2 μ)).comp hsub
  refine hdist.congr fun n ↦ ?_
  rw [Lp.eNorm_def]
  exact eLpNorm_congr_ae (Lp.coeFn_sub (F n) G)

private lemma le_mul_norm_quotient_of_ker_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) [IsClosed (S : Set E)]
    {F : Type*} [AddCommGroup F] (f : E →+ F) (hker : ∀ w ∈ S, f w = 0)
    {g : F → ℝ} {C : ℝ} (hC : 0 < C) (hbound : ∀ v : E, g (f v) ≤ C * ‖v‖) (u : E) :
    g (f u) ≤ C * ‖(Submodule.Quotient.mk u : E ⧸ S)‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / C := div_pos hε hC
  have hlt : ‖(Submodule.Quotient.mk u : E ⧸ S)‖ <
      ‖(Submodule.Quotient.mk u : E ⧸ S)‖ + ε / C := lt_add_of_pos_right _ hε'
  obtain ⟨v, hv_eq, hv_norm⟩ :=
    (QuotientAddGroup.norm_lt_iff (S := S.toAddSubgroup)
      (x := (Submodule.Quotient.mk u : E ⧸ S))).mp hlt
  have hsub : v - u ∈ S := (Submodule.Quotient.eq S).mp hv_eq
  have hfeq : f v = f u := by
    have h0 : f (v - u) = 0 := hker _ hsub
    exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  calc g (f u) = g (f v) := by rw [hfeq]
    _ ≤ C * ‖v‖ := hbound v
    _ ≤ C * (‖(Submodule.Quotient.mk u : E ⧸ S)‖ + ε / C) := by gcongr
    _ = C * ‖(Submodule.Quotient.mk u : E ⧸ S)‖ + ε := by field_simp [hC.ne']

private lemma real_mul_add_rpow_factor {a b c x p : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    a * ((b * x) ^ p + p * c * x ^ p) = (a * (b ^ p + p * c)) * x ^ p := by
  rw [Real.mul_rpow hb hx]
  ring

private lemma smooth_interior_grad_term_le
    {U : Opens SplitPlane} (hb : Bornology.IsBounded (U : Set SplitPlane))
    {p : ℝ} (hp : 2 ≤ p) {C_q : ℝ≥0}
    (hC_q : ∀ u : TauCeti.W1p volume U 2,
      eLpNorm (TauCeti.W1p.value u) (ENNReal.ofReal (2 * (p - 1)))
        (volume.restrict (U : Set SplitPlane)) ≤ C_q * ‖u‖ₑ)
    (φ : 𝓓((⊤ : Opens SplitPlane), ℝ)) :
    ∫ x in (U : Set SplitPlane),
        p * |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖ ≤
      p * ((C_q : ℝ) ^ (p - 1)) *
        ‖TauCeti.W1p.restrictL (le_top : U ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ p := by
  let u : TauCeti.W1p volume U 2 :=
    TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hp_pos : 0 < p := by linarith
  have hu_val : TauCeti.W1p.value u =ᵐ[volume.restrict (U : Set SplitPlane)] (φ : SplitPlane → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hu_grad : TauCeti.W1p.gradient u =ᵐ[volume.restrict (U : Set SplitPlane)]
      ∇ (φ : SplitPlane → ℝ) := gradient_restrictL_ofTestFunctionₗ_ae φ
  have hfactor : ∫ x in (U : Set SplitPlane),
      p * |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖ =
      p * ∫ x in (U : Set SplitPlane), |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖ := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [hfactor]
  have hgrad_cont : Continuous (∇ (φ : SplitPlane → ℝ)) :=
    (InnerProductSpace.toDual ℝ SplitPlane).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hf1 : MemLp (fun x ↦ |φ x| ^ (p - 1)) (ENNReal.ofReal 2)
      (volume.restrict (U : Set SplitPlane)) :=
    (φ.continuous.abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn
      |>.memLp_restrict_of_subset_isCompact hb.isCompact_closure U.isOpen.measurableSet
      subset_closure (ENNReal.ofReal 2)
  have hf2 : MemLp (fun x ↦ ‖∇ (φ : SplitPlane → ℝ) x‖) (ENNReal.ofReal 2)
      (volume.restrict (U : Set SplitPlane)) :=
    hgrad_cont.norm.continuousOn.memLp_restrict_of_subset_isCompact
      hb.isCompact_closure U.isOpen.measurableSet subset_closure (ENNReal.ofReal 2)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg (φ x)) (p - 1))
    (ae_of_all _ fun x ↦ norm_nonneg (∇ (φ : SplitPlane → ℝ) x)) hf1 hf2
  have h_eLp_q : (eLpNorm (φ : SplitPlane → ℝ) (ENNReal.ofReal (2 * (p - 1)))
      (volume.restrict (U : Set SplitPlane))).toReal ≤ (C_q : ℝ) * ‖u‖ :=
    toReal_le_coe_mul_norm_of_le_mul_enorm ((eLpNorm_congr_ae hu_val.symm).trans_le (hC_q u))
  have hfac1 : (∫ x in (U : Set SplitPlane), (|φ x| ^ (p - 1)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ((C_q : ℝ) * ‖u‖) ^ (p - 1) := by
    have h_eq1 : ∫ x in (U : Set SplitPlane), (|φ x| ^ (p - 1)) ^ (2 : ℝ) =
        ∫ x in (U : Set SplitPlane), |φ x| ^ (2 * (p - 1)) := by
      refine setIntegral_congr_fun U.isOpen.measurableSet fun x _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_comm]
    rw [h_eq1, setIntegral_abs_rpow_eq_toReal_eLpNorm φ (by linarith),
      ← Real.rpow_mul ENNReal.toReal_nonneg, show 2 * (p - 1) * (1 / 2) = p - 1 by ring]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg h_eLp_q (by linarith)
  have hfac2 : (∫ x in (U : Set SplitPlane), ‖∇ (φ : SplitPlane → ℝ) x‖ ^ (2 : ℝ)) ^
      ((1 : ℝ) / 2) ≤ ‖u‖ := by
    have hsq : ∫ x in (U : Set SplitPlane), ‖∇ (φ : SplitPlane → ℝ) x‖ ^ (2 : ℝ) =
        ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad] with x hx
      rw [hx, Real.rpow_two]
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    exact TauCeti.W1p.norm_gradient_le u
  have hmul_le : (∫ x in (U : Set SplitPlane), |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖) ≤
      ((C_q : ℝ) ^ (p - 1)) * ‖u‖ ^ p := by
    calc ∫ x in (U : Set SplitPlane), |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖
        ≤ (∫ x in (U : Set SplitPlane), (|φ x| ^ (p - 1)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∫ x in (U : Set SplitPlane), ‖∇ (φ : SplitPlane → ℝ) x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          hcs
      _ ≤ ((C_q : ℝ) * ‖u‖) ^ (p - 1) * ‖u‖ := by gcongr
      _ = (C_q : ℝ) ^ (p - 1) * (‖u‖ ^ (p - 1) * ‖u‖) := by
          rw [Real.mul_rpow C_q.coe_nonneg (norm_nonneg _), mul_assoc]
      _ = (C_q : ℝ) ^ (p - 1) * ‖u‖ ^ p := by
          congr 1
          by_cases hu0 : ‖u‖ = 0
          · rw [hu0, Real.zero_rpow (by linarith), Real.zero_rpow hp_pos.ne', zero_mul]
          · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
            conv_rhs => rw [show p = (p - 1) + 1 by ring]
            rw [Real.rpow_add hu_pos, Real.rpow_one]
  calc p * ∫ x in (U : Set SplitPlane), |φ x| ^ (p - 1) * ‖∇ (φ : SplitPlane → ℝ) x‖
      ≤ p * (((C_q : ℝ) ^ (p - 1)) * ‖u‖ ^ p) := by gcongr
    _ = p * ((C_q : ℝ) ^ (p - 1)) * ‖u‖ ^ p := (mul_assoc _ _ _).symm

private lemma enorm_le_enorm_of_norm_le {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {x : E} {y : F} (h : ‖x‖ ≤ ‖y‖) : ‖x‖ₑ ≤ ‖y‖ₑ := by
  rw [← ofReal_norm x, ← ofReal_norm y]
  exact ENNReal.ofReal_le_ofReal h

private lemma eLpNorm_le_of_integral_abs_rpow_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddGroup E] {f : α → ℝ} (hf_m : AEStronglyMeasurable f μ) {p K : ℝ} (hp : 0 < p)
    (hK : 0 < K) (u : E) (hint : Integrable (fun y ↦ |f y| ^ p) μ)
    (hbound : ∫ y, |f y| ^ p ∂μ ≤ K * ‖u‖ ^ p) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K ^ (1 / p)) * ‖u‖ₑ := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hx : 0 ≤ ‖u‖ := norm_nonneg u
  have h_int_eq : ∫ y, |f y| ^ p ∂μ = (∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (abs_nonneg (f y)) p)
      hint.aestronglyMeasurable
  have hfin : ∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦
      Real.rpow_nonneg (abs_nonneg _) _)).mp hint.hasFiniteIntegral
  have hlin_eq : (∫⁻ y, ‖f y‖ₑ ^ p ∂μ) = ∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ :=
    lintegral_congr fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hσ_lint : ∫⁻ y, ‖f y‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (K * ‖u‖ ^ p) := by
    calc ∫⁻ y, ‖f y‖ₑ ^ p ∂μ
        = ∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ := hlin_eq
      _ = ENNReal.ofReal (∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ).toReal :=
          (ENNReal.ofReal_toReal hfin.ne).symm
      _ = ENNReal.ofReal (∫ y, |f y| ^ p ∂μ) := by rw [← h_int_eq]
      _ ≤ ENNReal.ofReal (K * ‖u‖ ^ p) := ENNReal.ofReal_le_ofReal hbound
  rw [eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top hf_m,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ y, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (K * ‖u‖ ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hσ_lint (by positivity)
    _ = ENNReal.ofReal ((K * ‖u‖ ^ p) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ = ENNReal.ofReal (K ^ (1 / p) * ‖u‖) := by
        congr 1
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx _),
          ← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = ENNReal.ofReal (K ^ (1 / p)) * ‖u‖ₑ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), ofReal_norm u]

private lemma smooth_frontier_Lp_bound_split
    {U : Opens SplitPlane} {L : ℝ≥0}
    (hU : (U : Set SplitPlane).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (U : Set SplitPlane))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens SplitPlane), ℝ),
      eLpNorm (φ : SplitPlane → ℝ) (ENNReal.ofReal p)
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
          (frontier (U : Set SplitPlane))) ≤
        ENNReal.ofReal C *
          ‖TauCeti.W1p.restrictL (le_top : U ≤ ⊤)
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ₑ := by
  let σ : Measure SplitPlane :=
    (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
      (frontier (U : Set SplitPlane))
  let T₁ := TauCeti.W1p.frontierTrace (Ω := U) (p := 1) (by simp) hU hb
  obtain ⟨C_p, hC_p⟩ := exists_subcritical_embedding_split hU hb (q := p)
  obtain ⟨C_q, hC_q⟩ := exists_subcritical_embedding_split hU hb (q := 2 * (p - 1))
  let K : ℝ := max 1 (‖T₁‖ * ((C_p : ℝ) ^ p + p * (C_q : ℝ) ^ (p - 1)))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K ^ (1 / p), Real.rpow_pos_of_pos hK_pos _, fun φ ↦ ?_⟩
  let u : TauCeti.W1p volume U 2 :=
    TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hp_pos : 0 < p := by linarith
  obtain ⟨hint_σ, h_limit⟩ := smooth_frontier_Lp_limit_bound hU hb hp φ
  have hu_val : TauCeti.W1p.value u =ᵐ[volume.restrict (U : Set SplitPlane)] (φ : SplitPlane → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have h_eLp_p : (eLpNorm (φ : SplitPlane → ℝ) (ENNReal.ofReal p)
      (volume.restrict (U : Set SplitPlane))).toReal ≤ (C_p : ℝ) * ‖u‖ :=
    toReal_le_coe_mul_norm_of_le_mul_enorm ((eLpNorm_congr_ae hu_val.symm).trans_le (hC_p u))
  have h_int_p : ∫ x in (U : Set SplitPlane), |φ x| ^ p ≤ ((C_p : ℝ) * ‖u‖) ^ p := by
    rw [setIntegral_abs_rpow_eq_toReal_eLpNorm φ hp_pos]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg h_eLp_p hp_pos.le
  have h_int_grad := smooth_interior_grad_term_le hb hp hC_q φ
  have h_combined : ∫ x, |φ x| ^ p ∂σ ≤ K * ‖u‖ ^ p := by
    calc ∫ x, |φ x| ^ p ∂σ
        ≤ ‖T₁‖ * (((C_p : ℝ) * ‖u‖) ^ p + p * ((C_q : ℝ) ^ (p - 1)) * ‖u‖ ^ p) :=
          h_limit.trans (mul_le_mul_of_nonneg_left (add_le_add h_int_p h_int_grad) (norm_nonneg _))
      _ = (‖T₁‖ * ((C_p : ℝ) ^ p + p * (C_q : ℝ) ^ (p - 1))) * ‖u‖ ^ p :=
          real_mul_add_rpow_factor C_p.coe_nonneg (norm_nonneg u)
      _ ≤ K * ‖u‖ ^ p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg u) p)
  exact eLpNorm_le_of_integral_abs_rpow_le φ.continuous.aestronglyMeasurable hp_pos hK_pos u
    hint_σ h_combined

private lemma eLpNorm_le_of_tendsto_Lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → Lp ℝ 2 μ} {G : Lp ℝ 2 μ} {a : ℕ → ℝ≥0∞} {a₀ : ℝ≥0∞}
    {p : ℝ} (hp : 0 < p) (hF : Tendsto F atTop (𝓝 G)) (ha : Tendsto a atTop (𝓝 a₀))
    (hbound : ∀ n, eLpNorm (F n : α → ℝ) (ENNReal.ofReal p) μ ≤ a n) :
    eLpNorm (G : α → ℝ) (ENNReal.ofReal p) μ ≤ a₀ := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp2 hF).exists_seq_tendsto_ae
  rw [eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable G),
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  have h_fatou : ∫⁻ x, ‖(G : α → ℝ) x‖ₑ ^ p ∂μ ≤ a₀ ^ p := by
    have hae_lim : ∀ᵐ x ∂μ, ‖(G : α → ℝ) x‖ₑ ^ p =
        liminf (fun k ↦ ‖(F (ns k) : α → ℝ) x‖ₑ ^ p) atTop := by
      filter_upwards [hns_ae] with x hx
      exact ((ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hx)).liminf_eq.symm
    calc ∫⁻ x, ‖(G : α → ℝ) x‖ₑ ^ p ∂μ
        = ∫⁻ x, liminf (fun k ↦ ‖(F (ns k) : α → ℝ) x‖ₑ ^ p) atTop ∂μ :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun k ↦ ∫⁻ x, ‖(F (ns k) : α → ℝ) x‖ₑ ^ p ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦ (Lp.aestronglyMeasurable (F (ns k))).eNorm.pow_const p
      _ ≤ liminf (fun k ↦ (a (ns k)) ^ p) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
          have hk := hbound (ns k)
          rw [eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (F (ns k))),
            eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le] at hk
          have hk' := ENNReal.rpow_le_rpow hk hp.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hk'
      _ = a₀ ^ p :=
          ((ENNReal.continuous_rpow_const.tendsto a₀).comp
            (ha.comp hns_mono.tendsto_atTop)).liminf_eq
  calc (∫⁻ x, ‖(G : α → ℝ) x‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (a₀ ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h_fatou (by positivity)
    _ = a₀ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma eLpNorm_frontierTraceEuclidL_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume Ω 2,
      eLpNorm (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p)
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal C * ‖u‖ₑ := by
  let e := TauCeti.PDE.euclideanSplitEquiv zero_lt_two
  obtain ⟨L, hU_lip, hU_bdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ zero_lt_two
  let U : Opens SplitPlane :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin 2))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hU_coe : (U : Set SplitPlane) = e '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := rfl
  obtain ⟨C, hC_pos, hC_smooth⟩ :=
    smooth_frontier_Lp_bound_split (U := U) (L := L) hU_lip hU_bdd hp
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  let σΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let σU : Measure SplitPlane :=
    (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))] : Measure SplitPlane).restrict
      (frontier (U : Set SplitPlane))
  have hmp_surf : MeasurePreserving e σΩ σU :=
    measurePreserving_euclideanSplitEquiv_surface_2d Ω
  have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      e.toAffineIsometryEquiv ⁻¹' (U : Set SplitPlane) := by
    rw [hU_coe]; exact (e.injective.preimage_image _).symm
  have hU_pre : (U : Set SplitPlane) =
      e.toAffineIsometryEquiv.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y; simp only [hU_coe, Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [← hxy]
    change e.symm (e x) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    rwa [e.symm_apply_apply]
  let pushL : TauCeti.W1p volume U 2 →L[ℝ] TauCeti.W1p volume Ω 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hΩ_pre
  let pullL : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume U 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv.symm hU_pre
  have hdense := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := U) (p := 2)
    (by simp) hU_lip hU_bdd
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp (hdense (pullL u))
  choose φ hφ_eq using hseq_mem
  let v : ℕ → TauCeti.W1p volume U 2 := fun n ↦
    TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))
  have hv_tendsto : Tendsto v atTop (𝓝 (pullL u)) := by
    simpa [v, hφ_eq] using hseq_tendsto
  let w : ℕ → TauCeti.W1p volume Ω 2 := fun n ↦ pushL (v n)
  have hw_tendsto : Tendsto w atTop (𝓝 u) := by
    have h1 : Tendsto w atTop (𝓝 (pushL (pullL u))) :=
      (pushL.continuous.tendsto (pullL u)).comp hv_tendsto
    have hinv : pushL (pullL u) = u :=
      TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        e.toAffineIsometryEquiv.symm hU_pre hΩ_pre u
    rwa [hinv] at h1
  have htr_tendsto : Tendsto (fun n ↦ TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ (w n))
      atTop (𝓝 (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u)) :=
    ((TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ).continuous.tendsto u).comp hw_tendsto
  have ha_tendsto : Tendsto (fun n ↦ ENNReal.ofReal C * ‖v n‖ₑ) atTop
      (𝓝 (ENNReal.ofReal C * ‖pullL u‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp hv_tendsto)
      (Or.inr ENNReal.ofReal_ne_top)
  have hmp_vol : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict (U : Set SplitPlane)) := by
    have h1 := (TauCeti.PDE.measurePreserving_euclideanSplitEquiv zero_lt_two).restrict_preimage
      U.isOpen.measurableSet
    have hΩ_pre' : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = e ⁻¹' (U : Set SplitPlane) := hΩ_pre
    rwa [← hΩ_pre'] at h1
  have hw_bound : ∀ n,
      eLpNorm (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ (w n) :
          EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) σΩ ≤ ENNReal.ofReal C * ‖v n‖ₑ := by
    intro n
    have hw_val : TauCeti.W1p.value (w n) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ (φ n : SplitPlane → ℝ) (e x) :=
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hΩ_pre (v n)).trans
        (hmp_vol.quasiMeasurePreserving.ae
          (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : U ≤ ⊤) (φ n)))
    have htr_ae := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two hΩ
      ((φ n).continuous.comp e.continuous).continuousOn hw_val
    have hmap : eLpNorm (φ n : SplitPlane → ℝ) (ENNReal.ofReal p) σU =
        eLpNorm (fun x ↦ (φ n : SplitPlane → ℝ) (e x)) (ENNReal.ofReal p) σΩ := by
      rw [← hmp_surf.map_eq]
      exact eLpNorm_map_measure (φ n).continuous.aestronglyMeasurable
        e.continuous.measurable.aemeasurable
    calc eLpNorm (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ (w n) :
            EuclideanSpace ℝ (Fin 2) → ℝ) (ENNReal.ofReal p) σΩ
        = eLpNorm (fun x ↦ (φ n : SplitPlane → ℝ) (e x)) (ENNReal.ofReal p) σΩ :=
          eLpNorm_congr_ae htr_ae
      _ = eLpNorm (φ n : SplitPlane → ℝ) (ENNReal.ofReal p) σU := hmap.symm
      _ ≤ ENNReal.ofReal C * ‖v n‖ₑ := hC_smooth (φ n)
  have hle_pull := eLpNorm_le_of_tendsto_Lp2 (by linarith) htr_tendsto ha_tendsto hw_bound
  refine hle_pull.trans ?_
  exact mul_le_mul_right
    (enorm_le_enorm_of_norm_le (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ u))
    (ENNReal.ofReal C)

/-- For every bounded Lipschitz domain `Ω ⊂ ℝ²` and every `p ∈ [2, ∞)`, the Euclidean boundary
trace maps `W^{1,2}(Ω)` continuously into `Lᵖ(∂Ω, σ)`, satisfying both the quotient-norm
estimate `‖u|_{∂Ω}‖_{Lᵖ(∂Ω)} ≤ C ‖u‖_{H^{1/2}(∂Ω)}` and `‖u|_{∂Ω}‖_{Lᵖ(∂Ω)} ≤ C ‖u‖_{H¹(Ω)}`. -/
theorem exists_lipschitz_trace_Lp_embedding
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume Ω 2,
      MeasureTheory.MemLp
        (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p)
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (MeasureTheory.eLpNorm
        (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p)
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
          C * ‖TauCeti.PDE.boundaryTraceQuotL Ω u‖ ∧
      (MeasureTheory.eLpNorm
        (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p)
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
          C * ‖u‖ := by
  obtain ⟨C, hC_pos, h_eLp_bound⟩ := eLpNorm_frontierTraceEuclidL_le hΩ hp
  let σΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hmem : MemLp
      (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) σΩ :=
    lt_of_le_of_lt (h_eLp_bound u) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
  have hreal_bound : ∀ v : TauCeti.W1p volume Ω 2,
      (eLpNorm (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ v : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) σΩ).toReal ≤ C * ‖v‖ := fun v ↦
    toReal_le_mul_norm_of_le_mul_enorm hC_pos.le (h_eLp_bound v)
  have hquot :
      (eLpNorm (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) σΩ).toReal ≤ C * ‖TauCeti.PDE.boundaryTraceQuotL Ω u‖ := by
    rw [TauCeti.PDE.boundaryTraceQuotL_apply]
    exact le_mul_norm_quotient_of_ker_le (TauCeti.w1p0Submodule volume Ω 2).toSubmodule
      (TauCeti.PDE.frontierTraceEuclidL zero_lt_two hΩ).toAddMonoidHom
      (fun w hw ↦ (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero zero_lt_two hΩ
        w).mp hw)
      (g := fun f : Lp ℝ 2 σΩ ↦ (eLpNorm (f : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) σΩ).toReal)
      hC_pos hreal_bound u
  exact ⟨hmem, hquot, hreal_bound u⟩

end TraceEmbedding

/-! ### Part 2: Unit disk geometry, surface measure, and circle parametrization bridge -/

section UnitDiskGeometry

/-- The open unit disk `D(0, 1) ⊂ ℝ²` as an element of `TopologicalSpace.Opens`. -/
def unitDisk : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `unitDisk`. -/
theorem unitDisk_def : unitDisk = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by rfl

/-- Underlying set of `unitDisk`. -/
@[simp, grind =]
theorem unitDisk_coe : (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

/-- The unit circle `S(0, 1) ⊂ ℝ²`. -/
abbrev unitCircle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

/-- The Euclidean 1-dimensional Hausdorff surface measure on `∂D(0, 1)`. -/
abbrev diskSurfaceMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))

/-- The topological boundary of the unit disk is the unit circle. -/
theorem frontier_unitDisk :
    frontier (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) = unitCircle := by
  rw [unitDisk_coe]
  exact frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero

/-- The closure of the unit disk is the closed unit ball. -/
theorem closure_unitDisk :
    closure (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) = Metric.closedBall 0 1 := by
  rw [unitDisk_coe]
  exact closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero

/-- The unit disk is a bounded Lipschitz domain in `ℝ²`. -/
theorem isBoundedLipschitzDomain_unitDisk :
    MeasureTheory.IsBoundedLipschitzDomain (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitDisk_coe]
  exact (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0)
    le_rfl le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain

/-- Canonical boundary trace operator `W^{1,2}(D(0,1)) →L[ℝ] L²(S(0,1), σ)`. -/
def diskTraceL :
    TauCeti.W1p volume unitDisk 2 →L[ℝ] MeasureTheory.Lp ℝ 2 diskSurfaceMeasure :=
  TauCeti.PDE.frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk

/-- Definitional unfolding of `diskTraceL`. -/
theorem diskTraceL_def :
    diskTraceL =
      TauCeti.PDE.frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk := by
  rfl

/-- Pointwise evaluation of `diskTraceL`. -/
@[simp, grind =]
theorem diskTraceL_apply (u : TauCeti.W1p volume unitDisk 2) :
    diskTraceL u =
      TauCeti.PDE.frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk u := by
  rfl

/-- Standard cosine-sine parametrization `AddCircle (2π) → ℝ²` of the unit circle `S(0, 1)`. -/
def circleParam (t : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  (TauCeti.circleSphereHomeomorph t : EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `circleParam`. -/
theorem circleParam_def :
    circleParam = fun t : AddCircle (2 * Real.pi) ↦
      (TauCeti.circleSphereHomeomorph t : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Pointwise evaluation of `circleParam`. -/
@[simp, grind =]
theorem circleParam_apply (t : AddCircle (2 * Real.pi)) :
    circleParam t = (TauCeti.circleSphereHomeomorph t : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- At a real angle, `circleParam t` has Euclidean coordinates `(cos t, sin t)`. -/
theorem circleParam_coe (t : ℝ) :
    circleParam (t : AddCircle (2 * Real.pi)) = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  rw [circleParam_apply]
  exact TauCeti.circleSphereHomeomorph_coe t

/-- Every point of `circleParam` lies on the unit circle. -/
theorem circleParam_mem_unitCircle (t : AddCircle (2 * Real.pi)) :
    circleParam t ∈ unitCircle := by
  rw [circleParam_apply]
  exact (TauCeti.circleSphereHomeomorph t).2

/-- Every point of `circleParam` has unit Euclidean norm. -/
theorem norm_circleParam (t : AddCircle (2 * Real.pi)) : ‖circleParam t‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (circleParam_mem_unitCircle t)

/-- `circleParam` is continuous. -/
theorem continuous_circleParam : Continuous circleParam := by
  rw [circleParam_def]
  exact continuous_subtype_val.comp TauCeti.circleSphereHomeomorph.continuous

/-- `circleParam` is a measurable embedding into `ℝ²`. -/
theorem measurableEmbedding_circleParam : MeasurableEmbedding circleParam := by
  rw [circleParam_def]
  exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_sphere).measurableEmbedding.comp
    TauCeti.circleSphereHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- `circleParam` is measurable. -/
theorem measurable_circleParam : Measurable circleParam :=
  measurableEmbedding_circleParam.measurable

private lemma toSphere_volume_fin2_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  norm_num [Real.Gamma_one]

private lemma toSphere_volume_fin2_eq :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      (ENNReal.ofReal (2 * Real.pi) •
        AddCircle.haarAddCircle (T := 2 * Real.pi)).map TauCeti.circleSphereHomeomorph := by
  have h1 := TauCeti.Probability.uniformSphereMeasure_def (E := EuclideanSpace ℝ (Fin 2))
  rw [toSphere_volume_fin2_univ] at h1
  have hne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hnetop : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ENNReal.ofReal (2 * Real.pi) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [h1, smul_smul, ENNReal.mul_inv_cancel hne0 hnetop, one_smul]
  rw [h2, ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle, Measure.map_smul]
  exact TauCeti.circleSphereHomeomorph.measurable.aemeasurable

/-- The Euclidean surface measure on `S(0, 1)` is the pushforward of `2π` times normalized
Haar measure on `AddCircle (2π)` along `circleParam`. -/
theorem diskSurfaceMeasure_eq_map_haarAddCircle :
    diskSurfaceMeasure =
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle (T := 2 * Real.pi)).map
        circleParam := by
  have h1 : diskSurfaceMeasure =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val := by
    dsimp only [diskSurfaceMeasure]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_unitDisk]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 2 - 1 := by
      rw [finrank_euclideanSpace_fin]
    rw [← hfin]
    exact TauCeti.euclideanHausdorffMeasure_restrict_sphere
  rw [h1, toSphere_volume_fin2_eq,
    Measure.map_map continuous_subtype_val.measurable TauCeti.circleSphereHomeomorph.measurable,
    circleParam_def]
  rfl

/-- The total surface measure of the unit circle is `2π`. -/
theorem diskSurfaceMeasure_univ :
    diskSurfaceMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [diskSurfaceMeasure_eq_map_haarAddCircle,
    Measure.map_apply measurable_circleParam MeasurableSet.univ, Set.preimage_univ,
    smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- `Lᵖ` norm transfer between `diskSurfaceMeasure` on `S(0, 1)` and normalized Haar measure on
`AddCircle (2π)` (with real values coerced to `ℂ` for Fourier analysis). -/
theorem eLpNorm_comp_circleParam {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f diskSurfaceMeasure) {p : ℝ} (hp : 0 < p) :
    MeasureTheory.eLpNorm f (ENNReal.ofReal p) diskSurfaceMeasure =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p)) *
        MeasureTheory.eLpNorm (fun t : AddCircle (2 * Real.pi) ↦ (f (circleParam t) : ℂ))
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  rw [diskSurfaceMeasure_eq_map_haarAddCircle] at hf ⊢
  rw [eLpNorm_map_measure hf measurable_circleParam.aemeasurable]
  have hc_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hc_ne, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hp.le, smul_eq_mul,
    ← ENNReal.ofReal_rpow_of_nonneg Real.two_pi_pos.le (by positivity)]
  congr 1
  have hcomp_m : AEStronglyMeasurable (f ∘ circleParam)
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (hf.comp_measurable measurable_circleParam).mono_ac (Measure.absolutelyContinuous_smul hc_ne)
  refine eLpNorm_congr_eNorm_ae hcomp_m
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hcomp_m) (ae_of_all _ fun t ↦ ?_)
  simp only [Function.comp_apply, ← ofReal_norm, Complex.norm_real]

/-- Integration against `diskSurfaceMeasure` equals `2π` times the Haar integral on
`AddCircle (2π)`. -/
theorem integral_diskSurfaceMeasure_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    ∫ x, f x ∂diskSurfaceMeasure =
      (2 * Real.pi) * ∫ t, f (circleParam t) ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  rw [diskSurfaceMeasure_eq_map_haarAddCircle,
    measurableEmbedding_circleParam.integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

/-- Polar-coordinate integration formula on the unit disk `D(0, 1) ⊂ ℝ²`. -/
theorem integral_unitDisk_polar {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MeasureTheory.IntegrableOn f (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), f x =
      (2 * Real.pi) * ∫ r in Set.Ioo (0 : ℝ) 1,
        r * ∫ t, f (r • circleParam t) ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  rw [unitDisk_coe, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf, finrank_euclideanSpace_fin]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [toSphere_volume_fin2_eq,
    TauCeti.circleSphereHomeomorph.isClosedEmbedding.measurableEmbedding.integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  simp only [circleParam_apply]
  ring

end UnitDiskGeometry

end Papers.arxiv_2603_00339

end
