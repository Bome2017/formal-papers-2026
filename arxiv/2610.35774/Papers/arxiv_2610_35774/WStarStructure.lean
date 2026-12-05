module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35774.Defs

import PaperLib.Analysis.CStarAlgebra.Hereditary
import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.VonNeumannAlgebra.PredualExt
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
import PaperLib.Analysis.VonNeumannAlgebra.Weights
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
import Papers.arxiv_2610_35774.EgorovOrderDensity
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Normal Functional Supremum Representation and Normality of Weights

Formalization of the von Neumann algebra structure theorem (`cnw.tex:402-458`): any norm lower
semicontinuous weight on a concrete von Neumann algebra that is completely additive on projections
is a pointwise supremum of dominated normal positive linear functionals
(`IsSupOfNormalPositiveFunctionals`), first in the semi-finite case (ultraweakly dense weight
domain) and then in general via the support projection of the weight domain, and consequently
preserves directed suprema.

## Main declarations

In `Papers.«arxiv-2610.35774»`:

* `isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc_of_isUltraweakDense`
* `isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc`
* `preservesDirectedSuprema_of_completelyAdditive_of_lsc`

## Source correspondence

* `cnw.tex` (`arXiv:2610.35774`, Section 2, `(ii) => (i)` at
  `cnw.tex:402-458`): semi-finite `F^* ⊆ M_*` argument, Zorn + non-commutative order-density on
  projections, finite-spectrum and norm spectral approximation, support-projection reduction to the
  semi-finite corner, and directed-supremum preservation.
-/

public section

universe u

open Filter Set Topology TauCeti VonNeumannAlgebra
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProduct InnerProductSpace
  NNReal lp

namespace Papers.arxiv_2610_35774

section BasicHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_coe_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2

private lemma norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have h := Complex.nonneg_iff.mp hz
  conv_lhs => rw [← eq_coe_re_of_nonneg hz]
  rw [Complex.norm_real, Real.norm_of_nonneg h.1]

private lemma nnreal_smul_nonneg {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (r : ℝ≥0) {x : E} (hx : 0 ≤ x) : 0 ≤ (r : ℂ) • x := by
  rw [Complex.coe_smul]; exact smul_nonneg r.coe_nonneg hx

private lemma sa_conj_nonneg {M : VonNeumannAlgebra H} {p x : M} (hp : IsSelfAdjoint p)
    (hx : 0 ≤ x) : 0 ≤ p * x * p := by simpa [hp.star_eq] using star_left_conjugate_nonneg hx p

private lemma sa_conj_mono {M : VonNeumannAlgebra H} {p a b : M} (hp : IsSelfAdjoint p)
    (hab : a ≤ b) : p * a * p ≤ p * b * p := by
  simpa [hp.star_eq] using star_left_conjugate_le_conjugate hab p

private lemma proj_conj_le_of_commute {M : VonNeumannAlgebra H} {p x : M}
    (hp : IsStarProjection p) (hx : 0 ≤ x) (hcomm : Commute x p) : p * x * p ≤ x := by
  have hpx : p * x * p = p * x := by rw [mul_assoc, hcomm.eq, ← mul_assoc, hp.isIdempotentElem.eq]
  have hsub : x - p * x * p = (1 - p) * x * (1 - p) := by
    rw [show (1 - p) * x * (1 - p) = x - p * x - x * p + p * x * p by noncomm_ring,
      hcomm.eq, hpx]; abel
  exact sub_nonneg.mp (hsub ▸ sa_conj_nonneg hp.one_sub.isSelfAdjoint hx)

private lemma ennreal_ofReal_hasSum {ι : Type*} {f : ι → ℝ} {S : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : HasSum f S) :
    ENNReal.ofReal S = ∑' i, ENNReal.ofReal (f i) := by
  have hsum' : HasSum (fun i ↦ ENNReal.ofReal (f i)) (ENNReal.ofReal S) :=
    ((ENNReal.continuous_ofReal.tendsto S).comp hsum).congr fun F ↦
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i
  exact hsum'.tsum_eq.symm

private lemma hasSum_of_ennreal_ofReal_tsum {ι : Type*} {f : ι → ℝ} {S : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hS : 0 ≤ S) (hbound : ∀ F : Finset ι, ∑ i ∈ F, f i ≤ S)
    (htsum : ENNReal.ofReal S = ∑' i, ENNReal.ofReal (f i)) : HasSum f S := by
  have hsumm : Summable f := summable_of_sum_le hf hbound
  exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) hS).mp
    ((ennreal_ofReal_hasSum hf hsumm.hasSum).trans htsum.symm)) ▸ hsumm.hasSum

private lemma ennreal_ofReal_ciSup {α : Type*} [Nonempty α] (f : α → ℝ)
    (hbdd : BddAbove (Set.range f)) :
    ENNReal.ofReal (⨆ a, f a) = ⨆ a, ENNReal.ofReal (f a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd a))
  by_cases htop : (⨆ a, ENNReal.ofReal (f a)) = ⊤
  · rw [htop]; exact le_top
  · set u : ℝ≥0∞ := ⨆ a, ENNReal.ofReal (f a)
    have hle (a : α) : f a ≤ u.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup (fun b ↦ ENNReal.ofReal (f b)) a)
    exact (ENNReal.ofReal_le_ofReal (ciSup_le hle)).trans_eq (ENNReal.ofReal_toReal htop)

end BasicHelpers

section CornerAndWeightDomain

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma nonneg_compressOp {p T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ compressOp p T := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_def'.mpr
    ⟨?_, fun v ↦ ?_⟩)
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, compressOp_def,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
      ← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq,
      ContinuousLinearMap.comp_assoc]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm, compressOp_apply]
    change 0 ≤ (⟪v, (cornerSubspace p).orthogonalProjectionOnto (T v.1)⟫_ℂ).re
    rw [← Submodule.adjoint_subtypeL, ContinuousLinearMap.adjoint_inner_right]
    simpa [RCLike.re_to_complex] using hp.re_inner_nonneg_right v.1

private lemma nonneg_liftCornerOp {p : H →L[ℂ] H}
    {S : cornerSubspace p →L[ℂ] cornerSubspace p} (hS : 0 ≤ S) : 0 ≤ liftCornerOp p S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at hS ⊢
  refine ⟨by rw [IsSelfAdjoint, ← liftCornerOp_star, hS.1.star_eq], fun ξ ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, liftCornerOp_apply]
  change 0 ≤ RCLike.re ⟪(cornerSubspace p).subtypeL
    (S ((cornerSubspace p).orthogonalProjectionOnto ξ)), ξ⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, Submodule.adjoint_subtypeL]
  exact hS.2 ((cornerSubspace p).orthogonalProjectionOnto ξ)

private lemma cornerEmbed_nonneg_iff {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (y : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    0 ≤ cornerEmbed M p.2 (isStarProjection_coe hp) y ↔ 0 ≤ y := by
  refine ⟨fun hy ↦ ?_,
    fun hy ↦ Subtype.coe_le_coe.mp (nonneg_liftCornerOp (Subtype.coe_le_coe.mpr hy))⟩
  have h1 : 0 ≤ compressOp (p : H →L[ℂ] H) (liftCornerOp (p : H →L[ℂ] H) y.1) :=
    nonneg_compressOp (Subtype.coe_le_coe.mpr hy)
  rwa [compressOp_liftCornerOp] at h1

private noncomputable def cornerCompress {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) :
    M →ₗ[ℂ] cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) where
  toFun x := ⟨compressOp (p : H →L[ℂ] H) (x : H →L[ℂ] H),
    compressOp_mem_cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp) x.2⟩
  map_add' _ _ := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]
  map_smul' _ _ := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]

private lemma cornerCompress_nonneg {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    {x : M} (hx : 0 ≤ x) : 0 ≤ cornerCompress hp x :=
  Subtype.coe_le_coe.mp (nonneg_compressOp (Subtype.coe_le_coe.mpr hx))

private lemma cornerCompress_norm_le {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (x : M) : ‖cornerCompress hp x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  change ‖compressOp (p : H →L[ℂ] H) (x : H →L[ℂ] H) v‖ ≤ ‖x‖ * ‖v‖
  rw [compressOp_apply]
  exact ((cornerSubspace (p : H →L[ℂ] H)).norm_orthogonalProjectionOnto_apply_le _).trans
    ((x : H →L[ℂ] H).le_opNorm v.1)

private lemma cornerEmbed_cornerCompress {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (x : M) :
    cornerEmbed M p.2 (isStarProjection_coe hp) (cornerCompress hp x) = p * x * p :=
  Subtype.ext (liftCornerOp_compressOp (isStarProjection_coe hp) (x : H →L[ℂ] H))

private lemma isUltraweakContinuous_cornerCompress {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) :
    Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (cornerCompress hp x.toElem)) := by
  let V := cornerSubspace (p : H →L[ℂ] H)
  rw [Ultraweak.isInducing_toUltraweakCLM.continuous_iff]
  have hcomp : Continuous fun B : ContinuousLinearMapUltraweak ℂ H H ↦
      ContinuousLinearMapUltraweak.ofCLM (compressOp (p : H →L[ℂ] H) B.toCLM) := by
    refine ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply fun ξ η ↦
      (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
        (lp.ampliation ℕ 2 V.subtypeL ξ) (lp.ampliation ℕ 2 V.subtypeL η)).congr fun B ↦ ?_
    rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]
    refine tsum_congr fun n ↦ ?_
    rw [lp.ampliation_apply_apply, lp.ampliation_apply_apply]
    change ⟪V.subtypeL (η n), B.toCLM (V.subtypeL (ξ n))⟫_ℂ =
      ⟪η n, V.orthogonalProjectionOnto (B.toCLM (V.subtypeL (ξ n)))⟫_ℂ
    rw [← Submodule.adjoint_subtypeL, ContinuousLinearMap.adjoint_inner_right]
  exact hcomp.comp (Ultraweak.isInducing_toUltraweakCLM (M := M)).continuous

private lemma isWeight_corner {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) {e : M} (he : IsStarProjection e) :
    CStarAlgebra.IsWeight (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he))
      (fun y ↦ φ (cornerEmbed M e.2 (isStarProjection_coe he) y)) :=
  ⟨by simp [hφ.map_zero], fun {x y} hx hy ↦ by
    simp only [map_add]
    exact hφ.map_add ((cornerEmbed_nonneg_iff he x).mpr hx) ((cornerEmbed_nonneg_iff he y).mpr hy),
   fun r {x} hx ↦ by
    simp only [map_smul]; exact hφ.map_smul r ((cornerEmbed_nonneg_iff he x).mpr hx)⟩

private lemma cornerEmbed_projSupFamily {M : VonNeumannAlgebra H} {e : M}
    (he : IsStarProjection e) {ι : Type*}
    (p : ι → cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he))
    (hp : ∀ i, IsStarProjection (p i)) :
    cornerEmbed M e.2 (isStarProjection_coe he) (projSupFamily p) =
      projSupFamily (fun i ↦ cornerEmbed M e.2 (isStarProjection_coe he) (p i)) := by
  let he_coe := isStarProjection_coe he
  let ιE := cornerEmbed M e.2 he_coe
  let q : ι → M := fun i ↦ ιE (p i)
  have hq (i : ι) : IsStarProjection (q i) := (hp i).map ιE
  have hP : IsStarProjection (ιE (projSupFamily p)) := (isStarProjection_projSupFamily p).map ιE
  have hQ : IsStarProjection (projSupFamily q) := isStarProjection_projSupFamily q
  refine StarProjection.ProjLe.antisymm hP hQ ?_ ?_
  · have hq_le_e (i : ι) : StarProjection.ProjLe (q i) e := by
      rw [StarProjection.projLe_iff]
      exact Subtype.ext (mul_liftCornerOp_eq he_coe (p i).1).2
    have hQ_le_e : StarProjection.ProjLe (projSupFamily q) e := projSupFamily_projLe hq he hq_le_e
    have hQe : (projSupFamily q : H →L[ℂ] H) * e = projSupFamily q :=
      congrArg Subtype.val hQ_le_e.mul_eq
    have heQ : (e : H →L[ℂ] H) * projSupFamily q = projSupFamily q := by
      simpa [star_mul, he_coe.isSelfAdjoint.star_eq,
        (isStarProjection_coe hQ).isSelfAdjoint.star_eq] using congrArg star hQe
    let qC := cornerCompress he (projSupFamily q)
    have hιqC : ιE qC = projSupFamily q := by
      rw [cornerEmbed_cornerCompress]
      exact Subtype.ext (by change (e : H →L[ℂ] H) * projSupFamily q * e = _; rw [heQ, hQe])
    have hqC_proj : IsStarProjection qC := by
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · refine Function.LeftInverse.injective (compressOp_liftCornerOp (e : H →L[ℂ] H)) ?_
        change liftCornerOp (e : H →L[ℂ] H) (qC.1 * qC.1) = liftCornerOp (e : H →L[ℂ] H) qC.1
        rw [liftCornerOp_mul]
        exact congrArg (fun z : M ↦ (z : H →L[ℂ] H)) (hιqC.symm ▸ hQ.isIdempotentElem.eq)
      · refine Function.LeftInverse.injective (compressOp_liftCornerOp (e : H →L[ℂ] H)) ?_
        change liftCornerOp (e : H →L[ℂ] H) (star qC.1) = liftCornerOp (e : H →L[ℂ] H) qC.1
        rw [liftCornerOp_star]
        exact congrArg (fun z : M ↦ (z : H →L[ℂ] H)) (hιqC.symm ▸ hQ.isSelfAdjoint.star_eq)
    have hpi_le (i : ι) : StarProjection.ProjLe (p i) qC := by
      rw [StarProjection.projLe_iff]
      apply cornerEmbed_injective M e.2 he_coe
      rw [map_mul, hιqC]
      exact (projLe_projSupFamily q hq i).mul_eq
    simpa [hιqC] using (projSupFamily_projLe hp hqC_proj hpi_le).map ιE
  · exact projSupFamily_projLe hq hP fun i ↦ (projLe_projSupFamily p hp i).map ιE

private lemma weightDomain_le_weightLeftIdeal {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) :
    (CStarAlgebra.weightDomain M φ hφ).toSubmodule ≤ CStarAlgebra.weightLeftIdeal M φ hφ := by
  rw [CStarAlgebra.weightDomain_toSubmodule]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, ha, -, rfl⟩
  exact CStarAlgebra.mul_mem_weightLeftIdeal hφ (star b) ha

private lemma isHereditary_weightDomainClosure {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) :
    ((CStarAlgebra.weightDomain M φ hφ).topologicalClosure).IsHereditary := by
  let D := CStarAlgebra.weightDomain M φ hφ
  let A := D.topologicalClosure
  have hcl : IsClosed (A : Set M) := NonUnitalStarSubalgebra.isClosed_topologicalClosure D
  refine NonUnitalStarSubalgebra.isHereditary_of_nonneg_sandwich hcl fun b hb_mem hb0 a ha0 ↦ ?_
  have hsand (y : M) (hy : y ∈ D) : star y * a * y ∈ D := by
    let s : M := CFC.sqrt a
    have hsy : s * y ∈ CStarAlgebra.weightLeftIdeal M φ hφ :=
      CStarAlgebra.mul_mem_weightLeftIdeal hφ s (weightDomain_le_weightLeftIdeal hφ hy)
    have heq : star (s * y) * (s * y) = star y * a * y := by
      rw [star_mul, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
        show star y * s * (s * y) = star y * (s * s) * y by noncomm_ring,
        CFC.sqrt_mul_sqrt_self a ha0]
    exact heq ▸ CStarAlgebra.star_mul_mem_weightDomain hφ hsy hsy
  have hmem : star b * a * b ∈ A := map_mem_closure (f := fun y : M ↦ star y * a * y)
    ((continuous_star.mul continuous_const).mul continuous_id) hb_mem hsand
  rwa [hb0.isSelfAdjoint.star_eq] at hmem

private lemma exists_mem_weightDomain_nonneg_norm_le_one_dist_lt {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ)
    {b : M} (hb_mem : b ∈ (CStarAlgebra.weightDomain M φ hφ).topologicalClosure)
    (hb0 : 0 ≤ b) (hb1 : ‖b‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ CStarAlgebra.weightDomain M φ hφ, 0 ≤ a ∧ ‖a‖ ≤ 1 ∧ ‖a - b‖ < ε := by
  let D := CStarAlgebra.weightDomain M φ hφ
  let A := D.topologicalClosure
  have : IsClosed (A : Set M) := NonUnitalStarSubalgebra.isClosed_topologicalClosure D
  let s : M := cfcₙ Real.sqrt b
  have : Continuous Real.sqrt := Real.continuous_sqrt
  have hs_mem : s ∈ A := cfcₙ_mem Real.sqrt hb_mem
  have hs_nn : 0 ≤ s := cfcₙ_nonneg fun t _ ↦ Real.sqrt_nonneg t
  have hss : star s * s = b := by
    rw [hs_nn.isSelfAdjoint.star_eq]
    change cfcₙ Real.sqrt b * cfcₙ Real.sqrt b = b
    rw [← cfcₙ_mul Real.sqrt Real.sqrt b]
    exact (cfcₙ_congr fun t ht ↦
      Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg b hb0 t ht)).trans
      (cfcₙ_id' ℝ b hb0.isSelfAdjoint)
  have hpre : {y : M | ‖star y * y - b‖ < ε / 2} ∈ 𝓝 s := by
    have hcont : ContinuousAt (fun y : M ↦ star y * y) s :=
      (continuous_star.mul continuous_id).continuousAt
    rw [← hss]
    exact Filter.mem_of_superset (hcont (Metric.ball_mem_nhds (star s * s) (half_pos hε)))
      fun y hy ↦ by simpa [dist_eq_norm] using hy
  obtain ⟨y, hy_ball, hyD⟩ := mem_closure_iff_nhds.mp hs_mem _ hpre
  let z : M := star y * y
  have hzD : z ∈ D := D.mul_mem (D.star_mem' hyD) hyD
  let r : ℝ := max 1 ‖z‖
  have hr1 : 1 ≤ r := le_max_left 1 ‖z‖
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let a : M := r⁻¹ • z
  have ha_mem : a ∈ D := by
    rw [show a = ((r⁻¹ : ℝ) : ℂ) • z from (Complex.coe_smul r⁻¹ z).symm]
    exact D.smul_mem _ hzD
  have ha0 : 0 ≤ a := smul_nonneg (inv_nonneg.mpr hr_pos.le) (star_mul_self_nonneg y)
  have ha1 : ‖a‖ ≤ 1 := by
    dsimp [a]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_le_iff₀ hr_pos, mul_one]
    exact le_max_right 1 ‖z‖
  have haz : ‖a - z‖ ≤ ‖z - b‖ := by
    have hdiff : a - z = (r⁻¹ - 1 : ℝ) • z := by
      dsimp [a]; rw [sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hr1)), neg_sub]
    rcases le_total ‖z‖ 1 with hz1 | hz1
    · rw [show r = 1 from max_eq_left hz1, inv_one, sub_self, zero_mul]; exact norm_nonneg _
    · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
      rw [show r = ‖z‖ from max_eq_right hz1, sub_mul, one_mul, inv_mul_cancel₀ hz_pos.ne']
      exact (sub_le_sub_left hb1 ‖z‖).trans (norm_sub_norm_le z b)
  have hy_lt : ‖z - b‖ < ε / 2 := hy_ball
  exact ⟨a, ha_mem, ha0, ha1, (norm_sub_le_norm_sub_add_norm_sub a z b).trans_lt (by linarith)⟩

end CornerAndWeightDomain

section SemifiniteTheorem

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isWeight_subalgebra {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) (B : NonUnitalStarSubalgebra ℂ M) [IsClosed (B : Set M)] :
    CStarAlgebra.IsWeight B (fun b : B ↦ φ b) :=
  ⟨hφ.map_zero,
   fun {x y} hx hy ↦ hφ.map_add
     (show (0 : M) ≤ (x : M) from Subtype.coe_le_coe.mpr hx)
     (show (0 : M) ≤ (y : M) from Subtype.coe_le_coe.mpr hy),
   fun r {x} hx ↦ hφ.map_smul r (show (0 : M) ≤ (x : M) from Subtype.coe_le_coe.mpr hx)⟩

private lemma isNormLowerSemicontinuous_subalgebra {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ)
    (B : NonUnitalStarSubalgebra ℂ M) [IsClosed (B : Set M)] :
    CStarAlgebra.IsNormLowerSemicontinuous B (fun b : B ↦ φ b) := by
  let _ : StarOrderedRing B := Subtype.starOrderedRing B
  rw [CStarAlgebra.isNormLowerSemicontinuous_iff_forall_tendsto]
  intro x a hx ha hlim
  exact hlsc.le_liminf (fun n ↦ (x n : M)) (a : M)
    (fun n ↦ show (0 : M) ≤ (x n : M) from Subtype.coe_le_coe.mpr (hx n))
    (show (0 : M) ≤ (a : M) from Subtype.coe_le_coe.mpr ha)
    ((continuous_subtype_val.tendsto a).comp hlim)

private lemma one_sub_spectralProjGt_half_le {M : VonNeumannAlgebra H} {a : M}
    (ha0 : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) :
    1 - spectralProjGt a ha0 (1 / 2) ≤ ((2 : ℝ) : ℂ) • (1 - a) ∧
      spectralProjGt a ha0 (1 / 2) ≤ ((2 : ℝ) : ℂ) • a := by
  have h_alg : ∀ (e f : M), IsStarProjection e → IsStarProjection f → 1 - e = f → Commute a f →
      f * a * f ≤ ((1 / 2 : ℝ) : ℂ) • f → ((1 / 2 : ℝ) : ℂ) • e ≤ e * a * e →
      1 - e ≤ ((2 : ℝ) : ℂ) • (1 - a) ∧ e ≤ ((2 : ℝ) : ℂ) • a := by
    intro e f he hf h1e hcomm hspec_le hlow
    have hle_1a := proj_conj_le_of_commute hf
      (sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).mp ha1))
      ((Commute.one_left f).sub_left hcomm)
    have hf_low : ((1 / 2 : ℝ) : ℂ) • f ≤ f * (1 - a) * f := by
      rw [← sub_nonneg]
      have hsum : ((1 / 2 : ℝ) : ℂ) • f + ((1 / 2 : ℝ) : ℂ) • f = f := by
        rw [← add_smul]; norm_num
      have heq :
          f * (1 - a) * f - ((1 / 2 : ℝ) : ℂ) • f = ((1 / 2 : ℝ) : ℂ) • f - f * a * f := by
        rw [show f * (1 - a) * f = f - f * a * f by
          rw [mul_sub, mul_one, sub_mul, hf.isIdempotentElem.eq]]
        nth_rw 1 [← hsum]
        abel
      rw [heq, sub_nonneg]; exact hspec_le
    have h1 : f ≤ ((2 : ℝ) : ℂ) • (f * (1 - a) * f) := by
      have hm := smul_le_smul_of_nonneg_left hf_low (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Complex.coe_smul (2 : ℝ), ← Complex.coe_smul (2 : ℝ), smul_smul] at hm
      rwa [show ((2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul] at hm
    have hf_le_2 : 1 - e ≤ ((2 : ℝ) : ℂ) • (1 - a) := h1e.symm ▸ h1.trans (by
      rw [Complex.coe_smul, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_left hle_1a (by norm_num))
    have he_eq : e = 1 - f := by rw [← h1e, sub_sub_cancel]
    have he_le := proj_conj_le_of_commute he ha0
      (he_eq ▸ (Commute.one_right a).sub_right hcomm)
    have he_le_2a : e ≤ ((2 : ℝ) : ℂ) • a := by
      have hm := smul_le_smul_of_nonneg_left (hlow.trans he_le) (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Complex.coe_smul (2 : ℝ), ← Complex.coe_smul (2 : ℝ), smul_smul] at hm
      rwa [show ((2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul] at hm
    exact ⟨hf_le_2, he_le_2a⟩
  exact h_alg _ _ (isStarProjection_spectralProjGt a ha0 (1 / 2))
    (isStarProjection_spectralProjLe a ha0 (1 / 2)) (by rw [spectralProjGt_def, sub_sub_cancel])
    (commute_spectralProjLe a ha0 (1 / 2)) (spectralProjLe_mul_le a ha0 (1 / 2))
    (le_spectralProjGt_mul a ha0 (1 / 2))

private lemma positiveLinearMap_map_finset_sum {E : Type*} [NonUnitalCStarAlgebra E]
    [PartialOrder E] (θ : E →ₚ[ℂ] ℂ) {ι : Type*} (F : Finset ι)
    (p : ι → E) : θ (∑ i ∈ F, p i) = ∑ i ∈ F, θ (p i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add θ, ih]

private lemma isCompletelyAdditiveOnProj_corner_of_weight {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) (hadd : IsCompletelyAdditiveOnProjections M φ)
    {e : M} (he : IsStarProjection e)
    (θ : cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he) →ₚ[ℂ] ℂ)
    (hθ_eq : ∀ a : cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he),
      0 ≤ a → φ (cornerEmbed M e.2 (isStarProjection_coe he) a) = ENNReal.ofReal (θ a).re) :
    (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he)).IsCompletelyAdditiveOnProj θ := by
  intro ι p hp horth
  let he_coe := isStarProjection_coe he
  let q : ι → M := fun i ↦ cornerEmbed M e.2 he_coe (p i)
  have hq_proj (i : ι) : IsStarProjection (q i) := (hp i).map (cornerEmbed M e.2 he_coe)
  have hq_orth (i j : ι) (hij : i ≠ j) : q i * q j = 0 := by simp [q, ← map_mul, horth i j hij]
  have htsum_enn : ENNReal.ofReal (θ (projSupFamily p)).re =
      ∑' i, ENNReal.ofReal (θ (p i)).re := by
    rw [← hθ_eq (projSupFamily p) (isStarProjection_projSupFamily p).nonneg]
    change φ (cornerEmbed M e.2 he_coe (projSupFamily p)) = _
    rw [cornerEmbed_projSupFamily he p hp, hadd.map_projSupFamily hφ.map_zero q hq_proj hq_orth]
    exact tsum_congr fun i ↦ hθ_eq (p i) (hp i).nonneg
  have hbound (F : Finset ι) : ∑ i ∈ F, (θ (p i)).re ≤ (θ (projSupFamily p)).re := by
    have hpF :=
      isStarProjection_finset_sum F p (fun i _ ↦ hp i) (fun i _ j _ hij ↦ horth i j hij)
    have hle : StarProjection.ProjLe (∑ i ∈ F, p i) (projSupFamily p) := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (projLe_projSupFamily p hp i).mul_eq
    have hnn := (Complex.nonneg_iff.mp (θ.map_nonneg
      (hle.isStarProjection_sub hpF (isStarProjection_projSupFamily p)).nonneg)).1
    have hdiff : θ (projSupFamily p) =
        θ (projSupFamily p - ∑ i ∈ F, p i) + ∑ i ∈ F, θ (p i) := by
      rw [← positiveLinearMap_map_finset_sum θ F p, ← map_add θ, sub_add_cancel]
    linarith [show (θ (projSupFamily p)).re = (θ (projSupFamily p - ∑ i ∈ F, p i)).re +
      ∑ i ∈ F, (θ (p i)).re by rw [hdiff, Complex.add_re, Complex.re_sum]]
  exact hasSum_of_ennreal_ofReal_tsum
    (fun i ↦ (Complex.nonneg_iff.mp (θ.map_nonneg (hp i).nonneg)).1)
    (Complex.nonneg_iff.mp (θ.map_nonneg (isStarProjection_projSupFamily p).nonneg)).1
    hbound htsum_enn

private lemma exists_normalPositiveFunctional_compress {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) (hadd : IsCompletelyAdditiveOnProjections M φ)
    (ωt : M →ₚ[ℂ] ℂ) (hωt_le : ∀ x : M, 0 ≤ x → ENNReal.ofReal (ωt x).re ≤ φ x)
    {e : M} (he : IsStarProjection e) (hφ_e : φ e < ⊤) :
    ∃ ωₙ : NormalPositiveFunctional M, ∀ x : M, ωₙ x = ωt (e * x * e) := by
  let he_coe := isStarProjection_coe he
  let C := cornerVonNeumannAlgebra M e.2 he_coe
  have hφC_one : φ (cornerEmbed M e.2 he_coe (1 : C)) < ⊤ := by
    rwa [show cornerEmbed M e.2 he_coe (1 : C) = e from Subtype.ext (liftCornerOp_one he_coe)]
  obtain ⟨θ, hθ_eq⟩ :=
    CStarAlgebra.positiveLinearMapOfWeightOfFinite (isWeight_corner hφ he) hφC_one
  have hθ_add : C.IsCompletelyAdditiveOnProj θ :=
    isCompletelyAdditiveOnProj_corner_of_weight hφ hadd he θ hθ_eq
  let ψC : C →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun y ↦ ωt (cornerEmbed M e.2 he_coe y)
          map_add' := fun x y ↦ by rw [map_add (cornerEmbed M e.2 he_coe), map_add ωt]
          map_smul' := fun c x ↦ by rw [map_smul (cornerEmbed M e.2 he_coe), map_smul ωt]; rfl }
      monotone' := fun {x y} hxy ↦
        ωt.monotone' (sub_nonneg.mp ((cornerEmbed_nonneg_iff he _).mpr (sub_nonneg.mpr hxy))) }
  have hψC_le : ψC ≤ θ := by
    rw [PositiveLinearMap.le_iff]
    intro y hy
    have h1 : ENNReal.ofReal (ψC y).re ≤ ENNReal.ofReal (θ y).re := by
      rw [← hθ_eq y hy]
      exact hωt_le (cornerEmbed M e.2 he_coe y) ((cornerEmbed_nonneg_iff he y).mpr hy)
    rw [← eq_coe_re_of_nonneg (ψC.map_nonneg hy), ← eq_coe_re_of_nonneg (θ.map_nonneg hy)]
    exact Complex.real_le_real.mpr
      ((ENNReal.ofReal_le_ofReal_iff (Complex.nonneg_iff.mp (θ.map_nonneg hy)).1).mp h1)
  have hψC_uw : C.IsUltraweakContinuousFunctional ψC :=
    isUltraweakContinuousFunctional_of_le_normal hψC_le
      (isUltraweakContinuousFunctional_of_completelyAdditive_proj hθ_add)
  let ωₙP : M →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ ωt (e * x * e)
          map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add ωt]
          map_smul' := fun c x ↦ by rw [mul_smul_comm, smul_mul_assoc, map_smul ωt]; rfl }
      monotone' := fun {x y} hxy ↦ ωt.monotone' (sa_conj_mono he.isSelfAdjoint hxy) }
  have hωₙ_uw : M.IsUltraweakContinuousFunctional ωₙP :=
    isUltraweakContinuousFunctional_iff.mpr
      (((isUltraweakContinuousFunctional_iff.mp hψC_uw).comp
        (isUltraweakContinuous_cornerCompress he)).congr fun x ↦
          congrArg ωt (cornerEmbed_cornerCompress he x.toElem))
  exact ⟨⟨ωₙP, hωₙ_uw⟩, fun _ ↦ rfl⟩

private lemma norm_sub_compress_le {M : VonNeumannAlgebra H} (ωt : M →ₚ[ℂ] ℂ)
    (ωtP : M →P[ℂ] ℂ) (hωtP : ∀ x : M, (ωtP : M →L[ℂ] ℂ) x = ωt x)
    {e : M} (he : IsStarProjection e) (ωₙ : NormalPositiveFunctional M)
    (hωₙ : ∀ x : M, ωₙ x = ωt (e * x * e)) :
    ‖ωtP.toContinuousLinearMap - ωₙ.toStrongDual‖ ≤
      2 * Real.sqrt (‖ωtP.toContinuousLinearMap‖ * (ωt (1 - e)).re) := by
  let N : ℝ := ‖ωtP.toContinuousLinearMap‖
  have hN_nn : 0 ≤ N := norm_nonneg _
  have he1 := he.one_sub
  have hre : ‖ωt (1 - e)‖ = (ωt (1 - e)).re := norm_eq_re_of_nonneg (ωt.map_nonneg he1.nonneg)
  have h1e_nn : 0 ≤ (ωt (1 - e)).re := (Complex.nonneg_iff.mp (ωt.map_nonneg he1.nonneg)).1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdiff : ωt x - ωₙ x = ωt ((1 - e) * x) + ωt (e * x * (1 - e)) := by
    rw [hωₙ x, ← map_sub, ← map_add]; congr 1; noncomm_ring
  have hcs1 : ‖ωt ((1 - e) * x)‖ ≤ Real.sqrt (N * (ωt (1 - e)).re) * ‖x‖ := by
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ωt (1 - e) x
    rw [he1.isSelfAdjoint.star_eq, he1.isIdempotentElem.eq, hre] at hcs
    have hxx : ‖ωt (star x * x)‖ ≤ N * ‖x‖ ^ 2 := by
      rw [← hωtP]
      exact ((ωtP : M →L[ℂ] ℂ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq (by rw [norm_star, sq])) hN_nn)
    have hsq : ‖ωt ((1 - e) * x)‖ ^ 2 ≤ (Real.sqrt (N * (ωt (1 - e)).re) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_nn h1e_nn)]
      exact hcs.trans ((mul_le_mul_of_nonneg_left hxx h1e_nn).trans_eq (by ring))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hcs2 : ‖ωt (e * x * (1 - e))‖ ≤ Real.sqrt (N * (ωt (1 - e)).re) * ‖x‖ := by
    have hcs := PositiveLinearMap.norm_map_mul_star_sq_le ωt (e * x) (1 - e)
    rw [he1.isSelfAdjoint.star_eq, he1.isIdempotentElem.eq, hre] at hcs
    have hxx : ‖ωt ((e * x) * star (e * x))‖ ≤ N * ‖x‖ ^ 2 := by
      have hex : ‖e * x‖ ≤ ‖x‖ := (norm_mul_le e x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (isStarProjection_coe he).norm_le)
      have hsq_le : ‖(e * x) * star (e * x)‖ ≤ ‖x‖ ^ 2 := (norm_mul_le _ _).trans <| by
        rw [norm_star, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hex 2
      rw [← hωtP]
      exact ((ωtP : M →L[ℂ] ℂ).le_opNorm _).trans (mul_le_mul_of_nonneg_left hsq_le hN_nn)
    have hsq : ‖ωt (e * x * (1 - e))‖ ^ 2 ≤ (Real.sqrt (N * (ωt (1 - e)).re) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_nn h1e_nn)]
      exact hcs.trans ((mul_le_mul_of_nonneg_right hxx h1e_nn).trans_eq (by ring))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [sub_apply, NormalPositiveFunctional.toStrongDual_apply, hωtP, hdiff]
  calc ‖ωt ((1 - e) * x) + ωt (e * x * (1 - e))‖
      ≤ ‖ωt ((1 - e) * x)‖ + ‖ωt (e * x * (1 - e))‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt (N * (ωt (1 - e)).re) * ‖x‖ := by linarith [hcs1, hcs2]

private lemma exists_normalPositiveFunctional_of_le_weight {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ)
    (hadd : IsCompletelyAdditiveOnProjections M φ)
    (ω : (CStarAlgebra.weightDomain M φ hφ).topologicalClosure →ₚ[ℂ] ℂ)
    (hω_le : ∀ x : (CStarAlgebra.weightDomain M φ hφ).topologicalClosure,
      0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x) :
    ∃ ψ : NormalPositiveFunctional M,
      (∀ a : (CStarAlgebra.weightDomain M φ hφ).topologicalClosure, ψ a = ω a) ∧
      (∀ x : M, 0 ≤ x → ENNReal.ofReal (ψ x).re ≤ φ x) := by
  let D := CStarAlgebra.weightDomain M φ hφ
  let A := D.topologicalClosure
  have : IsClosed (A : Set M) := NonUnitalStarSubalgebra.isClosed_topologicalClosure D
  let _ : StarOrderedRing A := Subtype.starOrderedRing A
  obtain ⟨ωt, hωt_ext, hωt_norm⟩ := CStarAlgebra.exists_positiveLinearMap_extension_norm_eq A ω
  have hωt_le : ∀ x : M, 0 ≤ x → ENNReal.ofReal (ωt x).re ≤ φ x := by
    intro x hx
    by_cases hfin : φ x < ⊤
    · have hxA : x ∈ A :=
        D.le_topologicalClosure (CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top hφ hx hfin)
      simpa [hωt_ext ⟨x, hxA⟩] using
        hω_le ⟨x, hxA⟩ (show (0 : A) ≤ ⟨x, hxA⟩ from Subtype.coe_le_coe.mp hx)
    · simp [top_le_iff.mp (not_lt.mp hfin)]
  let ωP : A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
  let ωtP : M →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ωt
  have hωtP_apply (z : M) : (ωtP : M →L[ℂ] ℂ) z = ωt z := by
    dsimp only [ωtP]
    rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap,
      PositiveContinuousLinearMap.coe_ofClass]
  let N : ℝ := ‖(ωtP : M →L[ℂ] ℂ)‖
  have hN_nn : 0 ≤ N := norm_nonneg _
  have hωt_one : (ωt 1).re = N := by
    have h1 : (N : ℂ) = (ωtP : M →L[ℂ] ℂ) 1 :=
      ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp fun _ _ hxy ↦ by
        rw [hωtP_apply, hωtP_apply]; exact ωt.monotone' hxy
    rw [hωtP_apply] at h1
    exact (congrArg Complex.re h1).symm.trans (Complex.ofReal_re N)
  let l : Filter A := CStarAlgebra.approximateUnit A
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hω_tend : Tendsto (fun b : A ↦ ω b) l (𝓝 (N : ℂ)) := by
    simpa [ωP, hωt_norm.symm] using ωP.tendsto_nhds_opNorm hl
  have hseq (n : ℕ) : ∃ a : M, a ∈ D ∧ 0 ≤ a ∧ ‖a‖ ≤ 1 ∧ N - (ωt a).re < ((n : ℝ) + 1)⁻¹ := by
    have hev : ∀ᶠ b : A in l, 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ dist (ω b) (N : ℂ) < ((n : ℝ) + 1)⁻¹ / 2 :=
      hl.eventually_nonneg.and (hl.eventually_norm.and
        (hω_tend.eventually (Metric.ball_mem_nhds (N : ℂ) (show 0 < ((n : ℝ) + 1)⁻¹ / 2 by
          positivity))))
    obtain ⟨b, hb0, hb1, hb_dist⟩ := hev.exists
    rw [dist_eq_norm] at hb_dist
    have hε : 0 < ((n : ℝ) + 1)⁻¹ / (2 * (N + 1)) := by positivity
    obtain ⟨a, haD, ha0, ha1, hab⟩ := exists_mem_weightDomain_nonneg_norm_le_one_dist_lt hφ b.2
      (show (0 : M) ≤ (b : M) from Subtype.coe_le_coe.mpr hb0) hb1 hε
    have hdiff_re : |(ωt a).re - (ω b).re| < ((n : ℝ) + 1)⁻¹ / 2 := by
      rw [← hωt_ext b, ← Complex.sub_re, ← map_sub]
      calc |(ωt (a - b)).re| ≤ ‖ωt (a - b)‖ := Complex.abs_re_le_norm _
        _ ≤ N * ‖a - b‖ := by
            rw [← hωtP_apply]; exact (ωtP : M →L[ℂ] ℂ).le_opNorm (a - b)
        _ ≤ N * (((n : ℝ) + 1)⁻¹ / (2 * (N + 1))) := mul_le_mul_of_nonneg_left hab.le hN_nn
        _ < (N + 1) * (((n : ℝ) + 1)⁻¹ / (2 * (N + 1))) := mul_lt_mul_of_pos_right (by linarith) hε
        _ = ((n : ℝ) + 1)⁻¹ / 2 := by field_simp [(by positivity : N + 1 ≠ 0)]
    have hb_re : |N - (ω b).re| < ((n : ℝ) + 1)⁻¹ / 2 := by
      have h2 : |N - (ω b).re| ≤ ‖ω b - (N : ℂ)‖ := by
        simpa [abs_sub_comm, Complex.sub_re] using Complex.abs_re_le_norm (ω b - (N : ℂ))
      exact h2.trans_lt hb_dist
    exact ⟨a, haD, ha0, ha1, by linarith [abs_lt.mp hdiff_re, abs_lt.mp hb_re]⟩
  choose aSeq haD ha0 ha1 ha_re using hseq
  let eSeq : ℕ → M := fun n ↦ spectralProjGt (aSeq n) (ha0 n) (1 / 2)
  have he_proj (n : ℕ) : IsStarProjection (eSeq n) :=
    isStarProjection_spectralProjGt (aSeq n) (ha0 n) (1 / 2)
  have h1e_re_tend : Tendsto (fun n ↦ (ωt (1 - eSeq n)).re) atTop (𝓝 0) := by
    have hbound (n : ℕ) : (ωt (1 - eSeq n)).re ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
      have hf_le_2 : 1 - eSeq n ≤ ((2 : ℝ) : ℂ) • (1 - aSeq n) :=
        (one_sub_spectralProjGt_half_le (ha0 n) (ha1 n)).1
      have hω_le1 : (ωt (1 - eSeq n)).re ≤ (ωt (((2 : ℝ) : ℂ) • (1 - aSeq n))).re := by
        have hp := (Complex.nonneg_iff.mp (ωt.map_nonneg (sub_nonneg.mpr hf_le_2))).1
        rwa [map_sub, Complex.sub_re, sub_nonneg] at hp
      have hω_2 : (ωt (((2 : ℝ) : ℂ) • (1 - aSeq n))).re = 2 * (N - (ωt (aSeq n)).re) := by
        rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, map_sub, Complex.sub_re, hωt_one]
      exact hω_le1.trans (hω_2 ▸ mul_le_mul_of_nonneg_left (ha_re n).le (by norm_num))
    refine squeeze_zero
      (fun n ↦ (Complex.nonneg_iff.mp (ωt.map_nonneg (he_proj n).one_sub.nonneg)).1) hbound ?_
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hω_n_norm (n : ℕ) : ∃ ωₙ : NormalPositiveFunctional M,
      ∀ x : M, ωₙ x = ωt (eSeq n * x * eSeq n) :=
    exists_normalPositiveFunctional_compress hφ hadd ωt hωt_le (he_proj n) <| by
      have he_le_2a : eSeq n ≤ ((2 : ℝ) : ℂ) • aSeq n :=
        (one_sub_spectralProjGt_half_le (ha0 n) (ha1 n)).2
      refine (hφ.mono (he_proj n).nonneg he_le_2a).trans_lt ?_
      rw [Complex.coe_smul, hφ.smul_real (by norm_num) (ha0 n)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (CStarAlgebra.lt_top_of_mem_weightDomain_of_nonneg hφ (haD n) (ha0 n))
  choose ωSeq hωSeq_eq using hω_n_norm
  have hnorm_tend : Tendsto (fun n ↦ ‖ωtP.toContinuousLinearMap - (ωSeq n).toStrongDual‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_sub_compress_le ωt ωtP hωtP_apply (he_proj n) (ωSeq n) (hωSeq_eq n)) ?_
    have hlim : Tendsto (fun n ↦ 2 * Real.sqrt (N * (ωt (1 - eSeq n)).re))
        atTop (𝓝 (2 * Real.sqrt (N * 0))) :=
      ((Real.continuous_sqrt.tendsto (N * 0)).comp (h1e_re_tend.const_mul N)).const_mul 2
    rwa [mul_zero, Real.sqrt_zero, mul_zero] at hlim
  have hωt_uw : M.IsUltraweakContinuousFunctional ωt := by
    have hcl : ωtP.toContinuousLinearMap ∈
        {f : StrongDual ℂ M | M.IsUltraweakContinuousFunctional f} := by
      refine (isClosed_setOf_isUltraweakContinuousFunctional M).closure_subset
        (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hnorm_tend (Metric.ball_mem_nhds 0 hε))
      refine ⟨(ωSeq n).toStrongDual, ?_, by
        simpa [dist_eq_norm, Real.norm_of_nonneg (norm_nonneg _)] using hn n le_rfl⟩
      exact isUltraweakContinuousFunctional_iff.mpr
        ((isUltraweakContinuousFunctional_iff.mp (ωSeq n).isUltraweakContinuous).congr
          fun x ↦ (NormalPositiveFunctional.toStrongDual_apply (ωSeq n) x.toElem).symm)
    exact isUltraweakContinuousFunctional_iff.mpr
      ((isUltraweakContinuousFunctional_iff.mp hcl).congr fun x ↦ hωtP_apply x.toElem)
  exact ⟨⟨ωt, hωt_uw⟩, fun a ↦ hωt_ext a, hωt_le⟩

private lemma phi_eq_iSup_of_mem_weightDomainClosure {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ)
    (hadd : IsCompletelyAdditiveOnProjections M φ)
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ)
    {x : M} (hxA : x ∈ (CStarAlgebra.weightDomain M φ hφ).topologicalClosure) (hx0 : 0 ≤ x) :
    φ x = ⨆ (ω : {ω : NormalPositiveFunctional M //
      ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 x).re := by
  let A := (CStarAlgebra.weightDomain M φ hφ).topologicalClosure
  have : IsClosed (A : Set M) := NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  let _ : StarOrderedRing A := Subtype.starOrderedRing A
  refine le_antisymm ?_ (iSup_le fun ω ↦ ω.2 x hx0)
  have hcombes := (CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_positiveLinearMap
    (isWeight_subalgebra hφ A)).mp (isNormLowerSemicontinuous_subalgebra hlsc A)
    ⟨x, hxA⟩ (show (0 : A) ≤ ⟨x, hxA⟩ from Subtype.coe_le_coe.mp hx0)
  dsimp only at hcombes
  rw [hcombes]
  refine iSup_le fun ωA ↦ ?_
  obtain ⟨ψ, hψ_ext, hψ_le⟩ := exists_normalPositiveFunctional_of_le_weight hφ hadd ωA.1 ωA.2
  exact le_iSup_of_le ⟨ψ, hψ_le⟩ (by rw [hψ_ext ⟨x, hxA⟩])

private lemma proj_partition_of_isUltraweakDense {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ)
    (hdense : M.IsUltraweakDense ((CStarAlgebra.weightDomain M φ hφ).topologicalClosure : Set M))
    {r : M} (hr : IsStarProjection r) :
    ∃ S : Set M, (∀ p ∈ S, p ≠ 0 ∧ IsStarProjection p ∧ StarProjection.ProjLe p r ∧
        p ∈ (CStarAlgebra.weightDomain M φ hφ).topologicalClosure) ∧
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁ * p₂ = 0) ∧
      r = projSupFamily (Subtype.val : ↥S → M) := by
  let A := (CStarAlgebra.weightDomain M φ hφ).topologicalClosure
  have hA_her := isHereditary_weightDomainClosure hφ
  let P : M → Prop := fun p ↦ p ≠ 0 ∧ IsStarProjection p ∧ StarProjection.ProjLe p r ∧ p ∈ A
  let ℱ : Set (Set M) := {S | (∀ p ∈ S, P p) ∧ (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁ * p₂ = 0)}
  obtain ⟨S, hS_max⟩ : ∃ S, Maximal (· ∈ ℱ) S :=
    zorn_subset ℱ fun ch hch hchain ↦ ⟨⋃₀ ch, ⟨fun p ⟨T, hTc, hpT⟩ ↦ (hch hTc).1 p hpT, by
      rintro p₁ ⟨T₁, hT₁c, hp₁⟩ p₂ ⟨T₂, hT₂c, hp₂⟩ hne
      rcases hchain.total hT₁c hT₂c with h12 | h21
      · exact (hch hT₂c).2 p₁ (h12 hp₁) p₂ hp₂ hne
      · exact (hch hT₁c).2 p₁ hp₁ p₂ (h21 hp₂) hne⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  let pSup := projSupFamily (Subtype.val : ↥S → M)
  have hpSup := isStarProjection_projSupFamily (Subtype.val : ↥S → M)
  have hpSup_le : StarProjection.ProjLe pSup r :=
    projSupFamily_projLe (fun s ↦ (hS_max.prop.1 s.1 s.2).2.1) hr
      fun s ↦ (hS_max.prop.1 s.1 s.2).2.2.1
  let q := r - pSup
  have hq : IsStarProjection q := hpSup_le.isStarProjection_sub hpSup hr
  have hqr : StarProjection.ProjLe q r := by
    rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq, hpSup_le.mul_eq]
  have hq0 : q = 0 := by
    by_contra hq_ne
    obtain ⟨p', hp', hp'0, hp'q, hp'A⟩ := noncommutative_order_density hA_her hdense hq hq_ne
    have hp_orth (p : M) (hp : p ∈ S) : p * p' = 0 := by
      have hpP : p * pSup = p := (projLe_projSupFamily (Subtype.val : ↥S → M)
        (fun s ↦ (hS_max.prop.1 s.1 s.2).2.1) ⟨p, hp⟩).mul_eq
      have hpq0 : p * q = 0 := by rw [← hpP, mul_assoc, hpSup_le.mul_sub hpSup, mul_zero]
      rw [← hp'q.mul_eq_right hp' hq, ← mul_assoc, hpq0, zero_mul]
    have hins : insert p' S ∈ ℱ :=
      ⟨fun p hp ↦ hp.elim (fun h ↦ h ▸ ⟨hp'0, hp', hp'q.trans hqr, hp'A⟩) (hS_max.prop.1 p), by
      rintro p₁ (rfl | hp₁) p₂ (rfl | hp₂) hne
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hS_max.prop.1 p₂ hp₂).2.1 hp' (hp_orth p₂ hp₂)
      · exact hp_orth p₁ hp₁
      · exact hS_max.prop.2 p₁ hp₁ p₂ hp₂ hne⟩
    have hp'_mem : p' ∈ S := (hS_max.eq_of_subset hins (Set.subset_insert p' S)) ▸
      Set.mem_insert p' S
    have h1 := (projLe_projSupFamily (Subtype.val : ↥S → M)
      (fun s ↦ (hS_max.prop.1 s.1 s.2).2.1) ⟨p', hp'_mem⟩).mul_eq
    dsimp only at h1
    have hp'q0 : p' * q = 0 := by rw [← h1, mul_assoc, hpSup_le.mul_sub hpSup, mul_zero]
    exact hp'0 (by simpa [hp'q.mul_eq] using hp'q0)
  exact ⟨S, hS_max.prop.1, hS_max.prop.2, sub_eq_zero.mp hq0⟩

private lemma phi_proj_eq_iSup_of_isUltraweakDense {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) (hadd : IsCompletelyAdditiveOnProjections M φ)
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ)
    (hdense : M.IsUltraweakDense ((CStarAlgebra.weightDomain M φ hφ).topologicalClosure : Set M))
    {r : M} (hr : IsStarProjection r) :
    φ r = ⨆ (ω : {ω : NormalPositiveFunctional M //
      ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 r).re := by
  obtain ⟨S, hS_prop, hS_orth, hr_eq⟩ := proj_partition_of_isUltraweakDense hφ hdense hr
  have hp_proj (s : ↥S) : IsStarProjection s.1 := (hS_prop s.1 s.2).2.1
  have hp_orth (s₁ s₂ : ↥S) (hne : s₁ ≠ s₂) : s₁.1 * s₂.1 = 0 :=
    hS_orth s₁.1 s₁.2 s₂.1 s₂.2 (fun h ↦ hne (Subtype.ext h))
  let pF : Finset ↥S → M := fun F ↦ ∑ s ∈ F, s.1
  have hφ_r : φ r = ⨆ F : Finset ↥S, φ (pF F) := by
    rw [hr_eq, hadd.map_projSupFamily hφ.map_zero (Subtype.val : ↥S → M) hp_proj hp_orth,
      tsum_eq_iSup_sum]
    exact iSup_congr fun F ↦ (hφ.map_sum F (fun s : ↥S ↦ s.1) fun s _ ↦ (hp_proj s).nonneg).symm
  have hω_r (ω : NormalPositiveFunctional M) :
      ENNReal.ofReal (ω r).re = ⨆ F : Finset ↥S, ENNReal.ofReal (ω (pF F)).re := by
    have hsum : HasSum (fun s : ↥S ↦ (ω s.1).re) (ω r).re := by
      simpa only [NormalPositiveFunctional.coe_toPositiveLinearMap, ← hr_eq] using
        IsCompletelyAdditiveOnProj.hasSum ω.isCompletelyAdditiveOnProj (Subtype.val : ↥S → M)
          hp_proj hp_orth
    rw [ennreal_ofReal_hasSum (fun s ↦ ω.re_apply_nonneg (hp_proj s).nonneg) hsum,
      tsum_eq_iSup_sum]
    refine iSup_congr fun F ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ ω.re_apply_nonneg (hp_proj s).nonneg]
    simp [pF, map_sum, Complex.re_sum]
  calc φ r = ⨆ F : Finset ↥S, φ (pF F) := hφ_r
    _ = ⨆ F : Finset ↥S, ⨆ (ω : {ω : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 (pF F)).re :=
        iSup_congr fun F ↦ phi_eq_iSup_of_mem_weightDomainClosure hφ hadd hlsc
          ((CStarAlgebra.weightDomain M φ hφ).topologicalClosure.sum_mem
            fun s _ ↦ (hS_prop s.1 s.2).2.2.2)
          (isStarProjection_finset_sum F (fun s ↦ s.1) (fun s _ ↦ hp_proj s)
            (fun s₁ _ s₂ _ hne ↦ hp_orth s₁ s₂ hne)).nonneg
    _ = ⨆ (ω : {ω : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ⨆ F : Finset ↥S,
          ENNReal.ofReal (ω.1 (pF F)).re := iSup_comm
    _ = ⨆ (ω : {ω : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 r).re :=
        iSup_congr fun ω ↦ (hω_r ω.1).symm

private lemma phi_finiteSpectrum_eq_iSup_of_isUltraweakDense {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight M φ) (hadd : IsCompletelyAdditiveOnProjections M φ)
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ)
    (hdense : M.IsUltraweakDense ((CStarAlgebra.weightDomain M φ hφ).topologicalClosure : Set M))
    {s : M} (hs : 0 ≤ s) (hs_fin : (spectrum ℝ (s : H →L[ℂ] H)).Finite) :
    φ s = ⨆ (ω : {ω : NormalPositiveFunctional M //
      ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 s).re := by
  by_cases hfin : φ s < ⊤
  · exact phi_eq_iSup_of_mem_weightDomainClosure hφ hadd hlsc
      ((CStarAlgebra.weightDomain M φ hφ).le_topologicalClosure
        (CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top hφ hs hfin)) hs
  have hφs_top : φ s = ⊤ := top_le_iff.mp (not_lt.mp hfin)
  refine le_antisymm ?_ (iSup_le fun ω ↦ ω.2 s hs)
  rw [hφs_top]
  by_cases hH : Nontrivial H
  · have : Nontrivial (H →L[ℂ] H) := inferInstance
    have hs0 : s ≠ 0 := by
      rintro rfl; rw [hφ.map_zero] at hφs_top; exact ENNReal.zero_ne_top hφs_top
    have hnorm_pos : 0 < ‖(s : H →L[ℂ] H)‖ := norm_pos_iff.mpr fun h ↦ hs0 (Subtype.ext h)
    have hnorm_mem : ‖(s : H →L[ℂ] H)‖ ∈ spectrum ℝ (s : H →L[ℂ] H) :=
      CStarAlgebra.norm_mem_spectrum_of_nonneg (s : H →L[ℂ] H) (Subtype.coe_le_coe.mpr hs)
    let T : Finset ℝ := hs_fin.toFinset.erase 0
    have hT_ne : T.Nonempty :=
      ⟨‖(s : H →L[ℂ] H)‖, Finset.mem_erase.mpr ⟨hnorm_pos.ne', hs_fin.mem_toFinset.mpr hnorm_mem⟩⟩
    let μ₀ : ℝ := T.min' hT_ne
    have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne
      (spectrum_nonneg_of_nonneg (Subtype.coe_le_coe.mpr hs)
        (hs_fin.mem_toFinset.mp (Finset.mem_of_mem_erase (T.min'_mem hT_ne))))
      (Finset.ne_of_mem_erase (T.min'_mem hT_ne)).symm
    let r : M := spectralProjGt s hs 0; let f : M := spectralProjLe s hs 0
    have hr := isStarProjection_spectralProjGt s hs 0
    have hf := isStarProjection_spectralProjLe s hs 0
    have hcomm : Commute s f := commute_spectralProjLe s hs 0
    have hrsr : r * s * r = s := by
      have hfsf_le : f * s * f ≤ (0 : ℂ) • f := by simpa using spectralProjLe_mul_le s hs 0
      rw [zero_smul] at hfsf_le
      have hfsf : f * s * f = 0 := le_antisymm hfsf_le (sa_conj_nonneg hf.isSelfAdjoint hs)
      have hfs : f * s = 0 := by
        calc f * s = f * (f * s) := by rw [← mul_assoc, hf.isIdempotentElem.eq]
          _ = f * (s * f) := by rw [hcomm.eq]
          _ = 0 := by rw [← mul_assoc, hfsf]
      calc r * s * r = (1 - f) * s * (1 - f) := rfl
        _ = s - f * s - s * f + f * s * f := by noncomm_ring
        _ = s := by rw [hfsf, hcomm.eq, hfs]; abel
    have hs_le : s ≤ (‖(s : H →L[ℂ] H)‖ : ℂ) • r := by
      have h1 : s ≤ (‖(s : H →L[ℂ] H)‖ : ℂ) • (1 : M) := Subtype.coe_le_coe.mp <| by
        simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
          (Subtype.coe_le_coe.mpr hs).isSelfAdjoint.le_algebraMap_norm_self
      have hc := sa_conj_mono hr.isSelfAdjoint h1
      rwa [hrsr, mul_smul_comm, smul_mul_assoc, mul_one, hr.isIdempotentElem.eq] at hc
    have hφr_top : φ r = ⊤ := by
      by_contra hne
      have h1 := hφ.mono hs hs_le
      rw [Complex.coe_smul, hφ.smul_real (norm_nonneg _) hr.nonneg, hφs_top] at h1
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne (top_le_iff.mp h1)
    have hr_eq : r = spectralProjGt s hs (μ₀ / 2) := by
      have hset : spectralSetLe (s : H →L[ℂ] H) (μ₀ / 2) = spectralSetLe (s : H →L[ℂ] H) 0 := by
        ext z
        change (z : ℂ).re ∈ Set.Icc 0 (μ₀ / 2) ↔ (z : ℂ).re ∈ Set.Icc 0 0
        simp only [Set.mem_Icc]
        refine ⟨fun ⟨hz0, hz_le⟩ ↦ ⟨hz0, ?_⟩, fun ⟨hz0, hz_le⟩ ↦ ⟨hz0, hz_le.trans (by positivity)⟩⟩
        have hsr : SpectrumRestricts (s : H →L[ℂ] H) Complex.reCLM :=
          (Subtype.coe_le_coe.mpr hs).isSelfAdjoint.spectrumRestricts
        rcases (hsr.algebraMap_image.symm ▸ z.2 :
            (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ (s : H →L[ℂ] H)) with ⟨t, ht, htz⟩
        have hre : (z : ℂ).re = t := by rw [← htz]; simp
        rw [hre] at hz_le ⊢
        by_contra! ht_pos
        linarith [T.min'_le t (Finset.mem_erase.mpr ⟨ht_pos.ne', hs_fin.mem_toFinset.mpr ht⟩)]
      have hle_eq : spectralProjLe s hs (μ₀ / 2) = f := Subtype.ext <| by
        let a : H →L[ℂ] H := s
        let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hs).isSelfAdjoint.isStarNormal
        exact a.spectralPVM.proj_congr hset _ _
      simp [r, f, spectralProjGt_def, hle_eq]
    have hμr_le : ((μ₀ / 2 : ℝ) : ℂ) • r ≤ s := by
      have h1 := le_spectralProjGt_mul s hs (μ₀ / 2)
      rwa [← hr_eq, hrsr] at h1
    have hsup_r := hφr_top ▸ phi_proj_eq_iSup_of_isUltraweakDense hφ hadd hlsc hdense hr
    rw [← ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hμ₀_pos)).ne', hsup_r,
      ENNReal.mul_iSup]
    refine iSup_le fun ω ↦ le_iSup_of_le ω ?_
    rw [← ENNReal.ofReal_mul (half_pos hμ₀_pos).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (Complex.nonneg_iff.mp (ω.1.apply_nonneg (sub_nonneg.mpr hμr_le))).1
    rwa [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at h1
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have hs0 : s = 0 := Subtype.ext (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    rw [hs0, hφ.map_zero] at hφs_top
    exact absurd hφs_top ENNReal.zero_ne_top

private lemma projLe_spectralProjGt_of_le {M : VonNeumannAlgebra H} {x : M} (hx : 0 ≤ x)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    StarProjection.ProjLe (spectralProjGt x hx t₂) (spectralProjGt x hx t₁) := by
  have h12 : spectralProjLe x hx t₁ * spectralProjLe x hx t₂ = spectralProjLe x hx t₁ := by
    apply Subtype.ext
    let a : H →L[ℂ] H := x
    let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.isStarNormal
    change (spectralProjLe x hx t₁ : H →L[ℂ] H) * (spectralProjLe x hx t₂ : H →L[ℂ] H) = _
    rw [spectralProjLe_def, spectralProjLe_def, a.spectralPVM.proj_inter]
    exact a.spectralPVM.proj_congr (Set.inter_eq_left.mpr fun z hz ↦ ⟨hz.1, hz.2.trans hle⟩ :
      spectralSetLe a t₁ ∩ spectralSetLe a t₂ = spectralSetLe a t₁) _ _
  have h21 : spectralProjLe x hx t₂ * spectralProjLe x hx t₁ = spectralProjLe x hx t₁ := by
    simpa [star_mul, (isStarProjection_spectralProjLe x hx t₁).isSelfAdjoint.star_eq,
      (isStarProjection_spectralProjLe x hx t₂).isSelfAdjoint.star_eq] using congrArg star h12
  rw [StarProjection.projLe_iff, spectralProjGt_def, spectralProjGt_def, mul_sub, mul_one,
    sub_mul, one_mul, h21]
  abel

private lemma sum_Ico_nat_smul_sub_eq {M : VonNeumannAlgebra H} (p : ℕ → M) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.Ico 1 N, (k : ℂ) • (p k - p (k + 1)) =
      (∑ k ∈ Finset.Ico 1 N, p k) - ((N - 1 : ℕ) : ℂ) • p N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | @succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, ih, Nat.add_sub_cancel, smul_sub]
    have hm_sub : ((m - 1 : ℕ) : ℂ) + (1 : ℂ) = (m : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    calc (∑ k ∈ Finset.Ico 1 m, p k) - ((m - 1 : ℕ) : ℂ) • p m +
          ((m : ℂ) • p m - (m : ℂ) • p (m + 1))
        = (∑ k ∈ Finset.Ico 1 m, p k) +
            (((m : ℂ) - ((m - 1 : ℕ) : ℂ)) • p m) - (m : ℂ) • p (m + 1) := by rw [sub_smul]; abel
      _ = (∑ k ∈ Finset.Ico 1 m, p k) + p m - (m : ℂ) • p (m + 1) := by
          rw [← hm_sub, add_sub_cancel_left, one_smul]

private lemma finite_spectrum_of_orth_proj_comb {E : Type*} [Ring E] [Algebra ℝ E] [Algebra ℂ E]
    [IsScalarTower ℝ ℂ E] {I : Finset ℕ} (q : ℕ → E) (a : ℕ → ℝ)
    (hq_idem : ∀ k ∈ I, q k * q k = q k)
    (hq_orth : ∀ k ∈ I, ∀ j ∈ I, k ≠ j → q k * q j = 0) :
    (spectrum ℝ (∑ k ∈ I, ((a k : ℝ) : ℂ) • q k)).Finite := by
  let T : E := ∑ k ∈ I, ((a k : ℝ) : ℂ) • q k
  let q₀ : E := 1 - ∑ k ∈ I, q k
  have hq0_left (k : ℕ) (hk : k ∈ I) : q₀ * q k = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single k
      (fun j hj hjk ↦ hq_orth j hj k hk hjk) (fun h ↦ (h hk).elim), hq_idem k hk, sub_self]
  have hq0_right (k : ℕ) (hk : k ∈ I) : q k * q₀ = 0 := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_single k
      (fun j hj hjk ↦ hq_orth k hk j hj hjk.symm) (fun h ↦ (h hk).elim), hq_idem k hk, sub_self]
  have hq0_idem : q₀ * q₀ = q₀ := by
    rw [mul_sub, mul_one, Finset.mul_sum,
      Finset.sum_eq_zero fun k hk ↦ hq0_left k hk, sub_zero]
  have hsub : spectrum ℝ T ⊆ (insert 0 (I.image a) : Set ℝ) := by
    intro z hz
    by_contra hz_not
    have hz0 : z ≠ 0 := fun h ↦ hz_not (by simp [h])
    have hza (k : ℕ) (hk : k ∈ I) : z ≠ a k := fun h ↦ hz_not (by
      simp only [Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
      exact Or.inr ⟨k, hk, h.symm⟩)
    let R : E := ((z⁻¹ : ℝ) : ℂ) • q₀ + ∑ k ∈ I, (((z - a k)⁻¹ : ℝ) : ℂ) • q k
    have hdecomp : algebraMap ℝ E z - T =
        ((z : ℝ) : ℂ) • q₀ + ∑ k ∈ I, ((z - a k : ℝ) : ℂ) • q k := by
      have h1 : (1 : E) = q₀ + ∑ k ∈ I, q k := by simp [q₀]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ E z, Complex.coe_algebraMap,
        Algebra.algebraMap_eq_smul_one, h1, smul_add, Finset.smul_sum]
      simp only [T, ← Finset.sum_sub_distrib, ← sub_smul, Complex.ofReal_sub, add_sub_assoc]
    have hmul_aux (b₀ c₀ : ℝ) (hb0 : b₀ * c₀ = 1) (b c : ℕ → ℝ)
        (hbc : ∀ k ∈ I, b k * c k = 1) :
        (((b₀ : ℝ) : ℂ) • q₀ + ∑ k ∈ I, ((b k : ℝ) : ℂ) • q k) *
          (((c₀ : ℝ) : ℂ) • q₀ + ∑ j ∈ I, ((c j : ℝ) : ℂ) • q j) = 1 := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, hq0_idem, ← Complex.ofReal_mul, hb0,
        Complex.ofReal_one, one_smul]
      have hcross1 : (((b₀ : ℝ) : ℂ) • q₀) * ∑ j ∈ I, ((c j : ℝ) : ℂ) • q j = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [smul_mul_smul_comm, hq0_left j hj, smul_zero]
      have hcross2 : (∑ k ∈ I, ((b k : ℝ) : ℂ) • q k) * (((c₀ : ℝ) : ℂ) • q₀) = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun k hk ↦ by rw [smul_mul_smul_comm, hq0_right k hk, smul_zero]
      have hdiag : (∑ k ∈ I, ((b k : ℝ) : ℂ) • q k) * ∑ j ∈ I, ((c j : ℝ) : ℂ) • q j =
          ∑ k ∈ I, q k := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_eq_single k (fun j hj hjk ↦ by
            rw [smul_mul_smul_comm, hq_orth k hk j hj hjk.symm, smul_zero])
            (fun h ↦ (h hk).elim),
          smul_mul_smul_comm, hq_idem k hk, ← Complex.ofReal_mul, hbc k hk, Complex.ofReal_one,
          one_smul]
      rw [hcross1, hcross2, hdiag, add_zero, zero_add]
      simp [q₀]
    have hmul1 : (algebraMap ℝ E z - T) * R = 1 :=
      hdecomp ▸ hmul_aux z z⁻¹ (mul_inv_cancel₀ hz0) (fun k ↦ z - a k) (fun k ↦ (z - a k)⁻¹)
        fun k hk ↦ mul_inv_cancel₀ (sub_ne_zero.mpr (hza k hk))
    have hmul2 : R * (algebraMap ℝ E z - T) = 1 :=
      hdecomp ▸ hmul_aux z⁻¹ z (inv_mul_cancel₀ hz0) (fun k ↦ (z - a k)⁻¹) (fun k ↦ z - a k)
        fun k hk ↦ inv_mul_cancel₀ (sub_ne_zero.mpr (hza k hk))
    exact hz ⟨⟨_, R, hmul1, hmul2⟩, rfl⟩
  change (spectrum ℝ T).Finite
  exact ((I.image a).finite_toSet.insert 0).subset hsub

private lemma spectral_step_finite_spectrum {M : VonNeumannAlgebra H} {x : M} (hx : 0 ≤ x)
    {C : ℝ} (hC : 0 < C) (hle : x ≤ (C : ℂ) • (1 : M)) {N : ℕ} (hN : 0 < N) :
    (spectrum ℝ (((((C / N : ℝ) : ℂ) •
      ∑ k ∈ Finset.Ico 1 N, spectralProjGt x hx ((k : ℝ) * C / N) : M) : H →L[ℂ] H))).Finite := by
  let p : ℕ → M := fun k ↦ spectralProjGt x hx ((k : ℝ) * C / N)
  have hp (k : ℕ) : IsStarProjection (p k) := isStarProjection_spectralProjGt x hx _
  have hpN : p N = 0 := by
    have hNC : (N : ℝ) * C / N = C := by field_simp [(Nat.cast_pos.mpr hN).ne']
    dsimp [p]
    rw [hNC, spectralProjGt_def, spectralProjLe_eq_one_of_le hx hle, sub_self]
  let q : ℕ → M := fun k ↦ p k - p (k + 1)
  have hq_le (k : ℕ) : StarProjection.ProjLe (p (k + 1)) (p k) :=
    projLe_spectralProjGt_of_le hx
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
        hC.le) (Nat.cast_nonneg N))
  have hq_proj (k : ℕ) : IsStarProjection (q k) :=
    (hq_le k).isStarProjection_sub (hp (k + 1)) (hp k)
  have hanti {i j : ℕ} (hij : i ≤ j) : StarProjection.ProjLe (p j) (p i) := by
    induction hij with
    | refl => exact StarProjection.projLe_refl (hp i)
    | @step m _ ih => exact (hq_le m).trans ih
  have hq_orth (i j : ℕ) (hij : i ≠ j) : q i * q j = 0 := by
    have hlt {u v : ℕ} (huv : u < v) : q u * q v = 0 := by
      dsimp [q]
      rw [mul_sub, sub_mul, sub_mul, (hanti huv.le).mul_eq_right (hp v) (hp u),
        (hanti huv).mul_eq_right (hp v) (hp (u + 1)),
        (hanti (huv.le.trans (Nat.le_succ v))).mul_eq_right (hp (v + 1)) (hp u),
        (hanti (Nat.succ_le_succ huv.le)).mul_eq_right (hp (v + 1)) (hp (u + 1)),
        sub_self, sub_self, sub_zero]
    exact (lt_or_gt_of_ne hij).elim hlt fun h ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection (hq_proj j) (hq_proj i) (hlt h)
  have hcomb : (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, p k : M) =
      ∑ k ∈ Finset.Ico 1 N, (((k : ℝ) * (C / N) : ℝ) : ℂ) • q k := by
    have hid := sum_Ico_nat_smul_sub_eq p hN
    rw [hpN, smul_zero, sub_zero] at hid
    rw [← hid, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_comm (C / N)]
  have hcoe : ((∑ k ∈ Finset.Ico 1 N, (((k : ℝ) * (C / N) : ℝ) : ℂ) • q k : M) : H →L[ℂ] H) =
      ∑ k ∈ Finset.Ico 1 N, (((k : ℝ) * (C / N) : ℝ) : ℂ) • (q k : H →L[ℂ] H) := by
    change M.toStarSubalgebra.subtype (∑ k ∈ Finset.Ico 1 N, _) = _
    simp only [map_sum, map_smul]; rfl
  rw [hcomb, hcoe]
  exact finite_spectrum_of_orth_proj_comb (fun k ↦ (q k : H →L[ℂ] H))
    (fun k ↦ (k : ℝ) * (C / N))
    (fun k _ ↦ congrArg Subtype.val (hq_proj k).isIdempotentElem.eq)
    (fun k _ j _ hkj ↦ congrArg Subtype.val (hq_orth k j hkj))

/-- **Semi-finite structural theorem (`cnw.tex:409-458`)**: if `φ` is a norm lower semicontinuous
weight on `M` that is completely additive on projections and has an ultraweakly dense weight domain,
then `φ` is the pointwise supremum on `M₊` of all dominated normal positive functionals. -/
theorem isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc_of_isUltraweakDense
    {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ)
    (hadd : IsCompletelyAdditiveOnProjections M φ)
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ)
    (hdense : M.IsUltraweakDense ((CStarAlgebra.weightDomain M φ hφ).topologicalClosure : Set M)) :
    IsSupOfNormalPositiveFunctionals M φ := by
  intro x hx
  refine le_antisymm ?_ (iSup_le fun ω ↦ ω.2 x hx)
  let C : ℝ := ‖(x : H →L[ℂ] H)‖ + 1
  have hC : 0 < C := by positivity
  have hle : x ≤ (C : ℂ) • (1 : M) := Subtype.coe_le_coe.mp <| by
    have h1 := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.le_algebraMap_norm_self
    have h2 : algebraMap ℝ (H →L[ℂ] H) ‖(x : H →L[ℂ] H)‖ ≤ algebraMap ℝ (H →L[ℂ] H) C := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_nonneg, ← sub_smul]
      exact smul_nonneg (by linarith) zero_le_one
    refine (h1.trans h2).trans_eq ?_
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]; rfl
  let s : ℕ → M := fun n ↦ (((C / (n + 1 : ℕ) : ℝ) : ℂ) •
    ∑ k ∈ Finset.Ico 1 (n + 1), spectralProjGt x hx ((k : ℝ) * C / (n + 1 : ℕ)))
  have hs_nn (n : ℕ) : 0 ≤ s n := nnreal_smul_nonneg ⟨C / (n + 1 : ℕ), by positivity⟩
    (Finset.sum_nonneg fun k _ ↦ (isStarProjection_spectralProjGt x hx _).nonneg)
  have hs_le (n : ℕ) : s n ≤ x := (spectral_sandwich hx hC hle (Nat.succ_pos n)).1
  have hs_tend : Tendsto s atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound (n : ℕ) : ‖s n - x‖ ≤ C / ((n : ℝ) + 1) := by
      let N := n + 1
      have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hhi := (spectral_sandwich hx hC hle (Nat.succ_pos n)).2
      rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 N), smul_add] at hhi
      have hdiff_le : x - s n ≤ ((C / N : ℝ) : ℂ) • (1 : M) := by
        have h1 : x - s n ≤ ((C / N : ℝ) : ℂ) • spectralProjGt x hx ((0 : ℕ) * C / N) := by
          dsimp only [s, N] at hhi ⊢
          rw [Nat.succ_eq_add_one] at hhi
          exact sub_le_iff_le_add.mpr hhi
        refine h1.trans ?_
        rw [Complex.coe_smul, Complex.coe_smul]
        exact smul_le_smul_of_nonneg_left
          (sub_nonneg.mp (isStarProjection_spectralProjGt x hx _).one_sub.nonneg) (by positivity)
      have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hdiff_le (sub_nonneg.mpr (hs_le n))
      have hsm_norm : ‖((C / N : ℝ) : ℂ) • (1 : M)‖ ≤ C / ((n : ℝ) + 1) := by
        rw [Complex.coe_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc C / (N : ℝ) * ‖(1 : M)‖ ≤ C / (N : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (IsStarProjection.one M).norm_le (by positivity)
          _ = C / ((n : ℝ) + 1) := by dsimp [N]; push_cast; ring
      rw [norm_sub_rev]
      exact hnorm.trans hsm_norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    rw [show (fun n : ℕ ↦ C / ((n : ℝ) + 1)) = fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1)) by
      ext n; rw [div_eq_mul_one_div]]
    simpa using (tendsto_const_nhds (x := C)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_lim : φ x = ⨆ n : ℕ, φ (s n) := le_antisymm
    ((hlsc.le_liminf s x hs_nn hx hs_tend).trans
      (Filter.liminf_le_of_frequently_le
        (Frequently.of_forall fun n ↦ le_iSup (fun m ↦ φ (s m)) n)))
    (iSup_le fun n ↦ hφ.mono (hs_nn n) (hs_le n))
  have hω_lim (ω : NormalPositiveFunctional M) :
      (⨆ n : ℕ, ENNReal.ofReal (ω (s n)).re) ≤ ENNReal.ofReal (ω x).re := iSup_le fun n ↦
    ENNReal.ofReal_le_ofReal <| by
      have h1 := (Complex.nonneg_iff.mp (ω.apply_nonneg (sub_nonneg.mpr (hs_le n)))).1
      rwa [map_sub, Complex.sub_re, sub_nonneg] at h1
  calc φ x = ⨆ n : ℕ, φ (s n) := hφ_lim
    _ = ⨆ n : ℕ, ⨆ (ω : {ω : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 (s n)).re :=
        iSup_congr fun n ↦ phi_finiteSpectrum_eq_iSup_of_isUltraweakDense hφ hadd hlsc hdense
          (hs_nn n) (spectral_step_finite_spectrum hx hC hle (Nat.succ_pos n))
    _ = ⨆ (ω : {ω : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}),
          ⨆ n : ℕ, ENNReal.ofReal (ω.1 (s n)).re := iSup_comm
    _ ≤ ⨆ (ω : {ω : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 x).re :=
        iSup_le fun ω ↦ le_iSup_of_le ω (hω_lim ω.1)

end SemifiniteTheorem

section GeneralTheorem

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma weightDomain_support_proj {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) :
    let A := (CStarAlgebra.weightDomain M φ hφ).topologicalClosure
    let R : Submodule ℂ H := (⨆ a : A, (a.1 : H →L[ℂ] H).range).topologicalClosure
    ∃ e : M, IsStarProjection e ∧ (e : H →L[ℂ] H) = R.starProjection ∧
      (∀ a ∈ A, e * a = a ∧ a * e = a) := by
  let A := (CStarAlgebra.weightDomain M φ hφ).topologicalClosure
  let R : Submodule ℂ H := (⨆ a : A, (a.1 : H →L[ℂ] H).range).topologicalClosure
  have : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  let eCLM : H →L[ℂ] H := R.starProjection
  have he_mem : eCLM ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro B hB
    have hinv {T : H →L[ℂ] H} (hT : T ∈ M.commutant) :
        R ∈ Module.End.invtSubmodule (T : Module.End ℂ H) := by
      refine (Module.End.mem_invtSubmodule _).mpr ?_
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun a ↦ ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
      rintro _ ⟨v, rfl⟩
      have hTv : T ((a.1 : H →L[ℂ] H) v) = (a.1 : H →L[ℂ] H) (T v) :=
        (DFunLike.congr_fun (mem_commutant_iff.mp hT (a.1 : H →L[ℂ] H) a.1.2) v).symm
      refine Submodule.mem_comap.mpr (Submodule.le_topologicalClosure _ ?_)
      change T ((a.1 : H →L[ℂ] H) v) ∈ ⨆ b : A, (b.1 : H →L[ℂ] H).range
      rw [hTv]
      exact Submodule.mem_iSup_of_mem a ⟨T v, rfl⟩
    have hred : R.IsReducing B := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨hinv hB, by simpa [← ContinuousLinearMap.star_eq_adjoint] using hinv (star_mem hB)⟩
    exact ((Submodule.isReducing_coe_iff_commute_starProjection (U := R) (A := B)).mp hred).symm.eq
  let e : M := ⟨eCLM, he_mem⟩
  have he_proj : IsStarProjection e :=
    ⟨Subtype.ext (isStarProjection_starProjection (U := R)).isIdempotentElem.eq,
      Subtype.ext (isStarProjection_starProjection (U := R)).isSelfAdjoint.star_eq⟩
  have hea (a : M) (ha : a ∈ A) : e * a = a := by
    ext ξ
    change eCLM ((a : H →L[ℂ] H) ξ) = (a : H →L[ℂ] H) ξ
    exact R.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem ⟨a, ha⟩ ⟨ξ, rfl⟩))
  have hae (a : M) (ha : a ∈ A) : a * e = a := by
    simpa [star_mul, he_proj.isSelfAdjoint.star_eq] using
      congrArg star (hea (star a) (A.star_mem' ha))
  exact ⟨e, he_proj, rfl, fun a ha ↦ ⟨hea a ha, hae a ha⟩⟩

private lemma linearMap_star_mul_mem_of_star_mul_self {M C : Type*}
    [NonUnitalCStarAlgebra M] [NonUnitalCStarAlgebra C]
    (T : M →ₗ[ℂ] C) (L : Submodule ℂ M) (S : NonUnitalStarSubalgebra ℂ C)
    (hself : ∀ w ∈ L, T (star w * w) ∈ S) {a b : M} (ha : a ∈ L) (hb : b ∈ L) :
    T (star b * a) ∈ S := by
  have hpol : (4 : ℂ) • (star b * a) =
      star (b + a) * (b + a) + (-1 : ℂ) • (star (b - a) * (b - a)) +
        (-Complex.I) • (star (b + Complex.I • a) * (b + Complex.I • a)) +
        Complex.I • (star (b - Complex.I • a) * (b - Complex.I • a)) := by
    simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
      add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc,
      neg_mul, smul_neg, smul_smul, Complex.I_mul_I]
    module
  have h4mem : (4 : ℂ) • T (star b * a) ∈ S := by
    rw [← T.map_smul, hpol, T.map_add, T.map_add, T.map_add,
      T.map_smul, T.map_smul, T.map_smul]
    exact S.add_mem (S.add_mem (S.add_mem (hself _ (L.add_mem hb ha))
      (S.smul_mem _ (hself _ (L.sub_mem hb ha))))
      (S.smul_mem _ (hself _ (L.add_mem hb (L.smul_mem Complex.I ha)))))
      (S.smul_mem _ (hself _ (L.sub_mem hb (L.smul_mem Complex.I ha))))
  have hinv := S.smul_mem (4⁻¹ : ℂ) h4mem
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hinv

private lemma compressOp_weightDomain_mem {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) {e : M} (he : IsStarProjection e)
    (he_abs : ∀ a ∈ (CStarAlgebra.weightDomain M φ hφ).topologicalClosure, e * a = a ∧ a * e = a) :
    ∀ a ∈ (CStarAlgebra.weightDomain M φ hφ).topologicalClosure,
      cornerCompress he a ∈
        (CStarAlgebra.weightDomain (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he))
          (fun y ↦ φ (cornerEmbed M e.2 (isStarProjection_coe he) y))
          (isWeight_corner hφ he)).topologicalClosure := by
  let D := CStarAlgebra.weightDomain M φ hφ
  let he_coe := isStarProjection_coe he
  let C := cornerVonNeumannAlgebra M e.2 he_coe
  let φC : C → ℝ≥0∞ := fun y ↦ φ (cornerEmbed M e.2 he_coe y)
  have hφC := isWeight_corner hφ he
  let DC := CStarAlgebra.weightDomain C φC hφC
  have hcomp_cont : Continuous (cornerCompress he) :=
    (LinearMap.mkContinuous (cornerCompress he) 1 fun x ↦ by
      rw [one_mul]; exact cornerCompress_norm_le he x).continuous
  have hD_mem (x : M) (hx : x ∈ D) : cornerCompress he x ∈ DC := by
    have hstar_self {w : M} (hw : w ∈ CStarAlgebra.weightLeftIdeal M φ hφ) :
        cornerCompress he (star w * w) ∈ DC := by
      have hw_mem : star w * w ∈ D := CStarAlgebra.star_mul_mem_weightDomain hφ hw hw
      have hce : cornerEmbed M e.2 he_coe (cornerCompress he (star w * w)) = star w * w := by
        rw [cornerEmbed_cornerCompress]
        have ⟨h1, h2⟩ := he_abs (star w * w) (D.le_topologicalClosure hw_mem)
        rw [mul_assoc, h2, h1]
      have hfin : φC (cornerCompress he (star w * w)) < ⊤ := by
        change φ (cornerEmbed M e.2 he_coe (cornerCompress he (star w * w))) < ⊤
        rw [hce]
        exact CStarAlgebra.lt_top_of_mem_weightDomain_of_nonneg hφ hw_mem (star_mul_self_nonneg w)
      exact CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top hφC
        (cornerCompress_nonneg he (star_mul_self_nonneg w)) hfin
    change x ∈ D.toSubmodule at hx
    rw [CStarAlgebra.weightDomain_toSubmodule] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hz
      exact linearMap_star_mul_mem_of_star_mul_self (cornerCompress he)
        (CStarAlgebra.weightLeftIdeal M φ hφ) DC (fun w hw ↦ hstar_self hw) ha hb
    | zero =>
      rw [show cornerCompress he 0 = (0 : C) from
        Subtype.ext (ContinuousLinearMap.ext fun _ ↦ by simp [cornerCompress])]
      exact DC.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [LinearMap.map_add]; exact DC.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [LinearMap.map_smul]; exact DC.smul_mem c ih
  intro a haA
  have hmem : cornerCompress he a ∈ DC.topologicalClosure :=
    map_mem_closure (f := cornerCompress he) hcomp_cont haA hD_mem
  exact hmem

private lemma isUltraweakDense_corner_weightDomain {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) {e : M} (he : IsStarProjection e)
    (he_coe_eq : (e : H →L[ℂ] H) =
      (⨆ a : (CStarAlgebra.weightDomain M φ hφ).topologicalClosure,
        (a.1 : H →L[ℂ] H).range).topologicalClosure.starProjection)
    (he_abs : ∀ a ∈ (CStarAlgebra.weightDomain M φ hφ).topologicalClosure, e * a = a ∧ a * e = a) :
    (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he)).IsUltraweakDense
      ((CStarAlgebra.weightDomain (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he))
        (fun y ↦ φ (cornerEmbed M e.2 (isStarProjection_coe he) y))
        (isWeight_corner hφ he)).topologicalClosure :
        Set (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he))) := by
  let he_coe := isStarProjection_coe he
  let C := cornerVonNeumannAlgebra M e.2 he_coe
  let φC : C → ℝ≥0∞ := fun y ↦ φ (cornerEmbed M e.2 he_coe y)
  have hφC := isWeight_corner hφ he
  let A := (CStarAlgebra.weightDomain M φ hφ).topologicalClosure
  let AC := (CStarAlgebra.weightDomain C φC hφC).topologicalClosure
  have : IsClosed (A : Set M) := NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  let _ : StarOrderedRing A := Subtype.starOrderedRing A
  have hAC_her : AC.IsHereditary := isHereditary_weightDomainClosure hφC
  let uC : A → C := fun u ↦ cornerCompress he u.1
  let l : Filter A := CStarAlgebra.approximateUnit A
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have huC_norm_ev : ∀ᶠ u : A in l, ‖((uC u : C) : cornerSubspace (e : H →L[ℂ] H) →L[ℂ]
      cornerSubspace (e : H →L[ℂ] H))‖ ≤ 1 := by
    filter_upwards [hl.eventually_norm] with u hu
    exact (cornerCompress_norm_le he u.1).trans hu
  have huC_sot (v : cornerSubspace (e : H →L[ℂ] H)) :
      Tendsto (fun u : A ↦ (uC u : cornerSubspace (e : H →L[ℂ] H) →L[ℂ]
        cornerSubspace (e : H →L[ℂ] H)) v) l (𝓝 v) := by
    let R₀ : Submodule ℂ H := ⨆ a : A, (a.1 : H →L[ℂ] H).range
    have hv_mem : v.1 ∈ R₀.topologicalClosure := by
      let w : H := v.1
      have hv_fix : (e : H →L[ℂ] H) w = w := mem_cornerSubspace_iff.mp v.2
      rw [he_coe_eq] at hv_fix
      exact Submodule.starProjection_eq_self_iff.mp hv_fix
    have hR₀_tend (w : H) (hw : w ∈ R₀) :
        Tendsto (fun u : A ↦ (u.1 : H →L[ℂ] H) w) l (𝓝 w) := by
      refine Submodule.iSup_induction (p := fun a : A ↦ (a.1 : H →L[ℂ] H).range)
        (motive := fun z ↦ Tendsto (fun u : A ↦ (u.1 : H →L[ℂ] H) z) l (𝓝 z))
        hw (fun a z ⟨ξ, hξ⟩ ↦ ?_) (by simp)
        fun x y hx hy ↦ by simpa only [map_add] using hx.add hy
      rw [← hξ, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun u : A ↦ ‖(u * a - a : A)‖ * ‖ξ‖) l (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right a)).mul_const ‖ξ‖
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ ((u * a - a : A).1 : H →L[ℂ] H).le_opNorm ξ) hlim
    have hv_tend : Tendsto (fun u : A ↦ (u.1 : H →L[ℂ] H) v.1) l (𝓝 v.1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hv_mem (ε / 3) (by positivity)
      filter_upwards [hl.eventually_norm,
        (hR₀_tend w hw_mem) (Metric.ball_mem_nhds w (show 0 < ε / 3 by positivity))] with
        u hu1 hu2
      have hvw : dist v.1 w < ε / 3 := by simpa [dist_comm] using hw_dist
      have hu2' : dist ((u.1 : H →L[ℂ] H) w) w < ε / 3 := hu2
      calc dist ((u.1 : H →L[ℂ] H) v.1) v.1
          ≤ dist ((u.1 : H →L[ℂ] H) v.1) ((u.1 : H →L[ℂ] H) w) +
              dist ((u.1 : H →L[ℂ] H) w) w + dist w v.1 := dist_triangle4 _ _ _ _
        _ ≤ ‖(u.1 : H →L[ℂ] H)‖ * dist v.1 w + dist ((u.1 : H →L[ℂ] H) w) w + dist v.1 w := by
            gcongr
            · rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact (u.1 : H →L[ℂ] H).le_opNorm _
            · exact le_of_eq (dist_comm _ _)
        _ < 1 * (ε / 3) + ε / 3 + ε / 3 := by
            have hm : ‖(u.1 : H →L[ℂ] H)‖ * dist v.1 w ≤ 1 * (ε / 3) :=
              mul_le_mul hu1 hvw.le dist_nonneg zero_le_one
            linarith
        _ = ε := by ring
    have hproj : (cornerSubspace (e : H →L[ℂ] H)).orthogonalProjectionOnto v.1 = v :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
    simpa [Function.comp_def, uC, cornerCompress, compressOp_apply, hproj] using
      (((cornerSubspace (e : H →L[ℂ] H)).orthogonalProjectionOnto.continuous.tendsto
        v.1).comp hv_tend)
  have huC_uw :
      Tendsto (fun u : A ↦ Ultraweak.ofElem (uC u)) l (𝓝 (Ultraweak.ofElem (1 : C))) := by
    let V := cornerSubspace (e : H →L[ℂ] H)
    rw [Ultraweak.isInducing_toUltraweakCLM.tendsto_nhds_iff]
    let f : A → ContinuousLinearMapUltraweak ℂ V V :=
      fun u ↦ ContinuousLinearMapUltraweak.ofCLM (uC u).1
    have hf_norm : ∀ᶠ u : A in l, ‖(f u).toCLM‖ ≤ 1 := huC_norm_ev
    change Tendsto f l (𝓝 (ContinuousLinearMapUltraweak.ofCLM 1))
    rw [ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le hf_norm]
    let fPt : A → V →Lₚₜ[ℂ] V :=
      fun u ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) V V (uC u).1
    have hfPt : Tendsto fPt l
        (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) V V 1)) := by
      rw [(PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) V V).tendsto_nhds_iff,
        tendsto_pi_nhds]
      exact huC_sot
    exact ((ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM
      (σ := RingHom.id ℂ) (E := V) (F := V)).tendsto _).comp hfPt
  rw [isUltraweakDense_iff, dense_iff_closure_eq, eq_univ_iff_forall]
  intro y
  have h1 (u : A) : Ultraweak.ofElem (uC u * y.toElem) ∈
      closure (Ultraweak.toElem ⁻¹' (AC : Set C)) := by
    let w : Ultraweak C := Ultraweak.ofElem (uC u) * y
    have hcont : Continuous fun z : Ultraweak C ↦ w * z := continuous_const_mul w
    have hw1 : w * Ultraweak.ofElem (1 : C) = Ultraweak.ofElem (uC u * y.toElem) := mul_one w
    refine mem_closure_of_tendsto (hw1 ▸ (hcont.tendsto _).comp huC_uw)
      (Eventually.of_forall fun v ↦ ?_)
    change (uC u * y.toElem * uC v) ∈ AC
    exact hAC_her.mul_mem_sandwich (compressOp_weightDomain_mem hφ he he_abs u.1 u.2)
      (compressOp_weightDomain_mem hφ he he_abs v.1 v.2) y.toElem
  have hlim2 := ((continuous_mul_const (Ultraweak.ofElem y.toElem)).tendsto
    (Ultraweak.ofElem (1 : C))).comp huC_uw
  have h1y : Ultraweak.ofElem (1 : C) * Ultraweak.ofElem y.toElem = y := one_mul y
  rw [h1y] at hlim2
  rw [← closure_closure]
  exact mem_closure_of_tendsto hlim2 (Eventually.of_forall h1)

/-- **General structural theorem (`cnw.tex:403-408`)**: every norm lower semicontinuous weight
on an arbitrary concrete von Neumann algebra `M` that is completely additive on projections is the
pointwise supremum on `M₊` of dominated normal positive linear functionals. -/
theorem isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc
    {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ)
    (hadd : IsCompletelyAdditiveOnProjections M φ)
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ) :
    IsSupOfNormalPositiveFunctionals M φ := by
  obtain ⟨e, he, he_coe_eq, he_abs⟩ := weightDomain_support_proj hφ
  let he_coe := isStarProjection_coe he
  let C := cornerVonNeumannAlgebra M e.2 he_coe
  let φC : C → ℝ≥0∞ := fun y ↦ φ (cornerEmbed M e.2 he_coe y)
  have hφC := isWeight_corner hφ he
  have haddC : IsCompletelyAdditiveOnProjections C φC := by
    intro ι p hp horth
    let q : ι → M := fun i ↦ cornerEmbed M e.2 he_coe (p i)
    have hq_proj (i : ι) : IsStarProjection (q i) := (hp i).map (cornerEmbed M e.2 he_coe)
    have hq_orth (i j : ι) (hij : i ≠ j) : q i * q j = 0 := by simp [q, ← map_mul, horth i j hij]
    change φ (cornerEmbed M e.2 he_coe (projSupFamily p)) = _
    rw [cornerEmbed_projSupFamily he p hp, hadd.map_projSupFamily hφ.map_zero q hq_proj hq_orth]
  have hlscC : CStarAlgebra.IsNormLowerSemicontinuous C φC := by
    rw [CStarAlgebra.isNormLowerSemicontinuous_iff_forall_tendsto]
    intro y a hy ha hlim
    let fEmb : C →ₗ[ℂ] M :=
      { toFun := cornerEmbed M e.2 he_coe
        map_add' := map_add (cornerEmbed M e.2 he_coe)
        map_smul' := map_smul (cornerEmbed M e.2 he_coe) }
    have hcont : Continuous (cornerEmbed M e.2 he_coe) :=
      (LinearMap.mkContinuous fEmb 1 fun z ↦ by
        rw [one_mul]
        change ‖liftCornerOp (e : H →L[ℂ] H) z.1‖ ≤ ‖z.1‖
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
        rw [liftCornerOp_apply]
        exact (z.1.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((cornerSubspace (e : H →L[ℂ] H)).norm_orthogonalProjectionOnto_apply_le ξ)
          (norm_nonneg _))).continuous
    exact hlsc.le_liminf (fun n ↦ cornerEmbed M e.2 he_coe (y n)) (cornerEmbed M e.2 he_coe a)
      (fun n ↦ (cornerEmbed_nonneg_iff he _).mpr (hy n)) ((cornerEmbed_nonneg_iff he _).mpr ha)
      ((hcont.tendsto a).comp hlim)
  have hsupC := isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc_of_isUltraweakDense
    hφC haddC hlscC (isUltraweakDense_corner_weightDomain hφ he he_coe_eq he_abs)
  intro x hx
  refine le_antisymm ?_ (iSup_le fun ω ↦ ω.2 x hx)
  by_cases hexe : e * x * e = x
  · let xC := cornerCompress he x
    have hxC_eq : cornerEmbed M e.2 he_coe xC = x := (cornerEmbed_cornerCompress he x).trans hexe
    have hgoal : φC xC ≤ ⨆ (ω : {ω : NormalPositiveFunctional M //
        ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 x).re := by
      change (fun y ↦ φ (cornerEmbed M e.2 he_coe y)) xC ≤ _
      rw [hsupC xC (cornerCompress_nonneg he hx)]
      refine iSup_le fun ωC ↦ ?_
      let ωM : NormalPositiveFunctional M :=
        { toPositiveLinearMap := PositiveLinearMap.mk₀
            (ωC.1.toPositiveLinearMap.toLinearMap.comp (cornerCompress he))
            fun y hy ↦ ωC.1.apply_nonneg (cornerCompress_nonneg he hy)
          isUltraweakContinuous' := ωC.1.isUltraweakContinuous.comp
            (isUltraweakContinuous_cornerCompress he) }
      have hωM_le : ∀ y : M, 0 ≤ y → ENNReal.ofReal (ωM y).re ≤ φ y := by
        intro y hy
        by_cases hfin : φ y < ⊤
        · have hyA := (CStarAlgebra.weightDomain M φ hφ).le_topologicalClosure
            (CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top hφ hy hfin)
          have ⟨h1, h2⟩ := he_abs y hyA
          have hyC_eq : cornerEmbed M e.2 he_coe (cornerCompress he y) = y := by
            rw [cornerEmbed_cornerCompress, mul_assoc, h2, h1]
          change ENNReal.ofReal (ωC.1 (cornerCompress he y)).re ≤ φ y
          simpa [φC, hyC_eq] using ωC.2 (cornerCompress he y) (cornerCompress_nonneg he hy)
        · simp [top_le_iff.mp (not_lt.mp hfin)]
      exact le_iSup_of_le ⟨ωM, hωM_le⟩ le_rfl
    exact (show φ x = φC xC by simp [φC, hxC_eq]).le.trans hgoal
  · have hφx_top : φ x = ⊤ := by
      by_contra hlt
      have hxA := (CStarAlgebra.weightDomain M φ hφ).le_topologicalClosure
        (CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top hφ hx (lt_top_iff_ne_top.mpr hlt))
      have ⟨h1, h2⟩ := he_abs x hxA
      exact hexe (by rw [mul_assoc, h2, h1])
    have h1ex_ne : (1 - e) * x * (1 - e) ≠ 0 := by
      intro h0
      let s : M := CFC.sqrt x
      have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg x).isSelfAdjoint
      have hss : s * s = x := CFC.sqrt_mul_sqrt_self x hx
      have hw0 : (1 - e) * s = 0 := mul_star_self_eq_zero.mp <| by
        rw [star_mul, hs_sa.star_eq, he.one_sub.isSelfAdjoint.star_eq,
          mul_assoc (1 - e) s, ← mul_assoc s s, hss, ← mul_assoc, h0]
      have hes : e * s = s := by rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hw0
      have hse : s * e = s := by
        simpa [star_mul, hs_sa.star_eq, he.isSelfAdjoint.star_eq] using congrArg star hes
      exact hexe (by rw [← hss, show e * (s * s) * e = (e * s) * (s * e) by noncomm_ring,
        hes, hse, hss])
    obtain ⟨ξ, hξ⟩ := exists_re_inner_pos_of_nonneg_ne_zero
      (sa_conj_nonneg he.one_sub.isSelfAdjoint hx) h1ex_ne
    let e1 : H →L[ℂ] H := ((1 - e : M) : H →L[ℂ] H)
    let η : H := e1 ξ
    let ψ := NormalPositiveFunctional.vectorFunctional M η
    have hψ_x : 0 < (ψ x).re := by
      have he1_adj : e1.adjoint = e1 := (ContinuousLinearMap.star_eq_adjoint e1).symm.trans
        (congrArg Subtype.val he.one_sub.isSelfAdjoint.star_eq)
      have heq : (ψ x).re = (⟪ξ, (((1 - e) * x * (1 - e) : M) : H →L[ℂ] H) ξ⟫_ℂ).re := by
        rw [NormalPositiveFunctional.vectorFunctional_apply]
        have hcoe : (((1 - e) * x * (1 - e) : M) : H →L[ℂ] H) = e1 * (x : H →L[ℂ] H) * e1 := rfl
        rw [hcoe, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_right, he1_adj]
      rwa [heq]
    have hψ_le (c : ℝ≥0) (y : M) (hy : 0 ≤ y) : ENNReal.ofReal ((c • ψ) y).re ≤ φ y := by
      by_cases hfin : φ y < ⊤
      · have hyA := (CStarAlgebra.weightDomain M φ hφ).le_topologicalClosure
          (CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top hφ hy hfin)
        have hy_1e : y * (1 - e) = 0 := by rw [mul_sub, mul_one, (he_abs y hyA).2, sub_self]
        have hyη : (y : H →L[ℂ] H) η = 0 := by
          change ((y * (1 - e) : M) : H →L[ℂ] H) ξ = 0
          rw [hy_1e]; simp
        simp [ψ, hyη]
      · simp [top_le_iff.mp (not_lt.mp hfin)]
    rw [hφx_top]
    calc (⊤ : ℝ≥0∞) = (⨆ c : ℝ≥0, (c : ℝ≥0∞)) * ENNReal.ofReal (ψ x).re := by
          rw [iSup_eq_top.mpr fun b hb ↦ ⟨b.toNNReal + 1, by
            push_cast; rw [ENNReal.coe_toNNReal hb.ne]
            exact ENNReal.lt_add_right hb.ne one_ne_zero⟩,
            ENNReal.top_mul (ENNReal.ofReal_pos.mpr hψ_x).ne']
      _ = ⨆ c : ℝ≥0, (c : ℝ≥0∞) * ENNReal.ofReal (ψ x).re :=
          ENNReal.iSup_mul (fun c : ℝ≥0 ↦ (c : ℝ≥0∞)) (ENNReal.ofReal (ψ x).re)
      _ = ⨆ c : ℝ≥0, ENNReal.ofReal ((c • ψ) x).re := iSup_congr fun c ↦ by
          simp [ENNReal.ofReal_mul c.coe_nonneg]
      _ ≤ ⨆ (ω : {ω : NormalPositiveFunctional M //
            ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}), ENNReal.ofReal (ω.1 x).re :=
          iSup_le fun c ↦ le_iSup_of_le ⟨c • ψ, hψ_le c⟩ le_rfl

/-- **Normality of weights (`cnw.tex:389-401`, `(ii) => (i)`)**: any norm lower semicontinuous
weight on a concrete von Neumann algebra `M` that is completely additive on projections preserves
directed suprema of bounded monotone nets in `M₊`. -/
theorem preservesDirectedSuprema_of_completelyAdditive_of_lsc
    {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ)
    (hadd : IsCompletelyAdditiveOnProjections M φ)
    (hlsc : CStarAlgebra.IsNormLowerSemicontinuous M φ) :
    M.PreservesDirectedSuprema φ := by
  have hsup := isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc hφ hadd hlsc
  intro S x hne hpos hdir hlub
  have ⟨s₀, hs₀⟩ := id hne
  have hx0 : 0 ≤ x := (hpos s₀ hs₀).trans (hlub.1 hs₀)
  have : Nonempty ↥S := ⟨⟨s₀, hs₀⟩⟩
  have hbdd (ω : NormalPositiveFunctional M) : BddAbove (Set.range fun s : ↥S ↦ (ω s.1).re) :=
    ⟨(ω x).re, by
      rintro _ ⟨s, rfl⟩
      have h1 := (Complex.nonneg_iff.mp (ω.apply_nonneg (sub_nonneg.mpr (hlub.1 s.2)))).1
      rwa [map_sub, Complex.sub_re, sub_nonneg] at h1⟩
  rw [hsup x hx0, iSup_congr fun ω ↦ by
    rw [ω.1.map_isLUB_of_directedOn hne hpos hdir hlub, ennreal_ofReal_ciSup _ (hbdd ω.1)],
    iSup_comm]
  exact iSup_congr fun s ↦ (hsup s.1 (hpos s.1 s.2)).symm

end GeneralTheorem

end Papers.arxiv_2610_35774
