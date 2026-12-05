module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13989.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import all Papers.arxiv_2609_13989.Defs
import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicCalculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Whole-Space Velocity Maximum Principle and Local Viscous Gradient Estimates (`arxiv-2609.13989`)

This module proves the whole-space parabolic maximum principle
(`Vsol_mem_Icc_of_isScalarVelocitySol`) for the scalar velocity PDE `(3.4)` and formalizes
Lemma 4.2 (`lem:power_entropy_V`): the exact power-entropy identity `(4.22)` and the uniform local
`L²(0, T; H¹_loc)` viscous gradient estimate `(4.23)` for positive classical solutions of `(3.4)`.

## Main declarations

- `Papers.arxiv_2609_13989.Vsol_mem_Icc_of_isScalarVelocitySol`: whole-space parabolic invariant
  interval `[m₀, M₀]` for bounded classical solutions of `(3.4)`.
- `Papers.arxiv_2609_13989.powerEntropy`, `Papers.arxiv_2609_13989.powerEntropyFlux`:
  power entropy `η_β(v) = v ^ (-β)` and associated flux `q_β(v)` from Lemma 4.2.
- `Papers.arxiv_2609_13989.powerEntropy_identity`: exact pointwise identity `(4.22)`.
- `Papers.arxiv_2609_13989.local_viscous_gradient_estimate`,
  `Papers.arxiv_2609_13989.local_viscous_gradient_estimate_uniform`: local viscous gradient
  bound `(4.23)` on every compact `K ⊆ ℝ^d`, uniformly in `0 < ε ≤ 1`.

## Source correspondence

- `main.tex`:
  - Proposition 3.2 (`lem:global_viscous`, lines 1152-1322), scalar invariant interval `[m₀, M₀]`
    for `(3.4)`: `Vsol_mem_Icc_of_isScalarVelocitySol`.
  - Lemma 4.2 (`lem:power_entropy_V`, lines 1854-2040): `powerEntropy`, `powerEntropyFlux`,
    `powerEntropy_identity`, `local_viscous_gradient_estimate`,
    `local_viscous_gradient_estimate_uniform`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level findings.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff Gradient ENNReal

/-! ### 1. Calculus and Integrability Helpers -/

section Helpers

private lemma coordPartial_eq_partialDeriv {d : ℕ} (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j f x = TauCeti.PDE.partialDeriv j f x := by
  rw [coordPartial_apply, TauCeti.PDE.partialDeriv_apply]

private lemma sum_coordPartial_sq_eq_norm_gradient_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    ∑ j : Fin d, (coordPartial j f x) ^ 2 = ‖gradient f x‖ ^ 2 := by
  simp_rw [coordPartial_eq_partialDeriv]
  exact TauCeti.PDE.sum_partialDeriv_sq_eq_norm_gradient_sq hf

private lemma abs_coordPartial_le_norm_gradient {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    |coordPartial j f x| ≤ ‖gradient f x‖ := by
  rw [coordPartial_apply, hf.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_one _)

private lemma laplacian_eq_sum_coordPartial {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian f x = ∑ j : Fin d, coordPartial j (coordPartial j f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ fderiv ℝ f y ((EuclideanSpace.basisFun (Fin d) ℝ) j)) =
      coordPartial j f := by
    ext y; simp [coordPartial_apply, EuclideanSpace.basisFun_apply]
  rw [hfun, coordPartial_apply, EuclideanSpace.basisFun_apply]

private lemma fderiv_comp_scalar {d : ℕ} {F : ℝ → ℝ} {F' : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : HasDerivAt F F' (f x)) (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    coordPartial j (fun y ↦ F (f y)) x = F' * coordPartial j f x := by
  have hcomp : (fun y ↦ F (f y)) = F ∘ f := rfl
  rw [coordPartial_apply, coordPartial_apply, hcomp,
    (hF.comp_hasFDerivAt x hf.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

private lemma continuous_coordPartial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (j : Fin d) : Continuous (coordPartial j f) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun x ↦
    (coordPartial_apply j f x).symm

private lemma hasCompactSupport_coordPartial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) (j : Fin d) : HasCompactSupport (coordPartial j f) :=
  hf.mono' fun _ hx ↦ by_contra fun hnx ↦
    hx (by rw [coordPartial_apply, fderiv_of_notMem_tsupport ℝ hnx, _root_.zero_apply])

private lemma hasCompactSupport_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ f x ^ 2) :=
  hf.mono' fun _ hx ↦ by_contra fun hnx ↦
    hx (by simp [image_eq_zero_of_notMem_tsupport hnx])

private lemma integral_mul_coordPartial_eq_neg {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    ∫ x, f x * coordPartial j g x = -∫ x, coordPartial j f x * g x := by
  simp_rw [coordPartial_eq_partialDeriv]
  refine TauCeti.PDE.integral_mul_partialDeriv_eq_neg j ?_ ?_ ?_
    (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
  · simp_rw [← coordPartial_eq_partialDeriv]
    exact ((continuous_coordPartial hf j).mul hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial hf_supp j).mul_right
  · simp_rw [← coordPartial_eq_partialDeriv]
    exact (hf.continuous.mul (continuous_coordPartial hg j)).integrable_of_hasCompactSupport
      hf_supp.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf_supp.mul_right

private lemma contDiff_rpow_pos {d : ℕ} {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    ContDiff ℝ n (fun x ↦ f x ^ p) := by
  have heq : (fun x ↦ f x ^ p) = fun x ↦ Real.exp (Real.log (f x) * p) :=
    funext fun x ↦ Real.rpow_def_of_pos (hpos x) p
  rw [heq]
  exact ((hf.log fun x ↦ (hpos x).ne').mul contDiff_const).exp

private lemma continuousOn_setIntegral_of_compact {d : ℕ} {T : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (Icc 0 T ×ˢ S)) :
    ContinuousOn (fun t ↦ ∫ x in S, g t x) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).bddAbove_image hg.norm
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  refine continuousOn_of_dominated (μ := volume.restrict S) (F := g)
    (bound := fun _ ↦ max M 0) (fun t ht ↦ ((hg.comp (continuous_const.prodMk
      continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩).integrableOn_compact
      hS).aestronglyMeasurable) (fun t ht ↦ ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hle : ‖g t x‖ ≤ M := by simpa [Real.norm_eq_abs] using hM ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    exact hle.trans (le_max_left M 0)
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hx⟩

private lemma continuousOn_integral_of_compactSupport {d : ℕ} {T : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hg_supp : ∀ t ∈ Icc 0 T, ∀ x ∉ S, g t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, g t x) (Icc 0 T) :=
  (continuousOn_setIntegral_of_compact hS (hg.mono (prod_mono le_rfl (subset_univ _)))).congr
    fun t ht ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero (hg_supp t ht)).symm

private lemma integral_intervalIntegral_swap_of_compactSupport {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hg_supp : ∀ t ∈ Icc 0 T, ∀ x ∉ S, g t x = 0) :
    ∫ t in (0 : ℝ)..T, ∫ x, g t x = ∫ x, ∫ t in (0 : ℝ)..T, g t x := by
  have hint_on : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)) := by
    have h1 := (hg.mono (prod_mono le_rfl (subset_univ _))).integrableOn_compact
      (μ := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))) (isCompact_Icc.prod hS)
    have h2 := h1.mono_set (prod_mono Ioc_subset_Icc_self le_rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  have hswap := (integral_prod (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
    hint_on).symm.trans (integral_prod_symm
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) hint_on)
  rw [intervalIntegral.integral_of_le hT]
  have hlhs : ∫ t in Ioc 0 T, ∫ x, g t x = ∫ t in Ioc 0 T, ∫ x in S, g t x :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hg_supp t (Ioc_subset_Icc_self ht))).symm
  have hrhs : ∫ x, ∫ t in (0 : ℝ)..T, g t x = ∫ x in S, ∫ t in Ioc 0 T, g t x := by
    have hzero : ∀ x ∉ S, ∫ t in (0 : ℝ)..T, g t x = 0 := fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        hg_supp t (Ioc_subset_Icc_self ht) x hx
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact setIntegral_congr_fun hS.measurableSet fun x _ ↦ intervalIntegral.integral_of_le hT
  rw [hlhs, hrhs]; exact hswap

end Helpers

/-! ### 2. Whole-Space Parabolic Maximum Principle for `(3.4)` -/

section MaximumPrinciple

private lemma scalarVelocity_pde_operator_eq {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : EuclideanSpace ℝ (Fin d)) :
    let a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ (ε * k * Vsol y t) • 1
    let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ∑ j : Fin d,
        (ε * coordPartial j (fun z ↦ Vsol z t) y - (k + 1) * Vsol y t) •
          EuclideanSpace.single j 1
    deriv (fun s ↦ Vsol x s) t =
      ∑ i : Fin d, ∑ j : Fin d, a x i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ Vsol y t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ Vsol y t) x (b x) := by
  intro a b
  have hcd : ContDiff ℝ 2 (fun y ↦ Vsol y t) := hsol.2.1 t ht
  have hdiff : DifferentiableAt ℝ (fun y ↦ Vsol y t) x := (hcd.differentiable (by norm_num)) x
  have hA : ∑ i : Fin d, ∑ j : Fin d, a x i j *
      fderiv ℝ (fderiv ℝ (fun y ↦ Vsol y t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
      ε * k * Vsol x t * Laplacian.laplacian (fun y ↦ Vsol y t) x := by
    have hdiag : ∀ i : Fin d, ∑ j : Fin d, a x i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ Vsol y t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) = (ε * k * Vsol x t) *
        fderiv ℝ (fderiv ℝ (fun y ↦ Vsol y t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro j _ hji; simp [a, hji.symm]
      · simp
    simp_rw [hdiag, ← Finset.mul_sum]
    congr 1; rw [laplacian_eq_sum_coordPartial hcd x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpf : coordPartial i (fun y ↦ Vsol y t) =
        fun y ↦ fderiv ℝ (fun z ↦ Vsol z t) y (EuclideanSpace.single i 1) := by
      ext y; simp [coordPartial_apply]
    have hd := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x).hasFDerivAt)
    rw [coordPartial_apply, hpf, show (fun y ↦ fderiv ℝ (fun z ↦ Vsol z t) y
      (EuclideanSpace.single i 1)) = (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)) ∘ fderiv ℝ (fun z ↦ Vsol z t) from rfl, hd.fderiv]
    simp
  have hB : fderiv ℝ (fun y ↦ Vsol y t) x (b x) =
      ε * ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 -
        (k + 1) * Vsol x t * ∑ j : Fin d, coordPartial j (fun y ↦ Vsol y t) x := by
    simp only [b, map_sum, map_smul, smul_eq_mul, ← coordPartial_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← sq]
    rw [sum_coordPartial_sq_eq_norm_gradient_sq hdiff]
  have hpde := hsol.2.2.2.2.2 x t ht
  rw [hA, hB]; linarith

/-- **Whole-space parabolic maximum principle for `(3.4)`**: any bounded classical `C^{2,1}`
solution `Vsol` of `(3.4)` with initial data `m₀ ≤ V₀ ≤ M₀` remains in `[m₀, M₀]` on
`ℝ^d × [0, T]`. -/
theorem Vsol_mem_Icc_of_isScalarVelocitySol {d : ℕ} {ε k T m₀ M₀ : ℝ}
    (hε : 0 < ε) (hk : 0 < k)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hbdd : ∃ M_V M_g : ℝ, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      Vsol x t ≤ M_V ∧ ‖gradient (fun y ↦ Vsol y t) x‖ ≤ M_g)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), m₀ ≤ V₀ x ∧ V₀ x ≤ M₀) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀ := by
  obtain ⟨M_V, M_g, hMVg⟩ := hbdd
  let M_V' := max M_V 0; let M_g' := max M_g 0
  let a : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun t x ↦ (ε * k * Vsol x t) • 1
  let b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t x ↦ ∑ j : Fin d,
    (ε * coordPartial j (fun y ↦ Vsol y t) x - (k + 1) * Vsol x t) • EuclideanSpace.single j 1
  let c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
  let Lam := (d : ℝ) * ε * k * M_V'; let β := (d : ℝ) * (ε * M_g' + (k + 1) * M_V')
  have ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      0 ≤ (a t x).toQuadraticForm' ξ := fun t ht x ξ ↦ by
    have hV := hsol.2.2.2.2.1 x t (Ioo_subset_Icc_self ht)
    rw [Matrix.toQuadraticForm'_apply]
    simp only [a, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ ↦
      (mul_nonneg (mul_nonneg (mul_nonneg hε.le hk.le) hV.le)
        (mul_self_nonneg (ξ i))).trans_eq (by ring)
  have htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2) := fun t ht x ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hV := hsol.2.2.2.2.1 x t htI
    have hVle : Vsol x t ≤ M_V' := (hMVg t htI x).1.trans (le_max_left _ _)
    have htr_eq : (a t x).trace = (d : ℝ) * (ε * k * Vsol x t) := by
      simp [a, Matrix.trace_smul, Matrix.trace_one]; ring
    have hLam0 : 0 ≤ Lam := by have : 0 ≤ M_V' := le_max_right _ _; dsimp [Lam]; positivity
    rw [htr_eq]
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) * ε * k by positivity, sq_nonneg ‖x‖]
  have hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖) := fun t ht x ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hdiff := ((hsol.2.1 t htI).differentiable (by norm_num)) x
    have hVabs : |Vsol x t| ≤ M_V' :=
      (abs_of_pos (hsol.2.2.2.2.1 x t htI)).symm ▸ (hMVg t htI x).1.trans (le_max_left _ _)
    have hg_bd : ∀ j, |coordPartial j (fun y ↦ Vsol y t) x| ≤ M_g' := fun j ↦
      (abs_coordPartial_le_norm_gradient hdiff j).trans ((hMVg t htI x).2.trans (le_max_left _ _))
    have hsum : ‖b t x‖ ≤ β := by
      calc ‖b t x‖ ≤ ∑ j : Fin d, ‖(ε * coordPartial j (fun y ↦ Vsol y t) x -
              (k + 1) * Vsol x t) • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, (ε * M_g' + (k + 1) * M_V') := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp
            have h2 : |ε * coordPartial j (fun y ↦ Vsol y t) x - (k + 1) * Vsol x t| ≤
                ε * M_g' + (k + 1) * M_V' := (abs_sub _ _).trans <| by
              rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (by linarith : 0 < k + 1)]
              gcongr; exact hg_bd j
            simpa using mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = β := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hβ0 : 0 ≤ β := by
      have : 0 ≤ M_g' := le_max_right _ _; have : 0 ≤ M_V' := le_max_right _ _
      dsimp [β]; positivity
    exact hsum.trans (le_mul_of_one_le_right hβ0 (by linarith [norm_nonneg x]))
  have hP_V : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ Vsol x s) t -
        (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (fun y ↦ Vsol y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ Vsol y t) x (b t x) + c t x * Vsol x t) = 0 := fun t ht x ↦ by
    simp only [c, zero_mul, add_zero]
    exact sub_eq_zero.mpr (scalarVelocity_pde_operator_eq hsol (Ioo_subset_Icc_self ht) x)
  have hP_C : ∀ (C : ℝ) ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun _ : ℝ ↦ C) t -
        (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ C)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ C) x (b t x) + c t x * C) = 0 :=
    fun C _ _ _ ↦ by simp [c]
  have hbdd_u : BddAbove (Function.uncurry (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
      Vsol x t - M₀) '' (Icc 0 T ×ˢ univ)) := ⟨M_V - M₀, by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩; exact sub_le_sub_right (hMVg t ht x).1 M₀⟩
  have hbdd_l : BddAbove (Function.uncurry (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
      m₀ - Vsol x t) '' (Icc 0 T ×ˢ univ)) := ⟨m₀, by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    simp only [Function.uncurry_apply_pair]; linarith [hsol.2.2.2.2.1 x t ht]⟩
  have hup := TauCeti.PDE.le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (u := fun t x ↦ Vsol x t) (v := fun _ _ ↦ M₀) ha htr hb (fun _ _ _ ↦ le_rfl) hcont
    continuousOn_const hbdd_u (fun _ ht _ ↦ (hsol.2.1 _ (Ioo_subset_Icc_self ht)).contDiffAt)
    (fun _ _ _ ↦ contDiffAt_const) (fun _ ht x ↦ hsol.2.2.2.1 x _ (Ioo_subset_Icc_self ht))
    (fun _ _ _ ↦ differentiableAt_const _) (fun t ht x ↦ by rw [hP_V ht x, hP_C M₀ ht x])
    (fun x ↦ by rw [hsol.1 x]; exact (hinit x).2)
  have hlo := TauCeti.PDE.le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (u := fun _ _ ↦ m₀) (v := fun t x ↦ Vsol x t) ha htr hb (fun _ _ _ ↦ le_rfl)
    continuousOn_const hcont hbdd_l (fun _ _ _ ↦ contDiffAt_const)
    (fun _ ht _ ↦ (hsol.2.1 _ (Ioo_subset_Icc_self ht)).contDiffAt)
    (fun _ _ _ ↦ differentiableAt_const _) (fun _ ht x ↦ hsol.2.2.2.1 x _ (Ioo_subset_Icc_self ht))
    (fun t ht x ↦ by rw [hP_C m₀ ht x, hP_V ht x])
    (fun x ↦ by rw [hsol.1 x]; exact (hinit x).1)
  exact fun t ht x ↦ ⟨hlo ht x, hup ht x⟩

end MaximumPrinciple

/-! ### 3. Power-Entropy Identity and Local Viscous Gradient Estimate (Lemma 4.2) -/

section PowerEntropy

/-- Power entropy `η_β(v) = v ^ (-β)` from Lemma 4.2 (`lem:power_entropy_V`). -/
def powerEntropy (β v : ℝ) : ℝ := v ^ (-β)

/-- Definitional formula for `powerEntropy`. -/
theorem powerEntropy_def : powerEntropy = fun β v : ℝ ↦ v ^ (-β) := by
  ext β v; simp [powerEntropy]

/-- Evaluation formula for `powerEntropy`. -/
@[simp]
theorem powerEntropy_apply (β v : ℝ) : powerEntropy β v = v ^ (-β) := by
  simp [powerEntropy]

/-- Power-entropy flux `q_β(v)` from Lemma 4.2 (`lem:power_entropy_V`). -/
def powerEntropyFlux (k β v : ℝ) : ℝ :=
  if β = 1 then -(k + 1) * Real.log v else (β * (k + 1) / (β - 1)) * v ^ (1 - β)

/-- Definitional formula for `powerEntropyFlux`. -/
theorem powerEntropyFlux_def :
    powerEntropyFlux = fun k β v : ℝ ↦
      if β = 1 then -(k + 1) * Real.log v else (β * (k + 1) / (β - 1)) * v ^ (1 - β) := by
  ext k β v; simp [powerEntropyFlux]

/-- Evaluation formula for `powerEntropyFlux` when `β = 1`. -/
@[simp]
theorem powerEntropyFlux_one (k v : ℝ) :
    powerEntropyFlux k 1 v = -(k + 1) * Real.log v := by
  simp [powerEntropyFlux]

/-- Evaluation formula for `powerEntropyFlux` when `β ≠ 1`. -/
@[simp]
theorem powerEntropyFlux_of_ne_one (k : ℝ) {β : ℝ} (hβ : β ≠ 1) (v : ℝ) :
    powerEntropyFlux k β v = (β * (k + 1) / (β - 1)) * v ^ (1 - β) := by
  simp [powerEntropyFlux, hβ]

private lemma hasDerivAt_powerEntropy (β : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (powerEntropy β) (-β * v ^ (-β - 1)) v := by
  simpa [powerEntropy_def] using Real.hasDerivAt_rpow_const (p := -β) (Or.inl hv.ne')

private lemma hasDerivAt_powerEntropyFlux (k β : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (powerEntropyFlux k β) (-β * (k + 1) * v ^ (-β)) v := by
  by_cases hβ : β = 1
  · subst hβ
    rw [show powerEntropyFlux k 1 = fun w ↦ -(k + 1) * Real.log w from
      funext (powerEntropyFlux_one k)]
    refine ((Real.hasDerivAt_log hv.ne').const_mul (-(k + 1))).congr_deriv ?_
    rw [Real.rpow_neg_one]; ring
  · rw [show powerEntropyFlux k β = fun w ↦ (β * (k + 1) / (β - 1)) * w ^ (1 - β) from
      funext (powerEntropyFlux_of_ne_one k hβ)]
    refine ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hv.ne')).const_mul
      (β * (k + 1) / (β - 1))).congr_deriv ?_
    have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
    rw [show 1 - β - 1 = -β by ring]; field_simp [hsub]; ring

/-- **Pointwise power-entropy identity `(4.22)`** from Lemma 4.2 (`lem:power_entropy_V`). -/
theorem powerEntropy_identity {d : ℕ} {ε k β T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun s ↦ powerEntropy β (Vsol x s)) t +
      ∑ j : Fin d, coordPartial j (fun y ↦ powerEntropyFlux k β (Vsol y t)) x =
    -ε * β * k * ∑ j : Fin d,
      coordPartial j (fun y ↦ Vsol y t ^ (-β) * coordPartial j (fun z ↦ Vsol z t) y) x -
    ε * β * (1 + k * β) * Vsol x t ^ (-β - 1) * ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 := by
  let v := fun y ↦ Vsol y t
  have hcd : ContDiff ℝ 2 v := hsol.2.1 t ht
  have hdiff_x : ∀ y, DifferentiableAt ℝ v y := fun y ↦ (hcd.differentiable (by norm_num)) y
  have hpos : ∀ y, 0 < v y := fun y ↦ hsol.2.2.2.2.1 y t ht
  have ht_deriv : deriv (fun s ↦ powerEntropy β (Vsol x s)) t =
      -β * Vsol x t ^ (-β - 1) * deriv (fun s ↦ Vsol x s) t :=
    ((hasDerivAt_powerEntropy β (hpos x)).comp t (hsol.2.2.2.1 x t ht).hasDerivAt).deriv
  have hflux : ∀ j : Fin d, coordPartial j (fun y ↦ powerEntropyFlux k β (Vsol y t)) x =
      -β * (k + 1) * Vsol x t ^ (-β) * coordPartial j (fun y ↦ Vsol y t) x :=
    fun j ↦ fderiv_comp_scalar (hasDerivAt_powerEntropyFlux k β (hpos x)) (hdiff_x x) j
  have hdiv_term : ∀ j : Fin d,
      coordPartial j (fun y ↦ Vsol y t ^ (-β) * coordPartial j (fun z ↦ Vsol z t) y) x =
      Vsol x t ^ (-β) * coordPartial j (coordPartial j (fun y ↦ Vsol y t)) x -
        β * Vsol x t ^ (-β - 1) * (coordPartial j (fun y ↦ Vsol y t) x) ^ 2 := fun j ↦ by
    have hpf : coordPartial j v = fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1) := by
      ext y; simp [coordPartial_apply]
    have hdp : DifferentiableAt ℝ (coordPartial j v) x := hpf ▸
      ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
        (differentiableAt_const _)
    rw [coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_mul j
      ((hdiff_x x).rpow_const (Or.inl (hpos x).ne')) hdp]
    simp_rw [← coordPartial_eq_partialDeriv]
    rw [fderiv_comp_scalar (F := fun w : ℝ ↦ w ^ (-β))
      (Real.hasDerivAt_rpow_const (Or.inl (hpos x).ne')) (hdiff_x x) j]
    ring
  simp_rw [ht_deriv, hflux, hdiv_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← laplacian_eq_sum_coordPartial hcd x, sum_coordPartial_sq_eq_norm_gradient_sq (hdiff_x x)]
  have hrpow : Vsol x t ^ (-β) = Vsol x t ^ (-β - 1) * Vsol x t := by
    calc Vsol x t ^ (-β) = Vsol x t ^ ((-β - 1) + 1) := by ring_nf
      _ = Vsol x t ^ (-β - 1) * Vsol x t ^ (1 : ℝ) := Real.rpow_add (hpos x) _ _
      _ = Vsol x t ^ (-β - 1) * Vsol x t := by rw [Real.rpow_one]
  rw [hrpow]
  linear_combination (-β * Vsol x t ^ (-β - 1)) * hsol.2.2.2.2.2 x t ht

private lemma abs_powerEntropyFlux_le {k β m₀ M₀ v : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hm₀ : 0 < m₀) (hv_lo : m₀ ≤ v) (hv_hi : v ≤ M₀) :
    |powerEntropyFlux k β v| ≤
      if β = 1 then (k + 1) * max |Real.log m₀| |Real.log M₀|
      else |β * (k + 1) / (β - 1)| * max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) := by
  have hv_pos : 0 < v := lt_of_lt_of_le hm₀ hv_lo
  by_cases h1 : β = 1
  · subst h1
    simp only [↓reduceIte, powerEntropyFlux_one, abs_mul, abs_neg,
      abs_of_pos (by linarith : (0 : ℝ) < k + 1)]
    gcongr; rw [abs_le]
    exact ⟨by linarith [Real.log_le_log hm₀ hv_lo, neg_abs_le (Real.log m₀),
        le_max_left |Real.log m₀| |Real.log M₀|],
      by linarith [Real.log_le_log hv_pos hv_hi, le_abs_self (Real.log M₀),
        le_max_right |Real.log m₀| |Real.log M₀|]⟩
  · simp only [h1, ↓reduceIte, powerEntropyFlux_of_ne_one k h1, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hv_pos (1 - β))]
    gcongr
    by_cases hle : 0 ≤ 1 - β
    · exact (Real.rpow_le_rpow hv_pos.le hv_hi hle).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm₀ hv_lo (not_le.mp hle).le).trans (le_max_left _ _)

private lemma young_powerEntropy_cross {ε k β m₀ M₀ v χ_val dχ_val p : ℝ}
    (hε : 0 < ε) (hk : 0 < k) (hβ : 0 < β) (hm₀ : 0 < m₀) (hlo : m₀ ≤ v) (hhi : v ≤ M₀) :
    ε * β * k * (2 * χ_val * dχ_val * (v ^ (-β) * p)) ≤
      (ε * β * (1 + k * β) / 2) * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) +
        ε * (2 * β * k ^ 2 / (1 + k * β)) *
          max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) * dχ_val ^ 2 := by
  have hv : 0 < v := lt_of_lt_of_le hm₀ hlo
  have hr1 : v ^ (-β) = v ^ (-β - 1) * v := by
    calc v ^ (-β) = v ^ ((-β - 1) + 1) := by ring_nf
      _ = v ^ (-β - 1) * v := by rw [Real.rpow_add hv, Real.rpow_one]
  have hr2 : v ^ (-β - 1) * v ^ 2 = v ^ (1 - β) := by
    calc v ^ (-β - 1) * v ^ 2 = v ^ (-β - 1) * v ^ (2 : ℝ) := by rw [← Real.rpow_two]
      _ = v ^ ((-β - 1) + 2) := (Real.rpow_add hv _ _).symm
      _ = v ^ (1 - β) := by ring_nf
  let η : ℝ := (1 + k * β) / (2 * k)
  have hη : 0 < η := by positivity
  have hsq : 0 ≤ (v ^ (-β - 1) * (η * χ_val * p - v * dχ_val) ^ 2) / η :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (sq_nonneg _)) hη.le
  have hexp : (v ^ (-β - 1) * (η * χ_val * p - v * dχ_val) ^ 2) / η =
      η * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) + η⁻¹ * (v ^ (1 - β) * dχ_val ^ 2) -
        2 * χ_val * dχ_val * (v ^ (-β) * p) := by
    rw [← hr2]; calc _ = (v ^ (-β - 1) * (η * χ_val * p - v * dχ_val) ^ 2) / η := rfl
      _ = η * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) + η⁻¹ * ((v ^ (-β - 1) * v ^ 2) * dχ_val ^ 2) -
          2 * χ_val * dχ_val * ((v ^ (-β - 1) * v) * p) := by field_simp [hη.ne']; ring
      _ = _ := by rw [hr1]
  have hR : v ^ (1 - β) ≤ max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) := by
    by_cases hle : 0 ≤ 1 - β
    · exact (Real.rpow_le_rpow hv.le hhi hle).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm₀ hlo (not_le.mp hle).le).trans (le_max_left _ _)
  have h2 : 2 * χ_val * dχ_val * (v ^ (-β) * p) ≤
      η * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) +
        η⁻¹ * (max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) * dχ_val ^ 2) := by
    have h3 : η⁻¹ * (v ^ (1 - β) * dχ_val ^ 2) ≤
        η⁻¹ * (max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) * dχ_val ^ 2) := by gcongr
    linarith [hexp ▸ hsq]
  have hc1 : ε * β * k * η = ε * β * (1 + k * β) / 2 := by
    dsimp only [η]; field_simp [hk.ne']
  have hc2 : ε * β * k * η⁻¹ = ε * (2 * β * k ^ 2 / (1 + k * β)) := by
    dsimp only [η]; field_simp [hk.ne', (by positivity : 0 < 1 + k * β).ne']
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε * β * k)
  refine h4.trans_eq ?_
  calc
    ε * β * k * (η * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) +
        η⁻¹ * (max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) * dχ_val ^ 2))
      = (ε * β * k * η) * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) +
          (ε * β * k * η⁻¹) * (max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) * dχ_val ^ 2) := by ring
    _ = (ε * β * (1 + k * β) / 2) * (χ_val ^ 2 * v ^ (-β - 1) * p ^ 2) +
          ε * (2 * β * k ^ 2 / (1 + k * β)) *
            max (m₀ ^ (1 - β)) (M₀ ^ (1 - β)) * dχ_val ^ 2 := by
        rw [hc1, hc2]; ring

private lemma slice_viscous_gradient_bound {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {ε k β T m₀ M₀ : ℝ} (hε : 0 < ε) (hk : 0 < k) (hβ : 0 < β)
    (hm₀ : 0 < m₀) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) (hχ_one : ∀ x ∈ K, χ x = 1)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_Vt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Q_max :=
      if β = 1 then (k + 1) * max |Real.log m₀| |Real.log M₀|
      else |β * (k + 1) / (β - 1)| * max (m₀ ^ (1 - β)) (M₀ ^ (1 - β))
    let R_pow := max (m₀ ^ (1 - β)) (M₀ ^ (1 - β))
    let I_dchi := ∑ j : Fin d, ∫ x, |coordPartial j (fun y ↦ χ y ^ 2) x|
    let I_dchi_sq := ∑ j : Fin d, ∫ x, (coordPartial j χ x) ^ 2
    let c₀ := (β * (1 + k * β) / 2) * M₀ ^ (-β - 1)
    c₀ * ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 ≤
      (-∫ x, χ x ^ 2 * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) / ε +
        (Q_max * I_dchi) / ε + (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq := by
  intro Q_max R_pow I_dchi I_dchi_sq c₀
  let v := fun y ↦ Vsol y t
  let χ2 := fun y ↦ χ y ^ 2
  have hχ2_cd : ContDiff ℝ ∞ χ2 := hχ_cd.pow 2
  have hχ2_cd1 : ContDiff ℝ 1 χ2 := hχ2_cd.of_le (by simp)
  have hχ2_supp : HasCompactSupport χ2 := hasCompactSupport_sq hχ_supp
  have hcd : ContDiff ℝ 2 v := hsol.2.1 t ht
  have hcd1 : ContDiff ℝ 1 v := hcd.of_le (by norm_num)
  have hdiff_x : ∀ x, DifferentiableAt ℝ v x := fun x ↦ (hcd.differentiable (by norm_num)) x
  have hpos : ∀ x, 0 < v x := fun x ↦ hsol.2.2.2.2.1 x t ht
  have hq_cd : ContDiff ℝ 1 (fun y ↦ powerEntropyFlux k β (v y)) := by
    by_cases h1 : β = 1
    · subst h1
      rw [show (fun y ↦ powerEntropyFlux k 1 (v y)) =
        fun y ↦ -(k + 1) * Real.log (v y) from funext fun y ↦ powerEntropyFlux_one k _]
      exact contDiff_const.mul (hcd1.log fun y ↦ (hpos y).ne')
    · rw [show (fun y ↦ powerEntropyFlux k β (v y)) =
        fun y ↦ (β * (k + 1) / (β - 1)) * (v y) ^ (1 - β) from
        funext fun y ↦ powerEntropyFlux_of_ne_one k h1 _]
      exact contDiff_const.mul (contDiff_rpow_pos hcd1 hpos (1 - β))
  have hv_cd : ∀ j : Fin d, ContDiff ℝ 1 (fun y ↦ v y ^ (-β) * coordPartial j v y) := fun j ↦ by
    have hpf : coordPartial j v = fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1) := by
      ext y; simp [coordPartial_apply]
    exact (contDiff_rpow_pos hcd1 hpos (-β)).mul
      (hpf ▸ (hcd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hflux_ibp : ∀ j : Fin d,
      ∫ x, χ2 x * coordPartial j (fun y ↦ powerEntropyFlux k β (v y)) x =
        -∫ x, coordPartial j χ2 x * powerEntropyFlux k β (v x) := fun j ↦
    integral_mul_coordPartial_eq_neg j hχ2_cd1 hχ2_supp hq_cd
  have hv_ibp : ∀ j : Fin d,
      ∫ x, χ2 x * coordPartial j (fun y ↦ v y ^ (-β) * coordPartial j v y) x =
        -∫ x, coordPartial j χ2 x * (v x ^ (-β) * coordPartial j v x) := fun j ↦
    integral_mul_coordPartial_eq_neg j hχ2_cd1 hχ2_supp (hv_cd j)
  have hint_t : Integrable (fun x ↦ χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) := by
    have hVt : Continuous (fun x ↦ deriv (fun s ↦ Vsol x s) t) :=
      hcont_Vt.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    have heq : (fun x ↦ χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) =
        fun x ↦ χ2 x * (-β * v x ^ (-β - 1) * deriv (fun s ↦ Vsol x s) t) := funext fun x ↦
      congrArg (χ2 x * ·) ((hasDerivAt_powerEntropy β (hpos x)).comp t
        (hsol.2.2.2.1 x t ht).hasDerivAt).deriv
    rw [heq]
    have hrpow_cont : Continuous (fun x ↦ v x ^ (-β - 1)) :=
      (contDiff_rpow_pos hcd1 hpos (-β - 1)).continuous
    exact (hχ2_cd.continuous.mul ((continuous_const.mul hrpow_cont).mul
      hVt)).integrable_of_hasCompactSupport (μ := volume) hχ2_supp.mul_right
  have hint_flux : ∀ j : Fin d,
      Integrable (fun x ↦ χ2 x * coordPartial j (fun y ↦ powerEntropyFlux k β (v y)) x) :=
    fun j ↦ (hχ2_cd.continuous.mul
      (continuous_coordPartial hq_cd j)).integrable_of_hasCompactSupport hχ2_supp.mul_right
  have hint_div : ∀ j : Fin d,
      Integrable (fun x ↦ χ2 x * coordPartial j (fun y ↦ v y ^ (-β) * coordPartial j v y) x) :=
    fun j ↦ (hχ2_cd.continuous.mul
      (continuous_coordPartial (hv_cd j) j)).integrable_of_hasCompactSupport hχ2_supp.mul_right
  have hint_grad : Integrable (fun x ↦ χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) := by
    have hct : Continuous (fun x ↦ χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) :=
      (hχ2_cd.continuous.mul (contDiff_rpow_pos hcd1 hpos (-β - 1)).continuous).mul
        ((hcd.continuous_gradient (by norm_num)).norm.pow 2)
    exact hct.integrable_of_hasCompactSupport (μ := volume) hχ2_supp.mul_right.mul_right
  have hid : ∀ x, χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t +
        ∑ j : Fin d, χ2 x * coordPartial j (fun y ↦ powerEntropyFlux k β (v y)) x =
      -ε * β * k * ∑ j : Fin d, χ2 x * coordPartial j (fun y ↦ v y ^ (-β) * coordPartial j v y) x -
        ε * β * (1 + k * β) * (χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) := fun x ↦ by
    simp only [v]
    calc
      χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t +
          ∑ j : Fin d, χ2 x * coordPartial j (fun y ↦ powerEntropyFlux k β (Vsol y t)) x
        = χ2 x * (deriv (fun s ↦ powerEntropy β (Vsol x s)) t +
            ∑ j : Fin d, coordPartial j (fun y ↦ powerEntropyFlux k β (Vsol y t)) x) := by
          rw [mul_add, Finset.mul_sum]
      _ = χ2 x * (-ε * β * k * ∑ j : Fin d, coordPartial j
              (fun y ↦ Vsol y t ^ (-β) * coordPartial j (fun z ↦ Vsol z t) y) x -
            ε * β * (1 + k * β) * Vsol x t ^ (-β - 1) *
              ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2) :=
          congrArg (χ2 x * ·) (powerEntropy_identity (β := β) hsol x ht)
      _ = -ε * β * k * ∑ j : Fin d, χ2 x * coordPartial j
              (fun y ↦ Vsol y t ^ (-β) * coordPartial j (fun z ↦ Vsol z t) y) x -
            ε * β * (1 + k * β) * (χ2 x * Vsol x t ^ (-β - 1) *
              ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2) := by
          rw [mul_sub, mul_left_comm (χ2 x) (-ε * β * k), Finset.mul_sum]; ring
  have hint_id := congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ x, f x) (funext hid)
  rw [integral_add hint_t (integrable_finsetSum _ fun j _ ↦ hint_flux j),
    integral_finsetSum _ fun j _ ↦ hint_flux j,
    integral_sub ((integrable_finsetSum _ fun j _ ↦ hint_div j).const_mul _)
      (hint_grad.const_mul _),
    integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_div j,
    integral_const_mul] at hint_id
  simp_rw [hflux_ibp, hv_ibp, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg] at hint_id
  have hχ_diff : ∀ x, DifferentiableAt ℝ χ x := fun x ↦ (hχ_cd.differentiable (by simp)) x
  have hχ2_deriv_eq : ∀ j : Fin d, ∀ x, coordPartial j χ2 x = 2 * χ x * coordPartial j χ x :=
    fun j x ↦ by
      rw [coordPartial_eq_partialDeriv, show χ2 = fun y ↦ χ y * χ y from funext fun y ↦ sq (χ y),
        TauCeti.PDE.partialDeriv_mul j (hχ_diff x) (hχ_diff x), ← coordPartial_eq_partialDeriv]
      ring
  have hcross_pt : ∀ x,
      ε * β * k * ∑ j : Fin d, coordPartial j χ2 x * (v x ^ (-β) * coordPartial j v x) ≤
        (ε * β * (1 + k * β) / 2) * (χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) +
        ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * ∑ j : Fin d, (coordPartial j χ x) ^ 2 :=
    fun x ↦ by
      have hbd := hbounds x t ht
      calc _ = ∑ j : Fin d, ε * β * k * (2 * χ x * coordPartial j χ x *
              (v x ^ (-β) * coordPartial j v x)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hχ2_deriv_eq j x]
        _ ≤ ∑ j : Fin d, ((ε * β * (1 + k * β) / 2) *
                (χ2 x * v x ^ (-β - 1) * (coordPartial j v x) ^ 2) +
              ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * (coordPartial j χ x) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ young_powerEntropy_cross hε hk hβ hm₀ hbd.1 hbd.2
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum, sum_coordPartial_sq_eq_norm_gradient_sq (hdiff_x x)]
  have hχ2_dcd := fun j ↦ continuous_coordPartial hχ2_cd1 j
  have hχ2_dsupp := fun j ↦ hasCompactSupport_coordPartial hχ2_supp j
  have hdchi_int : ∀ j, Integrable (fun x ↦ coordPartial j χ x ^ 2) := fun j ↦
    ((continuous_coordPartial (hχ_cd.of_le (by simp)) j).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hasCompactSupport_coordPartial hχ_supp j))
  have hint_cross_j : ∀ j, Integrable
      (fun x ↦ coordPartial j χ2 x * (v x ^ (-β) * coordPartial j v x)) := fun j ↦
    ((hχ2_dcd j).mul (hv_cd j).continuous).integrable_of_hasCompactSupport (hχ2_dsupp j).mul_right
  have hint_dchi_sq : Integrable (fun x ↦ ∑ j : Fin d, (coordPartial j χ x) ^ 2) :=
    integrable_finsetSum _ fun j _ ↦ hdchi_int j
  have hcross_int :
      ε * β * k * ∑ j : Fin d, ∫ x, coordPartial j χ2 x * (v x ^ (-β) * coordPartial j v x) ≤
        (ε * β * (1 + k * β) / 2) *
            (∫ x, χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) +
          ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq := by
    calc
      ε * β * k * ∑ j : Fin d, ∫ x, coordPartial j χ2 x * (v x ^ (-β) * coordPartial j v x)
        = ∫ x, ε * β * k *
            ∑ j : Fin d, coordPartial j χ2 x * (v x ^ (-β) * coordPartial j v x) := by
          rw [← integral_finsetSum _ fun j _ ↦ hint_cross_j j, ← integral_const_mul]
      _ ≤ ∫ x, ((ε * β * (1 + k * β) / 2) * (χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) +
            ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * ∑ j : Fin d, (coordPartial j χ x) ^ 2) :=
          integral_mono ((integrable_finsetSum _ fun j _ ↦ hint_cross_j j).const_mul _)
            ((hint_grad.const_mul _).add (hint_dchi_sq.const_mul _)) hcross_pt
      _ = (ε * β * (1 + k * β) / 2) *
              (∫ x, χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) +
            ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq := by
          dsimp only [I_dchi_sq]
          rw [integral_add (hint_grad.const_mul _) (hint_dchi_sq.const_mul _), integral_const_mul,
            integral_const_mul, integral_finsetSum _ fun j _ ↦ hdchi_int j]
  have hflux_int : ∑ j : Fin d, ∫ x, coordPartial j χ2 x * powerEntropyFlux k β (v x) ≤
      Q_max * I_dchi := by
    have hterm : ∀ j : Fin d, ∫ x, coordPartial j χ2 x * powerEntropyFlux k β (v x) ≤
        Q_max * ∫ x, |coordPartial j χ2 x| := fun j ↦ by
      rw [← integral_const_mul]
      refine integral_mono (((hχ2_dcd j).mul hq_cd.continuous).integrable_of_hasCompactSupport
        (hχ2_dsupp j).mul_right) (((hχ2_dcd j).abs.integrable_of_hasCompactSupport
          (hχ2_dsupp j).abs).const_mul _) fun x ↦ ?_
      calc coordPartial j χ2 x * powerEntropyFlux k β (v x)
          ≤ |coordPartial j χ2 x| * |powerEntropyFlux k β (v x)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |coordPartial j χ2 x| * Q_max := by
            gcongr; exact abs_powerEntropyFlux_le hk hβ hm₀ (hbounds x t ht).1 (hbounds x t ht).2
        _ = Q_max * |coordPartial j χ2 x| := mul_comm _ _
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum _ _ _).symm
  have hK_le : M₀ ^ (-β - 1) * ∫ x in K, ‖gradient v x‖ ^ 2 ≤
      ∫ x, χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2 := by
    have hint_K : IntegrableOn (fun x ↦ M₀ ^ (-β - 1) * ‖gradient v x‖ ^ 2) K volume :=
      (continuous_const.mul ((hcd.continuous_gradient (by norm_num)).norm.pow 2 :
        Continuous fun x ↦ ‖gradient v x‖ ^ 2)).continuousOn.integrableOn_compact
        (μ := volume) hK
    rw [← integral_const_mul, ← integral_indicator hK.measurableSet]
    refine integral_mono (hint_K.integrable_indicator hK.measurableSet) hint_grad fun x ↦ ?_
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      simp only [χ2, hχ_one x hxK, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (hpos x) (hbounds x t ht).2 (by linarith)) (sq_nonneg _)
    · rw [indicator_of_notMem hxK]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos x).le _)) (sq_nonneg _)
  have hmain : ε * c₀ * ∫ x in K, ‖gradient v x‖ ^ 2 ≤
      (-∫ x, χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) + Q_max * I_dchi +
        ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq := by
    have h1 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ ε * β * (1 + k * β) / 2)
    have hc_eq : ε * c₀ * ∫ x in K, ‖gradient v x‖ ^ 2 =
        (ε * β * (1 + k * β) / 2) * (M₀ ^ (-β - 1) * ∫ x in K, ‖gradient v x‖ ^ 2) := by
      dsimp only [c₀]; ring
    have hsub_grad : ε * β * (1 + k * β) * ∫ x, χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2 =
        2 * ((ε * β * (1 + k * β) / 2) *
          ∫ x, χ2 x * v x ^ (-β - 1) * ‖gradient v x‖ ^ 2) := by ring
    linarith [hint_id, hflux_int, hcross_int, h1, hc_eq, hsub_grad]
  calc c₀ * ∫ x in K, ‖gradient v x‖ ^ 2
      = (ε * c₀ * ∫ x in K, ‖gradient v x‖ ^ 2) / ε := by
        rw [mul_assoc ε, mul_div_cancel_left₀ _ hε.ne']
    _ ≤ ((-∫ x, χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) + Q_max * I_dchi +
          ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq) / ε :=
        div_le_div_of_nonneg_right hmain hε.le
    _ = (-∫ x, χ x ^ 2 * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) / ε +
          (Q_max * I_dchi) / ε + (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq := by
        rw [add_div, add_div, show ε * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq / ε =
          (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq by field_simp [hε.ne']]

/-- **Local viscous gradient estimate `(4.23)`** from Lemma 4.2 (`lem:power_entropy_V`). -/
theorem local_viscous_gradient_estimate {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {k β T m₀ M₀ : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ (V₀ : EuclideanSpace ℝ (Fin d) → ℝ)
        (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
        IsScalarVelocitySol ε k T V₀ Vsol →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1) (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun y ↦ Vsol y p.1) p.2) (Icc 0 T ×ˢ univ) →
        (∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀) →
        ε * ∫ t in (0 : ℝ)..T, ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 ≤
          C₁ + C₂ * ε := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, by positivity, by linarith⟩
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := b
  have hχ_cd : ContDiff ℝ ∞ χ := b.contDiff
  have hχ_supp : HasCompactSupport χ := b.hasCompactSupport
  have hχ_one : ∀ x ∈ K, χ x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hKR₀ hx))
  let S : Set (EuclideanSpace ℝ (Fin d)) := tsupport χ
  have hS_comp : IsCompact S := hχ_supp
  let χ2 := fun x ↦ χ x ^ 2
  have hχ2_cd : ContDiff ℝ ∞ χ2 := hχ_cd.pow 2
  have hχ2_supp : HasCompactSupport χ2 := hasCompactSupport_sq hχ_supp
  have hχ2_zero : ∀ x ∉ S, χ2 x = 0 := fun x hx ↦ by simp [χ2, image_eq_zero_of_notMem_tsupport hx]
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀ hm₀M₀
  let Q_max := if β = 1 then (k + 1) * max |Real.log m₀| |Real.log M₀|
    else |β * (k + 1) / (β - 1)| * max (m₀ ^ (1 - β)) (M₀ ^ (1 - β))
  let R_pow := max (m₀ ^ (1 - β)) (M₀ ^ (1 - β))
  let I_chi2 := ∫ x, χ2 x
  let I_dchi := ∑ j : Fin d, ∫ x, |coordPartial j χ2 x|
  let I_dchi_sq := ∑ j : Fin d, ∫ x, (coordPartial j χ x) ^ 2
  let c₀ := (β * (1 + k * β) / 2) * M₀ ^ (-β - 1)
  have hQ_nn : 0 ≤ Q_max := by dsimp [Q_max]; split_ifs <;> positivity
  have hR_nn : 0 ≤ R_pow := le_max_of_le_left (Real.rpow_nonneg hm₀.le _)
  have hI2_nn : 0 ≤ I_chi2 := integral_nonneg fun x ↦ sq_nonneg (χ x)
  have hId_nn : 0 ≤ I_dchi := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hId2_nn : 0 ≤ I_dchi_sq := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hc₀_pos : 0 < c₀ := by
    have : 0 < M₀ ^ (-β - 1) := Real.rpow_pos_of_pos hM₀_pos _; positivity
  let A₁ := m₀ ^ (-β) * I_chi2 + T * Q_max * I_dchi
  let A₂ := T * (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq
  refine ⟨A₁ / c₀, A₂ / c₀, div_nonneg (by positivity) hc₀_pos.le,
    div_nonneg (by positivity) hc₀_pos.le, ?_⟩
  intro ε hε V₀ Vsol hsol hcont_V hcont_Vt hcont_Vx hbounds
  have hslice_bound : ∀ t ∈ Icc 0 T, c₀ * ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 ≤
      (-∫ x, χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t) / ε + (Q_max * I_dchi) / ε +
        (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq := fun t ht ↦
    slice_viscous_gradient_bound hK hε hk hβ hm₀ hχ_cd hχ_supp hχ_one hsol hcont_Vt hbounds ht
  have hgrad_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖gradient (fun y ↦ Vsol y p.1) p.2‖ ^ 2) (Icc 0 T ×ˢ K) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖gradient (fun y ↦ Vsol y p.1) p.2‖ ^ 2) = fun p ↦
        ‖(toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (fun y ↦ Vsol y p.1) p.2)‖ ^ 2 := rfl
    rw [heq]
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      (hcont_Vx.mono (prod_mono le_rfl (subset_univ _)))).norm.pow 2
  have hgrad_int : IntervalIntegrable
      (fun t ↦ c₀ * ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2) volume 0 T :=
    ((continuousOn_setIntegral_of_compact hK hgrad_cont).const_mul c₀).intervalIntegrable_of_Icc
      hT.le
  let g_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ χ2 x * deriv (fun s ↦ powerEntropy β (Vsol x s)) t
  have hg_t_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g_t p.1 p.2) (Icc 0 T ×ˢ univ) := by
    have heq : Set.EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g_t p.1 p.2)
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          χ2 p.2 * (-β * Vsol p.2 p.1 ^ (-β - 1) * deriv (fun s ↦ Vsol p.2 s) p.1))
        (Icc 0 T ×ˢ univ) := fun p hp ↦ by
      have hd : HasDerivAt (fun s ↦ powerEntropy β (Vsol p.2 s))
          (-β * Vsol p.2 p.1 ^ (-β - 1) * deriv (fun s ↦ Vsol p.2 s) p.1) p.1 :=
        (hasDerivAt_powerEntropy β (hsol.2.2.2.2.1 p.2 p.1 hp.1)).comp p.1
          (hsol.2.2.2.1 p.2 p.1 hp.1).hasDerivAt
      dsimp only [g_t]; rw [hd.deriv]
    refine ContinuousOn.congr ?_ heq
    have hVpow : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1 ^ (-β - 1))
        (Icc 0 T ×ˢ univ) :=
      hcont_V.rpow_const fun p hp ↦ Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne'
    exact ((hχ2_cd.continuous.comp continuous_snd).continuousOn).mul
      ((continuousOn_const.mul hVpow).mul hcont_Vt)
  have hg_t_supp : ∀ t ∈ Icc 0 T, ∀ x ∉ S, g_t t x = 0 := fun t _ x hx ↦ by
    simp [g_t, hχ2_zero x hx]
  have h_int1 : IntervalIntegrable (fun t ↦ (-∫ x, g_t t x) / ε) volume 0 T :=
    ((continuousOn_integral_of_compactSupport hS_comp hg_t_cont
      hg_t_supp).neg.div_const ε).intervalIntegrable_of_Icc hT.le
  have hrhs_int : IntervalIntegrable (fun t ↦ (-∫ x, g_t t x) / ε + (Q_max * I_dchi) / ε +
      (2 * β * k ^ 2 / (1 + k * β)) * R_pow * I_dchi_sq) volume 0 T :=
    (h_int1.add intervalIntegrable_const).add intervalIntegrable_const
  have hint_mono := intervalIntegral.integral_mono_on hT.le hgrad_int hrhs_int hslice_bound
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h_int1.add intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_add h_int1 intervalIntegrable_const] at hint_mono
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← div_eq_mul_inv] at hint_mono
  have hswap := integral_intervalIntegral_swap_of_compactSupport hT.le hS_comp hg_t_cont hg_t_supp
  have hftc : ∀ x, ∫ t in (0 : ℝ)..T, g_t t x =
      χ2 x * (powerEntropy β (Vsol x T) - powerEntropy β (Vsol x 0)) := fun x ↦ by
    have hcont_x : ContinuousOn (fun s ↦ χ2 x * powerEntropy β (Vsol x s)) (Icc 0 T) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (hsol.2.2.1 x) fun s hs ↦ Or.inl (hsol.2.2.2.2.1 x s hs).ne')
    have hderiv_x : ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun u ↦ χ2 x * powerEntropy β (Vsol x u)) (g_t s x) s := fun s hs ↦ by
      have hsI := Ioo_subset_Icc_self hs
      have hd : HasDerivAt (fun u ↦ powerEntropy β (Vsol x u))
          (-β * Vsol x s ^ (-β - 1) * deriv (fun u ↦ Vsol x u) s) s :=
        (hasDerivAt_powerEntropy β (hsol.2.2.2.2.1 x s hsI)).comp s
          (hsol.2.2.2.1 x s hsI).hasDerivAt
      simpa only [g_t, ← hd.deriv] using hd.const_mul (χ2 x)
    have hg_x : IntervalIntegrable (fun s ↦ g_t s x) volume 0 T :=
      (hg_t_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩).intervalIntegrable_of_Icc hT.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont_x hderiv_x hg_x]; ring
  have hT_bound : -∫ t in (0 : ℝ)..T, ∫ x, g_t t x ≤ m₀ ^ (-β) * I_chi2 := by
    rw [hswap]; simp_rw [hftc]
    have hint1 : Integrable (fun x ↦ χ2 x * (powerEntropy β (Vsol x T) -
        powerEntropy β (Vsol x 0))) :=
      (hχ2_cd.continuous.mul (((hsol.2.1 T (right_mem_Icc.mpr hT.le)).continuous.rpow_const
        fun x ↦ Or.inl (hsol.2.2.2.2.1 x T (right_mem_Icc.mpr hT.le)).ne').sub
          ((hsol.2.1 0 (left_mem_Icc.mpr hT.le)).continuous.rpow_const
            fun x ↦ Or.inl (hsol.2.2.2.2.1 x 0
              (left_mem_Icc.mpr hT.le)).ne'))).integrable_of_hasCompactSupport hχ2_supp.mul_right
    have hint2 : Integrable (fun x ↦ m₀ ^ (-β) * χ2 x) :=
      (hχ2_cd.continuous.integrable_of_hasCompactSupport hχ2_supp).const_mul _
    rw [← integral_neg]
    calc ∫ x, -(χ2 x * (powerEntropy β (Vsol x T) - powerEntropy β (Vsol x 0)))
        ≤ ∫ x, m₀ ^ (-β) * χ2 x := integral_mono hint1.neg hint2 fun x ↦ by
          have h0 : m₀ ≤ Vsol x 0 := (hbounds x 0 (left_mem_Icc.mpr hT.le)).1
          have hle : Vsol x 0 ^ (-β) ≤ m₀ ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos hm₀ h0 (by linarith)
          have hnn : 0 ≤ Vsol x T ^ (-β) :=
            Real.rpow_nonneg (hsol.2.2.2.2.1 x T (right_mem_Icc.mpr hT.le)).le _
          simp only [powerEntropy_apply]; nlinarith [sq_nonneg (χ x)]
      _ = m₀ ^ (-β) * I_chi2 := integral_const_mul _ _
  have hdiv_T := div_le_div_of_nonneg_right hT_bound hε.le
  have hfinal : c₀ * ∫ t in (0 : ℝ)..T, ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 ≤
      A₁ / ε + A₂ := by
    have hA1 : A₁ / ε = (m₀ ^ (-β) * I_chi2) / ε + (T * Q_max * I_dchi) / ε := by
      dsimp only [A₁]; ring
    have hT2 : T * ((Q_max * I_dchi) / ε) = (T * Q_max * I_dchi) / ε := by ring
    have hA2 : T * 2 * β * k ^ 2 / (1 + k * β) * R_pow * I_dchi_sq = A₂ := by
      dsimp only [A₂]; ring
    linarith [hdiv_T, hA1, hT2, hA2]
  have hstep1 : ε * (c₀ * ∫ t in (0 : ℝ)..T, ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2) ≤
      A₁ + A₂ * ε :=
    (mul_le_mul_of_nonneg_left hfinal hε.le).trans_eq (by field_simp [hε.ne'])
  have hstep2 := div_le_div_of_nonneg_right hstep1 hc₀_pos.le
  have hlhs_eq : (ε * (c₀ * ∫ t in (0 : ℝ)..T, ∫ x in K,
      ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2)) / c₀ =
      ε * ∫ t in (0 : ℝ)..T, ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 := by
    field_simp [hc₀_pos.ne']
  rwa [hlhs_eq, add_div, mul_div_right_comm] at hstep2

/-- Uniform local viscous gradient bound `(4.23)` for `0 < ε ≤ 1`. -/
theorem local_viscous_gradient_estimate_uniform {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {k β T m₀ M₀ : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 1 → ∀ (V₀ : EuclideanSpace ℝ (Fin d) → ℝ)
        (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
        IsScalarVelocitySol ε k T V₀ Vsol →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1) (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun y ↦ Vsol y p.1) p.2) (Icc 0 T ×ˢ univ) →
        (∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀) →
        ε * ∫ t in (0 : ℝ)..T, ∫ x in K, ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 ≤ C_K := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := local_viscous_gradient_estimate hK hk hβ hT hm₀ hm₀M₀
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {ε} hε V₀ Vsol hsol hV hVt hVx hIcc ↦ ?_⟩
  have h1 := hbd hε.1 V₀ Vsol hsol hV hVt hVx hIcc
  nlinarith [hε.2]

end PowerEntropy

end Papers.arxiv_2609_13989
