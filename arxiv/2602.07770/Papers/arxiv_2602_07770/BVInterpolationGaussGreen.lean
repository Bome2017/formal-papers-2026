module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2602_07770.Defs
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Canonical BV Gradient Norm and Chart Gauss–Green Trace Bound

Foundational `BV(Ω; ℝ^d)` gradient norm and bounded Lipschitz domain Gauss–Green boundary trace
estimates used to prove Proposition 4.1 (`prop:interpolation`, `(4.2)`) of
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770`, v2) in Lean
with standard Lean axioms:

* `IsGradBVOn`, `isGradBVOn_def`, `isGradBVOn_iff`: componentwise `MemBV` membership of `∇ v`.
* `bvVecNorm`, `bvVecNorm_def`, `bvVecNorm_nonneg`, `bvVecNorm_eq_sum_norm_bv`,
  `bvVecNorm_congr_ae`, `bvVecNorm_neg`, `bvVecNorm_add_le`, `bvVecNorm_sub_le`: canonical vector
  `BV` norm `‖·‖_{L¹} + |D·|`.
* `lp_norm_one_eq_integral_norm`, `integrable_norm_l1_eq`, `closure_subset_preimage_inv_smul`:
  shared `L¹`-integral identities and convex inward-dilation inclusion.
* `GaussGreenBound`, `gaussGreenBound_def`, `gaussGreenBound_iff`, `gaussGreen_testFunction_bound`:
  Gauss–Green boundary pairing bound for bounded `W^{1,2}(Ω')` functions on bounded Lipschitz
  domains `Ω' ⊆ WithLp 2 (ℝ × E)`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_07770

/-! ### Componentwise `BV` gradient predicate and canonical vector `BV` norm -/

section BVNorm

/-- Componentwise `BV` membership for the gradient of `v` on an admissible domain `Ω`: each
coordinate `(∇ v ·).ofLp j` belongs to `TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩`. -/
def IsGradBVOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)

/-- Definitional unfolding of `IsGradBVOn`. -/
theorem isGradBVOn_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGradBVOn hΩ v ↔
      ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j) :=
  Iff.rfl

@[simp, grind =]
theorem isGradBVOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsGradBVOn hΩ v ↔
      ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j) :=
  Iff.rfl

/-- Canonical componentwise `BV(Ω; ℝ^d)` norm of a vector field `σ : ℝ^d → ℝ^d`, defined as the
sum over coordinates `j : Fin d` of `‖σ_j‖_{L¹(Ω)} + |D σ_j|(Ω)`. -/
def bvVecNorm {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ((∫ x in Ω, |(σ x).ofLp j|) +
    (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ x).ofLp j)).toReal)

/-- Definitional unfolding of `bvVecNorm`. -/
theorem bvVecNorm_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    bvVecNorm hΩ σ = ∑ j : Fin d, ((∫ x in Ω, |(σ x).ofLp j|) +
      (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ x).ofLp j)).toReal) :=
  rfl

/-- `bvVecNorm` is always nonnegative. -/
theorem bvVecNorm_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : 0 ≤ bvVecNorm hΩ σ :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    ENNReal.toReal_nonneg

/-- The `Lp E 1 μ` norm equals the integral `∫ x, ‖f x‖ ∂μ`. -/
theorem lp_norm_one_eq_integral_norm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 1 μ) : ‖f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- For an integrable real-valued function `f`, `∫ z, |f z| ∂μ = (eLpNorm f 1 μ).toReal`. -/
theorem integrable_norm_l1_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) : ∫ z, |f z| ∂μ = (eLpNorm f 1 μ).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp [Real.norm_eq_abs]

/-- When each coordinate of `σ` belongs to `TauCeti.MemBV`, `bvVecNorm hΩ σ` equals the sum of
the canonical `TauCeti.BV` norms of its coordinate functions. -/
theorem bvVecNorm_eq_sum_norm_bv {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hσ : ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ x).ofLp j)) :
    bvVecNorm hΩ σ = ∑ j : Fin d, ‖TauCeti.BV.ofFunction (fun x ↦ (σ x).ofLp j) (hσ j)‖ := by
  rw [bvVecNorm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.BV.norm_def, TauCeti.BV.totalVariationOn_ofFunction, TauCeti.BV.toL1_ofFunction,
    lp_norm_one_eq_integral_norm]
  congr 1
  exact integral_congr_ae <| (hσ j).integrableOn.integrable.coeFn_toL1.mono fun x hx ↦ by
    dsimp only; rw [hx, Real.norm_eq_abs]

/-- `bvVecNorm` depends only on the `volume.restrict Ω`-almost-everywhere equivalence class of
the vector field. -/
theorem bvVecNorm_congr_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : σ₁ =ᵐ[volume.restrict Ω] σ₂) : bvVecNorm hΩ σ₁ = bvVecNorm hΩ σ₂ := by
  rw [bvVecNorm_def, bvVecNorm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun x ↦ (σ₁ x).ofLp j) =ᵐ[volume.restrict Ω] fun x ↦ (σ₂ x).ofLp j :=
    hσ.mono fun _ hx ↦ by dsimp only; rw [hx]
  have habs : (fun x ↦ |(σ₁ x).ofLp j|) =ᵐ[volume.restrict Ω] fun x ↦ |(σ₂ x).ofLp j| :=
    hj.mono fun _ hx ↦ congrArg abs hx
  rw [integral_congr_ae habs, TauCeti.totalVariationOn_congr_ae hj]

/-- `bvVecNorm` is invariant under negation. -/
@[simp]
theorem bvVecNorm_neg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    bvVecNorm hΩ (-σ) = bvVecNorm hΩ σ := by
  rw [bvVecNorm_def, bvVecNorm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have habs : (fun x ↦ |((-σ) x).ofLp j|) = fun x ↦ |(σ x).ofLp j| := by ext x; simp [abs_neg]
  have htv : (fun x ↦ ((-σ) x).ofLp j) = -fun x ↦ (σ x).ofLp j := by ext x; simp
  rw [habs, htv, TauCeti.totalVariationOn_neg]

/-- Subadditivity of `bvVecNorm` for vector fields with `MemBV` components. -/
theorem bvVecNorm_add_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ₁ : ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ₁ x).ofLp j))
    (hσ₂ : ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ₂ x).ofLp j)) :
    bvVecNorm hΩ (σ₁ + σ₂) ≤ bvVecNorm hΩ σ₁ + bvVecNorm hΩ σ₂ := by
  have hsum : ∀ j : Fin d,
      TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ ((σ₁ + σ₂) x).ofLp j) := fun j ↦
    (TauCeti.memBV_congr_ae (Eventually.of_forall fun _ ↦ by simp)).1 ((hσ₁ j).add (hσ₂ j))
  rw [bvVecNorm_eq_sum_norm_bv hΩ _ hsum, bvVecNorm_eq_sum_norm_bv hΩ _ hσ₁,
    bvVecNorm_eq_sum_norm_bv hΩ _ hσ₂, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heq : TauCeti.BV.ofFunction (fun x ↦ ((σ₁ + σ₂) x).ofLp j) (hsum j) =
      TauCeti.BV.ofFunction (fun x ↦ (σ₁ x).ofLp j) (hσ₁ j) +
        TauCeti.BV.ofFunction (fun x ↦ (σ₂ x).ofLp j) (hσ₂ j) := by
    refine TauCeti.BV.toL1_injective (Lp.ext ?_)
    rw [TauCeti.BV.toL1_add]
    filter_upwards [TauCeti.BV.coeFn_ofFunction _ (hsum j),
      Lp.coeFn_add (TauCeti.BV.ofFunction _ (hσ₁ j)).toL1
        (TauCeti.BV.ofFunction _ (hσ₂ j)).toL1,
      TauCeti.BV.coeFn_ofFunction _ (hσ₁ j), TauCeti.BV.coeFn_ofFunction _ (hσ₂ j)] with
      x hx hadd hx₁ hx₂
    change (TauCeti.BV.ofFunction _ (hsum j) : EuclideanSpace ℝ (Fin d) → ℝ) x = _ at hx
    change (TauCeti.BV.ofFunction _ (hσ₁ j) : EuclideanSpace ℝ (Fin d) → ℝ) x = _ at hx₁
    change (TauCeti.BV.ofFunction _ (hσ₂ j) : EuclideanSpace ℝ (Fin d) → ℝ) x = _ at hx₂
    change (TauCeti.BV.ofFunction _ (hsum j) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ((TauCeti.BV.ofFunction _ (hσ₁ j)).toL1 + (TauCeti.BV.ofFunction _ (hσ₂ j)).toL1) x
    rw [hx, hadd, Pi.add_apply]
    change _ = (TauCeti.BV.ofFunction _ (hσ₁ j) : EuclideanSpace ℝ (Fin d) → ℝ) x +
      (TauCeti.BV.ofFunction _ (hσ₂ j) : EuclideanSpace ℝ (Fin d) → ℝ) x
    rw [hx₁, hx₂]; rfl
  exact heq ▸ norm_add_le _ _

/-- Triangle inequality for the difference under `bvVecNorm` when components are `MemBV`. -/
theorem bvVecNorm_sub_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ₁ : ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ₁ x).ofLp j))
    (hσ₂ : ∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (σ₂ x).ofLp j)) :
    bvVecNorm hΩ (σ₁ - σ₂) ≤ bvVecNorm hΩ σ₁ + bvVecNorm hΩ σ₂ := by
  have hneg : ∀ j : Fin d,
      TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ ((-σ₂) x).ofLp j) := fun j ↦
    (TauCeti.memBV_congr_ae (Eventually.of_forall fun _ ↦ by simp)).1 (hσ₂ j).neg
  simpa only [sub_eq_add_neg, bvVecNorm_neg] using bvVecNorm_add_le hΩ hσ₁ hneg

/-- For an open convex set `U` containing `0` and any dilation factor `1 < r`, the closure
`closure U` is contained in the open dilated set `r • U = (fun z ↦ r⁻¹ • z) ⁻¹' U`. -/
theorem closure_subset_preimage_inv_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set X} (hUo : IsOpen U) (hUc : Convex ℝ U) (h0 : (0 : X) ∈ U)
    {r : ℝ} (hr : 1 < r) : closure U ⊆ (fun z : X ↦ r⁻¹ • z) ⁻¹' U := by
  intro y hy
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hUo 0 h0
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_sub : 0 < r - 1 := sub_pos.2 hr
  obtain ⟨x, hxU, hxy⟩ := Metric.mem_closure_iff.1 hy ((r - 1) * ρ₀) (mul_pos hr_sub hρ₀)
  let z : X := (r - 1)⁻¹ • (y - x)
  have hz_mem : z ∈ U := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_sub.le)]
    exact (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hxy) (inv_pos.2 hr_sub)).trans_eq
      (inv_mul_cancel_left₀ hr_sub.ne' ρ₀)
  have hcomb : r⁻¹ • y = (1 - r⁻¹) • z + r⁻¹ • x := by
    have hcoef : (1 - r⁻¹) * (r - 1)⁻¹ = r⁻¹ := by field_simp [hr_pos.ne', hr_sub.ne']
    simp only [z, smul_smul, hcoef, smul_sub]; abel
  change r⁻¹ • y ∈ U; rw [hcomb]
  exact hUc hz_mem hxU (sub_nonneg.2 (inv_le_one_of_one_le₀ hr.le)) (inv_nonneg.2 hr_pos.le)
    (by ring)

end BVNorm

/-! ### Epigraph and Lipschitz-chart Gauss–Green trace bounds -/

section GaussGreenTraceBound

private lemma integral_indicator_inter_of_tsupport {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A B C : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) {g : X → ℝ} (hg : ∀ x ∉ C, g x = 0) (hAC : A ∩ C = B ∩ C) :
    ∫ x in A, g x ∂μ = ∫ x in B, g x ∂μ := by
  have heq (S : Set X) (hS : MeasurableSet S) : ∫ x in S, g x ∂μ = ∫ x in S ∩ C, g x ∂μ := by
    rw [← integral_indicator hS, ← integral_indicator (hS.inter hC)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyC : y ∈ C
    · by_cases hyS : y ∈ S <;> simp [Set.indicator, hyS, hyC]
    · simp only [Set.indicator, hg y hyC, ite_self]
  rw [heq A hA, heq B hB, hAC]

private lemma setIntegral_normalEpigraph_smooth_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {γ : E → ℝ} (hγ : ContDiff ℝ ∞ γ) {w : WithLp 2 (ℝ × E) → ℝ}
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (v : WithLp 2 (ℝ × E)) :
    ∫ x in (normalEpigraph ⟨γ, hγ.continuous⟩ : Set (WithLp 2 (ℝ × E))), fderiv ℝ w x v =
      ∫ y : E, (fderiv ℝ γ y v.snd - v.fst) * w (WithLp.toLp 2 (γ y, y)) := by
  let X := WithLp 2 (ℝ × E)
  let Φ : X ≃ₜ X := (graphFlattening γ hγ.continuous).symm
  have hΦ_eq : ⇑Φ = ⇑(graphFlattening (-γ) hγ.continuous.neg) :=
    congrArg DFunLike.coe (graphFlattening_symm γ hγ.continuous)
  have hΦ_pre : Φ ⁻¹' (normalEpigraph ⟨γ, hγ.continuous⟩ : Set X) =
      (normalHalfSpace (E := E) 0 : Set X) := Set.ext fun z ↦ by
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, hΦ_eq, TauCeti.mem_normalEpigraph,
      TauCeti.mem_normalHalfSpace, TauCeti.graphFlattening_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Pi.neg_apply, sub_neg_eq_add]
    exact lt_add_iff_pos_left _
  have hΦ_cd : ContDiff ℝ 1 Φ := (contDiff_graphFlattening_symm hγ).of_le (by simp)
  have hΦ_cpt : HasCompactSupport (w ∘ Φ) := hwc.comp_homeomorph Φ
  let sndL : X →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
  let v₀ : X := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let v₁ : X := WithLp.toLp 2 ((0 : ℝ), v.snd)
  let c₁ : X → ℝ := fun z ↦ v.fst - fderiv ℝ γ (sndL z) v.snd
  let g₂ : X → ℝ := w ∘ Φ
  let g₁ : X → ℝ := fun z ↦ c₁ z * g₂ z
  have hfγ : ContDiff ℝ ∞ (fderiv ℝ γ) := hγ.fderiv_right (m := ∞) (by simp)
  have hc₁_cd : ContDiff ℝ 1 c₁ :=
    contDiff_const.sub (((hfγ.comp sndL.contDiff).of_le (by simp)).clm_apply contDiff_const)
  have hg₂_cd : ContDiff ℝ 1 g₂ := hw.comp hΦ_cd
  have hg₁_cd : ContDiff ℝ 1 g₁ := hc₁_cd.mul hg₂_cd
  have hg₁_cpt : HasCompactSupport g₁ :=
    HasCompactSupport.of_support_subset_isCompact hΦ_cpt.isCompact fun z hz ↦ by
      by_contra hnz; exact hz (mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hnz))
  have hc₁_deriv (z : X) : fderiv ℝ c₁ z v₀ = 0 := by
    have hfE : DifferentiableAt ℝ (fun y : E ↦ v.fst - fderiv ℝ γ y v.snd) (sndL z) :=
      (contDiff_const.sub ((hfγ.clm_apply contDiff_const).of_le (by simp))).differentiable
        one_ne_zero _
    rw [show c₁ = (fun y : E ↦ v.fst - fderiv ℝ γ y v.snd) ∘ sndL from rfl,
      (hfE.hasFDerivAt.comp z sndL.hasFDerivAt).fderiv]
    change (fderiv ℝ (fun y : E ↦ v.fst - fderiv ℝ γ y v.snd) (sndL z)) (sndL v₀) = 0
    rw [show sndL v₀ = 0 from rfl, map_zero]
  have hpt (z : X) : fderiv ℝ w (Φ z) v = fderiv ℝ g₁ z v₀ + fderiv ℝ g₂ z v₁ := by
    have hΦd : HasFDerivAt Φ (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap z := by
      rw [hΦ_eq]; exact hasFDerivAt_graphFlattening hγ.continuous.neg
        (hγ.differentiable (by simp) z.snd).hasFDerivAt.neg
    have hwΦ := (hw.differentiable one_ne_zero (Φ z)).hasFDerivAt.comp z hΦd
    have hg₁_fd : fderiv ℝ g₁ z v₀ = c₁ z * fderiv ℝ g₂ z v₀ := by
      have hmul := (hc₁_cd.differentiable one_ne_zero z).hasFDerivAt.mul
        (hg₂_cd.differentiable one_ne_zero z).hasFDerivAt
      rw [show g₁ = c₁ * g₂ from rfl, hmul.fderiv]; simp [hc₁_deriv z]
    have hgv₀ : (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap v₀ = v₀ := by
      apply WithLp.ofLp_injective 2; ext1 <;> simp [v₀]
    have hgv₁ : (graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap v₁ =
        WithLp.toLp 2 (fderiv ℝ γ z.snd v.snd, v.snd) := by
      apply WithLp.ofLp_injective 2; ext1 <;> simp [v₁]
    rw [hg₁_fd, hwΦ.fderiv, ContinuousLinearMap.comp_apply, hgv₀, ContinuousLinearMap.comp_apply,
      hgv₁]
    have hv_split : v = c₁ z • v₀ + WithLp.toLp 2 (fderiv ℝ γ z.snd v.snd, v.snd) := by
      apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      have hsnd_z : sndL z = z.snd := rfl; ext <;> simp [c₁, hsnd_z, v₀]
    conv_lhs => rw [hv_split]; rw [map_add, map_smul, smul_eq_mul]
  have hint_dir {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (u : X) :
      IntegrableOn (fun z ↦ fderiv ℝ f z u) (normalHalfSpace (E := E) 0 : Set X) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        (hfc.fderiv_apply (𝕜 := ℝ) u)).integrableOn
  rw [← (measurePreserving_graphFlattening_symm γ hγ.continuous).setIntegral_preimage_emb
      Φ.toMeasurableEquiv.measurableEmbedding, hΦ_pre,
    setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet fun z _ ↦ hpt z,
    integral_add (hint_dir hg₁_cd hg₁_cpt v₀) (hint_dir hg₂_cd hΦ_cpt v₁),
    setIntegral_normalHalfSpace_fderiv_apply hg₁_cd hg₁_cpt 0 v₀,
    setIntegral_normalHalfSpace_fderiv_apply hg₂_cd hΦ_cpt 0 v₁]
  simp only [v₁, WithLp.toLp_fst, zero_mul, neg_zero, add_zero, v₀, one_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hΦ0 : Φ (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (γ y, y) := by rw [hΦ_eq]; simp
  have hsnd0 : sndL (WithLp.toLp 2 (0, y)) = y := rfl
  simp only [g₁, g₂, Function.comp_apply, c₁, hsnd0, hΦ0]; ring

private lemma volume_graph_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ : E → ℝ) (hφ : Continuous φ) :
    (volume : Measure (WithLp 2 (ℝ × E))) {x | x.fst = φ x.snd} = 0 := by
  have hm_X : MeasurableSet {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} :=
    (isClosed_eq (WithLp.fstL 2 ℝ ℝ E).continuous
      (hφ.comp (WithLp.sndL 2 ℝ ℝ E).continuous)).measurableSet
  have hm : MeasurableSet {p : ℝ × E | p.1 = φ p.2} :=
    (isClosed_eq continuous_fst (hφ.comp continuous_snd)).measurableSet
  have hpre : (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) ⁻¹' {x | x.fst = φ x.snd} =
      {p : ℝ × E | p.1 = φ p.2} := by ext p; simp
  rw [← (WithLp.volume_preserving_toLp ℝ E).measure_preimage hm_X.nullMeasurableSet, hpre,
    Measure.volume_eq_prod, Measure.prod_apply_symm hm]; simp

private lemma abs_integral_normalEpigraph_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ) {w : WithLp 2 (ℝ × E) → ℝ}
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (v : WithLp 2 (ℝ × E)) :
    |∫ x in (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))), fderiv ℝ w x v| ≤
      (1 + (L : ℝ)) * ‖v‖ * ∫ y : E, |w (WithLp.toLp 2 (φ y, y))| := by
  let X := WithLp 2 (ℝ × E)
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let γ : ℕ → E → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hγ_cd (k : ℕ) : ContDiff ℝ ∞ (γ k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hφ.continuous.locallyIntegrable
  have hγ_lim (y : E) : Tendsto (fun k ↦ γ k y) atTop (𝓝 (φ y)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (ContDiffBump.tendsto_rOut_shrinking
      zero_lt_one) hφ.continuous y
  obtain ⟨Rw, hRw⟩ := hwc.isCompact.isBounded.subset_closedBall (0 : X)
  obtain ⟨Mw, hMw⟩ := hwc.exists_bound_of_continuous hw.continuous
  have hvanish (f : E → ℝ) (y : E) (hy : y ∉ closedBall (0 : E) Rw) :
      w (WithLp.toLp 2 (f y, y)) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hcb : ‖WithLp.toLp 2 (f y, y)‖ ≤ Rw := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRw hm
    have hyn : Rw < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact absurd ((WithLp.norm_snd_le (x := WithLp.toLp 2 (f y, y))).trans hcb)
      (by simpa using hyn.not_ge)
  have hbd_E (f : E → ℝ) (hf : Continuous f) :
      Integrable (fun y : E ↦ |w (WithLp.toLp 2 (f y, y))|) volume ∧ ∀ y : E,
        |w (WithLp.toLp 2 (f y, y))| ≤ (closedBall (0 : E) Rw).indicator (fun _ ↦ Mw) y := by
    have hc : Continuous fun y : E ↦ |w (WithLp.toLp 2 (f y, y))| :=
      (hw.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (hf.prodMk continuous_id))).abs
    have hsup : HasCompactSupport fun y : E ↦ |w (WithLp.toLp 2 (f y, y))| :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) Rw)
        fun y hy ↦ by by_contra hny; exact hy (by simp [hvanish f y hny])
    refine ⟨hc.integrable_of_hasCompactSupport hsup, fun y ↦ ?_⟩
    by_cases hy : y ∈ closedBall (0 : E) Rw
    · rw [indicator_of_mem hy]; simpa [Real.norm_eq_abs] using hMw (WithLp.toLp 2 (f y, y))
    · rw [indicator_of_notMem hy, hvanish f y hy, abs_zero]
  have hstep (k : ℕ) :
      |∫ x in (normalEpigraph ⟨γ k, (hγ_cd k).continuous⟩ : Set X), fderiv ℝ w x v| ≤
        (1 + (L : ℝ)) * ‖v‖ * ∫ y : E, |w (WithLp.toLp 2 (γ k y, y))| := by
    rw [setIntegral_normalEpigraph_smooth_fderiv (hγ_cd k) hw hwc v]
    have hcoeff (y : E) : |fderiv ℝ (γ k) y v.snd - v.fst| ≤ (1 + (L : ℝ)) * ‖v‖ := by
      have h1 : |v.fst| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ v
      have h2 := hφ.norm_fderiv_normed_convolution_apply_le (μ := volume) (ρ k) y v.snd
      calc |fderiv ℝ (γ k) y v.snd - v.fst| ≤ ‖fderiv ℝ (γ k) y v.snd‖ + |v.fst| :=
            (abs_sub _ _).trans_eq (by simp [Real.norm_eq_abs])
        _ ≤ (L : ℝ) * ‖v‖ + ‖v‖ := add_le_add
            (h2.trans (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := v)) L.2)) h1
        _ = (1 + (L : ℝ)) * ‖v‖ := by ring
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) ((hbd_E (γ k) (hγ_cd k).continuous).1.const_mul _)
      (ae_of_all _ fun y ↦ ?_))
    dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoeff y) (abs_nonneg _)
  have hlhs_lim : Tendsto (fun k ↦
      |∫ x in (normalEpigraph ⟨γ k, (hγ_cd k).continuous⟩ : Set X), fderiv ℝ w x v|) atTop
      (𝓝 |∫ x in (normalEpigraph ⟨φ, hφ.continuous⟩ : Set X), fderiv ℝ w x v|) := by
    have hcd_w : Continuous fun x : X ↦ fderiv ℝ w x v :=
      (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint_w : Integrable (fun x : X ↦ ‖fderiv ℝ w x v‖) volume :=
      hcd_w.norm.integrable_of_hasCompactSupport (hwc.fderiv_apply (𝕜 := ℝ) v).norm
    have heq_ind (f : E → ℝ) (hf : Continuous f) :
        ∫ x in (normalEpigraph ⟨f, hf⟩ : Set X), fderiv ℝ w x v =
          ∫ x : X, (normalEpigraph ⟨f, hf⟩ : Set X).indicator (fun x ↦ fderiv ℝ w x v) x :=
      (integral_indicator (normalEpigraph ⟨f, hf⟩).isOpen.measurableSet).symm
    simp_rw [heq_ind _ (hγ_cd _).continuous, heq_ind _ hφ.continuous]
    refine (tendsto_integral_of_dominated_convergence (fun x : X ↦ ‖fderiv ℝ w x v‖)
      (fun k ↦ hcd_w.aestronglyMeasurable.indicator
        (normalEpigraph ⟨γ k, (hγ_cd k).continuous⟩).isOpen.measurableSet)
      hint_w (fun k ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) ?_).abs
    filter_upwards [show ∀ᵐ x : X ∂volume, x.fst ≠ φ x.snd by
      simp only [ae_iff, not_not]; exact volume_graph_eq_zero φ hφ.continuous] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [indicator_of_notMem (by
        rw [SetLike.mem_coe, TauCeti.mem_normalEpigraph]; exact hlt.not_gt)]
      exact tendsto_const_nhds.congr' (((hγ_lim x.snd).eventually (Ioi_mem_nhds hlt)).mono
        fun k hk ↦ by dsimp only; rw [indicator_of_notMem (by
          rw [SetLike.mem_coe, TauCeti.mem_normalEpigraph]; exact hk.not_gt)])
    · rw [indicator_of_mem (by rw [SetLike.mem_coe, TauCeti.mem_normalEpigraph]; exact hgt)]
      exact tendsto_const_nhds.congr' (((hγ_lim x.snd).eventually (Iio_mem_nhds hgt)).mono
        fun k hk ↦ by dsimp only; rw [indicator_of_mem (by
          rw [SetLike.mem_coe, TauCeti.mem_normalEpigraph]; exact hk)])
  have hrhs_lim : Tendsto (fun k ↦
      (1 + (L : ℝ)) * ‖v‖ * ∫ y : E, |w (WithLp.toLp 2 (γ k y, y))|) atTop
      (𝓝 ((1 + (L : ℝ)) * ‖v‖ * ∫ y : E, |w (WithLp.toLp 2 (φ y, y))|)) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      ((closedBall (0 : E) Rw).indicator (fun _ ↦ Mw))
      (fun k ↦ (hbd_E (γ k) (hγ_cd k).continuous).1.aestronglyMeasurable)
      ((integrableOn_const (hs :=
        (isCompact_closedBall (0 : E) Rw).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (fun k ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact (hbd_E (γ k) (hγ_cd k).continuous).2 y)
      (ae_of_all _ fun y ↦ (hw.continuous.abs.tendsto _).comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
          ((hγ_lim y).prodMk_nhds (tendsto_const_nhds (x := y))))))
  exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hstep

private lemma gaussGreen_chart_smooth_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L_dom : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L_dom e φ a b)
    {χfun : WithLp 2 (ℝ × E) → ℝ} (hχ_cd : ContDiff ℝ ∞ χfun)
    (hχ_cpt : HasCompactSupport χfun) (hχ_sub : tsupport χfun ⊆ e ⁻¹' normalCylinder a b)
    {ej' : WithLp 2 (ℝ × E)} (hej' : ‖ej'‖ = 1)
    (f : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), fderiv ℝ (fun z ↦ χfun z * f z) z ej'| ≤
      (1 + (L_dom : ℝ)) * ∫ y : E, |χfun (e.symm (normalGraphEmbedding φ y)) *
        (f : WithLp 2 (ℝ × E) → ℝ) (e.symm (normalGraphEmbedding φ y))| := by
  let X := WithLp 2 (ℝ × E)
  let w : X → ℝ := fun y ↦ χfun (e.symm y) * (f : X → ℝ) (e.symm y)
  have he_lin : (e.symm : X → X) = fun z ↦ e.symm.linearIsometryEquiv z + e.symm 0 :=
    funext fun z ↦ by simpa [vadd_eq_add] using e.symm.map_vadd 0 z
  have hw_cd : ContDiff ℝ 1 w := by
    have he_cd : ContDiff ℝ 1 (e.symm : X → X) := by
      rw [he_lin]; exact e.symm.linearIsometryEquiv.toContinuousLinearMap.contDiff.add
        contDiff_const
    exact ((hχ_cd.mul f.contDiff).of_le (by simp)).comp he_cd
  have hw_cpt : HasCompactSupport w := (hχ_cpt.mul_right).comp_homeomorph e.symm.toHomeomorph
  have hw_sub : tsupport w ⊆ normalCylinder a b := by
    have hsup : Function.support w ⊆ e.symm ⁻¹' tsupport (fun z ↦ χfun z * f z) :=
      fun y hy ↦ subset_closure (by simpa [w] using hy)
    exact (closure_minimal hsup ((isClosed_tsupport _).preimage e.symm.continuous)).trans
      fun y hy ↦ by
        simpa only [Set.mem_preimage, e.apply_symm_apply] using
          (tsupport_mul_subset_left.trans hχ_sub) hy
  let v : X := e.linearIsometryEquiv ej'
  have hv_norm : ‖v‖ = 1 := by simp [v, hej']
  have hlin_id : e.symm.linearIsometryEquiv v = ej' := by
    have hL := e.symm.map_vadd (e 0) v
    rw [(e.map_vadd (0 : X) ej').symm, e.symm_apply_apply, e.symm_apply_apply] at hL
    simpa [vadd_eq_add] using hL.symm
  have hpre_Ω : e.symm ⁻¹' (Ω' : Set X) = e '' (Ω' : Set X) := by
    ext y; exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  have hmp : MeasurePreserving e.symm volume volume := by
    rw [show (e.symm : X → X) = (· + e.symm 0) ∘ e.symm.linearIsometryEquiv from he_lin]
    exact (measurePreserving_add_right volume (e.symm 0)).comp
      e.symm.linearIsometryEquiv.measurePreserving
  have hfd_w : ∀ y : X, fderiv ℝ (fun z ↦ χfun z * f z) (e.symm y) ej' = fderiv ℝ w y v :=
    fun y ↦ by
    have hd_fn : DifferentiableAt ℝ (fun z ↦ χfun z * f z) (e.symm y) :=
      (hχ_cd.differentiable (by simp) _).mul (f.contDiff.differentiable (by simp) _)
    have he_fd : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap y := by
      rw [he_lin]; exact e.symm.linearIsometryEquiv.hasFDerivAt.add_const _
    rw [show w = (fun z ↦ χfun z * f z) ∘ e.symm from rfl,
      (hd_fn.hasFDerivAt.comp y he_fd).fderiv]
    simp [hlin_id]
  have heΩ_meas : MeasurableSet (e '' (Ω' : Set X)) :=
    (e.toHomeomorph.isOpenMap _ Ω'.isOpen).measurableSet
  have h2 : ∫ z in (Ω' : Set X), fderiv ℝ (fun z ↦ χfun z * f z) z ej' =
      ∫ y in e '' (Ω' : Set X), fderiv ℝ w y v := by
    rw [← hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding, hpre_Ω]
    exact setIntegral_congr_fun heΩ_meas fun y _ ↦ hfd_w y
  have hsupp_zero : ∀ y ∉ normalCylinder a b, fderiv ℝ w y v = 0 := fun y hy ↦ by
    rw [(notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hw_sub hm)).fderiv_eq]; simp
  have h_epi : (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set X) =
      {x : X | φ x.snd < x.fst} := Set.ext fun _ ↦ by
    rw [SetLike.mem_coe, TauCeti.mem_normalEpigraph]; rfl
  have h_int_eq : ∫ z in (Ω' : Set X), fderiv ℝ (fun z ↦ χfun z * f z) z ej' =
      ∫ y in (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set X), fderiv ℝ w y v := by
    rw [h2]
    refine integral_indicator_inter_of_tsupport heΩ_meas
      (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩).isOpen.measurableSet
      (isOpen_normalCylinder a b).measurableSet hsupp_zero ?_
    rw [h_epi, hchart.toIsLipschitzChart.image_inter_normalCylinder]
  rw [h_int_eq]
  refine (abs_integral_normalEpigraph_fderiv_le hchart.lipschitzWith hw_cd hw_cpt v).trans ?_
  rw [hv_norm, mul_one]
  refine mul_le_mul_of_nonneg_left (le_of_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
    (by positivity)
  have hgr : e.symm (WithLp.toLp 2 (φ y, y)) = e.symm (normalGraphEmbedding φ y) :=
    congrArg e.symm <| (WithLp.ext_iff 2).2 (Prod.ext (TauCeti.normalGraphEmbedding_fst φ y).symm
      (TauCeti.normalGraphEmbedding_snd φ y).symm)
  simp only [w, hgr]

private lemma testFunction_w1p_one_norm_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (Ω' : Opens X) (u : 𝓓((⊤ : Opens X), ℝ)) :
    ∃ U₁ : TauCeti.W1p volume Ω' 1,
      TauCeti.W1p.value U₁ =ᵐ[volume.restrict (Ω' : Set X)] (u : X → ℝ) ∧
      ‖U₁‖ ≤ (∫ z in (Ω' : Set X), |(u : X → ℝ) z|) +
        (∫ z in (Ω' : Set X), ‖fderiv ℝ (u : X → ℝ) z‖) := by
  let U₁ : TauCeti.W1p volume Ω' 1 :=
    TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 1 u)
  have hU₁_val : TauCeti.W1p.value U₁ =ᵐ[volume.restrict (Ω' : Set X)] (u : X → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top u
  have hU₁_grad : TauCeti.W1p.gradient U₁ =ᵐ[volume.restrict (Ω' : Set X)] ∇ (u : X → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae le_top _).trans <|
      ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        ((TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (p := 1) u) ▸
          TauCeti.gradientTestFunctionLp_apply_ae 1 u)
  have hU₁_val_norm : ‖TauCeti.W1p.value U₁‖ = ∫ z in (Ω' : Set X), |(u : X → ℝ) z| := by
    rw [lp_norm_one_eq_integral_norm]
    exact integral_congr_ae (hU₁_val.mono fun z hz ↦ by dsimp only; rw [hz, Real.norm_eq_abs])
  have hU₁_grad_norm :
      ‖TauCeti.W1p.gradient U₁‖ = ∫ z in (Ω' : Set X), ‖fderiv ℝ (u : X → ℝ) z‖ := by
    rw [lp_norm_one_eq_integral_norm]
    exact integral_congr_ae
      (hU₁_grad.mono fun z hz ↦ by dsimp only; rw [hz, TauCeti.norm_gradient_eq_norm_fderiv])
  exact ⟨U₁, hU₁_val, (TauCeti.W1p.norm_le_norm_value_add_norm_gradient U₁).trans_eq
    (by rw [hU₁_val_norm, hU₁_grad_norm])⟩

private lemma gaussGreen_chart_density_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L_dom : ℝ≥0}
    (hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_dom)
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L_dom e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω', |ψ x| ≤ M) (hgM : ∀ x ∈ Ω', ‖∇ ψ x‖ ≤ M)
    (hψs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (V' : TauCeti.W1p volume Ω' 2) {ej' : WithLp 2 (ℝ × E)} (hej' : ‖ej'‖ = 1)
    (u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
      (TauCeti.W1p.value V' z * fderiv ℝ (fun z ↦ ψ z * (u : WithLp 2 (ℝ × E) → ℝ) z) z ej' +
        ψ z * (u : WithLp 2 (ℝ × E) → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)| ≤
      (1 + (L_dom : ℝ)) * ∫ y : E, |(u : WithLp 2 (ℝ × E) →
        ℝ) (e.symm (normalGraphEmbedding φ y))| *
        |TauCeti.W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top
          hchart ψ hψ hM hψM hgM hψs V' y| := by
  let X := WithLp 2 (ℝ × E)
  let χfun : X → ℝ := fun z ↦ ψ z * (u : X → ℝ) z
  have hχ_cd : ContDiff ℝ ∞ χfun := hψ.mul u.contDiff
  have hχ_cpt : HasCompactSupport χfun := u.hasCompactSupport.mul_left
  have hχ_sub : tsupport χfun ⊆ e ⁻¹' normalCylinder a b := tsupport_mul_subset_left.trans hψs
  let μΩ := (volume : Measure X).restrict (Ω' : Set X)
  let T₂ :=
    TauCeti.W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top hchart ψ hψ hM hψM hgM hψs
  let p : E → X := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hp_eq : p = fun y ↦ e.symm ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y)) :=
    funext fun y ↦ congrArg e.symm <| (WithLp.ext_iff 2).2
      (Prod.ext (TauCeti.normalGraphEmbedding_fst φ y) (TauCeti.normalGraphEmbedding_snd φ y))
  have hp_cont : Continuous p := hp_eq ▸ e.symm.continuous.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (hchart.lipschitzWith.continuous.prodMk continuous_id))
  obtain ⟨Ru, hRu⟩ := u.hasCompactSupport.isCompact.isBounded.subset_closedBall (e.symm 0)
  have hu_cpt_E : HasCompactSupport fun y : E ↦ |(u : X → ℝ) (p y)| :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) Ru) fun y hy ↦ by
      by_contra hny; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hny
      have hdist : Ru < dist (p y) (e.symm 0) := by
        have h1 : dist (p y) (e.symm 0) = ‖normalGraphEmbedding φ y‖ := by
          simp [p, e.symm.isometry.dist_eq, dist_zero_right]
        have h2 : ‖y‖ ≤ ‖normalGraphEmbedding φ y‖ := by
          simpa [TauCeti.normalGraphEmbedding_snd] using
            WithLp.norm_snd_le (x := normalGraphEmbedding φ y)
        linarith
      exact hy (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦
        hdist.not_ge (by simpa [Metric.mem_closedBall] using hRu hm)])
  have hu_mem_L2 : MemLp (fun y : E ↦ |(u : X → ℝ) (p y)|) 2 volume :=
    (u.continuous.comp hp_cont).abs.memLp_of_hasCompactSupport hu_cpt_E
  have hu_pair : Continuous fun g : Lp ℝ 2 (volume : Measure E) ↦
      (1 + (L_dom : ℝ)) * ∫ y : E, |(u : X → ℝ) (p y)| * |g y| := by
    let aL2 : Lp ℝ 2 (volume : Measure E) := hu_mem_L2.toLp _
    let absL2 : Lp ℝ 2 (volume : Measure E) → Lp ℝ 2 (volume : Measure E) :=
      fun g ↦ (Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖)
    have hpair_eq (g : Lp ℝ 2 (volume : Measure E)) :
        ∫ y : E, |(u : X → ℝ) (p y)| * |g y| = ⟪aL2, absL2 g⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hu_mem_L2.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_comm]
    have h_lip : LipschitzWith 1 absL2 := LipschitzWith.of_dist_le_mul fun h g ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub (absL2 h) (absL2 g), (Lp.memLp h).norm.coeFn_toLp,
        (Lp.memLp g).norm.coeFn_toLp, Lp.coeFn_sub h g] with y hs1 hh hg hs2
      rw [hs1, Pi.sub_apply, hh, hg, hs2, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_abs_sub_abs_le_abs_sub (h y) (g y)
    simp_rw [hpair_eq]
    exact continuous_const.mul ((innerSL ℝ aL2).continuous.comp h_lip.continuous)
  have hχ_fd_cont : Continuous fun x : X ↦ fderiv ℝ χfun x ej' :=
    ((hχ_cd.of_le (by simp) : ContDiff ℝ 1 χfun).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  let dχ_mem : MemLp (fun x : X ↦ fderiv ℝ χfun x ej') 2 μΩ :=
    (hχ_fd_cont.memLp_of_hasCompactSupport
      (hχ_cpt.fderiv_apply (𝕜 := ℝ) ej')).restrict (Ω' : Set X)
  let χe_mem : MemLp (fun x : X ↦ χfun x • ej') 2 μΩ :=
    ((hχ_cd.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (hχ_cpt.smul_right : HasCompactSupport (fun x ↦ χfun x • ej'))).restrict (Ω' : Set X)
  let D_clm := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μΩ 2 2 (dχ_mem.toLp _)
  let G_clm := (innerSL ℝ).lpPairing μΩ 2 2 (χe_mem.toLp _)
  have hLHS_cont : Continuous fun W : TauCeti.W1p volume Ω' 2 ↦
      |∫ z in (Ω' : Set X), (TauCeti.W1p.value W z * fderiv ℝ χfun z ej' +
        χfun z * ⟪TauCeti.W1p.gradient W z, ej'⟫_ℝ)| := by
    have hL (W : TauCeti.W1p volume Ω' 2) :
        ∫ z in (Ω' : Set X), (TauCeti.W1p.value W z * fderiv ℝ χfun z ej' +
          χfun z * ⟪TauCeti.W1p.gradient W z, ej'⟫_ℝ) =
          D_clm (TauCeti.W1p.value W) + G_clm (TauCeti.W1p.gradient W) := by
      simp only [D_clm, G_clm, ContinuousLinearMap.lpPairing_eq_integral]
      have hI1 : Integrable (fun z ↦ (ContinuousLinearMap.mul ℝ ℝ) (dχ_mem.toLp _ z)
          (TauCeti.W1p.value W z)) μΩ := memLp_one_iff_integrable.mp <|
        (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp (dχ_mem.toLp _)) (Lp.memLp _)
      have hI2 : Integrable (fun z ↦ (innerSL ℝ) (χe_mem.toLp _ z)
          (TauCeti.W1p.gradient W z)) μΩ := memLp_one_iff_integrable.mp <|
        (innerSL ℝ).memLp_of_bilin 1 (Lp.memLp (χe_mem.toLp _)) (Lp.memLp _)
      rw [← integral_add hI1 hI2]; refine integral_congr_ae ?_
      filter_upwards [dχ_mem.coeFn_toLp, χe_mem.coeFn_toLp] with z h1 h2
      rw [ContinuousLinearMap.mul_apply', h1, innerSL_apply_apply, h2, mul_comm,
        real_inner_smul_left, real_inner_comm]
    simp_rw [hL]
    exact ((D_clm.comp TauCeti.W1p.valueL + G_clm.comp TauCeti.W1p.gradientL).continuous.congr
      fun W ↦ by rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]).abs
  refine (TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top
    hΩ'_lip hΩ'_bdd).induction_on V' (isClosed_le hLHS_cont (hu_pair.comp T₂.continuous))
    fun f ↦ ?_
  let Wf := TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 f)
  have hval_f : TauCeti.W1p.value Wf =ᵐ[μΩ] (f : X → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top f
  have hgrad_f : TauCeti.W1p.gradient Wf =ᵐ[μΩ] ∇ (f : X → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae le_top _).trans <|
      ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        ((TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (p := 2) f) ▸
          TauCeti.gradientTestFunctionLp_apply_ae 2 f)
  have h1 : ∫ z in (Ω' : Set X),
        (TauCeti.W1p.value Wf z * fderiv ℝ χfun z ej' +
          χfun z * ⟪TauCeti.W1p.gradient Wf z, ej'⟫_ℝ) =
      ∫ z in (Ω' : Set X), fderiv ℝ (fun z ↦ χfun z * f z) z ej' := by
    refine integral_congr_ae ?_
    filter_upwards [hval_f, hgrad_f] with z hzv hzg
    rw [hzv, hzg]
    have hmul := (hχ_cd.differentiable (by simp) z).hasFDerivAt.mul
      (f.contDiff.differentiable (by simp) z).hasFDerivAt
    rw [show (fun z ↦ χfun z * f z) = χfun * ⇑f from rfl, hmul.fderiv]
    dsimp only [X]; simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]; ring
  have htr_f : T₂ Wf =ᵐ[volume] fun y : E ↦ ψ (p y) * (f : X → ℝ) (p y) :=
    TauCeti.W1p.lipschitzChartTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hchart
      hψ hM hψM hgM hψs f.continuous.continuousOn hval_f
  rw [h1]; refine (gaussGreen_chart_smooth_bound hchart hχ_cd hχ_cpt hχ_sub hej' f).trans ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq (integral_congr_ae ?_)) (by positivity)
  filter_upwards [htr_f] with y hy
  rw [hy]; simp only [p, χfun]
  rw [abs_mul, abs_mul, mul_assoc, mul_left_comm |ψ (p y)|]; simp only [abs_mul]; rw [← abs_mul]

private lemma gaussGreen_chart_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L_dom : ℝ≥0}
    (hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_dom)
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L_dom e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω', |ψ x| ≤ M) (hgM : ∀ x ∈ Ω', ‖∇ ψ x‖ ≤ M)
    (hψs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (V' : TauCeti.W1p volume Ω' 2) {V'fun : WithLp 2 (ℝ × E) → ℝ}
    (hV'_cont : ContinuousOn V'fun (closure (Ω' : Set (WithLp 2 (ℝ × E)))))
    (hV'_val : TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] V'fun)
    {Mv : ℝ} (hMv_nn : 0 ≤ Mv)
    (hMv : ∀ z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), |V'fun z| ≤ Mv)
    {ej' : WithLp 2 (ℝ × E)} (hej' : ‖ej'‖ = 1)
    (u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
      (V'fun z * fderiv ℝ (fun z ↦ ψ z * (u : WithLp 2 (ℝ × E) → ℝ) z) z ej' +
        ψ z * (u : WithLp 2 (ℝ × E) → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)| ≤
      2 * M * (1 + (L_dom : ℝ)) ^ 2 * Mv * ((∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
        |(u : WithLp 2 (ℝ × E) → ℝ) z|) +
          (∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), ‖fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z‖)) := by
  let X := WithLp 2 (ℝ × E)
  let χfun : X → ℝ := fun z ↦ ψ z * (u : X → ℝ) z
  let T₂ := TauCeti.W1p.lipschitzChartTrace (p := 2)
    ENNReal.ofNat_ne_top hchart ψ hψ hM hψM hgM hψs
  let T₁ := TauCeti.W1p.lipschitzChartTrace (p := 1) ENNReal.one_ne_top hchart ψ hψ hM hψM hgM hψs
  obtain ⟨U₁, hU₁_val, hU₁_norm⟩ := testFunction_w1p_one_norm_le Ω' u
  let p : E → X := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hbound_V' := gaussGreen_chart_density_le hΩ'_lip hΩ'_bdd hchart hψ hM hψM hgM hψs V' hej' u
  have hL_eq : ∫ z in (Ω' : Set X),
        (TauCeti.W1p.value V' z * fderiv ℝ χfun z ej' +
          χfun z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) =
      ∫ z in (Ω' : Set X),
        (V'fun z * fderiv ℝ χfun z ej' + χfun z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) :=
    integral_congr_ae (hV'_val.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [← hL_eq]
  have htrV' := TauCeti.W1p.lipschitzChartTrace_apply_ae_of_continuousOn (p := 2)
    ENNReal.ofNat_ne_top hchart hψ hM hψM hgM hψs hV'_cont hV'_val
  have htrU₁ := TauCeti.W1p.lipschitzChartTrace_apply_ae_of_continuousOn ENNReal.one_ne_top hchart
    hψ hM hψM hgM hψs u.continuous.continuousOn hU₁_val
  have hbd_pt (y : E) : |ψ (p y) * V'fun (p y)| ≤ Mv * |ψ (p y)| := by
    rw [abs_mul]
    by_cases hy : p y ∈ tsupport ψ
    · have hy_fr : p y ∈ frontier (Ω' : Set X) := by
        have hmem : e (p y) ∈ e '' frontier (Ω' : Set X) ∩ normalCylinder a b := by
          rw [hchart.toIsLipschitzChart.image_frontier_inter_normalCylinder]
          exact ⟨by simp [p, TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd],
            hψs hy⟩
        exact (e.injective.mem_set_image).1 hmem.1
      rw [mul_comm Mv]
      exact mul_le_mul_of_nonneg_left (hMv (p y) (frontier_subset_closure hy_fr)) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, zero_mul, mul_zero]
  have hrhs_le : (1 + (L_dom : ℝ)) * ∫ y : E, |(u : X → ℝ) (p y)| * |T₂ V' y| ≤
      (1 + (L_dom : ℝ)) * Mv * ‖T₁ U₁‖ := by
    have hT₁_norm : ‖T₁ U₁‖ = ∫ y : E, |ψ (p y) * (u : X → ℝ) (p y)| := by
      rw [lp_norm_one_eq_integral_norm]
      exact integral_congr_ae (htrU₁.mono fun y hy ↦ by dsimp only; rw [hy, Real.norm_eq_abs])
    rw [hT₁_norm, mul_assoc]; conv_rhs => rw [← integral_const_mul]
    have hnn : ∀ᵐ y : E ∂volume, (0 : ℝ) ≤ |(u : X → ℝ) (p y)| * |T₂ V' y| :=
      Eventually.of_forall fun y ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg hnn ?_ ?_) (by positivity)
    · exact ((L1.integrable_coeFn (T₁ U₁)).norm.congr (htrU₁.mono fun y hy ↦ by
        simp only [Real.norm_eq_abs]; dsimp only [p]; rw [hy])).const_mul Mv
    · filter_upwards [htrV'] with y hy
      rw [hy]
      calc |(u : X → ℝ) (p y)| * |ψ (p y) * V'fun (p y)|
          ≤ |(u : X → ℝ) (p y)| * (Mv * |ψ (p y)|) :=
            mul_le_mul_of_nonneg_left (hbd_pt y) (abs_nonneg _)
        _ = Mv * |ψ (p y) * (u : X → ℝ) (p y)| := by rw [abs_mul]; ring
  have hT₁_bound : ‖T₁ U₁‖ ≤ 2 * M * (1 + (L_dom : ℝ)) * ((∫ z in (Ω' : Set X), |(u : X → ℝ) z|) +
      (∫ z in (Ω' : Set X), ‖fderiv ℝ (u : X → ℝ) z‖)) := by
    have h1 := TauCeti.W1p.norm_lipschitzChartTrace_le
      ENNReal.one_ne_top hchart hψ hM hψM hgM hψs U₁
    rw [ENNReal.toReal_one, show (1 : ℝ) ^ (1 : ℝ)⁻¹ = 1 by norm_num, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hU₁_norm (by positivity))
  exact hbound_V'.trans <| hrhs_le.trans <|
    (mul_le_mul_of_nonneg_left hT₁_bound (by positivity)).trans_eq (by ring)

/-- Boundary Gauss–Green pairing bound on a bounded Lipschitz domain `Ω' ⊆ WithLp 2 (ℝ × E)` with
constant `C`: for every `V' ∈ W^{1,2}(Ω')` represented on `closure Ω'` by a continuous function
bounded by `Mv`, every unit direction `ej'`, and every global smooth test function `u`, the
integration-by-parts pairing is controlled by `C * Mv * (‖u‖_{L¹(Ω')} + ‖∇ u‖_{L¹(Ω')})`. -/
def GaussGreenBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω' : Opens (WithLp 2 (ℝ × E))) (C : ℝ) : Prop :=
  ∀ (V' : TauCeti.W1p volume Ω' 2) {V'fun : WithLp 2 (ℝ × E) → ℝ},
    ContinuousOn V'fun (closure (Ω' : Set (WithLp 2 (ℝ × E)))) →
    TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] V'fun →
    ∀ {Mv : ℝ}, 0 ≤ Mv → (∀ z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), |V'fun z| ≤ Mv) →
    ∀ {ej' : WithLp 2 (ℝ × E)}, ‖ej'‖ = 1 →
    ∀ (u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)),
      |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
        (V'fun z * fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z ej' +
          (u : WithLp 2 (ℝ × E) → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)| ≤
        C * Mv * ((∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), |(u : WithLp 2 (ℝ × E) → ℝ) z|) +
          (∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), ‖fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z‖))

/-- Definitional unfolding of `GaussGreenBound`. -/
theorem gaussGreenBound_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω' : Opens (WithLp 2 (ℝ × E))) (C : ℝ) :
    GaussGreenBound Ω' C ↔ ∀ (V' : TauCeti.W1p volume Ω' 2) {V'fun : WithLp 2 (ℝ × E) → ℝ},
      ContinuousOn V'fun (closure (Ω' : Set (WithLp 2 (ℝ × E)))) →
      TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] V'fun →
      ∀ {Mv : ℝ}, 0 ≤ Mv → (∀ z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), |V'fun z| ≤ Mv) →
      ∀ {ej' : WithLp 2 (ℝ × E)}, ‖ej'‖ = 1 →
      ∀ (u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)),
        |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
          (V'fun z * fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z ej' +
            (u : WithLp 2 (ℝ × E) → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)| ≤
          C * Mv * ((∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), |(u : WithLp 2 (ℝ × E) → ℝ) z|) +
            (∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
              ‖fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z‖)) := Iff.rfl

@[simp, grind =]
theorem gaussGreenBound_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {C : ℝ} :
    GaussGreenBound Ω' C ↔ ∀ (V' : TauCeti.W1p volume Ω' 2) {V'fun : WithLp 2 (ℝ × E) → ℝ},
      ContinuousOn V'fun (closure (Ω' : Set (WithLp 2 (ℝ × E)))) →
      TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] V'fun →
      ∀ {Mv : ℝ}, 0 ≤ Mv → (∀ z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), |V'fun z| ≤ Mv) →
      ∀ {ej' : WithLp 2 (ℝ × E)}, ‖ej'‖ = 1 →
      ∀ (u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)),
        |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
          (V'fun z * fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z ej' +
            (u : WithLp 2 (ℝ × E) → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)| ≤
          C * Mv * ((∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), |(u : WithLp 2 (ℝ × E) → ℝ) z|) +
            (∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
              ‖fderiv ℝ (u : WithLp 2 (ℝ × E) → ℝ) z‖)) := Iff.rfl

/-- Every bounded Lipschitz domain `Ω' ⊆ WithLp 2 (ℝ × E)` satisfies `GaussGreenBound Ω' C` for
some nonnegative constant `C` depending only on `Ω'`. -/
theorem gaussGreen_testFunction_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L_dom : ℝ≥0}
    (hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_dom)
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ, 0 ≤ C ∧ GaussGreenBound Ω' C := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hcharts, ⟨hψ₀_cd, _, hψ₀_cpt, hψ₀_sub⟩, hψ_props, hsum⟩ :=
    hΩ'_lip.exists_contDiff_partitionOfUnity hΩ'_bdd
  have hgrad_bd : ∀ x ∈ t, ∃ Mx ≥ (0 : ℝ), ∀ z : X, ‖∇ (ψ x) z‖ ≤ Mx := fun x hx ↦ by
    have hcont : Continuous (∇ (ψ x)) := (InnerProductSpace.toDual ℝ X).symm.continuous.comp
      (((hψ_props x hx).1.of_le (by simp) : ContDiff ℝ 1 (ψ x)).continuous_fderiv one_ne_zero)
    have hcpt_g : HasCompactSupport (∇ (ψ x)) := HasCompactSupport.of_support_subset_isCompact
      (hψ_props x hx).2.2.1.isCompact fun z hz ↦ by
        by_contra hnz
        exact hz (TauCeti.gradient_eq_zero_iff.2 <| by
          rw [(notMem_tsupport_iff_eventuallyEq.1 hnz).fderiv_eq]; simp)
    obtain ⟨Mx, hMx⟩ := hcpt_g.exists_bound_of_continuous hcont
    exact ⟨max Mx 0, le_max_right _ _, fun z ↦ (hMx z).trans (le_max_left _ _)⟩
  let M : ℝ := 1 + t.attach.sum fun p ↦ (hgrad_bd p.1 p.2).choose
  have hM_nn : 0 ≤ M :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun p _ ↦ (hgrad_bd p.1 p.2).choose_spec.1)
  have hM_val (x : X) (hx : x ∈ t) (z : X) : |ψ x z| ≤ M := by
    have hmem := (hψ_props x hx).2.1 ⟨z, rfl⟩
    have hs : 0 ≤ t.attach.sum fun p ↦ (hgrad_bd p.1 p.2).choose :=
      Finset.sum_nonneg fun p _ ↦ (hgrad_bd p.1 p.2).choose_spec.1
    linarith [abs_le.2 ⟨by linarith [hmem.1], hmem.2⟩]
  have hM_grad (x : X) (hx : x ∈ t) (z : X) : ‖∇ (ψ x) z‖ ≤ M := by
    have hle := Finset.single_le_sum (fun p _ ↦ (hgrad_bd p.1 p.2).choose_spec.1)
      (Finset.mem_attach t ⟨x, hx⟩)
    linarith [(hgrad_bd x hx).choose_spec.2 z]
  refine ⟨(t.card : ℝ) * (2 * M * (1 + (L_dom : ℝ)) ^ 2), by positivity, ?_⟩
  intro V' V'fun hV'_cont hV'_val Mv hMv_nn hMv ej' hej' u
  let μΩ := (volume : Measure X).restrict (Ω' : Set X)
  let _inst : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ'_bdd.measure_lt_top⟩
  have hval_int : Integrable (TauCeti.W1p.value V') μΩ :=
    (Lp.memLp (TauCeti.W1p.value V')).integrable (by norm_num)
  have hgrad_inn : Integrable (fun z ↦ ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ :=
    ((innerSL ℝ (E := X)).flip ej').integrable_comp
      ((Lp.memLp (TauCeti.W1p.gradient V')).integrable (by norm_num))
  have hint_prod {g : X → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g) :
      Integrable (fun z ↦ V'fun z * fderiv ℝ g z ej') μΩ ∧
      Integrable (fun z ↦ g z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ := by
    have hg_fd : Continuous fun z : X ↦ fderiv ℝ g z ej' :=
      ((hg_cd.of_le (by simp) : ContDiff ℝ 1 g).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    obtain ⟨Cg1, hCg1⟩ := (hg_cpt.fderiv_apply (𝕜 := ℝ) ej').exists_bound_of_continuous hg_fd
    obtain ⟨Cg0, hCg0⟩ := hg_cpt.exists_bound_of_continuous hg_cd.continuous
    refine ⟨Integrable.of_bound (((hV'_cont.mono subset_closure).aestronglyMeasurable
        Ω'.isOpen.measurableSet).mul hg_fd.aestronglyMeasurable) (Mv * Cg1)
      (ae_restrict_of_forall_mem Ω'.isOpen.measurableSet fun z hz ↦ ?_),
      hgrad_inn.bdd_mul hg_cd.continuous.aestronglyMeasurable (Eventually.of_forall hCg0)⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMv z (subset_closure hz)) (by simpa [Real.norm_eq_abs] using hCg1 z)
      (abs_nonneg _) hMv_nn
  let φ₀ : X → ℝ := fun z ↦ ψ₀ z * (u : X → ℝ) z
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := hψ₀_cd.mul u.contDiff
  have hφ₀_cpt : HasCompactSupport φ₀ := hψ₀_cpt.mul_right
  have hφ₀_sub : tsupport φ₀ ⊆ (Ω' : Set X) := tsupport_mul_subset_left.trans hψ₀_sub
  have h0_int : ∫ z in (Ω' : Set X),
      (V'fun z * fderiv ℝ φ₀ z ej' + φ₀ z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) = 0 := by
    have heq := (TauCeti.hasWeakLineDerivOn_iff (IntegrableOn.locallyIntegrableOn hval_int)
      (IntegrableOn.locallyIntegrableOn hgrad_inn)).1
      ((TauCeti.W1p.hasWeakFDerivOn V').hasWeakLineDerivOn ej') φ₀ hφ₀_cd hφ₀_cpt hφ₀_sub
    have hcompl1 : ∀ z ∉ (Ω' : Set X), lineDeriv ℝ φ₀ z ej' • TauCeti.W1p.value V' z = 0 :=
      fun z hz ↦ by
      rw [(hφ₀_cd.differentiable (by simp) z).lineDeriv_eq_fderiv,
        (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hφ₀_sub hm)).fderiv_eq]; simp
    have hcompl2 : ∀ z ∉ (Ω' : Set X), φ₀ z • ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ = 0 :=
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hφ₀_sub hm))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl2] at heq
    have hL : ∫ z in (Ω' : Set X), lineDeriv ℝ φ₀ z ej' • TauCeti.W1p.value V' z =
        ∫ z in (Ω' : Set X), V'fun z * fderiv ℝ φ₀ z ej' :=
      integral_congr_ae (hV'_val.mono fun z hz ↦ by
        dsimp only; rw [hz, (hφ₀_cd.differentiable (by simp) z).lineDeriv_eq_fderiv, smul_eq_mul,
          mul_comm])
    have hR : ∫ z in (Ω' : Set X), φ₀ z • ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ =
        ∫ z in (Ω' : Set X), φ₀ z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp [smul_eq_mul])
    have ⟨hi1, hi2⟩ := hint_prod hφ₀_cd hφ₀_cpt
    rw [hL, hR] at heq; rw [integral_add hi1 hi2, heq, neg_add_cancel]
  have hsplit : ∫ z in (Ω' : Set X), (V'fun z * fderiv ℝ (u : X → ℝ) z ej' +
        (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) =
      (∫ z in (Ω' : Set X), (V'fun z * fderiv ℝ φ₀ z ej' +
        φ₀ z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)) +
      ∑ x ∈ t, ∫ z in (Ω' : Set X), (V'fun z * fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z ej' +
        ψ x z * (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) := by
    let Sfun : X → ℝ := fun z ↦ φ₀ z + ∑ x ∈ t, ψ x z * (u : X → ℝ) z
    have hS_eq : EqOn (u : X → ℝ) Sfun (Ω' : Set X) := fun z hz ↦ by
      rw [show Sfun z = (ψ₀ z + ∑ x ∈ t, ψ x z) * (u : X → ℝ) z by
        simp [Sfun, φ₀, add_mul, Finset.sum_mul], hsum z (subset_closure hz), one_mul]
    have hS_fd : ∀ z ∈ (Ω' : Set X), fderiv ℝ (u : X → ℝ) z =
        fderiv ℝ φ₀ z + ∑ x ∈ t, fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z := fun z hz ↦ by
      rw [(Filter.eventuallyEq_of_mem (Ω'.isOpen.mem_nhds hz) hS_eq).fderiv_eq]
      have hsum_d : HasFDerivAt (fun y ↦ ∑ x ∈ t, ψ x y * (u : X → ℝ) y)
          (∑ x ∈ t, fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z) z := by
        simpa using HasFDerivAt.fun_sum fun x hx ↦
          (((hψ_props x hx).1.mul u.contDiff).differentiable (by simp) z).hasFDerivAt
      rw [show Sfun = φ₀ + fun y ↦ ∑ x ∈ t, ψ x y * (u : X → ℝ) y from rfl,
        ((hφ₀_cd.differentiable (by simp) z).hasFDerivAt.add hsum_d).fderiv]
    have hint_sum : ∫ z in (Ω' : Set X), (V'fun z * fderiv ℝ (u : X → ℝ) z ej' +
          (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) =
        ∫ z in (Ω' : Set X), ((V'fun z * fderiv ℝ φ₀ z ej' +
          φ₀ z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) +
          ∑ x ∈ t, (V'fun z * fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z ej' +
            ψ x z * (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)) := by
      refine setIntegral_congr_fun Ω'.isOpen.measurableSet fun z hz ↦ ?_
      conv_lhs => rw [hS_fd z hz, hS_eq hz]; simp only [Sfun, add_apply, sum_apply]
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]; ring
    have hix (x : X) (hx : x ∈ t) : Integrable (fun z ↦
        V'fun z * fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z ej' +
          ψ x z * (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ :=
      (hint_prod ((hψ_props x hx).1.mul u.contDiff)
        (hψ_props x hx).2.2.1.mul_right).1.add
          (hint_prod ((hψ_props x hx).1.mul u.contDiff) (hψ_props x hx).2.2.1.mul_right).2
    have hφ₀_int : Integrable (fun z ↦
        V'fun z * fderiv ℝ φ₀ z ej' + φ₀ z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ :=
      (hint_prod hφ₀_cd hφ₀_cpt).1.add (hint_prod hφ₀_cd hφ₀_cpt).2
    have hsum_fn : Integrable (fun z ↦ ∑ x ∈ t,
        (V'fun z * fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z ej' +
          ψ x z * (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)) μΩ :=
      integrable_finsetSum t hix
    rw [hint_sum, integral_add hφ₀_int hsum_fn, integral_finsetSum t hix]
  rw [hsplit, h0_int, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (x : X) (hx : x ∈ t) : |∫ z in (Ω' : Set X),
      (V'fun z * fderiv ℝ (fun y ↦ ψ x y * (u : X → ℝ) y) z ej' +
        ψ x z * (u : X → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)| ≤
      2 * M * (1 + (L_dom : ℝ)) ^ 2 * Mv * ((∫ z in (Ω' : Set X), |(u : X → ℝ) z|) +
        (∫ z in (Ω' : Set X), ‖fderiv ℝ (u : X → ℝ) z‖)) := by
    rcases hcharts x hx with ⟨_, _, hchart, _⟩
    have hψ_sub : tsupport (ψ x) ⊆ e x ⁻¹' normalCylinder (a x) (b x) := by
      refine (hψ_props x hx).2.2.2.trans (Set.preimage_mono ?_)
      have hb0 : 0 < b x := ((Set.isLipschitzChartWith_iff _ _ _ _ _ _).1 hchart).2.1
      exact TauCeti.normalCylinder_mono (sub_le_self _ (by positivity)) le_rfl
    exact gaussGreen_chart_bound hΩ'_lip hΩ'_bdd hchart (hψ_props x hx).1 hM_nn
      (fun z _ ↦ hM_val x hx z) (fun z _ ↦ hM_grad x hx z) hψ_sub V' hV'_cont hV'_val
      hMv_nn hMv hej' u
  exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

end GaussGreenTraceBound

end Papers.arxiv_2602_07770
