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

public import Papers.arxiv_2611_11442.CubeNecas
public import Papers.arxiv_2611_11442.Defs
public import Papers.arxiv_2611_11442.DualLocalization
public import Papers.arxiv_2611_11442.WhitneyCovering

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Geometry-Robust Distance-Weighted Nečas Inequality

Formalizes Theorem `thm:weighted_necas` (`\label{eq:weighted_necas}`, Section 3.3,
`main.tex` lines 304--315 and 419--466) from Xin--Xie--Gong
(`arXiv:2611.11442v2`) under standard Lean axioms:

* `weightedNecasConst`: explicit dimension-only positive constant
  `C_d = √(1 + N_d B_d²) · cubeNecasConst d · √N_d` depending only on the dimension `d`.
* `kDeltaNorm_le_weightedNecasConst`: for `0 < d`, any bounded open set `Ω ⊆ ℝ^d`, and any
  `q ∈ L²(Ω)`, `kDeltaNorm Ω q ≤ weightedNecasConst d * gradNegNorm Ω q`.
* `thm_weighted_necas`: exact statement of Theorem `thm:weighted_necas` for `2 ≤ d`, bounded
  connected open sets `Ω ⊆ ℝ^d`, and `q ∈ L²₀(Ω)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  WeightedSobolev
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section Constants

/-- Explicit dimension-only constant `C_d` in Theorem `thm:weighted_necas`:
`C_d = √(1 + N_d B_d²) * cubeNecasConst d * √N_d`. -/
def weightedNecasConst (d : ℕ) : ℝ :=
  Real.sqrt (1 + whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
    cubeNecasConst d * Real.sqrt (whitneyOverlapConst d)

/-- Unfolding identity for `weightedNecasConst`. -/
theorem weightedNecasConst_def (d : ℕ) :
    weightedNecasConst d =
      Real.sqrt (1 + whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
        cubeNecasConst d * Real.sqrt (whitneyOverlapConst d) := by
  unfold weightedNecasConst; rfl

/-- `weightedNecasConst d` is strictly positive for every `d : ℕ`. -/
theorem weightedNecasConst_pos (d : ℕ) : 0 < weightedNecasConst d := by
  rw [weightedNecasConst_def]
  have h1 : 0 < Real.sqrt (1 + whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) :=
    Real.sqrt_pos.mpr (by have := whitneyOverlapConst_pos d; positivity)
  have h2 : 0 < Real.sqrt (whitneyOverlapConst d) :=
    Real.sqrt_pos.mpr (whitneyOverlapConst_pos d)
  exact mul_pos (mul_pos h1 (cubeNecasConst_pos d)) h2

end Constants

section ReconstructionHelpers

variable {d : ℕ}

private def whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : WhitneyIndex Ω) : ℝ :=
  ⨍ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))), q x

private def whitneyReconstruction (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' i : WhitneyIndex Ω, whitneyMean q i *
    (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x

private lemma whitneyPartition_tsum_finset_eq_one (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (s : Finset (WhitneyIndex Ω)),
      x ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ i ∉ s, ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y = 0) ∧
      (∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i ∈ s, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y = 1) :=
  whitneyPartition_locallyFinite hd hΩ_bdd hx

private lemma whitneyReconstruction_eq_sum_on (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {V : Opens (EuclideanSpace ℝ (Fin d))} {s : Finset (WhitneyIndex Ω)}
    (hzero : ∀ i ∉ s, ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
      (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y = 0)
    {y : EuclideanSpace ℝ (Fin d)} (hyV : y ∈ (V : Set (EuclideanSpace ℝ (Fin d)))) :
    whitneyReconstruction hd hΩ_bdd q y =
      ∑ i ∈ s, whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y := by
  unfold whitneyReconstruction
  exact tsum_eq_sum fun i hi ↦ by rw [hzero i hi y hyV, mul_zero]

private lemma contDiffOn_whitneyReconstruction (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiffOn ℝ ∞ (whitneyReconstruction hd hΩ_bdd q)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Ω.isOpen.contDiffOn_iff]
  intro x hx
  obtain ⟨V, s, hxV, _, hzero, _⟩ := whitneyPartition_locallyFinite hd hΩ_bdd hx
  have hev : whitneyReconstruction hd hΩ_bdd q =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ s, whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y :=
    Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) fun _ hyV ↦
      whitneyReconstruction_eq_sum_on hd hΩ_bdd q hzero hyV
  have hcd : ContDiffAt ℝ ∞
      (fun y ↦ ∑ i ∈ s, whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y) x :=
    ContDiffAt.sum fun i _ ↦
      contDiffAt_const.mul (whitneyPartition hd hΩ_bdd i).contDiff.contDiffAt
  exact hcd.congr_of_eventuallyEq hev

private lemma gradient_whitneyReconstruction_eq (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ s : Finset (WhitneyIndex Ω),
      (∀ i ∉ s, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 ∧
        gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0) ∧
      ∑ i ∈ s, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 ∧
      whitneyReconstruction hd hΩ_bdd q x =
        ∑ i ∈ s, whitneyMean q i *
          (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x ∧
      gradient (whitneyReconstruction hd hΩ_bdd q) x =
        ∑ i ∈ s, (whitneyMean q i - q x) •
          gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  obtain ⟨V, s, hxV, _, hzero, hsum⟩ := whitneyPartition_locallyFinite hd hΩ_bdd hx
  have hgrad0 : ∀ i ∉ s,
      gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    intro i hi
    have hev : (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) fun y hyV ↦ hzero i hi y hyV
    rw [gradient, hev.fderiv_eq]; simp
  have htsum_grad := whitneyPartition_tsum_gradient_eq_zero hd hΩ_bdd hx
  have hsum_grad : ∑ i ∈ s,
      gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    have hts : (∑' i : WhitneyIndex Ω,
        gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        ∑ i ∈ s, gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      tsum_eq_sum hgrad0
    rw [← hts]
    exact htsum_grad
  have hev_phi : whitneyReconstruction hd hΩ_bdd q =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ s, whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y :=
    Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hxV) fun _ hyV ↦
      whitneyReconstruction_eq_sum_on hd hΩ_bdd q hzero hyV
  have hfd_terms : ∀ i ∈ s, HasFDerivAt
      (fun y ↦ whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y)
      (whitneyMean q i • fderiv ℝ
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) x := fun i _ ↦
    ((whitneyPartition hd hΩ_bdd i).contDiff.differentiable (by simp) x).hasFDerivAt.const_mul
      (whitneyMean q i)
  have hfd_sum : HasFDerivAt
      (fun y ↦ ∑ i ∈ s, whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) y)
      (∑ i ∈ s, whitneyMean q i • fderiv ℝ
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) x :=
    HasFDerivAt.fun_sum hfd_terms
  have hgrad_phi : gradient (whitneyReconstruction hd hΩ_bdd q) x =
      ∑ i ∈ s, whitneyMean q i •
        gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [gradient, hev_phi.fderiv_eq, hfd_sum.fderiv]
    simp only [map_sum, map_smul, gradient]
  refine ⟨s, fun i hi ↦ ⟨hzero i hi x hxV, hgrad0 i hi⟩, hsum x hxV,
    whitneyReconstruction_eq_sum_on hd hΩ_bdd q hzero hxV, ?_⟩
  rw [hgrad_phi]
  have hq0 : ∑ i ∈ s, q x •
      gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    rw [← Finset.smul_sum, hsum_grad, smul_zero]
  calc ∑ i ∈ s, whitneyMean q i •
        gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x
      = (∑ i ∈ s, whitneyMean q i •
          gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) -
          ∑ i ∈ s, q x •
          gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
          rw [hq0, sub_zero]
    _ = ∑ i ∈ s, (whitneyMean q i - q x) •
          gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm

private lemma pointwise_whitney_bounds (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (q x - whitneyReconstruction hd hΩ_bdd q x) ^ 2 ≤
      ∑' i : WhitneyIndex Ω,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean q i) ^ 2) x ∧
    ‖boundaryDist Ω x • gradient (whitneyReconstruction hd hΩ_bdd q) x‖ ^ 2 ≤
      (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
        ∑' i : WhitneyIndex Ω,
          (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by
  classical
  obtain ⟨s, _, hsum_one, hphi_eq, hgrad_eq⟩ := gradient_whitneyReconstruction_eq hd hΩ_bdd q hx
  obtain ⟨t, ht_card, ht_mem⟩ := whitneyOpenCube_overlap_finset hd (Ω := Ω) x
  let sx : Finset (WhitneyIndex Ω) := s.filter fun i ↦
    x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))
  have hsx_sub_t : sx ⊆ t := fun i hi ↦ ht_mem i (Finset.mem_filter.mp hi).2
  have hsx_card : (sx.card : ℝ) ≤ whitneyOverlapConst d := by
    rw [whitneyOverlapConst_def]
    exact_mod_cast (Finset.card_le_card hsx_sub_t).trans ht_card
  have hsum_sx_one : ∑ i ∈ sx,
      (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 := by
    rw [← hsum_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · exact (whitneyPartition_eq_zero_of_notMem hd hΩ_bdd i hi).symm
  have hphi_sx : whitneyReconstruction hd hΩ_bdd q x =
      ∑ i ∈ sx, whitneyMean q i *
        (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [hphi_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · rw [whitneyPartition_eq_zero_of_notMem hd hΩ_bdd i hi, mul_zero]
  have hgrad_sx : gradient (whitneyReconstruction hd hΩ_bdd q) x =
      ∑ i ∈ sx, (whitneyMean q i - q x) •
        gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [hgrad_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · have h0 : gradient (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun hmem ↦
          hi ((whitneyPartition hd hΩ_bdd i).tsupport_subset hmem)
      rw [h0, smul_zero]
  have htsum_ge_sx : ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2 ≤
      ∑' i : WhitneyIndex Ω,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by
    have hfin_eq : ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2 =
        ∑ i ∈ sx, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Set.indicator_of_mem (Finset.mem_filter.mp hi).2]
    have htsum_eq : ∑' i : WhitneyIndex Ω,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean q i) ^ 2) x =
        ∑ i ∈ t, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean q i) ^ 2) x :=
      tsum_eq_sum fun i hi ↦ Set.indicator_of_notMem (fun hmem ↦ hi (ht_mem i hmem)) _
    rw [hfin_eq, htsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsx_sub_t fun _ _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have h1 : (q x - whitneyReconstruction hd hΩ_bdd q x) ^ 2 ≤
      ∑' i : WhitneyIndex Ω,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by
    have hdiff : q x - whitneyReconstruction hd hΩ_bdd q x =
        ∑ i ∈ sx, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (q x - whitneyMean q i) := by
      calc q x - whitneyReconstruction hd hΩ_bdd q x
          = q x * 1 - whitneyReconstruction hd hΩ_bdd q x := by rw [mul_one]
        _ = q x * (∑ i ∈ sx,
              (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) -
              ∑ i ∈ sx, whitneyMean q i *
                (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
            rw [hsum_sx_one, hphi_sx]
        _ = ∑ i ∈ sx, (whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x *
              (q x - whitneyMean q i) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq sx
      (fun i ↦ Real.sqrt ((whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x))
      (fun i ↦ Real.sqrt ((whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        (q x - whitneyMean q i))
    have hprod_eq : ∑ i ∈ sx,
        Real.sqrt ((whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        (Real.sqrt ((whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (q x - whitneyMean q i)) =
        q x - whitneyReconstruction hd hΩ_bdd q x := by
      rw [hdiff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (whitneyPartition_nonneg hd hΩ_bdd i x)]
    have hsum1 : ∑ i ∈ sx,
        Real.sqrt ((whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 = 1 := by
      rw [← hsum_sx_one]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (whitneyPartition_nonneg hd hΩ_bdd i x)
    have hsum2 : ∑ i ∈ sx,
        (Real.sqrt ((whitneyPartition hd hΩ_bdd i : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (q x - whitneyMean q i)) ^ 2 ≤
        ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (whitneyPartition_nonneg hd hΩ_bdd i x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (whitneyPartition_le_one hd hΩ_bdd i x)
    rw [hprod_eq, hsum1, one_mul] at hcs
    exact hcs.trans (hsum2.trans htsum_ge_sx)
  have h2 : ‖boundaryDist Ω x • gradient (whitneyReconstruction hd hΩ_bdd q) x‖ ^ 2 ≤
      (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
        ∑' i : WhitneyIndex Ω,
          (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by
    have hnorm_le : ‖boundaryDist Ω x • gradient (whitneyReconstruction hd hΩ_bdd q) x‖ ≤
        ∑ i ∈ sx, |q x - whitneyMean q i| * whitneyWeightedGradConst d := by
      rw [hgrad_sx, Finset.smul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [smul_comm, norm_smul, Real.norm_eq_abs, abs_sub_comm, norm_smul,
        Real.norm_of_nonneg (boundaryDist_nonneg Ω x)]
      exact mul_le_mul_of_nonneg_left
        (boundaryDist_mul_norm_gradient_whitneyPartition_le hd hΩ_bdd i x) (abs_nonneg _)
    have hsq1 : ‖boundaryDist Ω x • gradient (whitneyReconstruction hd hΩ_bdd q) x‖ ^ 2 ≤
        (∑ i ∈ sx, |q x - whitneyMean q i| * whitneyWeightedGradConst d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hsq2 : (∑ i ∈ sx, |q x - whitneyMean q i| * whitneyWeightedGradConst d) ^ 2 ≤
        (sx.card : ℝ) * ∑ i ∈ sx, (|q x - whitneyMean q i| * whitneyWeightedGradConst d) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq sx
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |q x - whitneyMean q i| * whitneyWeightedGradConst d)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
    have hsq_eq : ∑ i ∈ sx, (|q x - whitneyMean q i| * whitneyWeightedGradConst d) ^ 2 =
        whitneyWeightedGradConst d ^ 2 * ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, sq_abs, mul_comm]
    rw [hsq_eq] at hsq2
    have hmul : (sx.card : ℝ) *
        (whitneyWeightedGradConst d ^ 2 * ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2) ≤
        (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
          ∑' i : WhitneyIndex Ω,
            (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
              (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by
      have hcard_mul := mul_le_mul hsx_card htsum_ge_sx
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (whitneyOverlapConst_pos d).le
      calc (sx.card : ℝ) *
            (whitneyWeightedGradConst d ^ 2 * ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2)
          = whitneyWeightedGradConst d ^ 2 *
              ((sx.card : ℝ) * ∑ i ∈ sx, (q x - whitneyMean q i) ^ 2) := by ring
        _ ≤ whitneyWeightedGradConst d ^ 2 *
              (whitneyOverlapConst d *
                ∑' i : WhitneyIndex Ω,
                  (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
                    (fun y ↦ (q y - whitneyMean q i) ^ 2) x) :=
            mul_le_mul_of_nonneg_left hcard_mul (sq_nonneg _)
        _ = (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
              ∑' i : WhitneyIndex Ω,
                (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
                  (fun y ↦ (q y - whitneyMean q i) ^ 2) x := by ring
    exact hsq1.trans (hsq2.trans hmul)
  exact ⟨h1, h2⟩

private lemma lintegral_tsum_indicator_oscillation_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    let F : WhitneyIndex Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun i x ↦
      ENNReal.ofReal ((whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ ((q : EuclideanSpace ℝ (Fin d) → ℝ) y -
          whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) x)
    (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑' i : WhitneyIndex Ω, F i x) ≤
      ENNReal.ofReal (cubeNecasConst d ^ 2 * whitneyOverlapConst d * gradNegNorm Ω q ^ 2) := by
  classical
  intro F
  have hF_meas : ∀ i : WhitneyIndex Ω,
      AEMeasurable (F i) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro i
    have hq_meas : AEMeasurable
        (fun y ↦ ((q : EuclideanSpace ℝ (Fin d) → ℝ) y -
          whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.aestronglyMeasurable q).aemeasurable.sub aemeasurable_const).pow_const 2
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hq_meas.indicator (whitneyOpenCube i).isOpen.measurableSet)
  have htonelli :
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑' i : WhitneyIndex Ω, F i x) =
        ∑' i : WhitneyIndex Ω,
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F i x :=
    lintegral_tsum hF_meas
  have hterm_eq : ∀ i : WhitneyIndex Ω,
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F i x) =
        ENNReal.ofReal (∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
          ((q : EuclideanSpace ℝ (Fin d) → ℝ) x -
            whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) := by
    intro i
    have hsub : (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := whitneyOpenCube_subset i
    have hind : F i = (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ ENNReal.ofReal (((q : EuclideanSpace ℝ (Fin d) → ℝ) y -
          whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2)) := by
      funext x
      by_cases hx : x ∈ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) <;> simp [F, hx]
    rw [hind, lintegral_indicator (whitneyOpenCube i).isOpen.measurableSet,
      Measure.restrict_restrict (whitneyOpenCube i).isOpen.measurableSet,
      Set.inter_eq_left.mpr hsub]
    have hmem : MemLp (fun y ↦ (q : EuclideanSpace ℝ (Fin d) → ℝ) y -
        whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) 2
        (volume.restrict (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) := by
      have : IsFiniteMeasure
          (volume.restrict (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) :=
        isFiniteMeasure_restrict.2
          ((lt_of_le_of_lt (measure_mono subset_closure)
            (closure_whitneyOpenCube_isCompact i).measure_lt_top).ne)
      exact ((Lp.memLp q).mono_measure (Measure.restrict_mono hsub le_rfl)).sub (memLp_const _)
    have hint : Integrable (fun y ↦ ((q : EuclideanSpace ℝ (Fin d) → ℝ) y -
        whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2)
        (volume.restrict (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d)))) :=
      (hmem.norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hcube_bound : ∀ i : WhitneyIndex Ω,
      (∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
          ((q : EuclideanSpace ℝ (Fin d) → ℝ) x -
            whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) ≤
        cubeNecasConst d ^ 2 *
          gradNegNorm (whitneyOpenCube i) (lpRestrict (whitneyOpenCube_subset i) q) ^ 2 := by
    intro i
    let hsub_open : (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
        Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← coe_whitneyOpenCube]; exact whitneyOpenCube_subset i
    let qi := lpRestrict hsub_open q
    have hae : (qi : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
          Set (EuclideanSpace ℝ (Fin d)))]
        (q : EuclideanSpace ℝ (Fin d) → ℝ) :=
      lpRestrict_ae hsub_open q
    have hm_int_eq :
        (∫ x in (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
            Set (EuclideanSpace ℝ (Fin d))),
          (qi : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        ∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
          (q : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [coe_whitneyOpenCube]
      exact integral_congr_ae hae
    have hm_eq :
        (⨍ x in (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
            Set (EuclideanSpace ℝ (Fin d))),
          (qi : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i := by
      simp only [whitneyMean, setAverage_eq, hm_int_eq, coe_whitneyOpenCube]
    have hint_eq :
        (∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
          ((q : EuclideanSpace ℝ (Fin d) → ℝ) x -
            whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) =
        ∫ x in (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
            Set (EuclideanSpace ℝ (Fin d))),
          ((qi : EuclideanSpace ℝ (Fin d) → ℝ) x -
            ⨍ y in (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i) :
                Set (EuclideanSpace ℝ (Fin d))),
              (qi : EuclideanSpace ℝ (Fin d) → ℝ) y) ^ 2 := by
      rw [coe_whitneyOpenCube, hm_eq]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    have hnecas := integral_sub_average_sq_le_cubeNecasConst (whitneyCenter i)
      (mul_pos (by norm_num) (whitneySide_pos i)) qi
    have hgrad_eq :
        gradNegNorm (openCube (whitneyCenter i) ((9 / 8 : ℝ) * whitneySide i)) qi =
          gradNegNorm (whitneyOpenCube i) (lpRestrict (whitneyOpenCube_subset i) q) := by
      have hsub_gen : ∀ (U : Opens (EuclideanSpace ℝ (Fin d)))
          (hU : U = whitneyOpenCube i)
          (hsub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          gradNegNorm U (lpRestrict hsub q) =
            gradNegNorm (whitneyOpenCube i) (lpRestrict (whitneyOpenCube_subset i) q) := by
        rintro U rfl hsub
        rfl
      exact hsub_gen _ (whitneyOpenCube_def i).symm hsub_open
    rw [hint_eq]
    refine hnecas.trans_eq ?_
    rw [mul_pow, hgrad_eq]
  have hM : ∀ s : Finset (WhitneyIndex Ω),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ i ∈ s, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun _ ↦ (1 : ℝ)) x) ≤ whitneyOverlapConst d := by
    intro s
    refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨t, ht_card, ht_mem⟩ := whitneyOpenCube_overlap_finset hd (Ω := Ω) x
    have hsplit : (∑ i ∈ s, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun _ ↦ (1 : ℝ)) x) =
        ∑ i ∈ s ∩ t, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun _ ↦ (1 : ℝ)) x := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := t))]
      have hzero_diff : ∑ i ∈ s \ (s ∩ t),
          (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun _ ↦ (1 : ℝ)) x = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
        have hnit : i ∉ s ∩ t := (Finset.mem_sdiff.mp hi).2
        have hnot : x ∉ (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))) := fun hmem ↦
          hnit (Finset.mem_inter.mpr ⟨his, ht_mem i hmem⟩)
        exact Set.indicator_of_notMem hnot _
      rw [hzero_diff, zero_add]
    rw [hsplit]
    have hle1 : (∑ i ∈ s ∩ t, (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun _ ↦ (1 : ℝ)) x) ≤ ∑ _i ∈ s ∩ t, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x
    refine hle1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, whitneyOverlapConst_def]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans ht_card
  obtain ⟨hsumm_neg, hdual_tsum⟩ := lem_dual_localization whitneyOpenCube whitneyOpenCube_subset
    (whitneyOverlapConst_pos d).le hM q
  have hsumm_osc : Summable (fun i : WhitneyIndex Ω ↦
      ∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
        ((q : EuclideanSpace ℝ (Fin d) → ℝ) x -
          whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hcube_bound
      (hsumm_neg.mul_left (cubeNecasConst d ^ 2))
  have htsum_osc : (∑' i : WhitneyIndex Ω,
      ∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
        ((q : EuclideanSpace ℝ (Fin d) → ℝ) x -
          whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) ≤
      cubeNecasConst d ^ 2 * whitneyOverlapConst d * gradNegNorm Ω q ^ 2 := by
    calc ∑' i : WhitneyIndex Ω,
          ∫ x in (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))),
            ((q : EuclideanSpace ℝ (Fin d) → ℝ) x -
              whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2
        ≤ ∑' i : WhitneyIndex Ω, cubeNecasConst d ^ 2 *
            gradNegNorm (whitneyOpenCube i) (lpRestrict (whitneyOpenCube_subset i) q) ^ 2 :=
          hsumm_osc.tsum_le_tsum hcube_bound (hsumm_neg.mul_left _)
      _ = cubeNecasConst d ^ 2 * ∑' i : WhitneyIndex Ω,
            gradNegNorm (whitneyOpenCube i) (lpRestrict (whitneyOpenCube_subset i) q) ^ 2 :=
          tsum_mul_left
      _ ≤ cubeNecasConst d ^ 2 * (whitneyOverlapConst d * gradNegNorm Ω q ^ 2) :=
          mul_le_mul_of_nonneg_left hdual_tsum (sq_nonneg _)
      _ = cubeNecasConst d ^ 2 * whitneyOverlapConst d * gradNegNorm Ω q ^ 2 := by ring
  rw [htonelli]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsumm_osc]
  exact ENNReal.ofReal_le_ofReal htsum_osc

end ReconstructionHelpers

section MainTheorem

/-- **Sharp `L²(Ω)` distance-weighted Nečas inequality (`0 < d`, general `q ∈ L²(Ω)`)**:
for every `0 < d`, every bounded open set `Ω ⊆ ℝ^d`, and every `q ∈ L²(Ω)`,
`‖q‖_{K_δ} ≤ weightedNecasConst d * ‖∇q‖_{-1,Ω}`. -/
theorem kDeltaNorm_le_weightedNecasConst {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kDeltaNorm Ω q ≤ weightedNecasConst d * gradNegNorm Ω q := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    whitneyReconstruction hd hΩ_bdd (q : EuclideanSpace ℝ (Fin d) → ℝ)
  have hφ_cd : ContDiffOn ℝ ∞ φ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    contDiffOn_whitneyReconstruction hd hΩ_bdd (q : EuclideanSpace ℝ (Fin d) → ℝ)
  have hφ_w1p : MemW1pLoc 2 Ω φ :=
    memW1pLoc_of_contDiffOn (hφ_cd.of_le (by simp))
  have hφ_grad : locWeakGrad Ω φ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      gradient φ :=
    locWeakGrad_ae_eq_gradient_of_contDiffOn (hφ_cd.of_le (by simp))
  let F : WhitneyIndex Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun i x ↦
    ENNReal.ofReal ((whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
      (fun y ↦ ((q : EuclideanSpace ℝ (Fin d) → ℝ) y -
        whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) x)
  let I_osc : ℝ := cubeNecasConst d ^ 2 * whitneyOverlapConst d * gradNegNorm Ω q ^ 2
  have hI_osc_nn : 0 ≤ I_osc :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (whitneyOverlapConst_pos d).le) (sq_nonneg _)
  have hNB_nn : 0 ≤ whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2 :=
    mul_nonneg (whitneyOverlapConst_pos d).le (sq_nonneg _)
  have hF_lint := lintegral_tsum_indicator_oscillation_le hd q
  have hpt_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (q x - φ x) ^ 2 ≤ ∑' i : WhitneyIndex Ω,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) x ∧
      ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2 ≤
        (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
          ∑' i : WhitneyIndex Ω,
            (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
              (fun y ↦ (q y - whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hφ_grad] with x hx hgx
    have hpt := pointwise_whitney_bounds hd hΩ_bdd (q : EuclideanSpace ℝ (Fin d) → ℝ) hx
    refine ⟨hpt.1, ?_⟩
    rw [hgx]
    exact hpt.2
  have hF_ofReal_eq : ∀ x,
      ENNReal.ofReal (∑' i : WhitneyIndex Ω,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) x) =
      ∑' i : WhitneyIndex Ω, F i x := by
    intro x
    obtain ⟨t, _, ht_mem⟩ := whitneyOpenCube_overlap_finset hd (Ω := Ω) x
    have hfin : ∀ i ∉ t,
        (whitneyOpenCube i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (q y - whitneyMean (q : EuclideanSpace ℝ (Fin d) → ℝ) i) ^ 2) x = 0 :=
      fun i hi ↦ Set.indicator_of_notMem (fun hmem ↦ hi (ht_mem i hmem)) _
    have hfinF : ∀ i ∉ t, F i x = 0 := fun i hi ↦ by simp [F, hfin i hi]
    rw [tsum_eq_sum hfin, tsum_eq_sum hfinF,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _]
  have hdiff_lint :
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal ((q x - φ x) ^ 2)) ≤
        ENNReal.ofReal I_osc := by
    refine le_trans (lintegral_mono_ae ?_) hF_lint
    filter_upwards [hpt_ae] with x hx
    rw [← hF_ofReal_eq x]
    exact ENNReal.ofReal_le_ofReal hx.1
  have hgrad_lint :
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)) ≤
        ENNReal.ofReal ((whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) * I_osc) := by
    have hmono :
        (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ENNReal.ofReal (‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)) ≤
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ENNReal.ofReal (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
              ∑' i : WhitneyIndex Ω, F i x := by
      refine lintegral_mono_ae ?_
      filter_upwards [hpt_ae] with x hx
      rw [← hF_ofReal_eq x, ← ENNReal.ofReal_mul hNB_nn]
      exact ENNReal.ofReal_le_ofReal hx.2
    refine hmono.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑' i : WhitneyIndex Ω, F i x
        ≤ ENNReal.ofReal (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) *
            ENNReal.ofReal I_osc :=
          mul_le_mul_of_nonneg_left hF_lint zero_le
      _ = ENNReal.ofReal ((whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) * I_osc) :=
          (ENNReal.ofReal_mul hNB_nn).symm
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hφ_cd.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
  have hdiff_memLp : MemLp (fun x ↦ q x - φ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (memLp_two_iff_integrable_sq ((Lp.aestronglyMeasurable q).sub hφ_meas)).2 ?_
    refine ⟨((Lp.aestronglyMeasurable q).sub hφ_meas).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc (∫⁻ a in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖((q : EuclideanSpace ℝ (Fin d) → ℝ) - φ) a ^ 2‖ₑ)
        = ∫⁻ a in (Ω : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal ((q a - φ a) ^ 2) := by
          refine lintegral_congr_ae (Eventually.of_forall fun a ↦ ?_)
          change ‖(q a - φ a) ^ 2‖ₑ = ENNReal.ofReal ((q a - φ a) ^ 2)
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      _ < (⊤ : ℝ≥0∞) := hdiff_lint.trans_lt ENNReal.ofReal_lt_top
  have hφ_memLp : MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hsub : φ = fun x ↦ q x - (q x - φ x) := by funext x; ring
    rw [hsub]
    exact (Lp.memLp q).sub hdiff_memLp
  have hδgrad_meas : AEStronglyMeasurable
      (fun x ↦ boundaryDist Ω x • locWeakGrad Ω φ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((continuous_boundaryDist Ω).aestronglyMeasurable.smul
      ((hφ_w1p.locallyIntegrableOn_locWeakGrad one_le_two).aestronglyMeasurable))
  have hδgrad_memLp : MemLp (fun x ↦ boundaryDist Ω x • locWeakGrad Ω φ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (memLp_two_iff_integrable_sq_norm hδgrad_meas).2 ?_
    refine ⟨hδgrad_meas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc (∫⁻ a in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖‖boundaryDist Ω a • locWeakGrad Ω φ a‖ ^ 2‖ₑ)
        = ∫⁻ a in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ENNReal.ofReal (‖boundaryDist Ω a • locWeakGrad Ω φ a‖ ^ 2) := by
          refine lintegral_congr_ae (Eventually.of_forall fun a ↦ ?_)
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      _ < (⊤ : ℝ≥0∞) := hgrad_lint.trans_lt ENNReal.ofReal_lt_top
  have hφ_energy : IsWeightedEnergy Ω φ :=
    (isWeightedEnergy_iff Ω φ).mpr ⟨hφ_memLp, hφ_w1p, hδgrad_memLp⟩
  have hint_diff : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) ≤ I_osc := by
    have hint : Integrable (fun x ↦ (q x - φ x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (hdiff_memLp.norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    rw [← ENNReal.ofReal_le_ofReal_iff hI_osc_nn,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hdiff_lint
  have hint_grad : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) ≤
      (whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) * I_osc := by
    have hint := hδgrad_memLp.norm.integrable_sq
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hNB_nn hI_osc_nn),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hgrad_lint
  have htot : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) ≤
      (weightedNecasConst d * gradNegNorm Ω q) ^ 2 := by
    have hconst_sq : (weightedNecasConst d * gradNegNorm Ω q) ^ 2 =
        (1 + whitneyOverlapConst d * whitneyWeightedGradConst d ^ 2) * I_osc := by
      rw [weightedNecasConst_def, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by have := whitneyOverlapConst_pos d; positivity),
        Real.sq_sqrt (whitneyOverlapConst_pos d).le]
      dsimp only [I_osc]
      ring
    rw [hconst_sq]
    linarith [hint_diff, hint_grad]
  exact (kDeltaNorm_le_sqrt_of_isWeightedEnergy Ω q hφ_energy).trans
    ((Real.sqrt_le_sqrt htot).trans_eq
      (Real.sqrt_sq (mul_nonneg (weightedNecasConst_pos d).le (gradNegNorm_nonneg Ω q))))

/-- **Theorem `thm:weighted_necas` (`\label{eq:weighted_necas}`, `main.tex:304-315`)**:
for every `d ≥ 2`, there exists `C_d > 0` depending only on `d` such that for every bounded
connected open set `Ω ⊆ ℝ^d` and every `q ∈ L²₀(Ω)`, `‖q‖_{K_δ} ≤ C_d ‖∇q‖_{-1,Ω}`. -/
theorem thm_weighted_necas (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ q ∈ l2ZeroMeanSubmodule Ω,
          kDeltaNorm Ω q ≤ C_d * gradNegNorm Ω q :=
  ⟨weightedNecasConst d, weightedNecasConst_pos d, fun _ hΩ_bdd _ q _ ↦
    kDeltaNorm_le_weightedNecasConst (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) hΩ_bdd q⟩

end MainTheorem

end Papers.arxiv_2611_11442
