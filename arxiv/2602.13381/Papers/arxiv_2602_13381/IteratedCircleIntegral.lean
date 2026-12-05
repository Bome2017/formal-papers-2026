/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.Holomorphic1D

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Holomorphic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Iterated Circle Integrals and Uniform Series in SCLCS (`arXiv:2602.13381`)

This module develops continuous countable series under seminorm bounds, parameter continuity,
strong-dual and CLM commutation, seminorm bounds, linearity, parameter differentiation, and
dominated term-by-term integration for `iteratedCircleIntegralAt` in sequentially complete
Hausdorff locally convex complex spaces inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateIntegralHelpers

private lemma exists_seminorm_bound_on_compact {Y X : Type*} [TopologicalSpace Y]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {K : Set Y} (hK : IsCompact K)
    {f : Y → X} (hf : ContinuousOn f K) (p : Seminorm ℂ X) (hp : Continuous p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, p (f y) ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hne (hp.comp_continuousOn hf)
    exact ⟨max (p (f y₀)) 0, le_max_right _ _, fun y hy ↦ (hy₀ hy).trans (le_max_left _ _)⟩

private lemma sphere_dist_eq {c : ℂ} {r : ℝ} (hr : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere c |r|) : ‖ζ - c‖ = r := by
  simpa [abs_of_pos hr, Metric.mem_sphere, dist_eq_norm] using hζ

private lemma exists_half_closedBall_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) {c : ℂ} (hc : c ∈ Ω) :
    ∃ R, 0 < R ∧ Metric.closedBall c R ⊆ Ω :=
  let ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ c hc
  ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩

private lemma sphere_abs_subset_closedBall {c : ℂ} {R : ℝ} {Ω : Set ℂ} (hR : 0 < R)
    (hcb : Metric.closedBall c R ⊆ Ω) : Metric.sphere c |R| ⊆ Ω := by
  rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall.trans hcb

private lemma continuousOn_sphere_sub_inv_pow (m : ℕ) (y : ℂ) (S : Set ℂ)
    (hne : ∀ z ∈ S, z - y ≠ 0) : ContinuousOn (fun z : ℂ ↦ ((z - y) ^ m)⁻¹) S :=
  (by fun_prop : Continuous fun z : ℂ ↦ (z - y) ^ m).continuousOn.fun_inv₀
    fun z hz ↦ pow_ne_zero m (hne z hz)

private lemma mem_pi_sphere_cons {n : ℕ} {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ}
    {ζ₀ : ℂ} {ζ' : Fin n → ℂ} (h₀ : ζ₀ ∈ Metric.sphere (c 0) |r 0|)
    (h' : ζ' ∈ Set.pi Set.univ fun j ↦ Metric.sphere (Fin.tail c j) |Fin.tail r j|) :
    Fin.cons ζ₀ ζ' ∈ Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i| :=
  fun i _ ↦ Fin.cases h₀ (fun j ↦ h' j (Set.mem_univ j)) i

private lemma seminorm_tsum_sub_sum_le {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSub X] {f : ι → X} (hf : Summable f) (p : Seminorm ℂ X)
    (hp : Continuous p) {M : ι → ℝ} (hbd : ∀ i, p (f i) ≤ M i) (s : Finset ι)
    {η : ℝ} (hs : ∀ t : Finset ι, Disjoint t s → ∑ i ∈ t, M i ≤ η) :
    p (∑' i, f i - ∑ i ∈ s, f i) ≤ η := by
  classical
  refine le_of_tendsto ((hp.continuousAt.comp
    (continuousAt_id.sub continuousAt_const)).tendsto.comp hf.hasSum)
    (Filter.eventually_atTop.2 ⟨s, fun t hst ↦ ?_⟩)
  change p (∑ i ∈ t, f i - ∑ i ∈ s, f i) ≤ η
  rw [← Finset.sum_sdiff hst, add_sub_cancel_right]
  exact (Finset.le_sum_of_subadditive p (map_zero _).le (map_add_le_add _) _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hbd i).trans (hs _ Finset.sdiff_disjoint))

private lemma image_circleMap_subset_sphere (c : ℂ) (r : ℝ) :
    circleMap c r '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |r| := by
  rintro _ ⟨θ, _, rfl⟩; exact circleMap_mem_sphere' c r θ

private lemma lcsContourIntegral_sub_circleMap {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {f₁ f₂ : ℂ → X} {c : ℂ} {R : ℝ} (hf₁ : ContinuousOn f₁ (Metric.sphere c |R|))
    (hf₂ : ContinuousOn f₂ (Metric.sphere c |R|)) :
    LocallyConvex.lcsContourIntegral (fun z ↦ f₁ z - f₂ z) (circleMap c R) 0 (2 * Real.pi) =
      LocallyConvex.lcsContourIntegral f₁ (circleMap c R) 0 (2 * Real.pi) -
        LocallyConvex.lcsContourIntegral f₂ (circleMap c R) 0 (2 * Real.pi) := by
  have himg := image_circleMap_subset_sphere c R
  refine eq_sub_iff_add_eq.2 ?_
  rw [← LocallyConvex.lcsContourIntegral_add_of_seqComplete
    (LocallyConvex.isPiecewiseC1On_circleMap _ _) ((hf₁.fun_sub hf₂).mono himg) (hf₂.mono himg)]
  exact LocallyConvex.lcsContourIntegral_congr_of_seqComplete
    (LocallyConvex.isPiecewiseC1On_circleMap _ _) (((hf₁.fun_sub hf₂).mono himg).fun_add
      (hf₂.mono himg)) fun _ _ ↦ sub_add_cancel _ _

end PrivateIntegralHelpers

section IteratedCircleIntegral

/-- Continuity on `S` of a countable sum of continuous `X`-valued functions uniformly bounded by a
summable sequence in every continuous seminorm. -/
theorem continuousOn_tsum_of_seminorm_bound {X ι Y : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] [Countable ι] [TopologicalSpace Y] {S : Set Y}
    {f : ι → Y → X} (hf : ∀ i, ContinuousOn (f i) S)
    (hbound : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : ι → ℝ, Summable M ∧
      ∀ i, ∀ y ∈ S, p (f i y) ≤ M i) :
    ContinuousOn (fun y ↦ ∑' i, f i y) S := by
  classical
  have hsum : ∀ y ∈ S, Summable fun i ↦ f i y := fun y hy ↦
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      let ⟨M, hM, hbd⟩ := hbound p hp
      Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _) (fun i ↦ hbd i y hy) hM
  have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
  intro y₀ hy₀; rw [ContinuousWithinAt, (PolynormableSpace.withSeminorms ℂ X).tendsto_nhds _ _]
  intro p ε hε
  obtain ⟨M, hM, hbd⟩ := hbound p.1 p.2
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hM (ε / 4) (by positivity)
  have htail : ∀ y ∈ S, p.1 (∑' i, f i y - ∑ i ∈ s, f i y) ≤ ε / 4 := fun y hy ↦
    seminorm_tsum_sub_sum_le (hsum y hy) p.1 p.2 (fun i ↦ hbd i y hy) s fun t hdisj ↦
      (Real.le_norm_self _).trans (hs t hdisj).le
  have hfin_nhds : {y ∈ S | p.1 (∑ i ∈ s, f i y - ∑ i ∈ s, f i y₀) < ε / 3} ∈ 𝓝[S] y₀ :=
    inter_mem self_mem_nhdsWithin ((p.2.continuousAt.comp_continuousWithinAt
      (((continuousOn_finsetSum s fun i _ ↦ hf i).fun_sub continuousOn_const) y₀ hy₀))
      (isOpen_Iio.mem_nhds (by simpa using by positivity)))
  filter_upwards [hfin_nhds] with y ⟨hyS, hy_fin⟩
  have ht₀ : p.1 (∑ i ∈ s, f i y₀ - ∑' i, f i y₀) ≤ ε / 4 := by
    rw [← map_neg_eq_map, neg_sub]; exact htail y₀ hy₀
  rw [show ∑' i, f i y - ∑' i, f i y₀ = (∑' i, f i y - ∑ i ∈ s, f i y) +
      (∑ i ∈ s, f i y - ∑ i ∈ s, f i y₀) + (∑ i ∈ s, f i y₀ - ∑' i, f i y₀) by abel]
  calc p.1 _ ≤ p.1 (∑' i, f i y - ∑ i ∈ s, f i y) + p.1 (∑ i ∈ s, f i y - ∑ i ∈ s, f i y₀) +
          p.1 (∑ i ∈ s, f i y₀ - ∑' i, f i y₀) :=
        (map_add_le_add p.1 _ _).trans (add_le_add (map_add_le_add p.1 _ _) le_rfl)
    _ ≤ ε / 4 + ε / 3 + ε / 4 := add_le_add (add_le_add (htail y hyS) hy_fin.le) ht₀
    _ < ε := by linarith

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
  [T2Space X] [SeqCompleteSpace X]

private lemma continuous_finCons {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : Y → ℂ) (g : Y → Fin n → ℂ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y ↦ (Fin.cons (f y) (g y) : Fin (n + 1) → ℂ)) :=
  continuous_pi fun i ↦ Fin.cases (by simpa using hf) (fun j ↦ (continuous_apply j).comp hg) i

private lemma lcsContourIntegral_circleMap_complex {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hg : ContinuousOn g (Metric.sphere c |R|)) :
    LocallyConvex.lcsContourIntegral g (circleMap c R) 0 (2 * Real.pi) = ∮ z in C(c, R), g z := by
  simpa using LocallyConvex.map_lcsContourIntegral_circleMap_of_seqComplete hg
    (ContinuousLinearMap.id ℂ ℂ)

private lemma continuousOn_finCons_tail {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ) {F : (Fin (n + 1) → ℂ) → Y}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ Metric.sphere (c 0) |r 0|) :
    ContinuousOn (fun ζ' ↦ F (Fin.cons ζ₀ ζ'))
      (Set.pi Set.univ fun i ↦ Metric.sphere (Fin.tail c i) |Fin.tail r i|) :=
  hF.comp (continuous_finCons _ _ continuous_const continuous_id).continuousOn
    fun _ hζ' ↦ mem_pi_sphere_cons hζ₀ hζ'

/-- Continuity in a parameter `y ∈ S₀` of an iterated circle integral whose integrand is
jointly continuous on `S₀ ×ˢ ∏ᵢ sphere (c' i) |r' i|`. -/
theorem continuousOn_iteratedCircleIntegralAt_param {Y : Type*} [TopologicalSpace Y]
    {S₀ : Set Y} {n : ℕ} (c' : Fin n → ℂ) (r' : Fin n → ℝ) {G : Y × (Fin n → ℂ) → X}
    (hG : ContinuousOn G (S₀ ×ˢ Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|)) :
    ContinuousOn (fun y ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ G (y, ζ'))) S₀ := by
  induction n generalizing Y with
  | zero =>
    intro y hy
    rw [show (fun y ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ G (y, ζ'))) =
        fun y ↦ G (y, Fin.elim0) from funext fun _ ↦ iteratedCircleIntegralAt_zero c' r' _]
    exact hG.comp (continuousOn_id.prodMk continuousOn_const)
      (fun y hy' ↦ ⟨hy', fun i _ ↦ Fin.elim0 i⟩) y hy
  | succ n ih =>
    let K : Set ℂ := Metric.sphere (c' 0) |r' 0|
    let I₁ : Y × ℂ → X := fun q ↦
      iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r') (fun ζ' ↦ G (q.1, Fin.cons q.2 ζ'))
    have hI₁ : ContinuousOn I₁ (S₀ ×ˢ K) := ih (Fin.tail c') (Fin.tail r')
      (hG.comp (continuous_fst.fst.prodMk
        (continuous_finCons _ _ continuous_fst.snd continuous_snd)).continuousOn
        fun ⟨_, _⟩ ⟨⟨hy, hζ₀⟩, hζ'⟩ ↦ ⟨hy, mem_pi_sphere_cons hζ₀ hζ'⟩)
    have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
    intro y₀ hy₀; rw [ContinuousWithinAt, (PolynormableSpace.withSeminorms ℂ X).tendsto_nhds _ _]
    intro p ε hε
    let η : ℝ := ε / (2 * Real.pi * |r' 0| + 1)
    have hη : 0 < η := by positivity
    have _ : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_sphere (c' 0) |r' 0|)
    have hsub_cont : Continuous (fun q : S₀ × K ↦ p.1 (I₁ (q.1.1, q.2.1) - I₁ (y₀, q.2.1))) :=
      p.2.comp ((hI₁.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun q ↦ ⟨q.1.2, q.2.2⟩).fun_sub
        (hI₁.comp_continuous (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
          fun q ↦ ⟨hy₀, q.2.2⟩))
    have hev := (eventually_nhds_subtype_iff S₀ ⟨y₀, hy₀⟩
      (fun y ↦ ∀ ζ ∈ (Set.univ : Set K), p.1 (I₁ (y, ζ.1) - I₁ (y₀, ζ.1)) < η)).1
      (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (⟨y₀, hy₀⟩ : S₀))
        (P := fun (y : S₀) (ζ : K) ↦ p.1 (I₁ (y.1, ζ.1) - I₁ (y₀, ζ.1)) < η) fun ζ _ ↦
          hsub_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hη)))
    filter_upwards [self_mem_nhdsWithin, hev] with y hyS₀ hyK
    have hcy : ContinuousOn (fun ζ₀ ↦ I₁ (y, ζ₀)) K :=
      hI₁.comp (continuousOn_const.prodMk continuousOn_id) fun _ hζ ↦ ⟨hyS₀, hζ⟩
    have hcy₀ : ContinuousOn (fun ζ₀ ↦ I₁ (y₀, ζ₀)) K :=
      hI₁.comp (continuousOn_const.prodMk continuousOn_id) fun _ hζ ↦ ⟨hy₀, hζ⟩
    rw [iteratedCircleIntegralAt_succ c' r' _, iteratedCircleIntegralAt_succ c' r' _,
      ← lcsContourIntegral_sub_circleMap hcy hcy₀]
    calc p.1 _ ≤ 2 * Real.pi * |r' 0| * η :=
          LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete (hcy.fun_sub hcy₀)
            p.1 p.2 (M := η) fun ζ hζ ↦ (hyK ⟨ζ, hζ⟩ (Set.mem_univ _)).le
      _ < (2 * Real.pi * |r' 0| + 1) * η := by nlinarith
      _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Continuity of the outer integrand slice `ζ₀ ↦ iteratedCircleIntegralAt (tail c) (tail r)
(fun ζ' ↦ F (Fin.cons ζ₀ ζ'))` on `Metric.sphere (c 0) |r 0|`. -/
theorem continuousOn_iteratedCircleIntegralAt_slice {n : ℕ} (c : Fin (n + 1) → ℂ)
    (r : Fin (n + 1) → ℝ) {F : (Fin (n + 1) → ℂ) → X}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) :
    ContinuousOn (fun ζ₀ ↦ iteratedCircleIntegralAt (Fin.tail c) (Fin.tail r)
      (fun ζ' ↦ F (Fin.cons ζ₀ ζ'))) (Metric.sphere (c 0) |r 0|) :=
  continuousOn_iteratedCircleIntegralAt_param (Y := ℂ) (S₀ := Metric.sphere (c 0) |r 0|)
    (Fin.tail c) (Fin.tail r) (G := fun q ↦ F (Fin.cons q.1 q.2))
    (hF.comp (continuous_finCons _ _ continuous_fst continuous_snd).continuousOn
      fun ⟨_, _⟩ ⟨hζ₀, hζ'⟩ ↦ mem_pi_sphere_cons hζ₀ hζ')

/-- Continuous `ℂ`-linear functionals commute with `iteratedCircleIntegralAt`. -/
theorem map_iteratedCircleIntegralAt {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {F : (Fin n → ℂ) → X}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (ℓ : StrongDual ℂ X) :
    ℓ (iteratedCircleIntegralAt c r F) = iteratedCircleIntegralAt c r (fun ζ ↦ ℓ (F ζ)) := by
  induction n with
  | zero => simp [iteratedCircleIntegralAt_zero]
  | succ n ih =>
    have hℓF : ContinuousOn (fun ζ ↦ ℓ (F ζ))
        (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) :=
      ℓ.continuous.comp_continuousOn hF
    rw [iteratedCircleIntegralAt_succ, iteratedCircleIntegralAt_succ,
      LocallyConvex.map_lcsContourIntegral_circleMap_of_seqComplete
        (continuousOn_iteratedCircleIntegralAt_slice c r hF) ℓ,
      lcsContourIntegral_circleMap_complex (continuousOn_iteratedCircleIntegralAt_slice
        (X := ℂ) c r hℓF)]
    exact intervalIntegral.integral_congr fun θ _ ↦ congrArg _
      (ih (Fin.tail c) (Fin.tail r)
        (continuousOn_finCons_tail c r hF (circleMap_mem_sphere' (c 0) (r 0) θ)))

/-- Continuous `ℂ`-linear functionals commute with `iteratedCircleIntegral`. -/
theorem map_iteratedCircleIntegral {n : ℕ} (r : Fin n → ℝ) {F : (Fin n → ℂ) → X}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|))
    (ℓ : StrongDual ℂ X) :
    ℓ (iteratedCircleIntegral r F) = iteratedCircleIntegral r (fun ζ ↦ ℓ (F ζ)) := by
  simpa only [iteratedCircleIntegral_def] using map_iteratedCircleIntegralAt 0 r hF ℓ

/-- Continuous `ℂ`-linear maps commute with `iteratedCircleIntegralAt`. -/
theorem map_iteratedCircleIntegralAt_clm {X₂ : Type*} [AddCommGroup X₂] [Module ℂ X₂]
    [Module ℝ X₂] [IsScalarTower ℝ ℂ X₂] [UniformSpace X₂] [IsUniformAddGroup X₂]
    [ContinuousSMul ℂ X₂] [LocallyConvexSpace ℝ X₂] [T2Space X₂] [SeqCompleteSpace X₂]
    (T : X →L[ℂ] X₂) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) {F : (Fin n → ℂ) → X}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) :
    T (iteratedCircleIntegralAt c r F) = iteratedCircleIntegralAt c r (fun ζ ↦ T (F ζ)) := by
  rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
  have hTF : ContinuousOn (fun ζ ↦ T (F ζ))
      (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) := T.continuous.comp_continuousOn hF
  have hc := map_iteratedCircleIntegralAt c r hF (ℓ.comp T)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hc ⊢
  rw [hc, map_iteratedCircleIntegralAt c r hTF ℓ]

/-- Seminorm bound for `iteratedCircleIntegralAt` on the product of spheres. -/
theorem seminorm_iteratedCircleIntegralAt_le {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {F : (Fin n → ℂ) → X}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (p : Seminorm ℂ X) (hp : Continuous p) {M : ℝ}
    (hbound : ∀ ζ ∈ Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|, p (F ζ) ≤ M) :
    p (iteratedCircleIntegralAt c r F) ≤ (∏ i : Fin n, 2 * Real.pi * |r i|) * M := by
  induction n with
  | zero =>
    rw [iteratedCircleIntegralAt_zero, Fin.prod_univ_zero, one_mul]
    exact hbound Fin.elim0 fun i _ ↦ Fin.elim0 i
  | succ n ih =>
    rw [iteratedCircleIntegralAt_succ, Fin.prod_univ_succ, mul_assoc]
    exact LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete
      (continuousOn_iteratedCircleIntegralAt_slice c r hF) p hp fun ζ₀ hζ₀ ↦
      ih (Fin.tail c) (Fin.tail r) (continuousOn_finCons_tail c r hF hζ₀) fun ζ' hζ' ↦
        hbound (Fin.cons ζ₀ ζ') (mem_pi_sphere_cons hζ₀ hζ')

/-- Congruence of `iteratedCircleIntegralAt` for integrands agreeing on the torus product. -/
theorem iteratedCircleIntegralAt_congr {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {F₁ F₂ : (Fin n → ℂ) → X}
    (hF₁ : ContinuousOn F₁ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (heq : EqOn F₁ F₂ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) :
    iteratedCircleIntegralAt c r F₁ = iteratedCircleIntegralAt c r F₂ := by
  induction n with
  | zero =>
    rw [iteratedCircleIntegralAt_zero, iteratedCircleIntegralAt_zero]
    exact heq fun i _ ↦ Fin.elim0 i
  | succ n ih =>
    rw [iteratedCircleIntegralAt_succ, iteratedCircleIntegralAt_succ]
    exact LocallyConvex.lcsContourIntegral_congr_of_seqComplete
      (LocallyConvex.isPiecewiseC1On_circleMap (c 0) (r 0))
      ((continuousOn_iteratedCircleIntegralAt_slice c r hF₁).mono
        (image_circleMap_subset_sphere _ _)) fun ζ₀ hζ₀ ↦
      ih (Fin.tail c) (Fin.tail r)
        (continuousOn_finCons_tail c r hF₁ (image_circleMap_subset_sphere _ _ hζ₀))
        fun ζ' hζ' ↦ heq (mem_pi_sphere_cons (image_circleMap_subset_sphere _ _ hζ₀) hζ')

/-- Additivity of `iteratedCircleIntegralAt` for continuous integrands. -/
theorem iteratedCircleIntegralAt_add {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {F₁ F₂ : (Fin n → ℂ) → X}
    (hF₁ : ContinuousOn F₁ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (hF₂ : ContinuousOn F₂ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) :
    iteratedCircleIntegralAt c r (fun ζ ↦ F₁ ζ + F₂ ζ) =
      iteratedCircleIntegralAt c r F₁ + iteratedCircleIntegralAt c r F₂ := by
  induction n with
  | zero => simp [iteratedCircleIntegralAt_zero]
  | succ n ih =>
    rw [iteratedCircleIntegralAt_succ, iteratedCircleIntegralAt_succ,
      iteratedCircleIntegralAt_succ]
    have himg := image_circleMap_subset_sphere (c 0) (r 0)
    rw [LocallyConvex.lcsContourIntegral_congr_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap _ _)
        ((continuousOn_iteratedCircleIntegralAt_slice c r (hF₁.fun_add hF₂)).mono himg)
        (fun ζ₀ hζ₀ ↦ ih (Fin.tail c) (Fin.tail r) (continuousOn_finCons_tail c r hF₁ (himg hζ₀))
          (continuousOn_finCons_tail c r hF₂ (himg hζ₀))),
      LocallyConvex.lcsContourIntegral_add_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap _ _)
        ((continuousOn_iteratedCircleIntegralAt_slice c r hF₁).mono himg)
        ((continuousOn_iteratedCircleIntegralAt_slice c r hF₂).mono himg)]

/-- Scalar homogeneity of `iteratedCircleIntegralAt`. -/
theorem iteratedCircleIntegralAt_const_smul (a : ℂ) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {F : (Fin n → ℂ) → X}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) :
    iteratedCircleIntegralAt c r (fun ζ ↦ a • F ζ) = a • iteratedCircleIntegralAt c r F := by
  induction n with
  | zero => simp [iteratedCircleIntegralAt_zero]
  | succ n ih =>
    rw [iteratedCircleIntegralAt_succ, iteratedCircleIntegralAt_succ]
    have himg := image_circleMap_subset_sphere (c 0) (r 0)
    have haF : ContinuousOn (fun ζ ↦ a • F ζ)
        (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) := continuousOn_const.smul hF
    rw [LocallyConvex.lcsContourIntegral_congr_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap _ _)
        ((continuousOn_iteratedCircleIntegralAt_slice c r haF).mono himg)
        (fun ζ₀ hζ₀ ↦ ih (Fin.tail c) (Fin.tail r) (continuousOn_finCons_tail c r hF (himg hζ₀))),
      LocallyConvex.lcsContourIntegral_const_smul_of_seqComplete a
        (LocallyConvex.isPiecewiseC1On_circleMap _ _)
        ((continuousOn_iteratedCircleIntegralAt_slice c r hF).mono himg)]

/-- Subtraction linearity of `iteratedCircleIntegralAt`. -/
theorem iteratedCircleIntegralAt_sub {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {F₁ F₂ : (Fin n → ℂ) → X}
    (hF₁ : ContinuousOn F₁ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (hF₂ : ContinuousOn F₂ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) :
    iteratedCircleIntegralAt c r (fun ζ ↦ F₁ ζ - F₂ ζ) =
      iteratedCircleIntegralAt c r F₁ - iteratedCircleIntegralAt c r F₂ := by
  have hneg : ContinuousOn (fun ζ ↦ (-1 : ℂ) • F₂ ζ)
      (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) := continuousOn_const.smul hF₂
  rw [show (fun ζ ↦ F₁ ζ - F₂ ζ) = fun ζ ↦ F₁ ζ + (-1 : ℂ) • F₂ ζ from
      funext fun _ ↦ by simp [sub_eq_add_neg],
    iteratedCircleIntegralAt_add c r hF₁ hneg,
    iteratedCircleIntegralAt_const_smul (-1 : ℂ) c r hF₂, neg_one_smul, sub_eq_add_neg]

/-- Scalar iterated circle integral of a product factors as a product of 1D circle integrals. -/
theorem iteratedCircleIntegralAt_prod_scalar {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {f : Fin n → ℂ → ℂ} (hf : ∀ i, ContinuousOn (f i) (Metric.sphere (c i) |r i|)) :
    iteratedCircleIntegralAt c r (fun ζ ↦ ∏ i, f i (ζ i)) =
      ∏ i : Fin n, ∮ z in C(c i, r i), f i z := by
  induction n with
  | zero => simp [iteratedCircleIntegralAt_zero]
  | succ n ih =>
    rw [iteratedCircleIntegralAt_succ, Fin.prod_univ_succ]
    have hprod : ∀ ζ₀, iteratedCircleIntegralAt (Fin.tail c) (Fin.tail r)
        (fun ζ' ↦ ∏ i, f i (Fin.cons ζ₀ ζ' i)) =
        f 0 ζ₀ * ∏ i : Fin n, ∮ z in C(Fin.tail c i, Fin.tail r i), f i.succ z := fun ζ₀ ↦ by
      have hcont : ContinuousOn (fun ζ' ↦ ∏ i : Fin n, f i.succ (ζ' i))
          (Set.pi Set.univ fun i ↦ Metric.sphere (Fin.tail c i) |Fin.tail r i|) :=
        continuousOn_finsetProd Finset.univ fun i _ ↦
          (hf i.succ).comp (continuous_apply i).continuousOn fun ζ' hζ' ↦ hζ' i (Set.mem_univ i)
      rw [show (fun ζ' ↦ ∏ i, f i (Fin.cons ζ₀ ζ' i)) =
          fun ζ' ↦ f 0 ζ₀ • ∏ i : Fin n, f i.succ (ζ' i) from
          funext fun _ ↦ by simp [Fin.prod_univ_succ],
        iteratedCircleIntegralAt_const_smul (f 0 ζ₀) _ _ hcont,
        ih (Fin.tail c) (Fin.tail r) (fun i ↦ hf i.succ)]; rfl
    have hcont_prod : ContinuousOn (fun ζ ↦ ∏ i, f i (ζ i))
        (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) :=
      continuousOn_finsetProd Finset.univ fun i _ ↦
        (hf i).comp (continuous_apply i).continuousOn fun ζ hζ ↦ hζ i (Set.mem_univ i)
    rw [LocallyConvex.lcsContourIntegral_congr_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap (c 0) (r 0))
        ((continuousOn_iteratedCircleIntegralAt_slice c r hcont_prod).mono
          (image_circleMap_subset_sphere _ _)) (fun ζ₀ _ ↦ hprod ζ₀),
      lcsContourIntegral_circleMap_complex ((hf 0).fun_mul continuousOn_const),
      show (fun ζ₀ ↦ f 0 ζ₀ * ∏ i, ∮ z in C(Fin.tail c i, Fin.tail r i), f i.succ z) =
        fun ζ₀ ↦ (∏ i : Fin n, ∮ z in C(Fin.tail c i, Fin.tail r i), f i.succ z) * f 0 ζ₀ from
        funext fun _ ↦ mul_comm _ _,
      circleIntegral.integral_const_mul, mul_comm]; rfl

private lemma continuousOn_deriv_param {Y : Type*} [TopologicalSpace Y] {U₀ : Set ℂ}
    (hU₀ : IsOpen U₀) {T' : Set Y} {G : ℂ × Y → X} (hG : ContinuousOn G (U₀ ×ˢ T'))
    (hG_diff : ∀ y ∈ T', DifferentiableOn ℂ (fun v ↦ G (v, y)) U₀) {u : ℂ} (hu : u ∈ U₀) :
    ContinuousOn (fun y ↦ deriv (fun v ↦ G (v, y)) u) T' := by
  obtain ⟨ρ, hρ, hcb⟩ := exists_half_closedBall_sub hU₀ hu
  have hK_cont : ContinuousOn (fun q : Y × (Fin 1 → ℂ) ↦ ((q.2 0 - u) ^ 2)⁻¹ • G (q.2 0, q.1))
      (T' ×ˢ Set.pi Set.univ fun _ : Fin 1 ↦ Metric.sphere u |ρ|) :=
    ((by fun_prop : Continuous fun q : Y × (Fin 1 → ℂ) ↦ (q.2 0 - u) ^ 2).continuousOn.fun_inv₀
      fun _ hq ↦ pow_ne_zero 2 (norm_pos_iff.1
        (by rw [sphere_dist_eq hρ (hq.2 0 (Set.mem_univ 0))]; exact hρ))).fun_smul
      ((hG.mono (Set.prod_mono (sphere_abs_subset_closedBall hρ hcb) Subset.rfl)).comp
        (((continuous_apply 0).comp continuous_snd).prodMk continuous_fst).continuousOn
        fun _ hq ↦ ⟨hq.2 0 (Set.mem_univ 0), hq.1⟩)
  refine ((continuousOn_iteratedCircleIntegralAt_param (Y := Y) (S₀ := T') (fun _ : Fin 1 ↦ u)
    (fun _ : Fin 1 ↦ ρ) hK_cont).const_smul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr fun y hy ↦ ?_
  have hd1 := iteratedComplexDeriv_eq_cauchy_1d_of_seqComplete hU₀ (hG_diff y hy)
    hρ hcb (Metric.mem_ball_self hρ) 1
  rw [iteratedComplexDeriv_eq_iterate_deriv, Function.iterate_one] at hd1
  simp [hd1, iteratedCircleIntegralAt_succ, iteratedCircleIntegralAt_zero]

private lemma hasDerivAt_circleIntegral_param_complex {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    (c : ℂ) (r : ℝ) {H : ℂ × ℂ → ℂ} (hH : ContinuousOn H (U₀ ×ˢ Metric.sphere c |r|))
    (hH_diff : ∀ ζ ∈ Metric.sphere c |r|, DifferentiableOn ℂ (fun u ↦ H (u, ζ)) U₀)
    {w : ℂ} (hw : w ∈ U₀) :
    HasDerivAt (fun x ↦ ∮ ζ in C(c, r), H (x, ζ))
      (∮ ζ in C(c, r), deriv (fun u ↦ H (u, ζ)) w) w := by
  obtain ⟨ρ, hρ, hcb⟩ := exists_half_closedBall_sub hU₀ hw
  obtain ⟨M, _, hpM⟩ := exists_seminorm_bound_on_compact
    ((isCompact_closedBall w ρ).prod (isCompact_sphere c |r|))
    (hH.mono (Set.prod_mono hcb Subset.rfl)) (normSeminorm ℂ ℂ) continuous_norm
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
  have hd_cont : Continuous (deriv (circleMap c r)) := by
    rw [show deriv (circleMap c r) = fun θ ↦ circleMap 0 r θ * Complex.I from
      funext (deriv_circleMap c r)]; fun_prop
  let F : ℂ → ℝ → ℂ := fun x θ ↦ deriv (circleMap c r) θ • H (x, circleMap c r θ)
  let F' : ℂ → ℝ → ℂ := fun x θ ↦
    deriv (circleMap c r) θ • deriv (fun u ↦ H (u, circleMap c r θ)) x
  have hF_cont : ∀ x ∈ U₀, Continuous (F x) := fun x hx ↦ hd_cont.smul
    (hH.comp_continuous (continuous_const.prodMk (continuous_circleMap c r))
      fun θ ↦ ⟨hx, circleMap_mem_sphere' c r θ⟩)
  have h_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball w (ρ / 2),
      ‖F' x θ‖ ≤ |r| * (2 * M / (ρ / 2)) := Eventually.of_forall fun θ x hx ↦ by
    have hbx : Metric.ball x (ρ / 2) ⊆ Metric.closedBall w ρ := fun y hy ↦
      Metric.mem_closedBall.2 ((dist_triangle y x w).trans (by
        rw [Metric.mem_ball] at hx hy; linarith))
    have hnf := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      ((hH_diff _ (circleMap_mem_sphere' c r θ)).mono (hbx.trans hcb)) (half_pos hρ)
      fun y hy ↦ hpM (y, circleMap c r θ) ⟨hbx hy, circleMap_mem_sphere' c r θ⟩
    dsimp only [F']
    rw [smul_eq_mul, norm_mul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero]
    exact mul_le_mul_of_nonneg_left (by
      rw [← fderiv_apply_one_eq_deriv]
      exact (ContinuousLinearMap.le_opNorm _ 1).trans (by simpa using hnf)) (abs_nonneg r)
  have h_diff : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball w (ρ / 2), HasDerivAt (F · θ) (F' x θ) x :=
    Eventually.of_forall fun θ x hx ↦
      ((hH_diff _ (circleMap_mem_sphere' c r θ)).differentiableAt (hU₀.mem_nhds
        (hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hρ.le) hx))))
        |>.hasDerivAt.const_smul (deriv (circleMap c r) θ))
  simpa only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w (half_pos hρ))
      (Filter.Eventually.mono (hU₀.mem_nhds hw) fun x hx ↦ (hF_cont x hx).aestronglyMeasurable)
      (((hF_cont w hw).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (hd_cont.smul ((continuousOn_deriv_param hU₀ hH hH_diff hw).comp_continuous
        (continuous_circleMap c r) (circleMap_mem_sphere' c r))).aestronglyMeasurable
      h_bound (integrable_const _) h_diff).2

private lemma hasDerivAt_iteratedCircleIntegralAt_param_complex {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    {n : ℕ} (c' : Fin n → ℂ) (r' : Fin n → ℝ) {g : ℂ × (Fin n → ℂ) → ℂ}
    (hg : ContinuousOn g (U₀ ×ˢ Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|))
    (hg_diff : ∀ ζ' ∈ Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|,
      DifferentiableOn ℂ (fun u ↦ g (u, ζ')) U₀)
    {w : ℂ} (hw : w ∈ U₀) :
    HasDerivAt (fun x ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ g (x, ζ')))
      (iteratedCircleIntegralAt c' r' (fun ζ' ↦ deriv (fun u ↦ g (u, ζ')) w)) w := by
  induction n generalizing w with
  | zero =>
    rw [show (fun x ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ g (x, ζ'))) =
        fun x ↦ g (x, Fin.elim0) from funext fun _ ↦ iteratedCircleIntegralAt_zero c' r' _,
      iteratedCircleIntegralAt_zero]
    exact ((hg_diff Fin.elim0 fun i _ ↦ Fin.elim0 i).differentiableAt
      (hU₀.mem_nhds hw)).hasDerivAt
  | succ n ih =>
    let K : Set ℂ := Metric.sphere (c' 0) |r' 0|
    let I₁ : ℂ × ℂ → ℂ := fun q ↦
      iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r') (fun ζ' ↦ g (q.1, Fin.cons q.2 ζ'))
    have hI₁_cont : ContinuousOn I₁ (U₀ ×ˢ K) :=
      continuousOn_iteratedCircleIntegralAt_param (Fin.tail c') (Fin.tail r')
        (hg.comp (continuous_fst.fst.prodMk
          (continuous_finCons _ _ continuous_fst.snd continuous_snd)).continuousOn
          fun ⟨_, _⟩ ⟨⟨hu, hζ₀⟩, hζ'⟩ ↦ ⟨hu, mem_pi_sphere_cons hζ₀ hζ'⟩)
    have hI₁_at : ∀ ζ₀ ∈ K, ∀ u ∈ U₀, HasDerivAt (fun v ↦ I₁ (v, ζ₀))
        (iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r')
          (fun ζ' ↦ deriv (fun v ↦ g (v, Fin.cons ζ₀ ζ')) u)) u := fun ζ₀ hζ₀ u hu ↦
      ih (Fin.tail c') (Fin.tail r')
        (hg.comp (continuous_fst.prodMk
          (continuous_finCons _ _ continuous_const continuous_snd)).continuousOn
          fun ⟨_, _⟩ ⟨hv, hζ'⟩ ↦ ⟨hv, mem_pi_sphere_cons hζ₀ hζ'⟩)
        (fun ζ' hζ' ↦ hg_diff (Fin.cons ζ₀ ζ') (mem_pi_sphere_cons hζ₀ hζ')) hu
    have h1d := hasDerivAt_circleIntegral_param_complex hU₀ (c' 0) (r' 0) hI₁_cont
      (fun ζ₀ hζ₀ u hu ↦ (hI₁_at ζ₀ hζ₀ u hu).differentiableAt.differentiableWithinAt) hw
    have heq : (fun x ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ g (x, ζ'))) =ᶠ[𝓝 w]
        fun x ↦ ∮ ζ₀ in C(c' 0, r' 0), I₁ (x, ζ₀) :=
      Filter.eventuallyEq_of_mem (hU₀.mem_nhds hw) fun _ hx ↦ by
        rw [iteratedCircleIntegralAt_succ]
        exact lcsContourIntegral_circleMap_complex
          (hI₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hζ ↦ ⟨hx, hζ⟩)
    have hderiv_eq : (∮ ζ₀ in C(c' 0, r' 0), deriv (fun u ↦ I₁ (u, ζ₀)) w) =
        iteratedCircleIntegralAt c' r' (fun ζ' ↦ deriv (fun u ↦ g (u, ζ')) w) := by
      rw [iteratedCircleIntegralAt_succ, lcsContourIntegral_circleMap_complex
        (continuousOn_iteratedCircleIntegralAt_slice (X := ℂ) c' r'
          (continuousOn_deriv_param hU₀ hg hg_diff hw))]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp only
      rw [(hI₁_at (circleMap (c' 0) (r' 0) θ) (circleMap_mem_sphere' _ _ θ) w hw).deriv]
    exact hderiv_eq ▸ h1d.congr_of_eventuallyEq heq

/-- Differentiation under an iterated circle integral when the integrand is jointly continuous and
complex differentiable in the parameter on an open set `U₀ ⊆ ℂ`. -/
theorem hasDerivAt_iteratedCircleIntegralAt_param {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    {n : ℕ} (c' : Fin n → ℂ) (r' : Fin n → ℝ) {G : ℂ × (Fin n → ℂ) → X}
    (hG : ContinuousOn G (U₀ ×ˢ Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|))
    (hG_diff : ∀ ζ' ∈ Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|,
      DifferentiableOn ℂ (fun u ↦ G (u, ζ')) U₀)
    {w : ℂ} (hw : w ∈ U₀) :
    HasDerivAt (fun x ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ G (x, ζ')))
      (iteratedCircleIntegralAt c' r' (fun ζ' ↦ deriv (fun u ↦ G (u, ζ')) w)) w := by
  let I : ℂ → X := fun x ↦ iteratedCircleIntegralAt c' r' (fun ζ' ↦ G (x, ζ'))
  have hℓ_at : ∀ (ℓ : StrongDual ℂ X) {u : ℂ}, u ∈ U₀ →
      HasDerivAt (fun x ↦ ℓ (I x))
        (iteratedCircleIntegralAt c' r' (fun ζ' ↦ deriv (fun v ↦ ℓ (G (v, ζ'))) u)) u :=
    fun ℓ u hu ↦ (hasDerivAt_iteratedCircleIntegralAt_param_complex hU₀ c' r'
      (ℓ.continuous.comp_continuousOn hG)
      (fun ζ' hζ' ↦ LocallyConvex.differentiableOn_clm_comp_of_isOpen ℓ hU₀ (hG_diff ζ' hζ'))
      hu).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU₀.mem_nhds hu) fun x hx ↦
        map_iteratedCircleIntegralAt c' r'
          (hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ hζ' ↦ ⟨hx, hζ'⟩) ℓ)
  have hI_diff : DifferentiableAt ℂ I w :=
    ((differentiableOn_iff_forall_strongDual_of_seqComplete hU₀).2 fun ℓ u hu ↦
      (hℓ_at ℓ hu).differentiableAt.differentiableWithinAt).differentiableAt (hU₀.mem_nhds hw)
  have hIw : HasDerivAt I (deriv I w) w := hI_diff.hasFDerivAt.hasDerivAt
  have heq_deriv : deriv I w =
      iteratedCircleIntegralAt c' r' (fun ζ' ↦ deriv (fun u ↦ G (u, ζ')) w) := by
    have hcont_deriv := continuousOn_deriv_param hU₀ hG hG_diff hw
    rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
    have hℓ_deriv : ContinuousOn (fun ζ' ↦ ℓ (deriv (fun u ↦ G (u, ζ')) w))
        (Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|) :=
      ℓ.continuous.comp_continuousOn hcont_deriv
    have hℓ_eq : EqOn (fun ζ' ↦ deriv (fun v ↦ ℓ (G (v, ζ'))) w)
        (fun ζ' ↦ ℓ (deriv (fun u ↦ G (u, ζ')) w))
        (Set.pi Set.univ fun i ↦ Metric.sphere (c' i) |r' i|) := fun ζ' hζ' ↦
      (LocallyConvex.map_deriv_of_differentiableAt ℓ
        ((hG_diff ζ' hζ').differentiableAt (hU₀.mem_nhds hw))).symm
    rw [LocallyConvex.map_deriv_of_differentiableAt ℓ hI_diff, (hℓ_at ℓ hw).deriv,
      map_iteratedCircleIntegralAt c' r' hcont_deriv ℓ]
    exact iteratedCircleIntegralAt_congr c' r' (hℓ_deriv.congr hℓ_eq) hℓ_eq
  exact heq_deriv ▸ hIw

/-- Dominated term-by-term iterated circle integration of a countable vector-valued series. -/
theorem iteratedCircleIntegralAt_tsum_of_norm_bound {ι : Type*} [Countable ι] {n : ℕ}
    (c : Fin n → ℂ) (r : Fin n → ℝ) {f : ι → (Fin n → ℂ) → X}
    (hf : ∀ i, ContinuousOn (f i) (Set.pi Set.univ fun j ↦ Metric.sphere (c j) |r j|))
    (hbound : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : ι → ℝ, Summable M ∧
      ∀ i, ∀ ζ ∈ Set.pi Set.univ fun j ↦ Metric.sphere (c j) |r j|, p (f i ζ) ≤ M i) :
    iteratedCircleIntegralAt c r (fun ζ ↦ ∑' i, f i ζ) =
      ∑' i, iteratedCircleIntegralAt c r (f i) := by
  have hscalar : ∀ {m : ℕ} (c' : Fin m → ℂ) (r' : Fin m → ℝ) (g : ι → (Fin m → ℂ) → ℂ)
      (M : ι → ℝ),
      (∀ i, ContinuousOn (g i) (Set.pi Set.univ fun j ↦ Metric.sphere (c' j) |r' j|)) →
      Summable M →
      (∀ i, ∀ ζ ∈ Set.pi Set.univ fun j ↦ Metric.sphere (c' j) |r' j|, ‖g i ζ‖ ≤ M i) →
      iteratedCircleIntegralAt c' r' (fun ζ ↦ ∑' i, g i ζ) =
        ∑' i, iteratedCircleIntegralAt c' r' (g i) := by
    intro m; induction m with
    | zero => intro c' r' g _ _ _ _; simp [iteratedCircleIntegralAt_zero]
    | succ m ih =>
      intro c' r' g M hg hM hbd
      have hslice_i : ∀ i, ContinuousOn (fun ζ₀ ↦
          iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r')
            (fun ζ' ↦ g i (Fin.cons ζ₀ ζ'))) (Metric.sphere (c' 0) |r' 0|) :=
        fun i ↦ continuousOn_iteratedCircleIntegralAt_slice (X := ℂ) c' r' (hg i)
      have hbd_i : ∀ i, ∀ ζ₀ ∈ Metric.sphere (c' 0) |r' 0|,
          ‖iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r')
            (fun ζ' ↦ g i (Fin.cons ζ₀ ζ'))‖ ≤
          (∏ j : Fin m, 2 * Real.pi * |Fin.tail r' j|) * M i := fun i ζ₀ hζ₀ ↦
        seminorm_iteratedCircleIntegralAt_le (Fin.tail c') (Fin.tail r')
          (continuousOn_finCons_tail c' r' (hg i) hζ₀) (normSeminorm ℂ ℂ) continuous_norm
          fun ζ' hζ' ↦ hbd i (Fin.cons ζ₀ ζ') (mem_pi_sphere_cons hζ₀ hζ')
      have hM_prod := hM.mul_left (∏ j : Fin m, 2 * Real.pi * |Fin.tail r' j|)
      have htsum_cont : ContinuousOn (fun ζ ↦ ∑' i, g i ζ)
          (Set.pi Set.univ fun j ↦ Metric.sphere (c' j) |r' j|) :=
        continuousOn_tsum hg hM fun i ζ hζ ↦ hbd i ζ hζ
      have heq_in : ∀ ζ₀ ∈ circleMap (c' 0) (r' 0) '' uIcc 0 (2 * Real.pi),
          iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r')
            (fun ζ' ↦ ∑' i, g i (Fin.cons ζ₀ ζ')) =
          ∑' i, iteratedCircleIntegralAt (Fin.tail c') (Fin.tail r')
            (fun ζ' ↦ g i (Fin.cons ζ₀ ζ')) := fun ζ₀ hζ₀ ↦
        ih (Fin.tail c') (Fin.tail r') (fun i ζ' ↦ g i (Fin.cons ζ₀ ζ')) M
          (fun i ↦ continuousOn_finCons_tail c' r' (hg i)
            (image_circleMap_subset_sphere _ _ hζ₀))
          hM fun i ζ' hζ' ↦ hbd i (Fin.cons ζ₀ ζ')
            (mem_pi_sphere_cons (image_circleMap_subset_sphere _ _ hζ₀) hζ')
      rw [iteratedCircleIntegralAt_succ, LocallyConvex.lcsContourIntegral_congr_of_seqComplete
          (LocallyConvex.isPiecewiseC1On_circleMap _ _)
          ((continuousOn_iteratedCircleIntegralAt_slice (X := ℂ) c' r' htsum_cont).mono
            (image_circleMap_subset_sphere _ _)) heq_in,
        lcsContourIntegral_circleMap_complex (continuousOn_tsum hslice_i hM_prod hbd_i),
        Complex.circleIntegral_tsum_of_norm_bound hslice_i hbd_i hM_prod]
      refine tsum_congr fun i ↦ ?_
      rw [iteratedCircleIntegralAt_succ, lcsContourIntegral_circleMap_complex (hslice_i i)]
  have hS_tsum : ContinuousOn (fun ζ ↦ ∑' i, f i ζ)
      (Set.pi Set.univ fun j ↦ Metric.sphere (c j) |r j|) :=
    continuousOn_tsum_of_seminorm_bound hf hbound
  have hS_summ : ∀ ζ ∈ Set.pi Set.univ fun j ↦ Metric.sphere (c j) |r j|,
      Summable fun i ↦ f i ζ := fun ζ hζ ↦
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      let ⟨M, hM, hbd⟩ := hbound p hp
      Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _) (fun i ↦ hbd i ζ hζ) hM
  have hint_summ : Summable fun i ↦ iteratedCircleIntegralAt c r (f i) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      let ⟨M, hM, hbd⟩ := hbound p hp
      Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _)
        (fun i ↦ seminorm_iteratedCircleIntegralAt_le c r (hf i) p hp (hbd i))
        (hM.mul_left _)
  rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
  obtain ⟨Mℓ, hMℓ, hbdℓ⟩ := hbound ((normSeminorm ℂ ℂ).comp ℓ.toLinearMap)
    (continuous_norm.comp ℓ.continuous)
  have hℓ_tsum : ContinuousOn (fun ζ ↦ ℓ (∑' i, f i ζ))
      (Set.pi Set.univ fun j ↦ Metric.sphere (c j) |r j|) :=
    ℓ.continuous.comp_continuousOn hS_tsum
  have hℓ_eq : EqOn (fun ζ ↦ ℓ (∑' i, f i ζ)) (fun ζ ↦ ∑' i, ℓ (f i ζ))
      (Set.pi Set.univ fun j ↦ Metric.sphere (c j) |r j|) := fun ζ hζ ↦
    ((hS_summ ζ hζ).hasSum.map ℓ ℓ.continuous).tsum_eq.symm
  rw [map_iteratedCircleIntegralAt c r hS_tsum ℓ,
    iteratedCircleIntegralAt_congr c r hℓ_tsum hℓ_eq,
    hscalar c r (fun i ζ ↦ ℓ (f i ζ)) Mℓ (fun i ↦ ℓ.continuous.comp_continuousOn (hf i)) hMℓ
      hbdℓ,
    (hint_summ.hasSum.map ℓ ℓ.continuous).tsum_eq.symm]
  exact tsum_congr fun i ↦ (map_iteratedCircleIntegralAt c r (hf i) ℓ).symm

end IteratedCircleIntegral

end Papers.arxiv_2602_13381
