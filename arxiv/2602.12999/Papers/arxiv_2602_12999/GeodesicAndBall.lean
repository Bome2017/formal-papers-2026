module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Geodesic Distance Properties and Euclidean Comparison on $C^1$ Submanifolds

This module formalizes intrinsic geodesic distance properties and Lemma 4.3
(`lem_distance_geodesique_norme_rn`) of Borrelli–Follet–Thibert (*Submanifolds of class
$C^{1,\alpha}$ and sets with positive $\mu$-reach*, arXiv:2602.12999v1) under standard Lean
axioms. Lemma 4.4 is formalized in `GeodesicHolder` and `GeodesicHolderCounterexample`, and
Lemma 4.8 is formalized in `BallIntersection`.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Section 1: Geodesic Distance Properties and Lemma 4.3 -/

section GeodesicDistance

variable {n : ℕ}

private lemma geodesicDist_le_of_path {M : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M)
    (h0 : γ 0 = x) (h1 : γ 1 = y) :
    geodesicDist M x y ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) := by
  rw [geodesicDist_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨γ, hγ, hmem, h0, h1, rfl⟩

private lemma integral_norm_deriv_eq_derivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ : ℝ → E) :
    ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ = ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hne1] with t ht hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]

/-- The geodesic distance from any point of $M$ to itself vanishes. -/
theorem geodesicDist_self {M : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M) :
    geodesicDist M x x = 0 := by
  refine le_antisymm ?_ bot_le
  have h := geodesicDist_le_of_path (M := M) (γ := fun _ ↦ x) contDiffOn_const
    (fun _ _ ↦ hx) rfl rfl
  simpa using h

/-- The geodesic distance on $M$ is symmetric. -/
theorem geodesicDist_symm {M : Set (EuclideanSpace ℝ (Fin n))}
    (x y : EuclideanSpace ℝ (Fin n)) :
    geodesicDist M x y = geodesicDist M y x := by
  suffices hle : ∀ a b, geodesicDist M a b ≤ geodesicDist M b a from
    le_antisymm (hle x y) (hle y x)
  intro a b
  rw [geodesicDist_def, geodesicDist_def]
  refine le_sInf fun L hL ↦ ?_
  rcases hL with ⟨γ, hγ, hmem, h0, h1, rfl⟩
  let γ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (1 - t)
  have hmap : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγ' : ContDiffOn ℝ 1 γ' (Icc 0 1) :=
    hγ.comp (contDiffOn_const.sub contDiffOn_id) hmap
  have hlen : ∫ t in (0 : ℝ)..1, ‖deriv γ' t‖ = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
    have hcongr : ∫ t in (0 : ℝ)..1, ‖deriv γ' t‖ = ∫ t in (0 : ℝ)..1, ‖deriv γ (1 - t)‖ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne1] with t ht hmem'
      rw [Set.uIoc_of_le zero_le_one] at hmem'
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem'.1, lt_of_le_of_ne hmem'.2 ht⟩
      have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht_oo.2], by linarith [ht_oo.1]⟩
      have hdiff : DifferentiableAt ℝ γ (1 - t) :=
        (hγ.differentiableOn one_ne_zero (1 - t) (Ioo_subset_Icc_self h1t)).differentiableAt
          (Icc_mem_nhds h1t.1 h1t.2)
      have hd : HasDerivAt γ' (-(deriv γ (1 - t))) t := by
        have hcomp := HasDerivAt.scomp t hdiff.hasDerivAt
          ((hasDerivAt_id' t).const_sub (1 : ℝ))
        rw [neg_one_smul] at hcomp
        exact hcomp
      rw [hd.deriv, norm_neg]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ ‖deriv γ u‖) (1 : ℝ)]
    norm_num
  have hγ'0 : γ' 0 = a := by dsimp [γ']; rw [sub_zero]; exact h1
  have hγ'1 : γ' 1 = b := by dsimp [γ']; rw [sub_self]; exact h0
  have hle' := geodesicDist_le_of_path (M := M) (γ := γ') hγ'
    (fun t ht ↦ hmem (1 - t) (hmap ht)) hγ'0 hγ'1
  rw [geodesicDist_def] at hle'
  rw [← hlen]
  exact hle'

/-- Smooth monotone reparametrization $s(t) = 3t^2 - 2t^3$ on $[0, 1]$ with vanishing endpoint
derivatives, used to concatenate $C^1$ paths without losing $C^1$ regularity or arc length. -/
private def smoothStep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

private lemma smoothStep_deriv (t : ℝ) :
    HasDerivAt smoothStep (6 * t * (1 - t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * t ^ (3 - 1))) t :=
    (hasDerivAt_pow 3 t).const_mul 2
  have h3 : HasDerivAt smoothStep (3 * (2 * t ^ (2 - 1)) - 2 * (3 * t ^ (3 - 1))) t := h1.sub h2
  rw [show 3 * (2 * t ^ (2 - 1)) - 2 * (3 * t ^ (3 - 1)) = 6 * t * (1 - t) by ring] at h3
  exact h3

private lemma smoothStep_mapsTo : MapsTo smoothStep (Icc 0 1) (Icc 0 1) := by
  intro t ht
  constructor
  · have : smoothStep t = t ^ 2 * (3 - 2 * t) := by unfold smoothStep; ring
    rw [this]
    exact mul_nonneg (sq_nonneg t) (by linarith [ht.2])
  · have : 1 - smoothStep t = (1 - t) ^ 2 * (1 + 2 * t) := by unfold smoothStep; ring
    have hnn : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) :=
      mul_nonneg (sq_nonneg _) (by linarith [ht.1])
    linarith

private lemma continuous_smoothStep : Continuous smoothStep := by
  unfold smoothStep
  fun_prop

private lemma smoothStep_mul2_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ smoothStep (2 * u)) (2 * (6 * (2 * t) * (1 - 2 * t))) t := by
  have h := (smoothStep_deriv (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  rw [show 6 * (2 * t) * (1 - 2 * t) * (2 * 1) = 2 * (6 * (2 * t) * (1 - 2 * t)) by ring] at h
  exact h

private lemma smoothStep_mul2_sub1_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ smoothStep (2 * u - 1))
      (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) t := by
  have h := (smoothStep_deriv (2 * t - 1)).comp t
    (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (1 : ℝ)))
  rw [show 6 * (2 * t - 1) * (1 - (2 * t - 1)) * (2 * 1 - 0) =
    2 * (6 * (2 * t - 1) * (1 - (2 * t - 1))) by ring] at h
  exact h

/-- The geodesic distance satisfies the triangle inequality. -/
theorem geodesicDist_triangle {M : Set (EuclideanSpace ℝ (Fin n))}
    (x y z : EuclideanSpace ℝ (Fin n)) :
    geodesicDist M x z ≤ geodesicDist M x y + geodesicDist M y z := by
  by_cases hxy : geodesicDist M x y = ⊤
  · simp [hxy]
  by_cases hyz : geodesicDist M y z = ⊤
  · simp [hyz]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  have hlt1 : geodesicDist M x y < geodesicDist M x y + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hxy hε2.ne'
  have hlt2 : geodesicDist M y z < geodesicDist M y z + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hyz hε2.ne'
  rw [geodesicDist_def, sInf_lt_iff] at hlt1 hlt2
  rcases hlt1 with ⟨L₁, ⟨γ₁, hγ₁, hmem₁, h10, h11, rfl⟩, hL₁⟩
  rcases hlt2 with ⟨L₂, ⟨γ₂, hγ₂, hmem₂, h20, h21, rfl⟩, hL₂⟩
  rw [← geodesicDist_def] at hL₁ hL₂
  let s' : ℝ → ℝ := fun t ↦ 6 * t * (1 - t)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if t ≤ 1 / 2 then γ₁ (smoothStep (2 * t)) else γ₂ (smoothStep (2 * t - 1))
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if t ≤ 1 / 2 then (2 * s' (2 * t)) • derivWithin γ₁ (Icc 0 1) (smoothStep (2 * t))
    else (2 * s' (2 * t - 1)) • derivWithin γ₂ (Icc 0 1) (smoothStep (2 * t - 1))
  have hmap1 : MapsTo (fun t : ℝ ↦ smoothStep (2 * t)) (Icc 0 (1 / 2)) (Icc 0 1) :=
    fun t ht ↦ smoothStep_mapsTo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap2 : MapsTo (fun t : ℝ ↦ smoothStep (2 * t - 1)) (Icc (1 / 2) 1) (Icc 0 1) :=
    fun t ht ↦ smoothStep_mapsTo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun u ↦ γ₁ (smoothStep (2 * u)))
        ((2 * s' (2 * t)) • derivWithin γ₁ (Icc 0 1) (smoothStep (2 * t))) (Icc 0 (1 / 2)) t := by
    intro t ht
    have hdiff :=
      (hγ₁.differentiableOn one_ne_zero (smoothStep (2 * t)) (hmap1 ht)).hasDerivWithinAt
    exact HasDerivWithinAt.scomp t hdiff (smoothStep_mul2_deriv t).hasDerivWithinAt hmap1
  have hd2 : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ γ₂ (smoothStep (2 * u - 1)))
        ((2 * s' (2 * t - 1)) • derivWithin γ₂ (Icc 0 1) (smoothStep (2 * t - 1)))
        (Icc (1 / 2) 1) t := by
    intro t ht
    have hdiff :=
      (hγ₂.differentiableOn one_ne_zero (smoothStep (2 * t - 1)) (hmap2 ht)).hasDerivWithinAt
    exact HasDerivWithinAt.scomp t hdiff (smoothStep_mul2_sub1_deriv t).hasDerivWithinAt hmap2
  have hγ_eq1 : EqOn γ (fun u ↦ γ₁ (smoothStep (2 * u))) (Icc 0 (1 / 2)) := fun u hu ↦ by
    dsimp only [γ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h
  have hγ_eq2 : EqOn γ (fun u ↦ γ₂ (smoothStep (2 * u - 1))) (Icc (1 / 2) 1) := by
    intro u hu
    by_cases hle : u ≤ 1 / 2
    · have hu_eq : u = 1 / 2 := le_antisymm hle hu.1
      subst hu_eq
      have h1 : smoothStep (2 * (1 / 2 : ℝ)) = 1 := by unfold smoothStep; norm_num
      have h0 : smoothStep (2 * (1 / 2 : ℝ) - 1) = 0 := by unfold smoothStep; norm_num
      dsimp only [γ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), h1, h0, h11, h20]
    · dsimp only [γ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
  have hderiv_γ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (g t) (Icc 0 1) t := by
    intro t ht
    rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
    · have h1 := (hd1 t ⟨ht.1, hlt.le⟩).congr hγ_eq1 (hγ_eq1 ⟨ht.1, hlt.le⟩)
      have hnhds : Icc (0 : ℝ) (1 / 2) ∈ 𝓝[Icc (0 : ℝ) 1] t := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (1 / 2), isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
      have hg_eq : g t = (2 * s' (2 * t)) • derivWithin γ₁ (Icc 0 1) (smoothStep (2 * t)) := by
        dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      rw [hg_eq]
      exact h1.mono_of_mem_nhdsWithin hnhds
    · have hleft : HasDerivWithinAt γ 0 (Icc 0 (1 / 2)) (1 / 2) := by
        have h := (hd1 (1 / 2) ⟨by norm_num, le_rfl⟩).congr hγ_eq1 (hγ_eq1 ⟨by norm_num, le_rfl⟩)
        simpa [s'] using h
      have hright : HasDerivWithinAt γ 0 (Icc (1 / 2) 1) (1 / 2) := by
        have h := (hd2 (1 / 2) ⟨le_rfl, by norm_num⟩).congr hγ_eq2 (hγ_eq2 ⟨le_rfl, by norm_num⟩)
        simpa [s'] using h
      have hunion : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      have h := hleft.union hright
      rw [hunion] at h
      have hg_eq : g (1 / 2) = 0 := by
        dsimp only [g, s']; split_ifs <;> norm_num
      rw [hg_eq]
      exact h
    · have h2 := (hd2 t ⟨hgt.le, ht.2⟩).congr hγ_eq2 (hγ_eq2 ⟨hgt.le, ht.2⟩)
      have hnhds : Icc (1 / 2 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] t := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi (1 / 2), isOpen_Ioi, hgt, fun u hu ↦ ⟨hu.1.le, hu.2.2⟩⟩
      have hg_eq : g t =
          (2 * s' (2 * t - 1)) • derivWithin γ₂ (Icc 0 1) (smoothStep (2 * t - 1)) := by
        dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
      rw [hg_eq]
      exact h2.mono_of_mem_nhdsWithin hnhds
  have hdw_eq : EqOn (derivWithin γ (Icc 0 1)) g (Icc 0 1) := fun t ht ↦
    (hderiv_γ t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hcd1 : ContinuousOn (fun t ↦ derivWithin γ₁ (Icc 0 1) (smoothStep (2 * t)))
        (Icc 0 (1 / 2)) :=
      (hγ₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp
        (continuous_smoothStep.comp (continuous_const.mul continuous_id)).continuousOn hmap1
    have hs1 : Continuous (fun t : ℝ ↦ 2 * s' (2 * t)) := by
      dsimp only [s']; fun_prop
    have hc1 : ContinuousOn (fun t ↦ (2 * s' (2 * t)) •
        derivWithin γ₁ (Icc 0 1) (smoothStep (2 * t))) (Icc 0 (1 / 2)) :=
      hs1.continuousOn.smul hcd1
    have hcd2 : ContinuousOn (fun t ↦ derivWithin γ₂ (Icc 0 1) (smoothStep (2 * t - 1)))
        (Icc (1 / 2) 1) :=
      (hγ₂.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp
        (continuous_smoothStep.comp
          ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn hmap2
    have hs2 : Continuous (fun t : ℝ ↦ 2 * s' (2 * t - 1)) := by
      dsimp only [s']; fun_prop
    have hc2 : ContinuousOn (fun t ↦ (2 * s' (2 * t - 1)) •
        derivWithin γ₂ (Icc 0 1) (smoothStep (2 * t - 1))) (Icc (1 / 2) 1) :=
      hs2.continuousOn.smul hcd2
    have hg1 : ContinuousOn g (Icc 0 (1 / 2)) :=
      hc1.congr fun t ht ↦ by
        dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have hg2 : ContinuousOn g (Icc (1 / 2) 1) := hc2.congr fun t ht ↦ by
      by_cases hle : t ≤ 1 / 2
      · have : t = 1 / 2 := le_antisymm hle ht.1
        subst this; simp [g, s']
      · dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
    have hunion : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [← hunion]
    exact hg1.union_of_isClosed hg2 isClosed_Icc isClosed_Icc
  have hγ_cd : ContDiffOn ℝ 1 γ (Icc 0 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun t ht ↦ (hderiv_γ t ht).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact hg_cont.congr hdw_eq
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · rw [show γ t = γ₁ (smoothStep (2 * t)) by
        dsimp only [γ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact hmem₁ _ (hmap1 ⟨ht.1, hle⟩)
    · rw [show γ t = γ₂ (smoothStep (2 * t - 1)) by
        dsimp only [γ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact hmem₂ _ (hmap2 ⟨(not_le.mp hle).le, ht.2⟩)
  have hlen : ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ =
      (∫ t in (0 : ℝ)..1, ‖deriv γ₁ t‖) + (∫ t in (0 : ℝ)..1, ‖deriv γ₂ t‖) := by
    rw [integral_norm_deriv_eq_derivWithin γ, integral_norm_deriv_eq_derivWithin γ₁,
      integral_norm_deriv_eq_derivWithin γ₂]
    have hcongr : ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ = ∫ t in (0 : ℝ)..1, ‖g t‖ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [hdw_eq ht]
    rw [hcongr]
    have hint1 : IntervalIntegrable (fun t ↦ ‖g t‖) MeasureTheory.volume 0 (1 / 2) :=
      (hg_cont.norm.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num)
    have hint2 : IntervalIntegrable (fun t ↦ ‖g t‖) MeasureTheory.volume (1 / 2) 1 :=
      (hg_cont.norm.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart1 : ∫ t in (0 : ℝ)..(1 / 2), ‖g t‖ =
        ∫ u in (0 : ℝ)..1, ‖derivWithin γ₁ (Icc 0 1) u‖ := by
      have hcg : ∫ t in (0 : ℝ)..(1 / 2), ‖g t‖ =
          ∫ t in (0 : ℝ)..(1 / 2),
            ‖derivWithin γ₁ (Icc 0 1) (smoothStep (2 * t))‖ * (2 * s' (2 * t)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        simp only [g, ht.2, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        have hnn : 0 ≤ 2 * s' (2 * t) := by
          simp only [s']; nlinarith [ht.1, ht.2]
        rw [abs_of_nonneg hnn, mul_comm]
      rw [hcg]
      have hsub := intervalIntegral.integral_comp_mul_deriv''
        (f := fun t ↦ smoothStep (2 * t)) (f' := fun t ↦ 2 * s' (2 * t))
        (g := fun u ↦ ‖derivWithin γ₁ (Icc 0 1) u‖)
        (a := 0) (b := 1 / 2)
        ((continuous_smoothStep.comp (continuous_const.mul continuous_id)).continuousOn)
        (fun t _ ↦ (smoothStep_mul2_deriv t).hasDerivWithinAt)
        (Continuous.continuousOn (by fun_prop))
        ((hγ₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm.mono
          (by rintro _ ⟨t, ht, rfl⟩; rw [Set.uIcc_of_le (by norm_num)] at ht; exact hmap1 ht))
      have h0 : smoothStep (2 * (0 : ℝ)) = 0 := by unfold smoothStep; norm_num
      have h1 : smoothStep (2 * (1 / 2 : ℝ)) = 1 := by unfold smoothStep; norm_num
      rw [h0, h1] at hsub
      exact hsub
    have hpart2 : ∫ t in (1 / 2 : ℝ)..1, ‖g t‖ =
        ∫ u in (0 : ℝ)..1, ‖derivWithin γ₂ (Icc 0 1) u‖ := by
      have hcg : ∫ t in (1 / 2 : ℝ)..1, ‖g t‖ =
          ∫ t in (1 / 2 : ℝ)..1,
            ‖derivWithin γ₂ (Icc 0 1) (smoothStep (2 * t - 1))‖ * (2 * s' (2 * t - 1)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        by_cases hle : t ≤ 1 / 2
        · have : t = 1 / 2 := le_antisymm hle ht.1
          subst this; simp [g, s']
        · simp only [g, hle, ↓reduceIte, norm_smul, Real.norm_eq_abs]
          have hnn : 0 ≤ 2 * s' (2 * t - 1) := by
            simp only [s']; nlinarith [ht.1, ht.2]
          rw [abs_of_nonneg hnn, mul_comm]
      rw [hcg]
      have hsub := intervalIntegral.integral_comp_mul_deriv''
        (f := fun t ↦ smoothStep (2 * t - 1)) (f' := fun t ↦ 2 * s' (2 * t - 1))
        (g := fun u ↦ ‖derivWithin γ₂ (Icc 0 1) u‖)
        (a := 1 / 2) (b := 1)
        ((continuous_smoothStep.comp
          ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn)
        (fun t _ ↦ (smoothStep_mul2_sub1_deriv t).hasDerivWithinAt)
        (Continuous.continuousOn (by fun_prop))
        ((hγ₂.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm.mono
          (by rintro _ ⟨t, ht, rfl⟩; rw [Set.uIcc_of_le (by norm_num)] at ht; exact hmap2 ht))
      have h0 : smoothStep (2 * (1 / 2 : ℝ) - 1) = 0 := by unfold smoothStep; norm_num
      have h1 : smoothStep (2 * (1 : ℝ) - 1) = 1 := by unfold smoothStep; norm_num
      rw [h0, h1] at hsub
      exact hsub
    rw [hpart1, hpart2]
  have hγ0 : γ 0 = x := by
    have h0 : smoothStep (2 * (0 : ℝ)) = 0 := by unfold smoothStep; norm_num
    dsimp only [γ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h), h0, h10]
  have hγ1 : γ 1 = z := by
    have h1 : smoothStep (2 * (1 : ℝ) - 1) = 1 := by unfold smoothStep; norm_num
    dsimp only [γ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)), h1, h21]
  have hle_γ := geodesicDist_le_of_path hγ_cd hγ_mem hγ0 hγ1
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ₁ t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hnn2 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ₂ t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  calc geodesicDist M x z
      ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) := hle_γ
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ₁ t‖) +
          ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ₂ t‖) := by
        rw [hlen, ENNReal.ofReal_add hnn1 hnn2]
    _ ≤ (geodesicDist M x y + (ε : ℝ≥0∞) / 2) + (geodesicDist M y z + (ε : ℝ≥0∞) / 2) :=
        add_le_add hL₁.le hL₂.le
    _ = geodesicDist M x y + geodesicDist M y z + (ε : ℝ≥0∞) := by
        rw [add_assoc, ← add_assoc ((ε : ℝ≥0∞) / 2), add_comm ((ε : ℝ≥0∞) / 2) (geodesicDist M y z),
          add_assoc (geodesicDist M y z), ENNReal.add_halves, ← add_assoc]

private lemma local_geodesicDist_bound {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1SubmanifoldWithBoundary d M) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    ∃ ε > 0, ∃ K > 0, ∀ x ∈ M ∩ ball p ε, ∀ y ∈ M ∩ ball p ε,
      geodesicDist M x y ≤ ENNReal.ofReal (K * ‖x - y‖) := by
  obtain ⟨_, hcharts⟩ := (isC1SubmanifoldWithBoundary_def d M).mp hM
  obtain ⟨e, hpe, he, hesymm, hkind⟩ := hcharts p hp
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hpe)
  have hcb_target : closedBall (e p) (δ / 2) ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hcont_symm : ContinuousOn (fun w ↦ ‖fderiv ℝ e.symm w‖) (closedBall (e p) (δ / 2)) :=
    ((hesymm.continuousOn_fderiv_of_isOpen e.open_target le_rfl).mono hcb_target).norm
  obtain ⟨w₂, _, hw₂_max⟩ := (isCompact_closedBall (e p) (δ / 2)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hcont_symm
  set C₂ : ℝ := ‖fderiv ℝ e.symm w₂‖
  have hC₂_nn : 0 ≤ C₂ := norm_nonneg _
  have hopen_pre : IsOpen (e.source ∩ e ⁻¹' ball (e p) (δ / 2)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hopen_pre p
    ⟨hpe, Metric.mem_ball_self (half_pos hδ_pos)⟩
  set ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hcb_source : closedBall p ε ⊆ e.source ∩ e ⁻¹' ball (e p) (δ / 2) :=
    (closedBall_subset_ball (half_lt_self hε₀_pos)).trans hε₀_sub
  have hcont_e : ContinuousOn (fun z ↦ ‖fderiv ℝ e z‖) (closedBall p ε) :=
    ((he.continuousOn_fderiv_of_isOpen e.open_source le_rfl).mono
      (hcb_source.trans inter_subset_left)).norm
  obtain ⟨w₁, _, hw₁_max⟩ := (isCompact_closedBall p ε).exists_isMaxOn
    (nonempty_closedBall.mpr hε_pos.le) hcont_e
  set C₁ : ℝ := ‖fderiv ℝ e w₁‖
  have hC₁_nn : 0 ≤ C₁ := norm_nonneg _
  refine ⟨ε, hε_pos, max (C₁ * C₂) 1, by positivity, fun x hx y hy ↦ ?_⟩
  have hx_cb : x ∈ closedBall p ε := ball_subset_closedBall hx.2
  have hy_cb : y ∈ closedBall p ε := ball_subset_closedBall hy.2
  have hx_src : x ∈ e.source := (hcb_source hx_cb).1
  have hy_src : y ∈ e.source := (hcb_source hy_cb).1
  have hx_ball : e x ∈ ball (e p) (δ / 2) := (hcb_source hx_cb).2
  have hy_ball : e y ∈ ball (e p) (δ / 2) := (hcb_source hy_cb).2
  let w : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) :=
    fun t ↦ (1 - t) • e x + t • e y
  have hw_ball : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ ball (e p) (δ / 2) := fun t ht ↦
    convex_ball (e p) (δ / 2) hx_ball hy_ball (by linarith [ht.2]) ht.1 (by ring)
  have hw_cb : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ closedBall (e p) (δ / 2) := fun t ht ↦
    ball_subset_closedBall (hw_ball t ht)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm (w t)
  have hγ_cd : ContDiffOn ℝ 1 γ (Icc 0 1) := by
    have hw_cd : ContDiffOn ℝ 1 w (Icc 0 1) :=
      ((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const).add
        (contDiffOn_id.smul contDiffOn_const)
    exact hesymm.comp hw_cd fun t ht ↦ hcb_target (hw_cb t ht)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M := by
    intro t ht
    have hwt : w t ∈ e.target := hcb_target (hw_cb t ht)
    have hsrc : γ t ∈ e.source := e.map_target hwt
    have hrt : e (γ t) = w t := e.right_inv hwt
    rcases hkind with hint | ⟨i, _, hbdry⟩
    · rw [hint _ hsrc, hrt]
      have hx2 : (e x).2 = 0 := (hint x hx_src).mp hx.1
      have hy2 : (e y).2 = 0 := (hint y hy_src).mp hy.1
      simp [w, hx2, hy2]
    · rw [hbdry _ hsrc, hrt]
      have hx' := (hbdry x hx_src).mp hx.1
      have hy' := (hbdry y hy_src).mp hy.1
      refine ⟨by simp [w, hx'.1, hy'.1], ?_⟩
      change 0 ≤ (1 - t) * (e x).1 i + t * (e y).1 i
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) hx'.2) (mul_nonneg ht.1 hy'.2)
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ C₂ * ‖e y - e x‖ := by
    intro t ht
    have hwt : w t ∈ e.target := hcb_target (hw_cb t ht)
    have hsymm_diff : HasFDerivAt e.symm (fderiv ℝ e.symm (w t)) (w t) :=
      ((hesymm.differentiableOn one_ne_zero (w t) hwt).differentiableAt
        (e.open_target.mem_nhds hwt)).hasFDerivAt
    have hw_diff : HasDerivAt w (e y - e x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • e x) (((0 : ℝ) - 1) • e x) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (e x)
      have h2 : HasDerivAt (fun s : ℝ ↦ s • e y) ((1 : ℝ) • e y) t :=
        (hasDerivAt_id t).smul_const (e y)
      convert h1.add h2 using 1
      simp [sub_eq_add_neg, add_comm]
    have hd : HasDerivAt γ (fderiv ℝ e.symm (w t) (e y - e x)) t :=
      hsymm_diff.comp_hasDerivAt t hw_diff
    rw [hd.deriv]
    calc ‖fderiv ℝ e.symm (w t) (e y - e x)‖
        ≤ ‖fderiv ℝ e.symm (w t)‖ * ‖e y - e x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₂ * ‖e y - e x‖ :=
          mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hw₂_max (w t) (hw_cb t ht)) (norm_nonneg _)
  have hlen : ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ ≤ C₂ * ‖e y - e x‖ := by
    have hcongr : ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ ≤
        ∫ t in (0 : ℝ)..1, C₂ * ‖e y - e x‖ :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hγ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
          le_rfl).norm.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_const (c := C₂ * ‖e y - e x‖))
        (fun t ht ↦ ?_)
    · rw [← integral_norm_deriv_eq_derivWithin γ] at hcongr
      simpa using hcongr
    · rw [← show deriv γ t = derivWithin γ (Icc 0 1) t from by
        have hwt : w t ∈ e.target := hcb_target (hw_cb t ht)
        have hd : DifferentiableAt ℝ γ t :=
          ((hesymm.differentiableOn one_ne_zero (w t) hwt).differentiableAt
            (e.open_target.mem_nhds hwt)).comp t
            ((((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id (x := t))).smul
              (differentiableAt_const _)).add
              ((differentiableAt_id (x := t)).smul (differentiableAt_const _)))
        exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc zero_lt_one) t ht)).symm]
      exact hγ_deriv t ht
  have hlips : ‖e y - e x‖ ≤ C₁ * ‖x - y‖ := by
    rw [norm_sub_rev x y]
    refine (convex_closedBall p ε).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (he.differentiableOn one_ne_zero z (hcb_source hz).1).differentiableAt
        (e.open_source.mem_nhds (hcb_source hz).1))
      (fun z hz ↦ isMaxOn_iff.mp hw₁_max z hz) hx_cb hy_cb
  have hγ0 : γ 0 = x := by
    dsimp [γ, w]; rw [sub_zero, one_smul, zero_smul, add_zero]; exact e.left_inv hx_src
  have hγ1 : γ 1 = y := by
    dsimp [γ, w]; rw [sub_self, zero_smul, zero_add, one_smul]; exact e.left_inv hy_src
  have hle_γ := geodesicDist_le_of_path hγ_cd hγ_mem hγ0 hγ1
  refine hle_γ.trans (ENNReal.ofReal_le_ofReal ?_)
  calc ∫ t in (0 : ℝ)..1, ‖deriv γ t‖
      ≤ C₂ * ‖e y - e x‖ := hlen
    _ ≤ C₂ * (C₁ * ‖x - y‖) := mul_le_mul_of_nonneg_left hlips hC₂_nn
    _ = (C₁ * C₂) * ‖x - y‖ := by ring
    _ ≤ max (C₁ * C₂) 1 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- On a compact connected $C^1$ submanifold with or without boundary
$M \subseteq \mathbb{E}^n$, the intrinsic geodesic distance is bounded by a uniform multiple of
the ambient Euclidean distance. -/
theorem lem_distance_geodesique_norme_rn {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1SubmanifoldWithBoundary d M)
    (hM_comp : IsCompact M) (hM_conn : IsConnected M) :
    ∃ lamM > 0, ∀ x ∈ M, ∀ y ∈ M,
      geodesicDist M x y ≤ ENNReal.ofReal (lamM * ‖x - y‖) := by
  classical
  have hloc : ∀ p : M, ∃ ε > 0, ∃ K > 0,
      ∀ x ∈ M ∩ ball p.1 ε, ∀ y ∈ M ∩ ball p.1 ε,
        geodesicDist M x y ≤ ENNReal.ofReal (K * ‖x - y‖) :=
    fun p ↦ local_geodesicDist_bound hM p.2
  choose ε hε_pos K hK_pos hK_bd using hloc
  have hcov : M ⊆ ⋃ p : M, ball p.1 (ε p) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hM_comp.elim_finite_subcover (fun p : M ↦ ball p.1 (ε p))
    (fun _ ↦ isOpen_ball) hcov
  have hcov_s : M ⊆ ⋃ p : s, ball p.1.1 (ε p.1) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨δ, hδ_pos, hδ_leb⟩ :=
    lebesgue_number_lemma_of_metric hM_comp (fun _ : s ↦ isOpen_ball) hcov_s
  set K_loc : ℝ := 1 + ∑ p ∈ s, K p
  have hK_loc_pos : 0 < K_loc := by
    have hnn : 0 ≤ ∑ p ∈ s, K p := Finset.sum_nonneg fun p _ ↦ (hK_pos p).le
    linarith
  have hlocal_unif : ∀ x ∈ M, ∀ y ∈ M, dist x y < δ →
      geodesicDist M x y ≤ ENNReal.ofReal (K_loc * ‖x - y‖) := by
    intro x hx y hy hxy
    obtain ⟨⟨p, hp⟩, hball⟩ := hδ_leb x hx
    have hx_p : x ∈ ball p.1 (ε p) := hball (Metric.mem_ball_self hδ_pos)
    have hy_p : y ∈ ball p.1 (ε p) := hball (by rwa [Metric.mem_ball, dist_comm])
    have hle := hK_bd p x ⟨hx, hx_p⟩ y ⟨hy, hy_p⟩
    have hKp_le : K p ≤ K_loc := by
      have hle_sum : K p ≤ ∑ q ∈ s, K q :=
        Finset.single_le_sum (fun q _ ↦ (hK_pos q).le) hp
      linarith
    exact hle.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKp_le (norm_nonneg _)))
  have hfin_all : ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≠ ⊤ := by
    intro x₀ hx₀
    let A : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ M | geodesicDist M x₀ y ≠ ⊤}
    let U₁ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ y ∈ A, ball y (δ / 2)
    let U₂ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ y ∈ M \ A, ball y (δ / 2)
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨y₁, hy₁, hzy₁⟩ := mem_iUnion₂.mp hz₁
      obtain ⟨y₂, hy₂, hzy₂⟩ := mem_iUnion₂.mp hz₂
      have hdist : dist y₁ y₂ < δ := by
        calc dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) hzy₂
          _ = δ := add_halves δ
      have h12 : geodesicDist M y₁ y₂ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlocal_unif y₁ hy₁.1 y₂ hy₂.1 hdist)
      have h02 : geodesicDist M x₀ y₂ ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hy₁.2, h12⟩)
          (geodesicDist_triangle x₀ y₁ y₂)
      exact hy₂.2 ⟨hy₂.1, h02⟩
    have hM_sub : M ⊆ U₁ ∪ U₂ := by
      intro z hz
      by_cases hA : z ∈ A
      · exact Or.inl (mem_biUnion hA (Metric.mem_ball_self (half_pos hδ_pos)))
      · exact Or.inr (mem_biUnion ⟨hz, hA⟩ (Metric.mem_ball_self (half_pos hδ_pos)))
    have hne₁ : (M ∩ U₁).Nonempty :=
      ⟨x₀, hx₀, mem_biUnion ⟨hx₀, by simp [geodesicDist_self hx₀]⟩
        (Metric.mem_ball_self (half_pos hδ_pos))⟩
    have hsub₁ : M ⊆ U₁ := hM_conn.isPreconnected.subset_left_of_subset_union
      (isOpen_biUnion fun _ _ ↦ isOpen_ball) (isOpen_biUnion fun _ _ ↦ isOpen_ball)
      hdisj hM_sub hne₁
    intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp (hsub₁ hy)
    have hdw : dist w y < δ := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hyw).trans (half_lt_self hδ_pos)
    have hwy : geodesicDist M w y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlocal_unif w hw.1 y hy hdw)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hw.2, hwy⟩)
      (geodesicDist_triangle x₀ w y)
  obtain ⟨t, ht_cov⟩ := hM_comp.elim_finite_subcover (fun p : M ↦ ball p.1 (δ / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hδ_pos)⟩)
  set D_fin : ℝ := ∑ p ∈ t, ∑ q ∈ t, (geodesicDist M p.1 q.1).toReal
  set D : ℝ := D_fin + 2 * K_loc * δ
  have hD_bd : ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y ≤ ENNReal.ofReal D := by
    intro x hx y hy
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht_cov hx)
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (ht_cov hy)
    have hdxp : dist x p.1 < δ := (Metric.mem_ball.mp hxp).trans (half_lt_self hδ_pos)
    have hdqy : dist q.1 y < δ := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hyq).trans (half_lt_self hδ_pos)
    have h1 : geodesicDist M x p.1 ≤ ENNReal.ofReal (K_loc * δ) := by
      refine (hlocal_unif x hx p.1 p.2 hdxp).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hdxp.le hK_loc_pos.le
    have h3 : geodesicDist M q.1 y ≤ ENNReal.ofReal (K_loc * δ) := by
      refine (hlocal_unif q.1 q.2 y hy hdqy).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hdqy.le hK_loc_pos.le
    have h2 : geodesicDist M p.1 q.1 ≤ ENNReal.ofReal D_fin := by
      rw [← ENNReal.ofReal_toReal (hfin_all p.1 p.2 q.1 q.2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinner : (geodesicDist M p.1 q.1).toReal ≤ ∑ q' ∈ t, (geodesicDist M p.1 q'.1).toReal :=
        Finset.single_le_sum (f := fun q' : M ↦ (geodesicDist M p.1 q'.1).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) hq
      exact hinner.trans (Finset.single_le_sum
        (f := fun p' : M ↦ ∑ q' ∈ t, (geodesicDist M p'.1 q'.1).toReal)
        (fun p' _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hp)
    have hD_fin_nn : 0 ≤ D_fin :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hKδ_nn : 0 ≤ K_loc * δ := mul_nonneg hK_loc_pos.le hδ_pos.le
    calc geodesicDist M x y
        ≤ geodesicDist M x p.1 + geodesicDist M p.1 y := geodesicDist_triangle x p.1 y
      _ ≤ geodesicDist M x p.1 + (geodesicDist M p.1 q.1 + geodesicDist M q.1 y) :=
          add_le_add_right (geodesicDist_triangle (M := M) p.1 q.1 y) _
      _ ≤ ENNReal.ofReal (K_loc * δ) + (ENNReal.ofReal D_fin + ENNReal.ofReal (K_loc * δ)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = ENNReal.ofReal D := by
          rw [← ENNReal.ofReal_add hD_fin_nn hKδ_nn,
            ← ENNReal.ofReal_add hKδ_nn (add_nonneg hD_fin_nn hKδ_nn)]
          congr 1; simp only [D]; ring
  set lamM : ℝ := max K_loc (D / δ)
  have hlam_pos : 0 < lamM := lt_of_lt_of_le hK_loc_pos (le_max_left _ _)
  refine ⟨lamM, hlam_pos, fun x hx y hy ↦ ?_⟩
  by_cases hlt : dist x y < δ
  · exact (hlocal_unif x hx y hy hlt).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · push Not at hlt
    rw [dist_eq_norm] at hlt
    refine (hD_bd x hx y hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have hD_eq : D = (D / δ) * δ := (div_mul_cancel₀ D hδ_pos.ne').symm
    have hD_nn : 0 ≤ D / δ := by
      have hD_fin_nn : 0 ≤ D_fin :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      exact div_nonneg (by positivity) hδ_pos.le
    calc D = (D / δ) * δ := hD_eq
      _ ≤ (D / δ) * ‖x - y‖ := mul_le_mul_of_nonneg_left hlt hD_nn
      _ ≤ lamM * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end GeodesicDistance

end Papers.arxiv_2602_12999
