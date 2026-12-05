module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Belcheva, N. Zlateva, "Perturbation
   method for non-convex variational problems", arXiv:2606.09053,
   https://arxiv.org/abs/2606.09053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2606_09053.Defs
public import Papers.arxiv_2606_09053.Preliminaries

import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Perturbation Space on `L²([0, 1], X)`

This module formalizes the geometric and variational estimates of Section 4 of
H. Belcheva and N. Zlateva, *Perturbation method for non-convex variational problems*
(`arXiv:2606.09053`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_09053.LiftedSquaredSeminorm.apply_le_radius_sq_mul_dist` and
  `Papers.arxiv_2606_09053.LiftedSquaredSeminorm.sSup_image_closedBall_le`: Uniform domination
  `sup_{v ∈ r B_Y} 𝔭(v) ≤ r² ρ(𝔭, 0)` of the lifted metric `ρ` over uniform convergence on balls.
- `Papers.arxiv_2606_09053.exists_finDim_infDist_lt`: Finite-dimensional `L²` approximation: every
  `v ∈ L²([0, 1], X)` is arbitrarily close to `L²([0, 1], X₁)` for some finite-dimensional
  subspace `X₁ ⊆ X`.
- `Papers.arxiv_2606_09053.infDist_sq_subspaceL2` and
  `Papers.arxiv_2606_09053.exists_nearest_subspaceL2`: Distance identity
  `d²(v, L²([0, 1], X₁)) = ∫₀¹ d²(v(t), X₁) dt` and existence of a nearest point in
  `L²([0, 1], X₁)` for every finite-dimensional subspace `X₁ ⊆ X`.
- `Papers.arxiv_2606_09053.deltaArgmin_add_subset`: Sublevel intersection inclusion
  `Ω_{f+g}^S(δ) ⊆ Ω_f^S(3δ) ∩ Ω_g^S(3δ)` whenever `Ω_f^S(δ) ∩ Ω_g^S(δ) ≠ ∅`.

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 4:
  , , , and
  (lines 475–623).
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section UniformDomination

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem integral_norm_sq_eq_norm_sq (v : L2Unit X) :
    ∫ t in (0 : ℝ)..1, ‖(v : ℝ → X) t‖ ^ 2 = ‖v‖ ^ 2 := by
  have h0 := kinetic_eq_norm_sq_add_lifted (0 : SquaredSeminorm X) v
  simp only [kinetic_def, SquaredSeminorm.zero_apply, intervalIntegral.integral_zero,
    add_zero] at h0
  change _ = ‖v‖ ^ 2 + (0 : LiftedSquaredSeminorm X) v at h0
  rw [LiftedSquaredSeminorm.zero_apply, add_zero] at h0
  exact h0

private theorem integral_unit_norm_sq (v : L2Unit X) :
    ∫ t, ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure = ‖v‖ ^ 2 := by
  have h := integral_norm_sq_eq_norm_sq v
  rwa [intervalIntegral.integral_of_le zero_le_one] at h

/-- For every `v` in the closed ball `r B_Y` and every `𝔭 : LiftedSquaredSeminorm X`,
`𝔭(v) ≤ r² ρ(𝔭, 0)`. -/
theorem LiftedSquaredSeminorm.apply_le_radius_sq_mul_dist {r : ℝ}
    {v : L2Unit X} (hv : v ∈ Metric.closedBall (0 : L2Unit X) r)
    (𝔭 : LiftedSquaredSeminorm X) :
    𝔭 v ≤ r ^ 2 * dist 𝔭 0 := by
  rw [LiftedSquaredSeminorm.apply_def, intervalIntegral.integral_of_le zero_le_one]
  have hint_p : Integrable (fun t => 𝔭.base ((v : ℝ → X) t)) unitIntervalMeasure :=
    integrableOn_squaredSeminorm_comp 𝔭.base v
  have hint_n : Integrable (fun t => ‖(v : ℝ → X) t‖ ^ 2) unitIntervalMeasure :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have hpt : (fun t => 𝔭.base ((v : ℝ → X) t)) ≤ᵐ[unitIntervalMeasure]
      fun t => dist 𝔭.base 0 * ‖(v : ℝ → X) t‖ ^ 2 :=
    Filter.Eventually.of_forall fun t => 𝔭.base.apply_le_dist_zero_mul_norm_sq _
  have hv_norm : ‖v‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hv_sq : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
  have hdist_eq : dist 𝔭.base 0 = dist 𝔭 0 := rfl
  change ∫ t, 𝔭.base ((v : ℝ → X) t) ∂unitIntervalMeasure ≤ r ^ 2 * dist 𝔭 0
  calc ∫ t, 𝔭.base ((v : ℝ → X) t) ∂unitIntervalMeasure
      ≤ ∫ t, dist 𝔭.base 0 * ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
        integral_mono_ae hint_p (hint_n.const_mul _) hpt
    _ = dist 𝔭.base 0 * ∫ t, ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
        integral_const_mul _ _
    _ = dist 𝔭 0 * ‖v‖ ^ 2 := by rw [hdist_eq, integral_unit_norm_sq v]
    _ ≤ dist 𝔭 0 * r ^ 2 := mul_le_mul_of_nonneg_left hv_sq dist_nonneg
    _ = r ^ 2 * dist 𝔭 0 := mul_comm _ _

/-- On any ball `r B_Y` (`0 < r`), the lifted metric `ρ` dominates uniform convergence:
`sup_{v ∈ r B_Y} 𝔭(v) ≤ r² ρ(𝔭, 0)`. -/
theorem LiftedSquaredSeminorm.sSup_image_closedBall_le {r : ℝ} (hr : 0 < r)
    (𝔭 : LiftedSquaredSeminorm X) :
    sSup ((𝔭 : L2Unit X → ℝ) '' Metric.closedBall (0 : L2Unit X) r) ≤ r ^ 2 * dist 𝔭 0 := by
  refine csSup_le ⟨𝔭 0, 0, Metric.mem_closedBall_self hr.le, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact LiftedSquaredSeminorm.apply_le_radius_sq_mul_dist hv 𝔭

end UniformDomination

section FiniteDimApproximation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every element `v ∈ L²([0, 1], X)` can be approximated arbitrarily closely in `L²`-distance
by the subspace `L²([0, 1], X₁)` for some finite-dimensional subspace `X₁ ⊆ X`. -/
theorem exists_finDim_infDist_lt {ε : ℝ} (hε : 0 < ε) (v : L2Unit X) :
    ∃ X₁ : Submodule ℝ X, FiniteDimensional ℝ X₁ ∧ Metric.infDist v (subspaceL2 X₁) < ε := by
  have hdense := Metric.dense_iff.mp (simpleFunc_dense_L2Unit (X := X))
  obtain ⟨u, hu_ball, hu_mem⟩ := hdense v ε hε
  let s : MeasureTheory.Lp.simpleFunc X 2 unitIntervalMeasure := ⟨u, hu_mem⟩
  let s₀ : SimpleFunc ℝ X := MeasureTheory.Lp.simpleFunc.toSimpleFunc s
  let X₁ : Submodule ℝ X := Submodule.span ℝ (s₀.range : Set X)
  have hfin : FiniteDimensional ℝ X₁ :=
    FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet s₀.range)
  have hs_mem : (s : L2Unit X) ∈ subspaceL2 X₁ := by
    rw [mem_subspaceL2_iff]
    filter_upwards [MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun s] with t ht
    rw [← ht]
    exact Submodule.subset_span (SimpleFunc.mem_range_self s₀ t)
  refine ⟨X₁, hfin, ?_⟩
  calc Metric.infDist v (subspaceL2 X₁)
      ≤ dist v (s : L2Unit X) := Metric.infDist_le_dist_of_mem hs_mem
    _ = dist (s : L2Unit X) v := dist_comm _ _
    _ < ε := Metric.mem_ball.mp hu_ball

private theorem exists_nearest_pt_of_finiteDimensional (X₁ : Submodule ℝ X)
    [FiniteDimensional ℝ X₁] (x : X) :
    ∃ y ∈ (X₁ : Set X), Metric.infDist x (X₁ : Set X) = dist x y := by
  have h0 : (0 : X) ∈ (X₁ : Set X) := X₁.zero_mem
  rw [← Metric.infDist_inter_closedBall_of_mem h0]
  set K : Set X := (X₁ : Set X) ∩ Metric.closedBall x (dist 0 x)
  have hX₁_closed : IsClosed (X₁ : Set X) := Submodule.isClosed_of_finiteDimensional X₁
  have hK_closed : IsClosed K := hX₁_closed.inter Metric.isClosed_closedBall
  have hK_bdd : Bornology.IsBounded K :=
    Metric.isBounded_closedBall.subset inter_subset_right
  let K_sub : Set X₁ := X₁.subtype ⁻¹' K
  have hK_sub_closed : IsClosed K_sub := hK_closed.preimage X₁.subtypeL.continuous
  have hK_sub_bdd : Bornology.IsBounded K_sub := by
    obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : X)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R, fun z hz => ?_⟩
    have hzK : (z : X) ∈ Metric.closedBall (0 : X) R := hR hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hzK
  have hK_sub_comp : IsCompact K_sub :=
    Metric.isCompact_of_isClosed_isBounded hK_sub_closed hK_sub_bdd
  have hK_eq : X₁.subtype '' K_sub = K := by
    ext z
    simp only [K_sub, mem_image, mem_preimage, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
  have hK_comp : IsCompact K := hK_eq ▸ hK_sub_comp.image X₁.subtypeL.continuous
  have hKne : K.Nonempty := ⟨0, h0, Metric.mem_closedBall.mpr le_rfl⟩
  obtain ⟨y, hyK, hyd⟩ := hK_comp.exists_infDist_eq_dist hKne x
  exact ⟨y, hyK.1, hyd⟩

private theorem integrable_infDist_sq_subspace (X₁ : Submodule ℝ X) (v : L2Unit X) :
    Integrable (fun t => (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2)
      unitIntervalMeasure := by
  have hv2 : MemLp (v : ℝ → X) 2 unitIntervalMeasure := Lp.memLp v
  have haes : AEStronglyMeasurable
      (fun t => (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2) unitIntervalMeasure :=
    ((continuous_pow 2).comp (Metric.continuous_infDist_pt (X₁ : Set X))).comp_aestronglyMeasurable
      hv2.aestronglyMeasurable
  refine (hv2.integrable_norm_pow (by norm_num)).mono haes ?_
  filter_upwards with t
  have h0 : 0 ≤ Metric.infDist ((v : ℝ → X) t) (X₁ : Set X) := Metric.infDist_nonneg
  have hle : Metric.infDist ((v : ℝ → X) t) (X₁ : Set X) ≤ ‖(v : ℝ → X) t‖ := by
    calc Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)
        ≤ dist ((v : ℝ → X) t) 0 := Metric.infDist_le_dist_of_mem X₁.zero_mem
      _ = ‖(v : ℝ → X) t‖ := dist_zero_right _
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h0 hle 2

private theorem exists_simple_subspaceL2_approx (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁]
    (v : L2Unit X) {η : ℝ} (hη : 0 < η) :
    ∃ w₀ : SimpleFunc ℝ X, (∀ t : ℝ, w₀ t ∈ X₁) ∧
      ∃ w : L2Unit X, w ∈ subspaceL2 X₁ ∧ (w : ℝ → X) =ᵐ[unitIntervalMeasure] w₀ ∧
        dist v w ≤
          Real.sqrt (∫ t in (0 : ℝ)..1, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2) +
            η := by
  have hdense := Metric.dense_iff.mp (simpleFunc_dense_L2Unit (X := X))
  obtain ⟨u, hu_ball, hu_mem⟩ := hdense v (η / 2) (half_pos hη)
  let s : MeasureTheory.Lp.simpleFunc X 2 unitIntervalMeasure := ⟨u, hu_mem⟩
  let s₀ : SimpleFunc ℝ X := MeasureTheory.Lp.simpleFunc.toSimpleFunc s
  choose π hπ_mem hπ_dist using exists_nearest_pt_of_finiteDimensional X₁
  let w₀ : SimpleFunc ℝ X := s₀.map π
  have hw₀_memLp : MemLp w₀ 2 unitIntervalMeasure :=
    SimpleFunc.memLp_of_isFiniteMeasure w₀ 2 unitIntervalMeasure
  let w : L2Unit X := hw₀_memLp.toLp w₀
  have hw_ae : (w : ℝ → X) =ᵐ[unitIntervalMeasure] w₀ := MemLp.coeFn_toLp hw₀_memLp
  have hw_sub : w ∈ subspaceL2 X₁ := by
    rw [mem_subspaceL2_iff]
    filter_upwards [hw_ae] with t ht
    rw [ht]
    exact hπ_mem (s₀ t)
  let fDist : ℝ → ℝ := fun t => Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)
  let gDiff : ℝ → ℝ := fun t => ‖((v - (s : L2Unit X) : L2Unit X) : ℝ → X) t‖
  have hfDist_memLp : MemLp fDist 2 unitIntervalMeasure := by
    have haes : AEStronglyMeasurable fDist unitIntervalMeasure :=
      (Metric.continuous_infDist_pt (X₁ : Set X)).comp_aestronglyMeasurable
        (Lp.memLp v).aestronglyMeasurable
    refine (Lp.memLp v).mono haes ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg Metric.infDist_nonneg]
    calc fDist t ≤ dist ((v : ℝ → X) t) 0 := Metric.infDist_le_dist_of_mem X₁.zero_mem
      _ = ‖(v : ℝ → X) t‖ := dist_zero_right _
  have hgDiff_memLp : MemLp gDiff 2 unitIntervalMeasure :=
    (Lp.memLp (v - (s : L2Unit X))).norm
  let F_lp : L2Unit ℝ := hfDist_memLp.toLp fDist
  let G_lp : L2Unit ℝ := hgDiff_memLp.toLp gDiff
  have hF_norm : ‖F_lp‖ =
      Real.sqrt (∫ t in (0 : ℝ)..1, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2) := by
    have hsq : ‖F_lp‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(F_lp : ℝ → ℝ) t‖ ^ 2 :=
      (integral_norm_sq_eq_norm_sq F_lp).symm
    have hae : (fun t => ‖(F_lp : ℝ → ℝ) t‖ ^ 2) =ᵐ[unitIntervalMeasure]
        fun t => (fDist t) ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp hfDist_memLp] with t ht
      rw [ht, Real.norm_of_nonneg Metric.infDist_nonneg]
    have hint_eq : ∫ t in (0 : ℝ)..1, ‖(F_lp : ℝ → ℝ) t‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, (fDist t) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae hae
    rw [hint_eq] at hsq
    calc ‖F_lp‖ = Real.sqrt (‖F_lp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg F_lp)).symm
      _ = Real.sqrt (∫ t in (0 : ℝ)..1, (fDist t) ^ 2) := by rw [hsq]
  have hG_norm : ‖G_lp‖ = dist (s : L2Unit X) v := by
    rw [dist_comm, dist_eq_norm]
    have hsq1 : ‖G_lp‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(G_lp : ℝ → ℝ) t‖ ^ 2 :=
      (integral_norm_sq_eq_norm_sq G_lp).symm
    have hsq2 : ‖v - (s : L2Unit X)‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, ‖((v - (s : L2Unit X) : L2Unit X) : ℝ → X) t‖ ^ 2 :=
      (integral_norm_sq_eq_norm_sq _).symm
    have hae : (fun t => ‖(G_lp : ℝ → ℝ) t‖ ^ 2) =ᵐ[unitIntervalMeasure]
        fun t => ‖((v - (s : L2Unit X) : L2Unit X) : ℝ → X) t‖ ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp hgDiff_memLp] with t ht
      rw [ht, Real.norm_of_nonneg (norm_nonneg _)]
    have hint_eq : ∫ t in (0 : ℝ)..1, ‖(G_lp : ℝ → ℝ) t‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, ‖((v - (s : L2Unit X) : L2Unit X) : ℝ → X) t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae hae
    have hnorm_sq : ‖G_lp‖ ^ 2 = ‖v - (s : L2Unit X)‖ ^ 2 := by
      rw [hsq1, hint_eq, ← hsq2]
    calc ‖G_lp‖ = Real.sqrt (‖G_lp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg G_lp)).symm
      _ = Real.sqrt (‖v - (s : L2Unit X)‖ ^ 2) := by rw [hnorm_sq]
      _ = ‖v - (s : L2Unit X)‖ := Real.sqrt_sq (norm_nonneg _)
  have hsw_dist : dist (s : L2Unit X) w ≤ ‖F_lp‖ + ‖G_lp‖ := by
    rw [dist_eq_norm, Lp.norm_def, Lp.norm_def]
    have heLp : eLpNorm (((s : L2Unit X) - w : L2Unit X) : ℝ → X) 2 unitIntervalMeasure ≤
        eLpNorm ((F_lp + G_lp : L2Unit ℝ) : ℝ → ℝ) 2 unitIntervalMeasure := by
      refine eLpNorm_mono_ae ((Lp.memLp ((s : L2Unit X) - w)).aestronglyMeasurable) ?_
      filter_upwards [Lp.coeFn_sub (s : L2Unit X) w,
        MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun s, hw_ae,
        Lp.coeFn_sub v (s : L2Unit X), Lp.coeFn_add F_lp G_lp,
        MemLp.coeFn_toLp hfDist_memLp, MemLp.coeFn_toLp hgDiff_memLp] with
        t hsw hs_ae hw_ae' hvs hFG hF_ae hG_ae
      rw [hsw, Pi.sub_apply, ← hs_ae, hw_ae', hFG, Pi.add_apply, hF_ae, hG_ae]
      have hnonneg : 0 ≤ fDist t + gDiff t := add_nonneg Metric.infDist_nonneg (norm_nonneg _)
      rw [Real.norm_of_nonneg hnonneg]
      have htri : Metric.infDist (s₀ t) (X₁ : Set X) ≤
          fDist t + dist (s₀ t) ((v : ℝ → X) t) := Metric.infDist_le_infDist_add_dist
      have hdist_eq : dist (s₀ t) ((v : ℝ → X) t) = gDiff t := by
        rw [dist_comm, dist_eq_norm, hs_ae]
        simpa [gDiff, Pi.sub_apply] using congr_arg norm hvs.symm
      calc ‖s₀ t - w₀ t‖ = dist (s₀ t) (π (s₀ t)) := (dist_eq_norm _ _).symm
        _ = Metric.infDist (s₀ t) (X₁ : Set X) := (hπ_dist (s₀ t)).symm
        _ ≤ fDist t + dist (s₀ t) ((v : ℝ → X) t) := htri
        _ = fDist t + gDiff t := by rw [hdist_eq]
    calc (eLpNorm (((s : L2Unit X) - w : L2Unit X) : ℝ → X) 2 unitIntervalMeasure).toReal
        ≤ (eLpNorm ((F_lp + G_lp : L2Unit ℝ) : ℝ → ℝ) 2 unitIntervalMeasure).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp
      _ = ‖F_lp + G_lp‖ := (Lp.norm_def (F_lp + G_lp)).symm
      _ ≤ ‖F_lp‖ + ‖G_lp‖ := norm_add_le F_lp G_lp
  have hsu_lt : dist (s : L2Unit X) v < η / 2 := Metric.mem_ball.mp hu_ball
  refine ⟨w₀, fun t => hπ_mem (s₀ t), w, hw_sub, hw_ae, ?_⟩
  calc dist v w ≤ dist v (s : L2Unit X) + dist (s : L2Unit X) w := dist_triangle _ _ _
    _ = dist (s : L2Unit X) v + dist (s : L2Unit X) w := by rw [dist_comm]
    _ ≤ dist (s : L2Unit X) v + (‖F_lp‖ + ‖G_lp‖) := add_le_add_right hsw_dist _
    _ = ‖F_lp‖ + 2 * dist (s : L2Unit X) v := by
        rw [hG_norm]
        ring
    _ ≤ ‖F_lp‖ + 2 * (η / 2) := by linarith
    _ = Real.sqrt (∫ t in (0 : ℝ)..1, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2) +
          η := by
        rw [hF_norm]
        ring

/-- For any finite-dimensional subspace `X₁ ⊆ X` and `v ∈ L²([0, 1], X)`,
`d²(v, L²([0, 1], X₁)) = ∫₀¹ d²(v(t), X₁) dt`. -/
theorem infDist_sq_subspaceL2 (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (v : L2Unit X) :
    (Metric.infDist v (subspaceL2 X₁)) ^ 2 =
      ∫ t in (0 : ℝ)..1, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2 := by
  let I : ℝ := ∫ t in (0 : ℝ)..1, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2
  have hI_nonneg : 0 ≤ I := by
    dsimp only [I]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg fun t => sq_nonneg _
  have hle_rhs : Metric.infDist v (subspaceL2 X₁) ≤ Real.sqrt I := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨_, _, w, hw_sub, _, hw_dist⟩ := exists_simple_subspaceL2_approx X₁ v hη
    exact (Metric.infDist_le_dist_of_mem hw_sub).trans hw_dist
  have h_upper : (Metric.infDist v (subspaceL2 X₁)) ^ 2 ≤ I := by
    calc (Metric.infDist v (subspaceL2 X₁)) ^ 2
        ≤ (Real.sqrt I) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hle_rhs 2
      _ = I := Real.sq_sqrt hI_nonneg
  have h_lower : I ≤ (Metric.infDist v (subspaceL2 X₁)) ^ 2 := by
    have hsqrt_le : Real.sqrt I ≤ Metric.infDist v (subspaceL2 X₁) := by
      rw [Metric.le_infDist (subspaceL2_nonempty X₁)]
      intro w hw
      rw [Real.sqrt_le_iff]
      refine ⟨dist_nonneg, ?_⟩
      have hint_f : Integrable (fun t => (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2)
          unitIntervalMeasure := integrable_infDist_sq_subspace X₁ v
      have hint_vw : Integrable (fun t => ‖((v - w : L2Unit X) : ℝ → X) t‖ ^ 2)
          unitIntervalMeasure := (Lp.memLp (v - w)).integrable_norm_pow (by norm_num)
      have hae : (fun t => (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2) ≤ᵐ[
          unitIntervalMeasure] fun t => ‖((v - w : L2Unit X) : ℝ → X) t‖ ^ 2 := by
        filter_upwards [hw, Lp.coeFn_sub v w] with t hwt hsub
        have hpt : Metric.infDist ((v : ℝ → X) t) (X₁ : Set X) ≤
            ‖((v - w : L2Unit X) : ℝ → X) t‖ := by
          calc Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)
              ≤ dist ((v : ℝ → X) t) ((w : ℝ → X) t) := Metric.infDist_le_dist_of_mem hwt
            _ = ‖((v - w : L2Unit X) : ℝ → X) t‖ := by
                rw [dist_eq_norm, hsub, Pi.sub_apply]
        exact pow_le_pow_left₀ Metric.infDist_nonneg hpt 2
      dsimp only [I]
      rw [intervalIntegral.integral_of_le zero_le_one]
      change ∫ t, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2 ∂unitIntervalMeasure ≤
        dist v w ^ 2
      calc ∫ t, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2 ∂unitIntervalMeasure
          ≤ ∫ t, ‖((v - w : L2Unit X) : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
            integral_mono_ae hint_f hint_vw hae
        _ = ‖v - w‖ ^ 2 := integral_unit_norm_sq (v - w)
        _ = dist v w ^ 2 := by rw [dist_eq_norm]
    calc I = (Real.sqrt I) ^ 2 := (Real.sq_sqrt hI_nonneg).symm
      _ ≤ (Metric.infDist v (subspaceL2 X₁)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  exact le_antisymm h_upper h_lower

/-- For any finite-dimensional subspace `X₁ ⊆ X` and `v ∈ L²([0, 1], X)`, there exists a nearest
point `w₀ ∈ L²([0, 1], X₁)` satisfying `dist v w₀ = Metric.infDist v (subspaceL2 X₁)`. -/
theorem exists_nearest_subspaceL2 (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (v : L2Unit X) :
    ∃ w₀ ∈ subspaceL2 X₁, dist v w₀ = Metric.infDist v (subspaceL2 X₁) := by
  classical
  let d : ℕ := Module.finrank ℝ X₁
  let E := EuclideanSpace ℝ (Fin d)
  let e : X₁ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [E, d])
  let T : E →L[ℝ] X := X₁.subtypeL.comp e.symm.toContinuousLinearMap
  let Φ : L2Unit E →L[ℝ] L2Unit X := T.compLpL 2 unitIntervalMeasure
  have hΦ_coe : ∀ u : L2Unit E, (Φ u : ℝ → X) =ᵐ[unitIntervalMeasure]
      fun t => T ((u : ℝ → E) t) := fun u => T.coeFn_compLp u
  have hsqrt_eq :
      Real.sqrt (∫ t in (0 : ℝ)..1, (Metric.infDist ((v : ℝ → X) t) (X₁ : Set X)) ^ 2) =
        Metric.infDist v (subspaceL2 X₁) := by
    rw [← infDist_sq_subspaceL2 X₁ v, Real.sqrt_sq Metric.infDist_nonneg]
  have hseq : ∀ n : ℕ, ∃ (u : L2Unit E), Φ u ∈ subspaceL2 X₁ ∧
      dist v (Φ u) ≤ Metric.infDist v (subspaceL2 X₁) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨w₀, hw₀_in, w, hw_sub, hw_ae, hw_dist⟩ := exists_simple_subspaceL2_approx X₁ v hη
    let proj : X → E := fun x => if hx : x ∈ X₁ then e ⟨x, hx⟩ else 0
    let u₀ : SimpleFunc ℝ E := w₀.map proj
    let u : L2Unit E := (SimpleFunc.memLp_of_isFiniteMeasure u₀ 2 unitIntervalMeasure).toLp u₀
    have hΦu_eq : Φ u = w := by
      refine Lp.ext ?_
      filter_upwards [hΦ_coe u, MemLp.coeFn_toLp
        (SimpleFunc.memLp_of_isFiniteMeasure u₀ 2 unitIntervalMeasure), hw_ae] with
        t hΦt hut hwt
      rw [hΦt, hut, hwt]
      simp only [u₀, SimpleFunc.coe_map, Function.comp_apply, proj,
        T, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        ContinuousLinearEquiv.coe_coe]
      split_ifs with hx
      · simp
      · exact absurd (hw₀_in t) hx
    refine ⟨u, ?_, ?_⟩
    · rwa [hΦu_eq]
    · rw [hΦu_eq, ← hsqrt_eq]
      exact hw_dist
  choose u hu_sub hu_dist using hseq
  let S_emb : X₁ →L[ℝ] E := e.toContinuousLinearMap
  have hnorm_u_le : ∀ n : ℕ, ‖u n‖ ≤ ‖S_emb‖ * ‖Φ (u n)‖ := by
    intro n
    have hsq_u : ‖u n‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(u n : ℝ → E) t‖ ^ 2 :=
      (integral_norm_sq_eq_norm_sq (u n)).symm
    have hae_pt : (fun t => ‖(u n : ℝ → E) t‖ ^ 2) ≤ᵐ[unitIntervalMeasure]
        fun t => ‖S_emb‖ ^ 2 * ‖(Φ (u n) : ℝ → X) t‖ ^ 2 := by
      filter_upwards [hΦ_coe (u n)] with t hΦt
      rw [hΦt]
      have hvec : (u n : ℝ → E) t = S_emb (e.symm ((u n : ℝ → E) t)) := by
        simp [S_emb]
      have hnorm_pt : ‖(u n : ℝ → E) t‖ ≤ ‖S_emb‖ * ‖T ((u n : ℝ → E) t)‖ := by
        calc ‖(u n : ℝ → E) t‖ = ‖S_emb (e.symm ((u n : ℝ → E) t))‖ := by rw [← hvec]
          _ ≤ ‖S_emb‖ * ‖e.symm ((u n : ℝ → E) t)‖ := S_emb.le_opNorm _
          _ = ‖S_emb‖ * ‖T ((u n : ℝ → E) t)‖ := rfl
      calc ‖(u n : ℝ → E) t‖ ^ 2 ≤ (‖S_emb‖ * ‖T ((u n : ℝ → E) t)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_pt 2
        _ = ‖S_emb‖ ^ 2 * ‖T ((u n : ℝ → E) t)‖ ^ 2 := mul_pow _ _ _
    have hint1 : Integrable (fun t => ‖(u n : ℝ → E) t‖ ^ 2) unitIntervalMeasure :=
      (Lp.memLp (u n)).integrable_norm_pow (by norm_num)
    have hint2 : Integrable (fun t => ‖(Φ (u n) : ℝ → X) t‖ ^ 2) unitIntervalMeasure :=
      (Lp.memLp (Φ (u n))).integrable_norm_pow (by norm_num)
    have hsq_le : ‖u n‖ ^ 2 ≤ (‖S_emb‖ * ‖Φ (u n)‖) ^ 2 := by
      rw [hsq_u, intervalIntegral.integral_of_le zero_le_one]
      calc ∫ t, ‖(u n : ℝ → E) t‖ ^ 2 ∂unitIntervalMeasure
          ≤ ∫ t, ‖S_emb‖ ^ 2 * ‖(Φ (u n) : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
            integral_mono_ae hint1 (hint2.const_mul _) hae_pt
        _ = ‖S_emb‖ ^ 2 * ∫ t, ‖(Φ (u n) : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure :=
            integral_const_mul _ _
        _ = (‖S_emb‖ * ‖Φ (u n)‖) ^ 2 := by
            rw [integral_unit_norm_sq (Φ (u n))]
            ring
    calc ‖u n‖ = Real.sqrt (‖u n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((‖S_emb‖ * ‖Φ (u n)‖) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = ‖S_emb‖ * ‖Φ (u n)‖ :=
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let R : ℝ := ‖S_emb‖ * (‖v‖ + Metric.infDist v (subspaceL2 X₁) + 1)
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : L2Unit E) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hΦn : ‖Φ (u n)‖ ≤ ‖v‖ + Metric.infDist v (subspaceL2 X₁) + 1 := by
      have h1 : ‖Φ (u n)‖ ≤ ‖v‖ + dist v (Φ (u n)) := by
        calc ‖Φ (u n)‖ = ‖v - (v - Φ (u n))‖ := by simp
          _ ≤ ‖v‖ + ‖v - Φ (u n)‖ := norm_sub_le _ _
          _ = ‖v‖ + dist v (Φ (u n)) := by rw [dist_eq_norm]
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [hu_dist n]
    calc ‖u n‖ ≤ ‖S_emb‖ * ‖Φ (u n)‖ := hnorm_u_le n
      _ ≤ R := mul_le_mul_of_nonneg_left hΦn (norm_nonneg _)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (L2Unit E)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  have hcomp_weak : IsCompact (toWeakSpace ℝ (L2Unit E) '' Metric.closedBall (0 : L2Unit E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hseqcomp : IsSeqCompact (toWeakSpace ℝ (L2Unit E) '' Metric.closedBall (0 : L2Unit E) R) :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hcomp_weak
  obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_conv⟩ :=
    hseqcomp fun n => mem_image_of_mem _ (hu_ball n)
  obtain ⟨u₀, _, rfl⟩ := hz₀_mem
  let w₀ : L2Unit X := Φ u₀
  have hw₀_mem : w₀ ∈ subspaceL2 X₁ := by
    rw [mem_subspaceL2_iff]
    filter_upwards [hΦ_coe u₀] with t ht
    change (Φ u₀ : ℝ → X) t ∈ X₁
    rw [ht]
    exact (e.symm ((u₀ : ℝ → E) t)).2
  have hΦ_weak : Continuous
      (fun z : WeakSpace ℝ (L2Unit E) =>
        toWeakSpace ℝ (L2Unit X) (Φ ((toWeakSpace ℝ (L2Unit E)).symm z))) := by
    have hemb : Topology.IsEmbedding
        (fun (z : WeakSpace ℝ (L2Unit X)) (g : StrongDual ℝ (L2Unit X)) =>
          g ((toWeakSpace ℝ (L2Unit X)).symm z)) :=
      WeakBilin.isEmbedding (B := (topDualPairing ℝ (L2Unit X)).flip)
        (fun x y h => (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
          fun g => LinearMap.congr_fun h g)
    rw [hemb.isInducing.continuous_iff, continuous_pi_iff]
    intro g
    let g' : StrongDual ℝ (L2Unit E) := g.comp Φ
    have hg'_cont : Continuous
        (fun z : WeakSpace ℝ (L2Unit E) => g' ((toWeakSpace ℝ (L2Unit E)).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (L2Unit E)).flip g'
    simpa [g'] using hg'_cont
  have hw_weak_conv : Tendsto (fun k => toWeakSpace ℝ (L2Unit X) (Φ (u (φ k))))
      atTop (nhds (toWeakSpace ℝ (L2Unit X) w₀)) :=
    hΦ_weak.continuousAt.tendsto.comp hφ_conv
  have hdist_conv : ConvexOn ℝ univ (fun z : L2Unit X => dist v z) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [dist_eq_norm, smul_eq_mul]
    have hsplit : v - (a • x + b • y) = a • (v - x) + b • (v - y) := by
      calc v - (a • x + b • y) = (1 : ℝ) • v - (a • x + b • y) := by rw [one_smul]
        _ = (a + b) • v - (a • x + b • y) := by rw [hab]
        _ = a • v + b • v - (a • x + b • y) := by rw [add_smul]
        _ = (a • v - a • x) + (b • v - b • y) := by abel
        _ = a • (v - x) + b • (v - y) := by rw [smul_sub, smul_sub]
    calc ‖v - (a • x + b • y)‖ = ‖a • (v - x) + b • (v - y)‖ := by rw [hsplit]
      _ ≤ ‖a • (v - x)‖ + ‖b • (v - y)‖ := norm_add_le _ _
      _ = a * ‖v - x‖ + b * ‖v - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
            Real.norm_eq_abs, abs_of_nonneg hb]
  have hdist_wlsc : LowerSemicontinuous
      (fun z : WeakSpace ℝ (L2Unit X) => dist v ((toWeakSpace ℝ (L2Unit X)).symm z)) :=
    (hdist_conv.quasiconvexOn).lowerSemicontinuous_comp_toWeakSpace_symm
      (continuous_const.dist continuous_id).lowerSemicontinuous
  have hbound : Tendsto
      (fun k => Metric.infDist v (subspaceL2 X₁) + 1 / ((φ k : ℝ) + 1))
      atTop (nhds (Metric.infDist v (subspaceL2 X₁))) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.add h0
  have hdist_w₀_le : dist v w₀ ≤ Metric.infDist v (subspaceL2 X₁) := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    have hev : ∀ᶠ k in atTop, r < dist v (Φ (u (φ k))) := by
      have h1 := hw_weak_conv.eventually (hdist_wlsc (toWeakSpace ℝ (L2Unit X) w₀) r hr)
      simpa only [LinearEquiv.symm_apply_apply] using h1
    refine ge_of_tendsto hbound ?_
    filter_upwards [hev] with k hk
    exact hk.le.trans (hu_dist (φ k))
  exact ⟨w₀, hw₀_mem, le_antisymm hdist_w₀_le (Metric.infDist_le_dist_of_mem hw₀_mem)⟩

end FiniteDimApproximation

section DeltaArgminIntersection

private theorem sInf_image_eq_coe_of_bddBelow_of_proper {α : Type*} {S : Set α} {f : α → EReal}
    (hf_bdd : ∃ cf : ℝ, ∀ x ∈ S, (cf : EReal) ≤ f x)
    (hf_proper : ∃ x ∈ S, f x < ⊤) :
    ∃ m : ℝ, sInf (f '' S) = (m : EReal) := by
  obtain ⟨cf, hcf⟩ := hf_bdd
  obtain ⟨x₁, hx₁S, hx₁_top⟩ := hf_proper
  have h_ne_bot : sInf (f '' S) ≠ ⊥ := by
    intro hbot
    have hle : (cf : EReal) ≤ sInf (f '' S) := by
      refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hcf x hx
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe cf) hle
  have h_ne_top : sInf (f '' S) ≠ ⊤ := by
    intro htop
    have hle : sInf (f '' S) ≤ f x₁ := sInf_le ⟨x₁, hx₁S, rfl⟩
    rw [htop] at hle
    exact not_lt_of_ge hle hx₁_top
  exact ⟨(sInf (f '' S)).toReal, (EReal.coe_toReal h_ne_top h_ne_bot).symm⟩

/-- If `f, g : α → EReal` are proper and bounded below on `S` and share a `δ`-approximate
minimizer (`Ω_f^S(δ) ∩ Ω_g^S(δ) ≠ ∅`), then every `δ`-approximate minimizer of `f + g`
on `S` belongs to `Ω_f^S(3δ) ∩ Ω_g^S(3δ)`. -/
theorem deltaArgmin_add_subset {α : Type*} {S : Set α} {f g : α → EReal}
    (hf_bdd : ∃ cf : ℝ, ∀ x ∈ S, (cf : EReal) ≤ f x)
    (hg_bdd : ∃ cg : ℝ, ∀ x ∈ S, (cg : EReal) ≤ g x)
    (hf_proper : ∃ x ∈ S, f x < ⊤)
    (hg_proper : ∃ x ∈ S, g x < ⊤)
    {δ : ℝ} (hne : (deltaArgmin f S δ ∩ deltaArgmin g S δ).Nonempty) :
    deltaArgmin (fun x => f x + g x) S δ ⊆
      deltaArgmin f S (3 * δ) ∩ deltaArgmin g S (3 * δ) := by
  obtain ⟨cf, hcf⟩ := hf_bdd
  obtain ⟨cg, hcg⟩ := hg_bdd
  obtain ⟨mf, hmf⟩ := sInf_image_eq_coe_of_bddBelow_of_proper ⟨cf, hcf⟩ hf_proper
  obtain ⟨mg, hmg⟩ := sInf_image_eq_coe_of_bddBelow_of_proper ⟨cg, hcg⟩ hg_proper
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀f : x₀ ∈ deltaArgmin f S δ := hx₀.1
  have hx₀g : x₀ ∈ deltaArgmin g S δ := hx₀.2
  rw [mem_deltaArgmin_iff, hmf, ← EReal.coe_add] at hx₀f
  rw [mem_deltaArgmin_iff, hmg, ← EReal.coe_add] at hx₀g
  have hx₀_ne_bot_f : f x₀ ≠ ⊥ := by
    intro hbot
    have hle := hcf x₀ hx₀f.1
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe cf) hle
  have hx₀_ne_bot_g : g x₀ ≠ ⊥ := by
    intro hbot
    have hle := hcg x₀ hx₀g.1
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe cg) hle
  have hx₀_ne_top_f : f x₀ ≠ ⊤ := by
    intro htop
    have hle := hx₀f.2
    rw [htop] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  have hx₀_ne_top_g : g x₀ ≠ ⊤ := by
    intro htop
    have hle := hx₀g.2
    rw [htop] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  have hsum_x₀ : f x₀ + g x₀ ≤ ((mf + mg + 2 * δ : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hx₀_ne_top_f hx₀_ne_bot_f,
      ← EReal.coe_toReal hx₀_ne_top_g hx₀_ne_bot_g, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 : (f x₀).toReal ≤ mf + δ := by
      have h := hx₀f.2
      rw [← EReal.coe_toReal hx₀_ne_top_f hx₀_ne_bot_f, EReal.coe_le_coe_iff] at h
      exact h
    have h2 : (g x₀).toReal ≤ mg + δ := by
      have h := hx₀g.2
      rw [← EReal.coe_toReal hx₀_ne_top_g hx₀_ne_bot_g, EReal.coe_le_coe_iff] at h
      exact h
    linarith
  have hinf_sum : sInf ((fun y => f y + g y) '' S) ≤ ((mf + mg + 2 * δ : ℝ) : EReal) :=
    (sInf_le (mem_image_of_mem (fun y => f y + g y) hx₀f.1)).trans hsum_x₀
  intro x hx
  rw [mem_deltaArgmin_iff] at hx
  have hx_ne_bot_f : f x ≠ ⊥ := by
    intro hbot
    have hle := hcf x hx.1
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe cf) hle
  have hx_ne_bot_g : g x ≠ ⊥ := by
    intro hbot
    have hle := hcg x hx.1
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe cg) hle
  have hsum_x : f x + g x ≤ ((mf + mg + 3 * δ : ℝ) : EReal) := by
    calc f x + g x ≤ sInf ((fun y => f y + g y) '' S) + (δ : EReal) := hx.2
      _ ≤ ((mf + mg + 2 * δ : ℝ) : EReal) + (δ : EReal) := add_le_add_left hinf_sum _
      _ = ((mf + mg + 3 * δ : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
  have hx_ne_top_f : f x ≠ ⊤ := by
    intro htop
    have hle := hsum_x
    rw [htop, EReal.top_add_of_ne_bot hx_ne_bot_g] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  have hx_ne_top_g : g x ≠ ⊤ := by
    intro htop
    have hle := hsum_x
    rw [htop, EReal.add_top_of_ne_bot hx_ne_bot_f] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  have hreal_sum : (f x).toReal + (g x).toReal ≤ mf + mg + 3 * δ := by
    have h := hsum_x
    rw [← EReal.coe_toReal hx_ne_top_f hx_ne_bot_f,
      ← EReal.coe_toReal hx_ne_top_g hx_ne_bot_g, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hreal_mf : mf ≤ (f x).toReal := by
    have hle : sInf (f '' S) ≤ f x := sInf_le ⟨x, hx.1, rfl⟩
    rw [hmf, ← EReal.coe_toReal hx_ne_top_f hx_ne_bot_f, EReal.coe_le_coe_iff] at hle
    exact hle
  have hreal_mg : mg ≤ (g x).toReal := by
    have hle : sInf (g '' S) ≤ g x := sInf_le ⟨x, hx.1, rfl⟩
    rw [hmg, ← EReal.coe_toReal hx_ne_top_g hx_ne_bot_g, EReal.coe_le_coe_iff] at hle
    exact hle
  rw [Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_deltaArgmin_iff, hmf, ← EReal.coe_add,
      ← EReal.coe_toReal hx_ne_top_f hx_ne_bot_f, EReal.coe_le_coe_iff]
    exact ⟨hx.1, by linarith⟩
  · rw [mem_deltaArgmin_iff, hmg, ← EReal.coe_add,
      ← EReal.coe_toReal hx_ne_top_g hx_ne_bot_g, EReal.coe_le_coe_iff]
    exact ⟨hx.1, by linarith⟩

end DeltaArgminIntersection

end Papers.arxiv_2606_09053
