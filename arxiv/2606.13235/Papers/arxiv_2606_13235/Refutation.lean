module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Georgiadis, "Analysis of a
   nonisothermal Maxwell--Stefan system with degenerate thermal conductivity", arXiv:2606.13235,
   https://arxiv.org/abs/2606.13235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13235.Defs
public import Papers.arxiv_2606_13235.LinearSystemCollapse

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Formal Disproofs of Theorems 2 and 3 and Constant-Datum Non-Vacuity (`arXiv:2606.13235`)

This module constructs concrete, valid inputs satisfying all standing assumptions `(A1)--(A5)`
and positive symmetric interaction coefficients `D_{ij} = D_{ji} > 0`:

1. `counterexampleAssumptions`: a three-species system (`n = 3`) on the unit ball `B(0, 1) ⊂ ℝ³`
   with `T = 1`, `α = 1/2`, `D = 1`, constant initial densities `ρ_i^0 = 1/3`, and smooth radial
   non-constant initial temperature `θ^0(x) = 1 + ‖x‖²`. Combining
   `WeakSolution.initialTemp_orthogonal_h1` and `ApproxSolution.initialTemp_orthogonal_w1p` from
   `LinearSystemCollapse.lean` with a smooth test function `v(x) = 1 + ‖x‖² - c₀` refutes both
   `Theorem2Statement` (`\label{thmex}`, `L201-220`) and `Theorem3Statement` (`\label{defmeas}`,
   `L222-246`), proves `IsEmpty (ApproxSolution counterexampleAssumptions σ ε)` for `0 < σ < 1/2`,
   and shows that the thermal part of `approxEntropyProductionDensity` vanishes a.e. for every
   `ApproxSolution`.
2. `constantDatumAssumptions`: the spatially homogeneous benchmark with `θ^0(x) = 1`, proving
   that `SystemAssumptions`, `WeakSolution`, `SatisfiesExistenceRegularity`, and
   `SatisfiesEntropyInequality` are genuinely inhabited when `θ^0` is constant (non-vacuity check).

## Main declarations

* `Papers.arxiv_2606_13235.counterexampleAssumptions`: concrete `(A1)--(A5)` setup on `B(0, 1)`
  with `n = 3` and `θ^0(x) = 1 + ‖x‖²`.
* `Papers.arxiv_2606_13235.counterexample_theta0_not_ae_const`: `θ^0` is non-constant on
  `B(0, 1)`.
* `Papers.arxiv_2606_13235.not_exists_weakSolution_counterexample`: there is no
  `WeakSolution counterexampleAssumptions`.
* `Papers.arxiv_2606_13235.not_theorem2Statement`: formal refutation `¬ Theorem2Statement`.
* `Papers.arxiv_2606_13235.not_exists_approxSolution_of_small_sigma_counterexample`:
  `IsEmpty (ApproxSolution counterexampleAssumptions σ ε)` whenever `0 < σ < 1 / 2`.
* `Papers.arxiv_2606_13235.not_theorem3Statement`: formal refutation `¬ Theorem3Statement`.
* `Papers.arxiv_2606_13235.approxHeatDissipation_ae_zero`: every `ApproxSolution` has zero
  thermal entropy production a.e.
* `Papers.arxiv_2606_13235.constantDatumAssumptions`,
  `Papers.arxiv_2606_13235.constantDatumWeakSolution`,
  `Papers.arxiv_2606_13235.constantDatum_weakSolution_regularity_entropy`: non-vacuity witness
  with constant `θ^0 = 1`.

## Source correspondence

* `main.tex` lines 201--220:
  `not_theorem2Statement`.
* `main.tex` lines 222--246:
  `not_theorem3Statement`, `not_exists_approxSolution_of_small_sigma_counterexample`,
  `approxHeatDissipation_ae_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_13235

/-! ### Helper Bounds and Obstruction from Initial-Datum `H^1` / `W^{1,p}` Orthogonality -/

section RefutationHelpers

private lemma finiteMeasure_unitBall :
    IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := by
  refine isFiniteMeasure_restrict.mpr ?_
  exact Metric.isBounded_ball.measure_lt_top.ne

private lemma third_sum_fin_three :
    (∑ _i : Fin 3, (1 / 3 : ℝ)) = 1 := by
  norm_num

private lemma unitBall_hasWeakTimeDeriv_const (u₀ : Space3 → ℝ) (c : ℝ)
    (hu₀ : u₀ = fun _ ↦ c) :
    HasWeakTimeDerivWithInitial 1 ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩
      (fun _ ↦ c) (fun _ ↦ 0) u₀ := by
  rw [hasWeakTimeDerivWithInitial_iff]
  refine ⟨MemLp.zero, fun φ hφ hφT v ↦ ?_⟩
  have hdt : ∫ t in Ioo (0 : ℝ) 1,
      φ t * (0 : H1Dual ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩) v = 0 := by
    simp
  rw [hdt, sub_zero, hu₀]
  dsimp only
  simp only [Opens.coe_mk]
  let I : ℝ := ∫ x in ball (0 : Space3) 1, c * TauCeti.W1p.value v x
  change -(∫ t in Ioo (0 : ℝ) 1, deriv φ t * I) = φ 0 * I
  rw [integral_mul_const]
  have hderiv : ∫ t in Ioo (0 : ℝ) 1, deriv φ t = φ 1 - φ 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have hint : IntervalIntegrable (deriv φ) volume 0 1 :=
      (hφ.continuous_deriv le_rfl).intervalIntegrable 0 1
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (deriv φ t) t := fun t _ ↦
      (hφ.differentiable one_ne_zero t).hasDerivAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hderiv, hφT, zero_sub]
  change -((-φ 0) * I) = φ 0 * I
  ring

private lemma unitBall_spatialGradDistPairing_const (c : ℝ)
    (Φ : 𝓓(spaceTimeCylinder 1 ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩, Space3)) :
    spatialGradDistPairing 1 ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩ (fun _ ↦ c) Φ = 0 := by
  let Ω : Opens Space3 := ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩
  let hO : MapsTo Prod.snd (spaceTimeCylinder 1 Ω : Set (ℝ × Space3)) (Ω : Set Space3) :=
    fun q hq ↦ ((mem_spaceTimeCylinder 1 Ω q).mp hq).2
  rw [spatialGradDistPairing_def, neg_eq_zero]
  have hcyl : (spaceTimeCylinder 1 Ω : Set (ℝ × Space3)) = Ioo 0 1 ×ˢ (Ω : Set Space3) := by
    ext p
    simp [mem_spaceTimeCylinder]
  have hcont : Continuous (fun p : ℝ × Space3 ↦ c * TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1) p.2) := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ)
    have hdiv_eq : ∀ p : ℝ × Space3, TestFunction.divergenceCLM
        (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1) p.2 =
        ∑ k : Fin 3, (fderiv ℝ (Φ : ℝ × Space3 → Space3) p
          (0, EuclideanSpace.single k (1 : ℝ))).ofLp k := by
      intro p
      rw [TestFunction.divergenceCLM_apply_eq_sum b.toBasis]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoord : ∀ x : Space3, b.toBasis.repr
          (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1 x) k =
          (Φ (p.1, x)).ofLp k := fun x ↦ by
        rw [b.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        exact congrArg (fun z : Space3 ↦ z.ofLp k)
          (TestFunction.sliceRight_apply (hO := hO) Φ p.1 x)
      have hslice_fun : ∀ x,
          lineDeriv ℝ (fun y ↦ b.toBasis.repr
            (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω)
              hO Φ p.1 y) k) x (b.toBasis k) =
          (fderiv ℝ (Φ : ℝ × Space3 → Space3) (p.1, x) (0, b.toBasis k)).ofLp k := fun x ↦ by
        simp_rw [hcoord]
        let hproj : Space3 →L[ℝ] ℝ := EuclideanSpace.proj k
        have hcomp : HasFDerivAt (fun y ↦ Φ (p.1, y))
            ((fderiv ℝ (Φ : ℝ × Space3 → Space3) (p.1, x)).comp
              (ContinuousLinearMap.inr ℝ ℝ Space3)) x :=
          (Φ.contDiff.differentiable (by simp) (p.1, x)).hasFDerivAt.comp x
            (hasFDerivAt_prodMk_right p.1 x)
        have hfun_eq : (hproj ∘ fun y ↦ Φ (p.1, y)) = fun y ↦ (Φ (p.1, y)).ofLp k := by
          funext y; simp [hproj]
        have hd : HasFDerivAt (fun y ↦ (Φ (p.1, y)).ofLp k)
            (hproj.comp ((fderiv ℝ (Φ : ℝ × Space3 → Space3) (p.1, x)).comp
              (ContinuousLinearMap.inr ℝ ℝ Space3))) x :=
          hfun_eq ▸ hproj.hasFDerivAt.comp x hcomp
        rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
        simp [hproj]
      rw [hslice_fun p.2]
      have hbk : b.toBasis k = EuclideanSpace.single k (1 : ℝ) := by
        simp [b, EuclideanSpace.basisFun_apply]
      rw [hbk]
    simp_rw [hdiv_eq]
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
    have hfd : Continuous (fun p : ℝ × Space3 ↦ fderiv ℝ (Φ : ℝ × Space3 → Space3) p
        (0, EuclideanSpace.single k (1 : ℝ))) :=
      (Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (EuclideanSpace.proj k).continuous.comp hfd
  have hsupp_sub : Function.support (fun p : ℝ × Space3 ↦ c * TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1) p.2) ⊆
      tsupport (Φ : ℝ × Space3 → Space3) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hnot
    refine hp ?_
    have hnear : ∀ᶠ q in nhds p, Φ q = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [nhds_prod_eq] at hnear
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp hnear
    have hV_zero : (fun y ↦ (TestFunction.sliceRight (O := Ω)
        (V := spaceTimeCylinder 1 Ω) hO Φ p.1) y) =ᶠ[nhds p.2] 0 := by
      filter_upwards [hV] with y hy
      have hsr := TestFunction.sliceRight_apply (hO := hO) Φ p.1 y
      rw [hsr, Pi.zero_apply]
      exact hUV (mem_of_mem_nhds hU) hy
    have hfd_zero :
        fderiv ℝ (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω)
          hO Φ p.1 : Space3 → Space3) p.2 = 0 := by
      rw [hV_zero.fderiv_eq]; simp
    rw [TestFunction.divergenceCLM_apply, hfd_zero]
    simp
  have hcpt : HasCompactSupport (fun p : ℝ × Space3 ↦ c * TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1) p.2) :=
    HasCompactSupport.of_support_subset_isCompact Φ.hasCompactSupport hsupp_sub
  have hvol_eq : (volume.restrict (spaceTimeCylinder 1 Ω : Set (ℝ × Space3))) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ω : Set Space3)) := by
    rw [hcyl, Measure.prod_restrict, Measure.volume_eq_prod]
  have hint_prod : Integrable (fun p : ℝ × Space3 ↦ c * TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1) p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ω : Set Space3))) := by
    rw [← hvol_eq]
    exact (hcont.integrable_of_hasCompactSupport hcpt).restrict
  change (∫ p, c * TestFunction.divergenceCLM
    (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ p.1) p.2
    ∂volume.restrict (spaceTimeCylinder 1 Ω : Set (ℝ × Space3))) = 0
  rw [hvol_eq, MeasureTheory.integral_prod _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [integral_const_mul]
  have hdiv0 : ∫ x in (Ω : Set Space3), TestFunction.divergenceCLM
      (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ t) x = 0 := by
    have hts : tsupport (TestFunction.divergenceCLM
        (TestFunction.sliceRight (O := Ω) (V := spaceTimeCylinder 1 Ω) hO Φ t) : Space3 → ℝ) ⊆
        (Ω : Set Space3) :=
      TestFunction.tsupport_subset _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hts hm)]
    exact TestFunction.integral_divergenceCLM_eq_zero _
  rw [hdiv0, mul_zero]

private lemma not_ae_eq_const_one_add_norm_sq :
    ¬ ∃ c₀ : ℝ, ∀ᵐ x ∂volume.restrict (ball (0 : Space3) 1), 1 + ‖x‖ ^ 2 = c₀ := by
  rintro ⟨c₀, hc⟩
  let B₁ : Set Space3 := ball (0 : Space3) (1 / 4)
  let v₀ : Space3 := EuclideanSpace.single (0 : Fin 3) (3 / 4 : ℝ)
  let B₂ : Set Space3 := ball v₀ (1 / 8)
  have hB₁_sub : B₁ ⊆ ball (0 : Space3) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hv₀_norm : ‖v₀‖ = 3 / 4 := by
    have hsq : ‖v₀‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      dsimp only [v₀]
      rw [EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg v₀]
  have hB₂_sub : B₂ ⊆ ball (0 : Space3) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - v₀‖ + ‖v₀‖ := by simpa [sub_add_cancel] using norm_add_le (x - v₀) v₀
      _ < 1 / 8 + 3 / 4 := by
          have hxv : ‖x - v₀‖ < 1 / 8 := by simpa [B₂, Metric.mem_ball, dist_eq_norm] using hx
          linarith [hv₀_norm]
      _ < 1 := by norm_num
  have hB₁_pos : 0 < volume.restrict (ball (0 : Space3) 1) B₁ := by
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hB₁_sub]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hB₂_pos : 0 < volume.restrict (ball (0 : Space3) 1) B₂ := by
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hB₂_sub]
    exact Metric.isOpen_ball.measure_pos volume ⟨v₀, Metric.mem_ball_self (by norm_num)⟩
  have hx₁_ex : ∃ x₁ ∈ B₁, 1 + ‖x₁‖ ^ 2 = c₀ := by
    by_contra hno
    push Not at hno
    have hnull : volume.restrict (ball (0 : Space3) 1) B₁ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hc)
      exact fun hxeq ↦ hno x hx hxeq
    exact hB₁_pos.ne' hnull
  have hx₂_ex : ∃ x₂ ∈ B₂, 1 + ‖x₂‖ ^ 2 = c₀ := by
    by_contra hno
    push Not at hno
    have hnull : volume.restrict (ball (0 : Space3) 1) B₂ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hc)
      exact fun hxeq ↦ hno x hx hxeq
    exact hB₂_pos.ne' hnull
  obtain ⟨x₁, hx₁, hval₁⟩ := hx₁_ex
  obtain ⟨x₂, hx₂, hval₂⟩ := hx₂_ex
  have hnorm₁ : ‖x₁‖ < 1 / 4 := by
    simpa [B₁, Metric.mem_ball, dist_zero_right] using hx₁
  have hnorm₂ : 5 / 8 < ‖x₂‖ := by
    have hdx : ‖v₀ - x₂‖ < 1 / 8 := by
      simpa [B₂, Metric.mem_ball, dist_eq_norm', dist_comm] using hx₂
    have htri : ‖v₀‖ - ‖v₀ - x₂‖ ≤ ‖x₂‖ := by
      have h1 : ‖v₀‖ ≤ ‖v₀ - x₂‖ + ‖x₂‖ := by
        simpa [sub_add_cancel] using norm_add_le (v₀ - x₂) x₂
      linarith
    linarith [hv₀_norm, hdx]
  have hlt1 : 1 + ‖x₁‖ ^ 2 < 17 / 16 := by nlinarith [norm_nonneg x₁]
  have hlt2 : 89 / 64 < 1 + ‖x₂‖ ^ 2 := by nlinarith [norm_nonneg x₂]
  linarith

private lemma unitBall_initialTemp_not_orthogonal_w1p (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ c₀ : ℝ, ∀ v : W1pSpace ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩ p,
      ∫ x in ball (0 : Space3) 1, (1 + ‖x‖ ^ 2) * TauCeti.W1p.value v x =
        c₀ * ∫ x in ball (0 : Space3) 1, TauCeti.W1p.value v x := by
  rintro ⟨c₀, hc₀⟩
  let Ω : Opens Space3 := ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩
  let u : Space3 → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) - c₀
  have hu_cd : ContDiffOn ℝ 1 u Set.univ := by
    have h1 : ContDiff ℝ 1 (fun x : Space3 ↦ 1 + ‖x‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    exact (h1.sub contDiff_const).contDiffOn
  obtain ⟨v, hv_val, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := p)
      isOpen_univ hu_cd (isCompact_closedBall 0 1) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hv_eq := hc₀ v
  have hint_sq_zero : ∫ x in ball (0 : Space3) 1, u x ^ 2 = 0 := by
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
    have hL : ∫ x in ball (0 : Space3) 1, (1 + ‖x‖ ^ 2) * TauCeti.W1p.value v x =
        ∫ x in ball (0 : Space3) 1, (1 + ‖x‖ ^ 2) * u x := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val] with x hx
      rw [hx]
    have hR : c₀ * ∫ x in ball (0 : Space3) 1, TauCeti.W1p.value v x =
        ∫ x in ball (0 : Space3) 1, c₀ * u x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hv_val] with x hx
      rw [hx]
    have hint1 : IntegrableOn (fun x ↦ (1 + ‖x‖ ^ 2) * u x) (ball (0 : Space3) 1) volume := by
      have hcont : Continuous (fun x : Space3 ↦ (1 + ‖x‖ ^ 2) * u x) :=
        (continuous_const.add (continuous_norm.pow 2)).mul
          ((continuous_const.add (continuous_norm.pow 2)).sub continuous_const)
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall
    have hint2 : IntegrableOn (fun x ↦ c₀ * u x) (ball (0 : Space3) 1) volume := by
      have hcont : Continuous (fun x : Space3 ↦ c₀ * u x) :=
        continuous_const.mul
          ((continuous_const.add (continuous_norm.pow 2)).sub continuous_const)
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall
    have hsub : ∫ x in ball (0 : Space3) 1, ((1 + ‖x‖ ^ 2) * u x - c₀ * u x) = 0 := by
      rw [integral_sub hint1 hint2, ← hL, ← hR, hv_eq, sub_self]
    refine Eq.trans ?_ hsub
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u]
    ring
  have hnonneg : 0 ≤ᵐ[volume.restrict (ball (0 : Space3) 1)] fun x ↦ u x ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ sq_nonneg (u x)
  have hint_u2 : IntegrableOn (fun x ↦ u x ^ 2) (ball (0 : Space3) 1) volume := by
    have hcont : Continuous (fun x : Space3 ↦ u x ^ 2) :=
      (((continuous_const.add (continuous_norm.pow 2)).sub continuous_const)).pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hae0 : (fun x ↦ u x ^ 2) =ᵐ[volume.restrict (ball (0 : Space3) 1)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hint_u2).mp hint_sq_zero
  have hae_const : ∀ᵐ x ∂volume.restrict (ball (0 : Space3) 1), 1 + ‖x‖ ^ 2 = c₀ := by
    filter_upwards [hae0] with x hx
    have hu0 : u x = 0 := sq_eq_zero_iff.mp hx
    dsimp only [u] at hu0
    linarith
  exact not_ae_eq_const_one_add_norm_sq ⟨c₀, hae_const⟩

end RefutationHelpers

/-! ### Explicit Counterexample and Refutation of Theorems 2 and 3 -/

/-- Explicit counterexample satisfying all standing assumptions `(A1)--(A5)` and symmetric
positive coefficients `D_{ij} = 1`: `n = 3`, `Ω = B(0, 1) ⊂ ℝ³`, `T = 1`, `α = 1/2`,
`ρ_i^0 = 1/3`, and smooth non-constant initial temperature `θ^0(x) = 1 + ‖x‖²`. -/
def counterexampleAssumptions : SystemAssumptions where
  n := 3
  hn_pos := by norm_num
  Ω := ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩
  hΩ_nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  hΩ_conn := Metric.isConnected_ball zero_lt_one
  hΩ_lip := MeasureTheory.isBoundedLipschitzDomain_ball3 0 zero_lt_one
  T := 1
  hT_pos := zero_lt_one
  α := 1 / 2
  hα_pos := by norm_num
  hα_le := by norm_num
  D _ _ := 1
  hD_pos _ _ := zero_lt_one
  hD_symm _ _ := rfl
  ρ₀ _ _ := 1 / 3
  hρ₀_meas _ := aestronglyMeasurable_const
  hρ₀_nonneg _ := Filter.Eventually.of_forall fun _ ↦ by norm_num
  hρ₀_essBdd _ := by
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
    rw [spaceMeasure_def]
    exact memLp_const (1 / 3 : ℝ)
  hρ₀_sum := Filter.Eventually.of_forall fun _ ↦ third_sum_fin_three
  θ₀ x := 1 + ‖x‖ ^ 2
  hθ₀_pos := Filter.Eventually.of_forall fun _ ↦ by positivity
  hθ₀_memLp := by
    rw [spaceMeasure_def]
    have hcont : ContinuousOn (fun x : Space3 ↦ 1 + ‖x‖ ^ 2) (closedBall (0 : Space3) 1) :=
      (continuous_const.add (continuous_norm.pow 2)).continuousOn
    exact (ContinuousOn.memLp_restrict_of_subset_isCompact hcont (isCompact_closedBall 0 1)
      measurableSet_ball Metric.ball_subset_closedBall _).mono_measure le_rfl
  hθ₀_log := by
    rw [spaceMeasure_def]
    have hcont : ContinuousOn (fun x : Space3 ↦ Real.log (1 + ‖x‖ ^ 2))
        (closedBall (0 : Space3) 1) := by
      refine ContinuousOn.log ?_ fun _ _ ↦ by positivity
      exact (continuous_const.add (continuous_norm.pow 2)).continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall

/-- Sanity check: `counterexampleAssumptions.θ₀` is genuinely non-constant a.e. on `B(0, 1)`. -/
theorem counterexample_theta0_not_ae_const :
    ¬ ∃ c₀ : ℝ, ∀ᵐ x ∂spaceMeasure counterexampleAssumptions.Ω,
      counterexampleAssumptions.θ₀ x = c₀ := by
  rw [spaceMeasure_def]
  exact not_ae_eq_const_one_add_norm_sq

/-- No `WeakSolution` exists for `counterexampleAssumptions`. -/
theorem not_exists_weakSolution_counterexample :
    ¬ Nonempty (WeakSolution counterexampleAssumptions) := by
  rintro ⟨W⟩
  obtain ⟨c₀, hc₀⟩ := W.initialTemp_orthogonal_h1
  exact unitBall_initialTemp_not_orthogonal_w1p 2 ⟨c₀, hc₀⟩

/-- Formal disproof of Theorem 2 (`\label{thmex}`, `L201-220`) in `arXiv:2606.13235`. -/
theorem not_theorem2Statement : ¬ Theorem2Statement := by
  intro hthm
  obtain ⟨W, -⟩ := (theorem2Statement_iff.mp hthm) counterexampleAssumptions
  exact not_exists_weakSolution_counterexample ⟨W⟩

/-- For any Section 3 approximate solution `W : ApproxSolution A σ ε`, the thermal terms of
`approxEntropyProductionDensity A W` vanish a.e. on `(0, T) × Ω`. -/
theorem approxHeatDissipation_ae_zero {A : SystemAssumptions} {σ ε : ℝ}
    (W : ApproxSolution A σ ε) :
    (fun p ↦ (4 / A.α ^ 2) * ‖W.gHalf p‖ ^ 2 + ε * ‖W.gLog p‖ ^ 2 + ε * ‖W.gGrad p‖ ^ 2)
      =ᵐ[spaceTimeMeasure A.T A.Ω] 0 := by
  obtain ⟨-, h1, h2, h3⟩ := W.grads_ae_zero
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  simp [hp1, hp2, hp3]

/-- No Section 3 `ApproxSolution` exists for `counterexampleAssumptions` whenever `0 < σ < 1/2`. -/
theorem not_exists_approxSolution_of_small_sigma_counterexample {σ ε : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1 / 2) :
    IsEmpty (ApproxSolution counterexampleAssumptions σ ε) := by
  refine ⟨fun W ↦ ?_⟩
  have hσ_inv : (2 : ℝ) ≤ σ⁻¹ := by
    have h1 : (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
    rw [h1]
    exact inv_anti₀ hσ_pos hσ_lt.le
  obtain ⟨c₀, hc₀⟩ := W.initialTemp_orthogonal_w1p
  refine unitBall_initialTemp_not_orthogonal_w1p approxTestExp ⟨c₀, fun v ↦ ?_⟩
  have heq_on : Set.EqOn (approxInitialTemp counterexampleAssumptions.θ₀ σ)
      (fun x ↦ 1 + ‖x‖ ^ 2) (ball (0 : Space3) 1) := by
    intro x hx
    have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hlo : σ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hhi : 1 + ‖x‖ ^ 2 ≤ σ⁻¹ := by nlinarith [norm_nonneg x]
    rw [approxInitialTemp_def]
    change min (max (1 + ‖x‖ ^ 2) σ) σ⁻¹ = 1 + ‖x‖ ^ 2
    rw [max_eq_left hlo, min_eq_left hhi]
  have hcongr : (∫ x in ball (0 : Space3) 1,
        approxInitialTemp counterexampleAssumptions.θ₀ σ x * TauCeti.W1p.value v x) =
      ∫ x in ball (0 : Space3) 1, (1 + ‖x‖ ^ 2) * TauCeti.W1p.value v x :=
    setIntegral_congr_fun measurableSet_ball
      fun x hx ↦ congrArg (· * TauCeti.W1p.value v x) (heq_on hx)
  exact hcongr.symm.trans (hc₀ v)

/-- Formal disproof of Theorem 3 (`\label{defmeas}`, `L222-246`) in `arXiv:2606.13235`:
every sequence of `ApproxSolution`s forces the truncated initial temperature `θ^{σ_m}` to be
weakly orthogonal to mean-zero `W^{1,16/5}(Ω)` test functions; once `0 < σ_m < 1/2`, `θ^{σ_m}`
equals `1 + ‖x‖²` everywhere on `B(0, 1)`, yielding a contradiction. -/
theorem not_theorem3Statement : ¬ Theorem3Statement := by
  intro hthm
  obtain ⟨σ, _, W, _, _, _, _, _, hσ_tend, -⟩ :=
    (theorem3Statement_iff.mp hthm) counterexampleAssumptions
  have hev : ∀ᶠ m in Filter.atTop, σ m ∈ Iio (1 / 2 : ℝ) :=
    hσ_tend.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨m, hm⟩ := hev.exists
  exact (not_exists_approxSolution_of_small_sigma_counterexample (W m).hσ_pos hm).false (W m)

/-! ### Non-Vacuity Witness for Constant Initial Temperature -/

/-- Spatially homogeneous benchmark satisfying all standing assumptions `(A1)--(A5)` with
constant initial temperature `θ^0(x) = 1`, verifying that `SystemAssumptions`, `WeakSolution`,
`SatisfiesExistenceRegularity`, and `SatisfiesEntropyInequality` are genuinely non-vacuous. -/
def constantDatumAssumptions : SystemAssumptions where
  n := 3
  hn_pos := by norm_num
  Ω := ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩
  hΩ_nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  hΩ_conn := Metric.isConnected_ball zero_lt_one
  hΩ_lip := MeasureTheory.isBoundedLipschitzDomain_ball3 0 zero_lt_one
  T := 1
  hT_pos := zero_lt_one
  α := 1 / 2
  hα_pos := by norm_num
  hα_le := by norm_num
  D _ _ := 1
  hD_pos _ _ := zero_lt_one
  hD_symm _ _ := rfl
  ρ₀ _ _ := 1 / 3
  hρ₀_meas _ := aestronglyMeasurable_const
  hρ₀_nonneg _ := Filter.Eventually.of_forall fun _ ↦ by norm_num
  hρ₀_essBdd _ := by
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
    rw [spaceMeasure_def]
    exact memLp_const (1 / 3 : ℝ)
  hρ₀_sum := Filter.Eventually.of_forall fun _ ↦ third_sum_fin_three
  θ₀ _ := 1
  hθ₀_pos := Filter.Eventually.of_forall fun _ ↦ zero_lt_one
  hθ₀_memLp := by
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
    rw [spaceMeasure_def]
    exact memLp_const (1 : ℝ)
  hθ₀_log := by
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
    rw [spaceMeasure_def]
    simp [Real.log_one]

/-- Explicit constant `WeakSolution` witness for `constantDatumAssumptions`. -/
def constantDatumWeakSolution : WeakSolution constantDatumAssumptions where
  ρ _ _ := 1 / 3
  θ _ := 1
  J _ _ := 0
  Je _ := 0
  dtρ _ _ := 0
  dtθ _ := 0
  hρ_nonneg _ := Filter.Eventually.of_forall fun _ ↦ by norm_num
  hρ_sum := Filter.Eventually.of_forall fun _ ↦ third_sum_fin_three
  hθ_pos := Filter.Eventually.of_forall fun _ ↦ zero_lt_one
  hρ_memLp _ := by
    rw [spaceTimeMeasure_def]
    have _ : IsFiniteMeasure (volume.restrict (spaceTimeCylinder
        constantDatumAssumptions.T constantDatumAssumptions.Ω : Set (ℝ × Space3))) := by
      refine isFiniteMeasure_restrict.mpr ?_
      rw [spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      dsimp only [constantDatumAssumptions]
      exact ((Metric.isBounded_Ioo 0 1).prod Metric.isBounded_ball).measure_lt_top.ne
    exact memLp_const (1 / 3 : ℝ)
  hθ_memLp := by
    rw [spaceTimeMeasure_def]
    have _ : IsFiniteMeasure (volume.restrict (spaceTimeCylinder
        constantDatumAssumptions.T constantDatumAssumptions.Ω : Set (ℝ × Space3))) := by
      refine isFiniteMeasure_restrict.mpr ?_
      rw [spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      dsimp only [constantDatumAssumptions]
      exact ((Metric.isBounded_Ioo 0 1).prod Metric.isBounded_ball).measure_lt_top.ne
    exact memLp_const (1 : ℝ)
  hJ_memLp _ := MemLp.zero
  hJe_memLp := MemLp.zero
  hdtρ_trace _ := unitBall_hasWeakTimeDeriv_const _ (1 / 3) rfl
  hdtθ_trace := unitBall_hasWeakTimeDeriv_const _ 1 rfl
  h_lin := (isMaxwellStefanLinearSystem_iff _ _ _ _).mpr fun i Φ ↦ by
    have h0 : (∫ p in (spaceTimeCylinder constantDatumAssumptions.T constantDatumAssumptions.Ω :
        Set (ℝ × Space3)),
        ⟪-∑ j : Fin 3 with j ≠ i,
            (constantDatumAssumptions.D i j)⁻¹ • ((1 / 3 : ℝ) • (0 : Space3) -
              (1 / 3 : ℝ) • (0 : Space3)),
          Φ p⟫_ℝ) = 0 := by
      simp
    have hpp : speciesPartialPressure (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ 1 / 3 := by
      funext _; rw [speciesPartialPressure_def]; norm_num
    rw [hpp]
    change _ = spatialGradDistPairing 1 ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩ (fun _ ↦ 1 / 3) Φ
    rw [unitBall_spatialGradDistPairing_const (1 / 3) Φ]
    exact h0
  h_sumJ := (isZeroFluxSum_iff _ _).mpr (Filter.Eventually.of_forall fun _ ↦ by simp)
  h_heat := (isDegenerateHeatFlux_iff _ _ _).mpr <| by
    refine ⟨0, ?_, Filter.Eventually.of_forall fun _ ↦ by simp⟩
    have h1 : (fun _ : ℝ × Space3 ↦ if 0 ≤ (1 : ℝ) then (1 : ℝ) ^ (constantDatumAssumptions.α + 1)
        else 0) = fun _ ↦ (1 : ℝ) := by
      funext _; simp
    rw [h1]
    exact PaperLib.PDE.hasSpaceTimeWeakGrad_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (Metric.isBounded_Ioo 0 1).measure_lt_top
        Metric.isBounded_ball.measure_lt_top) 1
  h_weakMass := (hasWeakMassEq_iff _ _ _).mpr fun _ ϕ ↦ by
    simp [dualTimePairing_def, fluxGradPairing_def]
  h_weakEnergy := (hasWeakEnergyEq_iff _ _ _).mpr fun ψ ↦ by
    simp [dualTimePairing_def, fluxGradPairing_def]

/-- The spatially homogeneous witness `constantDatumWeakSolution` satisfies both
`SatisfiesExistenceRegularity` and `SatisfiesEntropyInequality`, confirming non-vacuity of the
Theorem 2 target conclusion on constant initial temperature data. -/
theorem constantDatum_weakSolution_regularity_entropy :
    SatisfiesExistenceRegularity constantDatumAssumptions constantDatumWeakSolution ∧
      SatisfiesEntropyInequality constantDatumAssumptions constantDatumWeakSolution := by
  have hfin_st : volume (Ioo (0 : ℝ) 1 ×ˢ (ball (0 : Space3) 1)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (Metric.isBounded_Ioo 0 1).measure_lt_top
      Metric.isBounded_ball.measure_lt_top
  rw [satisfiesExistenceRegularity_iff, satisfiesEntropyInequality_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have _ : IsFiniteMeasure (volume.restrict (spaceTimeCylinder 1
        ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩ : Set (ℝ × Space3))) := by
      refine isFiniteMeasure_restrict.mpr ?_
      rw [spaceTimeCylinder_def, PaperLib.PDE.spaceTimeCylOpens_def]
      exact hfin_st.ne
    have hrt : (fun p : ℝ × Space3 ↦ Real.sqrt (constantDatumWeakSolution.ρ i p)) =
        fun _ ↦ Real.sqrt (1 / 3) := by
      funext _; rfl
    refine ⟨?_, ?_⟩
    · rw [spaceTimeMeasure_def, hrt]
      exact memLp_const (μ := volume.restrict (spaceTimeCylinder 1
        ⟨ball (0 : Space3) 1, Metric.isOpen_ball⟩ : Set (ℝ × Space3))) (Real.sqrt (1 / 3))
    · rw [hrt]
      exact (PaperLib.PDE.memBochnerL2H1_iff).mpr
        ⟨0, PaperLib.PDE.hasSpaceTimeWeakGrad_const hfin_st (Real.sqrt (1 / 3))⟩
  · refine ⟨volume.real (ball (0 : Space3) 1), Filter.Eventually.of_forall fun _ ↦ ?_⟩
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
    have hpos : 0 ≤ volume.real (ball (0 : Space3) 1) := ENNReal.toReal_nonneg
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [constantDatumWeakSolution, abs_one]
      have hr : (1 : ℝ) ^ (constantDatumAssumptions.α + 2) = 1 := Real.one_rpow _
      simp_rw [hr]
      exact integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
    · simp only [constantDatumWeakSolution, abs_one]
      have hr : (1 : ℝ) ^ (constantDatumAssumptions.α + 2) = 1 := Real.one_rpow _
      simp_rw [hr]
      rw [setIntegral_const, smul_eq_mul, mul_one]
      rfl
    · simp [constantDatumWeakSolution, Real.log_one]
    · simp only [constantDatumWeakSolution, Real.log_one, abs_zero, setIntegral_const, smul_eq_mul,
        mul_zero]
      exact hpos
  · have hfn : (fun p : ℝ × Space3 ↦
        if 0 ≤ constantDatumWeakSolution.θ p
        then constantDatumWeakSolution.θ p ^ (constantDatumAssumptions.α / 2)
        else 0) = fun _ ↦ 1 := by
      funext _; simp [constantDatumWeakSolution]
    rw [hfn]
    exact (PaperLib.PDE.memBochnerL2H1_iff).mpr
      ⟨0, PaperLib.PDE.hasSpaceTimeWeakGrad_const hfin_st 1⟩
  · have hfn : (fun p : ℝ × Space3 ↦
        if 0 ≤ constantDatumWeakSolution.θ p
        then constantDatumWeakSolution.θ p ^ (constantDatumAssumptions.α + 1)
        else 0) = fun _ ↦ 1 := by
      funext _; simp [constantDatumWeakSolution]
    rw [hfn]
    exact (PaperLib.PDE.memBochnerL2H1_iff).mpr
      ⟨0, PaperLib.PDE.hasSpaceTimeWeakGrad_const hfin_st 1⟩
  · refine ⟨0, ?_, Filter.Eventually.of_forall fun τ ↦ ?_⟩
    · have hfn : (fun p : ℝ × Space3 ↦
          if 0 ≤ constantDatumWeakSolution.θ p
          then constantDatumWeakSolution.θ p ^ (constantDatumAssumptions.α / 2)
          else 0) = fun _ ↦ 1 := by
        funext _; simp [constantDatumWeakSolution]
      rw [hfn]
      exact PaperLib.PDE.hasSpaceTimeWeakGrad_const hfin_st 1
    · have _ : IsFiniteMeasure (volume.restrict (ball (0 : Space3) 1)) := finiteMeasure_unitBall
      have hd0 : ∀ t x, diffusiveDissipation constantDatumAssumptions
            (fun i y ↦ constantDatumWeakSolution.ρ i (t, y))
            (fun i y ↦ constantDatumWeakSolution.J i (t, y)) x = 0 := fun _ _ ↦ by
          simp [diffusiveDissipation_def, constantDatumWeakSolution]
      have hd0' : ∀ t, diffusiveDissipation constantDatumAssumptions
            (fun i y ↦ constantDatumWeakSolution.ρ i (t, y))
            (fun i y ↦ constantDatumWeakSolution.J i (t, y)) = fun _ ↦ 0 :=
        fun t ↦ funext (hd0 t)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [constantDatumWeakSolution, Real.log_one]
        exact integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
      · simp_rw [hd0]
        simp
      · simp_rw [hd0']
        exact Filter.Eventually.of_forall fun _ ↦ integrableOn_zero
      · simp_rw [hd0]
        simp only [integral_zero, add_zero]
        have hnorm0 : ∀ t x, ‖(0 : ℝ × Space3 → Space3) (t, x)‖ ^ 2 = 0 := fun _ _ ↦ by simp
        simp_rw [hnorm0, integral_zero, mul_zero, add_zero]
        rfl

end Papers.arxiv_2606_13235
