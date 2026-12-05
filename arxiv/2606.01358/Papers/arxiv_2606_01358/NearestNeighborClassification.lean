module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.NearestNeighborBranchCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.MeasureTheory.Function.Lp.Operator.Compact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite-Dimensionality of Nearest-Neighbor Collisional Invariants (Theorem 4)

Formalizes Theorem 4 (finite-dimensionality of the space of $C^1(\mathbb{T})$ nearest-neighbor
collisional invariants for $\delta \in (0, 1/2)$) and its sharpness at $\delta = 0$
(infinite-dimensionality of $C^1(\mathbb{T})$ collisional invariants at $\delta = 0$) from
Section 7.2 of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory
of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Manifold

namespace Papers.arxiv_2606_01358

local instance instFactTwoPiPosNNClass : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoNNClass : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def nnKernelScalar (δ : ℝ) (ξ₀ η : AddCircle (2 * Real.pi)) : ℝ :=
  if δ ∈ Ioo 0 (1 / 2) then
    (nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η) *
        (nnDerivFst δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η) +
          nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η)) /
        (1 - nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η)) -
      nnDerivSnd δ ξ₀ η * nnDerivFst δ ξ₀ η) /
    nnNormWeight δ ξ₀
  else 0

/-- Continuous integral kernel on $\mathbb{T} \times \mathbb{T}$ associated with
`nearestNeighborCompactOp`. -/
def nearestNeighborCompactKernel (δ : ℝ) (ξ₀ η : AddCircle (2 * Real.pi)) : ℝ →L[ℝ] ℝ :=
  nnKernelScalar δ ξ₀ η • ContinuousLinearMap.id ℝ ℝ

private lemma nearestNeighborCompactKernel_apply (δ : ℝ) (ξ₀ η : AddCircle (2 * Real.pi)) (v : ℝ) :
    nearestNeighborCompactKernel δ ξ₀ η v = nnKernelScalar δ ξ₀ η * v := by
  dsimp [nearestNeighborCompactKernel]; simp

/-- Joint continuity of `nearestNeighborCompactKernel δ` on $\mathbb{T} \times \mathbb{T}$. -/
theorem continuous_nearestNeighborCompactKernel (δ : ℝ) :
    Continuous (Function.uncurry (nearestNeighborCompactKernel δ)) := by
  have hsc : Continuous (Function.uncurry (nnKernelScalar δ)) := by
    by_cases hδ : δ ∈ Ioo 0 (1 / 2)
    · have hδ_abs : |δ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hδ.1], hδ.2⟩
      obtain ⟨hd1, hd2⟩ := continuous_nnDeriv hδ_abs
      have h4 : Continuous (Function.uncurry (nearestNeighborFourthFreq δ)) :=
        ((continuous_fst.add (continuous_nearestNeighborResonantMap hδ_abs)).sub
          continuous_snd).congr fun p ↦ (nearestNeighborFourthFreq_def δ p.1 p.2).symm
      have hpair4 : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
          (p.1, nearestNeighborFourthFreq δ p.1 p.2)) := continuous_fst.prodMk h4
      have hd1_4 := hd1.comp hpair4
      have hd2_4 := hd2.comp hpair4
      have hden4 : ∀ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
          1 - nnDerivSnd δ p.1 (nearestNeighborFourthFreq δ p.1 p.2) ≠ 0 := by
        rintro ⟨ξ₀, η⟩
        obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective ξ₀
        obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (nearestNeighborFourthFreq δ ↑x₀ η)
        rw [← hz, (nnDeriv_coe δ x₀ z).2]; linarith [nnDerivSndReal_lt_one hδ_abs x₀ z]
      have hW_cont : Continuous (nnNormWeight δ) := by
        have hpar : Continuous (Function.uncurry fun (ξ₀ : AddCircle (2 * Real.pi)) (y : ℝ) ↦
            nnDerivSnd δ ξ₀ (y : AddCircle (2 * Real.pi)) ^ 2) :=
          (hd2.comp (continuous_fst.prodMk
            ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd))).pow 2
        refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) hpar 0 (2 * Real.pi)).congr fun ξ₀ ↦ ?_
        rw [nnNormWeight_def, PhononBoltzmann.integral_brillouinMeasure_eq_intervalIntegral _ 0,
          zero_add]
      have hnum : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
          nnDerivSnd δ p.1 (nearestNeighborFourthFreq δ p.1 p.2) *
            (nnDerivFst δ p.1 (nearestNeighborFourthFreq δ p.1 p.2) +
              nnDerivSnd δ p.1 (nearestNeighborFourthFreq δ p.1 p.2)) /
            (1 - nnDerivSnd δ p.1 (nearestNeighborFourthFreq δ p.1 p.2)) -
          nnDerivSnd δ p.1 p.2 * nnDerivFst δ p.1 p.2) :=
        ((hd2_4.mul (hd1_4.add hd2_4)).div
          ((continuous_const : Continuous fun _ ↦ (1 : ℝ)).sub hd2_4) hden4).sub (hd2.mul hd1)
      exact (hnum.div (hW_cont.comp continuous_fst)
        fun p ↦ (nnNormWeight_pos hδ p.1).ne').congr fun ⟨ξ₀, η⟩ ↦ by
        dsimp [Function.uncurry, nnKernelScalar]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ h]
    · exact continuous_const.congr fun ⟨ξ₀, η⟩ ↦ by
        dsimp [Function.uncurry, nnKernelScalar]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ]
  exact hsc.smul continuous_const

/-- Uniform Schur row and column integral bounds for `nearestNeighborCompactKernel δ`. -/
theorem nearestNeighborCompactKernel_bounds (δ : ℝ) :
    ∃ M : ℝ≥0,
      (∀ᵐ ξ₀ ∂PhononBoltzmann.brillouinMeasure,
        ∫⁻ η, ‖nearestNeighborCompactKernel δ ξ₀ η‖ₑ ∂PhononBoltzmann.brillouinMeasure ≤ M) ∧
      (∀ᵐ η ∂PhononBoltzmann.brillouinMeasure,
        ∫⁻ ξ₀, ‖nearestNeighborCompactKernel δ ξ₀ η‖ₑ ∂PhononBoltzmann.brillouinMeasure ≤ M) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_nearestNeighborCompactKernel δ).continuousOn
  set C₀ : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  set P : ℝ≥0 := ⟨2 * Real.pi, Real.two_pi_pos.le⟩
  have hle : ∀ ξ₀ η, ‖nearestNeighborCompactKernel δ ξ₀ η‖ₑ ≤ (C₀ : ℝ≥0∞) := fun ξ₀ η ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hC (ξ₀, η) trivial).trans (le_max_left C 0))
  have hmul : (C₀ : ℝ≥0∞) * PhononBoltzmann.brillouinMeasure Set.univ = ↑(C₀ * P) := by
    rw [PhononBoltzmann.brillouinMeasure_univ,
      show ENNReal.ofReal (2 * Real.pi) = (P : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := P),
      ENNReal.coe_mul]
  refine ⟨C₀ * P, Eventually.of_forall fun ξ₀ ↦ ?_, Eventually.of_forall fun η ↦ ?_⟩
  · exact (lintegral_mono (hle ξ₀)).trans_eq ((lintegral_const _).trans hmul)
  · exact (lintegral_mono fun ξ₀ ↦ hle ξ₀ η).trans_eq ((lintegral_const _).trans hmul)

/-- Compact continuous-kernel integral operator $K(\delta)$ on $L^2(\mathbb{T})$ fixing derivatives
of $C^1$ collisional invariants for $\delta \in (0, 1/2)$ (Section 7.2, Theorem 4). -/
def nearestNeighborCompactOp (δ : ℝ) :
    Lp ℝ 2 PhononBoltzmann.brillouinMeasure →L[ℝ] Lp ℝ 2 PhononBoltzmann.brillouinMeasure :=
  TauCeti.integralOperatorLp (nearestNeighborCompactKernel δ) 2
    (continuous_nearestNeighborCompactKernel δ).aestronglyMeasurable
    (nearestNeighborCompactKernel_bounds δ).choose_spec.1
    (nearestNeighborCompactKernel_bounds δ).choose_spec.2

theorem nearestNeighborCompactOp_def (δ : ℝ) :
    nearestNeighborCompactOp δ =
      TauCeti.integralOperatorLp (nearestNeighborCompactKernel δ) 2
        (continuous_nearestNeighborCompactKernel δ).aestronglyMeasurable
        (nearestNeighborCompactKernel_bounds δ).choose_spec.1
        (nearestNeighborCompactKernel_bounds δ).choose_spec.2 := by rfl

/-- `nearestNeighborCompactOp δ` is a compact operator on $L^2(\mathbb{T})$. -/
theorem isCompactOperator_nearestNeighborCompactOp (δ : ℝ) :
    IsCompactOperator (nearestNeighborCompactOp δ) := by
  rw [nearestNeighborCompactOp_def]
  exact TauCeti.isCompactOperator_integralOperatorLp_of_continuousOn isCompact_univ isCompact_univ
    (continuous_nearestNeighborCompactKernel δ).continuousOn fun _ _ h ↦ absurd ⟨trivial, trivial⟩ h

/-- **Theorem 4 (Finite-dimensionality of $C^1(\mathbb{T})$ nearest-neighbor collisional
invariants)** (Section 7.2, line 2432): for every $\delta \in (0, 1/2)$, the real vector space of
$C^1(\mathbb{T})$ solutions to `IsCollisionalInvariant (nearestNeighborResonantMap δ)` is
finite-dimensional. -/
theorem finiteDimensional_c1CollisionalInvariants_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Ioo 0 (1 / 2)) :
    FiniteDimensional ℝ (c1CollisionalInvariantSubmodule (nearestNeighborResonantMap δ)) := by
  have hδ_abs : |δ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hδ.1], hδ.2⟩
  set K := nearestNeighborCompactOp δ
  set W : Submodule ℝ (Lp ℝ 2 PhononBoltzmann.brillouinMeasure) :=
    LinearMap.ker (K - ContinuousLinearMap.id ℝ _).toLinearMap
  have hW_inv : ∀ v ∈ W, K.toLinearMap v ∈ W := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    have hKv : K v = v := sub_eq_zero.mp hv
    change K (K v) - K v = 0; rw [hKv, hKv, sub_self]
  have hW_comp : IsCompactOperator (K.toLinearMap.restrict hW_inv) :=
    (isCompactOperator_nearestNeighborCompactOp δ).restrict hW_inv
      (ContinuousLinearMap.isClosed_ker (K - ContinuousLinearMap.id ℝ _))
  have hW_id : (⇑(K.toLinearMap.restrict hW_inv) : W → W) = id :=
    funext fun ⟨v, hv⟩ ↦ Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
  have hfd_W : FiniteDimensional ℝ W :=
    FiniteDimensional.of_isCompactOperator_id (hW_id ▸ hW_comp)
  have hc1_pull : ∀ g : C^1⟮𝓘(ℝ), AddCircle (2 * Real.pi); ℝ⟯,
      ContDiff ℝ 1 (fun x : ℝ ↦ g (x : AddCircle (2 * Real.pi))) ∧
        Function.Periodic (deriv (fun x : ℝ ↦ g (x : AddCircle (2 * Real.pi)))) (2 * Real.pi) :=
    fun g ↦ by
      have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ g (x : AddCircle (2 * Real.pi))) :=
        contMDiff_iff_contDiff.mp (g.contMDiff.comp (AddCircle.contMDiff_coe (2 * Real.pi) 1))
      have hper : Function.Periodic (fun x : ℝ ↦ g (x : AddCircle (2 * Real.pi)))
          (2 * Real.pi) := fun x ↦ by
        dsimp only
        have hcoe : ((x + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
            (x : AddCircle (2 * Real.pi)) := by
          rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, add_sub_cancel_left,
            QuotientAddGroup.eq_zero_iff]
          exact AddSubgroup.mem_zmultiples (2 * Real.pi)
        rw [hcoe]
      refine ⟨hcd, fun x ↦ ?_⟩
      rw [← deriv_comp_add_const (fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi))) (2 * Real.pi) x,
        show (fun u : ℝ ↦ g ((u + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
          fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi)) from funext hper]
  let torDeriv : C^1⟮𝓘(ℝ), AddCircle (2 * Real.pi); ℝ⟯ → AddCircle (2 * Real.pi) → ℝ :=
    fun g ↦ (hc1_pull g).2.lift
  have htorDeriv_coe : ∀ g (x : ℝ), torDeriv g (x : AddCircle (2 * Real.pi)) =
      deriv (fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi))) x :=
    fun g x ↦ (hc1_pull g).2.lift_coe x
  have htorDeriv_cont : ∀ g, Continuous (torDeriv g) := fun g ↦ by
    have hcomp : torDeriv g ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        deriv (fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi))) := funext (htorDeriv_coe g)
    have hmd : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 0 (torDeriv g) := by
      rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) 0).contMDiff_comp_iff
        QuotientAddGroup.mk_surjective le_rfl, hcomp]
      exact contMDiff_iff_contDiff.mpr
        (contDiff_zero.mpr (contDiff_one_iff_deriv.mp (hc1_pull g).1).2)
    exact hmd.continuous
  have htorDeriv_memLp : ∀ g, MemLp (torDeriv g) 2 PhononBoltzmann.brillouinMeasure := fun g ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (htorDeriv_cont g).continuousOn
    exact MemLp.of_bound (htorDeriv_cont g).aestronglyMeasurable C
      (Eventually.of_forall fun ξ ↦ hC ξ trivial)
  let torDerivL2 : C^1⟮𝓘(ℝ), AddCircle (2 * Real.pi); ℝ⟯ →
      Lp ℝ 2 PhononBoltzmann.brillouinMeasure :=
    fun g ↦ (htorDeriv_memLp g).toLp (torDeriv g)
  have hfixed : ∀ g ∈ c1CollisionalInvariantSubmodule (nearestNeighborResonantMap δ),
      torDerivL2 g ∈ W := fun g hg ↦ by
    have hinv := mem_c1CollisionalInvariantSubmodule.mp hg
    rw [isCollisionalInvariant_def] at hinv
    set G : ℝ → ℝ := fun x ↦ g (x : AddCircle (2 * Real.pi))
    have hG_hd : ∀ x : ℝ, HasDerivAt G (torDeriv g (x : AddCircle (2 * Real.pi))) x := fun x ↦ by
      rw [htorDeriv_coe]
      exact (((hc1_pull g).1.differentiable one_ne_zero) x).hasDerivAt
    have hpt_eq : ∀ ξ₀ : AddCircle (2 * Real.pi),
        ∫ η, (nearestNeighborCompactKernel δ ξ₀ η) (torDeriv g η)
            ∂PhononBoltzmann.brillouinMeasure = torDeriv g ξ₀ := by
      intro ξ₀
      induction ξ₀ using QuotientAddGroup.induction_on with
      | H x₀ =>
        have hrel_pt : ∀ x₂ : ℝ,
            nnDerivSndReal δ x₀ x₂ * torDeriv g (x₀ : AddCircle (2 * Real.pi)) =
              (nnDerivFstReal δ x₀ x₂ + nnDerivSndReal δ x₀ x₂) *
                torDeriv g (nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
                  (x₂ : AddCircle (2 * Real.pi))) -
              nnDerivFstReal δ x₀ x₂ * torDeriv g (x₂ : AddCircle (2 * Real.pi)) := fun x₂ ↦ by
          obtain ⟨α₁, hα₁_coe, hα₁_hd⟩ := (exists_global_lifts_nn hδ_abs).1 x₂
          obtain ⟨α₂, hα₂_coe, hα₂_hd⟩ := (exists_global_lifts_nn hδ_abs).2 x₀
          have heq1 : ∀ x : ℝ, G x + G (α₁ x) - G x₂ - G (x + α₁ x - x₂) = 0 := fun x ↦ by
            have h := hinv (x : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi))
            rw [← hα₁_coe x] at h
            simpa only [G, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub] using h
          have heq2 : ∀ y : ℝ, G x₀ + G (α₂ y) - G y - G (x₀ + α₂ y - y) = 0 := fun y ↦ by
            have h := hinv (x₀ : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi))
            rw [← hα₂_coe y] at h
            simpa only [G, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub] using h
          have hd1_eq : torDeriv g (x₀ : AddCircle (2 * Real.pi)) +
              torDeriv g (nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi))
                (x₂ : AddCircle (2 * Real.pi))) * nnDerivFstReal δ x₀ x₂ -
              torDeriv g (nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
                (x₂ : AddCircle (2 * Real.pi))) * (1 + nnDerivFstReal δ x₀ x₂) = 0 := by
            have hc1 := (hG_hd (α₁ x₀)).comp x₀ (hα₁_hd x₀)
            have hc3_in : HasDerivAt (fun x ↦ x + α₁ x - x₂) (1 + nnDerivFstReal δ x₀ x₂) x₀ :=
              ((((hasDerivAt_id x₀).add (hα₁_hd x₀)).sub_const x₂).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
            have hc3 := (hG_hd (x₀ + α₁ x₀ - x₂)).comp x₀ hc3_in
            have hcomb := ((((hG_hd x₀).add hc1).sub (hasDerivAt_const x₀ (G x₂))).sub hc3
              ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            have hz := hcomb.unique ((hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq
              (Eventually.of_forall heq1))
            have h4c : ((x₀ + α₁ x₀ - x₂ : ℝ) : AddCircle (2 * Real.pi)) =
                nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
                  (x₂ : AddCircle (2 * Real.pi)) := by
              rw [nearestNeighborFourthFreq_def, ← hα₁_coe x₀,
                ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
            rw [hα₁_coe x₀, h4c] at hz; linarith
          have hd2_eq : torDeriv g (nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi))
                (x₂ : AddCircle (2 * Real.pi))) * nnDerivSndReal δ x₀ x₂ -
              torDeriv g (x₂ : AddCircle (2 * Real.pi)) -
              torDeriv g (nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
                (x₂ : AddCircle (2 * Real.pi))) * (nnDerivSndReal δ x₀ x₂ - 1) = 0 := by
            have hc1 := (hG_hd (α₂ x₂)).comp x₂ (hα₂_hd x₂)
            have hc3_in : HasDerivAt (fun y ↦ x₀ + α₂ y - y) (nnDerivSndReal δ x₀ x₂ - 1) x₂ :=
              ((((hasDerivAt_const x₂ x₀).add (hα₂_hd x₂)).sub
                (hasDerivAt_id x₂)).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
            have hc3 := HasDerivAt.comp (h₂ := G) (h := fun y ↦ x₀ + α₂ y - y) x₂
              (hG_hd (x₀ + α₂ x₂ - x₂)) hc3_in
            have hcomb := ((((hasDerivAt_const x₂ (G x₀)).add hc1).sub (hG_hd x₂)).sub hc3
              ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            have hz := hcomb.unique ((hasDerivAt_const x₂ (0 : ℝ)).congr_of_eventuallyEq
              (Eventually.of_forall heq2))
            have h4c : ((x₀ + α₂ x₂ - x₂ : ℝ) : AddCircle (2 * Real.pi)) =
                nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
                  (x₂ : AddCircle (2 * Real.pi)) := by
              rw [nearestNeighborFourthFreq_def, ← hα₂_coe x₂,
                ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
            rw [hα₂_coe x₂, h4c] at hz; linarith
          linear_combination nnDerivSndReal δ x₀ x₂ * hd1_eq - nnDerivFstReal δ x₀ x₂ * hd2_eq
        obtain ⟨α₂, hα₂_coe, hα₂_hd⟩ := (exists_global_lifts_nn hδ_abs).2 x₀
        set β : ℝ → ℝ := fun y ↦ x₀ + α₂ y - y
        have hβ_coe : ∀ y : ℝ, (β y : AddCircle (2 * Real.pi)) =
            nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
              (y : AddCircle (2 * Real.pi)) := fun y ↦ by
          dsimp [β]; rw [nearestNeighborFourthFreq_def, ← hα₂_coe y,
            ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
        have hβ_hd : ∀ y : ℝ, HasDerivAt β (nnDerivSndReal δ x₀ y - 1) y := fun y ↦
          (((hasDerivAt_const y x₀).add (hα₂_hd y)).sub (hasDerivAt_id y)).congr_deriv (by ring)
        have hβ_2pi := nnFourthLift_two_pi hδ_abs x₀ hβ_coe hβ_hd
        set ξ₀ : AddCircle (2 * Real.pi) := (x₀ : AddCircle (2 * Real.pi))
        set F₁ : AddCircle (2 * Real.pi) → ℝ := fun η ↦
          nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η) *
            (nnDerivFst δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η) +
              nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η)) /
            (1 - nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η)) * torDeriv g η
        set F₂ : AddCircle (2 * Real.pi) → ℝ := fun η ↦
          nnDerivSnd δ ξ₀ η * nnDerivFst δ ξ₀ η * torDeriv g η
        obtain ⟨hd1_c, hd2_c⟩ := continuous_nnDeriv hδ_abs
        have h4_c : Continuous (nearestNeighborFourthFreq δ ξ₀) :=
          ((((continuous_const : Continuous fun _ ↦ ξ₀).add
            ((continuous_nearestNeighborResonantMap hδ_abs).comp
              ((continuous_const : Continuous fun _ ↦ ξ₀).prodMk continuous_id))).sub
            continuous_id).congr fun η ↦ (nearestNeighborFourthFreq_def δ ξ₀ η).symm)
        have hden4 : ∀ η : AddCircle (2 * Real.pi),
            1 - nnDerivSnd δ ξ₀ (nearestNeighborFourthFreq δ ξ₀ η) ≠ 0 := fun η ↦ by
          obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (nearestNeighborFourthFreq δ ξ₀ η)
          dsimp [ξ₀] at hz ⊢; rw [← hz, (nnDeriv_coe δ x₀ z).2]
          linarith [nnDerivSndReal_lt_one hδ_abs x₀ z]
        have hpair4 : Continuous (fun η : AddCircle (2 * Real.pi) ↦
            (ξ₀, nearestNeighborFourthFreq δ ξ₀ η)) :=
          (continuous_const : Continuous fun _ ↦ ξ₀).prodMk h4_c
        have hF₁_cont : Continuous F₁ :=
          ((((hd2_c.comp hpair4).mul ((hd1_c.comp hpair4).add (hd2_c.comp hpair4))).div
            ((continuous_const : Continuous fun _ ↦ (1 : ℝ)).sub (hd2_c.comp hpair4)) hden4).mul
            (htorDeriv_cont g)).congr fun _ ↦ rfl
        have hpair0 : Continuous (fun η : AddCircle (2 * Real.pi) ↦ (ξ₀, η)) :=
          (continuous_const : Continuous fun _ ↦ ξ₀).prodMk continuous_id
        have hF₂_cont : Continuous F₂ :=
          (((hd2_c.comp hpair0).mul (hd1_c.comp hpair0)).mul
            (htorDeriv_cont g)).congr fun _ ↦ rfl
        have hd2_cont_real : Continuous (fun y : ℝ ↦ nnDerivSndReal δ x₀ y) :=
          (hd2_c.comp ((continuous_const : Continuous fun _ : ℝ ↦ ξ₀).prodMk
            (AddCircle.continuous_mk' (2 * Real.pi)))).congr
            fun y ↦ by dsimp [Function.uncurry, ξ₀]; rw [(nnDeriv_coe δ x₀ y).2]
        have hcov : ∫ η, F₁ η ∂PhononBoltzmann.brillouinMeasure =
            ∫ y in (0 : ℝ)..(2 * Real.pi), nnDerivSndReal δ x₀ y *
              (nnDerivFstReal δ x₀ y + nnDerivSndReal δ x₀ y) *
              torDeriv g (nearestNeighborFourthFreq δ ξ₀ (y : AddCircle (2 * Real.pi))) := by
          rw [PhononBoltzmann.integral_brillouinMeasure_eq_intervalIntegral F₁ (β 0 - 2 * Real.pi),
            sub_add_cancel, ← hβ_2pi,
            ← neg_neg (∫ x in (β (2 * Real.pi))..(β 0), F₁ (x : AddCircle (2 * Real.pi))),
            ← intervalIntegral.integral_symm]
          have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 2 * Real.pi)
            (f := β) (f' := fun y ↦ nnDerivSndReal δ x₀ y - 1)
            (g := fun u ↦ F₁ (u : AddCircle (2 * Real.pi)))
            (fun y _ ↦ hβ_hd y) (hd2_cont_real.sub continuous_const).continuousOn
            (hF₁_cont.comp (AddCircle.continuous_mk' (2 * Real.pi)))
          rw [← hsub, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          dsimp only [Function.comp_apply, F₁]
          have hinv_y : nearestNeighborFourthFreq δ ξ₀ (β y : AddCircle (2 * Real.pi)) =
              (y : AddCircle (2 * Real.pi)) := by
            dsimp [ξ₀]; rw [hβ_coe y, nearestNeighborFourthFreq_involutive hδ_abs]
          rw [hinv_y, hβ_coe y]; dsimp only [ξ₀]
          rw [(nnDeriv_coe δ x₀ y).1, (nnDeriv_coe δ x₀ y).2]
          have hne_1 : 1 - nnDerivSndReal δ x₀ y ≠ 0 := by
            linarith [nnDerivSndReal_lt_one hδ_abs x₀ y]
          field_simp [hne_1]; ring
        have hterm2 : ∫ η, F₂ η ∂PhononBoltzmann.brillouinMeasure =
            ∫ y in (0 : ℝ)..(2 * Real.pi),
              nnDerivSndReal δ x₀ y * nnDerivFstReal δ x₀ y *
                torDeriv g (y : AddCircle (2 * Real.pi)) := by
          rw [PhononBoltzmann.integral_brillouinMeasure_eq_intervalIntegral F₂ 0, zero_add]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          dsimp only [F₂, ξ₀]; rw [(nnDeriv_coe δ x₀ y).1, (nnDeriv_coe δ x₀ y).2]
        have hW_pos : 0 < nnNormWeight δ ξ₀ := nnNormWeight_pos hδ ξ₀
        have hW_eq : nnNormWeight δ ξ₀ * torDeriv g ξ₀ =
            ∫ y in (0 : ℝ)..(2 * Real.pi), nnDerivSndReal δ x₀ y ^ 2 * torDeriv g ξ₀ := by
          rw [intervalIntegral.integral_mul_const, nnNormWeight_def,
            PhononBoltzmann.integral_brillouinMeasure_eq_intervalIntegral _ 0, zero_add]
          refine congrArg (· * torDeriv g ξ₀) (intervalIntegral.integral_congr fun y _ ↦ ?_)
          dsimp [ξ₀]; rw [(nnDeriv_coe δ x₀ y).2]
        have hker_rw : ∫ η, (nearestNeighborCompactKernel δ ξ₀ η) (torDeriv g η)
              ∂PhononBoltzmann.brillouinMeasure =
            (∫ η, F₁ η ∂PhononBoltzmann.brillouinMeasure -
              ∫ η, F₂ η ∂PhononBoltzmann.brillouinMeasure) / nnNormWeight δ ξ₀ := by
          have hint1 : Integrable F₁ PhononBoltzmann.brillouinMeasure := by
            obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF₁_cont.continuousOn
            exact Integrable.of_bound hF₁_cont.aestronglyMeasurable C
              (Eventually.of_forall fun η ↦ hC η trivial)
          have hint2 : Integrable F₂ PhononBoltzmann.brillouinMeasure := by
            obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF₂_cont.continuousOn
            exact Integrable.of_bound hF₂_cont.aestronglyMeasurable C
              (Eventually.of_forall fun η ↦ hC η trivial)
          rw [← integral_sub hint1 hint2, ← integral_div]
          refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
          dsimp only
          rw [nearestNeighborCompactKernel_apply]
          dsimp only [nnKernelScalar, F₁, F₂]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ h]; ring
        rw [hker_rw, div_eq_iff hW_pos.ne', mul_comm (torDeriv g ξ₀), hW_eq, hcov, hterm2]
        have hd1_r : Continuous (fun y : ℝ ↦ nnDerivFstReal δ x₀ y) :=
          (hd1_c.comp ((continuous_const : Continuous fun _ : ℝ ↦ ξ₀).prodMk
            (AddCircle.continuous_mk' (2 * Real.pi)))).congr
            fun y ↦ by dsimp [Function.uncurry, ξ₀]; rw [(nnDeriv_coe δ x₀ y).1]
        have hint_a : IntervalIntegrable (fun y ↦ nnDerivSndReal δ x₀ y *
            (nnDerivFstReal δ x₀ y + nnDerivSndReal δ x₀ y) *
            torDeriv g (nearestNeighborFourthFreq δ ξ₀ (y : AddCircle (2 * Real.pi))))
            volume 0 (2 * Real.pi) :=
          ((hd2_cont_real.mul (hd1_r.add hd2_cont_real)).mul
            ((htorDeriv_cont g).comp (h4_c.comp (AddCircle.continuous_mk' (2 * Real.pi))))
            ).intervalIntegrable 0 (2 * Real.pi)
        have hint_b : IntervalIntegrable (fun y ↦ nnDerivSndReal δ x₀ y * nnDerivFstReal δ x₀ y *
            torDeriv g (y : AddCircle (2 * Real.pi))) volume 0 (2 * Real.pi) :=
          ((hd2_cont_real.mul hd1_r).mul
            ((htorDeriv_cont g).comp (AddCircle.continuous_mk' (2 * Real.pi)))
            ).intervalIntegrable 0 (2 * Real.pi)
        rw [← intervalIntegral.integral_sub hint_a hint_b]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        dsimp only [ξ₀]
        linear_combination -nnDerivSndReal δ x₀ y * hrel_pt y
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero]
    apply Lp.ext_iff.mpr
    have hu_ae : (torDerivL2 g : AddCircle (2 * Real.pi) → ℝ) =ᵐ[PhononBoltzmann.brillouinMeasure]
        torDeriv g := MemLp.coeFn_toLp (htorDeriv_memLp g)
    have hKu_ae : (K (torDerivL2 g) : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[PhononBoltzmann.brillouinMeasure]
        fun ξ₀ ↦ ∫ η, (nearestNeighborCompactKernel δ ξ₀ η) (torDerivL2 g η)
          ∂PhononBoltzmann.brillouinMeasure := by
      dsimp [K]; rw [nearestNeighborCompactOp_def]; exact TauCeti.coeFn_integralOperatorLp _
    filter_upwards [hKu_ae, hu_ae] with ξ₀ hKξ huξ
    rw [hKξ, huξ, ← hpt_eq ξ₀]
    exact integral_congr_ae (hu_ae.mono fun η hη ↦ by dsimp only; rw [hη])
  let Φ : c1CollisionalInvariantSubmodule (nearestNeighborResonantMap δ) →ₗ[ℝ] W × ℝ :=
    { toFun := fun v ↦ (⟨torDerivL2 v.1, hfixed v.1 v.2⟩, v.1 0)
      map_add' := fun v₁ v₂ ↦ by
        refine Prod.ext (Subtype.ext (Lp.ext_iff.mpr ?_)) rfl
        have h1 := MemLp.coeFn_toLp (htorDeriv_memLp (v₁.1 + v₂.1))
        have h2 := MemLp.coeFn_toLp (htorDeriv_memLp v₁.1)
        have h3 := MemLp.coeFn_toLp (htorDeriv_memLp v₂.1)
        filter_upwards [h1, Lp.coeFn_add (torDerivL2 v₁.1) (torDerivL2 v₂.1), h2, h3]
          with ξ ha hadd hb hc
        simp only [Pi.add_apply] at hadd
        dsimp only [Prod.fst_add, Submodule.coe_add, torDerivL2] at ha hb hc ⊢
        rw [ha, hadd, hb, hc]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
        rw [htorDeriv_coe, htorDeriv_coe, htorDeriv_coe]
        exact deriv_add (((hc1_pull v₁.1).1.differentiable one_ne_zero) x)
          (((hc1_pull v₂.1).1.differentiable one_ne_zero) x)
      map_smul' := fun c v ↦ by
        refine Prod.ext (Subtype.ext (Lp.ext_iff.mpr ?_)) rfl
        have h1 := MemLp.coeFn_toLp (htorDeriv_memLp (c • v.1))
        have h2 := MemLp.coeFn_toLp (htorDeriv_memLp v.1)
        filter_upwards [h1, Lp.coeFn_smul c (torDerivL2 v.1), h2] with ξ ha hsm hb
        simp only [Pi.smul_apply, smul_eq_mul] at hsm
        dsimp only [RingHom.id_apply, Prod.smul_fst, Submodule.coe_smul_of_tower,
          torDerivL2] at ha hb ⊢
        rw [ha, hsm, hb]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
        rw [htorDeriv_coe, htorDeriv_coe]
        exact deriv_const_mul c (((hc1_pull v.1).1.differentiable one_ne_zero) x) }
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).mpr fun ⟨g, hg⟩ h0 ↦ ?_)
  have hu0 : torDerivL2 g = 0 := congrArg Subtype.val (congrArg Prod.fst h0)
  have hg0 : g 0 = 0 := congrArg Prod.snd h0
  have hae0 : torDeriv g =ᵐ[PhononBoltzmann.brillouinMeasure] 0 :=
    (MemLp.coeFn_toLp (htorDeriv_memLp g)).symm.trans
      ((Lp.ext_iff.mp hu0).trans (Lp.coeFn_zero ℝ 2 PhononBoltzmann.brillouinMeasure))
  have hp := measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp hae0
  have heq_Ioo := Measure.eqOn_open_of_ae_eq hp isOpen_Ioo
    ((htorDeriv_cont g).comp (AddCircle.continuous_mk' (2 * Real.pi))).continuousOn
    continuousOn_const
  have hd_zero_all : ∀ x : ℝ, deriv (fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi))) x = 0 := by
    have hd_cont : Continuous (deriv (fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi)))) :=
      (contDiff_one_iff_deriv.mp (hc1_pull g).1).2
    have hd_Icc : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        deriv (fun u : ℝ ↦ g (u : AddCircle (2 * Real.pi))) x = 0 := by
      have hcl : closure (Ioo (0 : ℝ) (2 * Real.pi)) = Icc 0 (2 * Real.pi) :=
        closure_Ioo Real.two_pi_pos.ne
      rw [← hcl]
      exact Set.EqOn.closure (fun x hx ↦ by
        rw [← htorDeriv_coe g x]; exact heq_Ioo hx) hd_cont continuous_const
    intro x
    set r := x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi)
    have hr_mem : r ∈ Icc 0 (2 * Real.pi) := by
      have h1 := Int.floor_le (x / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (x / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos] at h1; rw [div_lt_iff₀ Real.two_pi_pos] at h2
      exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hcoe : (x : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) := by
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub,
        show x - r = ⌊x / (2 * Real.pi)⌋ • (2 * Real.pi) by dsimp [r]; rw [zsmul_eq_mul]; ring,
        QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.zsmul_mem_zmultiples (2 * Real.pi) _
    rw [← htorDeriv_coe g x, hcoe, htorDeriv_coe g r, hd_Icc r hr_mem]
  exact Subtype.ext <| ContMDiffMap.ext fun ξ ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    have hgx := is_const_of_deriv_eq_zero
      (fun u ↦ ((hc1_pull g).1.differentiable one_ne_zero) u) hd_zero_all x 0
    rw [hgx, AddCircle.coe_zero (2 * Real.pi), hg0]
    rfl

/-- **Sharpness at $\delta = 0$** (Section 7.2, lines 2462–2468): at $\delta = 0$, the space of
$C^1(\mathbb{T})$ collisional invariants is infinite-dimensional. -/
theorem not_finiteDimensional_c1CollisionalInvariants_zero :
    ¬ FiniteDimensional ℝ (c1CollisionalInvariantSubmodule (nearestNeighborResonantMap 0)) := by
  set F : ℕ → ℝ → ℝ := fun n x ↦ Real.cos ((2 * (n : ℝ) + 1) * x)
  have hF_per : ∀ n, Function.Periodic (F n) (2 * Real.pi) := fun n x ↦ by
    dsimp [F]
    rw [show (2 * (n : ℝ) + 1) * (x + 2 * Real.pi) =
        (2 * (n : ℝ) + 1) * x + ((2 * (n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  let f : ℕ → AddCircle (2 * Real.pi) → ℝ := fun n ↦ (hF_per n).lift
  have hf_coe : ∀ n (x : ℝ), f n (x : AddCircle (2 * Real.pi)) = F n x :=
    fun n x ↦ (hF_per n).lift_coe x
  have hf_md : ∀ n, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (f n) := fun n ↦ by
    rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) 1).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl,
      show f n ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) = F n from funext (hf_coe n)]
    exact contMDiff_iff_contDiff.mpr
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top)
  let ψ : ℕ → C^1⟮𝓘(ℝ), AddCircle (2 * Real.pi); ℝ⟯ := fun n ↦ ⟨f n, hf_md n⟩
  have hψ_mem : ∀ n, ψ n ∈ c1CollisionalInvariantSubmodule (nearestNeighborResonantMap 0) :=
    fun n ↦ by
      rw [mem_c1CollisionalInvariantSubmodule, isCollisionalInvariant_def]
      intro ξ₀ ξ₂
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective ξ₀
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective ξ₂
      rw [nearestNeighborResonantMap_zero,
        show (x₀ : AddCircle (2 * Real.pi)) + ((Real.pi : AddCircle (2 * Real.pi)) - ↑x₀) - ↑x₂ =
          (Real.pi : AddCircle (2 * Real.pi)) - ↑x₂ by abel,
        ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
      change f n ↑x₀ + f n ↑(Real.pi - x₀) - f n ↑x₂ - f n ↑(Real.pi - x₂) = 0
      simp only [hf_coe]
      have hanti : ∀ x : ℝ, F n (Real.pi - x) = -F n x := fun x ↦ by
        dsimp [F]
        rw [show (2 * (n : ℝ) + 1) * (Real.pi - x) =
            (Real.pi - (2 * (n : ℝ) + 1) * x) + ((n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
      rw [hanti x₀, hanti x₂]; ring
  let v : ℕ → c1CollisionalInvariantSubmodule (nearestNeighborResonantMap 0) :=
    fun n ↦ ⟨ψ n, hψ_mem n⟩
  have hcos_int_zero : ∀ {k : ℤ}, k ≠ 0 →
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x) = 0 := fun {k} hk ↦ by
    have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hhd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun u ↦ Real.sin ((k : ℝ) * u) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x :=
      fun x _ ↦ (((Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
        (((hasDerivAt_id x).const_mul (k : ℝ)).congr_deriv (mul_one _))).div_const (k : ℝ)
        ).congr_deriv (by field_simp [hk_r])
    have hint : IntervalIntegrable (fun x ↦ Real.cos ((k : ℝ) * x)) volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ (k : ℝ)).mul continuous_id)).congr
        fun _ ↦ rfl).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint,
      mul_zero, Real.sin_zero, zero_div, sub_zero,
      show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, zero_div]
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hsum m hm
    have hpt : ∀ x : ℝ, ∑ i ∈ s, c i * F i x = 0 := fun x ↦ by
      have heval : ∀ t : Finset ℕ,
          ((∑ i ∈ t, c i • v i : c1CollisionalInvariantSubmodule _).1 :
            AddCircle (2 * Real.pi) → ℝ) (x : AddCircle (2 * Real.pi)) =
            ∑ i ∈ t, c i * F i x := fun t ↦ by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
            ContMDiffMap.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower,
            ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
          dsimp [v, ψ]; rw [hf_coe]
      have h0 := heval s; rw [hsum] at h0; exact h0.symm
    have hF_c : ∀ k, Continuous (F k) := fun k ↦
      Real.continuous_cos.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ 2 * (k : ℝ) + 1).mul continuous_id)
    have hint_sum : ∀ t : Finset ℕ,
        IntervalIntegrable (fun x ↦ ∑ i ∈ t, c i * (F i x * F m x)) volume 0 (2 * Real.pi) ∧
          ∫ x in (0 : ℝ)..(2 * Real.pi), (∑ i ∈ t, c i * (F i x * F m x)) =
            ∑ i ∈ t, c i * ∫ x in (0 : ℝ)..(2 * Real.pi), F i x * F m x := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        have hi1 : IntervalIntegrable (fun x ↦ c a * (F a x * F m x)) volume 0 (2 * Real.pi) :=
          ((continuous_const : Continuous fun _ : ℝ ↦ c a).mul
            ((hF_c a).mul (hF_c m))).intervalIntegrable 0 (2 * Real.pi)
        simp_rw [Finset.sum_insert ha]
        exact ⟨hi1.add ih.1, by
          rw [intervalIntegral.integral_add hi1 ih.1, intervalIntegral.integral_const_mul, ih.2]⟩
    have hzero_int : ∑ i ∈ s, c i * ∫ x in (0 : ℝ)..(2 * Real.pi), F i x * F m x = 0 := by
      rw [← (hint_sum s).2]
      have h0_fn : (fun x ↦ ∑ i ∈ s, c i * (F i x * F m x)) = fun _ ↦ 0 := funext fun x ↦ by
        have := congrArg (· * F m x) (hpt x)
        simp only [zero_mul, Finset.sum_mul, mul_assoc] at this; exact this
      rw [h0_fn, intervalIntegral.integral_zero]
    have horth : ∀ i : ℕ, ∫ x in (0 : ℝ)..(2 * Real.pi), F i x * F m x =
        if i = m then Real.pi else 0 := fun i ↦ by
      have hid : ∀ x : ℝ, F i x * F m x =
          1 / 2 * Real.cos (((2 * (i : ℤ) + 2 * (m : ℤ) + 2 : ℤ) : ℝ) * x) +
            1 / 2 * Real.cos (((2 * (i : ℤ) - 2 * (m : ℤ) : ℤ) : ℝ) * x) := fun x ↦ by
        dsimp [F]
        have h1 := Real.cos_add ((2 * (i : ℝ) + 1) * x) ((2 * (m : ℝ) + 1) * x)
        have h2 := Real.cos_sub ((2 * (i : ℝ) + 1) * x) ((2 * (m : ℝ) + 1) * x)
        rw [show ((2 * (i : ℤ) + 2 * (m : ℤ) + 2 : ℤ) : ℝ) * x =
            (2 * (i : ℝ) + 1) * x + (2 * (m : ℝ) + 1) * x by push_cast; ring,
          show ((2 * (i : ℤ) - 2 * (m : ℤ) : ℤ) : ℝ) * x =
            (2 * (i : ℝ) + 1) * x - (2 * (m : ℝ) + 1) * x by push_cast; ring]
        linarith
      simp_rw [hid]
      have hi1 : IntervalIntegrable
          (fun x ↦ 1 / 2 * Real.cos (((2 * (i : ℤ) + 2 * (m : ℤ) + 2 : ℤ) : ℝ) * x))
          volume 0 (2 * Real.pi) :=
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)).mul (Real.continuous_cos.comp
          ((continuous_const : Continuous fun _ : ℝ ↦
            ((2 * (i : ℤ) + 2 * (m : ℤ) + 2 : ℤ) : ℝ)).mul continuous_id))).intervalIntegrable
          0 (2 * Real.pi)
      have hi2 : IntervalIntegrable
          (fun x ↦ 1 / 2 * Real.cos (((2 * (i : ℤ) - 2 * (m : ℤ) : ℤ) : ℝ) * x))
          volume 0 (2 * Real.pi) :=
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)).mul (Real.continuous_cos.comp
          ((continuous_const : Continuous fun _ : ℝ ↦
            ((2 * (i : ℤ) - 2 * (m : ℤ) : ℤ) : ℝ)).mul continuous_id))).intervalIntegrable
          0 (2 * Real.pi)
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcos_int_zero (by omega), mul_zero, zero_add]
      by_cases him : i = m
      · subst him
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self, Int.cast_zero]
        simp [intervalIntegral.integral_const]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him, hcos_int_zero (by omega), mul_zero]
    simp_rw [horth, mul_ite, mul_zero] at hzero_int
    classical
    rw [Finset.sum_ite_eq' s m (fun i ↦ c i * Real.pi),
      ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hzero_int
    exact (mul_eq_zero.mp hzero_int).resolve_right Real.pi_ne_zero
  intro hfd
  exact Module.Finite.not_linearIndependent_of_infinite v hli

end Papers.arxiv_2606_01358

end
end
