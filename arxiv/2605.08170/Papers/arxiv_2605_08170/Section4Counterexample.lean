module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_08170.Defs
public import Papers.arxiv_2605_08170.SobolevFoundations

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2605_08170.BurgersSetup
import Papers.arxiv_2605_08170.OperatorPseudoDim
import Papers.arxiv_2605_08170.SobolevEquivalence
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Formal Refutation of Theorem 3 Parameter-Count Scaling

Section 4 (Theorem 3, , `main.tex:219-319`) of Nicole Hao, *Quantitative
Sobolev Approximation Bounds for Neural Operators with Empirical Validation on Burgers' Equation*
(`arXiv:2605.08170v2`) claims that for bounded Lipschitz domains `D ⊂ ℝ^d`, `D' ⊂ ℝ^{d'}`,
Sobolev indices `s > d/2`, `s' > t + d'/2`, `t ≥ 0`, a compact subset `K ⊂ H^s(D)` contained in a
bounded `H^s`-ball, and an operator `𝒢 : H^s(D) → H^{s'}(D')` that is Lipschitz in `H^s → H^{s'}`
and `L^2`-Lipschitz on `K`, there exists a `FiniteRankNeuralOperator` approximating `𝒢` within `ε`
in `H^t(D')` using `O(ε^{-d/s} + ε^{-d'/(s'-t)})` parameters.

This module disproves that claim under all hypotheses of Theorem 3 using standard Lean axioms:

1. `exists_counterexample_section4_param_scaling` constructs on `D = D' = (0, 1) ⊂ ℝ^1`
   (`s = s' = 1`, `t = 0`, where `d/s = d'/(s'-t) = 1`) a nonempty compact subset `𝒦` of the closed
   unit ball of `H^1((0,1))` and a nontrivial operator `𝒢 : H^1((0,1)) → H^1((0,1))` that is
   globally Lipschitz in both `H^1 → H^1` and `L^2 → H^1`, such that for every `C > 0` and
   `ε₀ > 0`, there exists `0 < ε < ε₀` for which no `FiniteRankNeuralOperator` `G` with
   `G.paramCount ≤ C * ε⁻¹` approximates `sobolevEmbedL _ ∘ 𝒢` uniformly within `ε` on `𝒦`.
2. `exists_joint_witness_theorem3_hypotheses` records joint satisfiability of all standing and
   local hypotheses of Theorem 3 on a nontrivial `(𝒦, 𝒢, L)`.
3. `exp_in_inv_eps_not_bigO_inv_eps` proves that `2^(ε⁻¹)` grows strictly faster than `C * ε⁻¹`
   as `ε → 0⁺`, illustrating the exponential-vs.-polynomial gap in Theorem 3 Step 4
   (`main.tex:297-309`).

## Main declarations

* `Papers.arxiv_2605_08170.exists_counterexample_section4_param_scaling`: formal refutation of
  Theorem 3 (, `main.tex:219-319`) under all standing and local
  hypotheses.
* `Papers.arxiv_2605_08170.exists_joint_witness_theorem3_hypotheses`: non-vacuity witness for
  the standing hypotheses of Theorem 3.
* `Papers.arxiv_2605_08170.exp_in_inv_eps_not_bigO_inv_eps`: asymptotic separation between
  `2^(ε⁻¹)` and `O(ε⁻¹)` (`Section 4`, Theorem 3 Step 4, `main.tex:297-309`).

## Source correspondence

* Section 4 (Theorem 3, , `main.tex:219-319`):
  `exists_counterexample_section4_param_scaling`, `exists_joint_witness_theorem3_hypotheses`,
  `exp_in_inv_eps_not_bigO_inv_eps`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Filter MeasureTheory Metric NeuralNetwork Set TopologicalSpace
open scoped InnerProductSpace NNReal Topology

/-! ### Section 1: Base Smooth Bump and Rescaled `H^1((0, 1))` Bumps -/

section BumpConstruction

private structure BaseBump where
  φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ
  dφ₀ : EuclideanSpace ℝ (Fin 1) → ℝ
  hφ₀_cd : ContDiff ℝ (⊤ : ℕ∞) φ₀
  hdφ₀_cd : ContDiff ℝ (⊤ : ℕ∞) dφ₀
  hφ₀_ts : tsupport φ₀ ⊆ Metric.ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 4 : ℝ)
  hdφ₀_ts : tsupport dφ₀ ⊆ Metric.ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 4 : ℝ)
  hdφ₀_eq : ∀ x, dφ₀ x = fderiv ℝ φ₀ x (EuclideanSpace.single 0 (1 : ℝ))
  hint₀ : ∫ x, (φ₀ x) ^ 2 = 1

private lemma exists_baseBump : Nonempty BaseBump := by
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨ψ, hψ_ts, hψ_cs, hψ_cd, _, hψ_c⟩ :=
    exists_contDiff_tsupport_subset (x := c) (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  let dψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ lineDeriv ℝ ψ x e₀
  have hdψ_eq : ∀ x, dψ x = fderiv ℝ ψ x e₀ := fun x ↦
    (hψ_cd.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  have hdψ_cd : ContDiff ℝ (⊤ : ℕ∞) dψ := by
    have heq : dψ = fun x ↦ fderiv ℝ ψ x e₀ := funext hdψ_eq
    rw [heq]
    exact (hψ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdψ_ts : tsupport dψ ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport ψ)
    by_contra hnx
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hzero : EqOn ψ 0 (tsupport ψ)ᶜ := fun y hy ↦ by
      by_contra hy0
      exact hy (subset_tsupport ψ hy0)
    have hd0 : dψ x = 0 := by
      dsimp [dψ]
      rw [Filter.EventuallyEq.lineDeriv_eq
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hnx) hzero)]
      simp [lineDeriv]
    exact hx hd0
  have hI₀_pos : 0 < ∫ x, (ψ x) ^ 2 := by
    have hsq_cont : Continuous fun x ↦ (ψ x) ^ 2 := hψ_cd.continuous.pow 2
    have hsq_cs : HasCompactSupport fun x ↦ (ψ x) ^ 2 :=
      hψ_cs.comp_left (zero_pow two_ne_zero)
    have hsq_int : Integrable (fun x ↦ (ψ x) ^ 2) volume :=
      hsq_cont.integrable_of_hasCompactSupport hsq_cs
    have hnn : 0 ≤ ∫ x, (ψ x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun heq0 ↦ ?_
    have hae0 : (fun x ↦ (ψ x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp heq0.symm
    have hsq_eq : (fun x ↦ (ψ x) ^ 2) = 0 :=
      (hsq_cont.ae_eq_iff_eq volume continuous_zero).mp hae0
    have h0 : (ψ c) ^ 2 = 0 := congrFun hsq_eq c
    rw [hψ_c] at h0
    norm_num at h0
  let σ : ℝ := Real.sqrt (∫ x, (ψ x) ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hI₀_pos
  have hσ_sq : σ ^ 2 = ∫ x, (ψ x) ^ 2 := Real.sq_sqrt hI₀_pos.le
  let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ σ⁻¹ * ψ x
  let dφ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ σ⁻¹ * dψ x
  refine ⟨⟨φ₀, dφ₀, contDiff_const.mul hψ_cd, contDiff_const.mul hdψ_cd, ?_, ?_, ?_, ?_⟩⟩
  · refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport ψ)).trans hψ_ts
    exact subset_tsupport ψ (right_ne_zero_of_mul hx)
  · refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport dψ)).trans (hdψ_ts.trans hψ_ts)
    exact subset_tsupport dψ (right_ne_zero_of_mul hx)
  · intro x
    have hfd : HasFDerivAt φ₀ (σ⁻¹ • fderiv ℝ ψ x) x :=
      ((hψ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul σ⁻¹
    rw [hfd.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hdψ_eq x]
  · have heq : (fun x ↦ (φ₀ x) ^ 2) = fun x ↦ (σ⁻¹) ^ 2 * (ψ x) ^ 2 := by
      ext x; dsimp [φ₀]; ring
    rw [heq, integral_const_mul, ← hσ_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]

private def affineMap (h p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  h⁻¹ • (x - EuclideanSpace.single 0 p)

private lemma affineMap_sub_center (h p : ℝ) (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 1)) :
    affineMap h p x - EuclideanSpace.single 0 (1 / 2 : ℝ) =
      h⁻¹ • (x - EuclideanSpace.single 0 (p + h / 2)) := by
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp only [affineMap, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_eq_same]
  field_simp [hh.ne']
  ring

private lemma mem_closedBall_of_affineMap_mem_ball {h p : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : affineMap h p x ∈ Metric.ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 4 : ℝ)) :
    x ∈ Metric.closedBall (EuclideanSpace.single 0 (p + h / 2)) (h / 4) := by
  rw [Metric.mem_ball, dist_eq_norm, affineMap_sub_center h p hh x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh)] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hmul := (mul_lt_mul_of_pos_left hx hh).le
  rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul
  linarith

private lemma coord_bounds_of_mem_closedBall {h p : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (EuclideanSpace.single 0 (p + h / 2)) (h / 4)) :
    p + h / 4 ≤ x 0 ∧ x 0 ≤ p + 3 * h / 4 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  let y : EuclideanSpace ℝ (Fin 1) := x - EuclideanSpace.single 0 (p + h / 2)
  have h0 : ‖y 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
  have habs : |x 0 - (p + h / 2)| ≤ h / 4 := by
    have htrans : ‖y 0‖ ≤ h / 4 := h0.trans hx
    simpa [y, Real.norm_eq_abs, PiLp.sub_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_eq_same] using htrans
  rw [abs_le] at habs
  constructor <;> linarith

private lemma closedBall_subset_unitIntervalOpen {h p : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    (hph : p + h ≤ 1) :
    Metric.closedBall (EuclideanSpace.single 0 (p + h / 2)) (h / 4) ⊆
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := coord_bounds_of_mem_closedBall hx
  rw [SetLike.mem_coe, mem_unitIntervalOpen_iff]
  exact ⟨by linarith, by linarith⟩

private lemma integral_comp_affineMap {h p : ℝ} (hh : 0 < h)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), g (affineMap h p x) = h * ∫ x, g x := by
  have h1 : ∫ x : EuclideanSpace ℝ (Fin 1), g (affineMap h p x) =
      ∫ y : EuclideanSpace ℝ (Fin 1), g (h⁻¹ • y) := by
    simpa [affineMap] using MeasureTheory.integral_sub_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (h⁻¹ • y)) (EuclideanSpace.single 0 p)
  have h2 : ∫ y : EuclideanSpace ℝ (Fin 1), g (h⁻¹ • y) =
      ((h⁻¹) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))⁻¹ • ∫ z, g z := by
    simpa using MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) g h⁻¹
      (hR := (inv_pos.mpr hh).le)
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  rw [h1, h2, hfr, pow_one, inv_inv, smul_eq_mul]

private def bumpValFun (B : BaseBump) (a h p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a * B.φ₀ (affineMap h p x)

private def bumpDerFun (B : BaseBump) (a h p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a * h⁻¹ * B.dφ₀ (affineMap h p x)

private lemma contDiff_affineMap (h p : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (affineMap h p) :=
  (contDiff_id.sub contDiff_const).const_smul h⁻¹

private lemma contDiff_bumpValFun (B : BaseBump) (a h p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpValFun B a h p) :=
  contDiff_const.mul (B.hφ₀_cd.comp (contDiff_affineMap h p))

private lemma contDiff_bumpDerFun (B : BaseBump) (a h p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpDerFun B a h p) :=
  contDiff_const.mul (B.hdφ₀_cd.comp (contDiff_affineMap h p))

private lemma tsupport_bumpValFun_subset (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    tsupport (bumpValFun B a h p) ⊆
      Metric.closedBall (EuclideanSpace.single 0 (p + h / 2)) (h / 4) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  exact mem_closedBall_of_affineMap_mem_ball hh
    (B.hφ₀_ts (subset_tsupport B.φ₀ (right_ne_zero_of_mul hx)))

private lemma tsupport_bumpDerFun_subset (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    tsupport (bumpDerFun B a h p) ⊆
      Metric.closedBall (EuclideanSpace.single 0 (p + h / 2)) (h / 4) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  exact mem_closedBall_of_affineMap_mem_ball hh
    (B.hdφ₀_ts (subset_tsupport B.dφ₀ (right_ne_zero_of_mul hx)))

private lemma hasCompactSupport_bumpValFun (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    HasCompactSupport (bumpValFun B a h p) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
    (tsupport_bumpValFun_subset B a hh)

private lemma hasCompactSupport_bumpDerFun (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    HasCompactSupport (bumpDerFun B a h p) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
    (tsupport_bumpDerFun_subset B a hh)

private def mkSobolev1OfAffine (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    HilbertSobolevSpace unitIntervalOpen 1 :=
  let u₀ : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ((contDiff_bumpValFun B a h p).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_bumpValFun B a hh)).toLp (bumpValFun B a h p)
  let u₁ : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ((contDiff_bumpDerFun B a h p).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_bumpDerFun B a hh)).toLp (bumpDerFun B a h p)
  let u : MultiIndexLe 1 1 →
      Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun α ↦ if α = zeroMultiIndexLe 1 1 then u₀ else u₁
  HilbertSobolevSpace.mk u fun α ↦ by
    have hub : u (zeroMultiIndexLe 1 1) = u₀ := by simp [u]
    have hud : u derivIndex1D = u₁ := by simp [u, zeroMultiIndexLe_ne_derivIndex1D.symm]
    rw [hub]
    rcases multiIndexLe_one_one_cases α with rfl | rfl
    · rw [hub, zeroMultiIndexLe_val]
      exact hasMultiIndexWeakDeriv_zero (Lp.locallyIntegrableOn _ (by norm_num))
    · rw [hud, derivIndex1D_val, ← hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv]
      let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      have hweak : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
          (bumpValFun B a h p) (bumpDerFun B a h p) e₀ := by
        refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          ((contDiff_bumpValFun B a h p).continuous.locallyIntegrable.locallyIntegrableOn _)
          ((contDiff_bumpDerFun B a h p).continuous.locallyIntegrable.locallyIntegrableOn _)
          fun x _ ↦ ?_
        let LA : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
          h⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
        have hA_fd : HasFDerivAt (affineMap h p) LA x := by
          have hsub : HasFDerivAt (fun y ↦ y - EuclideanSpace.single 0 p)
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
            (hasFDerivAt_id x).sub_const _
          exact hsub.const_smul h⁻¹
        have hφ_fd : HasFDerivAt B.φ₀ (fderiv ℝ B.φ₀ (affineMap h p x)) (affineMap h p x) :=
          (B.hφ₀_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
        have hcomp := ((hφ_fd.comp x hA_fd).const_mul a).hasLineDerivAt e₀
        have heq_val : (a • ((fderiv ℝ B.φ₀ (affineMap h p x)).comp LA)) e₀ =
            bumpDerFun B a h p x := by
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            LA, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul, bumpDerFun]
          dsimp only [e₀]
          rw [← B.hdφ₀_eq]
          ring
        rwa [heq_val] at hcomp
      have hae0 : bumpValFun B a h p =ᵐ[volume.restrict
            (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))] (u₀ : _ → ℝ) :=
        ((contDiff_bumpValFun B a h p).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_bumpValFun B a hh)).coeFn_toLp.symm
      have hae1 : bumpDerFun B a h p =ᵐ[volume.restrict
            (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))] (u₁ : _ → ℝ) :=
        ((contDiff_bumpDerFun B a h p).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_bumpDerFun B a hh)).coeFn_toLp.symm
      exact (hweak.congr_ae hae0).congr_ae_deriv hae1

private lemma mkSobolev1OfAffine_value_ae (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    ((mkSobolev1OfAffine B a hh (p := p)).value : _ → ℝ) =ᵐ[volume.restrict
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))] bumpValFun B a h p := by
  dsimp [mkSobolev1OfAffine]
  rw [HilbertSobolevSpace.value_mk]
  simp only [↓reduceIte]
  exact ((contDiff_bumpValFun B a h p).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_bumpValFun B a hh)).coeFn_toLp

private lemma mkSobolev1OfAffine_deriv_ae (B : BaseBump) (a : ℝ) {h p : ℝ} (hh : 0 < h) :
    ((mkSobolev1OfAffine B a hh (p := p)).weakDeriv derivIndex1D : _ → ℝ) =ᵐ[volume.restrict
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))] bumpDerFun B a h p := by
  dsimp [mkSobolev1OfAffine]
  rw [HilbertSobolevSpace.weakDeriv_mk]
  simp only [zeroMultiIndexLe_ne_derivIndex1D.symm, ↓reduceIte]
  exact ((contDiff_bumpDerFun B a h p).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_bumpDerFun B a hh)).coeFn_toLp

private lemma mkSobolev1OfAffine_value_norm_sq (B : BaseBump) (a : ℝ) {h p : ℝ}
    (hh : 0 < h) (hp : 0 ≤ p) (hph : p + h ≤ 1) :
    ‖(mkSobolev1OfAffine B a hh (p := p)).value‖ ^ 2 = a ^ 2 * h := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral]
  have hae : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (mkSobolev1OfAffine B a hh (p := p)).value x *
          (mkSobolev1OfAffine B a hh (p := p)).value x =
      ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (bumpValFun B a h p x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [mkSobolev1OfAffine_value_ae B a hh (p := p)] with x hx
    rw [hx, sq]
  have hfull : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (bumpValFun B a h p x) ^ 2 = ∫ x, (bumpValFun B a h p x) ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ tsupport (bumpValFun B a h p) := fun hm ↦
      hx (closedBall_subset_unitIntervalOpen hh hp hph (tsupport_bumpValFun_subset B a hh hm))
    have h0 : bumpValFun B a h p x = 0 := by
      by_contra hnz
      exact hnx (subset_tsupport _ hnz)
    simp [h0]
  have hmul : (fun x ↦ (bumpValFun B a h p x) ^ 2) =
      fun x ↦ a ^ 2 * (B.φ₀ (affineMap h p x)) ^ 2 := by
    ext x; dsimp [bumpValFun]; ring
  rw [hae, hfull, hmul, integral_const_mul, integral_comp_affineMap hh (fun x ↦ (B.φ₀ x) ^ 2),
    B.hint₀, mul_one]

private lemma mkSobolev1OfAffine_deriv_norm_sq (B : BaseBump) (a : ℝ) {h p : ℝ}
    (hh : 0 < h) (hp : 0 ≤ p) (hph : p + h ≤ 1) :
    ‖(mkSobolev1OfAffine B a hh (p := p)).weakDeriv derivIndex1D‖ ^ 2 =
      a ^ 2 * h⁻¹ * ∫ x, (B.dφ₀ x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral]
  have hae : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (mkSobolev1OfAffine B a hh (p := p)).weakDeriv derivIndex1D x *
          (mkSobolev1OfAffine B a hh (p := p)).weakDeriv derivIndex1D x =
      ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (bumpDerFun B a h p x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [mkSobolev1OfAffine_deriv_ae B a hh (p := p)] with x hx
    rw [hx, sq]
  have hfull : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (bumpDerFun B a h p x) ^ 2 = ∫ x, (bumpDerFun B a h p x) ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ tsupport (bumpDerFun B a h p) := fun hm ↦
      hx (closedBall_subset_unitIntervalOpen hh hp hph (tsupport_bumpDerFun_subset B a hh hm))
    have h0 : bumpDerFun B a h p x = 0 := by
      by_contra hnz
      exact hnx (subset_tsupport _ hnz)
    simp [h0]
  have hmul : (fun x ↦ (bumpDerFun B a h p x) ^ 2) =
      fun x ↦ (a * h⁻¹) ^ 2 * (B.dφ₀ (affineMap h p x)) ^ 2 := by
    ext x; dsimp [bumpDerFun]; ring
  rw [hae, hfull, hmul, integral_const_mul, integral_comp_affineMap hh (fun x ↦ (B.dφ₀ x) ^ 2)]
  field_simp [hh.ne']

private lemma mkSobolev1OfAffine_inner_zero_of_disjoint (B : BaseBump)
    {a₁ a₂ h₁ h₂ p₁ p₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hdisj : p₁ + 3 * h₁ / 4 < p₂ + h₂ / 4 ∨ p₂ + 3 * h₂ / 4 < p₁ + h₁ / 4) :
    ⟪(mkSobolev1OfAffine B a₁ hh₁ (p := p₁)).value,
        (mkSobolev1OfAffine B a₂ hh₂ (p := p₂)).value⟫_ℝ = 0 ∧
      ⟪mkSobolev1OfAffine B a₁ hh₁ (p := p₁),
        mkSobolev1OfAffine B a₂ hh₂ (p := p₂)⟫_ℝ = 0 := by
  have hmul_val : ∀ x, bumpValFun B a₁ h₁ p₁ x * bumpValFun B a₂ h₂ p₂ x = 0 := by
    intro x
    by_contra hnz
    have h1 := coord_bounds_of_mem_closedBall
      (tsupport_bumpValFun_subset B a₁ hh₁ (subset_tsupport _ (left_ne_zero_of_mul hnz)))
    have h2 := coord_bounds_of_mem_closedBall
      (tsupport_bumpValFun_subset B a₂ hh₂ (subset_tsupport _ (right_ne_zero_of_mul hnz)))
    rcases hdisj with hlt | hlt <;> linarith
  have hmul_der : ∀ x, bumpDerFun B a₁ h₁ p₁ x * bumpDerFun B a₂ h₂ p₂ x = 0 := by
    intro x
    by_contra hnz
    have h1 := coord_bounds_of_mem_closedBall
      (tsupport_bumpDerFun_subset B a₁ hh₁ (subset_tsupport _ (left_ne_zero_of_mul hnz)))
    have h2 := coord_bounds_of_mem_closedBall
      (tsupport_bumpDerFun_subset B a₂ hh₂ (subset_tsupport _ (right_ne_zero_of_mul hnz)))
    rcases hdisj with hlt | hlt <;> linarith
  have hval_int : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (mkSobolev1OfAffine B a₁ hh₁ (p := p₁)).value x *
          (mkSobolev1OfAffine B a₂ hh₂ (p := p₂)).value x = 0 := by
    have hae : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          (mkSobolev1OfAffine B a₁ hh₁ (p := p₁)).value x *
            (mkSobolev1OfAffine B a₂ hh₂ (p := p₂)).value x =
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [mkSobolev1OfAffine_value_ae B a₁ hh₁ (p := p₁),
        mkSobolev1OfAffine_value_ae B a₂ hh₂ (p := p₂)] with x hx1 hx2
      rw [hx1, hx2, hmul_val x]
    rw [hae, integral_zero]
  have hder_int : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (mkSobolev1OfAffine B a₁ hh₁ (p := p₁)).weakDeriv derivIndex1D x *
          (mkSobolev1OfAffine B a₂ hh₂ (p := p₂)).weakDeriv derivIndex1D x = 0 := by
    have hae : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          (mkSobolev1OfAffine B a₁ hh₁ (p := p₁)).weakDeriv derivIndex1D x *
            (mkSobolev1OfAffine B a₂ hh₂ (p := p₂)).weakDeriv derivIndex1D x =
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [mkSobolev1OfAffine_deriv_ae B a₁ hh₁ (p := p₁),
        mkSobolev1OfAffine_deriv_ae B a₂ hh₂ (p := p₂)] with x hx1 hx2
      rw [hx1, hx2, hmul_der x]
    rw [hae, integral_zero]
  refine ⟨by rw [l2_inner_eq_integral, hval_int], ?_⟩
  rw [HilbertSobolevSpace.inner_eq_sum_integral]
  have huniv : (Finset.univ : Finset (MultiIndexLe 1 1)) =
      {zeroMultiIndexLe 1 1, derivIndex1D} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact multiIndexLe_one_one_cases α
  rw [huniv, Finset.sum_pair zeroMultiIndexLe_ne_derivIndex1D,
    HilbertSobolevSpace.weakDeriv_zero, HilbertSobolevSpace.weakDeriv_zero, hval_int, hder_int,
    add_zero]

end BumpConstruction

/-! ### Section 2: Orthogonality, Compactness, and McShane–Whitney Extension Helpers -/

section CounterexampleHelpers

private lemma norm_sum_sq_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (u : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℝ = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (u i)
  · intro j hj hji
    exact horth i hi j hj hji.symm
  · intro hi'
    exact (hi' hi).elim

private lemma norm_sobolevZero_eq_norm_value (u : HilbertSobolevSpace unitIntervalOpen 0) :
    ‖u‖ = ‖u.value‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.value‖ ^ 2 := by
    rw [u.norm_sq_eq_sum_norm_sq]
    have huniv : (Finset.univ : Finset (MultiIndexLe 1 0)) = {zeroMultiIndexLe 1 0} := by
      ext α
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      ext i
      rw [zeroMultiIndexLe_val, Pi.zero_apply]
      have hle : α.1 i ≤ multiIndexOrder α.1 := by
        rw [multiIndexOrder_def]
        exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (hle.trans α.2)
    rw [huniv, Finset.sum_singleton, HilbertSobolevSpace.weakDeriv_zero]
  nlinarith [norm_nonneg u, norm_nonneg u.value]

private lemma value_sub_eq {Ω : Opens (EuclideanSpace ℝ (Fin 1))} {s : ℕ}
    (u v : HilbertSobolevSpace Ω s) :
    (u - v).value = u.value - v.value := by
  rw [sub_eq_add_neg, HilbertSobolevSpace.value_add, ← neg_one_smul ℝ v,
    HilbertSobolevSpace.value_smul, neg_one_smul, sub_eq_add_neg]

private lemma value_sum_eq {Ω : Opens (EuclideanSpace ℝ (Fin 1))} {s : ℕ} {ι : Type*}
    (t : Finset ι) (g : ι → HilbertSobolevSpace Ω s) :
    (∑ i ∈ t, g i).value = ∑ i ∈ t, (g i).value := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, HilbertSobolevSpace.value_add, ih, Finset.sum_insert ha]

private def mcshaneExt {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (p : ι → E) (val : ι → ℝ) (u : E) : ℝ :=
  ⨅ i : ι, (val i + ‖u - p i‖)

private lemma mcshaneExt_bddBelow {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (p : ι → E) (val : ι → ℝ) (hnn : ∀ i, 0 ≤ val i) (u : E) :
    BddBelow (Set.range fun i : ι ↦ val i + ‖u - p i‖) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact add_nonneg (hnn i) (norm_nonneg _)⟩

private lemma mcshaneExt_apply_eq {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (p : ι → E) (val : ι → ℝ) (hnn : ∀ i, 0 ≤ val i)
    (hlip : ∀ i j, |val i - val j| ≤ ‖p i - p j‖) (j : ι) :
    mcshaneExt p val (p j) = val j := by
  apply le_antisymm
  · calc mcshaneExt p val (p j)
        ≤ val j + ‖p j - p j‖ := ciInf_le (mcshaneExt_bddBelow p val hnn (p j)) j
      _ = val j := by simp
  · have : Nonempty ι := ⟨j⟩
    refine le_ciInf fun i ↦ ?_
    have h1 := (le_abs_self (val j - val i)).trans (hlip j i)
    linarith

private lemma mcshaneExt_one_lip {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    [Nonempty ι] (p : ι → E) (val : ι → ℝ) (hnn : ∀ i, 0 ≤ val i) (u v : E) :
    |mcshaneExt p val u - mcshaneExt p val v| ≤ ‖u - v‖ := by
  have hle : ∀ x y : E, mcshaneExt p val x - mcshaneExt p val y ≤ ‖x - y‖ := by
    intro x y
    suffices h : mcshaneExt p val x - ‖x - y‖ ≤ mcshaneExt p val y by linarith
    refine le_ciInf fun i ↦ ?_
    have hci : mcshaneExt p val x ≤ val i + ‖x - p i‖ :=
      ciInf_le (mcshaneExt_bddBelow p val hnn x) i
    have htri : ‖x - p i‖ ≤ ‖x - y‖ + ‖y - p i‖ := norm_sub_le_norm_sub_add_norm_sub x y (p i)
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hle u v, by rw [norm_sub_rev]; exact hle v u⟩

private lemma isCompact_range_of_decay {E : Type*} [NormedAddCommGroup E]
    (m : ℕ → ℕ)
    (f : ∀ k : ℕ, {b : Fin (m k) → Bool // b ≠ fun _ ↦ false} → E)
    (pt : Option (Σ k : ℕ, {b : Fin (m k) → Bool // b ≠ fun _ ↦ false}) → E)
    (hpt_none : pt none = 0)
    (hpt_some : ∀ k b, pt (some ⟨k, b⟩) = f k b)
    (hdecay : ∀ k b, ‖f k b‖ ^ 2 ≤ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) :
    IsCompact (Set.range pt) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have h0_mem : (0 : E) ∈ Set.range pt := ⟨none, hpt_none⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov h0_mem)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (hU i₀) 0 hi₀
  let N : ℕ := Nat.ceil (r ^ 2)⁻¹ + 1
  have hN_lt : ((2 ^ (N + 1) : ℕ) : ℝ)⁻¹ < r ^ 2 := by
    have h1 : (r ^ 2)⁻¹ < (N : ℝ) := by
      have hceil : (r ^ 2)⁻¹ ≤ (Nat.ceil (r ^ 2)⁻¹ : ℝ) := Nat.le_ceil _
      dsimp [N]; push_cast; linarith
    have h2 : (N : ℝ) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2 ^ (N + 1) from
        (Nat.le_succ N).trans (Nat.lt_two_pow_self (n := N + 1)).le)
    have h3 : (r ^ 2)⁻¹ < ((2 ^ (N + 1) : ℕ) : ℝ) := h1.trans_le h2
    have hpos2 : (0 : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by positivity
    have hinv := (inv_lt_inv₀ hpos2 (inv_pos.mpr (sq_pos_of_pos hr_pos))).mpr h3
    rwa [inv_inv] at hinv
  have htail : ∀ k : ℕ, N ≤ k →
      ∀ b : {b : Fin (m k) → Bool // b ≠ fun _ ↦ false}, f k b ∈ U i₀ := by
    intro k hk b
    apply hr_ball
    rw [Metric.mem_ball, dist_zero_right]
    have hpow_le : ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ≤ ((2 ^ (N + 1) : ℕ) : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsq : ‖f k b‖ ^ 2 < r ^ 2 := (hdecay k b).trans_lt (hpow_le.trans_lt hN_lt)
    nlinarith [norm_nonneg (f k b), hr_pos]
  let Small := Σ k : Fin N, {b : Fin (m k.1) → Bool // b ≠ fun _ ↦ false}
  have hpick : ∀ q : Small, ∃ i : ι, f q.1.1 q.2 ∈ U i := fun q ↦
    Set.mem_iUnion.mp (hcov ⟨some ⟨q.1.1, q.2⟩, hpt_some q.1.1 q.2⟩)
  classical
  let t : Finset ι := insert i₀ (Finset.univ.image fun q : Small ↦ Classical.choose (hpick q))
  refine ⟨t, ?_⟩
  rintro _ ⟨x, rfl⟩
  cases x with
  | none =>
      rw [hpt_none]
      exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) hi₀
  | some p =>
      rcases p with ⟨k, b⟩
      rw [hpt_some]
      by_cases hk : k < N
      · let q : Small := ⟨⟨k, hk⟩, b⟩
        refine Set.mem_biUnion (Finset.mem_insert_of_mem ?_) (Classical.choose_spec (hpick q))
        exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
      · exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) (htail k (Nat.not_lt.mp hk) b)

end CounterexampleHelpers

/-! ### Section 3: Dyadic Bump Family and Separation Helpers -/

section DyadicCounterexample

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

private lemma eq_one_of_sq_eq_one_nonneg {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = 1) : x = 1 := by
  nlinarith

private lemma one_le_of_one_add_sq_eq_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = 1 + y ^ 2) :
    1 ≤ x := by
  nlinarith [sq_nonneg y]

private def baseDerivL2 (B : BaseBump) : ℝ := ∫ x, (B.dφ₀ x) ^ 2

private lemma baseDerivL2_nonneg (B : BaseBump) : 0 ≤ baseDerivL2 B :=
  integral_nonneg fun _ ↦ sq_nonneg _

private def baseK₀ (B : BaseBump) : ℕ := Nat.ceil (Real.sqrt (1 + baseDerivL2 B)) + 1

private lemma one_le_baseK₀ (B : BaseBump) : 1 ≤ baseK₀ B := by
  dsimp [baseK₀]; omega

private lemma one_add_baseDerivL2_le_sq (B : BaseBump) :
    1 + baseDerivL2 B ≤ (baseK₀ B : ℝ) ^ 2 := by
  have hD₀ : 0 ≤ baseDerivL2 B := baseDerivL2_nonneg B
  have hle : Real.sqrt (1 + baseDerivL2 B) ≤ (baseK₀ B : ℝ) := by
    have h1 : Real.sqrt (1 + baseDerivL2 B) ≤ (Nat.ceil (Real.sqrt (1 + baseDerivL2 B)) : ℝ) :=
      Nat.le_ceil _
    dsimp [baseK₀]; push_cast; linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
  rw [Real.mul_self_sqrt (by linarith)] at hsq
  simpa [sq] using hsq

private def dyadicM (K₀ k : ℕ) : ℕ := 2 * (3 * K₀ + 9 * (k + 1) + 20) + 128

private def dyadicP (K₀ k : ℕ) : ℕ := (k + 1) * 4 * K₀ * 2 ^ (2 * k + 2) * (dyadicM K₀ k) ^ 2

private def dyadicH (K₀ k : ℕ) : ℝ := ((2 ^ (k + 1) * dyadicM K₀ k : ℕ) : ℝ)⁻¹

private def dyadicA (K₀ k : ℕ) : ℝ := ((K₀ * 2 ^ (k + 1) * dyadicM K₀ k : ℕ) : ℝ)⁻¹

private def dyadicDelta (K₀ k : ℕ) : ℝ := dyadicA K₀ k * Real.sqrt (dyadicH K₀ k)

private def dyadicLeft (K₀ k : ℕ) (j : Fin (dyadicM K₀ k)) : ℝ :=
  ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ + (j.1 : ℝ) * dyadicH K₀ k

private lemma dyadicM_pos (K₀ k : ℕ) : 0 < dyadicM K₀ k := by
  dsimp [dyadicM]; omega

private lemma dyadicH_pos (K₀ k : ℕ) : 0 < dyadicH K₀ k := by
  dsimp [dyadicH]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (dyadicM_pos K₀ k)))

private lemma dyadicH_le_one (K₀ k : ℕ) : dyadicH K₀ k ≤ 1 := by
  dsimp [dyadicH]
  have hge : 1 ≤ 2 ^ (k + 1) * dyadicM K₀ k :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (dyadicM_pos K₀ k)
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hge)

private lemma dyadicA_eq (K₀ k : ℕ) : dyadicA K₀ k = (K₀ : ℝ)⁻¹ * dyadicH K₀ k := by
  dsimp [dyadicA, dyadicH]
  push_cast
  rw [mul_assoc, mul_inv]

private lemma dyadicDelta_pos {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (k : ℕ) : 0 < dyadicDelta K₀ k := by
  dsimp [dyadicDelta]
  rw [dyadicA_eq]
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  exact mul_pos (mul_pos (inv_pos.mpr hK₀_pos) (dyadicH_pos K₀ k))
    (Real.sqrt_pos.mpr (dyadicH_pos K₀ k))

private lemma dyadicLeft_nonneg (K₀ k : ℕ) (j : Fin (dyadicM K₀ k)) :
    0 ≤ dyadicLeft K₀ k j := by
  dsimp [dyadicLeft]
  exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (dyadicH_pos K₀ k).le)

private lemma dyadicLeft_add_h_le (K₀ k : ℕ) (j : Fin (dyadicM K₀ k)) :
    dyadicLeft K₀ k j + dyadicH K₀ k ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  dsimp [dyadicLeft, dyadicH]
  have hj : (j.1 : ℝ) + 1 ≤ (dyadicM K₀ k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  have hpos_m : (0 : ℝ) < (dyadicM K₀ k : ℝ) := Nat.cast_pos.mpr (dyadicM_pos K₀ k)
  have hpos_2 : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  have hstep : ((j.1 : ℝ) + 1) * ((2 ^ (k + 1) * dyadicM K₀ k : ℕ) : ℝ)⁻¹ ≤
      ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
    have hmul_le : ((j.1 : ℝ) + 1) * ((2 ^ (k + 1) * dyadicM K₀ k : ℕ) : ℝ)⁻¹ ≤
        (dyadicM K₀ k : ℝ) * ((2 ^ (k + 1) * dyadicM K₀ k : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    refine hmul_le.trans_eq ?_
    push_cast
    field_simp [hpos_m.ne', hpos_2.ne']
  have hdouble : ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ + ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ =
      ((2 ^ k : ℕ) : ℝ)⁻¹ := by
    have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [hpow]
    have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h2k]
    ring
  linarith

private lemma dyadicLeft_add_h_le_one (K₀ k : ℕ) (j : Fin (dyadicM K₀ k)) :
    dyadicLeft K₀ k j + dyadicH K₀ k ≤ 1 :=
  (dyadicLeft_add_h_le K₀ k j).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow))

private def dyadicBump (B : BaseBump) (k : ℕ) (j : Fin (dyadicM (baseK₀ B) k)) :
    HilbertSobolevSpace unitIntervalOpen 1 :=
  mkSobolev1OfAffine B (dyadicA (baseK₀ B) k) (h := dyadicH (baseK₀ B) k)
    (p := dyadicLeft (baseK₀ B) k j) (dyadicH_pos (baseK₀ B) k)

private lemma dyadicBump_value_norm_sq (B : BaseBump) (k : ℕ) (j : Fin (dyadicM (baseK₀ B) k)) :
    ‖(dyadicBump B k j).value‖ ^ 2 = (dyadicDelta (baseK₀ B) k) ^ 2 := by
  dsimp [dyadicBump, dyadicDelta]
  rw [mkSobolev1OfAffine_value_norm_sq B (dyadicA (baseK₀ B) k) (dyadicH_pos _ k)
    (dyadicLeft_nonneg _ k j) (dyadicLeft_add_h_le_one _ k j),
    mul_pow, Real.sq_sqrt (dyadicH_pos _ k).le]

private lemma dyadicBump_norm_sq_le (B : BaseBump) (k : ℕ) (j : Fin (dyadicM (baseK₀ B) k)) :
    ‖dyadicBump B k j‖ ^ 2 ≤ dyadicH (baseK₀ B) k := by
  rw [hilbertSobolevOne_norm_sq_eq]
  dsimp [dyadicBump]
  rw [mkSobolev1OfAffine_value_norm_sq B (dyadicA (baseK₀ B) k) (dyadicH_pos _ k)
      (dyadicLeft_nonneg _ k j) (dyadicLeft_add_h_le_one _ k j),
    mkSobolev1OfAffine_deriv_norm_sq B (dyadicA (baseK₀ B) k) (dyadicH_pos _ k)
      (dyadicLeft_nonneg _ k j) (dyadicLeft_add_h_le_one _ k j)]
  let K₀ := baseK₀ B
  let D₀ := baseDerivL2 B
  let hk := dyadicH K₀ k
  change dyadicA K₀ k ^ 2 * hk + dyadicA K₀ k ^ 2 * hk⁻¹ * D₀ ≤ hk
  rw [dyadicA_eq K₀ k]
  have hK₀ : 1 ≤ K₀ := one_le_baseK₀ B
  have hK₀_ne : (K₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh_p : 0 < hk := dyadicH_pos K₀ k
  have hh_le : hk ≤ 1 := dyadicH_le_one K₀ k
  have hcube : hk ^ 3 ≤ hk := by
    have hsq1 : hk ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h1 : ((K₀ : ℝ)⁻¹ * hk) ^ 2 * hk + ((K₀ : ℝ)⁻¹ * hk) ^ 2 * hk⁻¹ * D₀ =
      ((K₀ : ℝ) ^ 2)⁻¹ * (hk ^ 3 + hk * D₀) := by
    field_simp [hK₀_ne, hh_p.ne']
  rw [h1]
  have h2 : hk ^ 3 + hk * D₀ ≤ hk * (K₀ : ℝ) ^ 2 := by
    have h2a : hk ^ 3 + hk * D₀ ≤ hk * (1 + D₀) := by linarith
    have h2b : hk * (1 + D₀) ≤ hk * (K₀ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (one_add_baseDerivL2_le_sq B) hh_p.le
    exact h2a.trans h2b
  calc ((K₀ : ℝ) ^ 2)⁻¹ * (hk ^ 3 + hk * D₀)
      ≤ ((K₀ : ℝ) ^ 2)⁻¹ * (hk * (K₀ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = hk := by field_simp [hK₀_ne]

private lemma dyadicBump_orth (B : BaseBump) {k₁ k₂ : ℕ}
    {j₁ : Fin (dyadicM (baseK₀ B) k₁)} {j₂ : Fin (dyadicM (baseK₀ B) k₂)}
    (hne : (⟨k₁, j₁⟩ : Σ k, Fin (dyadicM (baseK₀ B) k)) ≠ ⟨k₂, j₂⟩) :
    ⟪(dyadicBump B k₁ j₁).value, (dyadicBump B k₂ j₂).value⟫_ℝ = 0 ∧
      ⟪dyadicBump B k₁ j₁, dyadicBump B k₂ j₂⟫_ℝ = 0 := by
  refine mkSobolev1OfAffine_inner_zero_of_disjoint B (dyadicH_pos _ k₁) (dyadicH_pos _ k₂) ?_
  by_cases hk : k₁ = k₂
  · subst hk
    have hjne : j₁.1 ≠ j₂.1 := fun hval ↦ hne (by congr 1; exact Fin.ext hval)
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · left
      have hstep : dyadicLeft (baseK₀ B) k₁ j₁ + dyadicH (baseK₀ B) k₁ ≤
          dyadicLeft (baseK₀ B) k₁ j₂ := by
        dsimp [dyadicLeft]
        have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [dyadicH_pos (baseK₀ B) k₁]
      linarith [dyadicH_pos (baseK₀ B) k₁]
    · right
      have hstep : dyadicLeft (baseK₀ B) k₁ j₂ + dyadicH (baseK₀ B) k₁ ≤
          dyadicLeft (baseK₀ B) k₁ j₁ := by
        dsimp [dyadicLeft]
        have h1 : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith [dyadicH_pos (baseK₀ B) k₁]
      linarith [dyadicH_pos (baseK₀ B) k₁]
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · right
      have hpow : ((2 ^ k₂ : ℕ) : ℝ)⁻¹ ≤ ((2 ^ (k₁ + 1) : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hup := (dyadicLeft_add_h_le (baseK₀ B) k₂ j₂).trans hpow
      have hlo : ((2 ^ (k₁ + 1) : ℕ) : ℝ)⁻¹ ≤ dyadicLeft (baseK₀ B) k₁ j₁ := by
        dsimp [dyadicLeft]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j₁.1) (dyadicH_pos (baseK₀ B) k₁).le]
      linarith [dyadicH_pos (baseK₀ B) k₁, dyadicH_pos (baseK₀ B) k₂]
    · left
      have hpow : ((2 ^ k₁ : ℕ) : ℝ)⁻¹ ≤ ((2 ^ (k₂ + 1) : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hup := (dyadicLeft_add_h_le (baseK₀ B) k₁ j₁).trans hpow
      have hlo : ((2 ^ (k₂ + 1) : ℕ) : ℝ)⁻¹ ≤ dyadicLeft (baseK₀ B) k₂ j₂ := by
        dsimp [dyadicLeft]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j₂.1) (dyadicH_pos (baseK₀ B) k₂).le]
      linarith [dyadicH_pos (baseK₀ B) k₁, dyadicH_pos (baseK₀ B) k₂]

private abbrev DyadicBool (K₀ k : ℕ) :=
  {b : Fin (dyadicM K₀ k) → Bool // b ≠ fun _ ↦ false}

private abbrev DyadicIdx (K₀ : ℕ) := Option (Σ k : ℕ, DyadicBool K₀ k)

private def dyadicComb (B : BaseBump) (k : ℕ) (b : DyadicBool (baseK₀ B) k) :
    HilbertSobolevSpace unitIntervalOpen 1 :=
  ∑ j : Fin (dyadicM (baseK₀ B) k), (if b.1 j then (1 : ℝ) else 0) • dyadicBump B k j

private def dyadicPt (B : BaseBump) :
    DyadicIdx (baseK₀ B) → HilbertSobolevSpace unitIntervalOpen 1
  | none => 0
  | some ⟨k, b⟩ => dyadicComb B k b

private lemma dyadicComb_norm_sq_le (B : BaseBump) (k : ℕ) (b : DyadicBool (baseK₀ B) k) :
    ‖dyadicComb B k b‖ ^ 2 ≤ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
  dsimp [dyadicComb]
  rw [norm_sum_sq_of_orth Finset.univ _ (fun i _ j _ hij ↦ by
    rw [inner_smul_left, inner_smul_right, (dyadicBump_orth B (by simp [hij])).2]
    simp)]
  calc ∑ j : Fin (dyadicM (baseK₀ B) k),
          ‖(if b.1 j then (1 : ℝ) else 0) • dyadicBump B k j‖ ^ 2
      ≤ ∑ j : Fin (dyadicM (baseK₀ B) k), ‖dyadicBump B k j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        split_ifs <;> simp
    _ ≤ ∑ _j : Fin (dyadicM (baseK₀ B) k), dyadicH (baseK₀ B) k :=
        Finset.sum_le_sum fun j _ ↦ dyadicBump_norm_sq_le B k j
    _ = (dyadicM (baseK₀ B) k : ℝ) * dyadicH (baseK₀ B) k := by simp
    _ = ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
        dsimp [dyadicH]
        have hm_ne : (dyadicM (baseK₀ B) k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (dyadicM_pos (baseK₀ B) k).ne'
        have h2_ne : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hm_ne, h2_ne]

private lemma dyadicComb_value_norm_ge (B : BaseBump) (k : ℕ) (b : DyadicBool (baseK₀ B) k) :
    dyadicDelta (baseK₀ B) k ≤ ‖(dyadicComb B k b).value‖ := by
  have hex : ∃ j₀ : Fin (dyadicM (baseK₀ B) k), b.1 j₀ = true := by
    by_contra hall
    push Not at hall
    apply b.2
    funext j
    cases hb : b.1 j with
    | false => rfl
    | true => exact (hall j hb).elim
  rcases hex with ⟨j₀, hj₀⟩
  have hval_eq : (dyadicComb B k b).value =
      ∑ j : Fin (dyadicM (baseK₀ B) k),
        (if b.1 j then (1 : ℝ) else 0) • (dyadicBump B k j).value := by
    dsimp [dyadicComb]
    rw [value_sum_eq]
    refine Finset.sum_congr rfl fun j _ ↦ HilbertSobolevSpace.value_smul _ _
  have hsq : (dyadicDelta (baseK₀ B) k) ^ 2 ≤ ‖(dyadicComb B k b).value‖ ^ 2 := by
    rw [hval_eq, norm_sum_sq_of_orth Finset.univ _ (fun i _ j _ hij ↦ by
      rw [inner_smul_left, inner_smul_right, (dyadicBump_orth B (by simp [hij])).1]
      simp)]
    have hterm := Finset.single_le_sum (f := fun j : Fin (dyadicM (baseK₀ B) k) ↦
        ‖(if b.1 j then (1 : ℝ) else 0) • (dyadicBump B k j).value‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    simpa [hj₀, dyadicBump_value_norm_sq B k j₀] using hterm
  exact le_of_sq_le_sq_nonneg (norm_nonneg _) hsq

private lemma dyadicComb_same_sep (B : BaseBump) (k : ℕ)
    (b₁ b₂ : DyadicBool (baseK₀ B) k) (hne : b₁ ≠ b₂) :
    dyadicDelta (baseK₀ B) k ≤ ‖(dyadicComb B k b₁).value - (dyadicComb B k b₂).value‖ := by
  have hex : ∃ j₀ : Fin (dyadicM (baseK₀ B) k), b₁.1 j₀ ≠ b₂.1 j₀ := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (funext hall))
  rcases hex with ⟨j₀, hj₀⟩
  have hsub_eq : (dyadicComb B k b₁).value - (dyadicComb B k b₂).value =
      ∑ j : Fin (dyadicM (baseK₀ B) k),
        ((if b₁.1 j then (1 : ℝ) else 0) - (if b₂.1 j then (1 : ℝ) else 0)) •
          (dyadicBump B k j).value := by
    dsimp [dyadicComb]
    rw [value_sum_eq, value_sum_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HilbertSobolevSpace.value_smul, HilbertSobolevSpace.value_smul, sub_smul]
  have hsq : (dyadicDelta (baseK₀ B) k) ^ 2 ≤
      ‖(dyadicComb B k b₁).value - (dyadicComb B k b₂).value‖ ^ 2 := by
    rw [hsub_eq, norm_sum_sq_of_orth Finset.univ _ (fun i _ j _ hij ↦ by
      rw [inner_smul_left, inner_smul_right, (dyadicBump_orth B (by simp [hij])).1]
      simp)]
    have hterm := Finset.single_le_sum (f := fun j : Fin (dyadicM (baseK₀ B) k) ↦
        ‖((if b₁.1 j then (1 : ℝ) else 0) - (if b₂.1 j then (1 : ℝ) else 0)) •
          (dyadicBump B k j).value‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have habs : |(if b₁.1 j₀ then (1 : ℝ) else 0) - (if b₂.1 j₀ then (1 : ℝ) else 0)| = 1 := by
      cases h1 : b₁.1 j₀ <;> cases h2 : b₂.1 j₀ <;> simp_all
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul, dyadicBump_value_norm_sq B k j₀] at hterm
    exact hterm
  exact le_of_sq_le_sq_nonneg (norm_nonneg _) hsq

private lemma dyadicComb_diff_sep (B : BaseBump) {k₁ k₂ : ℕ}
    (b₁ : DyadicBool (baseK₀ B) k₁) (b₂ : DyadicBool (baseK₀ B) k₂) (hk : k₁ ≠ k₂) :
    max (dyadicDelta (baseK₀ B) k₁) (dyadicDelta (baseK₀ B) k₂) ≤
      ‖(dyadicComb B k₁ b₁).value - (dyadicComb B k₂ b₂).value‖ := by
  have horth : ⟪(dyadicComb B k₁ b₁).value, (dyadicComb B k₂ b₂).value⟫_ℝ = 0 := by
    dsimp [dyadicComb]
    rw [value_sum_eq, value_sum_eq, sum_inner]
    refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    rw [HilbertSobolevSpace.value_smul, HilbertSobolevSpace.value_smul,
      inner_smul_left, inner_smul_right,
      (dyadicBump_orth B (by intro heq; cases heq; exact hk rfl)).1]
    simp
  have hpyth : ‖(dyadicComb B k₁ b₁).value - (dyadicComb B k₂ b₂).value‖ ^ 2 =
      ‖(dyadicComb B k₁ b₁).value‖ ^ 2 + ‖(dyadicComb B k₂ b₂).value‖ ^ 2 := by
    rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
  have hsq1 : (dyadicDelta (baseK₀ B) k₁) ^ 2 ≤
      ‖(dyadicComb B k₁ b₁).value - (dyadicComb B k₂ b₂).value‖ ^ 2 := by
    rw [hpyth]
    have hle := pow_le_pow_left₀ (dyadicDelta_pos (one_le_baseK₀ B) k₁).le
      (dyadicComb_value_norm_ge B k₁ b₁) 2
    exact le_add_of_le_of_nonneg hle (sq_nonneg _)
  have hsq2 : (dyadicDelta (baseK₀ B) k₂) ^ 2 ≤
      ‖(dyadicComb B k₁ b₁).value - (dyadicComb B k₂ b₂).value‖ ^ 2 := by
    rw [hpyth]
    have hle := pow_le_pow_left₀ (dyadicDelta_pos (one_le_baseK₀ B) k₂).le
      (dyadicComb_value_norm_ge B k₂ b₂) 2
    exact le_add_of_nonneg_of_le (sq_nonneg _) hle
  exact max_le (le_of_sq_le_sq_nonneg (norm_nonneg _) hsq1)
    (le_of_sq_le_sq_nonneg (norm_nonneg _) hsq2)

private def dyadicLabelVal (K₀ : ℕ) (s : ∀ k, DyadicBool K₀ k → Bool) :
    DyadicIdx K₀ → ℝ
  | none => 0
  | some ⟨k, b⟩ => if s k b then dyadicDelta K₀ k / 2 else 0

private lemma dyadicLabelVal_nonneg {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (s : ∀ k, DyadicBool K₀ k → Bool) (i : DyadicIdx K₀) :
    0 ≤ dyadicLabelVal K₀ s i := by
  rcases i with rfl | ⟨k, b⟩
  · exact le_rfl
  · dsimp [dyadicLabelVal]
    split_ifs <;> linarith [dyadicDelta_pos hK₀ k]

private lemma dyadicLabelVal_le_half {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (s : ∀ k, DyadicBool K₀ k → Bool) (k : ℕ) (b : DyadicBool K₀ k) :
    dyadicLabelVal K₀ s (some ⟨k, b⟩) ≤ dyadicDelta K₀ k / 2 := by
  dsimp [dyadicLabelVal]
  split_ifs <;> linarith [dyadicDelta_pos hK₀ k]

private lemma dyadicLabelVal_lip (B : BaseBump)
    (s : ∀ k, DyadicBool (baseK₀ B) k → Bool) (i j : DyadicIdx (baseK₀ B)) :
    |dyadicLabelVal (baseK₀ B) s i - dyadicLabelVal (baseK₀ B) s j| ≤
      ‖(dyadicPt B i).value - (dyadicPt B j).value‖ := by
  have hK₀ := one_le_baseK₀ B
  cases i with
  | none =>
      cases j with
      | none => simp [dyadicLabelVal, dyadicPt]
      | some p =>
          rcases p with ⟨k, b⟩
          have h0 : dyadicLabelVal (baseK₀ B) s none = 0 := rfl
          simp only [h0, dyadicPt, HilbertSobolevSpace.value_zero, zero_sub, abs_neg, norm_neg]
          rw [abs_of_nonneg (dyadicLabelVal_nonneg hK₀ s (some ⟨k, b⟩))]
          exact (dyadicLabelVal_le_half hK₀ s k b).trans
            (by linarith [dyadicDelta_pos hK₀ k, dyadicComb_value_norm_ge B k b])
  | some p₁ =>
      rcases p₁ with ⟨k₁, b₁⟩
      cases j with
      | none =>
          have h0 : dyadicLabelVal (baseK₀ B) s none = 0 := rfl
          simp only [h0, dyadicPt, HilbertSobolevSpace.value_zero, sub_zero]
          rw [abs_of_nonneg (dyadicLabelVal_nonneg hK₀ s (some ⟨k₁, b₁⟩))]
          exact (dyadicLabelVal_le_half hK₀ s k₁ b₁).trans
            (by linarith [dyadicDelta_pos hK₀ k₁, dyadicComb_value_norm_ge B k₁ b₁])
      | some p₂ =>
          rcases p₂ with ⟨k₂, b₂⟩
          by_cases hk : k₁ = k₂
          · subst hk
            by_cases hb : b₁ = b₂
            · subst hb; simp
            · have h1 := dyadicLabelVal_nonneg hK₀ s (some ⟨k₁, b₁⟩)
              have h2 := dyadicLabelVal_nonneg hK₀ s (some ⟨k₁, b₂⟩)
              have h3 := dyadicLabelVal_le_half hK₀ s k₁ b₁
              have h4 := dyadicLabelVal_le_half hK₀ s k₁ b₂
              have habs : |dyadicLabelVal (baseK₀ B) s (some ⟨k₁, b₁⟩) -
                  dyadicLabelVal (baseK₀ B) s (some ⟨k₁, b₂⟩)| ≤ dyadicDelta (baseK₀ B) k₁ := by
                rw [abs_sub_le_iff]; constructor <;> linarith [dyadicDelta_pos hK₀ k₁]
              exact habs.trans (dyadicComb_same_sep B k₁ b₁ b₂ hb)
          · have h1 := dyadicLabelVal_nonneg hK₀ s (some ⟨k₁, b₁⟩)
            have h2 := dyadicLabelVal_nonneg hK₀ s (some ⟨k₂, b₂⟩)
            have h3 := dyadicLabelVal_le_half hK₀ s k₁ b₁
            have h4 := dyadicLabelVal_le_half hK₀ s k₂ b₂
            have habs : |dyadicLabelVal (baseK₀ B) s (some ⟨k₁, b₁⟩) -
                dyadicLabelVal (baseK₀ B) s (some ⟨k₂, b₂⟩)| ≤
                max (dyadicDelta (baseK₀ B) k₁) (dyadicDelta (baseK₀ B) k₂) := by
              rw [abs_sub_le_iff]
              constructor
              · linarith [dyadicDelta_pos hK₀ k₁,
                  le_max_left (dyadicDelta (baseK₀ B) k₁) (dyadicDelta (baseK₀ B) k₂)]
              · linarith [dyadicDelta_pos hK₀ k₂,
                  le_max_right (dyadicDelta (baseK₀ B) k₁) (dyadicDelta (baseK₀ B) k₂)]
            exact habs.trans (dyadicComb_diff_sep B b₁ b₂ hk)

private lemma exists_dyadic_eps {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {C ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ε < ε₀ ∧ ε ≤ dyadicDelta K₀ k / 4 ∧
      ∀ n : ℕ, (n : ℝ) ≤ C * ε⁻¹ → n ≤ dyadicP K₀ k := by
  let k : ℕ := max (Nat.ceil C) (Nat.ceil ε₀⁻¹)
  let denom : ℕ := 4 * K₀ * 2 ^ (2 * k + 2) * (dyadicM K₀ k) ^ 2
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK₀) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (dyadicM_pos K₀ k))
  let ε : ℝ := (denom : ℝ)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr hdenom_pos)
  have hε_lt : ε < ε₀ := by
    have hk_ge_inv : ε₀⁻¹ ≤ (k : ℝ) :=
      (Nat.le_ceil ε₀⁻¹).trans (by exact_mod_cast le_max_right (Nat.ceil C) (Nat.ceil ε₀⁻¹))
    have hk_lt_denom : k + 1 ≤ denom := by
      have hpow : k + 1 ≤ 2 ^ (2 * k + 2) := by
        have h1 : k + 1 ≤ 2 * k + 2 := by omega
        exact h1.trans (Nat.lt_two_pow_self (n := 2 * k + 2)).le
      have hfactor : 1 ≤ 4 * K₀ := by omega
      have hm2 : 1 ≤ (dyadicM K₀ k) ^ 2 := Nat.pow_pos (dyadicM_pos K₀ k)
      have h1 : 1 * (k + 1) ≤ (4 * K₀) * 2 ^ (2 * k + 2) := Nat.mul_le_mul hfactor hpow
      have h2 : 1 * (k + 1) * 1 ≤ (4 * K₀) * 2 ^ (2 * k + 2) * (dyadicM K₀ k) ^ 2 :=
        Nat.mul_le_mul h1 hm2
      simpa [denom] using h2
    have hinv_lt : ε₀⁻¹ < (denom : ℝ) := by
      have hcast : (k : ℝ) + 1 ≤ (denom : ℝ) := by exact_mod_cast hk_lt_denom
      linarith
    have hinv := (inv_lt_inv₀ (Nat.cast_pos.mpr hdenom_pos) (inv_pos.mpr hε₀)).mpr hinv_lt
    rwa [inv_inv] at hinv
  have hε_le_δ4 : ε ≤ dyadicDelta K₀ k / 4 := by
    have hh_le_sqrt : dyadicH K₀ k ≤ Real.sqrt (dyadicH K₀ k) := by
      have hsq : (dyadicH K₀ k) ^ 2 ≤ (Real.sqrt (dyadicH K₀ k)) ^ 2 := by
        rw [Real.sq_sqrt (dyadicH_pos K₀ k).le]
        nlinarith [dyadicH_pos K₀ k, dyadicH_le_one K₀ k]
      exact le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) hsq
    have hprod : ε = dyadicA K₀ k * dyadicH K₀ k / 4 := by
      dsimp [ε, denom, dyadicA, dyadicH]
      have h2eq : (2 : ℝ) ^ (2 * k + 2) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      have hK₀_ne : (K₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_ne : (dyadicM K₀ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicM_pos K₀ k).ne'
      have h2_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      push_cast
      rw [h2eq]
      field_simp [hK₀_ne, hm_ne, h2_ne]
    rw [hprod]
    dsimp [dyadicDelta]
    have ha_nn : 0 ≤ dyadicA K₀ k := by dsimp [dyadicA]; positivity
    have hle := mul_le_mul_of_nonneg_left hh_le_sqrt ha_nn
    linarith
  refine ⟨k, ε, hε_pos, hε_lt, hε_le_δ4, fun n hpc ↦ ?_⟩
  have hC_le : C ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : C ≤ (k : ℝ) :=
      (Nat.le_ceil C).trans (by exact_mod_cast le_max_left (Nat.ceil C) (Nat.ceil ε₀⁻¹))
    push_cast; linarith
  have hε_inv : ε⁻¹ = (denom : ℝ) := inv_inv _
  have hreal : (n : ℝ) ≤ (dyadicP K₀ k : ℝ) := by
    have h1 : (n : ℝ) ≤ C * (denom : ℝ) := by rwa [hε_inv] at hpc
    have h2 : C * (denom : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (denom : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
    have h3 : ((k + 1 : ℕ) : ℝ) * (denom : ℝ) = (dyadicP K₀ k : ℝ) := by
      dsimp [dyadicP, denom]; push_cast; ring
    exact (h1.trans h2).trans_eq h3
  exact_mod_cast hreal

end DyadicCounterexample

/-! ### Section 4: Disproof of Theorem 3 and Non-Vacuity Witness -/

section CounterexampleTheorems

/-- **Refutation of Theorem 3 (, `main.tex:219-319`)**:
on the bounded Lipschitz domain `D = D' = (0, 1) ⊂ ℝ^1` with Sobolev indices `s = 1`, `s' = 1`,
`t = 0` (satisfying `s > d/2`, `s' > t + d'/2`, `t ≥ 0`, and `d/s = d'/(s'-t) = 1`), there exist
a nonempty compact subset `𝒦` of the closed unit ball of `H^1((0, 1))`, a constant `L > 0`, and a
nontrivial operator `𝒢 : H^1((0, 1)) → H^1((0, 1))` that is globally `L`-Lipschitz in both
`H^1 → H^1` and `L^2 → H^1`, such that for every `C > 0` and `ε₀ > 0`, there exists `0 < ε < ε₀`
for which no `FiniteRankNeuralOperator` `G : H^1((0, 1)) → H^0((0, 1))` with
`G.paramCount ≤ C * ε⁻¹` approximates `sobolevEmbedL _ ∘ 𝒢` uniformly within `ε` on `𝒦`. -/
theorem exists_counterexample_section4_param_scaling :
    MeasureTheory.IsBoundedLipschitzDomain
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ∃ (𝒦 : Set (HilbertSobolevSpace unitIntervalOpen 1))
        (𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1)
        (L : ℝ≥0),
        𝒦.Nonempty ∧ IsCompact 𝒦 ∧
        𝒦 ⊆ Metric.closedBall (0 : HilbertSobolevSpace unitIntervalOpen 1) 1 ∧
        0 < (L : ℝ) ∧ LipschitzWith L 𝒢 ∧
        (∀ f g : HilbertSobolevSpace unitIntervalOpen 1,
          ‖𝒢 f - 𝒢 g‖ ≤ (L : ℝ) * ‖f.value - g.value‖) ∧
        (∃ f ∈ 𝒦, 𝒢 f ≠ 0) ∧
        ∀ C : ℝ, 0 < C → ∀ ε₀ : ℝ, 0 < ε₀ →
          ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
            ∀ G : FiniteRankNeuralOperator
                (HilbertSobolevSpace unitIntervalOpen 1)
                (HilbertSobolevSpace unitIntervalOpen 0),
              (G.paramCount : ℝ) ≤ C * ε⁻¹ →
              ∃ f ∈ 𝒦, ε ≤ ‖sobolevEmbedL (by decide : 0 ≤ 1) (𝒢 f) - G.eval f‖ := by
  refine ⟨isBoundedLipschitzDomain_unitIntervalOpen, ?_⟩
  obtain ⟨B⟩ := exists_baseBump
  let K₀ : ℕ := baseK₀ B
  have hK₀ : 1 ≤ K₀ := one_le_baseK₀ B
  -- Output vector `ψ₁ ∈ H^1((0,1))` with `‖ψ₁.value‖ = 1` and its `H^0` embedding `ψ₀`
  let ψ₁ : HilbertSobolevSpace unitIntervalOpen 1 :=
    mkSobolev1OfAffine B 1 (h := 1) (p := 0) zero_lt_one
  have hψ₁_val_norm : ‖ψ₁.value‖ = 1 := by
    have hsq := mkSobolev1OfAffine_value_norm_sq B 1 (h := 1) (p := 0)
      zero_lt_one le_rfl (by norm_num)
    have hsq1 : ‖ψ₁.value‖ ^ 2 = 1 := by simpa [ψ₁] using hsq
    exact eq_one_of_sq_eq_one_nonneg (norm_nonneg _) hsq1
  have hψ₁_norm_ge_one : 1 ≤ ‖ψ₁‖ := by
    have hsq := hilbertSobolevOne_norm_sq_eq ψ₁
    rw [hψ₁_val_norm, one_pow] at hsq
    exact one_le_of_one_add_sq_eq_sq (norm_nonneg _) hsq
  let ψ₀ : HilbertSobolevSpace unitIntervalOpen 0 := sobolevEmbedL (by decide : 0 ≤ 1) ψ₁
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    rw [norm_sobolevZero_eq_norm_value]
    simpa [ψ₀] using hψ₁_val_norm
  let L : ℝ≥0 := ⟨‖ψ₁‖, norm_nonneg _⟩
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one hψ₁_norm_ge_one
  -- Compact subset `𝒦`
  let 𝒦 : Set (HilbertSobolevSpace unitIntervalOpen 1) := Set.range (dyadicPt B)
  have h𝒦_ne : 𝒦.Nonempty := ⟨0, ⟨none, rfl⟩⟩
  have h𝒦_compact : IsCompact 𝒦 :=
    isCompact_range_of_decay (dyadicM K₀) (dyadicComb B) (dyadicPt B) rfl (fun _ _ ↦ rfl)
      (dyadicComb_norm_sq_le B)
  have h𝒦_ball : 𝒦 ⊆ Metric.closedBall (0 : HilbertSobolevSpace unitIntervalOpen 1) 1 := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    cases x with
    | none => simp [dyadicPt]
    | some p =>
        rcases p with ⟨k, b⟩
        have hsq : ‖dyadicComb B k b‖ ^ 2 ≤ 1 ^ 2 := by
          rw [one_pow]
          exact (dyadicComb_norm_sq_le B k b).trans
            (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow))
        exact le_of_sq_le_sq_nonneg zero_le_one hsq
  -- Unapproximable binary labelings and McShane–Whitney extension
  have hlabel : ∀ k : ℕ, ∃ s : DyadicBool K₀ k → Bool,
      ∀ G : FiniteRankNeuralOperator
          (HilbertSobolevSpace unitIntervalOpen 1)
          (HilbertSobolevSpace unitIntervalOpen 0),
        G.paramCount ≤ dyadicP K₀ k →
        ∃ b : DyadicBool K₀ k,
          dyadicDelta K₀ k / 4 ≤
            ‖(if s b then dyadicDelta K₀ k / 2 else 0) • ψ₀ - G.eval (dyadicComb B k b)‖ :=
    fun k ↦ exists_unapproximable_binary_labeling (dyadicBump B k) ψ₀ hψ₀_norm
      (δ := dyadicDelta K₀ k) (pseudoDim_budget_lt_two_pow_sub_one K₀ k hK₀)
  let s : ∀ k : ℕ, DyadicBool K₀ k → Bool := fun k ↦ Classical.choose (hlabel k)
  have hs : ∀ k (G : FiniteRankNeuralOperator
        (HilbertSobolevSpace unitIntervalOpen 1)
        (HilbertSobolevSpace unitIntervalOpen 0)),
      G.paramCount ≤ dyadicP K₀ k →
      ∃ b : DyadicBool K₀ k,
        dyadicDelta K₀ k / 4 ≤
          ‖(if s k b then dyadicDelta K₀ k / 2 else 0) • ψ₀ - G.eval (dyadicComb B k b)‖ :=
    fun k ↦ Classical.choose_spec (hlabel k)
  let val : DyadicIdx K₀ → ℝ := dyadicLabelVal K₀ s
  have hval_nn : ∀ i : DyadicIdx K₀, 0 ≤ val i := dyadicLabelVal_nonneg hK₀ s
  have hval_lip : ∀ i j : DyadicIdx K₀,
      |val i - val j| ≤ ‖(dyadicPt B i).value - (dyadicPt B j).value‖ :=
    dyadicLabelVal_lip B s
  let extVal : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) → ℝ :=
    mcshaneExt (fun i : DyadicIdx K₀ ↦ (dyadicPt B i).value) val
  let 𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1 :=
    fun u ↦ extVal u.value • ψ₁
  have h𝒢_L2_lip : ∀ u w : HilbertSobolevSpace unitIntervalOpen 1,
      ‖𝒢 u - 𝒢 w‖ ≤ (L : ℝ) * ‖u.value - w.value‖ := by
    intro u w
    dsimp [𝒢]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    have hlip := mcshaneExt_one_lip (fun i : DyadicIdx K₀ ↦ (dyadicPt B i).value) val hval_nn
      u.value w.value
    exact mul_le_mul_of_nonneg_left hlip (norm_nonneg ψ₁)
  have h𝒢_lip : LipschitzWith L 𝒢 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u w
    rw [dist_eq_norm, dist_eq_norm]
    exact (h𝒢_L2_lip u w).trans
      (mul_le_mul_of_nonneg_left (sobolev_value_and_deriv_le_h1_norm u w).1 hL_pos.le)
  have h𝒢_at_pt : ∀ i : DyadicIdx K₀, 𝒢 (dyadicPt B i) = val i • ψ₁ := fun i ↦ by
    dsimp [𝒢, extVal]
    rw [mcshaneExt_apply_eq (fun j : DyadicIdx K₀ ↦ (dyadicPt B j).value) val hval_nn hval_lip i]
  have h𝒢_nonzero : ∃ u ∈ 𝒦, 𝒢 u ≠ 0 := by
    let G0 : FiniteRankNeuralOperator
        (HilbertSobolevSpace unitIntervalOpen 1)
        (HilbertSobolevSpace unitIntervalOpen 0) :=
      { net := NeuralNetwork.ANN.single ⟨(0 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
        encoder := fun _ ↦ 0
        decoder := fun _ ↦ 0 }
    have hG0_pc : G0.paramCount ≤ dyadicP K₀ 0 := by
      have hpc : G0.paramCount = 2 := by
        rw [FiniteRankNeuralOperator.paramCount_def]
        simp [G0, NeuralNetwork.ANN.paramCount_single]
      rw [hpc]
      dsimp [dyadicP]
      have hm0 : 1 ≤ (dyadicM K₀ 0) ^ 2 := Nat.pow_pos (dyadicM_pos K₀ 0)
      nlinarith
    obtain ⟨b, hb⟩ := hs 0 G0 hG0_pc
    have hG0_eval : G0.eval (dyadicComb B 0 b) = 0 := by
      rw [FiniteRankNeuralOperator.eval_apply]
      simp [G0]
    rw [hG0_eval, sub_zero, norm_smul, Real.norm_eq_abs, hψ₀_norm, mul_one] at hb
    refine ⟨dyadicComb B 0 b, ⟨some ⟨0, b⟩, rfl⟩, ?_⟩
    have hEq : 𝒢 (dyadicComb B 0 b) = val (some ⟨0, b⟩) • ψ₁ := h𝒢_at_pt (some ⟨0, b⟩)
    rw [hEq]
    have hval_ne : val (some ⟨0, b⟩) ≠ 0 := by
      intro h0
      have h0' : (if s 0 b then dyadicDelta K₀ 0 / 2 else 0) = 0 := h0
      rw [h0', abs_zero] at hb
      linarith [dyadicDelta_pos hK₀ 0]
    have hψ₁_ne : ψ₁ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hψ₁_norm_ge_one
      linarith
    exact smul_ne_zero hval_ne hψ₁_ne
  refine ⟨𝒦, 𝒢, L, h𝒦_ne, h𝒦_compact, h𝒦_ball, hL_pos, h𝒢_lip, h𝒢_L2_lip, h𝒢_nonzero, ?_⟩
  intro C _ ε₀ hε₀
  obtain ⟨k, ε, hε_pos, hε_lt, hε_le_δ4, hparam⟩ := exists_dyadic_eps (C := C) hK₀ hε₀
  refine ⟨ε, hε_pos, hε_lt, fun G hpc ↦ ?_⟩
  obtain ⟨b, hb⟩ := hs k G (hparam G.paramCount hpc)
  refine ⟨dyadicComb B k b, ⟨some ⟨k, b⟩, rfl⟩, ?_⟩
  have hembed : sobolevEmbedL (by decide : 0 ≤ 1) (𝒢 (dyadicComb B k b)) =
      (if s k b then dyadicDelta K₀ k / 2 else 0) • ψ₀ := by
    have hEq : 𝒢 (dyadicComb B k b) = val (some ⟨k, b⟩) • ψ₁ := h𝒢_at_pt (some ⟨k, b⟩)
    rw [hEq, map_smul]
    rfl
  rw [hembed]
  exact hε_le_δ4.trans hb

/-- **Non-Vacuity Witness for Theorem 3 (, `main.tex:219-247`)**:
all standing and local hypotheses of Theorem 3 — bounded Lipschitz domain `(0, 1) ⊂ ℝ^1`,
nonempty compact subset `𝒦` inside the closed unit ball of `H^1((0, 1))`, positive Lipschitz
constant `L > 0`, global `H^1 → H^1` and `L^2 → H^1` Lipschitz continuity of `𝒢`, and
non-degeneracy `∃ f ∈ 𝒦, 𝒢 f ≠ 0` — are jointly satisfiable. -/
theorem exists_joint_witness_theorem3_hypotheses :
    MeasureTheory.IsBoundedLipschitzDomain
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ∃ (𝒦 : Set (HilbertSobolevSpace unitIntervalOpen 1))
        (𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1)
        (L : ℝ≥0),
        𝒦.Nonempty ∧ IsCompact 𝒦 ∧
        𝒦 ⊆ Metric.closedBall (0 : HilbertSobolevSpace unitIntervalOpen 1) 1 ∧
        0 < (L : ℝ) ∧ LipschitzWith L 𝒢 ∧
        (∀ f g : HilbertSobolevSpace unitIntervalOpen 1,
          ‖𝒢 f - 𝒢 g‖ ≤ (L : ℝ) * ‖f.value - g.value‖) ∧
        (∃ f ∈ 𝒦, 𝒢 f ≠ 0) := by
  rcases exists_counterexample_section4_param_scaling with
    ⟨hdom, 𝒦, 𝒢, L, hne, hcomp, hball, hLpos, hLip, hL2Lip, hnz, _⟩
  exact ⟨hdom, 𝒦, 𝒢, L, hne, hcomp, hball, hLpos, hLip, hL2Lip, hnz⟩

/-- **Asymptotic Separation (`Section 4`, Theorem 3 Step 4, `main.tex:297-309`)**:
`2^(ε⁻¹)` grows strictly faster than `O(ε⁻¹)` as `ε → 0⁺`, demonstrating why substituting an
algebraic mode count `N = Θ(ε^{-d/s})` into an exponential finite-dimensional approximation
budget `O(δ^{-N})` cannot produce polynomial parameter scaling `O(ε^{-d/s})`. -/
theorem exp_in_inv_eps_not_bigO_inv_eps :
    ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ C * ε⁻¹ < (2 : ℝ) ^ (ε⁻¹) := by
  intro C
  let k : ℕ := Nat.ceil (max C 1) + 5
  let ε : ℝ := (k : ℝ)⁻¹
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
  refine ⟨ε, inv_pos.mpr hk_pos, ?_⟩
  have hε_inv : ε⁻¹ = (k : ℝ) := inv_inv (k : ℝ)
  rw [hε_inv, Real.rpow_natCast]
  have hC_lt : C < (k : ℝ) := by
    have h1 : C ≤ (Nat.ceil (max C 1) : ℝ) := (le_max_left C 1).trans (Nat.le_ceil _)
    dsimp [k]; push_cast; linarith
  have hsq_lt_pow : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
        have h2n : 2 * n + 1 ≤ n ^ 2 := by nlinarith
        calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
          _ < 2 ^ n + 2 ^ n := by omega
          _ = 2 ^ (n + 1) := by ring
  have hnat : k ^ 2 < 2 ^ k := hsq_lt_pow k (by dsimp [k]; omega)
  have hreal : ((k : ℝ)) ^ 2 < (2 : ℝ) ^ k := by exact_mod_cast hnat
  calc C * (k : ℝ) < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_right hC_lt hk_pos
    _ = (k : ℝ) ^ 2 := by ring
    _ < (2 : ℝ) ^ k := hreal

end CounterexampleTheorems

end Papers.arxiv_2605_08170
