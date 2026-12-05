module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.TrajectoryBound
public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Shift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Deterministic Riemannian Contraction and Re-Anchored ODE Flows

This module establishes the deterministic ODE and time-shift foundations underlying Section IV-B of
Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen,
*Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

1. **Deterministic Riemannian-metric contraction (`deterministic_contraction_weightedNorm_le`,
   `deterministic_strongContraction_weightedNorm_le`)**:
   for any two deterministic trajectories `y₁, y₂` of `dy/dt = f(t, y, u_t)` on `[t₀, t₁] ⊆ [0, T]`
   under `IsTimeVaryingContracting`,
   `‖y₁(t) - y₂(t)‖_{M_t} ≤ exp(∫_{t₀}^t c_τ dτ) ‖y₁(t₀) - y₂(t₀)‖_{M_{t₀}}`, which under strong
   contraction (`c_τ < 0`) is further bounded by `‖y₁(t₀) - y₂(t₀)‖_{M_{t₀}}`.
2. **Global existence, uniqueness, and initial-state continuity of re-anchored ODE trajectories
   (`exists_reanchoredODEFlow`)**:
   under `IsTimeVaryingContracting` and a reference trajectory `x` on `[0, T]`, for every anchor
   time `t₀ ∈ [0, T]` and initial state `y₀ ∈ ℝ^n` there exists a deterministic trajectory
   `t ↦ flow y₀ t` solving `dy/dt = f(t, y, u_t)` on `[t₀, T]` with `flow y₀ t₀ = y₀` and
   depending continuously on `y₀`.
3. **Time-shifted segment concentration (`reanchored_segment_concentration_bound`)**:
   for any subinterval `[t₀, t₁] ⊆ [0, T]`, re-anchoring `y^{(t₀)}` at `X_{t₀}` yields an
   `AdaptedDeterministicFlow` on the shifted filtration `ℱ.timeShift t₀`, and applying
   `trajectory_concentration_bound_flow` gives the local segment tube bound `\label{eq: Xt'-xt}`
   directly from `AssociatedTrajectories` and `IsStronglyContracting`.

## Main declarations

* `Papers.arxiv_2604_01403.deterministic_contraction_weightedNorm_le`,
  `Papers.arxiv_2604_01403.deterministic_strongContraction_weightedNorm_le`.
* `Papers.arxiv_2604_01403.exists_reanchoredODEFlow`,
  `Papers.arxiv_2604_01403.reanchored_segment_concentration_bound`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  Section IV-B, equations `\label{eq: sde xt'-xt}`, and `\label{eq: Xt'-xt}`
  (lines 349–379).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2604_01403

/-! ### 1. Deterministic Riemannian-Metric Contraction -/

private lemma inner_toEuclideanLin_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin w⟫_ℝ = ∑ i : Fin n, ∑ k : Fin n, A i k * (v i * w k) := by
  have hdot : ⟪v, A.toEuclideanLin w⟫_ℝ = v.ofLp ⬝ᵥ A *ᵥ w.ofLp := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A v w
  rw [hdot]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Deterministic Riemannian-metric contraction along `[t₀, t₁] ⊆ [0, T]`: for any two trajectories
`y₁, y₂` of `dy/dt = f(t, y, u_t)` on `[t₀, t₁]` under `IsTimeVaryingContracting`,
`‖y₁ t - y₂ t‖_{M_t} ≤ exp(∫_{t₀}^t c_τ dτ) ‖y₁ t₀ - y₂ t₀‖_{M_{t₀}}` for all `t ∈ [t₀, t₁]`. -/
theorem deterministic_contraction_weightedNorm_le {n p m : ℕ}
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {c : ℝ → ℝ}
    {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ (T : ℝ)) (ht₀₁ : t₀ ≤ t₁)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₁ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y₁ (sde.f t (y₁ t) (sde.u t)) t)
    (hy₂ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y₂ (sde.f t (y₂ t) (sde.u t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    (M t).weightedNorm (y₁ t - y₂ t) ≤
      Real.exp (∫ τ in t₀..t, c τ) * (M t₀).weightedNorm (y₁ t₀ - y₂ t₀) := by
  let z (s : ℝ) : EuclideanSpace ℝ (Fin n) := y₁ s - y₂ s
  let q (s : ℝ) : ℝ := ⟪z s, (M s).toEuclideanLin (z s)⟫_ℝ
  let q' (s : ℝ) : ℝ :=
    ⟪z s, (Mdot s).toEuclideanLin (z s)⟫_ℝ +
      2 * ⟪z s, (M s).toEuclideanLin (sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s))⟫_ℝ
  have hq_deriv {s : ℝ} (hs : s ∈ Set.Icc t₀ t₁) : HasDerivAt q (q' s) s := by
    have hs_T : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨ht₀.trans hs.1, hs.2.trans ht₁⟩
    have hsymm : (M s).IsSymm := (hcon.metric_posDef s hs_T).isHermitian.isSymm
    have hz_deriv : HasDerivAt z (sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) s :=
      (hy₁ s hs).sub (hy₂ s hs)
    have hq_eq : q = fun r ↦ ∑ i : Fin n, ∑ k : Fin n, M r i k * (z r i * z r k) := by
      ext r
      exact inner_toEuclideanLin_sum (M r) (z r) (z r)
    let entryCLM (i k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A i k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let coordCLM (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ v i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hterm (i k : Fin n) :
        HasDerivAt (fun r ↦ M r i k * (z r i * z r k))
          (Mdot s i k * (z s i * z s k) +
            M s i k * (z s i * (sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) k +
              z s k * (sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) i)) s := by
      have hM_ik : HasDerivAt (fun r ↦ M r i k) (Mdot s i k) s :=
        (entryCLM i k).hasFDerivAt.comp_hasDerivAt s (hcon.metric_hasDerivAt s hs_T)
      have hz_i : HasDerivAt (fun r ↦ z r i)
          ((sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) i) s :=
        (coordCLM i).hasFDerivAt.comp_hasDerivAt s hz_deriv
      have hz_k : HasDerivAt (fun r ↦ z r k)
          ((sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) k) s :=
        (coordCLM k).hasFDerivAt.comp_hasDerivAt s hz_deriv
      have hprod := hM_ik.mul (hz_i.mul hz_k)
      refine hprod.congr_deriv ?_
      dsimp only [Pi.mul_apply]
      ring
    have hsum : HasDerivAt (fun r ↦ ∑ i : Fin n, ∑ k : Fin n, M r i k * (z r i * z r k))
        (∑ i : Fin n, ∑ k : Fin n,
          (Mdot s i k * (z s i * z s k) +
            M s i k * (z s i * (sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) k +
              z s k * (sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)) i))) s :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ hterm i k
    rw [hq_eq]
    refine hsum.congr_deriv ?_
    let Δf := sde.f s (y₁ s) (sde.u s) - sde.f s (y₂ s) (sde.u s)
    have h1 : (∑ i : Fin n, ∑ k : Fin n, Mdot s i k * (z s i * z s k)) =
        ⟪z s, (Mdot s).toEuclideanLin (z s)⟫_ℝ :=
      (inner_toEuclideanLin_sum (Mdot s) (z s) (z s)).symm
    have h2 : (∑ i : Fin n, ∑ k : Fin n, M s i k * (z s i * Δf k + z s k * Δf i)) =
        2 * ⟪z s, (M s).toEuclideanLin Δf⟫_ℝ := by
      rw [inner_toEuclideanLin_sum (M s) (z s) Δf]
      have hsplit : (∑ i : Fin n, ∑ k : Fin n, M s i k * (z s i * Δf k + z s k * Δf i)) =
          (∑ i : Fin n, ∑ k : Fin n, M s i k * (z s i * Δf k)) +
            (∑ i : Fin n, ∑ k : Fin n, M s i k * (z s k * Δf i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit]
      have hp2 : (∑ i : Fin n, ∑ k : Fin n, M s i k * (z s k * Δf i)) =
          ∑ i : Fin n, ∑ k : Fin n, M s i k * (z s i * Δf k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsymm.apply k i]
      rw [hp2, ← two_mul]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2]
  let cExt (r : ℝ) : ℝ := c (clampToIcc (T : ℝ) r)
  have hcExt_cont : Continuous cExt :=
    hcon.rate_cont.comp_continuous (continuous_clampToIcc (T : ℝ))
      (clampToIcc_mem_Icc T.coe_nonneg)
  let ψSeg (r : ℝ) : ℝ := ∫ τ in t₀..r, cExt τ
  have hψSeg_deriv (r : ℝ) : HasDerivAt ψSeg (cExt r) r :=
    intervalIntegral.integral_hasDerivAt_right (hcExt_cont.intervalIntegrable t₀ r)
      (hcExt_cont.stronglyMeasurableAtFilter _ _) hcExt_cont.continuousAt
  have hψSeg_eq {r : ℝ} (hr : r ∈ Set.Icc t₀ t₁) : ψSeg r = ∫ τ in t₀..r, c τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hτ
    simp only [cExt, clampToIcc_eq_self ⟨ht₀.trans hτ.1, hτ.2.trans (hr.2.trans ht₁)⟩]
  let w (r : ℝ) : ℝ := Real.exp (-2 * ψSeg r) * q r
  have hw_deriv {s : ℝ} (hs : s ∈ Set.Icc t₀ t₁) :
      HasDerivAt w (Real.exp (-2 * ψSeg s) * (q' s - 2 * cExt s * q s)) s := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * ψSeg r))
        (-2 * cExt s * Real.exp (-2 * ψSeg s)) s := by
      simpa [mul_comm] using ((hψSeg_deriv s).const_mul (-2)).exp
    have hmul := hexp.mul (hq_deriv hs)
    refine hmul.congr_deriv ?_
    ring
  have hw_anti : AntitoneOn w (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun s hs ↦ (hw_deriv hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hw_deriv (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs_cc : s ∈ Set.Icc t₀ t₁ := interior_subset hs
    have hs_T : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨ht₀.trans hs_cc.1, hs_cc.2.trans ht₁⟩
    rw [(hw_deriv hs_cc).deriv]
    have hc_eq : cExt s = c s := by simp [cExt, clampToIcc_eq_self hs_T]
    rw [hc_eq]
    have hcon_pt := contraction_segment_quadratic_bound hcon hs_T (y₂ s) (y₁ s)
    have hq'_le : q' s ≤ 2 * c s * q s := by
      simpa only [q', q, z] using hcon_pt
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hq'_le)
  have hw_le : w t ≤ w t₀ := hw_anti ⟨le_rfl, ht₀₁⟩ ht ht.1
  have hψ0 : ψSeg t₀ = 0 := by simp [ψSeg]
  have hq_t : q t = (M t).weightedNorm (y₁ t - y₂ t) ^ 2 := by
    have hpsd : (M t).PosSemidef :=
      (hcon.metric_posDef t ⟨ht₀.trans ht.1, ht.2.trans ht₁⟩).posSemidef
    rw [hpsd.sq_weightedNorm_eq_inner]
  have hq_t0 : q t₀ = (M t₀).weightedNorm (y₁ t₀ - y₂ t₀) ^ 2 := by
    have hpsd : (M t₀).PosSemidef :=
      (hcon.metric_posDef t₀ ⟨ht₀, ht₀₁.trans ht₁⟩).posSemidef
    rw [hpsd.sq_weightedNorm_eq_inner]
  dsimp only [w] at hw_le
  rw [hψ0, mul_zero, Real.exp_zero, one_mul, hψSeg_eq ht, hq_t, hq_t0] at hw_le
  have hsq_le : (M t).weightedNorm (y₁ t - y₂ t) ^ 2 ≤
      (Real.exp (∫ τ in t₀..t, c τ) * (M t₀).weightedNorm (y₁ t₀ - y₂ t₀)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hw_le
      (Real.exp_pos (2 * ∫ τ in t₀..t, c τ)).le
    have hcancel : Real.exp (2 * ∫ τ in t₀..t, c τ) *
        (Real.exp (-2 * ∫ τ in t₀..t, c τ) * (M t).weightedNorm (y₁ t - y₂ t) ^ 2) =
        (M t).weightedNorm (y₁ t - y₂ t) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add, show (2 * ∫ τ in t₀..t, c τ) +
        (-2 * ∫ τ in t₀..t, c τ) = 0 by ring, Real.exp_zero, one_mul]
    rw [hcancel] at h1
    convert h1 using 1
    rw [mul_pow, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
  have hrhs_nn : 0 ≤ Real.exp (∫ τ in t₀..t, c τ) * (M t₀).weightedNorm (y₁ t₀ - y₂ t₀) :=
    mul_nonneg (Real.exp_pos _).le (Matrix.weightedNorm_nonneg _ _)
  calc (M t).weightedNorm (y₁ t - y₂ t)
      = Real.sqrt ((M t).weightedNorm (y₁ t - y₂ t) ^ 2) :=
        (Real.sqrt_sq (Matrix.weightedNorm_nonneg _ _)).symm
    _ ≤ Real.sqrt ((Real.exp (∫ τ in t₀..t, c τ) * (M t₀).weightedNorm (y₁ t₀ - y₂ t₀)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.exp (∫ τ in t₀..t, c τ) * (M t₀).weightedNorm (y₁ t₀ - y₂ t₀) :=
        Real.sqrt_sq hrhs_nn

/-- Non-expansion of weighted distances between deterministic trajectories under strong contraction
(`IsStronglyContracting`): `‖y₁ t - y₂ t‖_{M_t} ≤ ‖y₁ t₀ - y₂ t₀‖_{M_{t₀}}` for `t ∈ [t₀, t₁]`. -/
theorem deterministic_strongContraction_weightedNorm_le {n p m : ℕ}
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {c : ℝ → ℝ}
    {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hstrong : IsStronglyContracting sde T c M Mdot Jf)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ (T : ℝ)) (ht₀₁ : t₀ ≤ t₁)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₁ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y₁ (sde.f t (y₁ t) (sde.u t)) t)
    (hy₂ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y₂ (sde.f t (y₂ t) (sde.u t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    (M t).weightedNorm (y₁ t - y₂ t) ≤ (M t₀).weightedNorm (y₁ t₀ - y₂ t₀) := by
  rw [isStronglyContracting_iff] at hstrong
  have hle := deterministic_contraction_weightedNorm_le hstrong.1 ht₀ ht₁ ht₀₁ hy₁ hy₂ ht
  have hint_nonpos : ∫ τ in t₀..t, c τ ≤ 0 := by
    have hsub : Set.Icc t₀ t ⊆ Set.Icc 0 (T : ℝ) :=
      fun τ hτ ↦ ⟨ht₀.trans hτ.1, hτ.2.trans (ht.2.trans ht₁)⟩
    have hint : IntervalIntegrable c MeasureTheory.volume t₀ t :=
      (hstrong.1.rate_cont.mono hsub).intervalIntegrable_of_Icc ht.1
    simpa using intervalIntegral.integral_mono_on ht.1 hint (intervalIntegrable_const (c := 0))
      fun τ hτ ↦ (hstrong.2 τ (hsub hτ)).le
  have hexp_le : Real.exp (∫ τ in t₀..t, c τ) ≤ 1 := Real.exp_le_one_iff.mpr hint_nonpos
  exact hle.trans (mul_le_of_le_one_left (Matrix.weightedNorm_nonneg _ _) hexp_le)

/-! ### 2. Global Re-Anchored ODE Flow Construction -/

section ReanchoredFlowHelpers

private def radialClamp {n : ℕ} (R : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

private lemma radialClamp_eq_self {n : ℕ} {R : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ ≤ R) : radialClamp R z = z :=
  ite_eq_left hz

private lemma norm_radialClamp_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin n)) : ‖radialClamp R z‖ ≤ R := by
  dsimp only [radialClamp]
  split_ifs with hz
  · exact hz
  · have hlt : R < ‖z‖ := lt_of_not_ge hz
    have hz_pos : 0 < ‖z‖ := hR.trans hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hz_pos.le),
      div_mul_cancel₀ R hz_pos.ne']

private lemma norm_radialClamp_sub_le_aux {n : ℕ} {R : ℝ} (hR : 0 < R)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : ¬ ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖(R / ‖y‖) • y - z‖ ≤ 2 * ‖y - z‖ := by
  have hy_pos : 0 < ‖y‖ := hR.trans (lt_of_not_ge hy)
  have hsplit : (R / ‖y‖) • y - z = (R / ‖y‖) • (y - z) + (R / ‖y‖ - 1) • z := by
    module
  rw [hsplit]
  have h1 : ‖(R / ‖y‖) • (y - z)‖ ≤ ‖y - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hy_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hy_pos).mpr (le_of_not_ge hy))
  have h2 : ‖(R / ‖y‖ - 1) • z‖ ≤ ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hneg : R / ‖y‖ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hy_pos).mpr (le_of_not_ge hy))
    rw [abs_of_nonpos hneg]
    have halg : -(R / ‖y‖ - 1) * ‖z‖ = (‖y‖ - R) * (‖z‖ / ‖y‖) := by
      field_simp [hy_pos.ne']
      ring
    rw [halg]
    have hdiff : ‖y‖ - R ≤ ‖y - z‖ := by
      linarith [norm_sub_norm_le y z]
    have hrat : ‖z‖ / ‖y‖ ≤ 1 := (div_le_one hy_pos).mpr (hz.trans (le_of_not_ge hy))
    exact (mul_le_mul_of_nonneg_right hdiff (div_nonneg (norm_nonneg _) hy_pos.le)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hrat)
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_radialClamp_sub_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ‖radialClamp R y - radialClamp R z‖ ≤ 2 * ‖y - z‖ := by
  dsimp only [radialClamp]
  split_ifs with hy hz hz
  · linarith [norm_nonneg (y - z)]
  · rw [norm_sub_rev, norm_sub_rev y z]
    exact norm_radialClamp_sub_le_aux hR hz hy
  · exact norm_radialClamp_sub_le_aux hR hy hz
  · have hy_pos : 0 < ‖y‖ := hR.trans (lt_of_not_ge hy)
    have hz_pos : 0 < ‖z‖ := hR.trans (lt_of_not_ge hz)
    have hsplit : (R / ‖y‖) • y - (R / ‖z‖) • z =
        (R / ‖y‖) • (y - z) + (R / ‖y‖ - R / ‖z‖) • z := by
      module
    rw [hsplit]
    have h1 : ‖(R / ‖y‖) • (y - z)‖ ≤ ‖y - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hy_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hy_pos).mpr (le_of_not_ge hy))
    have h2 : ‖(R / ‖y‖ - R / ‖z‖) • z‖ ≤ ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have halg : |R / ‖y‖ - R / ‖z‖| * ‖z‖ = (R / ‖y‖) * |‖z‖ - ‖y‖| := by
        have hsub : R / ‖y‖ - R / ‖z‖ = (R / (‖y‖ * ‖z‖)) * (‖z‖ - ‖y‖) := by
          field_simp [hy_pos.ne', hz_pos.ne']
        rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / (‖y‖ * ‖z‖))]
        field_simp [hy_pos.ne', hz_pos.ne']
      rw [halg]
      have hrat : R / ‖y‖ ≤ 1 := (div_le_one hy_pos).mpr (le_of_not_ge hy)
      have habs : |‖z‖ - ‖y‖| ≤ ‖y - z‖ := by
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le y z
      exact (mul_le_mul hrat habs (abs_nonneg _) zero_le_one).trans (by ring_nf; exact le_rfl)
    exact (norm_add_le _ _).trans (by linarith)

private lemma lipschitzWith_radialClamp {n : ℕ} {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (radialClamp (n := n) R) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa only [NNReal.coe_ofNat, dist_eq_norm] using norm_radialClamp_sub_le hR y z

private def matrixToEuclideanCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x i; simp [map_add]
      map_smul' := fun r A ↦ by ext x i; simp [map_smul] }

private def clampedDrift {n p m : ℕ} (sde : ControlledItoSDE n p m) (T : ℝ≥0) (R : ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sde.f (clampToIcc (T : ℝ) t) (radialClamp R z) (sde.u (clampToIcc (T : ℝ) t))

private lemma exists_clampedDrift_flow {n p m : ℕ}
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {c : ℝ → ℝ}
    {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf) {R : ℝ} (hR : 0 < R) :
    ∃ (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ s x, φ s s x = x) ∧
      (∀ s x, Continuous (fun t ↦ φ s t x)) ∧
      (∀ s t x, HasDerivAt (fun u ↦ φ s u x)
        (clampedDrift sde T R t (φ s t x)) t) ∧
      (∀ s t, Continuous (fun x ↦ φ s t x)) := by
  let v := clampedDrift sde T R
  have hv_cont : Continuous (Function.uncurry v) := by
    refine hcon.drift_cont.comp_continuous
      (((continuous_clampToIcc (T : ℝ)).comp continuous_fst).prodMk
        ((lipschitzWith_radialClamp hR).continuous.comp continuous_snd))
      fun q ↦ ⟨clampToIcc_mem_Icc T.coe_nonneg q.1, trivial⟩
  let Kset : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc 0 (T : ℝ) ×ˢ Metric.closedBall 0 R
  have hK_compact : IsCompact Kset :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hJ_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖matrixToEuclideanCLM n (Jf q.1 q.2 (sde.u q.1))‖) Kset :=
    continuous_norm.comp_continuousOn
      ((matrixToEuclideanCLM n).continuous.comp_continuousOn
        (hcon.jacobian_cont.mono (Set.prod_mono_right (Set.subset_univ _))))
  obtain ⟨Kj, hKj⟩ := hK_compact.exists_bound_of_continuousOn hJ_cont
  let Kpos : ℝ := max Kj 0
  have hKpos_nn : 0 ≤ Kpos := le_max_right Kj 0
  let L : ℝ≥0 := ⟨2 * Kpos, by positivity⟩
  have hv_lip (t : ℝ) : LipschitzWith L (v t) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    simp only [dist_eq_norm, v, clampedDrift]
    let t' := clampToIcc (T : ℝ) t
    have ht' : t' ∈ Set.Icc (0 : ℝ) (T : ℝ) := clampToIcc_mem_Icc T.coe_nonneg t
    have hw₁ : radialClamp R z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_radialClamp_le hR z₁
    have hw₂ : radialClamp R z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_radialClamp_le hR z₂
    have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      convex_closedBall 0 R
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y ↦ sde.f t' y (sde.u t'))
      (f' := fun y ↦ (Jf t' y (sde.u t')).toEuclideanLin.toContinuousLinearMap)
      (C := Kpos)
      (fun y _ ↦ (hcon.drift_hasFDerivAt t' ht' y).hasFDerivWithinAt)
      (fun y hy ↦ by
        have hb := hKj (t', y) ⟨ht', hy⟩
        rw [Real.norm_eq_abs, abs_norm] at hb
        exact hb.trans (le_max_left Kj 0))
      hw₂ hw₁
    have hclamp := norm_radialClamp_sub_le hR z₁ z₂
    calc ‖sde.f t' (radialClamp R z₁) (sde.u t') - sde.f t' (radialClamp R z₂) (sde.u t')‖
        ≤ Kpos * ‖radialClamp R z₁ - radialClamp R z₂‖ := hmvt
      _ ≤ Kpos * (2 * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hclamp hKpos_nn
      _ = (L : ℝ) * ‖z₁ - z₂‖ := by change Kpos * (2 * ‖z₁ - z₂‖) = (2 * Kpos) * ‖z₁ - z₂‖; ring
  have hv0_cont : ContinuousOn (fun s : ℝ ↦ ‖sde.f s 0 (sde.u s)‖) (Set.Icc 0 (T : ℝ)) :=
    continuous_norm.comp_continuousOn
      (hcon.drift_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, trivial⟩)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv0_cont
  have hv_bound : ∃ M₁, ∀ t, ‖v t 0‖ ≤ M₁ := by
    refine ⟨M₀, fun t ↦ ?_⟩
    have hr0 : radialClamp R (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
      radialClamp_eq_self (by simp [hR.le])
    simpa only [v, clampedDrift, hr0, Real.norm_eq_abs, abs_norm] using
      hM₀ (clampToIcc (T : ℝ) t) (clampToIcc_mem_Icc T.coe_nonneg t)
  exact ⟨ODE.nonautonomousFlow v hv_cont hv_lip hv_bound,
    ODE.nonautonomousFlow_self v hv_cont hv_lip hv_bound,
    ODE.continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound,
    ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound,
    fun s t ↦ (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous⟩

private lemma weightedNorm_smul_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {r : ℝ} (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin n)) :
    A.weightedNorm (r • z) = r * A.weightedNorm z := by
  rw [Matrix.weightedNorm_def, Matrix.weightedNorm_def]
  have hinner : ⟪r • z, A.toEuclideanLin (r • z)⟫_ℝ = r ^ 2 * ⟪z, A.toEuclideanLin z⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hinner, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private lemma exists_uniform_metric_bounds {n p m : ℕ} [NeZero n]
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {c : ℝ → ℝ}
    {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf) :
    ∃ (mLow mHigh : ℝ), 0 < mLow ∧ 0 < mHigh ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ z : EuclideanSpace ℝ (Fin n),
        mLow * ‖z‖ ≤ (M t).weightedNorm z ∧ (M t).weightedNorm z ≤ mHigh * ‖z‖ := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc 0 (T : ℝ) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_compact : IsCompact S := isCompact_Icc.prod (isCompact_sphere 0 1)
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hS_ne : S.Nonempty :=
    ⟨(0, e₀), ⟨le_rfl, T.coe_nonneg⟩, by simp [he₀_norm]⟩
  have hM_cont : ContinuousOn M (Set.Icc 0 (T : ℝ)) :=
    fun t ht ↦ (hcon.metric_hasDerivAt t ht).continuousAt.continuousWithinAt
  have hwn_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (M q.1).weightedNorm q.2) S := by
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (M q.1).weightedNorm q.2) =
        fun q ↦ Real.sqrt ⟪q.2, matrixToEuclideanCLM n (M q.1) q.2⟫_ℝ := by
      ext q
      rw [Matrix.weightedNorm_def]
      rfl
    rw [heq]
    have hM_clm : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ matrixToEuclideanCLM n (M q.1)) S :=
      (matrixToEuclideanCLM n).continuous.comp_continuousOn
        (hM_cont.comp continuousOn_fst fun q hq ↦ hq.1)
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_snd.inner (hM_clm.clm_apply
      continuousOn_snd))
  obtain ⟨qMin, hqMin_mem, hqMin⟩ := hS_compact.exists_isMinOn hS_ne hwn_cont
  obtain ⟨qMax, hqMax_mem, hqMax⟩ := hS_compact.exists_isMaxOn hS_ne hwn_cont
  let mLow : ℝ := (M qMin.1).weightedNorm qMin.2
  let mHigh : ℝ := (M qMax.1).weightedNorm qMax.2
  have hqMin_ne : qMin.2 ≠ 0 := by
    intro h0
    have h1 : ‖qMin.2‖ = 1 := by simpa [Metric.mem_sphere] using hqMin_mem.2
    simp [h0] at h1
  have hmLow_pos : 0 < mLow :=
    ((hcon.metric_posDef qMin.1 hqMin_mem.1).weightedNorm_pos_iff qMin.2).mpr hqMin_ne
  have hmHigh_pos : 0 < mHigh := hmLow_pos.trans_le (hqMax hqMin_mem)
  refine ⟨mLow, mHigh, hmLow_pos, hmHigh_pos, fun t ht z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, mul_zero, mul_zero,
      ((hcon.metric_posDef t ht).weightedNorm_eq_zero_iff 0).mpr rfl]
    exact ⟨le_rfl, le_rfl⟩
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
    have hu_mem : (t, u) ∈ S := by
      refine ⟨ht, ?_⟩
      simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have hlow_u : mLow ≤ (M t).weightedNorm u := hqMin hu_mem
    have hhigh_u : (M t).weightedNorm u ≤ mHigh := hqMax hu_mem
    rw [weightedNorm_smul_nonneg (M t) (inv_nonneg.mpr hz_pos.le) z] at hlow_u hhigh_u
    have hid : ‖z‖⁻¹ * (M t).weightedNorm z * ‖z‖ = (M t).weightedNorm z := by
      field_simp [hz_pos.ne']
    constructor
    · calc mLow * ‖z‖ ≤ (‖z‖⁻¹ * (M t).weightedNorm z) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hlow_u hz_pos.le
        _ = (M t).weightedNorm z := hid
    · calc (M t).weightedNorm z = (‖z‖⁻¹ * (M t).weightedNorm z) * ‖z‖ := hid.symm
        _ ≤ mHigh * ‖z‖ := mul_le_mul_of_nonneg_right hhigh_u hz_pos.le

end ReanchoredFlowHelpers

/-- Global existence and initial-state continuity of re-anchored deterministic ODE trajectories:
given `IsTimeVaryingContracting` and a reference trajectory `x` on `[0, T]`, for every anchor time
`t₀ ∈ [0, T]` there exists `flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)` such
that `flow y₀ t₀ = y₀`, `t ↦ flow y₀ t` solves `dy/dt = f(t, y, u_t)` on `[t₀, T]`, and
`y₀ ↦ flow y₀ t` is continuous for every `t ∈ [t₀, T]`. -/
theorem exists_reanchoredODEFlow {n p m : ℕ} [NeZero n]
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {c : ℝ → ℝ}
    {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), HasDerivAt x (sde.f t (x t) (sde.u t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    ∃ flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ y₀, flow y₀ t₀ = y₀) ∧
      (∀ y₀, ∀ t ∈ Set.Icc t₀ (T : ℝ),
        HasDerivAt (flow y₀) (sde.f t (flow y₀ t) (sde.u t)) t) ∧
      (∀ t ∈ Set.Icc t₀ (T : ℝ), Continuous (fun y₀ ↦ flow y₀ t)) := by
  obtain ⟨mLow, mHigh, hmLow_pos, hmHigh_pos, hmetric_bounds⟩ := exists_uniform_metric_bounds hcon
  have hx_cont : ContinuousOn (fun s : ℝ ↦ ‖x s‖) (Set.Icc 0 (T : ℝ)) :=
    continuous_norm.comp_continuousOn fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  obtain ⟨X₀_bound, hX₀_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let Xmax : ℝ := max X₀_bound 0
  have hXmax_nn : 0 ≤ Xmax := le_max_right X₀_bound 0
  have hx_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) : ‖x s‖ ≤ Xmax := by
    have hb := hX₀_bound s hs
    rw [Real.norm_eq_abs, abs_norm] at hb
    exact hb.trans (le_max_left X₀_bound 0)
  obtain ⟨C₀_bound, hC₀_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hcon.rate_cont
  let Cmax : ℝ := max C₀_bound 0
  have hCmax_nn : 0 ≤ Cmax := le_max_right C₀_bound 0
  have hc_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) : c s ≤ Cmax := by
    have hb := hC₀_bound s hs
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self (c s)).trans (hb.trans (le_max_left C₀_bound 0))
  let Rsafe (K₀ : ℝ) : ℝ :=
    K₀ + Xmax + (mHigh / mLow) * Real.exp ((T : ℝ) * Cmax) * (K₀ + Xmax) + 1
  have hRsafe_pos {K₀ : ℝ} (hK₀ : 0 ≤ K₀) : 0 < Rsafe K₀ := by
    dsimp only [Rsafe]
    positivity
  let φFam (K₀ : ℝ) (hK₀ : 0 ≤ K₀) :
      ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (exists_clampedDrift_flow hcon (hRsafe_pos hK₀)).choose
  have hφFam_self {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      φFam K₀ hK₀ s s z = z :=
    (exists_clampedDrift_flow hcon (hRsafe_pos hK₀)).choose_spec.1 s z
  have hφFam_cont_t {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      Continuous (fun t ↦ φFam K₀ hK₀ s t z) :=
    (exists_clampedDrift_flow hcon (hRsafe_pos hK₀)).choose_spec.2.1 s z
  have hφFam_deriv {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (s t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun u ↦ φFam K₀ hK₀ s u z)
        (clampedDrift sde T (Rsafe K₀) t (φFam K₀ hK₀ s t z)) t :=
    (exists_clampedDrift_flow hcon (hRsafe_pos hK₀)).choose_spec.2.2.1 s t z
  have hφFam_cont_x {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (s t : ℝ) :
      Continuous (fun z ↦ φFam K₀ hK₀ s t z) :=
    (exists_clampedDrift_flow hcon (hRsafe_pos hK₀)).choose_spec.2.2.2 s t
  have hφFam_unclamped {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {y₀ : EuclideanSpace ℝ (Fin n)}
      (hy₀ : ‖y₀‖ ≤ K₀) :
      ∀ t ∈ Set.Icc t₀ (T : ℝ),
        HasDerivAt (fun u ↦ φFam K₀ hK₀ t₀ u y₀)
          (sde.f t (φFam K₀ hK₀ t₀ t y₀) (sde.u t)) t := by
    let γ (u : ℝ) : EuclideanSpace ℝ (Fin n) := φFam K₀ hK₀ t₀ u y₀
    have hno_escape : ∀ t ∈ Set.Icc t₀ (T : ℝ), ‖γ t‖ < Rsafe K₀ - 1 / 2 := by
      by_contra hbad_ex
      simp only [not_forall, not_lt] at hbad_ex
      obtain ⟨t₁, ht₁, ht₁_ge⟩ := hbad_ex
      let Sbad : Set ℝ := {t ∈ Set.Icc t₀ (T : ℝ) | Rsafe K₀ - 1 / 2 ≤ ‖γ t‖}
      have hS_ne : Sbad.Nonempty := ⟨t₁, ht₁, ht₁_ge⟩
      have hS_closed : IsClosed Sbad :=
        isClosed_Icc.inter (isClosed_le continuous_const
          (continuous_norm.comp (hφFam_cont_t hK₀ t₀ y₀)))
      have hS_bdd : BddBelow Sbad := ⟨t₀, fun t ht ↦ ht.1.1⟩
      let tStar : ℝ := sInf Sbad
      have htStar_mem : tStar ∈ Sbad := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₀_lt_Rsafe : ‖γ t₀‖ < Rsafe K₀ - 1 / 2 := by
        have h1 : γ t₀ = y₀ := hφFam_self hK₀ t₀ y₀
        rw [h1]
        have hnn : 0 ≤ (mHigh / mLow) * Real.exp ((T : ℝ) * Cmax) * (K₀ + Xmax) := by positivity
        dsimp only [Rsafe]
        linarith
      have ht₀_lt_tStar : t₀ < tStar := by
        refine lt_of_le_of_ne htStar_mem.1.1 ?_
        intro heq
        rw [← heq] at htStar_mem
        exact not_lt_of_ge htStar_mem.2 ht₀_lt_Rsafe
      have hIco_sub : Set.Ico t₀ tStar ⊆ {s : ℝ | ‖γ s‖ ≤ Rsafe K₀ - 1 / 2} := by
        intro s hs
        by_contra hs_gt
        have hs_mem : s ∈ Sbad :=
          ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, (lt_of_not_ge hs_gt).le⟩
        exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
      have hAle_closed : IsClosed {s : ℝ | ‖γ s‖ ≤ Rsafe K₀ - 1 / 2} :=
        isClosed_le (continuous_norm.comp (hφFam_cont_t hK₀ t₀ y₀)) continuous_const
      have hIcc_sub : Set.Icc t₀ tStar ⊆ {s : ℝ | ‖γ s‖ ≤ Rsafe K₀ - 1 / 2} := by
        rw [← closure_Ico ht₀_lt_tStar.ne]
        exact hAle_closed.closure_subset_iff.mpr hIco_sub
      have hγ_deriv_seg : ∀ s ∈ Set.Icc t₀ tStar,
          HasDerivAt γ (sde.f s (γ s) (sde.u s)) s := by
        intro s hs
        have hs_T : s ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
          ⟨ht₀.1.trans hs.1, hs.2.trans htStar_mem.1.2⟩
        have hs_le : ‖γ s‖ ≤ Rsafe K₀ := by
          have h1 : ‖γ s‖ ≤ Rsafe K₀ - 1 / 2 := hIcc_sub hs
          linarith
        have hd := hφFam_deriv hK₀ t₀ s y₀
        simpa only [γ, clampedDrift, clampToIcc_eq_self hs_T, radialClamp_eq_self hs_le] using hd
      have hx_deriv_seg : ∀ s ∈ Set.Icc t₀ tStar,
          HasDerivAt x (sde.f s (x s) (sde.u s)) s :=
        fun s hs ↦ hx s ⟨ht₀.1.trans hs.1, hs.2.trans htStar_mem.1.2⟩
      have hcon_ineq := deterministic_contraction_weightedNorm_le hcon ht₀.1 htStar_mem.1.2
        ht₀_lt_tStar.le hγ_deriv_seg hx_deriv_seg ⟨ht₀_lt_tStar.le, le_rfl⟩
      have hint_le : ∫ τ in t₀..tStar, c τ ≤ (T : ℝ) * Cmax := by
        have hsub : Set.Icc t₀ tStar ⊆ Set.Icc 0 (T : ℝ) :=
          fun τ hτ ↦ ⟨ht₀.1.trans hτ.1, hτ.2.trans htStar_mem.1.2⟩
        have hint : IntervalIntegrable c MeasureTheory.volume t₀ tStar :=
          (hcon.rate_cont.mono hsub).intervalIntegrable_of_Icc ht₀_lt_tStar.le
        have h1 : ∫ τ in t₀..tStar, c τ ≤ ∫ _ in t₀..tStar, Cmax :=
          intervalIntegral.integral_mono_on ht₀_lt_tStar.le hint intervalIntegrable_const
            fun τ hτ ↦ hc_le (hsub hτ)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hlen : tStar - t₀ ≤ (T : ℝ) := by linarith [ht₀.1, htStar_mem.1.2]
        exact h1.trans (mul_le_mul_of_nonneg_right hlen hCmax_nn)
      have htStar_T : tStar ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
        ⟨ht₀.1.trans ht₀_lt_tStar.le, htStar_mem.1.2⟩
      have hinit_wn : (M t₀).weightedNorm (γ t₀ - x t₀) ≤ mHigh * (K₀ + Xmax) := by
        have hγ0 : γ t₀ = y₀ := hφFam_self hK₀ t₀ y₀
        rw [hγ0]
        have h1 := (hmetric_bounds t₀ ht₀ (y₀ - x t₀)).2
        have h2 : ‖y₀ - x t₀‖ ≤ K₀ + Xmax :=
          (norm_sub_le y₀ (x t₀)).trans (add_le_add hy₀ (hx_le ht₀))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hmHigh_pos.le)
      have hwn_tStar : (M tStar).weightedNorm (γ tStar - x tStar) ≤
          Real.exp ((T : ℝ) * Cmax) * (mHigh * (K₀ + Xmax)) :=
        hcon_ineq.trans (mul_le_mul (Real.exp_le_exp.mpr hint_le) hinit_wn
          (Matrix.weightedNorm_nonneg _ _) (Real.exp_pos _).le)
      have hlow_tStar := (hmetric_bounds tStar htStar_T (γ tStar - x tStar)).1
      have hdiff_norm : ‖γ tStar - x tStar‖ ≤
          (mHigh / mLow) * Real.exp ((T : ℝ) * Cmax) * (K₀ + Xmax) := by
        have hmul : ‖γ tStar - x tStar‖ * mLow ≤
            mHigh * Real.exp ((T : ℝ) * Cmax) * (K₀ + Xmax) := by
          linarith
        have hrhs_eq : (mHigh / mLow) * Real.exp ((T : ℝ) * Cmax) * (K₀ + Xmax) =
            (mHigh * Real.exp ((T : ℝ) * Cmax) * (K₀ + Xmax)) / mLow := by
          ring
        rw [hrhs_eq, le_div_iff₀ hmLow_pos]
        exact hmul
      have hnorm_tStar : ‖γ tStar‖ ≤ Rsafe K₀ - 1 := by
        have htri : ‖γ tStar‖ ≤ ‖x tStar‖ + ‖γ tStar - x tStar‖ := by
          simpa only [add_sub_cancel] using norm_add_le (x tStar) (γ tStar - x tStar)
        have hx_tStar := hx_le htStar_T
        dsimp only [Rsafe]
        linarith
      linarith [htStar_mem.2]
    intro t ht
    have ht_T : t ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨ht₀.1.trans ht.1, ht.2⟩
    have ht_le : ‖γ t‖ ≤ Rsafe K₀ := by
      have hlt := hno_escape t ht
      linarith
    have hd := hφFam_deriv hK₀ t₀ t y₀
    simpa only [γ, clampedDrift, clampToIcc_eq_self ht_T, radialClamp_eq_self ht_le] using hd
  let flow (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
    φFam ((⌊‖y₀‖⌋₊ : ℝ) + 1) (by positivity) t₀ t y₀
  have hflow_init (y₀ : EuclideanSpace ℝ (Fin n)) : flow y₀ t₀ = y₀ :=
    hφFam_self (K₀ := (⌊‖y₀‖⌋₊ : ℝ) + 1) (by positivity) t₀ y₀
  have hflow_deriv (y₀ : EuclideanSpace ℝ (Fin n)) :
      ∀ t ∈ Set.Icc t₀ (T : ℝ), HasDerivAt (flow y₀) (sde.f t (flow y₀ t) (sde.u t)) t :=
    hφFam_unclamped (by positivity) (Nat.lt_floor_add_one ‖y₀‖).le
  have hflow_eq_of_le {K₁ : ℝ} (hK₁ : 0 ≤ K₁) {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ K₁)
      {t : ℝ} (ht : t ∈ Set.Icc t₀ (T : ℝ)) :
      flow z t = φFam K₁ hK₁ t₀ t z := by
    have hd₁ : ∀ s ∈ Set.Icc t₀ t, HasDerivAt (flow z) (sde.f s (flow z s) (sde.u s)) s :=
      fun s hs ↦ hflow_deriv z s ⟨hs.1, hs.2.trans ht.2⟩
    have hd₂ : ∀ s ∈ Set.Icc t₀ t,
        HasDerivAt (fun u ↦ φFam K₁ hK₁ t₀ u z)
          (sde.f s (φFam K₁ hK₁ t₀ s z) (sde.u s)) s :=
      fun s hs ↦ hφFam_unclamped hK₁ hz s ⟨hs.1, hs.2.trans ht.2⟩
    have hwn := deterministic_contraction_weightedNorm_le hcon ht₀.1 ht.2 ht.1 hd₁ hd₂
      ⟨ht.1, le_rfl⟩
    rw [hflow_init z, hφFam_self hK₁ t₀ z, sub_self,
      ((hcon.metric_posDef t₀ ht₀).weightedNorm_eq_zero_iff 0).mpr rfl, mul_zero] at hwn
    have hwn0 : (M t).weightedNorm (flow z t - φFam K₁ hK₁ t₀ t z) = 0 :=
      le_antisymm hwn (Matrix.weightedNorm_nonneg _ _)
    have hpd_t := hcon.metric_posDef t ⟨ht₀.1.trans ht.1, ht.2⟩
    exact sub_eq_zero.mp ((hpd_t.weightedNorm_eq_zero_iff _).mp hwn0)
  refine ⟨flow, hflow_init, hflow_deriv, fun t ht ↦ continuous_iff_continuousAt.mpr fun y₀ ↦ ?_⟩
  let K₁ : ℝ := ‖y₀‖ + 1
  have hK₁ : 0 ≤ K₁ := by positivity
  have hcont_K₁ : ContinuousAt (fun z ↦ φFam K₁ hK₁ t₀ t z) y₀ :=
    (hφFam_cont_x hK₁ t₀ t).continuousAt
  refine hcont_K₁.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one)
    fun z hz ↦ ?_)
  have hz_le : ‖z‖ ≤ K₁ := by
    have hd : ‖z - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖y₀‖ + ‖z - y₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le y₀ (z - y₀)
    dsimp only [K₁]
    linarith
  exact (hflow_eq_of_le hK₁ hz_le ht).symm

/-! ### 3. Re-Anchored Segment Trajectory Concentration -/

/-- Local segment trajectory concentration on `[t₀, t₁] ⊆ [0, T]` under strong contraction:
re-anchoring a deterministic ODE trajectory `y` at `y(t₀) = X_{t₀}` yields both pathwise ODE
evolution on `[t₀, t₁]` and high-probability concentration
`P(∀ t ∈ [t₀, t₁], ‖X_t - y_t‖_{M_t} ≤ √((∫_{t₀}^{t₁} σ̄_τ² exp(-2 ψ_τ) dτ) (ε₁ n + ε₂ log(1/δ'))))
≥ 1 - δ'`. -/
theorem reanchored_segment_concentration_bound {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories sde ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hstrong : IsStronglyContracting sde T c M Mdot Jf)
    {t₀ t₁ : ℝ≥0} (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    {δ' ε : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ y : Ω → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ ω, y ω (t₀ : ℝ) = stateAt X t₀ ω) ∧
      (∀ ω, ∀ t ∈ Set.Icc (t₀ : ℝ) (t₁ : ℝ),
        HasDerivAt (y ω) (sde.f t (y ω t) (sde.u t)) t) ∧
      (∀ t ∈ Set.Icc (t₀ : ℝ) (t₁ : ℝ), StronglyMeasurable (fun ω ↦ y ω t)) ∧
      1 - δ' ≤ P.real {ω | ∀ t : ℝ≥0, t₀ ≤ t → t ≤ t₁ →
        (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
          Real.sqrt ((∫ τ in (t₀ : ℝ)..(t₁ : ℝ),
              effectiveDiffusionBound M σ τ ^ 2 *
                Real.exp (-2 * cumulativeContractionRate c τ)) *
            (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ')))} := by
  rw [isStronglyContracting_iff] at hstrong
  rcases hstrong with ⟨hcon, hc_neg⟩
  have ht₀_mem : (t₀ : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨t₀.coe_nonneg, NNReal.coe_le_coe.mpr (ht₀₁.trans ht₁)⟩
  obtain ⟨flow, hflow_init, hflow_deriv, hflow_cont⟩ :=
    exists_reanchoredODEFlow hcon hassoc.det_deriv ht₀_mem
  let y (ω : Ω) (t : ℝ) : EuclideanSpace ℝ (Fin n) := flow (stateAt X t₀ ω) t
  let Δ : ℝ≥0 := t₁ - t₀
  have hadd_Δ : t₀ + Δ = t₁ := add_tsub_cancel_of_le ht₀₁
  have hadd_Δ_real : (t₀ : ℝ) + (Δ : ℝ) = (t₁ : ℝ) := by exact_mod_cast hadd_Δ
  let sde' : ControlledItoSDE n p m :=
    { f := fun s z u ↦ sde.f ((t₀ : ℝ) + s) z u
      g := fun s z ↦ sde.g ((t₀ : ℝ) + s) z
      u := fun s ↦ sde.u ((t₀ : ℝ) + s) }
  let M' (s : ℝ) : Matrix (Fin n) (Fin n) ℝ := M ((t₀ : ℝ) + s)
  let Mdot' (s : ℝ) : Matrix (Fin n) (Fin n) ℝ := Mdot ((t₀ : ℝ) + s)
  let c' (s : ℝ) : ℝ := c ((t₀ : ℝ) + s)
  let Jf' (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
      Matrix (Fin n) (Fin n) ℝ := Jf ((t₀ : ℝ) + s) z u
  let X' (i : Fin n) (s : ℝ≥0) (ω : Ω) : ℝ := X i (t₀ + s) ω
  let B' (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := B j (t₀ + s) ω - B j t₀ ω
  let y' (ω : Ω) (s : ℝ) : EuclideanSpace ℝ (Fin n) := y ω ((t₀ : ℝ) + s)
  have hmem_shift {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) :
      (t₀ : ℝ) + s ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨add_nonneg t₀.coe_nonneg hs.1, by linarith [hs.2, hadd_Δ_real, NNReal.coe_le_coe.mpr ht₁]⟩
  have hX'_ito (i : Fin n) :
      IsFilteredMultiItoProcess (PaperLib.MeasureTheory.Filtration.timeShift ℱ t₀) B' P
        (X' i) (fun ω ↦ X' i 0 ω)
        (fun s ω ↦ sde'.f (s : ℝ) (stateAt X' s ω) (sde'.u (s : ℝ)) i)
        (fun j s ω ↦ sde'.g (s : ℝ) (stateAt X' s ω) i j) := by
    have hsh :=
      PaperLib.ProbabilityTheory.IsFilteredMultiItoProcess.shift (hassoc.ito_coord i) t₀
    have hstate_eq (s : ℝ≥0) (ω : Ω) : stateAt X' s ω = stateAt X (t₀ + s) ω := by
      ext k
      simp [stateAt_apply, X']
    simpa only [X', B', sde', add_zero, NNReal.coe_add, hstate_eq] using hsh
  have hstateAt_sm : StronglyMeasurable[ℱ t₀] (fun ω ↦ stateAt X t₀ ω) := by
    have hcoord (i : Fin n) : StronglyMeasurable[ℱ t₀] (fun ω ↦ X i t₀ ω) :=
      (hassoc.ito_coord i).stronglyAdapted_X t₀
    have hsum_eq : (fun ω ↦ stateAt X t₀ ω) =
        ∑ i : Fin n, fun ω ↦ X i t₀ ω • EuclideanSpace.single i (1 : ℝ) := by
      ext ω j
      simp [stateAt_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hsum_eq]
    exact Finset.univ.stronglyMeasurable_sum fun i _ ↦
      (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hshift_deriv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ (t₀ : ℝ) + u) 1 s := by
    simpa using (hasDerivAt_id' s).const_add (t₀ : ℝ)
  have hy'_flow :
      AdaptedDeterministicFlow sde' (PaperLib.MeasureTheory.Filtration.timeShift ℱ t₀)
        P Δ X' y' :=
    { init := .of_forall fun ω ↦ by
        ext i
        simp [y', y, add_zero, hflow_init, stateAt_apply, X']
      deriv := fun ω s hs ↦ by
        have hts : (t₀ : ℝ) + s ∈ Set.Icc (t₀ : ℝ) (T : ℝ) :=
          ⟨le_add_of_nonneg_right hs.1, (hmem_shift hs).2⟩
        have hd := (hflow_deriv (stateAt X t₀ ω) ((t₀ : ℝ) + s) hts).scomp s (hshift_deriv s)
        simpa only [Function.comp_def, one_smul, y', y, sde'] using hd
      deriv_cont := fun ω ↦ by
        have hy_cont : ContinuousOn (y' ω) (Set.Icc 0 (Δ : ℝ)) := fun s hs ↦ by
          have hts : (t₀ : ℝ) + s ∈ Set.Icc (t₀ : ℝ) (T : ℝ) :=
            ⟨le_add_of_nonneg_right hs.1, (hmem_shift hs).2⟩
          exact (((hflow_deriv (stateAt X t₀ ω) ((t₀ : ℝ) + s) hts).scomp s
            (hshift_deriv s)).continuousAt).continuousWithinAt
        exact hcon.drift_cont.comp
          ((continuousOn_const.add continuousOn_id).prodMk hy_cont)
          fun s hs ↦ ⟨hmem_shift hs, trivial⟩
      adapted := fun s hs ↦ by
        have hts : (t₀ : ℝ) + (s : ℝ) ∈ Set.Icc (t₀ : ℝ) (T : ℝ) :=
          ⟨le_add_of_nonneg_right s.coe_nonneg,
            (hmem_shift ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩).2⟩
        have hsm_shift :
            StronglyMeasurable[(PaperLib.MeasureTheory.Filtration.timeShift ℱ t₀) s]
              (fun ω ↦ stateAt X t₀ ω) := by
          rw [PaperLib.MeasureTheory.Filtration.timeShift_apply]
          exact hstateAt_sm.mono (ℱ.mono le_self_add)
        exact (hflow_cont ((t₀ : ℝ) + (s : ℝ)) hts).comp_stronglyMeasurable hsm_shift }
  have hg' : HasUniformDiffusionBound sde' Δ σ :=
    { sigma_pos := hg.sigma_pos
      diffusion_le := fun s hs z ↦ hg.diffusion_le ((t₀ : ℝ) + s) (hmem_shift hs) z }
  have hshift_prod_cont : Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((t₀ : ℝ) + q.1, q.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hcon' : IsTimeVaryingContracting sde' Δ c' M' Mdot' Jf' :=
    { metric_posDef := fun s hs ↦ hcon.metric_posDef ((t₀ : ℝ) + s) (hmem_shift hs)
      metric_hasDerivAt := fun s hs ↦ by
        have hd := (hcon.metric_hasDerivAt ((t₀ : ℝ) + s) (hmem_shift hs)).scomp s
          (hshift_deriv s)
        simpa only [Function.comp_def, one_smul, M', Mdot'] using hd
      metric_deriv_cont :=
        hcon.metric_deriv_cont.comp (continuousOn_const.add continuousOn_id)
          fun s hs ↦ hmem_shift hs
      rate_cont :=
        hcon.rate_cont.comp (continuousOn_const.add continuousOn_id)
          fun s hs ↦ hmem_shift hs
      drift_cont :=
        hcon.drift_cont.comp hshift_prod_cont.continuousOn
          fun q hq ↦ ⟨hmem_shift hq.1, trivial⟩
      drift_hasFDerivAt := fun s hs z ↦ hcon.drift_hasFDerivAt ((t₀ : ℝ) + s) (hmem_shift hs) z
      jacobian_cont :=
        hcon.jacobian_cont.comp hshift_prod_cont.continuousOn
          fun q hq ↦ ⟨hmem_shift hq.1, trivial⟩
      contraction_lmi := fun s hs z ↦ hcon.contraction_lmi ((t₀ : ℝ) + s) (hmem_shift hs) z }
  have htraj := trajectory_concentration_bound_flow hX'_ito hy'_flow hg' hcon'
    hδ'0 hδ'1 hε0 hε1
  have hψ_shift {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ : ℝ)) :
      cumulativeContractionRate c' s =
        cumulativeContractionRate c ((t₀ : ℝ) + s) - cumulativeContractionRate c (t₀ : ℝ) := by
    rw [cumulativeContractionRate_def, cumulativeContractionRate_def,
      cumulativeContractionRate_def]
    have hchg : ∫ u in (0 : ℝ)..s, c' u =
        ∫ τ in (t₀ : ℝ)..((t₀ : ℝ) + s), c τ := by
      have hcomp := intervalIntegral.integral_comp_add_left c (t₀ : ℝ) (a := (0 : ℝ)) (b := s)
      rw [add_zero] at hcomp
      exact hcomp
    have hsub1 : Set.Icc (0 : ℝ) (t₀ : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
      fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht₀_mem.2⟩
    have h1 : IntervalIntegrable c MeasureTheory.volume 0 (t₀ : ℝ) :=
      (hcon.rate_cont.mono hsub1).intervalIntegrable_of_Icc t₀.coe_nonneg
    have hsub2 : Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + s) ⊆ Set.Icc 0 (T : ℝ) :=
      fun τ hτ ↦ ⟨t₀.coe_nonneg.trans hτ.1, hτ.2.trans (hmem_shift hs).2⟩
    have h2 : IntervalIntegrable c MeasureTheory.volume (t₀ : ℝ) ((t₀ : ℝ) + s) :=
      (hcon.rate_cont.mono hsub2).intervalIntegrable_of_Icc (le_add_of_nonneg_right hs.1)
    rw [hchg, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  have hΨ_shift : scaledDiffusionEnergy M' σ c' (Δ : ℝ) =
      Real.exp (2 * cumulativeContractionRate c (t₀ : ℝ)) *
        ∫ τ in (t₀ : ℝ)..(t₁ : ℝ),
          effectiveDiffusionBound M σ τ ^ 2 *
            Real.exp (-2 * cumulativeContractionRate c τ) := by
    rw [scaledDiffusionEnergy_def]
    have hcongr : ∫ u in (0 : ℝ)..(Δ : ℝ),
        effectiveDiffusionBound M' σ u ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c' u) =
        ∫ u in (0 : ℝ)..(Δ : ℝ),
          Real.exp (2 * cumulativeContractionRate c (t₀ : ℝ)) *
            (effectiveDiffusionBound M σ ((t₀ : ℝ) + u) ^ 2 *
              Real.exp (-2 * cumulativeContractionRate c ((t₀ : ℝ) + u))) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le Δ.coe_nonneg] at hu
      have heff : effectiveDiffusionBound M' σ u = effectiveDiffusionBound M σ ((t₀ : ℝ) + u) := by
        rw [effectiveDiffusionBound_def, effectiveDiffusionBound_def]
      have hexp : Real.exp (-2 * cumulativeContractionRate c' u) =
          Real.exp (2 * cumulativeContractionRate c (t₀ : ℝ)) *
            Real.exp (-2 * cumulativeContractionRate c ((t₀ : ℝ) + u)) := by
        rw [hψ_shift hu, ← Real.exp_add]
        congr 1
        ring
      change effectiveDiffusionBound M' σ u ^ 2 * Real.exp (-2 * cumulativeContractionRate c' u) = _
      rw [heff, hexp]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hchg := intervalIntegral.integral_comp_add_left
      (fun τ ↦ effectiveDiffusionBound M σ τ ^ 2 *
        Real.exp (-2 * cumulativeContractionRate c τ))
      (t₀ : ℝ) (a := (0 : ℝ)) (b := (Δ : ℝ))
    rw [add_zero, hadd_Δ_real] at hchg
    exact hchg
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hprob : IsProbabilityMeasure P :=
    (hassoc.ito_coord i₀).isFilteredIndepPreBrownian.isProbabilityMeasure
  have hne_top (A : Set Ω) : P A ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.subset_univ A))
      (by rw [hprob.measure_univ]; exact ENNReal.one_lt_top)).ne
  refine ⟨y, fun ω ↦ hflow_init _, fun ω t ht ↦ hflow_deriv _ t
    ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr ht₁)⟩, fun t ht ↦
    (hflow_cont t ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr ht₁)⟩).comp_stronglyMeasurable
      (hstateAt_sm.mono (ℱ.le t₀)), ?_⟩
  refine htraj.trans (measureReal_mono (h₂ := hne_top _) fun ω hω t ht₀t htt₁ ↦ ?_)
  let s : ℝ≥0 := t - t₀
  have hs_le : s ≤ Δ := tsub_le_tsub_right htt₁ t₀
  have hts_eq : t₀ + s = t := add_tsub_cancel_of_le ht₀t
  have hts_real : (t₀ : ℝ) + (s : ℝ) = (t : ℝ) := by exact_mod_cast hts_eq
  have hbound_s := hω s hs_le
  have hstate_eq : stateAt X' s ω = stateAt X t ω := by
    ext i
    simp [stateAt_apply, X', hts_eq]
  have hy_eq : y' ω (s : ℝ) = y ω (t : ℝ) := by simp [y', hts_real]
  have hM_eq : M' (s : ℝ) = M (t : ℝ) := by simp [M', hts_real]
  rw [hstate_eq, hy_eq, hM_eq] at hbound_s
  refine hbound_s.trans ?_
  rw [trajectoryTubeRadius_def, hΨ_shift]
  have hs_mem : (s : ℝ) ∈ Set.Icc (0 : ℝ) (Δ : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs_le⟩
  rw [hψ_shift hs_mem, hts_real]
  refine Real.sqrt_le_sqrt ?_
  have hfac_nn : 0 ≤ epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ') := by
    have h1 : 1 ≤ 1 / δ' := one_le_one_div hδ'0 hδ'1.le
    have hl : 0 ≤ Real.log (1 / δ') := Real.log_nonneg h1
    have he1 := (epsOne_pos hε0 hε1).le
    have he2 := (epsTwo_pos hε0).le
    positivity
  refine mul_le_mul_of_nonneg_right ?_ hfac_nn
  have hexp_cancel : Real.exp (2 * (cumulativeContractionRate c (t : ℝ) -
      cumulativeContractionRate c (t₀ : ℝ))) *
      (Real.exp (2 * cumulativeContractionRate c (t₀ : ℝ)) *
        ∫ τ in (t₀ : ℝ)..(t₁ : ℝ),
          effectiveDiffusionBound M σ τ ^ 2 *
            Real.exp (-2 * cumulativeContractionRate c τ)) =
      Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
        ∫ τ in (t₀ : ℝ)..(t₁ : ℝ),
          effectiveDiffusionBound M σ τ ^ 2 *
            Real.exp (-2 * cumulativeContractionRate c τ) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  rw [hexp_cancel]
  have hseg_nn : 0 ≤ ∫ τ in (t₀ : ℝ)..(t₁ : ℝ),
      effectiveDiffusionBound M σ τ ^ 2 *
        Real.exp (-2 * cumulativeContractionRate c τ) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr ht₀₁) fun τ _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hψt_nonpos : cumulativeContractionRate c (t : ℝ) ≤ 0 := by
    rw [cumulativeContractionRate_def]
    have hsub : Set.Icc (0 : ℝ) (t : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
      fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (NNReal.coe_le_coe.mpr (htt₁.trans ht₁))⟩
    have hint : IntervalIntegrable c MeasureTheory.volume 0 (t : ℝ) :=
      (hcon.rate_cont.mono hsub).intervalIntegrable_of_Icc t.coe_nonneg
    simpa using intervalIntegral.integral_mono_on t.coe_nonneg hint intervalIntegrable_const
      fun τ hτ ↦ (hc_neg τ (hsub hτ)).le
  have hexp_le_one : Real.exp (2 * cumulativeContractionRate c (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact mul_le_of_le_one_left hseg_nn hexp_le_one

end Papers.arxiv_2604_01403
