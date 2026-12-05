/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03136.SpectralDecomp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Uniform Stability Certification via Critical–Residual Decomposition

Residual dissipation margin, weighted spillover estimates, the common quadratic certificate for
the finite-dimensional critical subsystem, the coupled Lyapunov uniform exponential stability
certificate for regular evolution families, and the explicit small-gain criterion for Amadou Cissé,
*Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems*
(`arXiv:2609.03136v1`).

## Main declarations

* `Papers.arxiv_2609_03136.residualAntidissip_le_norm`,
  `Papers.arxiv_2609_03136.residualAntidissip_le_symm_norm`,
  `Papers.arxiv_2609_03136.residualAntidissip_le_opNorm`,
  `Papers.arxiv_2609_03136.inner_neg_residual_le`,
  `Papers.arxiv_2609_03136.residual_spectral_coercivity`,
  `Papers.arxiv_2609_03136.uniform_high_frequency_dissipation`
* `Papers.arxiv_2609_03136.weightedGammaCS_le`,
  `Papers.arxiv_2609_03136.weightedGammaSC_le`,
  `Papers.arxiv_2609_03136.weighted_spillover_estimates`
* `Papers.arxiv_2609_03136.satisfiesCriticalLMI_iff_inner`,
  `Papers.arxiv_2609_03136.IsCriticalWeight.exists_norm_sq_bounds`,
  `Papers.arxiv_2609_03136.critical_quadratic_certificate`
* `Papers.arxiv_2609_03136.coupledLyapunov`,
  `Papers.arxiv_2609_03136.strong_solution_critical_residual_decay`,
  `Papers.arxiv_2609_03136.critical_residual_stability_certificate`
* `Papers.arxiv_2609_03136.smallGain_iff_exists_eta`,
  `Papers.arxiv_2609_03136.explicit_small_gain_criterion`

## Source correspondence

Corresponds to Section 6 of
`sn-article.tex` (`arXiv:2609.03136v1`):
, ,
, ,
, ,
, ,
,
, ,
, ,
, , and
.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter MeasureTheory Module Submodule Topology
open scoped InnerProductSpace LinearPMap

/-! ### Residual antidissipative bounds and dissipation margin -/

section ResidualAnalysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private def residualAntidissipSet (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) : Set ℝ :=
  {r : ℝ | ∃ x : residualSubspace b N, ‖(x : X)‖ = 1 ∧
    r = ⟪-(residualProj b N (L (residualProj b N (x : X)))), (x : X)⟫_ℝ}

private lemma residualAntidissipSet_nonempty (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    (residualAntidissipSet b L N).Nonempty := by
  let x : residualSubspace b N := ⟨b N, basis_mem_residualSubspace b le_rfl⟩
  exact ⟨_, x, b.orthonormal.1 N, rfl⟩

private lemma residualProj_apply_of_mem (b : HilbertBasis ℕ ℝ X) (N : ℕ) {y : X}
    (hy : y ∈ residualSubspace b N) :
    residualProj b N y = y := by
  rw [residualProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr hy

private lemma residualProj_apply_eq_self (b : HilbertBasis ℕ ℝ X) (N : ℕ)
    (x : residualSubspace b N) :
    residualProj b N (x : X) = (x : X) :=
  residualProj_apply_of_mem b N x.property

private lemma criticalProj_apply_eq_self (b : HilbertBasis ℕ ℝ X) (N : ℕ)
    (x : criticalSubspace b N) :
    criticalProj b N (x : X) = (x : X) := by
  rw [criticalProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr x.property

private lemma residualAntidissipSet_bddAbove_norm (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X)
    (N : ℕ) :
    ∀ r ∈ residualAntidissipSet b L N,
      r ≤ ‖(residualProj b N).comp (L.comp (residualProj b N))‖ := by
  rintro r ⟨x, hx1, rfl⟩
  let T : X →L[ℝ] X := (residualProj b N).comp (L.comp (residualProj b N))
  have hle : ⟪-(T (x : X)), (x : X)⟫_ℝ ≤ ‖T (x : X)‖ * ‖(x : X)‖ := by
    calc ⟪-(T (x : X)), (x : X)⟫_ℝ
        ≤ |⟪-(T (x : X)), (x : X)⟫_ℝ| := le_abs_self _
      _ = |⟪T (x : X), (x : X)⟫_ℝ| := by rw [inner_neg_left, abs_neg]
      _ ≤ ‖T (x : X)‖ * ‖(x : X)‖ := abs_real_inner_le_norm _ _
  calc ⟪-(residualProj b N (L (residualProj b N (x : X)))), (x : X)⟫_ℝ
      = ⟪-(T (x : X)), (x : X)⟫_ℝ := rfl
    _ ≤ ‖T (x : X)‖ * ‖(x : X)‖ := hle
    _ ≤ (‖T‖ * ‖(x : X)‖) * ‖(x : X)‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm (x : X)) (norm_nonneg _)
    _ = ‖T‖ := by rw [hx1, mul_one, mul_one]

/-- The residual antidissipative constant satisfies `ℓ_s ≤ ‖Q_N L Q_N‖`. -/
theorem residualAntidissip_le_norm (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    residualAntidissip b L N ≤ ‖(residualProj b N).comp (L.comp (residualProj b N))‖ := by
  rw [residualAntidissip_def]
  exact csSup_le (residualAntidissipSet_nonempty b L N) (residualAntidissipSet_bddAbove_norm b L N)

/-- Symmetrized operator-norm bound for the residual antidissipative constant. -/
theorem residualAntidissip_le_symm_norm [CompleteSpace X] (b : HilbertBasis ℕ ℝ X)
    (L : X →L[ℝ] X) (N : ℕ) :
    residualAntidissip b L N ≤
      ‖(-(1 / 2 : ℝ)) • ((residualProj b N).comp (L.comp (residualProj b N)) +
        (residualProj b N).comp (L.adjoint.comp (residualProj b N)))‖ := by
  rw [residualAntidissip_def]
  refine csSup_le (residualAntidissipSet_nonempty b L N) ?_
  rintro r ⟨x, hx1, rfl⟩
  let Q : X →L[ℝ] X := residualProj b N
  let T : X →L[ℝ] X := Q.comp (L.comp Q)
  let S : X →L[ℝ] X := (-(1 / 2 : ℝ)) • (T + Q.comp (L.adjoint.comp Q))
  have hQsa : IsSelfAdjoint Q := by
    dsimp only [Q]
    rw [residualProj_def]
    exact isSelfAdjoint_starProjection _
  have hTadj : T.adjoint = Q.comp (L.adjoint.comp Q) := by
    simp [T, ContinuousLinearMap.adjoint_comp, hQsa.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hsym : ⟪-(T (x : X)), (x : X)⟫_ℝ = ⟪S (x : X), (x : X)⟫_ℝ := by
    have h1 : ⟪(Q.comp (L.adjoint.comp Q)) (x : X), (x : X)⟫_ℝ = ⟪(x : X), T (x : X)⟫_ℝ := by
      rw [← hTadj]
      exact ContinuousLinearMap.adjoint_inner_left T (x : X) (x : X)
    have h2 : ⟪(x : X), T (x : X)⟫_ℝ = ⟪T (x : X), (x : X)⟫_ℝ := real_inner_comm _ _
    simp only [S, smul_apply, add_apply, inner_smul_left, inner_add_left, inner_neg_left,
      starRingEnd_apply, star_trivial, h1, h2]
    ring
  calc ⟪-(Q (L (Q (x : X)))), (x : X)⟫_ℝ
      = ⟪S (x : X), (x : X)⟫_ℝ := hsym
    _ ≤ |⟪S (x : X), (x : X)⟫_ℝ| := le_abs_self _
    _ ≤ ‖S (x : X)‖ * ‖(x : X)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖S‖ * ‖(x : X)‖) * ‖(x : X)‖ :=
        mul_le_mul_of_nonneg_right (S.le_opNorm (x : X)) (norm_nonneg _)
    _ = ‖S‖ := by rw [hx1, mul_one, mul_one]

/-- Uniform operator-norm bound `ℓ_s ≤ ‖L‖`. -/
theorem residualAntidissip_le_opNorm (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    residualAntidissip b L N ≤ ‖L‖ := by
  have hQ : ‖residualProj b N‖ ≤ 1 := by
    rw [residualProj_def]
    exact Submodule.starProjection_norm_le _
  calc residualAntidissip b L N
      ≤ ‖(residualProj b N).comp (L.comp (residualProj b N))‖ :=
        residualAntidissip_le_norm b L N
    _ ≤ ‖residualProj b N‖ * ‖L.comp (residualProj b N)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖L‖ * ‖residualProj b N‖) :=
        mul_le_mul hQ (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖L‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQ (norm_nonneg L)) zero_le_one
    _ = ‖L‖ := by ring

/-- Quadratic residual antidissipativity bound on `X_s`. -/
theorem inner_neg_residual_le (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ)
    (x_s : residualSubspace b N) :
    ⟪-(residualProj b N (L (x_s : X))), (x_s : X)⟫_ℝ ≤
      residualAntidissip b L N * ‖(x_s : X)‖ ^ 2 := by
  by_cases hx : (x_s : X) = 0
  · simp [hx]
  have hc : 0 < ‖(x_s : X)‖ := norm_pos_iff.mpr hx
  let u : residualSubspace b N := ‖(x_s : X)‖⁻¹ • x_s
  have hu_norm : ‖(u : X)‖ = 1 := by
    change ‖‖(x_s : X)‖⁻¹ • (x_s : X)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne']
  have hu_mem : ⟪-(residualProj b N (L (residualProj b N (u : X)))), (u : X)⟫_ℝ ∈
      residualAntidissipSet b L N :=
    ⟨u, hu_norm, rfl⟩
  have hsup : ⟪-(residualProj b N (L (residualProj b N (u : X)))), (u : X)⟫_ℝ ≤
      residualAntidissip b L N := by
    rw [residualAntidissip_def]
    exact le_csSup ⟨_, residualAntidissipSet_bddAbove_norm b L N⟩ hu_mem
  have hscale : ⟪-(residualProj b N (L (residualProj b N (u : X)))), (u : X)⟫_ℝ =
      (‖(x_s : X)‖ ^ 2)⁻¹ * ⟪-(residualProj b N (L (x_s : X))), (x_s : X)⟫_ℝ := by
    rw [residualProj_apply_eq_self b N u]
    change ⟪-(residualProj b N (L (‖(x_s : X)‖⁻¹ • (x_s : X)))),
      ‖(x_s : X)‖⁻¹ • (x_s : X)⟫_ℝ = _
    simp only [L.map_smul, (residualProj b N).map_smul, inner_neg_left,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  rw [hscale, inv_mul_le_iff₀ (pow_pos hc 2)] at hsup
  simpa only [mul_comm] using hsup

/-- Spectral coercivity on the residual subspace:
`λ_{N+1} ‖x_s‖² ≤ ⟪A₀ x_s, x_s⟫` for every `x_s ∈ D(A₀) ∩ X_s`. -/
theorem residual_spectral_coercivity [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (N : ℕ) (x_s : A₀.domain) (hxs : (x_s : X) ∈ residualSubspace b N) :
    lam N * ‖(x_s : X)‖ ^ 2 ≤ ⟪A₀ x_s, (x_s : X)⟫_ℝ := by
  rw [residualSubspace_def] at hxs
  have horth : ∀ i : ℕ, i < N → ⟪b i, (x_s : X)⟫_ℝ = 0 := fun i hi ↦
    (Submodule.mem_orthogonal _ _).mp hxs _ (basis_mem_criticalSubspace b hi)
  have hcoer := LinearPMap.mul_norm_sq_le_re_inner_of_orthogonal_lt
    hA₀.isSelfAdjoint.isFormalAdjoint hmono hb N x_s horth
  simpa only [RCLike.re_to_real, real_inner_comm] using hcoer

private lemma eigval_pos_of_isPrincipalOperator [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n) (n : ℕ) :
    0 < lam n := by
  obtain ⟨hn, hbn⟩ := hb n
  have hpos := hA₀.isPositiveDefinite.re_inner_pos (x := ⟨b n, hn⟩) (b.orthonormal.ne_zero n)
  rw [hbn, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 n, one_pow, mul_one,
    RCLike.re_to_real] at hpos
  exact hpos

/-- Pointwise residual dissipation estimate. -/
theorem residual_dissipation_le [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (L : X →L[ℝ] X) {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) (N : ℕ)
    {d : ℝ} (hd : d ∈ Set.Icc dMinus dPlus)
    (x_s : A₀.domain) (hxs : (x_s : X) ∈ residualSubspace b N) :
    ⟪-d • A₀ x_s - residualProj b N (L (x_s : X)), (x_s : X)⟫_ℝ ≤
      -residualMargin b lam L dMinus N * ‖(x_s : X)‖ ^ 2 := by
  have hcoer := residual_spectral_coercivity hA₀ hmono hb N x_s hxs
  have hlam : 0 ≤ lam N := (eigval_pos_of_isPrincipalOperator hA₀ hb N).le
  have hdnonneg : 0 ≤ d := hdMinus.le.trans hd.1
  have hAterm : dMinus * lam N * ‖(x_s : X)‖ ^ 2 ≤ d * ⟪A₀ x_s, (x_s : X)⟫_ℝ := by
    calc dMinus * lam N * ‖(x_s : X)‖ ^ 2
        = dMinus * (lam N * ‖(x_s : X)‖ ^ 2) := mul_assoc _ _ _
      _ ≤ d * (lam N * ‖(x_s : X)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hd.1 (mul_nonneg hlam (sq_nonneg _))
      _ ≤ d * ⟪A₀ x_s, (x_s : X)⟫_ℝ := mul_le_mul_of_nonneg_left hcoer hdnonneg
  have hLterm := inner_neg_residual_le b L N ⟨(x_s : X), hxs⟩
  have hid : ⟪-d • A₀ x_s - residualProj b N (L (x_s : X)), (x_s : X)⟫_ℝ =
      -(d * ⟪A₀ x_s, (x_s : X)⟫_ℝ) +
        ⟪-(residualProj b N (L (x_s : X))), (x_s : X)⟫_ℝ := by
    rw [sub_eq_add_neg, inner_add_left, neg_smul, inner_neg_left, inner_smul_left,
      starRingEnd_apply, star_trivial]
  rw [hid, residualMargin_def]
  linarith

/-- Eventual positivity of the residual dissipation margin. -/
theorem exists_pos_residualMargin (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ}
    (htend : Tendsto lam atTop atTop) (L : X →L[ℝ] X) {dMinus : ℝ} (hdMinus : 0 < dMinus) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < residualMargin b lam L dMinus N := by
  have htend' : Tendsto (fun N ↦ dMinus * lam N) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hdMinus htend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend'.eventually_ge_atTop (‖L‖ + 1))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hL := residualAntidissip_le_opNorm b L N
  have hlam := hN₀ N hN
  rw [residualMargin_def]
  linarith

/-- **Lemma (Residual Dissipation Margin)**:
uniform dissipation across `d ∈ [d_-, d_+]` on `D(A₀) ∩ X_s`, together with eventual strict
positivity of the margin `μ_s(N) = d_- λ_{N+1} - ℓ_s` as `N → ∞`. -/
theorem uniform_high_frequency_dissipation [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ}
    (hmono : Monotone lam) (htend : Tendsto lam atTop atTop)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (L : X →L[ℝ] X) {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) :
    (∀ (N : ℕ) (d : ℝ), d ∈ Set.Icc dMinus dPlus → ∀ x_s : A₀.domain,
        (x_s : X) ∈ residualSubspace b N →
          ⟪-d • A₀ x_s - residualProj b N (L (x_s : X)), (x_s : X)⟫_ℝ ≤
            -residualMargin b lam L dMinus N * ‖(x_s : X)‖ ^ 2) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < residualMargin b lam L dMinus N :=
  ⟨fun N _ hd x_s hxs ↦ residual_dissipation_le hA₀ hmono hb L hdMinus N hd x_s hxs,
    exists_pos_residualMargin b htend L hdMinus⟩

end ResidualAnalysis

/-! ### Weighted spillover estimates -/

section SpilloverAnalysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem weightedGammaCS_nonneg {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    0 ≤ weightedGammaCS L hP := by
  rw [weightedGammaCS_def]
  exact norm_nonneg _

theorem weightedGammaSC_nonneg {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    0 ≤ weightedGammaSC L hP := by
  rw [weightedGammaSC_def]
  exact norm_nonneg _

/-- Computable norm bound for `γ_{cs}`. -/
theorem weightedGammaCS_le {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    weightedGammaCS L hP ≤
      ‖criticalWeightSqrt hP‖ * ‖(criticalProj b N).comp (L.comp (residualProj b N))‖ := by
  have hGcs : ‖blockGcs b L N‖ ≤ ‖(criticalProj b N).comp (L.comp (residualProj b N))‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm : ‖blockGcs b L N x‖ =
        ‖((criticalProj b N).comp (L.comp (residualProj b N))) (x : X)‖ := by
      change ‖(blockGcs b L N x : X)‖ = _
      rw [coe_blockGcs_apply, norm_neg]
      simp only [ContinuousLinearMap.comp_apply, residualProj_apply_eq_self b N x]
    rw [hnorm]
    exact ((criticalProj b N).comp (L.comp (residualProj b N))).le_opNorm (x : X)
  calc weightedGammaCS L hP
      = ‖(criticalWeightSqrt hP).comp (blockGcs b L N)‖ := weightedGammaCS_def L hP
    _ ≤ ‖criticalWeightSqrt hP‖ * ‖blockGcs b L N‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖criticalWeightSqrt hP‖ * ‖(criticalProj b N).comp (L.comp (residualProj b N))‖ :=
        mul_le_mul_of_nonneg_left hGcs (norm_nonneg _)

/-- Computable norm bound for `γ_{sc}`. -/
theorem weightedGammaSC_le {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    weightedGammaSC L hP ≤
      ‖(residualProj b N).comp (L.comp (criticalProj b N))‖ * ‖criticalWeightInvSqrt hP‖ := by
  have hGsc : ‖blockGsc b L N‖ ≤ ‖(residualProj b N).comp (L.comp (criticalProj b N))‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm : ‖blockGsc b L N x‖ =
        ‖((residualProj b N).comp (L.comp (criticalProj b N))) (x : X)‖ := by
      change ‖(blockGsc b L N x : X)‖ = _
      rw [coe_blockGsc_apply, norm_neg]
      simp only [ContinuousLinearMap.comp_apply, criticalProj_apply_eq_self b N x]
    rw [hnorm]
    exact ((residualProj b N).comp (L.comp (criticalProj b N))).le_opNorm (x : X)
  calc weightedGammaSC L hP
      = ‖(blockGsc b L N).comp (criticalWeightInvSqrt hP)‖ := weightedGammaSC_def L hP
    _ ≤ ‖blockGsc b L N‖ * ‖criticalWeightInvSqrt hP‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(residualProj b N).comp (L.comp (criticalProj b N))‖ * ‖criticalWeightInvSqrt hP‖ :=
        mul_le_mul_of_nonneg_right hGsc (norm_nonneg _)

/-- Weighted critical-from-residual spillover estimate. -/
theorem abs_inner_criticalWeight_blockGcs_le {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    (x_c : criticalSubspace b N) (x_s : residualSubspace b N) :
    |⟪P (blockGcs b L N x_s), x_c⟫_ℝ| ≤
      weightedGammaCS L hP * ‖criticalWeightSqrt hP x_c‖ * ‖(x_s : X)‖ := by
  let S := criticalWeightSqrt hP
  have hsq : P (blockGcs b L N x_s) = S (S (blockGcs b L N x_s)) := by
    rw [← criticalWeightSqrt_sq hP, ContinuousLinearMap.comp_apply]
  have hadj : ⟪S (S (blockGcs b L N x_s)), x_c⟫_ℝ = ⟪S (blockGcs b L N x_s), S x_c⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right S,
      (criticalWeightSqrt_isSelfAdjoint hP).adjoint_eq]
  have hnorm : ‖(S.comp (blockGcs b L N)) x_s‖ ≤ weightedGammaCS L hP * ‖x_s‖ := by
    rw [weightedGammaCS_def]
    exact (S.comp (blockGcs b L N)).le_opNorm x_s
  rw [hsq, hadj]
  calc |⟪S (blockGcs b L N x_s), S x_c⟫_ℝ|
      ≤ ‖(S.comp (blockGcs b L N)) x_s‖ * ‖S x_c‖ := abs_real_inner_le_norm _ _
    _ ≤ (weightedGammaCS L hP * ‖x_s‖) * ‖S x_c‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = weightedGammaCS L hP * ‖S x_c‖ * ‖(x_s : X)‖ := by
        change weightedGammaCS L hP * ‖(x_s : X)‖ * ‖S x_c‖ = _
        ring

/-- Weighted residual-from-critical spillover estimate. -/
theorem abs_inner_blockGsc_le {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    (x_c : criticalSubspace b N) (x_s : residualSubspace b N) :
    |⟪blockGsc b L N x_c, x_s⟫_ℝ| ≤
      weightedGammaSC L hP * ‖criticalWeightSqrt hP x_c‖ * ‖(x_s : X)‖ := by
  have hx : blockGsc b L N x_c =
      ((blockGsc b L N).comp (criticalWeightInvSqrt hP)) (criticalWeightSqrt hP x_c) := by
    rw [ContinuousLinearMap.comp_apply, criticalWeightInvSqrt_apply_sqrt hP]
  have hnorm : ‖((blockGsc b L N).comp (criticalWeightInvSqrt hP)) (criticalWeightSqrt hP x_c)‖ ≤
      weightedGammaSC L hP * ‖criticalWeightSqrt hP x_c‖ := by
    rw [weightedGammaSC_def]
    exact ((blockGsc b L N).comp (criticalWeightInvSqrt hP)).le_opNorm _
  rw [hx]
  calc |⟪((blockGsc b L N).comp (criticalWeightInvSqrt hP)) (criticalWeightSqrt hP x_c),
        x_s⟫_ℝ|
      ≤ ‖((blockGsc b L N).comp (criticalWeightInvSqrt hP)) (criticalWeightSqrt hP x_c)‖ *
          ‖x_s‖ := abs_real_inner_le_norm _ _
    _ ≤ (weightedGammaSC L hP * ‖criticalWeightSqrt hP x_c‖) * ‖x_s‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = weightedGammaSC L hP * ‖criticalWeightSqrt hP x_c‖ * ‖(x_s : X)‖ := rfl

/-- **Lemma (Weighted Spillover Estimates)**:
simultaneous weighted bounds on `⟪P G_{cs} x_s, x_c⟫` and `⟪G_{sc} x_c, x_s⟫` for `x_c ∈ X_c`
and `x_s ∈ X_s`. -/
theorem weighted_spillover_estimates {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    (x_c : criticalSubspace b N) (x_s : residualSubspace b N) :
    |⟪P (blockGcs b L N x_s), x_c⟫_ℝ| ≤
        weightedGammaCS L hP * ‖criticalWeightSqrt hP x_c‖ * ‖(x_s : X)‖ ∧
      |⟪blockGsc b L N x_c, x_s⟫_ℝ| ≤
        weightedGammaSC L hP * ‖criticalWeightSqrt hP x_c‖ * ‖(x_s : X)‖ :=
  ⟨abs_inner_criticalWeight_blockGcs_le L hP x_c x_s, abs_inner_blockGsc_le L hP x_c x_s⟩

end SpilloverAnalysis

/-! ### Critical LMI and common quadratic certificate -/

section CriticalCertificate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem IsCriticalWeight.isSelfAdjoint {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    IsSelfAdjoint P :=
  ((isCriticalWeight_def b N P).mp hP).1

theorem SatisfiesCriticalLMI.isCriticalWeight {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (h : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc) :
    IsCriticalWeight b N P :=
  ((satisfiesCriticalLMI_def b lam L dMinus dPlus N P μc).mp h).1

theorem SatisfiesCriticalLMI.mu_pos {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (h : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc) :
    0 < μc :=
  ((satisfiesCriticalLMI_def b lam L dMinus dPlus N P μc).mp h).2.1

theorem SatisfiesCriticalLMI.lmi_le {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (h : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    {d : ℝ} (hd : d ∈ Set.Icc dMinus dPlus) :
    P.comp (blockGcc b lam L N d) + (blockGcc b lam L N d).adjoint.comp P ≤ -((2 * μc) • P) :=
  ((satisfiesCriticalLMI_def b lam L dMinus dPlus N P μc).mp h).2.2 d hd

/-- Equivalence of `SatisfiesCriticalLMI` with the quadratic-form inequality
`2 ⟪P G_{cc}(d) x_c, x_c⟫ ≤ -2 μ_c ⟪P x_c, x_c⟫`. -/
theorem satisfiesCriticalLMI_iff_inner (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X)
    (dMinus dPlus : ℝ) (N : ℕ) (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) (μc : ℝ) :
    SatisfiesCriticalLMI b lam L dMinus dPlus N P μc ↔
      IsCriticalWeight b N P ∧ 0 < μc ∧
        ∀ d ∈ Set.Icc dMinus dPlus, ∀ x_c : criticalSubspace b N,
          2 * ⟪P (blockGcc b lam L N d x_c), x_c⟫_ℝ ≤ -2 * μc * ⟪P x_c, x_c⟫_ℝ := by
  rw [satisfiesCriticalLMI_def]
  constructor
  · rintro ⟨hP, hμc, hlmi⟩
    refine ⟨hP, hμc, fun d hd x_c ↦ ?_⟩
    have hpos := (ContinuousLinearMap.le_def.mp (hlmi d hd)).inner_nonneg_left x_c
    have hadj : ⟪(blockGcc b lam L N d).adjoint (P x_c), x_c⟫_ℝ =
        ⟪P (blockGcc b lam L N d x_c), x_c⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
        ← ContinuousLinearMap.adjoint_inner_right P, hP.isSelfAdjoint.adjoint_eq]
    simp only [sub_apply, neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_neg_left, inner_smul_left, inner_add_left,
      starRingEnd_apply, star_trivial, hadj] at hpos
    linarith
  · rintro ⟨hP, hμc, hquad⟩
    refine ⟨hP, hμc, fun d hd ↦ ?_⟩
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x_c ↦ ?_⟩
    · change ⟪(-((2 * μc) • P) -
          (P.comp (blockGcc b lam L N d) + (blockGcc b lam L N d).adjoint.comp P)) x, y⟫_ℝ =
        ⟪x, (-((2 * μc) • P) -
          (P.comp (blockGcc b lam L N d) + (blockGcc b lam L N d).adjoint.comp P)) y⟫_ℝ
      have hPsym : (P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N).IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint
      have hPxy (u v : criticalSubspace b N) : ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ := hPsym u v
      simp only [sub_apply, neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, inner_smul_left,
        inner_smul_right, inner_add_left, inner_add_right, starRingEnd_apply, star_trivial]
      rw [hPxy x y, hPxy (blockGcc b lam L N d x) y,
        ContinuousLinearMap.adjoint_inner_left, hPxy x (blockGcc b lam L N d y),
        ContinuousLinearMap.adjoint_inner_right]
      ring
    · have hadj : ⟪(blockGcc b lam L N d).adjoint (P x_c), x_c⟫_ℝ =
          ⟪P (blockGcc b lam L N d x_c), x_c⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
          ← ContinuousLinearMap.adjoint_inner_right P, hP.isSelfAdjoint.adjoint_eq]
      simp only [sub_apply, neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        inner_sub_left, inner_neg_left, inner_smul_left, inner_add_left,
        starRingEnd_apply, star_trivial, hadj]
      linarith [hquad d hd x_c]

/-- Quadratic-form form of the critical LMI. -/
theorem SatisfiesCriticalLMI.two_mul_inner_le {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (h : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    {d : ℝ} (hd : d ∈ Set.Icc dMinus dPlus) (x_c : criticalSubspace b N) :
    2 * ⟪P (blockGcc b lam L N d x_c), x_c⟫_ℝ ≤ -2 * μc * ⟪P x_c, x_c⟫_ℝ :=
  ((satisfiesCriticalLMI_iff_inner b lam L dMinus dPlus N P μc).mp h).2.2 d hd x_c

/-- Coercivity and boundedness constants `0 < c₁ ≤ c₂` for a critical Lyapunov weight `P`. -/
theorem IsCriticalWeight.exists_norm_sq_bounds {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x_c : criticalSubspace b N,
        c₁ * ‖x_c‖ ^ 2 ≤ ⟪P x_c, x_c⟫_ℝ ∧ ⟪P x_c, x_c⟫_ℝ ≤ c₂ * ‖x_c‖ ^ 2 := by
  obtain ⟨c₁, hc₁, hlow⟩ := hP.isPositive.exists_pos_mul_norm_sq_le_re_inner hP.ker_eq_bot
  refine ⟨c₁, max c₁ ‖P‖, hc₁, le_max_left c₁ ‖P‖, fun x_c ↦ ⟨?_, ?_⟩⟩
  · change c₁ * ‖x_c‖ ^ 2 ≤ RCLike.re ⟪(P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N) x_c,
      x_c⟫_ℝ
    exact hlow x_c
  · calc ⟪P x_c, x_c⟫_ℝ
        ≤ |⟪P x_c, x_c⟫_ℝ| := le_abs_self _
      _ ≤ ‖P x_c‖ * ‖x_c‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖P‖ * ‖x_c‖) * ‖x_c‖ :=
          mul_le_mul_of_nonneg_right (P.le_opNorm x_c) (norm_nonneg _)
      _ = ‖P‖ * ‖x_c‖ ^ 2 := by ring
      _ ≤ max c₁ ‖P‖ * ‖x_c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right c₁ ‖P‖) (sq_nonneg _)

/-- Exponential decay of the quadratic critical Lyapunov functional `⟪P z_c, z_c⟫` along any
strong `W^{1,1}` critical trajectory. -/
theorem critical_quadratic_lyapunov_decay {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    {s T : ℝ} {d : ℝ → ℝ} {z_c z_c' : ℝ → criticalSubspace b N}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hd : IsAdmissibleTrajectory dMinus dPlus d)
    (hcont : ContinuousOn z_c (Set.Icc s T))
    (hint' : IntegrableOn z_c' (Set.Ioo s T) volume)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z_c z_c' 1)
    (heq : ∀ᵐ t ∂(volume.restrict (Set.Ioo s T)), z_c' t = blockGcc b lam L N (d t) (z_c t))
    {t : ℝ} (ht : t ∈ Set.Icc s T) :
    ⟪P (z_c t), z_c t⟫_ℝ ≤ Real.exp (-2 * μc * (t - s)) * ⟪P (z_c s), z_c s⟫_ℝ := by
  let Vc : criticalSubspace b N → ℝ := fun w ↦ ⟪P w, w⟫_ℝ
  have hVc_cd : ContDiff ℝ 1 Vc := ContDiff.inner ℝ P.contDiff contDiff_id
  have hz_ac : AbsolutelyContinuousOnInterval z_c s T :=
    hweak.absolutelyContinuousOnInterval hint' hcont Filter.EventuallyEq.rfl hsT
  have hVc_ac : AbsolutelyContinuousOnInterval (fun u ↦ Vc (z_c u)) s t :=
    (hz_ac.comp_of_contDiffAt fun _ _ ↦ hVc_cd.contDiffAt).mono
      (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hsT ▸ ht))
  let expFn : ℝ → ℝ := fun u ↦ Real.exp (2 * μc * (u - s))
  have hexp_cd : ContDiffOn ℝ 1 expFn (Set.uIcc s t) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  have hφ_ac : AbsolutelyContinuousOnInterval (fun u ↦ expFn u * Vc (z_c u)) s t :=
    hexp_cd.absolutelyContinuousOnInterval.mul hVc_ac
  have hz_deriv := hweak.ae_hasDerivAt (hcont.mono Set.Ioo_subset_Icc_self)
    Filter.EventuallyEq.rfl hsT
  have heq_ae : ∀ᵐ u ∂volume, u ∈ Set.Ioo s T → z_c' u = blockGcc b lam L N (d u) (z_c u) :=
    (ae_restrict_iff' measurableSet_Ioo).mp heq
  let φ' : ℝ → ℝ := fun u ↦
    expFn u * (2 * μc * Vc (z_c u) + 2 * ⟪P (z_c' u), z_c u⟫_ℝ)
  have hφ_deriv : ∀ᵐ u, u ∈ Set.uIoc s t →
      HasDerivAt (fun r ↦ expFn r * Vc (z_c r)) (φ' u) u := by
    filter_upwards [hz_deriv] with u hu hmem
    have hmemT : u ∈ Set.uIoc s T := by
      rw [Set.uIoc_of_le ht.1] at hmem
      rw [Set.uIoc_of_le hsT]
      exact ⟨hmem.1, hmem.2.trans ht.2⟩
    have hzu : HasDerivAt z_c (z_c' u) u := hu hmemT
    have hPzu : HasDerivAt (fun r ↦ P (z_c r)) (P (z_c' u)) u :=
      P.hasFDerivAt.comp_hasDerivAt u hzu
    have hVc_u : HasDerivAt (fun r ↦ Vc (z_c r)) (2 * ⟪P (z_c' u), z_c u⟫_ℝ) u := by
      have h1 := HasDerivAt.inner ℝ hPzu hzu
      have hsym : ⟪P (z_c u), z_c' u⟫_ℝ = ⟪P (z_c' u), z_c u⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right P,
          hLMI.isCriticalWeight.isSelfAdjoint.adjoint_eq, real_inner_comm]
      simpa only [Vc, hsym, two_mul] using h1
    have hexp_u : HasDerivAt expFn (2 * μc * expFn u) u := by
      have hlin : HasDerivAt (fun r ↦ 2 * μc * (r - s)) (2 * μc) u := by
        simpa using ((hasDerivAt_id u).sub_const s).const_mul (2 * μc)
      simpa [expFn, mul_comm] using hlin.exp
    refine (hexp_u.mul hVc_u).congr_deriv ?_
    dsimp only [φ', Vc]
    ring
  have hφ'_nonpos : ∀ᵐ u, u ∈ Set.Ioc s t → φ' u ≤ 0 := by
    filter_upwards [heq_ae, volume.ae_ne T] with u hu_eq huT hmem
    have huIoo : u ∈ Set.Ioo s T := ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans ht.2) huT⟩
    have hdu : d u ∈ Set.Icc dMinus dPlus := hd.mem_Icc (hs.trans hmem.1.le)
    have hlmi := hLMI.two_mul_inner_le hdu (z_c u)
    dsimp only [φ', Vc] at hlmi ⊢
    rw [hu_eq huIoo]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint_eq := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_deriv
  have hint_nonpos : ∫ u in s..t, φ' u ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact MeasureTheory.setIntegral_nonpos_ae measurableSet_Ioc hφ'_nonpos
  have hφ_le : expFn t * Vc (z_c t) ≤ Vc (z_c s) := by
    have hsub : expFn t * Vc (z_c t) - expFn s * Vc (z_c s) ≤ 0 := hint_eq ▸ hint_nonpos
    have hsexp : expFn s = 1 := by simp [expFn]
    rw [hsexp, one_mul] at hsub
    linarith
  have hm := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-2 * μc * (t - s))).le
  have hexp_cancel : Real.exp (-2 * μc * (t - s)) * expFn t = 1 := by
    dsimp only [expFn]
    rw [← Real.exp_add]
    have hex : -2 * μc * (t - s) + 2 * μc * (t - s) = 0 := by ring
    rw [hex, Real.exp_zero]
  simpa only [← mul_assoc, hexp_cancel, one_mul] using hm

/-- Explicit critical exponential norm estimate for given coercivity/boundedness constants. -/
theorem critical_quadratic_certificate_of_bounds {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc c₁ c₂ : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂)
    (hbounds : ∀ x_c : criticalSubspace b N,
      c₁ * ‖x_c‖ ^ 2 ≤ ⟪P x_c, x_c⟫_ℝ ∧ ⟪P x_c, x_c⟫_ℝ ≤ c₂ * ‖x_c‖ ^ 2)
    {s T : ℝ} {d : ℝ → ℝ} {z_c z_c' : ℝ → criticalSubspace b N}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hd : IsAdmissibleTrajectory dMinus dPlus d)
    (hcont : ContinuousOn z_c (Set.Icc s T))
    (hint' : IntegrableOn z_c' (Set.Ioo s T) volume)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z_c z_c' 1)
    (heq : ∀ᵐ t ∂(volume.restrict (Set.Ioo s T)), z_c' t = blockGcc b lam L N (d t) (z_c t))
    {t : ℝ} (ht : t ∈ Set.Icc s T) :
    ‖z_c t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-μc * (t - s)) * ‖z_c s‖ := by
  have hdec := critical_quadratic_lyapunov_decay hLMI hs hsT hd hcont hint' hweak heq ht
  have hsq : ‖z_c t‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * Real.exp (-μc * (t - s)) * ‖z_c s‖) ^ 2 := by
    have h1 : c₁ * ‖z_c t‖ ^ 2 ≤ Real.exp (-2 * μc * (t - s)) * (c₂ * ‖z_c s‖ ^ 2) :=
      (hbounds (z_c t)).1.trans (hdec.trans
        (mul_le_mul_of_nonneg_left (hbounds (z_c s)).2 (Real.exp_pos _).le))
    have h2 : ‖z_c t‖ ^ 2 ≤ (c₂ / c₁) * Real.exp (-2 * μc * (t - s)) * ‖z_c s‖ ^ 2 := by
      calc ‖z_c t‖ ^ 2
          ≤ Real.exp (-2 * μc * (t - s)) * (c₂ * ‖z_c s‖ ^ 2) / c₁ := by
            rw [mul_comm] at h1; exact (le_div_iff₀ hc₁).mpr h1
        _ = (c₂ / c₁) * Real.exp (-2 * μc * (t - s)) * ‖z_c s‖ ^ 2 := by ring
    have hrhs : (Real.sqrt (c₂ / c₁) * Real.exp (-μc * (t - s)) * ‖z_c s‖) ^ 2 =
        (c₂ / c₁) * Real.exp (-2 * μc * (t - s)) * ‖z_c s‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (hc₁.le.trans hle) hc₁.le),
        ← Real.exp_nat_mul]
      ring_nf
    exact hrhs ▸ h2
  have hnonneg : 0 ≤ Real.sqrt (c₂ / c₁) * Real.exp (-μc * (t - s)) * ‖z_c s‖ := by positivity
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hsq

/-- **Proposition (Common Quadratic Certificate)**:
under `SatisfiesCriticalLMI`, there exist `0 < c₁ ≤ c₂` depending only on `P` such that every
strong `W^{1,1}` critical trajectory satisfies `‖z_c(t)‖ ≤ √(c₂ / c₁) e^{-μ_c(t-s)} ‖z_c(s)‖`
uniformly across all admissible parameter trajectories `d`. -/
theorem critical_quadratic_certificate {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ x_c : criticalSubspace b N,
        c₁ * ‖x_c‖ ^ 2 ≤ ⟪P x_c, x_c⟫_ℝ ∧ ⟪P x_c, x_c⟫_ℝ ≤ c₂ * ‖x_c‖ ^ 2) ∧
      ∀ {s T : ℝ} {d : ℝ → ℝ} {z_c z_c' : ℝ → criticalSubspace b N},
        0 ≤ s → s ≤ T → IsAdmissibleTrajectory dMinus dPlus d →
        ContinuousOn z_c (Set.Icc s T) → IntegrableOn z_c' (Set.Ioo s T) volume →
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z_c z_c' 1 →
        (∀ᵐ t ∂(volume.restrict (Set.Ioo s T)), z_c' t = blockGcc b lam L N (d t) (z_c t)) →
        ∀ t ∈ Set.Icc s T,
          ‖z_c t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-μc * (t - s)) * ‖z_c s‖ ∧
            ⟪P (z_c t), z_c t⟫_ℝ ≤ Real.exp (-2 * μc * (t - s)) * ⟪P (z_c s), z_c s⟫_ℝ := by
  obtain ⟨c₁, c₂, hc₁, hle, hbounds⟩ := hLMI.isCriticalWeight.exists_norm_sq_bounds
  refine ⟨c₁, c₂, hc₁, hle, hbounds, fun hs hsT hd hcont hint' hweak heq t ht ↦
    ⟨critical_quadratic_certificate_of_bounds hLMI hc₁ hle hbounds hs hsT hd hcont hint' hweak heq
        ht,
      critical_quadratic_lyapunov_decay hLMI hs hsT hd hcont hint' hweak heq ht⟩⟩

end CriticalCertificate

/-! ### Coupled Lyapunov stability certificate -/

section UniformCertificate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The block-diagonal coupled Lyapunov functional
`V(z) = ⟪P (P_N z), P_N z⟫ + η ‖Q_N z‖²`. -/
def coupledLyapunov {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) (η : ℝ) (z : X) : ℝ :=
  ⟪P ((criticalSubspace b N).orthogonalProjectionOnto z),
    (criticalSubspace b N).orthogonalProjectionOnto z⟫_ℝ + η * ‖residualProj b N z‖ ^ 2

theorem coupledLyapunov_def {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) (η : ℝ) :
    coupledLyapunov P η = fun z ↦
      ⟪P ((criticalSubspace b N).orthogonalProjectionOnto z),
        (criticalSubspace b N).orthogonalProjectionOnto z⟫_ℝ + η * ‖residualProj b N z‖ ^ 2 := by
  rfl

@[simp]
theorem coupledLyapunov_apply {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) (η : ℝ) (z : X) :
    coupledLyapunov P η z =
      ⟪P ((criticalSubspace b N).orthogonalProjectionOnto z),
        (criticalSubspace b N).orthogonalProjectionOnto z⟫_ℝ + η * ‖residualProj b N z‖ ^ 2 := by
  rfl

theorem coupledLyapunov_nonneg {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    {η : ℝ} (hη : 0 ≤ η) (z : X) :
    0 ≤ coupledLyapunov P η z :=
  add_nonneg (hP.isPositive.inner_nonneg_left _) (mul_nonneg hη (sq_nonneg _))

theorem coupledLyapunov_bounds {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {c₁ c₂ η : ℝ}
    (hbounds : ∀ x_c : criticalSubspace b N,
      c₁ * ‖x_c‖ ^ 2 ≤ ⟪P x_c, x_c⟫_ℝ ∧ ⟪P x_c, x_c⟫_ℝ ≤ c₂ * ‖x_c‖ ^ 2)
    (z : X) :
    min c₁ η * ‖z‖ ^ 2 ≤ coupledLyapunov P η z ∧ coupledLyapunov P η z ≤ max c₂ η * ‖z‖ ^ 2 := by
  let zc := (criticalSubspace b N).orthogonalProjectionOnto z
  have hzc_norm : ‖zc‖ = ‖criticalProj b N z‖ := by
    change ‖(zc : X)‖ = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply, criticalProj_def]
  have hdecomp : ‖z‖ ^ 2 = ‖zc‖ ^ 2 + ‖residualProj b N z‖ ^ 2 := by
    rw [hzc_norm, norm_sq_eq_critical_add_residual]
  have hPc := hbounds zc
  constructor
  · rw [hdecomp, mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left c₁ η) (sq_nonneg _)).trans hPc.1)
      (mul_le_mul_of_nonneg_right (min_le_right c₁ η) (sq_nonneg _))
  · rw [hdecomp, mul_add]
    exact add_le_add
      (hPc.2.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ η) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right (le_max_right c₂ η) (sq_nonneg _))

private lemma contDiff_coupledLyapunov {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) (η : ℝ) :
    ContDiff ℝ 1 (coupledLyapunov P η) := by
  have h1 : ContDiff ℝ 1 (fun z : X ↦
      ⟪P ((criticalSubspace b N).orthogonalProjectionOnto z),
        (criticalSubspace b N).orthogonalProjectionOnto z⟫_ℝ) :=
    ContDiff.inner ℝ (P.comp (criticalSubspace b N).orthogonalProjectionOnto).contDiff
      (criticalSubspace b N).orthogonalProjectionOnto.contDiff
  have h2 : ContDiff ℝ 1 (fun z : X ↦ η * ‖residualProj b N z‖ ^ 2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_const.mul
      (ContDiff.inner ℝ (residualProj b N).contDiff (residualProj b N).contDiff)
  exact h1.add h2

private lemma residualProj_mem_domain [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (N : ℕ) (x : A₀.domain) :
    residualProj b N (x : X) ∈ A₀.domain := by
  let x_c := (criticalSubspace b N).orthogonalProjectionOnto (x : X)
  obtain ⟨hxc, _⟩ := criticalPrincipalOp_eq_apply hb N x_c
  have hsub : residualProj b N (x : X) = (x : X) - (x_c : X) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← criticalProj_def]
    exact eq_sub_of_add_eq' (criticalProj_add_residualProj b N (x : X))
  rw [hsub]
  exact A₀.domain.sub_mem x.property hxc

private lemma apply_residualProj_mem_residualSubspace [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (N : ℕ) (x : A₀.domain) :
    A₀ ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩ ∈ residualSubspace b N := by
  rw [residualSubspace_def, Submodule.mem_orthogonal]
  intro w hw
  rw [criticalSubspace_def] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
    (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hw
  rintro _ ⟨i, rfl⟩
  obtain ⟨hi, hbi⟩ := hb i
  have hsym := hA₀.isSelfAdjoint.isFormalAdjoint ⟨b i, hi⟩
    ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩
  change ⟪((⟨b i, hi⟩ : A₀.domain) : X), A₀ ⟨residualProj b N (x : X), _⟩⟫_ℝ = _
  have horth : ⟪b i, residualProj b N (x : X)⟫_ℝ = 0 := by
    have hmem := residualProj_apply_mem b N (x : X)
    rw [residualSubspace_def, Submodule.mem_orthogonal] at hmem
    exact hmem _ (basis_mem_criticalSubspace b i.isLt)
  rw [← hsym, hbi, inner_smul_left, horth, mul_zero]

private lemma apply_principalOp_eq_critical_add_residual [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (N : ℕ) (x : A₀.domain) :
    A₀ x = (criticalPrincipalOp b lam N ((criticalSubspace b N).orthogonalProjectionOnto (x : X)) :
      X) + A₀ ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩ := by
  let x_c := (criticalSubspace b N).orthogonalProjectionOnto (x : X)
  obtain ⟨hxc, hAxc⟩ := criticalPrincipalOp_eq_apply hb N x_c
  have hxs := residualProj_mem_domain hb N x
  have hsplit : x = ⟨(x_c : X), hxc⟩ + ⟨residualProj b N (x : X), hxs⟩ := by
    ext1
    change (x : X) = (x_c : X) + residualProj b N (x : X)
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← criticalProj_def]
    exact (criticalProj_add_residualProj b N (x : X)).symm
  conv_lhs => rw [hsplit]
  change A₀.toFun (⟨(x_c : X), hxc⟩ + ⟨residualProj b N (x : X), hxs⟩) = _
  rw [map_add]
  change A₀ ⟨(x_c : X), hxc⟩ + A₀ ⟨residualProj b N (x : X), hxs⟩ = _
  rw [hAxc]

private lemma criticalProj_apply_principalOp [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (N : ℕ) (x : A₀.domain) :
    (criticalSubspace b N).orthogonalProjectionOnto (A₀ x) =
      criticalPrincipalOp b lam N ((criticalSubspace b N).orthogonalProjectionOnto (x : X)) := by
  let x_c := (criticalSubspace b N).orthogonalProjectionOnto (x : X)
  have hAx := apply_principalOp_eq_critical_add_residual hb N x
  ext1
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hAx, map_add]
  have hc1 : (criticalSubspace b N).starProjection (criticalPrincipalOp b lam N x_c : X) =
      (criticalPrincipalOp b lam N x_c : X) :=
    Submodule.starProjection_eq_self_iff.mpr (criticalPrincipalOp b lam N x_c).property
  have hc2 : (criticalSubspace b N).starProjection
      (A₀ ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩) = 0 := by
    have hmem := apply_residualProj_mem_residualSubspace hA₀ hb N x
    rw [residualSubspace_def] at hmem
    rw [← Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hmem, Submodule.coe_zero]
  rw [hc1, hc2, add_zero]

private lemma residualProj_apply_principalOp [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    (N : ℕ) (x : A₀.domain) :
    residualProj b N (A₀ x) = A₀ ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩ := by
  let x_c := (criticalSubspace b N).orthogonalProjectionOnto (x : X)
  have hAx := apply_principalOp_eq_critical_add_residual hb N x
  have hr1 : residualProj b N (criticalPrincipalOp b lam N x_c : X) = 0 := by
    rw [residualProj_def, ← Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr, Submodule.coe_zero]
    rw [residualSubspace_def, Submodule.orthogonal_orthogonal]
    exact (criticalPrincipalOp b lam N x_c).property
  have hr2 : residualProj b N (A₀ ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩) =
      A₀ ⟨residualProj b N (x : X), residualProj_mem_domain hb N x⟩ :=
    residualProj_apply_of_mem b N (apply_residualProj_mem_residualSubspace hA₀ hb N x)
  rw [hAx, map_add, hr1, zero_add]
  exact hr2

private lemma exists_smallGain_rate {μc μs γcs γsc η : ℝ}
    (hμc : 0 < μc) (hμs : 0 < μs) (hη : 0 < η)
    (hsg : (γcs + η * γsc) ^ 2 < 4 * η * μc * μs) :
    ∃ ω > 0, ∀ u v : ℝ,
      -2 * μc * u ^ 2 - 2 * η * μs * v ^ 2 + 2 * (γcs + η * γsc) * u * v ≤
        -2 * ω * (u ^ 2 + η * v ^ 2) := by
  let Δ : ℝ := 4 * η * μc * μs - (γcs + η * γsc) ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr hsg
  let ω : ℝ := min (μc / 2) (min (μs / 2) (Δ / (8 * η * (μc + μs))))
  have hdenom : 0 < 8 * η * (μc + μs) := by positivity
  have hω_pos : 0 < ω := lt_min (half_pos hμc) (lt_min (half_pos hμs) (div_pos hΔ hdenom))
  have hωc : ω ≤ μc / 2 := min_le_left _ _
  have hωs : ω ≤ μs / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hωΔ : ω ≤ Δ / (8 * η * (μc + μs)) := (min_le_right _ _).trans (min_le_right _ _)
  have hμc' : 0 < μc - ω := by linarith
  have h4η_pos : 4 * η * (μc + μs) * ω ≤ Δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hωΔ (by positivity : 0 ≤ 8 * η * (μc + μs))
    rw [mul_div_cancel₀ _ hdenom.ne'] at hmul
    linarith
  have hdet : (γcs + η * γsc) ^ 2 ≤ 4 * η * (μc - ω) * (μs - ω) := by
    have hcalc : 4 * η * (μc - ω) * (μs - ω) - (γcs + η * γsc) ^ 2 =
        Δ - 4 * η * (μc + μs) * ω + 4 * η * ω ^ 2 := by dsimp only [Δ]; ring
    nlinarith [sq_nonneg ω]
  refine ⟨ω, hω_pos, fun u v ↦ ?_⟩
  have hquad : 0 ≤ 4 * (μc - ω) *
      ((μc - ω) * u ^ 2 - (γcs + η * γsc) * u * v + η * (μs - ω) * v ^ 2) := by
    have hid : 4 * (μc - ω) *
        ((μc - ω) * u ^ 2 - (γcs + η * γsc) * u * v + η * (μs - ω) * v ^ 2) =
        (2 * (μc - ω) * u - (γcs + η * γsc) * v) ^ 2 +
          (4 * η * (μc - ω) * (μs - ω) - (γcs + η * γsc) ^ 2) * v ^ 2 := by ring
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
  have hquad' : 0 ≤ (μc - ω) * u ^ 2 - (γcs + η * γsc) * u * v + η * (μs - ω) * v ^ 2 :=
    nonneg_of_mul_nonneg_right hquad (by linarith)
  linarith

private lemma coupledLyapunov_deriv_bound [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc η ω : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    (hη : 0 < η)
    (hquad : ∀ u v : ℝ,
      -2 * μc * u ^ 2 - 2 * η * residualMargin b lam L dMinus N * v ^ 2 +
        2 * (weightedGammaCS L hLMI.isCriticalWeight +
          η * weightedGammaSC L hLMI.isCriticalWeight) * u * v ≤
        -2 * ω * (u ^ 2 + η * v ^ 2))
    {d : ℝ} (hd : d ∈ Set.Icc dMinus dPlus)
    (z : A₀.domain) (z' : X) (hpde : z' + d • A₀ z + L (z : X) = 0) :
    2 * ⟪P ((criticalSubspace b N).orthogonalProjectionOnto z'),
        (criticalSubspace b N).orthogonalProjectionOnto (z : X)⟫_ℝ +
      2 * η * ⟪residualProj b N z', residualProj b N (z : X)⟫_ℝ ≤
        -2 * ω * coupledLyapunov P η (z : X) := by
  let Pc : X →L[ℝ] criticalSubspace b N := (criticalSubspace b N).orthogonalProjectionOnto
  let Ps : X →L[ℝ] residualSubspace b N := (residualSubspace b N).orthogonalProjectionOnto
  let zc : criticalSubspace b N := Pc (z : X)
  let zs : residualSubspace b N := Ps (z : X)
  have hPc_coe (y : X) : (Pc y : X) = criticalProj b N y := by
    simp only [Pc, Submodule.coe_orthogonalProjectionOnto_apply, criticalProj_def]
  have hzs_coe : (zs : X) = residualProj b N (z : X) := by
    simp only [zs, Ps, Submodule.coe_orthogonalProjectionOnto_apply, residualProj_def]
  have hz_split : (z : X) = (zc : X) + (zs : X) := by
    rw [hzs_coe]
    change (z : X) = (Pc (z : X) : X) + residualProj b N (z : X)
    rw [hPc_coe]
    exact (criticalProj_add_residualProj b N (z : X)).symm
  have hz'_eq : z' = (-d) • A₀ z - L (z : X) := by
    rw [neg_smul]
    calc z' = (z' + d • A₀ z + L (z : X)) - d • A₀ z - L (z : X) := by abel
      _ = -(d • A₀ z) - L (z : X) := by rw [hpde, zero_sub]
  have hPcz' : Pc z' = blockGcc b lam L N d zc + blockGcs b L N zs := by
    have hL : L (z : X) = L (zc : X) + L (zs : X) := by rw [hz_split, L.map_add]
    rw [hz'_eq, map_sub, map_smul, criticalProj_apply_principalOp hA₀ hb N z, hL, map_add]
    ext1
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      coe_blockGcc_apply, coe_blockGcs_apply, hPc_coe]
    rw [neg_smul]
    abel
  have hQnz' : residualProj b N z' =
      (blockGsc b L N zc : X) +
        (-d • A₀ ⟨residualProj b N (z : X), residualProj_mem_domain hb N z⟩ -
          residualProj b N (L (residualProj b N (z : X)))) := by
    have hL : L (z : X) = L (zc : X) + L (zs : X) := by rw [hz_split, L.map_add]
    rw [hz'_eq, map_sub, map_smul, residualProj_apply_principalOp hA₀ hb N z, hL,
      map_add, hzs_coe, coe_blockGsc_apply, neg_smul]
    abel
  have hterm1 : 2 * ⟪P (blockGcc b lam L N d zc), zc⟫_ℝ ≤
      -2 * μc * ‖criticalWeightSqrt hLMI.isCriticalWeight zc‖ ^ 2 := by
    rw [norm_criticalWeightSqrt_sq hLMI.isCriticalWeight zc]
    exact hLMI.two_mul_inner_le hd zc
  have hterm2 : 2 * ⟪P (blockGcs b L N zs), zc⟫_ℝ ≤
      2 * (weightedGammaCS L hLMI.isCriticalWeight *
        ‖criticalWeightSqrt hLMI.isCriticalWeight zc‖ * ‖residualProj b N (z : X)‖) := by
    have h := (weighted_spillover_estimates L hLMI.isCriticalWeight zc zs).1
    rw [hzs_coe] at h
    linarith [le_abs_self ⟪P (blockGcs b L N zs), zc⟫_ℝ]
  have hterm3 : 2 * η * ⟪(blockGsc b L N zc : X), residualProj b N (z : X)⟫_ℝ ≤
      2 * η * (weightedGammaSC L hLMI.isCriticalWeight *
        ‖criticalWeightSqrt hLMI.isCriticalWeight zc‖ * ‖residualProj b N (z : X)‖) := by
    have h := (weighted_spillover_estimates L hLMI.isCriticalWeight zc zs).2
    rw [hzs_coe] at h
    have h' : ⟪(blockGsc b L N zc : X), residualProj b N (z : X)⟫_ℝ ≤
        weightedGammaSC L hLMI.isCriticalWeight *
          ‖criticalWeightSqrt hLMI.isCriticalWeight zc‖ * ‖residualProj b N (z : X)‖ :=
      (le_abs_self _).trans (by simpa [← hzs_coe] using h)
    nlinarith
  have hterm4 :
      2 * η * ⟪-d • A₀ ⟨residualProj b N (z : X), residualProj_mem_domain hb N z⟩ -
          residualProj b N (L (residualProj b N (z : X))), residualProj b N (z : X)⟫_ℝ ≤
        -2 * η * residualMargin b lam L dMinus N * ‖residualProj b N (z : X)‖ ^ 2 := by
    have h := residual_dissipation_le hA₀ hmono hb L hdMinus N hd
      ⟨residualProj b N (z : X), residualProj_mem_domain hb N z⟩
      (residualProj_apply_mem b N (z : X))
    nlinarith
  have hexpand :
      2 * ⟪P (Pc z'), zc⟫_ℝ + 2 * η * ⟪residualProj b N z', residualProj b N (z : X)⟫_ℝ =
        2 * ⟪P (blockGcc b lam L N d zc), zc⟫_ℝ + 2 * ⟪P (blockGcs b L N zs), zc⟫_ℝ +
          2 * η * ⟪(blockGsc b L N zc : X), residualProj b N (z : X)⟫_ℝ +
          2 * η * ⟪-d • A₀ ⟨residualProj b N (z : X), residualProj_mem_domain hb N z⟩ -
            residualProj b N (L (residualProj b N (z : X))), residualProj b N (z : X)⟫_ℝ := by
    rw [hPcz', hQnz', map_add, inner_add_left, inner_add_left]
    ring
  have hV_eq : coupledLyapunov P η (z : X) =
      ‖criticalWeightSqrt hLMI.isCriticalWeight zc‖ ^ 2 + η * ‖residualProj b N (z : X)‖ ^ 2 := by
    rw [coupledLyapunov_apply, norm_criticalWeightSqrt_sq hLMI.isCriticalWeight zc]
  rw [hexpand, hV_eq]
  have hq := hquad ‖criticalWeightSqrt hLMI.isCriticalWeight zc‖ ‖residualProj b N (z : X)‖
  linarith

/-- Decay of the coupled Lyapunov functional along every strong `W^{1,1}` solution of the regular
evolution equation, with decay rate `ω > 0` independent of `d`, `s`, `T`, and `z`. -/
theorem strong_solution_critical_residual_decay [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc η : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    (hμs : 0 < residualMargin b lam L dMinus N) (hη : 0 < η)
    (hsg : (weightedGammaCS L hLMI.isCriticalWeight +
        η * weightedGammaSC L hLMI.isCriticalWeight) ^ 2 <
      4 * η * μc * residualMargin b lam L dMinus N) :
    ∃ ω > 0, ∀ {s T : ℝ} {d : ℝ → ℝ} {z z' : ℝ → X},
      0 ≤ s → IsAdmissibleTrajectory dMinus dPlus d →
      IsStrongRegularSolutionOn s T d A₀ L z z' →
      ∀ t ∈ Set.Icc s T,
        coupledLyapunov P η (z t) ≤ Real.exp (-2 * ω * (t - s)) * coupledLyapunov P η (z s) := by
  obtain ⟨ω, hω, hquad⟩ := exists_smallGain_rate hLMI.mu_pos hμs hη hsg
  refine ⟨ω, hω, fun {s T d z z'} hs hd hz t ht ↦ ?_⟩
  rw [isStrongRegularSolutionOn_def] at hz
  rcases hz with ⟨hsT, hcont, _, hint', hweak, hpde⟩
  let Pc : X →L[ℝ] criticalSubspace b N := (criticalSubspace b N).orthogonalProjectionOnto
  let Qn : X →L[ℝ] X := residualProj b N
  have hz_ac : AbsolutelyContinuousOnInterval z s T :=
    hweak.absolutelyContinuousOnInterval hint' hcont Filter.EventuallyEq.rfl hsT
  have hV_ac : AbsolutelyContinuousOnInterval (fun u ↦ coupledLyapunov P η (z u)) s t :=
    (hz_ac.comp_of_contDiffAt fun _ _ ↦ (contDiff_coupledLyapunov P η).contDiffAt).mono
      (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hsT ▸ ht))
  let expFn : ℝ → ℝ := fun u ↦ Real.exp (2 * ω * (u - s))
  have hexp_cd : ContDiffOn ℝ 1 expFn (Set.uIcc s t) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  have hφ_ac : AbsolutelyContinuousOnInterval (fun u ↦ expFn u * coupledLyapunov P η (z u)) s t :=
    hexp_cd.absolutelyContinuousOnInterval.mul hV_ac
  have hz_deriv := hweak.ae_hasDerivAt (hcont.mono Set.Ioo_subset_Icc_self)
    Filter.EventuallyEq.rfl hsT
  have hpde_ae : ∀ᵐ u ∂volume, u ∈ Set.Ioo s T →
      ∃ h : z u ∈ A₀.domain, z' u + d u • A₀ ⟨z u, h⟩ + L (z u) = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp hpde
  let V' : ℝ → ℝ := fun u ↦
    2 * ⟪P (Pc (z' u)), Pc (z u)⟫_ℝ + 2 * η * ⟪Qn (z' u), Qn (z u)⟫_ℝ
  let φ' : ℝ → ℝ := fun u ↦ expFn u * (2 * ω * coupledLyapunov P η (z u) + V' u)
  have hφ_deriv : ∀ᵐ u, u ∈ Set.uIoc s t →
      HasDerivAt (fun r ↦ expFn r * coupledLyapunov P η (z r)) (φ' u) u := by
    filter_upwards [hz_deriv] with u hu hmem
    have hmemT : u ∈ Set.uIoc s T := by
      rw [Set.uIoc_of_le ht.1] at hmem
      rw [Set.uIoc_of_le hsT]
      exact ⟨hmem.1, hmem.2.trans ht.2⟩
    have hzu : HasDerivAt z (z' u) u := hu hmemT
    have hPcu : HasDerivAt (fun r ↦ Pc (z r)) (Pc (z' u)) u :=
      Pc.hasFDerivAt.comp_hasDerivAt u hzu
    have hPPcu : HasDerivAt (fun r ↦ P (Pc (z r))) (P (Pc (z' u))) u :=
      (P.comp Pc).hasFDerivAt.comp_hasDerivAt u hzu
    have hQnu : HasDerivAt (fun r ↦ Qn (z r)) (Qn (z' u)) u :=
      Qn.hasFDerivAt.comp_hasDerivAt u hzu
    have hVc_u : HasDerivAt (fun r ↦ ⟪P (Pc (z r)), Pc (z r)⟫_ℝ)
        (2 * ⟪P (Pc (z' u)), Pc (z u)⟫_ℝ) u := by
      have hsym : ⟪P (Pc (z u)), Pc (z' u)⟫_ℝ = ⟪P (Pc (z' u)), Pc (z u)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right P,
          hLMI.isCriticalWeight.isSelfAdjoint.adjoint_eq, real_inner_comm]
      simpa only [hsym, two_mul] using HasDerivAt.inner ℝ hPPcu hPcu
    have hVs_u : HasDerivAt (fun r ↦ η * ‖Qn (z r)‖ ^ 2)
        (2 * η * ⟪Qn (z' u), Qn (z u)⟫_ℝ) u := by
      simp_rw [← real_inner_self_eq_norm_sq]
      have hsym : ⟪Qn (z u), Qn (z' u)⟫_ℝ = ⟪Qn (z' u), Qn (z u)⟫_ℝ := real_inner_comm _ _
      refine ((HasDerivAt.inner ℝ hQnu hQnu).const_mul η).congr_deriv ?_
      rw [hsym]
      ring
    have hexp_u : HasDerivAt expFn (2 * ω * expFn u) u := by
      have hlin : HasDerivAt (fun r ↦ 2 * ω * (r - s)) (2 * ω) u := by
        simpa using ((hasDerivAt_id u).sub_const s).const_mul (2 * ω)
      simpa [expFn, mul_comm] using hlin.exp
    refine (hexp_u.mul (hVc_u.add hVs_u)).congr_deriv ?_
    dsimp only [φ', V', Pi.add_apply]
    rw [coupledLyapunov_apply]
    dsimp only [Pc, Qn]
    ring
  have hφ'_nonpos : ∀ᵐ u, u ∈ Set.Ioc s t → φ' u ≤ 0 := by
    filter_upwards [hpde_ae, volume.ae_ne T] with u hu_pde huT hmem
    have huIoo : u ∈ Set.Ioo s T := ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans ht.2) huT⟩
    obtain ⟨hdom, heq_pde⟩ := hu_pde huIoo
    have hdu : d u ∈ Set.Icc dMinus dPlus := hd.mem_Icc (hs.trans hmem.1.le)
    have hbound := coupledLyapunov_deriv_bound hA₀ hmono hb hdMinus hLMI hη hquad hdu
      ⟨z u, hdom⟩ (z' u) heq_pde
    dsimp only [φ', V', Pc, Qn] at hbound ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint_eq := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_deriv
  have hint_nonpos : ∫ u in s..t, φ' u ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact MeasureTheory.setIntegral_nonpos_ae measurableSet_Ioc hφ'_nonpos
  have hφ_le : expFn t * coupledLyapunov P η (z t) ≤ coupledLyapunov P η (z s) := by
    have hsub : expFn t * coupledLyapunov P η (z t) - expFn s * coupledLyapunov P η (z s) ≤ 0 :=
      hint_eq ▸ hint_nonpos
    have hsexp : expFn s = 1 := by simp [expFn]
    rw [hsexp, one_mul] at hsub
    linarith
  have hm := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-2 * ω * (t - s))).le
  have hexp_cancel : Real.exp (-2 * ω * (t - s)) * expFn t = 1 := by
    dsimp only [expFn]
    rw [← Real.exp_add]
    have hex : -2 * ω * (t - s) + 2 * ω * (t - s) = 0 := by ring
    rw [hex, Real.exp_zero]
  simpa only [← mul_assoc, hexp_cancel, one_mul] using hm

/-- **Theorem (Uniform Stability Certificate)**:
if `μ_s > 0`, the critical subsystem satisfies the LMI with `(P, μ_c)`, and the small-gain
condition `(γ_{cs} + η γ_{sc})² < 4 η μ_c μ_s` holds for some `η > 0`, then every regular
evolution family `𝒰` is uniformly exponentially stable with constants `M ≥ 1` and `ω > 0`
independent of the admissible trajectory `d`. -/
theorem critical_residual_stability_certificate [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    (hμs : 0 < residualMargin b lam L dMinus N)
    (hsg : ∃ η > 0, (weightedGammaCS L hLMI.isCriticalWeight +
        η * weightedGammaSC L hLMI.isCriticalWeight) ^ 2 <
      4 * η * μc * residualMargin b lam L dMinus N) :
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
      ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
        IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  obtain ⟨η, hη, hsgη⟩ := hsg
  obtain ⟨c₁, c₂, hc₁, hle, hbounds⟩ := hLMI.isCriticalWeight.exists_norm_sq_bounds
  obtain ⟨ω, hω, hdec⟩ := strong_solution_critical_residual_decay hA₀ hmono hb hdMinus
    hLMI hμs hη hsgη
  let mV : ℝ := min c₁ η
  let MV : ℝ := max c₂ η
  have hmV : 0 < mV := lt_min hc₁ hη
  have hMV : mV ≤ MV := (min_le_left c₁ η).trans (hle.trans (le_max_left c₂ η))
  let M : ℝ := Real.sqrt (MV / mV)
  have hM : 1 ≤ M := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hmV).mpr hMV)
  refine ⟨M, ω, hM, hω, fun {d 𝒰} hd hU s t hs hst ↦ ?_⟩
  rw [isRegularEvolutionFamily_def] at hU
  obtain ⟨S, hS_dense, hS_sol⟩ := hU.2.2.2 s t hs hst
  have hdense_bound : ∀ x ∈ S, ‖𝒰 t s x‖ ≤ M * Real.exp (-ω * (t - s)) * ‖x‖ := by
    intro x hx
    obtain ⟨z', hz'⟩ := hS_sol x hx
    have hVdec := hdec hs hd hz' t ⟨hst, le_rfl⟩
    have hUs_id : 𝒰 s s x = x := by rw [hU.1 s hs, ContinuousLinearMap.id_apply]
    rw [hUs_id] at hVdec
    have hVlow := (coupledLyapunov_bounds (η := η) hbounds (𝒰 t s x)).1
    have hVhigh := (coupledLyapunov_bounds (η := η) hbounds x).2
    have hsq : ‖𝒰 t s x‖ ^ 2 ≤ (M * Real.exp (-ω * (t - s)) * ‖x‖) ^ 2 := by
      have h1 : mV * ‖𝒰 t s x‖ ^ 2 ≤ Real.exp (-2 * ω * (t - s)) * (MV * ‖x‖ ^ 2) :=
        hVlow.trans (hVdec.trans
          (mul_le_mul_of_nonneg_left hVhigh (Real.exp_pos _).le))
      have h2 : ‖𝒰 t s x‖ ^ 2 ≤ (MV / mV) * Real.exp (-2 * ω * (t - s)) * ‖x‖ ^ 2 := by
        rw [mul_comm] at h1
        calc ‖𝒰 t s x‖ ^ 2
            ≤ Real.exp (-2 * ω * (t - s)) * (MV * ‖x‖ ^ 2) / mV := (le_div_iff₀ hmV).mpr h1
          _ = (MV / mV) * Real.exp (-2 * ω * (t - s)) * ‖x‖ ^ 2 := by ring
      have hrhs : (M * Real.exp (-ω * (t - s)) * ‖x‖) ^ 2 =
          (MV / mV) * Real.exp (-2 * ω * (t - s)) * ‖x‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (hmV.le.trans hMV) hmV.le),
          ← Real.exp_nat_mul]
        ring_nf
      exact hrhs ▸ h2
    have hnonneg : 0 ≤ M * Real.exp (-ω * (t - s)) * ‖x‖ := by positivity
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hsq
  have hclosed : IsClosed {x : X | ‖𝒰 t s x‖ ≤ M * Real.exp (-ω * (t - s)) * ‖x‖} :=
    isClosed_le (𝒰 t s).continuous.norm (continuous_const.mul continuous_norm)
  have hall : ∀ x : X, ‖𝒰 t s x‖ ≤ M * Real.exp (-ω * (t - s)) * ‖x‖ := fun x ↦
    closure_minimal (show S ⊆ {x : X | ‖𝒰 t s x‖ ≤ M * Real.exp (-ω * (t - s)) * ‖x‖} from
      hdense_bound) hclosed (hS_dense.closure_eq ▸ Set.mem_univ x)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hall

end UniformCertificate

/-! ### Explicit small-gain criterion -/

section ExplicitCriterion

/-- Algebraic equivalence between the product small-gain condition `γ_{cs} γ_{sc} < μ_c μ_s`
and existence of a positive Lyapunov scaling `η > 0` satisfying
`(γ_{cs} + η γ_{sc})² < 4 η μ_c μ_s`. -/
theorem smallGain_iff_exists_eta {μc μs γcs γsc : ℝ}
    (hμc : 0 < μc) (hμs : 0 < μs) (hcs : 0 ≤ γcs) (hsc : 0 ≤ γsc) :
    γcs * γsc < μc * μs ↔ ∃ η > 0, (γcs + η * γsc) ^ 2 < 4 * η * μc * μs := by
  constructor
  · intro h
    by_cases hsc0 : γsc = 0
    · refine ⟨(γcs ^ 2 + 1) / (4 * μc * μs), by positivity, ?_⟩
      have hmul : 4 * ((γcs ^ 2 + 1) / (4 * μc * μs)) * μc * μs = γcs ^ 2 + 1 := by
        have hpos : 4 * μc * μs ≠ 0 := by positivity
        field_simp [hpos]
      rw [hsc0, mul_zero, add_zero, hmul]
      linarith
    · have hsc_pos : 0 < γsc := lt_of_le_of_ne hsc (Ne.symm hsc0)
      by_cases hcs0 : γcs = 0
      · refine ⟨2 * μc * μs / γsc ^ 2, by positivity, ?_⟩
        have hmul1 : 2 * μc * μs / γsc ^ 2 * γsc = 2 * μc * μs / γsc := by field_simp
        have hid : (0 + 2 * μc * μs / γsc ^ 2 * γsc) ^ 2 =
            4 * (2 * μc * μs / γsc ^ 2) * μc * μs / 2 := by
          rw [hmul1]
          field_simp
          ring
        rw [hcs0, hid]
        have hrhs : 0 < 4 * (2 * μc * μs / γsc ^ 2) * μc * μs := by positivity
        linarith
      · have hcs_pos : 0 < γcs := lt_of_le_of_ne hcs (Ne.symm hcs0)
        refine ⟨γcs / γsc, div_pos hcs_pos hsc_pos, ?_⟩
        rw [div_mul_cancel₀ _ hsc_pos.ne']
        have hmul : 4 * (γcs / γsc) * μc * μs = 4 * γcs / γsc * (μc * μs) := by ring
        have hlhs : (γcs + γcs) ^ 2 = 4 * γcs / γsc * (γcs * γsc) := by
          field_simp
          ring
        rw [hlhs, hmul]
        exact mul_lt_mul_of_pos_left h (by positivity)
  · rintro ⟨η, hη, hsg⟩
    have ham : 4 * η * (γcs * γsc) ≤ (γcs + η * γsc) ^ 2 := by
      nlinarith [sq_nonneg (γcs - η * γsc)]
    have hlt : 4 * η * (γcs * γsc) < 4 * η * (μc * μs) := by linarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)

/-- **Corollary (Explicit Small-Gain Criterion)**:
if `μ_s > 0`, `SatisfiesCriticalLMI` holds with `(P, μ_c)`, and `γ_{cs} γ_{sc} < μ_c μ_s`,
then by `smallGain_iff_exists_eta` there exists `η > 0` satisfying
and hence every regular evolution family is uniformly exponentially stable. -/
theorem explicit_small_gain_criterion {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ} (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {L : X →L[ℝ] X} {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (hLMI : SatisfiesCriticalLMI b lam L dMinus dPlus N P μc)
    (hμs : 0 < residualMargin b lam L dMinus N)
    (hsg : weightedGammaCS L hLMI.isCriticalWeight * weightedGammaSC L hLMI.isCriticalWeight <
      μc * residualMargin b lam L dMinus N) :
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
      ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
        IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) :=
  critical_residual_stability_certificate hA₀ hmono hb hdMinus hLMI hμs
    ((smallGain_iff_exists_eta hLMI.mu_pos hμs
      (weightedGammaCS_nonneg L hLMI.isCriticalWeight)
      (weightedGammaSC_nonneg L hLMI.isCriticalWeight)).mp hsg)

end ExplicitCriterion

end Papers.arxiv_2609_03136

end
