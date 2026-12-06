module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.JohnsonLindenstrauss
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Compactness.Compact

/-!
# Oblivious Subspace Embeddings and `k`-Sparse Subspace Embeddings

This module formalizes the randomized linear algebra preliminaries from Section 2 of
Ebbens, Lu, and Munteanu (*Dimension Reduction for Curves: Simplified and Generalized*,
arXiv:2607.03112), specifically:

- Theorem 2 (`main.tex:263-271`, Woodruff 2014): oblivious `ε`-subspace embeddings for
  `k`-dimensional subspaces with target dimension `O(ε⁻² (k + log(1 / δ)))`.
- Theorem 3 (`main.tex:278-286`, Mai et al. 2023): oblivious `k`-sparse `ε`-subspace
  embeddings for `A ∈ ℝ^{d × N}` on `Ψ_k = {x ∈ ℝ^N | ‖x‖₀ ≤ k}` with target dimension
  `O(ε⁻² k log(N / (δ k)))`.
- A general subspace-family oblivious embedding theorem (`prob_rademacherLinPMF_subspaceFamily`)
  used both here and in the refined surface dimension-reduction bound.

All results are proved unconditionally under standard Lean axioms using rescaled uniform
Rademacher sign matrices (`Cslib.Probability.signProjection` from `CslibFrontier`) and
volumetric covering bounds (`Cslib.Metric.internalCoveringNumber_closedBall_toNat_le`).

## Main definitions

* `Papers.arxiv_2607_03112.signMatrix`: rescaled `±1 / √t` matrix associated to a sign seed.
* `Papers.arxiv_2607_03112.rademacherMatrixPMF`: uniform distribution on rescaled `±1 / √t`
  matrices `Matrix (Fin t) (Fin d) ℝ`.
* `Papers.arxiv_2607_03112.rademacherLinPMF`: corresponding distribution on linear maps
  `EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t)`.
* `Papers.arxiv_2607_03112.kSparse`: the set `Ψ_k` of `k`-sparse vectors in `ℝ^N`.

## Main results

* `Papers.arxiv_2607_03112.prob_rademacherLinPMF_subspaceFamily`: simultaneous `(1 ± ε)`
  embedding of a finite family of `≤ k`-dimensional subspaces.
* `Papers.arxiv_2607_03112.subspaceEmbedding_woodruff`: Theorem 2.
* `Papers.arxiv_2607_03112.kSparseSubspaceEmbedding`: Theorem 3.
-/

public section

open scoped RealInnerProductSpace ENNReal
open Finset

namespace Papers.arxiv_2607_03112

/-! ### Rescaled Rademacher matrix distributions and `k`-sparse vectors -/

/-- The rescaled `±1 / √t` matrix associated to a sign seed `b : Fin t → Fin d → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def signMatrix {t d : ℕ} (b : Fin t → Fin d → Bool) :
    Matrix (Fin t) (Fin d) ℝ :=
  Matrix.of fun j i => (√t)⁻¹ * Cslib.BitString.signVal (b j i)

theorem signMatrix_toEuclideanLin {t d : ℕ} (b : Fin t → Fin d → Bool) :
    (signMatrix b).toEuclideanLin = Cslib.Probability.signProjection b := by
  ext x j
  rw [Cslib.Probability.signProjection_apply]
  simp only [signMatrix, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The oblivious uniform distribution on rescaled `±1 / √t` matrices `Matrix (Fin t) (Fin d) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def rademacherMatrixPMF (t d : ℕ) : PMF (Matrix (Fin t) (Fin d) ℝ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin t → Fin d → Bool)).map signMatrix

/-- The oblivious uniform distribution on rescaled `±1 / √t` linear maps
`EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t)`. -/
@[nolint defsWithUnderscore]
noncomputable def rademacherLinPMF (t d : ℕ) :
    PMF (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin t → Fin d → Bool)).map
    Cslib.Probability.signProjection

theorem rademacherLinPMF_eq_map_toEuclideanLin (t d : ℕ) :
    rademacherLinPMF t d = (rademacherMatrixPMF t d).map Matrix.toEuclideanLin := by
  rw [rademacherLinPMF, rademacherMatrixPMF, PMF.map_comp]
  congr 1
  funext b
  exact (signMatrix_toEuclideanLin b).symm

/-- The set `Ψ_k = {x ∈ ℝ^N | ‖x‖₀ ≤ k}` of `k`-sparse vectors in `EuclideanSpace ℝ (Fin N)`. -/
@[nolint defsWithUnderscore]
def kSparse (N k : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | (Finset.univ.filter fun i : Fin N => x i ≠ 0).card ≤ k}

theorem mem_kSparse_iff {N k : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ kSparse N k ↔ (Finset.univ.filter fun i : Fin N => x i ≠ 0).card ≤ k :=
  Iff.rfl

/-! ### Deterministic `1/4`-net chaining argument for a single linear subspace -/

/-- If a linear map `S` preserves squared norms within `ε / 2` on a `1/4`-net of the closed unit
ball of a subspace `W`, then `|‖S x‖² - ‖x‖²| ≤ ε ‖x‖²` for every `x ∈ W`. -/
theorem abs_norm_sq_sub_le_of_quarter_net {d t : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    {ε : ℝ} (hε : 0 ≤ ε)
    (N : Finset W)
    (hN_ball : ∀ y ∈ N, ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 1)
    (hN_cover : ∀ x : W, ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 →
      ∃ y ∈ N, ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ≤ 1 / 4)
    (hN_pres : ∀ y ∈ N,
      |‖S (y : EuclideanSpace ℝ (Fin d))‖ ^ 2 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2| ≤
        (ε / 2) * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) :
    ∀ x ∈ W, |‖S x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 := by
  let Q : W → W → ℝ := fun u v =>
    ⟪S (u : EuclideanSpace ℝ (Fin d)), S (v : EuclideanSpace ℝ (Fin d))⟫ -
      ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫
  have hQ_diag : ∀ u : W, Q u u = ‖S u‖ ^ 2 - ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ 2 := fun u => by
    simp only [Q, real_inner_self_eq_norm_sq]
  have hQ_symm : ∀ u v : W, Q u v = Q v u := fun u v => by
    simp only [Q, real_inner_comm]
  have hQ_add_left : ∀ u₁ u₂ v : W, Q (u₁ + u₂) v = Q u₁ v + Q u₂ v := fun u₁ u₂ v => by
    simp only [Q, Submodule.coe_add, map_add, inner_add_left]
    ring
  have hQ_sub_left : ∀ u₁ u₂ v : W, Q (u₁ - u₂) v = Q u₁ v - Q u₂ v := fun u₁ u₂ v => by
    simp only [Q, Submodule.coe_sub, map_sub, inner_sub_left]
    ring
  have hQ_add_right : ∀ u v₁ v₂ : W, Q u (v₁ + v₂) = Q u v₁ + Q u v₂ := fun u v₁ v₂ => by
    rw [hQ_symm, hQ_add_left, hQ_symm v₁ u, hQ_symm v₂ u]
  have hQ_sub_right : ∀ u v₁ v₂ : W, Q u (v₁ - v₂) = Q u v₁ - Q u v₂ := fun u v₁ v₂ => by
    rw [hQ_symm, hQ_sub_left, hQ_symm v₁ u, hQ_symm v₂ u]
  have hQ_smul_left : ∀ (c : ℝ) (u v : W), Q (c • u) v = c * Q u v := fun c u v => by
    simp only [Q, SetLike.val_smul, map_smul, inner_smul_left, RCLike.conj_to_real]
    ring
  have hQ_smul_right : ∀ (c : ℝ) (u v : W), Q u (c • v) = c * Q u v := fun c u v => by
    rw [hQ_symm, hQ_smul_left, hQ_symm]
  -- Compactness of the closed unit ball in finite-dimensional `W` yields a maximizer `x₀`.
  have hB_compact : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
  have hB_nonempty : (Metric.closedBall (0 : W) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hS_cont : Continuous (fun u : W => S (u : EuclideanSpace ℝ (Fin d))) :=
    S.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hf_cont : Continuous (fun u : W => |Q u u|) := by
    have h1 : Continuous (fun u : W => ‖S (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 -
        ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
      (hS_cont.norm.pow 2).sub (continuous_subtype_val.norm.pow 2)
    simpa only [hQ_diag] using h1.abs
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    hB_compact.exists_isMaxOn hB_nonempty hf_cont.continuousOn
  set M : ℝ := |Q x₀ x₀|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  -- By scaling, `|Q u u| ≤ M ‖u‖²` for all `u : W`.
  have hQ_sq_le : ∀ u : W, |Q u u| ≤ M * ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    intro u
    by_cases hu : (u : EuclideanSpace ℝ (Fin d)) = 0
    · have hu0 : u = 0 := Subtype.ext hu
      simp [hu0, hQ_diag]
    · have hnorm_pos : 0 < ‖(u : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.2 hu
      set c : ℝ := ‖(u : EuclideanSpace ℝ (Fin d))‖⁻¹
      have hc_pos : 0 < c := inv_pos.2 hnorm_pos
      have hcu_ball : c • u ∈ Metric.closedBall (0 : W) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖(c • u : EuclideanSpace ℝ (Fin d))‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
      have hmax : |Q (c • u) (c • u)| ≤ M := hx₀_max hcu_ball
      have hscale : |Q (c • u) (c • u)| = c ^ 2 * |Q u u| := by
        rw [hQ_smul_left, hQ_smul_right, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg c)]
      rw [hscale] at hmax
      have hmul := mul_le_mul_of_nonneg_right hmax (sq_nonneg ‖(u : EuclideanSpace ℝ (Fin d))‖)
      have hcancel : c ^ 2 * |Q u u| * ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = |Q u u| := by
        dsimp only [c]
        field_simp [hnorm_pos.ne']
      linarith
  -- Polarization + parallelogram law gives `|Q u v| ≤ M ‖u‖ ‖v‖` for all `u v : W`.
  have hQ_bilin_le : ∀ u v : W,
      |Q u v| ≤ M * ‖(u : EuclideanSpace ℝ (Fin d))‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖ := by
    intro u v
    by_cases hu : (u : EuclideanSpace ℝ (Fin d)) = 0
    · have hu0 : u = 0 := Subtype.ext hu
      simp [hu0, Q]
    by_cases hv : (v : EuclideanSpace ℝ (Fin d)) = 0
    · have hv0 : v = 0 := Subtype.ext hv
      simp [hv0, Q]
    have hnu : 0 < ‖(u : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.2 hu
    have hnv : 0 < ‖(v : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.2 hv
    set u' : W := ‖(u : EuclideanSpace ℝ (Fin d))‖⁻¹ • u
    set v' : W := ‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • v
    have hnu' : ‖(u' : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      change ‖‖(u : EuclideanSpace ℝ (Fin d))‖⁻¹ • (u : EuclideanSpace ℝ (Fin d))‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnu.le), inv_mul_cancel₀ hnu.ne']
    have hnv' : ‖(v' : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      change ‖‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • (v : EuclideanSpace ℝ (Fin d))‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnv.le), inv_mul_cancel₀ hnv.ne']
    have hpol : 4 * Q u' v' = Q (u' + v') (u' + v') - Q (u' - v') (u' - v') := by
      rw [hQ_add_left, hQ_add_right, hQ_add_right, hQ_sub_left, hQ_sub_right, hQ_sub_right,
        hQ_symm v' u']
      ring
    have hpara :
        ‖(u' + v' : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
          ‖(u' - v' : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 4 := by
      have hp := parallelogram_law_with_norm ℝ
        (u' : EuclideanSpace ℝ (Fin d)) (v' : EuclideanSpace ℝ (Fin d))
      rw [hnu', hnv'] at hp
      linarith
    have hunit : |Q u' v'| ≤ M := by
      have h4 : 4 * |Q u' v'| ≤ 4 * M := by
        calc 4 * |Q u' v'| = |4 * Q u' v'| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ = |Q (u' + v') (u' + v') - Q (u' - v') (u' - v')| := by rw [hpol]
          _ ≤ |Q (u' + v') (u' + v')| + |Q (u' - v') (u' - v')| := abs_sub _ _
          _ ≤ M * ‖((u' + v' : W) : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
              M * ‖((u' - v' : W) : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
              add_le_add (hQ_sq_le (u' + v')) (hQ_sq_le (u' - v'))
          _ = M * (‖(u' + v' : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
              ‖(u' - v' : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
              simp only [Submodule.coe_add, Submodule.coe_sub]; ring
          _ = 4 * M := by rw [hpara]; ring
      linarith
    have hQ_eq : Q u v =
        ‖(u : EuclideanSpace ℝ (Fin d))‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖ * Q u' v' := by
      dsimp only [u', v']
      rw [hQ_smul_left, hQ_smul_right]
      field_simp [hnu.ne', hnv.ne']
    rw [hQ_eq, abs_mul, abs_of_nonneg (mul_nonneg hnu.le hnv.le)]
    calc ‖(u : EuclideanSpace ℝ (Fin d))‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖ * |Q u' v'|
        ≤ ‖(u : EuclideanSpace ℝ (Fin d))‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖ * M :=
          mul_le_mul_of_nonneg_left hunit (mul_nonneg hnu.le hnv.le)
      _ = M * ‖(u : EuclideanSpace ℝ (Fin d))‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖ := by ring
  -- Approximate the maximizer `x₀` by a point `y ∈ N` at distance `≤ 1/4`.
  have hx₀_norm : ‖(x₀ : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    have h := hx₀_mem
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  obtain ⟨y, hyN, hy_dist⟩ := hN_cover x₀ hx₀_norm
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := hN_ball y hyN
  have hy_pres : |Q y y| ≤ ε / 2 := by
    rw [hQ_diag]
    have hsq : ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin d))]
    exact (hN_pres y hyN).trans (by nlinarith)
  have hdiff : Q x₀ x₀ - Q y y = Q (x₀ - y) (x₀ + y) := by
    rw [hQ_sub_left, hQ_add_right, hQ_add_right, hQ_symm y x₀]
    ring
  have hadd_norm : ‖((x₀ + y : W) : EuclideanSpace ℝ (Fin d))‖ ≤ 2 := by
    rw [Submodule.coe_add]
    exact (norm_add_le _ _).trans (by linarith)
  have hM_le_eps : M ≤ ε := by
    have h1 : M ≤ |Q y y| + |Q (x₀ - y) (x₀ + y)| := by
      have : Q x₀ x₀ = Q y y + Q (x₀ - y) (x₀ + y) := by linarith [hdiff]
      calc M = |Q x₀ x₀| := rfl
        _ = |Q y y + Q (x₀ - y) (x₀ + y)| := by rw [this]
        _ ≤ |Q y y| + |Q (x₀ - y) (x₀ + y)| := abs_add_le _ _
    have h2 : |Q (x₀ - y) (x₀ + y)| ≤ M / 2 := by
      have hbil := hQ_bilin_le (x₀ - y) (x₀ + y)
      rw [Submodule.coe_sub] at hbil
      have hprod : ‖(x₀ : EuclideanSpace ℝ (Fin d)) - y‖ *
          ‖((x₀ + y : W) : EuclideanSpace ℝ (Fin d))‖ ≤ 1 / 2 := by
        nlinarith [norm_nonneg ((x₀ : EuclideanSpace ℝ (Fin d)) - y),
          norm_nonneg ((x₀ + y : W) : EuclideanSpace ℝ (Fin d))]
      calc |Q (x₀ - y) (x₀ + y)|
          ≤ M * (‖(x₀ : EuclideanSpace ℝ (Fin d)) - y‖ *
              ‖((x₀ + y : W) : EuclideanSpace ℝ (Fin d))‖) := by linarith
        _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hprod hM_nonneg
        _ = M / 2 := by ring
    linarith
  intro x hxW
  have h := hQ_sq_le ⟨x, hxW⟩
  rw [hQ_diag] at h
  exact h.trans (mul_le_mul_of_nonneg_right hM_le_eps (sq_nonneg ‖x‖))

/-- Converting squared-norm `(1 ± ε)` distortion into `(1 ± ε)` norm distortion for `0 ≤ ε ≤ 1`. -/
private theorem norm_bounds_of_abs_norm_sq_sub_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : |b ^ 2 - a ^ 2| ≤ ε * a ^ 2) :
    (1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a := by
  rw [abs_le] at h
  constructor
  · have h1 : ((1 - ε) * a) ^ 2 ≤ b ^ 2 := by
      have : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
      nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (sub_nonneg.2 hε1) ha]
  · have h2 : b ^ 2 ≤ ((1 + ε) * a) ^ 2 := by
      have : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
      nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + ε) ha]

/-- Existence of an internal `1/4`-net of the closed unit ball of a subspace `W` of dimension `≤ k`
having cardinality at most `9 ^ k`. -/
private theorem exists_quarter_net_subspace {d k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hdim : Module.finrank ℝ W ≤ k) :
    ∃ N : Finset W,
      (N.card : ℝ) ≤ (9 : ℝ) ^ k ∧
      (∀ y ∈ N, ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 1) ∧
      (∀ x : W, ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 →
        ∃ y ∈ N, ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ≤ 1 / 4) := by
  have hcov_lt : Cslib.Metric.internalCoveringNumber (Metric.closedBall (0 : W) 1) (1 / 4) < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ (by norm_num)).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : W) zero_le_one (by norm_num))
  obtain ⟨N, hN_card, hN_sub, hN_cov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hcov_lt
  refine ⟨N, ?_, ?_, ?_⟩
  · have hvol := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le (0 : W)
      (R := 1) (ε := 1 / 4) zero_le_one (by norm_num)
    have hcard_eq : N.card = (Cslib.Metric.internalCoveringNumber
        (Metric.closedBall (0 : W) 1) (1 / 4)).toNat := by
      rw [← hN_card, ENat.toNat_natCast]
    rw [hcard_eq]
    have h9 : (1 + 2 * (1 : ℝ) / (1 / 4)) = 9 := by norm_num
    rw [h9] at hvol
    exact hvol.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hdim)
  · intro y hy
    have h := hN_sub y hy
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  · intro x hx
    have hx' : x ∈ Metric.closedBall (0 : W) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx
    obtain ⟨y, hyN, hxy⟩ := hN_cov x hx'
    refine ⟨y, hyN, ?_⟩
    rw [dist_eq_norm] at hxy
    exact hxy

/-! ### Bridge between `Finset.dens` and `PMF.uniformOfFintype` -/

private theorem uniformOfFintype_toOuterMeasure_finset {α : Type*} [Fintype α] [Nonempty α]
    (s : Finset α) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure (s : Set α)).toReal =
      (Finset.dens s : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, Finset.dens, NNRat.cast_div,
    NNRat.cast_natCast]

private theorem exp_quarter_bound {ε : ℝ} (hε1 : ε ≤ 1) (t : ℕ) :
    Real.exp (-(t / 2 : ℝ) * ((ε / 2) ^ 2 / 2 - (ε / 2) ^ 3 / 3)) ≤
      Real.exp (-(t : ℝ) * ε ^ 2 / 24) := by
  apply Real.exp_le_exp.2
  have h1 : ε ^ 2 / 12 ≤ (ε / 2) ^ 2 / 2 - (ε / 2) ^ 3 / 3 := by
    have : (ε / 2) ^ 2 / 2 - (ε / 2) ^ 3 / 3 - ε ^ 2 / 12 = ε ^ 2 * (1 - ε) / 24 := by ring
    nlinarith [sq_nonneg ε]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-! ### Simultaneous oblivious embedding for a finite family of subspaces -/

/-- **Simultaneous oblivious subspace-family embedding**: for any finite family of subspaces
`W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d))` of dimension `≤ k`, the oblivious Rademacher
linear-map distribution `rademacherLinPMF t d` preserves all Euclidean norms in `⋃ i, W i` up to
`(1 ± ε)` with probability at least `1 - δ`, provided
`2 * Fintype.card ι * 9 ^ k * exp (-t * ε ^ 2 / 24) ≤ δ`. -/
theorem prob_rademacherLinPMF_subspaceFamily {d t k : ℕ} {ι : Type*} [Fintype ι]
    (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hdim : ∀ i, Module.finrank ℝ (W i) ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 2 * (Fintype.card ι : ℝ) * (9 : ℝ) ^ k * Real.exp (-(t : ℝ) * ε ^ 2 / 24) ≤ δ) :
    ENNReal.ofReal (1 - δ) ≤
      (rademacherLinPMF t d).toOuterMeasure
        {S | ∀ i, ∀ x ∈ W i, (1 - ε) * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ (1 + ε) * ‖x‖} := by
  classical
  -- Choose an internal `1/4`-net `N i` of size `≤ 9 ^ k` in each subspace `W i`.
  choose N hN_card hN_ball hN_cov using fun i => exists_quarter_net_subspace (W i) (hdim i)
  -- Define the failure event on sign seeds `b : Fin t → Fin d → Bool`.
  let badVec (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin t → Fin d → Bool) :=
    Finset.univ.filter fun b =>
      (ε / 2) * ‖x‖ ^ 2 < |‖Cslib.Probability.signProjection b x‖ ^ 2 - ‖x‖ ^ 2|
  let badAll : Finset (Fin t → Fin d → Bool) :=
    Finset.univ.biUnion fun i : ι => (N i).biUnion fun y => badVec (y : EuclideanSpace ℝ (Fin d))
  -- Union bound on `Finset.dens badAll`.
  have hbad_dens : (Finset.dens badAll : ℝ) ≤ δ := by
    have h1 : (Finset.dens badAll : ℝ) ≤
        ∑ i : ι, ∑ y ∈ N i, (Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d))) : ℝ) := by
      have hbi1 : Finset.dens badAll ≤
          ∑ i : ι, Finset.dens ((N i).biUnion fun y => badVec (y : EuclideanSpace ℝ (Fin d))) :=
        Finset.dens_biUnion_le
      have hbi2 : ∀ i : ι,
          Finset.dens ((N i).biUnion fun y => badVec (y : EuclideanSpace ℝ (Fin d))) ≤
            ∑ y ∈ N i, Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d))) :=
        fun _ => Finset.dens_biUnion_le
      have htot := hbi1.trans (Finset.sum_le_sum fun i _ => hbi2 i)
      have hcast : ((Finset.dens badAll : ℚ≥0) : ℝ) ≤
          ((∑ i : ι, ∑ y ∈ N i, Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d))) : ℚ≥0) : ℝ) :=
        NNRat.cast_le.2 htot
      refine hcast.trans_eq ?_
      change (NNRat.castHom ℝ)
          (∑ i : ι, ∑ y ∈ N i, Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d)))) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_sum (NNRat.castHom ℝ) _ _
    have h2 : ∀ i : ι, ∀ y ∈ N i,
        (Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d))) : ℝ) ≤
          2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24) := fun i y _ => by
      refine (Cslib.Probability.dens_lt_abs_norm_signProjection_sq_sub_le t
        (y : EuclideanSpace ℝ (Fin d)) (by linarith : 0 ≤ ε / 2)).trans ?_
      exact mul_le_mul_of_nonneg_left (exp_quarter_bound hε1 t) zero_le_two
    have h3 :
        (∑ i : ι, ∑ y ∈ N i, (Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d))) : ℝ)) ≤
          ∑ i : ι, (N i).card * (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc ∑ y ∈ N i, (Finset.dens (badVec (y : EuclideanSpace ℝ (Fin d))) : ℝ)
          ≤ ∑ _y ∈ N i, (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24)) :=
            Finset.sum_le_sum fun y hy => h2 i y hy
        _ = (N i).card * (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h4 :
        (∑ i : ι, ((N i).card : ℝ) * (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24))) ≤
          2 * (Fintype.card ι : ℝ) * (9 : ℝ) ^ k * Real.exp (-(t : ℝ) * ε ^ 2 / 24) := by
      calc ∑ i : ι, ((N i).card : ℝ) * (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24))
          ≤ ∑ _i : ι, ((9 : ℝ) ^ k * (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24))) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hN_card i) (by positivity)
        _ = (Fintype.card ι : ℝ) * ((9 : ℝ) ^ k * (2 * Real.exp (-(t : ℝ) * ε ^ 2 / 24))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 2 * (Fintype.card ι : ℝ) * (9 : ℝ) ^ k * Real.exp (-(t : ℝ) * ε ^ 2 / 24) := by ring
    exact h1.trans (h3.trans (h4.trans ht))
  -- Every seed outside `badAll` satisfies the simultaneous subspace embedding property.
  let E : Set (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t)) :=
    {S | ∀ i, ∀ x ∈ W i, (1 - ε) * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ (1 + ε) * ‖x‖}
  have hgood : ((badAllᶜ : Finset (Fin t → Fin d → Bool)) : Set _) ⊆
      Cslib.Probability.signProjection ⁻¹' E := by
    intro b hb
    simp only [Finset.mem_coe, Finset.mem_compl] at hb
    intro i x hxW
    have hnet : ∀ y ∈ N i,
        |‖Cslib.Probability.signProjection b (y : EuclideanSpace ℝ (Fin d))‖ ^ 2 -
          ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2| ≤
          (ε / 2) * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
      intro y hy
      by_contra hlt
      push Not at hlt
      apply hb
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ b, hlt⟩⟩⟩
    have hsq := abs_norm_sq_sub_le_of_quarter_net (W i) (Cslib.Probability.signProjection b)
      hε0.le (N i) (hN_ball i) (hN_cov i) hnet x hxW
    exact norm_bounds_of_abs_norm_sq_sub_le (norm_nonneg x) (norm_nonneg _) hε0.le hε1 hsq
  -- Convert density bound to `PMF.toOuterMeasure`.
  rw [rademacherLinPMF, PMF.toOuterMeasure_map_apply]
  have hmono :
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Fin d → Bool)).toOuterMeasure
          ((badAllᶜ : Finset (Fin t → Fin d → Bool)) : Set _) ≤
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → Fin d → Bool)).toOuterMeasure
          (Cslib.Probability.signProjection ⁻¹' E) :=
    MeasureTheory.OuterMeasure.mono _ hgood
  refine le_trans ?_ hmono
  have hcompl_eq :
      (((Cslib.Probability.PMF.uniformOfFintype (Fin t → Fin d → Bool)).toOuterMeasure
          ((badAllᶜ : Finset (Fin t → Fin d → Bool)) : Set _)).toReal) =
        1 - (Finset.dens badAll : ℝ) := by
    rw [uniformOfFintype_toOuterMeasure_finset]
    have hadd : (Finset.dens badAll : ℝ) + (Finset.dens badAllᶜ : ℝ) = 1 := by
      have : Finset.dens badAll + Finset.dens badAllᶜ = 1 := by
        rw [← Finset.dens_union_of_disjoint disjoint_compl_right, union_compl, Finset.dens_univ]
      exact_mod_cast this
    linarith
  have hne_top :
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Fin d → Bool)).toOuterMeasure
          ((badAllᶜ : Finset (Fin t → Fin d → Bool)) : Set _) ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne_top, hcompl_eq]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Matrix form of `prob_rademacherLinPMF_subspaceFamily`. -/
theorem prob_rademacherMatrixPMF_subspaceFamily {d t k : ℕ} {ι : Type*} [Fintype ι]
    (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hdim : ∀ i, Module.finrank ℝ (W i) ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 2 * (Fintype.card ι : ℝ) * (9 : ℝ) ^ k * Real.exp (-(t : ℝ) * ε ^ 2 / 24) ≤ δ) :
    ENNReal.ofReal (1 - δ) ≤
      (rademacherMatrixPMF t d).toOuterMeasure
        {S | ∀ i, ∀ x ∈ W i,
          (1 - ε) * ‖x‖ ≤ ‖S.toEuclideanLin x‖ ∧ ‖S.toEuclideanLin x‖ ≤ (1 + ε) * ‖x‖} := by
  have h := prob_rademacherLinPMF_subspaceFamily W hdim hε0 hε1 ht
  rw [rademacherLinPMF_eq_map_toEuclideanLin, PMF.toOuterMeasure_map_apply] at h
  exact h

/-! ### Elementary logarithmic & binomial bounds -/

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h
    _ = 1 := Real.log_exp 1

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

private theorem log_nine_le_four : Real.log 9 ≤ 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h9 : (9 : ℝ) ≤ Real.exp 4 := by
    have : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h2 4
    linarith [show (9 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
  calc Real.log 9 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h9
    _ = 4 := Real.log_exp 4

private theorem choose_le_exp_div_pow {N k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose N k : ℝ) ≤ (Real.exp 1 * N / k) ^ k := by
  have hdesc : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) ≤ (N : ℝ) ^ k := by
    have hnat : Nat.choose N k * Nat.factorial k ≤ N ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hexp_term : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (Nat.choose N k : ℝ)
      ≤ (N : ℝ) ^ k / (Nat.factorial k : ℝ) := (le_div_iff₀ hfac_pos).2 hdesc
    _ = ((N : ℝ) / k) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        rw [div_pow]
        field_simp [hk_pos.ne']
    _ ≤ ((N : ℝ) / k) ^ k * (Real.exp 1) ^ k := by
        rw [← hexp_pow]
        exact mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * N / k) ^ k := by
        rw [← mul_pow]
        congr 1
        ring

/-! ### Theorem 2: `ε`-Subspace Embedding -/

/-- **Theorem 2 (`main.tex:263-271`, `ε`-Subspace Embedding, Woodruff 2014)**:
There exists a universal constant `C > 0` such that for all `d, k : ℕ`, `ε ∈ (0, 1]`,
`δ ∈ (0, 1]`, there exist a target dimension `t ≤ C ε⁻² (k + log(1 / δ))` and an oblivious
distribution `D` over matrices `S ∈ ℝ^{t × d}` such that for every `A ∈ ℝ^{d × k}`, with
probability at least `1 - δ`,
`∀ x ∈ ℝ^k, (1 - ε) ‖A x‖₂ ≤ ‖S A x‖₂ ≤ (1 + ε) ‖A x‖₂`. -/
theorem subspaceEmbedding_woodruff :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ) {ε δ : ℝ},
      0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (Matrix (Fin t) (Fin d) ℝ)),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * (k + Real.log (1 / δ)) ∧
        ∀ (A : Matrix (Fin d) (Fin k) ℝ),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {S | ∀ x : EuclideanSpace ℝ (Fin k),
              (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖(S * A).toEuclideanLin x‖ ∧
              ‖(S * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖} := by
  refine ⟨193, by norm_num, fun d k {ε δ} hε0 hε1 hδ0 hδ1 => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · -- Degenerate case `k = 0`: `x : EuclideanSpace ℝ (Fin 0)` is always `0`.
    refine ⟨0, rademacherMatrixPMF 0 d, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).2 hδ1)
      rw [Nat.cast_zero, zero_add]
      exact mul_nonneg (by positivity) hlog
    · intro A
      have huniv :
          {S : Matrix (Fin 0) (Fin d) ℝ | ∀ x : EuclideanSpace ℝ (Fin 0),
            (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖(S * A).toEuclideanLin x‖ ∧
            ‖(S * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖} = Set.univ := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro x
        have hx0 : x = 0 := Subsingleton.elim x 0
        simp [hx0]
      rw [huniv]
      have h1 : (rademacherMatrixPMF 0 d).toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simp
      rw [h1]
      exact ENNReal.ofReal_le_one.2 (by linarith)
  · -- Non-degenerate case `k ≥ 1`.
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
    have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).2 hδ1)
    have hlog2 : 0 < Real.log (2 / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    set t : ℕ := ⌈96 * ε⁻¹ ^ 2 * (k + Real.log (2 / δ))⌉₊
    refine ⟨t, rademacherMatrixPMF t d, ?_, ?_⟩
    · have ht_le : (t : ℝ) < 96 * ε⁻¹ ^ 2 * (k + Real.log (2 / δ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hlog_split : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
        rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring,
          Real.log_mul two_ne_zero (one_div_ne_zero hδ0.ne')]
      have h2k : (k : ℝ) + Real.log (2 / δ) ≤ 2 * (k + Real.log (1 / δ)) := by
        rw [hlog_split]
        linarith [log_two_le_one]
      have hinv : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
        have : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
        nlinarith
      have hunit : (1 : ℝ) ≤ ε⁻¹ ^ 2 * (k + Real.log (1 / δ)) := by nlinarith
      have hmul : 96 * ε⁻¹ ^ 2 * (k + Real.log (2 / δ)) ≤
          192 * ε⁻¹ ^ 2 * (k + Real.log (1 / δ)) := by
        have := mul_le_mul_of_nonneg_left h2k (by positivity : (0 : ℝ) ≤ 96 * ε⁻¹ ^ 2)
        linarith
      linarith
    · intro A
      let W : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        fun _ => LinearMap.range A.toEuclideanLin
      have hdim : ∀ u : Unit, Module.finrank ℝ (W u) ≤ k := fun _ => by
        calc Module.finrank ℝ (LinearMap.range A.toEuclideanLin)
            ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
              LinearMap.finrank_range_le A.toEuclideanLin
          _ = k := by simp
      have ht_ge : 96 * ε⁻¹ ^ 2 * (k + Real.log (2 / δ)) ≤ (t : ℝ) := Nat.le_ceil _
      have hexp_cond : 2 * (Fintype.card Unit : ℝ) * (9 : ℝ) ^ k *
          Real.exp (-(t : ℝ) * ε ^ 2 / 24) ≤ δ := by
        simp only [Fintype.card_unit, Nat.cast_one, mul_one]
        rw [← Real.log_le_log_iff (by positivity) hδ0]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul two_ne_zero (by positivity), Real.log_pow, Real.log_exp]
        have h9 : (k : ℝ) * Real.log 9 ≤ 4 * k := by
          linarith [mul_le_mul_of_nonneg_left log_nine_le_four (Nat.cast_nonneg k)]
        have hteps : 4 * (k + Real.log (2 / δ)) ≤ (t : ℝ) * ε ^ 2 / 24 := by
          have hmul := mul_le_mul_of_nonneg_right ht_ge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 24)
          have hsimp : 96 * ε⁻¹ ^ 2 * (k + Real.log (2 / δ)) * (ε ^ 2 / 24) =
              4 * (k + Real.log (2 / δ)) := by
            field_simp [hε0.ne']
            ring
          linarith
        have hlog2_eq : Real.log (2 / δ) = Real.log 2 - Real.log δ :=
          Real.log_div two_ne_zero hδ0.ne'
        linarith
      have hprob := prob_rademacherMatrixPMF_subspaceFamily W hdim hε0 hε1 hexp_cond
      refine hprob.trans (MeasureTheory.OuterMeasure.mono _ fun S hS x => ?_)
      have hxW : A.toEuclideanLin x ∈ W () := ⟨x, rfl⟩
      have hSA : (S * A).toEuclideanLin x = S.toEuclideanLin (A.toEuclideanLin x) := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hSA]
      exact hS () (A.toEuclideanLin x) hxW

/-! ### Theorem 3: `k`-Sparse `ε`-Subspace Embedding -/

/-- General `k`-sparse subspace embedding covering arbitrary `1 ≤ k`, `1 ≤ N`, `δ ∈ (0, 1]`
with explicit target dimension `O(ε⁻² k log(2 * max N k / (δ k)))`. -/
theorem kSparseSubspaceEmbedding_general :
    ∃ C : ℝ, 0 < C ∧ ∀ (d N k : ℕ) {ε δ : ℝ},
      1 ≤ k → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (Matrix (Fin t) (Fin d) ℝ)),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) ∧
        ∀ (A : Matrix (Fin d) (Fin N) ℝ),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {S | ∀ x ∈ kSparse N k,
              (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖(S * A).toEuclideanLin x‖ ∧
              ‖(S * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖} := by
  refine ⟨314, by norm_num, fun d N k {ε δ} hk1 hε0 hε1 hδ0 hδ1 => ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hratio_ge2 : (2 : ℝ) ≤ 2 * max (N : ℝ) k / (δ * k) := by
    rw [le_div_iff₀ (mul_pos hδ0 hk_pos)]
    have hmax : (k : ℝ) ≤ max (N : ℝ) k := le_max_right _ _
    nlinarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * max (N : ℝ) k / (δ * k)) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hratio_ge2)
  have hlog_pos : 0 < Real.log (2 * max (N : ℝ) k / (δ * k)) := by linarith
  set t : ℕ := ⌈312 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k))⌉₊
  refine ⟨t, rademacherMatrixPMF t d, ?_, ?_⟩
  · have ht_lt : (t : ℝ) < 312 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hinv : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
      have : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
      nlinarith
    have hinvk : (1 : ℝ) ≤ ε⁻¹ ^ 2 * k := by nlinarith
    have hunit : (1 : ℝ) ≤ 2 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) := by
      nlinarith
    linarith
  · intro A
    by_cases hkN : k ≤ N
    · -- Case `k ≤ N`: union bound over all `C(N, k)` coordinate subsets of size `k`.
      let ι := {I : Finset (Fin N) // I.card = k}
      have hcard_ι : Fintype.card ι = Nat.choose N k := by
        have h1 : Fintype.card ι = (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, I.2⟩⟩
              invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.1 I.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      let W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun I =>
        LinearMap.range (Fintype.linearCombination ℝ
          (fun j : I.1 => A.toEuclideanLin (EuclideanSpace.single j.1 1)))
      have hdim : ∀ I : ι, Module.finrank ℝ (W I) ≤ k := fun I => by
        calc Module.finrank ℝ (W I)
            ≤ Module.finrank ℝ (I.1 → ℝ) := LinearMap.finrank_range_le _
          _ = Fintype.card I.1 := Module.finrank_pi ℝ
          _ = I.1.card := Fintype.card_coe I.1
          _ = k := I.2
      have ht_ge : 312 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) ≤ (t : ℝ) :=
        Nat.le_ceil _
      have hexp_cond : 2 * (Fintype.card ι : ℝ) * (9 : ℝ) ^ k *
          Real.exp (-(t : ℝ) * ε ^ 2 / 24) ≤ δ := by
        rw [hcard_ι]
        have hch : (Nat.choose N k : ℝ) ≤ (Real.exp 1 * N / k) ^ k :=
          choose_le_exp_div_pow hk1
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le (by omega) hkN)
        have hch_pos : (0 : ℝ) < (Real.exp 1 * N / k) ^ k := by positivity
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch zero_le_two) (by positivity))
          (Real.exp_pos _).le) ?_
        rw [← Real.log_le_log_iff (by positivity) hδ0]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul two_ne_zero hch_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_exp]
        have hlog_Nk : Real.log (Real.exp 1 * N / k) = 1 + Real.log ((N : ℝ) / k) := by
          rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hN_pos hk_pos).ne',
            Real.log_exp]
        rw [hlog_Nk]
        have hNk_le : Real.log ((N : ℝ) / k) ≤ Real.log (2 * max (N : ℝ) k / (δ * k)) -
            Real.log (2 / δ) := by
          have hmax_eq : max (N : ℝ) k = N := max_eq_left (by exact_mod_cast hkN)
          rw [hmax_eq]
          have hprod : 2 * (N : ℝ) / (δ * k) = (2 / δ) * ((N : ℝ) / k) := by ring
          rw [hprod, Real.log_mul (div_pos two_pos hδ0).ne' (div_pos hN_pos hk_pos).ne']
          linarith
        have hlog_2d : Real.log (2 / δ) = Real.log 2 - Real.log δ :=
          Real.log_div two_ne_zero hδ0.ne'
        have hlog_2d_nonneg : 0 ≤ Real.log (2 / δ) :=
          Real.log_nonneg ((one_le_div hδ0).2 (by linarith))
        have h9 : (k : ℝ) * Real.log 9 ≤ 4 * k := by
          linarith [mul_le_mul_of_nonneg_left log_nine_le_four (Nat.cast_nonneg k)]
        have hteps : 13 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) ≤ (t : ℝ) * ε ^ 2 / 24 := by
          have hmul := mul_le_mul_of_nonneg_right ht_ge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 24)
          have hsimp : 312 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) * (ε ^ 2 / 24) =
              13 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) := by
            field_simp [hε0.ne']
            ring
          linarith
        -- `log 2 + k * (1 + log(N/k)) + k * log 9 - log δ ≤ k * (6 + log(2*N/(δ*k)))`
        -- which is `≤ 13 * k * log(2 * max N k / (δ * k))`.
        have hkey : Real.log 2 - Real.log δ ≤ k * Real.log (2 / δ) := by
          rw [← hlog_2d]
          nlinarith
        have h6 : 6 * (k : ℝ) ≤ 12 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) := by nlinarith
        nlinarith
      have hprob := prob_rademacherMatrixPMF_subspaceFamily W hdim hε0 hε1 hexp_cond
      refine hprob.trans (MeasureTheory.OuterMeasure.mono _ fun S hS x hx => ?_)
      -- Embed the support of `x` (card `≤ k`) into a `k`-element subset `I : ι`.
      let supp : Finset (Fin N) := Finset.univ.filter fun j => x j ≠ 0
      have hsupp_le : supp.card ≤ k := hx
      have hk_le_univ : k ≤ Fintype.card (Fin N) := by simpa using hkN
      obtain ⟨I, hsupp_sub, hI_card⟩ := Finset.exists_superset_card_eq hsupp_le hk_le_univ
      have hxW : A.toEuclideanLin x ∈ W ⟨I, hI_card⟩ := by
        refine ⟨fun j : I => x j.1, ?_⟩
        have hx_decomp : x = ∑ j ∈ I, x j • EuclideanSpace.single j (1 : ℝ) := by
          ext j
          have hsum_apply :
              (∑ i ∈ I, x i • EuclideanSpace.single i (1 : ℝ)) j =
                ∑ i ∈ I, (x i • EuclideanSpace.single i (1 : ℝ)) j :=
            map_sum (EuclideanSpace.proj j) _ I
          rw [hsum_apply]
          simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
          by_cases hj : j ∈ I
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            by_contra hne
            exact hj (hsupp_sub (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩))
        conv_rhs => rw [hx_decomp, map_sum]
        rw [Fintype.linearCombination_apply]
        simp only [Finset.univ_eq_attach, map_smul]
        exact Finset.sum_attach I fun j => x j • A.toEuclideanLin (EuclideanSpace.single j 1)
      have hSA : (S * A).toEuclideanLin x = S.toEuclideanLin (A.toEuclideanLin x) := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hSA]
      exact hS ⟨I, hI_card⟩ (A.toEuclideanLin x) hxW
    · -- Case `N < k`: the entire column space of `A` has dimension `≤ N ≤ k`.
      have hNk : N ≤ k := Nat.le_of_not_ge hkN
      let W : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        fun _ => LinearMap.range A.toEuclideanLin
      have hdim : ∀ u : Unit, Module.finrank ℝ (W u) ≤ k := fun _ =>
        (LinearMap.finrank_range_le A.toEuclideanLin).trans
          (by simpa [finrank_euclideanSpace_fin] using hNk)
      have ht_ge : 312 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) ≤ (t : ℝ) :=
        Nat.le_ceil _
      have hexp_cond : 2 * (Fintype.card Unit : ℝ) * (9 : ℝ) ^ k *
          Real.exp (-(t : ℝ) * ε ^ 2 / 24) ≤ δ := by
        simp only [Fintype.card_unit, Nat.cast_one, mul_one]
        rw [← Real.log_le_log_iff (by positivity) hδ0]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul two_ne_zero (by positivity), Real.log_pow, Real.log_exp]
        have h9 : (k : ℝ) * Real.log 9 ≤ 4 * k := by
          linarith [mul_le_mul_of_nonneg_left log_nine_le_four (Nat.cast_nonneg k)]
        have hmax_eq : max (N : ℝ) k = k := max_eq_right (by exact_mod_cast hNk)
        have hratio_eq : 2 * max (N : ℝ) k / (δ * k) = 2 / δ := by
          rw [hmax_eq]
          field_simp [hk_pos.ne', hδ0.ne']
        have hlog_2d : Real.log (2 / δ) = Real.log 2 - Real.log δ :=
          Real.log_div two_ne_zero hδ0.ne'
        have hteps : 13 * k * Real.log (2 / δ) ≤ (t : ℝ) * ε ^ 2 / 24 := by
          rw [← hratio_eq]
          have hmul := mul_le_mul_of_nonneg_right ht_ge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 24)
          have hsimp : 312 * ε⁻¹ ^ 2 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) * (ε ^ 2 / 24) =
              13 * k * Real.log (2 * max (N : ℝ) k / (δ * k)) := by
            field_simp [hε0.ne']
            ring
          linarith
        have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
          rw [← hratio_eq]; exact hlog_ge_half
        nlinarith
      have hprob := prob_rademacherMatrixPMF_subspaceFamily W hdim hε0 hε1 hexp_cond
      refine hprob.trans (MeasureTheory.OuterMeasure.mono _ fun S hS x _ => ?_)
      have hxW : A.toEuclideanLin x ∈ W () := ⟨x, rfl⟩
      have hSA : (S * A).toEuclideanLin x = S.toEuclideanLin (A.toEuclideanLin x) := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hSA]
      exact hS () (A.toEuclideanLin x) hxW

/-- **Theorem 3 (`main.tex:278-286`, `k`-Sparse `ε`-Subspace Embedding, Mai et al. 2023)**:
There exists a universal constant `C > 0` such that for all `d, N, k : ℕ` with `1 ≤ k ≤ N`,
`ε ∈ (0, 1]`, `δ ∈ (0, 1]`, and `2 ≤ N / (δ k)` (which holds whenever `δ ≤ 1/2` or `2k ≤ N`),
there exist a target dimension `t ≤ C ε⁻² k log(N / (δ k))` and an oblivious distribution `D` over
matrices `S ∈ ℝ^{t × d}` such that for every `A ∈ ℝ^{d × N}`, with probability at least `1 - δ`,
`∀ x ∈ Ψ_k, (1 - ε) ‖A x‖₂ ≤ ‖S A x‖₂ ≤ (1 + ε) ‖A x‖₂`. -/
theorem kSparseSubspaceEmbedding :
    ∃ C : ℝ, 0 < C ∧ ∀ (d N k : ℕ) {ε δ : ℝ},
      1 ≤ k → k ≤ N → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      2 ≤ (N : ℝ) / (δ * k) →
      ∃ (t : ℕ) (D : PMF (Matrix (Fin t) (Fin d) ℝ)),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * k * Real.log ((N : ℝ) / (δ * k)) ∧
        ∀ (A : Matrix (Fin d) (Fin N) ℝ),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {S | ∀ x ∈ kSparse N k,
              (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖(S * A).toEuclideanLin x‖ ∧
              ‖(S * A).toEuclideanLin x‖ ≤ (1 + ε) * ‖A.toEuclideanLin x‖} := by
  obtain ⟨C, hCpos, hgen⟩ := kSparseSubspaceEmbedding_general
  refine ⟨2 * C, by linarith, fun d N k {ε δ} hk1 hkN hε0 hε1 hδ0 hδ1 hratio => ?_⟩
  obtain ⟨t, D, ht, hD⟩ := hgen d N k hk1 hε0 hε1 hδ0 hδ1
  refine ⟨t, D, ?_, hD⟩
  have hmax : max (N : ℝ) k = N := max_eq_left (by exact_mod_cast hkN)
  rw [hmax] at ht
  have hlog_le : Real.log (2 * (N : ℝ) / (δ * k)) ≤ 2 * Real.log ((N : ℝ) / (δ * k)) := by
    have hpos : (0 : ℝ) < (N : ℝ) / (δ * k) := by linarith
    rw [mul_div_assoc, Real.log_mul two_ne_zero hpos.ne']
    have h2 : Real.log 2 ≤ Real.log ((N : ℝ) / (δ * k)) := Real.log_le_log zero_lt_two hratio
    linarith
  calc (t : ℝ) ≤ C * ε⁻¹ ^ 2 * k * Real.log (2 * (N : ℝ) / (δ * k)) := ht
    _ ≤ C * ε⁻¹ ^ 2 * k * (2 * Real.log ((N : ℝ) / (δ * k))) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 2 * C * ε⁻¹ ^ 2 * k * Real.log ((N : ℝ) / (δ * k)) := by ring

end Papers.arxiv_2607_03112
