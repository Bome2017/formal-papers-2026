module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import Papers.arxiv_2602_14480.LimitObjective

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Asymptotic Consistency of the Multi-Task GGFL Estimator

This module formalizes Theorem 1 from Section 3 (`\label{sec: consistency}`, lines 348–452 of
`GGFL_arxiv.tex`) of `arXiv:2602.14480v1`, building on
`Papers.arxiv_2602_14480.ScoreCLT` and `Papers.arxiv_2602_14480.LimitObjective`: uniform
epiconvergence of the scaled objective difference on compact balls, `√n`-asymptotic normality of
`√n • (Θ̂_n - Θ)` (`Theorem 1`), its explicit `o(√n)` Gaussian specialization, consistency in
probability, and a non-vacuous `2 × 2` witness.

## Main declarations

* `tendstoInDistribution_sqrt_mul_ggflEstimator_sub`: Theorem 1 (`√n`-consistency in
  distribution to `arg min_ζ F_∞(ζ)`).
* `tendstoInDistribution_sqrt_mul_ggflEstimator_sub_zero`: specialization to `λ_i(n) = o(√n)`
  giving limiting Gaussian distribution `M⁻¹ Ξ`.
* `tendsto_measureReal_norm_sub_ggflEstimator_ge`: consistency in probability
  `P₀.real {ω | ε₀ ≤ ‖Θ̂_n - Θ‖} → 0`.
* `exists_consistency_witness_fin2`: active non-vacuity witness for Theorem 1.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`, Section `\label{sec: consistency}`:
* Theorem 1 (`\sqrt{n}(\widehat{\Theta}_n - \Theta) \to \arg\min F_\infty`):
  `tendstoInDistribution_sqrt_mul_ggflEstimator_sub`,
  `tendstoInDistribution_sqrt_mul_ggflEstimator_sub_zero`,
  `tendsto_measureReal_norm_sub_ggflEstimator_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### 1. Epiconvergence, Theorem 1, and Non-Vacuity Witness -/

private noncomputable def scaledObjDiff {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (Θ : MultiTensor t s m) (lam1 lam2 lamt lamg : ℝ) (ζ : MultiTensor t s m) : ℝ :=
  multiGgflObj p q G w (prefixPredictors X n) y lam1 lam2 lamt lamg
    (Θ + (√(n : ℝ))⁻¹ • ζ) -
    multiGgflObj p q G w (prefixPredictors X n) y lam1 lam2 lamt lamg Θ

private lemma convexOn_scaledObjDiff {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (Θ : MultiTensor t s m) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    ConvexOn ℝ Set.univ (scaledObjDiff p q G w X y Θ lam1 lam2 lamt lamg) := by
  have hconv := convexOn_multiGgflObj p q G w (prefixPredictors X n) y hlam1 hlam2 hlamt hlamg hw
  refine ⟨convex_univ, fun ζ₁ _ ζ₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : Θ + (√(n : ℝ))⁻¹ • (a • ζ₁ + b • ζ₂) =
      a • (Θ + (√(n : ℝ))⁻¹ • ζ₁) + b • (Θ + (√(n : ℝ))⁻¹ • ζ₂) := by
    calc Θ + (√(n : ℝ))⁻¹ • (a • ζ₁ + b • ζ₂)
        = (a + b) • Θ + (√(n : ℝ))⁻¹ • (a • ζ₁ + b • ζ₂) := by rw [hab, one_smul]
      _ = a • (Θ + (√(n : ℝ))⁻¹ • ζ₁) + b • (Θ + (√(n : ℝ))⁻¹ • ζ₂) := by
          rw [add_smul, smul_add, smul_add, smul_add, smul_comm _ a, smul_comm _ b]; abel
  have h1 := hconv.2 (Set.mem_univ (Θ + (√(n : ℝ))⁻¹ • ζ₁))
    (Set.mem_univ (Θ + (√(n : ℝ))⁻¹ • ζ₂)) ha hb hab
  simp only [scaledObjDiff, smul_eq_mul] at h1 ⊢
  rw [hlin]
  have hab1 : a * multiGgflObj p q G w (prefixPredictors X n) y lam1 lam2 lamt lamg Θ +
      b * multiGgflObj p q G w (prefixPredictors X n) y lam1 lam2 lamt lamg Θ =
      multiGgflObj p q G w (prefixPredictors X n) y lam1 lam2 lamt lamg Θ := by
    rw [← add_mul, hab, one_mul]
  linarith

private noncomputable def weightedDirDerivRem {t s m : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (α : ℝ≥0∞) (L : MultiTensor t s m →ₗ[ℝ] (κ → ι → ℝ))
    (wt : κ → ℝ) (Θ : MultiTensor t s m) (c_seq : ℕ → ℝ) (c0 : ℝ) (n : ℕ)
    (ζ : MultiTensor t s m) : ℝ :=
  c_seq n * ∑ k : κ, wt k *
      (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ k)‖ - ‖WithLp.toLp α (L Θ k)‖) -
    c0 * ∑ k : κ, wt k * lpNormDirDeriv α (L Θ k) (L ζ k)

private lemma tendsto_weightedDirDerivRem_zero {t s m : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] (L : MultiTensor t s m →ₗ[ℝ] (κ → ι → ℝ))
    (wt : κ → ℝ) (Θ : MultiTensor t s m) {c_seq : ℕ → ℝ} {c0 : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ c_seq n / √(n : ℝ)) atTop (𝓝 c0))
    (ζ : MultiTensor t s m) :
    Tendsto (fun n : ℕ ↦ weightedDirDerivRem α L wt Θ c_seq c0 n ζ) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ ∑ k : κ, wt k * (c_seq n *
      (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ k)‖ - ‖WithLp.toLp α (L Θ k)‖))) atTop
      (𝓝 (∑ k : κ, wt k * (c0 * lpNormDirDeriv α (L Θ k) (L ζ k)))) := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_const_nhds.mul ?_
    refine (hc.mul (lpNormDirDeriv_tendsto_mul α hsqrt (L Θ k) (L ζ k))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    field_simp [hs_pos.ne']
  have hdiff := h1.sub_const (∑ k : κ, wt k * (c0 * lpNormDirDeriv α (L Θ k) (L ζ k)))
  rw [sub_self] at hdiff
  refine hdiff.congr fun n ↦ ?_
  dsimp only [weightedDirDerivRem]
  simp_rw [Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma weightedDirDerivRem_sub_abs_le {t s m : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] (L : MultiTensor t s m →ₗ[ℝ] (κ → ι → ℝ))
    {C_L : ℝ} (hL_lip : ∀ ζ k, ‖L ζ k‖ ≤ C_L * ‖ζ‖)
    (wt : κ → ℝ) (Θ : MultiTensor t s m) (c_seq : ℕ → ℝ) (c0 : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ζ₁ ζ₂ : MultiTensor t s m) :
    |weightedDirDerivRem α L wt Θ c_seq c0 n ζ₁ -
        weightedDirDerivRem α L wt Θ c_seq c0 n ζ₂| ≤
      (|c_seq n / √(n : ℝ)| + |c0|) * (∑ k : κ, |wt k|) *
        ((Fintype.card ι : ℝ) * C_L) * ‖ζ₁ - ζ₂‖ := by
  have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : |c_seq n * ∑ k : κ, wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₁ k)‖ -
        ‖WithLp.toLp α (L Θ k)‖) -
      c_seq n * ∑ k : κ, wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₂ k)‖ -
        ‖WithLp.toLp α (L Θ k)‖)| ≤
      |c_seq n / √(n : ℝ)| * (∑ k : κ, |wt k|) * ((Fintype.card ι : ℝ) * C_L) * ‖ζ₁ - ζ₂‖ := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    have hsum : |∑ k : κ, (wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₁ k)‖ -
          ‖WithLp.toLp α (L Θ k)‖) -
        wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₂ k)‖ -
          ‖WithLp.toLp α (L Θ k)‖))| ≤
        (∑ k : κ, |wt k|) * ((√(n : ℝ))⁻¹ * ((Fintype.card ι : ℝ) * C_L * ‖ζ₁ - ζ₂‖)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm
      have hfac : wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₁ k)‖ -
            ‖WithLp.toLp α (L Θ k)‖) -
          wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₂ k)‖ -
            ‖WithLp.toLp α (L Θ k)‖) =
          wt k * (‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₁ k)‖ -
            ‖WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₂ k)‖) := by ring
      have hsub : WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₁ k) -
          WithLp.toLp α (L Θ k + (√(n : ℝ))⁻¹ • L ζ₂ k) =
          (√(n : ℝ))⁻¹ • WithLp.toLp α (L (ζ₁ - ζ₂) k) := by
        ext j
        have hlj : L (ζ₁ - ζ₂) k j = L ζ₁ k j - L ζ₂ k j := by
          rw [map_sub]; rfl
        simp only [PiLp.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          PiLp.smul_apply, hlj]
        ring
      rw [hfac, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) (abs_nonneg _)
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      refine mul_le_mul_of_nonneg_left ((norm_toLp_le_card_mul_norm α _).trans ?_)
        (inv_nonneg.mpr hs_pos.le)
      calc (Fintype.card ι : ℝ) * ‖L (ζ₁ - ζ₂) k‖
          ≤ (Fintype.card ι : ℝ) * (C_L * ‖ζ₁ - ζ₂‖) :=
            mul_le_mul_of_nonneg_left (hL_lip (ζ₁ - ζ₂) k) (Nat.cast_nonneg (Fintype.card ι))
        _ = (Fintype.card ι : ℝ) * C_L * ‖ζ₁ - ζ₂‖ := by ring
    calc |c_seq n| * |∑ k, _|
        ≤ |c_seq n| * ((∑ k : κ, |wt k|) *
            ((√(n : ℝ))⁻¹ * ((Fintype.card ι : ℝ) * C_L * ‖ζ₁ - ζ₂‖))) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |c_seq n / √(n : ℝ)| * (∑ k : κ, |wt k|) *
            ((Fintype.card ι : ℝ) * C_L) * ‖ζ₁ - ζ₂‖ := by
          rw [abs_div, abs_of_pos hs_pos]; ring
  have h2 : |c0 * ∑ k : κ, wt k * lpNormDirDeriv α (L Θ k) (L ζ₁ k) -
      c0 * ∑ k : κ, wt k * lpNormDirDeriv α (L Θ k) (L ζ₂ k)| ≤
      |c0| * (∑ k : κ, |wt k|) * ((Fintype.card ι : ℝ) * C_L) * ‖ζ₁ - ζ₂‖ := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    have hsum : |∑ k : κ, (wt k * lpNormDirDeriv α (L Θ k) (L ζ₁ k) -
          wt k * lpNormDirDeriv α (L Θ k) (L ζ₂ k))| ≤
        (∑ k : κ, |wt k|) * ((Fintype.card ι : ℝ) * C_L * ‖ζ₁ - ζ₂‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsub_eq : L ζ₁ k - L ζ₂ k = L (ζ₁ - ζ₂) k := by rw [map_sub]; rfl
      refine (lpNormDirDeriv_sub_abs_le α _ _ _).trans (hsub_eq ▸
        (norm_toLp_le_card_mul_norm α _).trans ?_)
      calc (Fintype.card ι : ℝ) * ‖L (ζ₁ - ζ₂) k‖
          ≤ (Fintype.card ι : ℝ) * (C_L * ‖ζ₁ - ζ₂‖) :=
            mul_le_mul_of_nonneg_left (hL_lip (ζ₁ - ζ₂) k) (Nat.cast_nonneg (Fintype.card ι))
        _ = (Fintype.card ι : ℝ) * C_L * ‖ζ₁ - ζ₂‖ := by ring
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  have hrew : ∀ A₁ B₁ A₂ B₂ : ℝ, (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) :=
    fun _ _ _ _ ↦ by ring
  dsimp only [weightedDirDerivRem]
  rw [hrew]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private noncomputable def objRemainder {t s m : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam1 lam2 lamt lamg : ℕ → ℝ)
    (lam10 lam20 lamt0 lamg0 : ℝ) (n : ℕ) (ζ : MultiTensor t s m) : ℝ :=
  (∑ r : Fin m, 1 / 2 * ⟪ζ r, empGramOp X n (ζ r) - M (ζ r)⟫_ℝ) +
    weightedDirDerivRem p (tempDiffLin t s m) (fun _ ↦ 1) Θ lamt lamt0 n ζ +
    weightedDirDerivRem q (spatialDiffLin t m G) (fun p ↦ w p.2) Θ lamg lamg0 n ζ +
    weightedDirDerivRem 1 (tubeLin t s m) (fun _ ↦ 1) Θ lam1 lam10 n ζ +
    weightedDirDerivRem 2 (tubeLin t s m) (fun _ ↦ 1) Θ lam2 lam20 n ζ

private lemma scaledObjDiff_sub_limitObj_eq {t s m : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {Ω : Type*} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (lam1 lam2 lamt lamg : ℕ → ℝ) (lam10 lam20 lamt0 lamg0 : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (ζ : MultiTensor t s m) :
    scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ
        (lam1 n) (lam2 n) (lamt n) (lamg n) ζ -
      limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 (scoreFluctuation X ε n ω) ζ =
      objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_sqrt : (√(n : ℝ))⁻¹ ^ 2 = 1 / (n : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
  let e_vec : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun r ↦ WithLp.toLp 2 (fun k : Fin n ↦ ε k.1 ω r)
  have hres (r : Fin m) :
      synthResponses X Θ ε n ω r - predOp (prefixPredictors X n) (Θ r) = e_vec r := by
    ext k; simp [synthResponses_apply, predOp_apply, prefixPredictors_apply, e_vec]
  have hdata (r : Fin m) :
      1 / 2 * ‖synthResponses X Θ ε n ω r -
          predOp (prefixPredictors X n) ((Θ + (√(n : ℝ))⁻¹ • ζ) r)‖ ^ 2 -
        1 / 2 * ‖synthResponses X Θ ε n ω r - predOp (prefixPredictors X n) (Θ r)‖ ^ 2 =
      1 / 2 * (⟪ζ r, empGramOp X n (ζ r)⟫_ℝ - 2 * ⟪ζ r, scoreFluctuation X ε n ω r⟫_ℝ) := by
    have hshift :
        synthResponses X Θ ε n ω r -
          predOp (prefixPredictors X n) ((Θ + (√(n : ℝ))⁻¹ • ζ) r) =
        e_vec r - (√(n : ℝ))⁻¹ • predOp (prefixPredictors X n) (ζ r) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, map_add, map_smul]
      rw [← hres r]; abel
    have hnorm := norm_sub_sq_real (e_vec r) ((√(n : ℝ))⁻¹ • predOp (prefixPredictors X n) (ζ r))
    have hadj : ⟪(predOp (prefixPredictors X n)) (ζ r), e_vec r⟫_ℝ =
        ⟪ζ r, ∑ k : Fin n, ε k.1 ω r • X k.1⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right (predOp (prefixPredictors X n))
        (ζ r) (e_vec r)).symm.trans (by rw [predOp_adjoint_apply]; rfl)
    have hscore : ⟪ζ r, scoreFluctuation X ε n ω r⟫_ℝ =
        (√(n : ℝ))⁻¹ * ⟪e_vec r, predOp (prefixPredictors X n) (ζ r)⟫_ℝ := by
      rw [scoreFluctuation_apply, real_inner_smul_right, ← hadj, real_inner_comm]
    have hgram : ⟪ζ r, empGramOp X n (ζ r)⟫_ℝ =
        (√(n : ℝ))⁻¹ ^ 2 * ‖predOp (prefixPredictors X n) (ζ r)‖ ^ 2 := by
      rw [inner_self_empGramOp_eq, hsq_sqrt]
    rw [hshift, hres r, hnorm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, real_inner_smul_right]
    linarith [hscore, hgram]
  have h1_eq : (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |(Θ + (√(n : ℝ))⁻¹ • ζ) r i j|) -
      (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |Θ r i j|) =
      ∑ k : Fin t × Fin s, (‖WithLp.toLp 1 (tubeLin t s m Θ k +
        (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ - ‖WithLp.toLp 1 (tubeLin t s m Θ k)‖) := by
    have hswap (A : MultiTensor t s m) :
        (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |A r i j|) =
          ∑ k : Fin t × Fin s, ‖WithLp.toLp 1 (tubeLin t s m A k)‖ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.norm_eq_of_L1]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [tubeLin_apply, Real.norm_eq_abs]
    rw [hswap (Θ + (√(n : ℝ))⁻¹ • ζ), hswap Θ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [tubeLin_apply, taskTube_add, taskTube_smul]
  have h2_eq : (∑ i : Fin t, ∑ j : Fin s, ‖taskTube (Θ + (√(n : ℝ))⁻¹ • ζ) i j‖) -
      (∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖) =
      ∑ k : Fin t × Fin s, (‖WithLp.toLp 2 (tubeLin t s m Θ k +
        (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ - ‖WithLp.toLp 2 (tubeLin t s m Θ k)‖) := by
    rw [Fintype.sum_prod_type (f := fun k : Fin t × Fin s ↦
      ‖WithLp.toLp 2 (tubeLin t s m Θ k + (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ -
        ‖WithLp.toLp 2 (tubeLin t s m Θ k)‖),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : taskTube (Θ + (√(n : ℝ))⁻¹ • ζ) i j =
        WithLp.toLp 2 (tubeLin t s m Θ (i, j) + (√(n : ℝ))⁻¹ • tubeLin t s m ζ (i, j)) := by
      ext r; simp [taskTube_add, taskTube_smul, tubeLin_apply]
    have h0 : taskTube Θ i j = WithLp.toLp 2 (tubeLin t s m Θ (i, j)) := by
      ext r; simp [tubeLin_apply]
    rw [heq, h0]
  have ht_eq : (∑ r : Fin m, ∑ i : Fin (t - 1),
        ‖WithLp.toLp p (tempDiffRow ((Θ + (√(n : ℝ))⁻¹ • ζ) r) i)‖) -
      (∑ r : Fin m, ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow (Θ r) i)‖) =
      ∑ k : Fin m × Fin (t - 1), (‖WithLp.toLp p (tempDiffLin t s m Θ k +
        (√(n : ℝ))⁻¹ • tempDiffLin t s m ζ k)‖ -
        ‖WithLp.toLp p (tempDiffLin t s m Θ k)‖) := by
    rw [Fintype.sum_prod_type (f := fun k : Fin m × Fin (t - 1) ↦
      ‖WithLp.toLp p (tempDiffLin t s m Θ k + (√(n : ℝ))⁻¹ • tempDiffLin t s m ζ k)‖ -
        ‖WithLp.toLp p (tempDiffLin t s m Θ k)‖),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [tempDiffLin_apply, PiLp.add_apply, PiLp.smul_apply, tempDiffRow_add, tempDiffRow_smul]
  have hg_eq : (∑ r : Fin m, ∑ e : SpatialEdge G,
        w e * ‖WithLp.toLp q (spatialDiffCol ((Θ + (√(n : ℝ))⁻¹ • ζ) r) e.1.1 e.1.2)‖) -
      (∑ r : Fin m, ∑ e : SpatialEdge G,
        w e * ‖WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2)‖) =
      ∑ k : Fin m × SpatialEdge G, w k.2 * (‖WithLp.toLp q (spatialDiffLin t m G Θ k +
        (√(n : ℝ))⁻¹ • spatialDiffLin t m G ζ k)‖ -
        ‖WithLp.toLp q (spatialDiffLin t m G Θ k)‖) := by
    rw [Fintype.sum_prod_type (f := fun k : Fin m × SpatialEdge G ↦
      w k.2 * (‖WithLp.toLp q (spatialDiffLin t m G Θ k +
        (√(n : ℝ))⁻¹ • spatialDiffLin t m G ζ k)‖ -
        ‖WithLp.toLp q (spatialDiffLin t m G Θ k)‖)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [spatialDiffLin_apply, PiLp.add_apply, PiLp.smul_apply, spatialDiffCol_add,
      spatialDiffCol_smul, mul_sub]
  have hlim_t : (∑ r : Fin m, ∑ i : Fin (t - 1),
        lpNormDirDeriv p (tempDiffRow (Θ r) i) (tempDiffRow (ζ r) i)) =
      ∑ k : Fin m × Fin (t - 1), lpNormDirDeriv p (tempDiffLin t s m Θ k)
        (tempDiffLin t s m ζ k) := by rw [Fintype.sum_prod_type]; simp only [tempDiffLin_apply]
  have hlim_g : (∑ r : Fin m, ∑ e : SpatialEdge G,
        w e * lpNormDirDeriv q (spatialDiffCol (Θ r) e.1.1 e.1.2)
          (spatialDiffCol (ζ r) e.1.1 e.1.2)) =
      ∑ k : Fin m × SpatialEdge G, w k.2 * lpNormDirDeriv q (spatialDiffLin t m G Θ k)
        (spatialDiffLin t m G ζ k) := by
    rw [Fintype.sum_prod_type]; simp only [spatialDiffLin_apply]
  have hlim_k (α : ℝ≥0∞) : (∑ i : Fin t, ∑ j : Fin s,
        lpNormDirDeriv α (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp) =
      ∑ k : Fin t × Fin s, lpNormDirDeriv α (tubeLin t s m Θ k) (tubeLin t s m ζ k) := by
    rw [Fintype.sum_prod_type]; simp only [tubeLin_apply]
  have hq_diff : (∑ r : Fin m, 1 / 2 * (⟪ζ r, empGramOp X n (ζ r)⟫_ℝ -
        2 * ⟪ζ r, scoreFluctuation X ε n ω r⟫_ℝ)) -
      (∑ r : Fin m, 1 / 2 * (⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, scoreFluctuation X ε n ω r⟫_ℝ)) =
      ∑ r : Fin m, 1 / 2 * ⟪ζ r, empGramOp X n (ζ r) - M (ζ r)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sub_right]; ring
  have hfn_split : scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ
        (lam1 n) (lam2 n) (lamt n) (lamg n) ζ =
      (∑ r : Fin m, 1 / 2 * (⟪ζ r, empGramOp X n (ζ r)⟫_ℝ -
          2 * ⟪ζ r, scoreFluctuation X ε n ω r⟫_ℝ)) +
        lamt n * ∑ k : Fin m × Fin (t - 1), (‖WithLp.toLp p (tempDiffLin t s m Θ k +
          (√(n : ℝ))⁻¹ • tempDiffLin t s m ζ k)‖ -
          ‖WithLp.toLp p (tempDiffLin t s m Θ k)‖) +
        lamg n * ∑ k : Fin m × SpatialEdge G, w k.2 * (‖WithLp.toLp q (spatialDiffLin t m G Θ k +
          (√(n : ℝ))⁻¹ • spatialDiffLin t m G ζ k)‖ -
          ‖WithLp.toLp q (spatialDiffLin t m G Θ k)‖) +
        lam1 n * ∑ k : Fin t × Fin s, (‖WithLp.toLp 1 (tubeLin t s m Θ k +
          (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ - ‖WithLp.toLp 1 (tubeLin t s m Θ k)‖) +
        lam2 n * ∑ k : Fin t × Fin s, (‖WithLp.toLp 2 (tubeLin t s m Θ k +
          (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ - ‖WithLp.toLp 2 (tubeLin t s m Θ k)‖) := by
    simp only [scaledObjDiff, multiGgflObj_def, ggflObj_def]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdata_sum :
        1 / 2 * (∑ r : Fin m, ‖synthResponses X Θ ε n ω r -
            predOp (prefixPredictors X n) ((Θ + (√(n : ℝ))⁻¹ • ζ) r)‖ ^ 2) -
        1 / 2 * (∑ r : Fin m, ‖synthResponses X Θ ε n ω r -
            predOp (prefixPredictors X n) (Θ r)‖ ^ 2) =
        ∑ r : Fin m, 1 / 2 * (⟪ζ r, empGramOp X n (ζ r)⟫_ℝ -
          2 * ⟪ζ r, scoreFluctuation X ε n ω r⟫_ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ hdata r
    rw [← Finset.mul_sum] at hdata_sum
    have hl1 : lam1 n * (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s,
          |(Θ + (√(n : ℝ))⁻¹ • ζ) r i j|) -
        lam1 n * (∑ r : Fin m, ∑ i : Fin t, ∑ j : Fin s, |Θ r i j|) =
        lam1 n * ∑ k : Fin t × Fin s, (‖WithLp.toLp 1 (tubeLin t s m Θ k +
          (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ - ‖WithLp.toLp 1 (tubeLin t s m Θ k)‖) := by
      rw [← mul_sub, h1_eq]
    have hl2 : lam2 n * (∑ i : Fin t, ∑ j : Fin s, ‖taskTube (Θ + (√(n : ℝ))⁻¹ • ζ) i j‖) -
        lam2 n * (∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖) =
        lam2 n * ∑ k : Fin t × Fin s, (‖WithLp.toLp 2 (tubeLin t s m Θ k +
          (√(n : ℝ))⁻¹ • tubeLin t s m ζ k)‖ - ‖WithLp.toLp 2 (tubeLin t s m Θ k)‖) := by
      rw [← mul_sub, h2_eq]
    have hlt : lamt n * (∑ r : Fin m, ∑ i : Fin (t - 1),
          ‖WithLp.toLp p (tempDiffRow ((Θ + (√(n : ℝ))⁻¹ • ζ) r) i)‖) -
        lamt n * (∑ r : Fin m, ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow (Θ r) i)‖) =
        lamt n * ∑ k : Fin m × Fin (t - 1), (‖WithLp.toLp p (tempDiffLin t s m Θ k +
          (√(n : ℝ))⁻¹ • tempDiffLin t s m ζ k)‖ -
          ‖WithLp.toLp p (tempDiffLin t s m Θ k)‖) := by
      rw [← mul_sub, ht_eq]
    have hlg : lamg n * (∑ r : Fin m, ∑ e : SpatialEdge G,
          w e * ‖WithLp.toLp q (spatialDiffCol ((Θ + (√(n : ℝ))⁻¹ • ζ) r) e.1.1 e.1.2)‖) -
        lamg n * (∑ r : Fin m, ∑ e : SpatialEdge G,
          w e * ‖WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2)‖) =
        lamg n * ∑ k : Fin m × SpatialEdge G, w k.2 * (‖WithLp.toLp q (spatialDiffLin t m G Θ k +
          (√(n : ℝ))⁻¹ • spatialDiffLin t m G ζ k)‖ -
          ‖WithLp.toLp q (spatialDiffLin t m G Θ k)‖) := by
      rw [← mul_sub, hg_eq]
    linarith [hdata_sum, hl1, hl2, hlt, hlg]
  rw [hfn_split]
  simp only [limitObj_def, hlim_t, hlim_g, hlim_k 1, hlim_k 2, objRemainder, weightedDirDerivRem,
    one_mul]
  linarith [hq_diff]

private lemma tendsto_objRemainder_pointwise {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) (Θ : MultiTensor t s m)
    {lam1 lam2 lamt lamg : ℕ → ℝ} {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam1 : Tendsto (fun n : ℕ ↦ lam1 n / √(n : ℝ)) atTop (𝓝 lam10))
    (hlam2 : Tendsto (fun n : ℕ ↦ lam2 n / √(n : ℝ)) atTop (𝓝 lam20))
    (hlamt : Tendsto (fun n : ℕ ↦ lamt n / √(n : ℝ)) atTop (𝓝 lamt0))
    (hlamg : Tendsto (fun n : ℕ ↦ lamg n / √(n : ℝ)) atTop (𝓝 lamg0))
    (ζ : MultiTensor t s m) :
    Tendsto (fun n : ℕ ↦
      objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ)
      atTop (𝓝 0) := by
  have hquad : Tendsto (fun n : ℕ ↦
      ∑ r : Fin m, 1 / 2 * ⟪ζ r, empGramOp X n (ζ r) - M (ζ r)⟫_ℝ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        ∑ r : Fin m, 1 / 2 * ⟪ζ r, empGramOp X n (ζ r) - M (ζ r)⟫_ℝ) atTop
        (𝓝 (∑ r : Fin m, 1 / 2 * ⟪ζ r, M (ζ r) - M (ζ r)⟫_ℝ)) := by
      refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
      exact (continuous_const.mul (continuous_const.inner
        ((continuous_eval_const (ζ r)).sub continuous_const))).tendsto M |>.comp hX.2
    simpa only [sub_self, inner_zero_right, mul_zero, Finset.sum_const_zero] using hsum
  have ht := tendsto_weightedDirDerivRem_zero p (tempDiffLin t s m) (fun _ ↦ 1) Θ hlamt ζ
  have hg := tendsto_weightedDirDerivRem_zero q (spatialDiffLin t m G) (fun k ↦ w k.2) Θ hlamg ζ
  have h1 := tendsto_weightedDirDerivRem_zero 1 (tubeLin t s m) (fun _ ↦ 1) Θ hlam1 ζ
  have h2 := tendsto_weightedDirDerivRem_zero 2 (tubeLin t s m) (fun _ ↦ 1) Θ hlam2 ζ
  simpa only [objRemainder, add_zero] using (((hquad.add ht).add hg).add h1).add h2

private lemma eventually_lipschitz_objRemainder {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) (Θ : MultiTensor t s m)
    {lam1 lam2 lamt lamg : ℕ → ℝ} {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam1 : Tendsto (fun n : ℕ ↦ lam1 n / √(n : ℝ)) atTop (𝓝 lam10))
    (hlam2 : Tendsto (fun n : ℕ ↦ lam2 n / √(n : ℝ)) atTop (𝓝 lam20))
    (hlamt : Tendsto (fun n : ℕ ↦ lamt n / √(n : ℝ)) atTop (𝓝 lamt0))
    (hlamg : Tendsto (fun n : ℕ ↦ lamg n / √(n : ℝ)) atTop (𝓝 lamg0))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ ζ₁ ∈ Metric.closedBall (0 : MultiTensor t s m) R,
      ∀ ζ₂ ∈ Metric.closedBall (0 : MultiTensor t s m) R,
        |objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₁ -
          objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₂| ≤
          L * dist ζ₁ ζ₂ := by
  let Ct := (|lamt0| + 1 + |lamt0|) * (∑ _ : Fin m × Fin (t - 1), (1 : ℝ)) * ((s : ℝ) * 2)
  let Cg := (|lamg0| + 1 + |lamg0|) * (∑ k : Fin m × SpatialEdge G, |w k.2|) * ((t : ℝ) * 2)
  let C1 := (|lam10| + 1 + |lam10|) * (∑ _ : Fin t × Fin s, (1 : ℝ)) * ((m : ℝ) * 1)
  let C2 := (|lam20| + 1 + |lam20|) * (∑ _ : Fin t × Fin s, (1 : ℝ)) * ((m : ℝ) * 1)
  let L : ℝ := (m : ℝ) * R + Ct + Cg + C1 + C2 + 1
  refine ⟨L, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_order.mp (tendsto_empGramOpDiff_zero hX)).2 1 zero_lt_one).mono fun _ h ↦ h.le,
    ((tendsto_order.mp hlamt.abs).2 (|lamt0| + 1) (by linarith)).mono fun _ h ↦ h.le,
    ((tendsto_order.mp hlamg.abs).2 (|lamg0| + 1) (by linarith)).mono fun _ h ↦ h.le,
    ((tendsto_order.mp hlam1.abs).2 (|lam10| + 1) (by linarith)).mono fun _ h ↦ h.le,
    ((tendsto_order.mp hlam2.abs).2 (|lam20| + 1) (by linarith)).mono fun _ h ↦ h.le] with
    n hn hop_n hbt_n hbg_n hb1_n hb2_n ζ₁ hζ₁ ζ₂ hζ₂
  have hζ₁_norm : ‖ζ₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ₁
  have hζ₂_norm : ‖ζ₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ₂
  have hq : |∑ r : Fin m, 1 / 2 * ⟪ζ₁ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ -
      ∑ r : Fin m, 1 / 2 * ⟪ζ₂ r, empGramOp X n (ζ₂ r) - M (ζ₂ r)⟫_ℝ| ≤
      (m : ℝ) * R * ‖ζ₁ - ζ₂‖ := by
    rw [← Finset.sum_sub_distrib]
    have hslice (r : Fin m) :
        |1 / 2 * ⟪ζ₁ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ -
          1 / 2 * ⟪ζ₂ r, empGramOp X n (ζ₂ r) - M (ζ₂ r)⟫_ℝ| ≤ R * ‖ζ₁ - ζ₂‖ := by
      have hfac : 1 / 2 * ⟪ζ₁ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ -
          1 / 2 * ⟪ζ₂ r, empGramOp X n (ζ₂ r) - M (ζ₂ r)⟫_ℝ =
          1 / 2 * (⟪ζ₁ r - ζ₂ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ +
            ⟪ζ₂ r, empGramOp X n (ζ₁ r - ζ₂ r) - M (ζ₁ r - ζ₂ r)⟫_ℝ) := by
        simp only [inner_sub_left, inner_sub_right, map_sub]
        have he1 : ⟪ζ₂ r, empGramOp X n (ζ₁ r)⟫_ℝ = ⟪ζ₁ r, empGramOp X n (ζ₂ r)⟫_ℝ := by
          rw [real_inner_comm, inner_empGramOp_eq]
        have he2 : ⟪ζ₂ r, M (ζ₁ r)⟫_ℝ = ⟪ζ₁ r, M (ζ₂ r)⟫_ℝ := by
          rw [real_inner_comm]; exact (isPosDefSelfAdjOp_iff.mp hX.1).1 (ζ₁ r) (ζ₂ r)
        linarith
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have h1 : empGramOpDiff X M n * ‖ζ₁ r - ζ₂ r‖ * ‖ζ₁ r‖ ≤ 1 * ‖ζ₁ - ζ₂‖ * R := mul_le_mul
        (mul_le_mul hop_n (PiLp.norm_apply_le (ζ₁ - ζ₂) r) (norm_nonneg _) zero_le_one)
        ((PiLp.norm_apply_le ζ₁ r).trans hζ₁_norm) (norm_nonneg _)
        (mul_nonneg zero_le_one (norm_nonneg (ζ₁ - ζ₂)))
      have h2 : empGramOpDiff X M n * ‖ζ₂ r‖ * ‖ζ₁ r - ζ₂ r‖ ≤ 1 * R * ‖ζ₁ - ζ₂‖ := mul_le_mul
        (mul_le_mul hop_n ((PiLp.norm_apply_le ζ₂ r).trans hζ₂_norm) (norm_nonneg _) zero_le_one)
        (PiLp.norm_apply_le (ζ₁ - ζ₂) r) (norm_nonneg _) (mul_nonneg zero_le_one hR)
      calc 1 / 2 * |⟪ζ₁ r - ζ₂ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ +
            ⟪ζ₂ r, empGramOp X n (ζ₁ r - ζ₂ r) - M (ζ₁ r - ζ₂ r)⟫_ℝ|
          ≤ 1 / 2 * (|⟪ζ₁ r - ζ₂ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ| +
              |⟪ζ₂ r, empGramOp X n (ζ₁ r - ζ₂ r) - M (ζ₁ r - ζ₂ r)⟫_ℝ|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ ≤ 1 / 2 * (1 * ‖ζ₁ - ζ₂‖ * R + 1 * R * ‖ζ₁ - ζ₂‖) := by
            linarith [abs_inner_empGramOp_sub_le X M n (ζ₁ r - ζ₂ r) (ζ₁ r),
              abs_inner_empGramOp_sub_le X M n (ζ₂ r) (ζ₁ r - ζ₂ r)]
        _ = R * ‖ζ₁ - ζ₂‖ := by ring
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hslice r).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hct : (|lamt n / √(n : ℝ)| + |lamt0|) * (∑ _ : Fin m × Fin (t - 1), |(1 : ℝ)|) *
      ((Fintype.card (Fin s) : ℝ) * 2) ≤ Ct := by
    dsimp [Ct]; simp only [abs_one, Fintype.card_fin]; gcongr
  have hcg : (|lamg n / √(n : ℝ)| + |lamg0|) * (∑ k : Fin m × SpatialEdge G, |w k.2|) *
      ((Fintype.card (Fin t) : ℝ) * 2) ≤ Cg := by
    dsimp [Cg]; simp only [Fintype.card_fin]; gcongr
  have hc1 : (|lam1 n / √(n : ℝ)| + |lam10|) * (∑ _ : Fin t × Fin s, |(1 : ℝ)|) *
      ((Fintype.card (Fin m) : ℝ) * 1) ≤ C1 := by
    dsimp [C1]; simp only [abs_one, Fintype.card_fin]; gcongr
  have hc2 : (|lam2 n / √(n : ℝ)| + |lam20|) * (∑ _ : Fin t × Fin s, |(1 : ℝ)|) *
      ((Fintype.card (Fin m) : ℝ) * 1) ≤ C2 := by
    dsimp [C2]; simp only [abs_one, Fintype.card_fin]; gcongr
  have ht := (weightedDirDerivRem_sub_abs_le p (tempDiffLin t s m) norm_tempDiffLin_le (fun _ ↦ 1) Θ
    lamt lamt0 hn ζ₁ ζ₂).trans (mul_le_mul_of_nonneg_right hct (norm_nonneg _))
  have hg := (weightedDirDerivRem_sub_abs_le q (spatialDiffLin t m G) norm_spatialDiffLin_le
    (fun k ↦ w k.2) Θ lamg lamg0 hn ζ₁ ζ₂).trans (mul_le_mul_of_nonneg_right hcg (norm_nonneg _))
  have h1 := (weightedDirDerivRem_sub_abs_le 1 (tubeLin t s m) norm_tubeLin_le (fun _ ↦ 1) Θ
    lam1 lam10 hn ζ₁ ζ₂).trans (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
  have h2 := (weightedDirDerivRem_sub_abs_le 2 (tubeLin t s m) norm_tubeLin_le (fun _ ↦ 1) Θ
    lam2 lam20 hn ζ₁ ζ₂).trans (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
  have hrew : objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₁ -
      objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₂ =
      (∑ r, 1 / 2 * ⟪ζ₁ r, empGramOp X n (ζ₁ r) - M (ζ₁ r)⟫_ℝ -
        ∑ r, 1 / 2 * ⟪ζ₂ r, empGramOp X n (ζ₂ r) - M (ζ₂ r)⟫_ℝ) +
      (weightedDirDerivRem p (tempDiffLin t s m) (fun _ ↦ 1) Θ lamt lamt0 n ζ₁ -
        weightedDirDerivRem p (tempDiffLin t s m) (fun _ ↦ 1) Θ lamt lamt0 n ζ₂) +
      (weightedDirDerivRem q (spatialDiffLin t m G) (fun k ↦ w k.2) Θ lamg lamg0 n ζ₁ -
        weightedDirDerivRem q (spatialDiffLin t m G) (fun k ↦ w k.2) Θ lamg lamg0 n ζ₂) +
      (weightedDirDerivRem 1 (tubeLin t s m) (fun _ ↦ 1) Θ lam1 lam10 n ζ₁ -
        weightedDirDerivRem 1 (tubeLin t s m) (fun _ ↦ 1) Θ lam1 lam10 n ζ₂) +
      (weightedDirDerivRem 2 (tubeLin t s m) (fun _ ↦ 1) Θ lam2 lam20 n ζ₁ -
        weightedDirDerivRem 2 (tubeLin t s m) (fun _ ↦ 1) Θ lam2 lam20 n ζ₂) := by
    dsimp only [objRemainder]; ring
  rw [hrew, dist_eq_norm]
  have habs := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq ht)) hg)) h1)) h2)
  have hle_L : ((m : ℝ) * R + Ct + Cg + C1 + C2) * ‖ζ₁ - ζ₂‖ ≤ L * ‖ζ₁ - ζ₂‖ :=
    mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
  linarith

private lemma tendsto_uniform_objRemainder_closedBall {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) (Θ : MultiTensor t s m)
    {lam1 lam2 lamt lamg : ℕ → ℝ} {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam1 : Tendsto (fun n : ℕ ↦ lam1 n / √(n : ℝ)) atTop (𝓝 lam10))
    (hlam2 : Tendsto (fun n : ℕ ↦ lam2 n / √(n : ℝ)) atTop (𝓝 lam20))
    (hlamt : Tendsto (fun n : ℕ ↦ lamt n / √(n : ℝ)) atTop (𝓝 lamt0))
    (hlamg : Tendsto (fun n : ℕ ↦ lamg n / √(n : ℝ)) atTop (𝓝 lamg0))
    {R γ : ℝ} (hR : 0 ≤ R) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ ζ ∈ Metric.closedBall (0 : MultiTensor t s m) R,
      |objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ| < γ := by
  obtain ⟨L, hL_pos, hLip⟩ := eventually_lipschitz_objRemainder p q G w hX Θ
    hlam1 hlam2 hlamt hlamg hR
  obtain ⟨S, hS_cov⟩ := (isCompact_closedBall_multiTensor (t := t) (s := s) (m := m)
    R).elim_finite_subcover (fun ζ₀ : Metric.closedBall (0 : MultiTensor t s m) R ↦
      Metric.ball ζ₀.1 (γ / (3 * L))) (fun _ ↦ Metric.isOpen_ball)
    (fun ζ hζ ↦ Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Metric.mem_ball_self (by positivity)⟩)
  have hS_pt : ∀ᶠ n : ℕ in atTop, ∀ ζ₀ ∈ S,
      |objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₀.1| < γ / 3 := by
    rw [eventually_all_finset]; intro ζ₀ _
    exact ((tendsto_objRemainder_pointwise p q G w hX Θ hlam1 hlam2 hlamt hlamg
      ζ₀.1).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < γ / 3))).mono fun _ h ↦
        by simpa [Metric.mem_ball, Real.dist_eq] using h
  filter_upwards [hLip, hS_pt] with n hnLip hnS ζ hζ
  obtain ⟨ζ₀, hζ₀S, hζ_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hζ)
  have h1 : L * dist ζ ζ₀.1 < γ / 3 := (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hζ_ball)
    hL_pos).trans_eq (by field_simp [hL_pos.ne'])
  have hadd := abs_add_le
    (objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ -
      objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₀.1)
    (objRemainder p q G w X M Θ lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0 n ζ₀.1)
  rw [sub_add_cancel] at hadd
  linarith [hnLip ζ hζ ζ₀.1 ζ₀.2, hnS ζ₀ hζ₀S]

private lemma continuous_tensorVecEquiv {t s m : ℕ} :
    Continuous (fun Θ : MultiTensor t s m ↦ tensorVecEquiv t s m Θ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin t × Fin s ↦ ℝ)).comp
    (continuous_pi fun ⟨r, i, j⟩ ↦ (PiLp.continuous_apply 2 _ r).matrix_elem i j)

private lemma continuous_tensorVecEquiv_symm {t s m : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin m × Fin t × Fin s) ↦
      (tensorVecEquiv t s m).symm v) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ Matrix (Fin t) (Fin s) ℝ)).comp ?_
  rw [continuous_pi_iff]; intro r
  change Continuous (fun v : EuclideanSpace ℝ (Fin m × Fin t × Fin s) ↦ fun i j ↦ v (r, i, j))
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (r, i, j)

/-- **Theorem 1**: under Assumptions 1 and 2, if
`λ_i(n) / √n → λ_{i,0}` for nonnegative parameters `λ_i(n)` and edge weights `w`, then
`√n • (Θ̂_n - Θ)` converges in distribution to `limitArgmin ... ((tensorVecEquiv t s m).symm Ξ)`. -/
theorem tendstoInDistribution_sqrt_mul_ggflEstimator_sub {t s m : ℕ}
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ} {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (Θ : MultiTensor t s m)
    {lam1 lam2 lamt lamg : ℕ → ℝ} {lam10 lam20 lamt0 lamg0 : ℝ}
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m × Fin t × Fin s)}
    (hε : IsIIDNoise P₀ ε Sigma_eps) (hX : IsDesignRegular X M) (hw : ∀ e, 0 ≤ w e)
    (hlam1_nn : ∀ n, 0 ≤ lam1 n) (hlam2_nn : ∀ n, 0 ≤ lam2 n)
    (hlamt_nn : ∀ n, 0 ≤ lamt n) (hlamg_nn : ∀ n, 0 ≤ lamg n)
    (hlam1 : Tendsto (fun n : ℕ ↦ lam1 n / √(n : ℝ)) atTop (𝓝 lam10))
    (hlam2 : Tendsto (fun n : ℕ ↦ lam2 n / √(n : ℝ)) atTop (𝓝 lam20))
    (hlamt : Tendsto (fun n : ℕ ↦ lamt n / √(n : ℝ)) atTop (𝓝 lamt0))
    (hlamg : Tendsto (fun n : ℕ ↦ lamg n / √(n : ℝ)) atTop (𝓝 lamg0))
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ggflEstimator p q G w
      (prefixPredictors X n) (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ))
      atTop (fun ω' ↦ limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0
        ((tensorVecEquiv t s m).symm (Ξ ω'))) (fun _ ↦ P₀) P' := by
  have h10 := ge_of_tendsto hlam1 (Eventually.of_forall fun n ↦
    div_nonneg (hlam1_nn n) (Real.sqrt_nonneg _))
  have h20 := ge_of_tendsto hlam2 (Eventually.of_forall fun n ↦
    div_nonneg (hlam2_nn n) (Real.sqrt_nonneg _))
  have ht0 := ge_of_tendsto hlamt (Eventually.of_forall fun n ↦
    div_nonneg (hlamt_nn n) (Real.sqrt_nonneg _))
  have hg0 := ge_of_tendsto hlamg (Eventually.of_forall fun n ↦
    div_nonneg (hlamg_nn n) (Real.sqrt_nonneg _))
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_inner_of_isPosDef hX.1
  let e := tensorVecEquiv t s m
  let Ξ_vec : ℕ → Ω → EuclideanSpace ℝ (Fin m × Fin t × Fin s) :=
    fun n ω ↦ e (scoreFluctuation X ε n ω)
  have hΞ_vec := tendstoInDistribution_scoreFluctuation hε hX hΞ
  let g_vec : EuclideanSpace ℝ (Fin m × Fin t × Fin s) →
      EuclideanSpace ℝ (Fin m × Fin t × Fin s) :=
    fun v ↦ e (limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 (e.symm v))
  have hg_cont : Continuous g_vec := continuous_tensorVecEquiv.comp
    ((continuous_limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0).comp
      continuous_tensorVecEquiv_symm)
  let ζ_star : ℕ → Ω → MultiTensor t s m :=
    fun n ω ↦ limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 (scoreFluctuation X ε n ω)
  have hζ_star_vec : TendstoInDistribution (fun n ω ↦ e (ζ_star n ω)) atTop
      (fun ω' ↦ g_vec (Ξ ω')) (fun _ ↦ P₀) P' := by
    have hc := hΞ_vec.continuous_comp hg_cont
    dsimp only [Function.comp_def] at hc
    rwa [show (fun n ω ↦ g_vec (tensorVecEquiv t s m (scoreFluctuation X ε n ω))) =
      fun n ω ↦ e (ζ_star n ω) from funext fun n ↦ funext fun ω ↦ by
        simp only [g_vec, ζ_star, e, LinearIsometryEquiv.symm_apply_apply]] at hc
  let ζ_hat : ℕ → Ω → MultiTensor t s m := fun n ω ↦ √(n : ℝ) • (ggflEstimator p q G w
    (prefixPredictors X n) (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ)
  have hζ_hat_vec_meas (n : ℕ) : AEMeasurable (fun ω ↦ e (ζ_hat n ω)) P₀ := by
    have hest := (measurable_ggflEstimator p q G w (prefixPredictors X n) (lam1 n) (lam2 n)
      (lamt n) (lamg n)).comp_aemeasurable (aemeasurable_synthResponses X Θ
        (fun k ↦ (hε.2.1 k).aemeasurable_fst) n)
    have hsub := (continuous_tensorVecEquiv.measurable.comp_aemeasurable hest).sub
      (aemeasurable_const : AEMeasurable (fun _ ↦ e Θ) P₀)
    have heq : (fun ω ↦ e (ζ_hat n ω)) = fun ω ↦ √(n : ℝ) • (e (ggflEstimator p q G w
        (prefixPredictors X n) (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n)) -
        e Θ) := by ext ω; simp [ζ_hat, e, map_smul, map_sub]
    rw [heq]; exact hsub.const_smul (√(n : ℝ))
  have hvec_clt := tendstoInDistribution_of_tendsto_measure_dist_ge hζ_star_vec hζ_hat_vec_meas
    fun δ hδ ↦ by
      rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨K₁, hK₁_ge, hK₁_ev⟩ := hΞ_vec.exists_eventually_measureReal_norm_ge_lt hη
      let R : ℝ := ‖limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 0‖ + c⁻¹ * K₁ + δ + 1
      have hR_nn : 0 ≤ R := by positivity
      filter_upwards [eventually_ge_atTop 1, eventually_injective_predOp_of_isDesignRegular hX,
        hK₁_ev, tendsto_uniform_objRemainder_closedBall p q G w hX Θ hlam1 hlam2 hlamt hlamg
          hR_nn (by positivity : 0 < (c / 2) * δ ^ 2 / 3)] with
        n hn hinj_n hK₁_n hunif_n
      have hsub : {ω : Ω | δ ≤ dist (e (ζ_hat n ω)) (e (ζ_star n ω))} ⊆
          {ω : Ω | K₁ ≤ ‖Ξ_vec n ω‖} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        by_contra hlt_K
        have hΞ_lt : ‖scoreFluctuation X ε n ω‖ < K₁ := by
          simpa [Ξ_vec, e.norm_map] using not_le.mp hlt_K
        have hstar_le : ‖ζ_star n ω‖ ≤ R - δ - 1 := by
          have hlip := (lipschitzWith_limitArgmin p q G w hX.1 Θ hc_pos hbound h10 h20 ht0 hg0
            hw).dist_le_mul (scoreFluctuation X ε n ω) 0
          have hdist : ‖ζ_star n ω - limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 0‖ ≤
              c⁻¹ * ‖scoreFluctuation X ε n ω‖ := by
            simpa [ζ_star, dist_eq_norm, NNReal.coe_mk] using hlip
          have htri : ‖ζ_star n ω‖ ≤ ‖limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 0‖ +
              c⁻¹ * ‖scoreFluctuation X ε n ω‖ := by
            calc ‖ζ_star n ω‖ = ‖(ζ_star n ω - limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 0) +
                  limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 0‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
              _ ≤ _ := by linarith
          have hmul := mul_le_mul_of_nonneg_left hΞ_lt.le (inv_nonneg.mpr hc_pos.le)
          dsimp [R]; linarith
        have hstar_ball : ζ_star n ω ∈ Metric.closedBall (0 : MultiTensor t s m) R := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have hhat_ge : δ ≤ ‖ζ_hat n ω - ζ_star n ω‖ := by
          rwa [show dist (e (ζ_hat n ω)) (e (ζ_star n ω)) = ‖ζ_hat n ω - ζ_star n ω‖ by
            rw [dist_eq_norm, ← map_sub, e.norm_map]] at hω
        have hhat_pos : 0 < ‖ζ_hat n ω - ζ_star n ω‖ := hδ.trans_le hhat_ge
        let u : ℝ := δ / ‖ζ_hat n ω - ζ_star n ω‖
        have hu0 : 0 < u := div_pos hδ hhat_pos
        have hu1 : u ≤ 1 := (div_le_one hhat_pos).mpr hhat_ge
        let ζ_b : MultiTensor t s m := (1 - u) • ζ_star n ω + u • ζ_hat n ω
        have hζ_b_norm : ‖ζ_b - ζ_star n ω‖ = δ := by
          rw [show ζ_b - ζ_star n ω = u • (ζ_hat n ω - ζ_star n ω) by dsimp [ζ_b]; module,
            norm_smul, Real.norm_of_nonneg hu0.le]
          dsimp [u]; field_simp [hhat_pos.ne']
        have hζ_b_ball : ζ_b ∈ Metric.closedBall (0 : MultiTensor t s m) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖ζ_b‖ = ‖(ζ_b - ζ_star n ω) + ζ_star n ω‖ := by abel_nf
            _ ≤ ‖ζ_b - ζ_star n ω‖ + ‖ζ_star n ω‖ := norm_add_le _ _
            _ ≤ R := by linarith
        have hhat_min : IsMinOn (scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ
            (lam1 n) (lam2 n) (lamt n) (lamg n)) Set.univ (ζ_hat n ω) := fun ζ _ ↦ by
          have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          have hback : Θ + (√(n : ℝ))⁻¹ • ζ_hat n ω = ggflEstimator p q G w (prefixPredictors X n)
              (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) := by
            dsimp [ζ_hat]; rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]; abel
          have hmin := (ggflEstimator_isMinOn p q G w (prefixPredictors X n) hinj_n
            (synthResponses X Θ ε n ω) (hlam1_nn n) (hlam2_nn n) (hlamt_nn n) (hlamg_nn n) hw)
            (Set.mem_univ (Θ + (√(n : ℝ))⁻¹ • ζ))
          change multiGgflObj p q G w (prefixPredictors X n) (synthResponses X Θ ε n ω)
              (lam1 n) (lam2 n) (lamt n) (lamg n) (ggflEstimator p q G w (prefixPredictors X n)
                (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n)) ≤
            multiGgflObj p q G w (prefixPredictors X n) (synthResponses X Θ ε n ω)
              (lam1 n) (lam2 n) (lamt n) (lamg n) (Θ + (√(n : ℝ))⁻¹ • ζ) at hmin
          dsimp [scaledObjDiff]; rw [hback]; linarith
        have hconv_Fn := (convexOn_scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ
          (hlam1_nn n) (hlam2_nn n) (hlamt_nn n) (hlamg_nn n) hw).2
          (Set.mem_univ (ζ_star n ω)) (Set.mem_univ (ζ_hat n ω)) (sub_nonneg.mpr hu1) hu0.le
          (by ring)
        have hle_Fn : scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ (lam1 n) (lam2 n)
            (lamt n) (lamg n) ζ_b ≤ scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ
            (lam1 n) (lam2 n) (lamt n) (lamg n) (ζ_star n ω) := by
          have hmin_le := hhat_min (Set.mem_univ (ζ_star n ω))
          simp only [smul_eq_mul] at hconv_Fn
          change scaledObjDiff p q G w X (synthResponses X Θ ε n ω) Θ (lam1 n) (lam2 n)
            (lamt n) (lamg n) (ζ_hat n ω) ≤ _ at hmin_le
          nlinarith
        have hqg := limitObj_quad_growth p q G w hX.1 Θ hbound h10 h20 ht0 hg0 hw
          (limitArgmin_isMinOn p q G w hX.1 Θ h10 h20 ht0 hg0 hw
            (scoreFluctuation X ε n ω)) ζ_b
        change (c / 2) * ‖ζ_b - ζ_star n ω‖ ^ 2 ≤ limitObj p q G w M Θ lam10 lam20 lamt0 lamg0
          (scoreFluctuation X ε n ω) ζ_b - limitObj p q G w M Θ lam10 lam20 lamt0 lamg0
          (scoreFluctuation X ε n ω) (ζ_star n ω) at hqg
        rw [hζ_b_norm] at hqg
        have hcδ_pos : 0 < (c / 2) * δ ^ 2 := by positivity
        linarith [(abs_lt.mp (hunif_n ζ_b hζ_b_ball)).1,
          (abs_lt.mp (hunif_n (ζ_star n ω) hstar_ball)).2,
          scaledObjDiff_sub_limitObj_eq p q G w X M Θ ε lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0
            hn ω ζ_b,
          scaledObjDiff_sub_limitObj_eq p q G w X M Θ ε lam1 lam2 lamt lamg lam10 lam20 lamt0 lamg0
            hn ω (ζ_star n ω)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono hsub).trans_lt hK₁_n
  have hres := hvec_clt.continuous_comp continuous_tensorVecEquiv_symm
  have h1 : (fun n ω ↦ (tensorVecEquiv t s m).symm (e (ζ_hat n ω))) = ζ_hat :=
    funext fun n ↦ funext fun ω ↦ (tensorVecEquiv t s m).symm_apply_apply _
  have h2 : (fun ω' ↦ (tensorVecEquiv t s m).symm (g_vec (Ξ ω'))) =
      fun ω' ↦ limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0
        ((tensorVecEquiv t s m).symm (Ξ ω')) :=
    funext fun ω' ↦ (tensorVecEquiv t s m).symm_apply_apply _
  dsimp only [Function.comp_def] at hres; rw [h1, h2] at hres; exact hres

/-- Specialization of Theorem 1 to `λ_i(n) = o(√n)`: `√n • (Θ̂_n - Θ)` converges in distribution
to `fun ω' ↦ WithLp.toLp 2 fun r ↦ (posDefEquiv hX.1).symm (((tensorVecEquiv t s m).symm
  (Ξ ω')) r)`. -/
theorem tendstoInDistribution_sqrt_mul_ggflEstimator_sub_zero {t s m : ℕ}
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ} {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (Θ : MultiTensor t s m)
    {lam1 lam2 lamt lamg : ℕ → ℝ} {Ξ : Ω' → EuclideanSpace ℝ (Fin m × Fin t × Fin s)}
    (hε : IsIIDNoise P₀ ε Sigma_eps) (hX : IsDesignRegular X M) (hw : ∀ e, 0 ≤ w e)
    (hlam1_nn : ∀ n, 0 ≤ lam1 n) (hlam2_nn : ∀ n, 0 ≤ lam2 n)
    (hlamt_nn : ∀ n, 0 ≤ lamt n) (hlamg_nn : ∀ n, 0 ≤ lamg n)
    (hlam1 : Tendsto (fun n : ℕ ↦ lam1 n / √(n : ℝ)) atTop (𝓝 0))
    (hlam2 : Tendsto (fun n : ℕ ↦ lam2 n / √(n : ℝ)) atTop (𝓝 0))
    (hlamt : Tendsto (fun n : ℕ ↦ lamt n / √(n : ℝ)) atTop (𝓝 0))
    (hlamg : Tendsto (fun n : ℕ ↦ lamg n / √(n : ℝ)) atTop (𝓝 0))
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ggflEstimator p q G w
      (prefixPredictors X n) (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ))
      atTop (fun ω' ↦ WithLp.toLp 2 (fun r : Fin m ↦
        (posDefEquiv hX.1).symm (((tensorVecEquiv t s m).symm (Ξ ω')) r))) (fun _ ↦ P₀) P' := by
  have hthm := tendstoInDistribution_sqrt_mul_ggflEstimator_sub p q G w Θ hε hX hw hlam1_nn hlam2_nn
    hlamt_nn hlamg_nn hlam1 hlam2 hlamt hlamg hΞ
  rw [show (fun ω' ↦ limitArgmin p q G w M Θ 0 0 0 0 ((tensorVecEquiv t s m).symm (Ξ ω'))) =
    fun ω' ↦ WithLp.toLp 2 (fun r : Fin m ↦ (posDefEquiv hX.1).symm
      (((tensorVecEquiv t s m).symm (Ξ ω')) r)) from
    funext fun _ ↦ limitArgmin_zero p q G w hX.1 Θ hw _] at hthm
  exact hthm

/-- Consistency in probability: under Theorem 1's hypotheses, for every `ε₀ > 0`,
`P₀.real {ω | ε₀ ≤ ‖Θ̂_n - Θ‖} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_norm_sub_ggflEstimator_ge {t s m : ℕ}
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ} {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (Θ : MultiTensor t s m)
    {lam1 lam2 lamt lamg : ℕ → ℝ} {lam10 lam20 lamt0 lamg0 : ℝ}
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m × Fin t × Fin s)}
    (hε : IsIIDNoise P₀ ε Sigma_eps) (hX : IsDesignRegular X M) (hw : ∀ e, 0 ≤ w e)
    (hlam1_nn : ∀ n, 0 ≤ lam1 n) (hlam2_nn : ∀ n, 0 ≤ lam2 n)
    (hlamt_nn : ∀ n, 0 ≤ lamt n) (hlamg_nn : ∀ n, 0 ≤ lamg n)
    (hlam1 : Tendsto (fun n : ℕ ↦ lam1 n / √(n : ℝ)) atTop (𝓝 lam10))
    (hlam2 : Tendsto (fun n : ℕ ↦ lam2 n / √(n : ℝ)) atTop (𝓝 lam20))
    (hlamt : Tendsto (fun n : ℕ ↦ lamt n / √(n : ℝ)) atTop (𝓝 lamt0))
    (hlamg : Tendsto (fun n : ℕ ↦ lamg n / √(n : ℝ)) atTop (𝓝 lamg0))
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P')
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω | ε₀ ≤ ‖ggflEstimator p q G w (prefixPredictors X n)
      (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ‖}) atTop (𝓝 0) := by
  have hthm := (tendstoInDistribution_sqrt_mul_ggflEstimator_sub p q G w Θ hε hX hw hlam1_nn
    hlam2_nn hlamt_nn hlamg_nn hlam1 hlam2 hlamt hlamg hΞ).continuous_comp continuous_tensorVecEquiv
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨K, _, hK_ev⟩ := hthm.exists_eventually_measureReal_norm_ge_lt hη
  filter_upwards [eventually_ge_atTop 1, hK_ev, (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (K / ε₀))] with
    n _ hK_n hsqrt_n
  have hsub : {ω : Ω | ε₀ ≤ ‖ggflEstimator p q G w (prefixPredictors X n)
      (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ‖} ⊆
      {ω : Ω | K ≤ ‖tensorVecEquiv t s m (√(n : ℝ) • (ggflEstimator p q G w
        (prefixPredictors X n) (synthResponses X Θ ε n ω)
        (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ))‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [(tensorVecEquiv t s m).norm_map, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show K = (K / ε₀) * ε₀ by field_simp [hε₀.ne']]
    exact mul_le_mul hsqrt_n hω hε₀.le (Real.sqrt_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (μ := P₀) hsub).trans_lt hK_n

/-- Non-vacuity witness for Theorem 1 (`t = 2, s = 2, m = 2`, cyclic orthonormalized design,
i.i.d. standard Gaussian noise `N(0, I_2)` via `Measure.infinitePi`, complete graph `⊤` with
unit weights, nonzero coefficient tensor `Θ ≠ 0`, `p = q = 2`, and `o(√n)` strictly positive
penalties `λ_i(n) = 1`). -/
theorem exists_consistency_witness_fin2 :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (X : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (Sigma_eps : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (Θ : MultiTensor 2 2 2) (lam1 lam2 lamt lamg : ℕ → ℝ)
      (Ξ : Ω' → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2))
      (w : SpatialEdge (⊤ : SimpleGraph (Fin 2)) → ℝ),
      IsIIDNoise P₀ ε Sigma_eps ∧ IsDesignRegular X M ∧
        Sigma_eps ≠ 0 ∧ Θ ≠ 0 ∧ (∀ e, 0 < w e) ∧
        (∀ n, 0 < lam1 n) ∧ (∀ n, 0 < lam2 n) ∧ (∀ n, 0 < lamt n) ∧ (∀ n, 0 < lamg n) ∧
        HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P' ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ggflEstimator (2 : ℝ≥0∞)
          (2 : ℝ≥0∞) (⊤ : SimpleGraph (Fin 2)) w (prefixPredictors X n)
          (synthResponses X Θ ε n ω) (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ)) atTop
          (fun ω' ↦ WithLp.toLp 2 (fun r : Fin 2 ↦ ((tensorVecEquiv 2 2 2).symm (Ξ ω')) r))
          (fun _ ↦ P₀) P' ∧
        ∀ ε₀ : ℝ, 0 < ε₀ → Tendsto (fun n : ℕ ↦ P₀.real {ω | ε₀ ≤
          ‖ggflEstimator (2 : ℝ≥0∞) (2 : ℝ≥0∞) (⊤ : SimpleGraph (Fin 2)) w
            (prefixPredictors X n) (synthResponses X Θ ε n ω)
            (lam1 n) (lam2 n) (lamt n) (lamg n) - Θ‖}) atTop (𝓝 0) := by
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let Ω' := EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2)
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P₀ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let B : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.single 0 0 2, Matrix.single 0 1 2, Matrix.single 1 0 2, Matrix.single 1 1 2]
  let X : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ B ⟨k % 4, Nat.mod_lt _ (by decide)⟩
  let ε : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  have hlaw (k : ℕ) : HasLaw (ε k) μ₀ P₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) k).hasLaw
  have hε : IsIIDNoise P₀ ε (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨iIndepFun_infinitePi fun _ ↦ measurable_id, fun k ↦
      ⟨(hlaw k).aemeasurable, (hlaw 0).aemeasurable, (hlaw k).map_eq.trans (hlaw 0).map_eq.symm⟩,
      (IsGaussian.memLp_two_id (μ := μ₀)).comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) 0),
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (hlaw 0), fun r r' ↦ ?_⟩
    have hcov := TauCeti.Probability.covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
    have hij := congr_fun (congr_fun hcov r) r'
    rw [TauCeti.covMatrix_apply, covariance,
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian] at hij
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at hij
    have heq : (∫ ω, ε 0 ω r * ε 0 ω r' ∂P₀) = ∫ x : EuclideanSpace ℝ (Fin 2), x r * x r' ∂μ₀ := by
      rw [← (hlaw 0).map_eq]
      exact (integral_map (hlaw 0).aemeasurable (((PiLp.continuous_apply 2 _ r).mul
        (PiLp.continuous_apply 2 _ r')).aestronglyMeasurable)).symm
    exact heq.trans hij
  let P_basis : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    fun a ↦ empGramOp (fun _ ↦ B a) 1
  let M : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ∑ a : Fin 4, (1 / 4 : ℝ) • P_basis a
  have hM_eq (θ : Matrix (Fin 2) (Fin 2) ℝ) : M θ = θ := by
    have hP (a : Fin 4) : P_basis a θ = ⟪B a, θ⟫_ℝ • B a := by simp [P_basis, empGramOp_apply]
    change (∑ a : Fin 4, (1 / 4 : ℝ) • P_basis a) θ = θ
    rw [FunLike.coe_sum]; ext i j
    simp only [Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, hP, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [B, Fin.sum_univ_two, Matrix.single_apply] <;> ring
  have hM : IsPosDefSelfAdjOp M := ⟨fun x y ↦ by change ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ; rw [hM_eq, hM_eq],
    fun x hx ↦ by change 0 < ⟪x, M x⟫_ℝ; rw [hM_eq]; exact real_inner_self_pos.mpr hx⟩
  let P' : Measure Ω' := multivariateGaussian 0 (limitCovMatrix 1 M)
  let c : Fin 4 → ℕ → ℝ := fun a n ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if j % 4 = a.1 then (1 : ℝ) else 0
  have hemp_eq (n : ℕ) : empGramOp X n = ∑ a : Fin 4, c a n • P_basis a := by
    ext θ i j
    have hP (a : Fin 4) : P_basis a θ = ⟪B a, θ⟫_ℝ • B a := by simp [P_basis, empGramOp_apply]
    have hfib : (∑ k : Fin n, (⟪X k.1, θ⟫_ℝ • X k.1) i j) =
        ∑ a : Fin 4, (∑ m ∈ Finset.range n, if m % 4 = a.1 then (1 : ℝ) else 0) *
          (⟪B a, θ⟫_ℝ • B a) i j := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ (⟪X m, θ⟫_ℝ • X m) i j) n]
      have hterm (m : ℕ) : (⟪X m, θ⟫_ℝ • X m) i j =
          ∑ a : Fin 4, (if m % 4 = a.1 then (1 : ℝ) else 0) * (⟪B a, θ⟫_ℝ • B a) i j := by
        let a₀ : Fin 4 := ⟨m % 4, Nat.mod_lt m (by decide)⟩
        have hsum : (∑ a : Fin 4, (if m % 4 = a.1 then (1 : ℝ) else 0) *
              (⟪B a, θ⟫_ℝ • B a) i j) = (⟪B a₀, θ⟫_ℝ • B a₀) i j := by
          rw [Finset.sum_eq_single a₀]
          · simp [a₀]
          · intro b _ hb; simp [show m % 4 ≠ b.1 from fun he ↦ hb (Fin.ext he.symm)]
          · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
        rw [hsum]
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    simp only [empGramOp_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, one_div, hP]
    simp only [Matrix.smul_apply, smul_eq_mul] at hfib
    rw [hfib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp [c]; ring
  have hcount_block (a : Fin 4) (q : ℕ) :
      (∑ j ∈ Finset.range (4 * q), if j % 4 = a.1 then (1 : ℝ) else 0) = q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      fin_cases a <;> simp [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 2) % 4 = 2 by omega,
        show (4 * q + 3) % 4 = 3 by omega]
  have hc_tend (a : Fin 4) : Tendsto (c a) atTop (𝓝 (1 / 4 : ℝ)) := by
    rw [Metric.tendsto_nhds]; intro ε₁ hε₁; obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε₁)
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right N 1).trans hn))
    have hsplit := (Finset.sum_range_add_sum_Ico (fun j ↦ if j % 4 = a.1 then (1 : ℝ) else 0)
      (Nat.mul_div_le n 4)).symm
    have htail_nn : 0 ≤ ∑ j ∈ Finset.Ico (4 * (n / 4)) n,
        if j % 4 = a.1 then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hcard : ((Finset.Ico (4 * (n / 4)) n).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : n - 4 * (n / 4) ≤ 3)
    have htail_le : (∑ j ∈ Finset.Ico (4 * (n / 4)) n,
        if j % 4 = a.1 then (1 : ℝ) else 0) ≤ 3 :=
      (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num : _ ≤
        ∑ _ ∈ Finset.Ico (4 * (n / 4)) n, (1 : ℝ)).trans (by
          simpa [Finset.sum_const, nsmul_eq_mul] using hcard)
    have hdiv_mod : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n 4).symm
    have hdiff : |c a n - 1 / 4| ≤ 3 / (n : ℝ) := by
      dsimp [c]; rw [hsplit, hcount_block a (n / 4)]
      have heq : (n : ℝ)⁻¹ * (((n / 4 : ℕ) : ℝ) + ∑ j ∈ Finset.Ico (4 * (n / 4)) n,
            if j % 4 = a.1 then (1 : ℝ) else 0) - 1 / 4 = (n : ℝ)⁻¹ * ((∑ j ∈ Finset.Ico
            (4 * (n / 4)) n, if j % 4 = a.1 then (1 : ℝ) else 0) - ((n % 4 : ℕ) : ℝ) / 4) := by
        field_simp [hn_pos.ne']; linarith [hdiv_mod]
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hmod3 : ((n % 4 : ℕ) : ℝ) ≤ 3 := by
        exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt n (by decide))
      have hbound : |(∑ j ∈ Finset.Ico (4 * (n / 4)) n,
          if j % 4 = a.1 then (1 : ℝ) else 0) - ((n % 4 : ℕ) : ℝ) / 4| ≤ 3 :=
        abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ ((n % 4 : ℕ) : ℝ) from Nat.cast_nonneg _],
          by linarith [show (0 : ℝ) ≤ ((n % 4 : ℕ) : ℝ) from Nat.cast_nonneg _]⟩
      calc (n : ℝ)⁻¹ * |_| ≤ (n : ℝ)⁻¹ * 3 :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hn_pos.le)
        _ = 3 / (n : ℝ) := by ring
    have hlt : 3 / (n : ℝ) < ε₁ := (div_lt_iff₀ hn_pos).mpr (by
      have h1 : 3 / ε₁ < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
      calc 3 = ε₁ * (3 / ε₁) := by field_simp [hε₁.ne']
        _ < ε₁ * (n : ℝ) := mul_lt_mul_of_pos_left h1 hε₁)
    simpa [Real.dist_eq] using hdiff.trans_lt hlt
  have hX_reg : IsDesignRegular X M := ⟨hM, by
    rw [show (fun n : ℕ ↦ empGramOp X n) = fun n ↦ ∑ a : Fin 4, c a n • P_basis a from
      funext hemp_eq]
    exact tendsto_finsetSum Finset.univ fun a _ ↦ (hc_tend a).smul tendsto_const_nhds⟩
  have hΞ : HasLaw (id : Ω' → Ω') (multivariateGaussian 0 (limitCovMatrix 1 M)) P' :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let Θ₀ : MultiTensor 2 2 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hΘ_ne : Θ₀ ≠ 0 := by
    intro h
    have h0 := congr_arg (fun T : MultiTensor 2 2 2 ↦ T 0 0 0) h
    simp [Θ₀] at h0
  have hSigma_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := one_ne_zero
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun n ↦ (one_div _).symm
  have hclt := tendstoInDistribution_sqrt_mul_ggflEstimator_sub_zero (2 : ℝ≥0∞) (2 : ℝ≥0∞)
    (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) Θ₀ hε hX_reg (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    h1 h1 h1 h1 hΞ
  have hprob : ∀ ε₀ : ℝ, 0 < ε₀ → Tendsto (fun n : ℕ ↦ P₀.real {ω | ε₀ ≤
      ‖ggflEstimator (2 : ℝ≥0∞) (2 : ℝ≥0∞) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
        (prefixPredictors X n) (synthResponses X Θ₀ ε n ω) 1 1 1 1 - Θ₀‖}) atTop (𝓝 0) :=
    fun ε₀ hε₀ ↦ tendsto_measureReal_norm_sub_ggflEstimator_ge (2 : ℝ≥0∞) (2 : ℝ≥0∞)
      (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) Θ₀ hε hX_reg (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      h1 h1 h1 h1 hΞ hε₀
  refine ⟨Ω, Ω', inferInstance, inferInstance, P₀, inferInstance, P', inferInstance, X, ε, 1, M,
    Θ₀, (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), id, (fun _ ↦ 1), hε, hX_reg,
    hSigma_ne, hΘ_ne, (fun _ ↦ zero_lt_one), (fun _ ↦ zero_lt_one), (fun _ ↦ zero_lt_one),
    (fun _ ↦ zero_lt_one), (fun _ ↦ zero_lt_one), hΞ, ?_, hprob⟩
  have hid_eq : (fun ω' : Ω' ↦ WithLp.toLp 2 (fun r : Fin 2 ↦
      (posDefEquiv hX_reg.1).symm (((tensorVecEquiv 2 2 2).symm (id ω')) r))) =
      fun ω' : Ω' ↦ WithLp.toLp 2 (fun r : Fin 2 ↦ ((tensorVecEquiv 2 2 2).symm (id ω')) r) := by
    ext ω' r : 2
    have h1' := apply_posDefEquiv_symm hX_reg.1 (((tensorVecEquiv 2 2 2).symm (id ω')) r)
    change M _ = _ at h1'; rwa [hM_eq] at h1'
  rwa [← hid_eq]

end Papers.arxiv_2602_14480
