module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_16172.TruncatedProblem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Truncated Fixed Points, Uniform `C^{1,1}` A Priori Bounds, and Literal-`α` Counterexample

This module formalizes the second half of Section 3.1 (`ll. 488–518, 551–719`) of Ran Zhang,
Shunchang Su, and Xue Ren, *Traveling waves for SIR model on two-dimensional lattice*
(`arXiv:2602.16172v1`):

- **Continuity, compactness, and Schauder fixed point**: continuity of the repaired operator
  `truncOp` on `truncWaveSet`, relative compactness of its image via
  equi-Lipschitz bounds and Arzelà–Ascoli, and existence of a fixed point
  `exists_truncFixedPoint` via `TauCeti.schauderFixedPoint_closedConvex_continuousOn`.
- **Uniform `C^{1,1}` a priori estimates**: pointwise interior derivatives solving the fixed-point
  equation, global Lipschitz estimates for `(S_X, I_X)` on `ℝ` independent of `X`, and uniform
  `c11NormOn` bounds on `[-T, T]` for `0 < T < X` (`truncFixedPoint_c11_bound`
  and `exists_truncFixedPoint_c11`).
- **Counterexample to the literal-`α` operator**: explicit construction
  `literal_truncOp₁_not_mapsTo_example` showing that reusing the saturation coefficient
  `α` as the linear damping rate in `\label{TruPro}` violates self-mapping invariance of
  `truncWaveSet` (producing negative susceptible values) when `α < β / α`.

## Main declarations

- `continuousOn_truncOp`, `isCompact_closure_image_truncOp`,
  `exists_truncFixedPoint`.
- `hasDerivAt_truncExtendS_Ioo`, `hasDerivAt_truncExtendI_Ioo`,
  `truncFixedPoint_lipschitz_global`, `c11NormOn`,
  `truncFixedPoint_c11_bound`, `exists_truncFixedPoint_c11`.
- `literalTruncRate₁`, `literalTruncH₁`, `literalTruncOpFun₁`,
  `literal_truncOp₁_not_mapsTo_example`.

## Source correspondence

Structured against `ZhangSuRen_Arxiv.tex` (`ll. 488–518, 551–719`):
- Complete continuity and fixed-point existence (`ll. 551–601`): `continuousOn_truncOp`,
  `isCompact_closure_image_truncOp`, `exists_truncFixedPoint`.
- `C^{1,1}([-T, T])` norm and Lemma `\label{L-2.9}` (`ll. 603–719`): `c11NormOn`,
  `truncFixedPoint_c11_bound`, `exists_truncFixedPoint_c11`.
- Literal-`α` damping operator `\label{TruPro}` (`ll. 488–518`):
  `literalTruncH₁`, `literalTruncOpFun₁`,
  `literal_truncOp₁_not_mapsTo_example`.

## Formalization Notes

- Discrepancy in `\label{TruPro}` (`ll. 488–505`): reusing the model saturation parameter `α` as
  the linear damping rate causes the integral operator to send elements of `Γ_X` to negative
  values when `α < β / α`, as witnessed by `literal_truncOp₁_not_mapsTo_example` on
  `exampleSIRWaveParams`.
- Discrepancy in `\label{L-2.9}` (`ll. 613, 664–694`): the statement writes `0 < Y < X` for the
  subinterval radius `T`, and the proof's Cases I–IV evaluate `S̄_X` at `T` instead of `X`. Using
  global Lipschitz bounds for `(S̄_X, Ī_X)` across `(-∞, -X]`, `[-X, X]`, and `[X, ∞)`,
  `truncFixedPoint_c11_bound` holds uniformly for all `0 < T < X`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2602_16172

/-! ### 1. Continuity, relative compactness, and Schauder fixed point -/

private lemma abs_truncExtendS_sub_le {P : SIRWaveParams} {ε₁ M₁ X : ℝ} (hX : 0 < X)
    (u₁ u₂ : C(Set.Icc (-X) X, ℝ × ℝ)) (ξ : ℝ) :
    |truncExtendS P ε₁ M₁ X u₁ ξ - truncExtendS P ε₁ M₁ X u₂ ξ| ≤ dist u₁ u₂ := by
  refine abs_truncExtend_sub_le hX (lowerS P ε₁ M₁) (dist_nonneg (x := u₁) (y := u₂))
    (fun x ↦ ?_) ξ
  calc |(u₁ x).1 - (u₂ x).1| = dist (u₁ x).1 (u₂ x).1 := (Real.dist_eq _ _).symm
    _ ≤ dist (u₁ x) (u₂ x) := le_max_left _ _
    _ ≤ dist u₁ u₂ := ContinuousMap.dist_apply_le_dist x

private lemma abs_truncExtendI_sub_le {lam₁ ε₂ M₂ X : ℝ} (hX : 0 < X)
    (u₁ u₂ : C(Set.Icc (-X) X, ℝ × ℝ)) (ξ : ℝ) :
    |truncExtendI lam₁ ε₂ M₂ X u₁ ξ - truncExtendI lam₁ ε₂ M₂ X u₂ ξ| ≤ dist u₁ u₂ := by
  refine abs_truncExtend_sub_le hX (lowerI lam₁ ε₂ M₂) (dist_nonneg (x := u₁) (y := u₂))
    (fun x ↦ ?_) ξ
  calc |(u₁ x).2 - (u₂ x).2| = dist (u₁ x).2 (u₂ x).2 := (Real.dist_eq _ _).symm
    _ ≤ dist (u₁ x) (u₂ x) := le_max_right _ _
    _ ≤ dist u₁ u₂ := ContinuousMap.dist_apply_le_dist x

private lemma abs_four_shifts_diff_le {f₁ f₂ : ℝ → ℝ} {M θ τ : ℝ}
    (h : ∀ η, |f₁ η - f₂ η| ≤ M) :
    |(f₁ (τ + Real.sin θ) + f₁ (τ - Real.sin θ) + f₁ (τ + Real.cos θ) + f₁ (τ - Real.cos θ)) -
        (f₂ (τ + Real.sin θ) + f₂ (τ - Real.sin θ) + f₂ (τ + Real.cos θ) +
          f₂ (τ - Real.cos θ))| ≤ 4 * M := by
  have heq :
      (f₁ (τ + Real.sin θ) + f₁ (τ - Real.sin θ) + f₁ (τ + Real.cos θ) + f₁ (τ - Real.cos θ)) -
        (f₂ (τ + Real.sin θ) + f₂ (τ - Real.sin θ) + f₂ (τ + Real.cos θ) + f₂ (τ - Real.cos θ)) =
      ((f₁ (τ + Real.sin θ) - f₂ (τ + Real.sin θ)) +
        (f₁ (τ - Real.sin θ) - f₂ (τ - Real.sin θ))) +
      ((f₁ (τ + Real.cos θ) - f₂ (τ + Real.cos θ)) +
        (f₁ (τ - Real.cos θ) - f₂ (τ - Real.cos θ))) := by ring
  rw [heq]
  have h1 := (abs_add_le _ _).trans (add_le_add (h (τ + Real.sin θ)) (h (τ - Real.sin θ)))
  have h2 := (abs_add_le _ _).trans (add_le_add (h (τ + Real.cos θ)) (h (τ - Real.cos θ)))
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_varConst_diff_le {r c s₀ X : ℝ} (hr : 0 < r) (hc : 0 < c)
    {H₁ H₂ : ℝ → ℝ} (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ τ ∈ Set.Icc (-X) X, |H₁ τ - H₂ τ| ≤ K)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-X) X) :
    |(Real.exp (-(r / c) * (ξ + X)) * s₀ +
        Real.exp (-(r / c) * ξ) / c * ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H₁ τ) -
      (Real.exp (-(r / c) * (ξ + X)) * s₀ +
        Real.exp (-(r / c) * ξ) / c * ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H₂ τ)| ≤
      (2 * X / c) * K := by
  have hint₁ : IntervalIntegrable (fun τ ↦ Real.exp ((r / c) * τ) * H₁ τ) volume (-X) ξ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH₁).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun τ ↦ Real.exp ((r / c) * τ) * H₂ τ) volume (-X) ξ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH₂).intervalIntegrable _ _
  have hdiff_eq :
      (Real.exp (-(r / c) * (ξ + X)) * s₀ +
          Real.exp (-(r / c) * ξ) / c * ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H₁ τ) -
        (Real.exp (-(r / c) * (ξ + X)) * s₀ +
          Real.exp (-(r / c) * ξ) / c * ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H₂ τ) =
        Real.exp (-(r / c) * ξ) / c *
          ∫ τ in (-X)..ξ, (Real.exp ((r / c) * τ) * H₁ τ - Real.exp ((r / c) * τ) * H₂ τ) := by
    rw [intervalIntegral.integral_sub hint₁ hint₂]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hc)]
  have hrc : 0 ≤ r / c := (div_pos hr hc).le
  have hnorm :
      |∫ τ in (-X)..ξ, (Real.exp ((r / c) * τ) * H₁ τ - Real.exp ((r / c) * τ) * H₂ τ)| ≤
        (Real.exp ((r / c) * ξ) * K) * |ξ - (-X)| := by
    have hnorm' :
        ‖∫ τ in (-X)..ξ, (Real.exp ((r / c) * τ) * H₁ τ - Real.exp ((r / c) * τ) * H₂ τ)‖ ≤
          (Real.exp ((r / c) * ξ) * K) * |ξ - (-X)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (a := -X) (b := ξ)
        (C := Real.exp ((r / c) * ξ) * K) fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hξ.1] at hτ
      have hτ_mem : τ ∈ Set.Icc (-X) X := ⟨hτ.1.le, hτ.2.trans hξ.2⟩
      have hexp : Real.exp ((r / c) * τ) ≤ Real.exp ((r / c) * ξ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hrc)
      have hrew : Real.exp ((r / c) * τ) * H₁ τ - Real.exp ((r / c) * τ) * H₂ τ =
          Real.exp ((r / c) * τ) * (H₁ τ - H₂ τ) := by ring
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp (hbd τ hτ_mem) (abs_nonneg _) (Real.exp_pos _).le
    simpa only [Real.norm_eq_abs] using hnorm'
  have hlen : |ξ - (-X)| ≤ 2 * X := by
    rw [abs_of_nonneg (by linarith [hξ.1])]
    linarith [hξ.2]
  have hexp_cancel : Real.exp (-(r / c) * ξ) * Real.exp ((r / c) * ξ) = 1 := by
    rw [← Real.exp_add]
    have hz : -(r / c) * ξ + r / c * ξ = 0 := by ring
    rw [hz, Real.exp_zero]
  calc Real.exp (-(r / c) * ξ) / c *
        |∫ τ in (-X)..ξ, (Real.exp ((r / c) * τ) * H₁ τ - Real.exp ((r / c) * τ) * H₂ τ)|
      ≤ Real.exp (-(r / c) * ξ) / c * ((Real.exp ((r / c) * ξ) * K) * |ξ - (-X)|) :=
          mul_le_mul_of_nonneg_left hnorm (div_pos (Real.exp_pos _) hc).le
    _ = K * |ξ - (-X)| / c := by
          rw [show Real.exp (-(r / c) * ξ) / c * ((Real.exp ((r / c) * ξ) * K) * |ξ - (-X)|) =
              (Real.exp (-(r / c) * ξ) * Real.exp ((r / c) * ξ)) * (K * |ξ - (-X)|) / c by ring,
            hexp_cancel, one_mul]
    _ ≤ K * (2 * X) / c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hK) hc.le
    _ = (2 * X / c) * K := by ring

/-- Continuity of the repaired truncated operator `truncOp` on `truncWaveSet`. -/
theorem continuousOn_truncOp {P : SIRWaveParams} {θ c : ℝ} (hR : 1 < P.basicReprodNum)
    (hc : critWaveSpeed P θ < c) {cfg : SubSuperConfig P θ c} {X : ℝ}
    (hX : truncThreshold cfg < X) :
    ContinuousOn (truncOp P θ c cfg X) (truncWaveSet P θ c cfg X) := by
  have hXpos : 0 < X := (truncThreshold_lt_properties hX).1
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  have : CompactSpace (Set.Icc (-X) X) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  let C₁ : ℝ := 4 * P.d₁ + 2 * (P.β / P.α) + P.β * P.s0
  let C₂ : ℝ := 4 * P.d₂ + P.β / P.α + P.β * P.s0
  let L : ℝ := max ((2 * X / c) * C₁) ((2 * X / c) * C₂) + 1
  have hC₁ : 0 ≤ C₁ := by
    have hd₁ := P.hd₁; have hβ := P.hβ; have hα := P.hα; have hs₀ := P.s0_pos; positivity
  have hC₂ : 0 ≤ C₂ := by
    have hd₂ := P.hd₂; have hβ := P.hβ; have hα := P.hα; have hs₀ := P.s0_pos; positivity
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun u hu hdist ↦ ?_⟩
  let φ₀ := truncExtendS P cfg.ε₁ cfg.M₁ X u₀
  let ψ₀ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u₀
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
  have hφ₀_cont : Continuous φ₀ := continuous_truncExtendS hX hu₀
  have hψ₀_cont : Continuous ψ₀ := continuous_truncExtendI hX hu₀
  have hφ_cont : Continuous φ := continuous_truncExtendS hX hu
  have hψ_cont : Continuous ψ := continuous_truncExtendI hX hu
  have hφ₀_bd : ∀ τ, 0 ≤ φ₀ τ ∧ φ₀ τ ≤ P.s0 := fun τ ↦ by
    have hb := truncExtendS_bounds hX hu₀ τ
    exact ⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ τ).trans hb.1, by simpa only [upperS_apply] using hb.2⟩
  have hψ₀_nonneg : ∀ τ, 0 ≤ ψ₀ τ := fun τ ↦
    (lowerI_nonneg _ cfg.ε₂ cfg.M₂ τ).trans (truncExtendI_bounds hR hc hX hu₀ τ).1
  have hψ_nonneg : ∀ τ, 0 ≤ ψ τ := fun τ ↦
    (lowerI_nonneg _ cfg.ε₂ cfg.M₂ τ).trans (truncExtendI_bounds hR hc hX hu τ).1
  have hden₀ : ∀ τ, 1 + P.α * ψ₀ τ ≠ 0 := fun τ ↦ (P.one_add_α_mul_pos (hψ₀_nonneg τ)).ne'
  have hden : ∀ τ, 1 + P.α * ψ τ ≠ 0 := fun τ ↦ (P.one_add_α_mul_pos (hψ_nonneg τ)).ne'
  have hdφ : ∀ η, |φ η - φ₀ η| ≤ dist u u₀ := fun η ↦ abs_truncExtendS_sub_le hXpos u u₀ η
  have hdψ : ∀ η, |ψ η - ψ₀ η| ≤ dist u u₀ := fun η ↦ abs_truncExtendI_sub_le hXpos u u₀ η
  have hH₁_bd : ∀ τ ∈ Set.Icc (-X) X, |truncH₁ P θ φ ψ τ - truncH₁ P θ φ₀ ψ₀ τ| ≤
      C₁ * dist u u₀ := by
    intro τ _
    have hshift := abs_four_shifts_diff_le (θ := θ) (τ := τ) hdφ
    have hinc : |sirIncidence P (φ τ) (ψ τ) - sirIncidence P (φ₀ τ) (ψ₀ τ)| ≤
        (P.β / P.α) * dist u u₀ + P.β * P.s0 * dist u u₀ := by
      have h1 := abs_sirIncidence_sub_le P (φ τ) (φ₀ τ) (hψ_nonneg τ) (hψ₀_nonneg τ)
      have hφ₀_abs : |φ₀ τ| ≤ P.s0 :=
        abs_le.mpr ⟨by linarith [(hφ₀_bd τ).1, P.s0_pos], (hφ₀_bd τ).2⟩
      have h2 := mul_le_mul_of_nonneg_right (hdφ τ) (div_pos P.hβ P.hα).le
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hφ₀_abs P.hβ.le) (hdψ τ) (abs_nonneg _)
        (mul_nonneg P.hβ.le P.s0_pos.le)
      linarith
    have hlin : |(P.β / P.α) * φ τ - (P.β / P.α) * φ₀ τ| ≤ (P.β / P.α) * dist u u₀ := by
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos P.hβ P.hα)]
      exact mul_le_mul_of_nonneg_left (hdφ τ) (div_pos P.hβ P.hα).le
    have hdiff_eq :
        truncH₁ P θ φ ψ τ - truncH₁ P θ φ₀ ψ₀ τ =
          (P.d₁ * ((φ (τ + Real.sin θ) + φ (τ - Real.sin θ) + φ (τ + Real.cos θ) +
              φ (τ - Real.cos θ)) -
            (φ₀ (τ + Real.sin θ) + φ₀ (τ - Real.sin θ) + φ₀ (τ + Real.cos θ) +
              φ₀ (τ - Real.cos θ)))) -
          (sirIncidence P (φ τ) (ψ τ) - sirIncidence P (φ₀ τ) (ψ₀ τ)) +
          ((P.β / P.α) * φ τ - (P.β / P.α) * φ₀ τ) := by
      simp only [truncH₁_apply]; ring
    rw [hdiff_eq]
    have hd_bd :
        |P.d₁ * ((φ (τ + Real.sin θ) + φ (τ - Real.sin θ) + φ (τ + Real.cos θ) +
            φ (τ - Real.cos θ)) -
          (φ₀ (τ + Real.sin θ) + φ₀ (τ - Real.sin θ) + φ₀ (τ + Real.cos θ) +
            φ₀ (τ - Real.cos θ)))| ≤ 4 * P.d₁ * dist u u₀ := by
      rw [abs_mul, abs_of_pos P.hd₁]
      nlinarith [P.hd₁]
    have t1 := (abs_sub _ _).trans (add_le_add hd_bd hinc)
    have t2 := (abs_add_le _ _).trans (add_le_add t1 hlin)
    exact t2.trans_eq (by dsimp only [C₁]; ring)
  have hH₂_bd : ∀ τ ∈ Set.Icc (-X) X, |truncH₂ P θ φ ψ τ - truncH₂ P θ φ₀ ψ₀ τ| ≤
      C₂ * dist u u₀ := by
    intro τ _
    have hshift := abs_four_shifts_diff_le (θ := θ) (τ := τ) hdψ
    have hinc : |sirIncidence P (φ τ) (ψ τ) - sirIncidence P (φ₀ τ) (ψ₀ τ)| ≤
        (P.β / P.α) * dist u u₀ + P.β * P.s0 * dist u u₀ := by
      have h1 := abs_sirIncidence_sub_le P (φ τ) (φ₀ τ) (hψ_nonneg τ) (hψ₀_nonneg τ)
      have hφ₀_abs : |φ₀ τ| ≤ P.s0 :=
        abs_le.mpr ⟨by linarith [(hφ₀_bd τ).1, P.s0_pos], (hφ₀_bd τ).2⟩
      have h2 := mul_le_mul_of_nonneg_right (hdφ τ) (div_pos P.hβ P.hα).le
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hφ₀_abs P.hβ.le) (hdψ τ) (abs_nonneg _)
        (mul_nonneg P.hβ.le P.s0_pos.le)
      linarith
    have hdiff_eq :
        truncH₂ P θ φ ψ τ - truncH₂ P θ φ₀ ψ₀ τ =
          (P.d₂ * ((ψ (τ + Real.sin θ) + ψ (τ - Real.sin θ) + ψ (τ + Real.cos θ) +
              ψ (τ - Real.cos θ)) -
            (ψ₀ (τ + Real.sin θ) + ψ₀ (τ - Real.sin θ) + ψ₀ (τ + Real.cos θ) +
              ψ₀ (τ - Real.cos θ)))) +
          (sirIncidence P (φ τ) (ψ τ) - sirIncidence P (φ₀ τ) (ψ₀ τ)) := by
      simp only [truncH₂_apply]; ring
    rw [hdiff_eq]
    have hd_bd :
        |P.d₂ * ((ψ (τ + Real.sin θ) + ψ (τ - Real.sin θ) + ψ (τ + Real.cos θ) +
            ψ (τ - Real.cos θ)) -
          (ψ₀ (τ + Real.sin θ) + ψ₀ (τ - Real.sin θ) + ψ₀ (τ + Real.cos θ) +
            ψ₀ (τ - Real.cos θ)))| ≤ 4 * P.d₂ * dist u u₀ := by
      rw [abs_mul, abs_of_pos P.hd₂]
      nlinarith [P.hd₂]
    exact ((abs_add_le _ _).trans (add_le_add hd_bd hinc)).trans_eq (by dsimp only [C₂]; ring)
  have hbound : (L - 1) * dist u u₀ < ε := by
    have hL1 : 0 ≤ L - 1 := by
      dsimp only [L]
      have ha : 0 ≤ (2 * X / c) * C₁ := by positivity
      linarith [le_max_left ((2 * X / c) * C₁) ((2 * X / c) * C₂)]
    have h1 : (L - 1) * dist u u₀ ≤ L * dist u u₀ :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have h2 : L * dist u u₀ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
    rw [mul_div_cancel₀ _ hL_pos.ne'] at h2
    exact h1.trans_lt h2
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  have h1 : |(truncOp P θ c cfg X u x).1 - (truncOp P θ c cfg X u₀ x).1| ≤
      (2 * X / c) * (C₁ * dist u u₀) := by
    rw [truncOp_apply_fst_of_mem hR hc hX hu x, truncOp_apply_fst_of_mem hR hc hX hu₀ x]
    exact abs_varConst_diff_le (truncRate₁_pos P) hc_pos
      (continuous_truncH₁ P θ hφ_cont hψ_cont hden)
      (continuous_truncH₁ P θ hφ₀_cont hψ₀_cont hden₀)
      (mul_nonneg hC₁ dist_nonneg) hH₁_bd x.2
  have h2 : |(truncOp P θ c cfg X u x).2 - (truncOp P θ c cfg X u₀ x).2| ≤
      (2 * X / c) * (C₂ * dist u u₀) := by
    rw [truncOp_apply_snd_of_mem hR hc hX hu x, truncOp_apply_snd_of_mem hR hc hX hu₀ x]
    exact abs_varConst_diff_le (truncRate₂_pos P) hc_pos
      (continuous_truncH₂ P θ hφ_cont hψ_cont hden)
      (continuous_truncH₂ P θ hφ₀_cont hψ₀_cont hden₀)
      (mul_nonneg hC₂ dist_nonneg) hH₂_bd x.2
  have hd1 : dist (truncOp P θ c cfg X u x).1 (truncOp P θ c cfg X u₀ x).1 < ε := by
    rw [Real.dist_eq]
    have hle : (2 * X / c) * (C₁ * dist u u₀) ≤ (L - 1) * dist u u₀ := by
      have hmax : (2 * X / c) * C₁ ≤ L - 1 := by
        dsimp only [L]; linarith [le_max_left ((2 * X / c) * C₁) ((2 * X / c) * C₂)]
      calc (2 * X / c) * (C₁ * dist u u₀) = ((2 * X / c) * C₁) * dist u u₀ := by ring
        _ ≤ (L - 1) * dist u u₀ := mul_le_mul_of_nonneg_right hmax dist_nonneg
    exact h1.trans_lt (hle.trans_lt hbound)
  have hd2 : dist (truncOp P θ c cfg X u x).2 (truncOp P θ c cfg X u₀ x).2 < ε := by
    rw [Real.dist_eq]
    have hle : (2 * X / c) * (C₂ * dist u u₀) ≤ (L - 1) * dist u u₀ := by
      have hmax : (2 * X / c) * C₂ ≤ L - 1 := by
        dsimp only [L]; linarith [le_max_right ((2 * X / c) * C₁) ((2 * X / c) * C₂)]
      calc (2 * X / c) * (C₂ * dist u u₀) = ((2 * X / c) * C₂) * dist u u₀ := by ring
        _ ≤ (L - 1) * dist u u₀ := mul_le_mul_of_nonneg_right hmax dist_nonneg
    exact h2.trans_lt (hle.trans_lt hbound)
  exact max_lt hd1 hd2

private lemma abs_sub_le_of_hasDerivAt_bound {X : ℝ} {f f' : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Icc (-X) X, |f' x| ≤ C)
    {a b : ℝ} (ha : a ∈ Set.Icc (-X) X) (hb : b ∈ Set.Icc (-X) X) :
    |f a - f b| ≤ C * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (f a), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun x _ ↦ (hf x).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x _ ↦ hf x
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
  have hξ_mem : ξ ∈ Set.Icc (-X) X := ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩
  have hsub_pos : 0 < b - a := sub_pos.mpr hlt
  have hfa_fb : f b - f a = f' ξ * (b - a) := ((eq_div_iff hsub_pos.ne').mp hslope).symm
  rw [abs_sub_comm (f a), abs_sub_comm a, hfa_fb, abs_mul, abs_of_pos hsub_pos]
  exact mul_le_mul_of_nonneg_right (hf' ξ hξ_mem) hsub_pos.le

private lemma truncExtendS_nonneg_le_s0 {P : SIRWaveParams} {θ c X : ℝ}
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) (η : ℝ) :
    0 ≤ truncExtendS P cfg.ε₁ cfg.M₁ X u η ∧ truncExtendS P cfg.ε₁ cfg.M₁ X u η ≤ P.s0 := by
  have hb := truncExtendS_bounds hX hu η
  exact ⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ η).trans hb.1, by simpa only [upperS_apply] using hb.2⟩

private lemma truncExtendI_nonneg_le_I₀ {P : SIRWaveParams} {θ c X : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) (η : ℝ) :
    0 ≤ truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u η ∧
      truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u η ≤ cfg.I₀ := by
  have hb := truncExtendI_bounds hR hc hX hu η
  exact ⟨(lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans hb.1, hb.2.trans (upperI_le_const _ _ η)⟩

/-- Relative compactness of `truncOp P θ c cfg X '' truncWaveSet P θ c cfg X` via uniform
Lipschitz bounds and Arzelà–Ascoli. -/
theorem isCompact_closure_image_truncOp {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) {cfg : SubSuperConfig P θ c}
    {X : ℝ} (hX : truncThreshold cfg < X) :
    IsCompact (closure (truncOp P θ c cfg X '' truncWaveSet P θ c cfg X)) := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  have : CompactSpace (Set.Icc (-X) X) := isCompact_iff_compactSpace.mp isCompact_Icc
  let M₁ : ℝ := (4 * P.d₁ * P.s0 + P.Λ + 2 * (P.β / P.α) * P.s0 + truncRate₁ P * P.s0) / c
  let M₂ : ℝ := (4 * P.d₂ * cfg.I₀ + (P.β / P.α) * P.s0 + truncRate₂ P * cfg.I₀) / c
  let M : ℝ := max M₁ M₂
  have hM₁_nn : 0 ≤ M₁ := by
    have hd₁ := P.hd₁; have hs₀ := P.s0_pos; have hΛ := P.hΛ
    have hβ := P.hβ; have hα := P.hα; have hr₁ := truncRate₁_pos P
    positivity
  have hM_nn : 0 ≤ M := hM₁_nn.trans (le_max_left _ _)
  have hLip : ∀ u ∈ truncWaveSet P θ c cfg X, ∀ x y : Set.Icc (-X) X,
      dist (truncOp P θ c cfg X u x) (truncOp P θ c cfg X u y) ≤ M * dist x y := by
    intro u hu x y
    have hmaps : truncOp P θ c cfg X u ∈ truncWaveSet P θ c cfg X := truncOp_mapsTo hR hc cfg hX hu
    let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
    let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
    let F₁ := truncOpFun₁ P θ c cfg X φ ψ
    let F₂ := truncOpFun₂ P θ c cfg X φ ψ
    have hφ_cont : Continuous φ := continuous_truncExtendS hX hu
    have hψ_cont : Continuous ψ := continuous_truncExtendI hX hu
    have hφ_bd : ∀ η, 0 ≤ φ η ∧ φ η ≤ P.s0 := truncExtendS_nonneg_le_s0 hX hu
    have hψ_bd : ∀ η, 0 ≤ ψ η ∧ ψ η ≤ cfg.I₀ := truncExtendI_nonneg_le_I₀ hR hc hX hu
    have hden : ∀ η, 1 + P.α * ψ η ≠ 0 := fun η ↦ (P.one_add_α_mul_pos (hψ_bd η).1).ne'
    have hF₁_bd : ∀ η ∈ Set.Icc (-X) X, 0 ≤ F₁ η ∧ F₁ η ≤ P.s0 := by
      intro η hη
      have hb := hmaps.1 ⟨η, hη⟩
      rw [truncOp_apply_fst_of_mem hR hc hX hu ⟨η, hη⟩] at hb
      exact ⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ η).trans hb.1,
        by simpa only [upperS_apply] using hb.2.1⟩
    have hF₂_bd : ∀ η ∈ Set.Icc (-X) X, 0 ≤ F₂ η ∧ F₂ η ≤ cfg.I₀ := by
      intro η hη
      have hb := hmaps.1 ⟨η, hη⟩
      rw [truncOp_apply_snd_of_mem hR hc hX hu ⟨η, hη⟩] at hb
      exact ⟨(lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans hb.2.2.1,
        hb.2.2.2.trans (upperI_le_const _ _ η)⟩
    have hF₁'_bd : ∀ η ∈ Set.Icc (-X) X,
        |(truncH₁ P θ φ ψ η - truncRate₁ P * F₁ η) / c| ≤ M₁ := by
      intro η hη
      rw [abs_div, abs_of_pos hc_pos]
      refine div_le_div_of_nonneg_right ?_ hc_pos.le
      have hH₁ : |truncH₁ P θ φ ψ η| ≤ 4 * P.d₁ * P.s0 + P.Λ + 2 * (P.β / P.α) * P.s0 := by
        rw [truncH₁_apply]
        have hs : |φ (η + Real.sin θ) + φ (η - Real.sin θ) + φ (η + Real.cos θ) +
            φ (η - Real.cos θ)| ≤ 4 * P.s0 := by
          rw [abs_of_nonneg (by linarith [(hφ_bd (η + Real.sin θ)).1,
            (hφ_bd (η - Real.sin θ)).1, (hφ_bd (η + Real.cos θ)).1,
            (hφ_bd (η - Real.cos θ)).1])]
          linarith [(hφ_bd (η + Real.sin θ)).2, (hφ_bd (η - Real.sin θ)).2,
            (hφ_bd (η + Real.cos θ)).2, (hφ_bd (η - Real.cos θ)).2]
        have hd_bd : |P.d₁ * (φ (η + Real.sin θ) + φ (η - Real.sin θ) + φ (η + Real.cos θ) +
            φ (η - Real.cos θ))| ≤ 4 * P.d₁ * P.s0 := by
          rw [abs_mul, abs_of_pos P.hd₁]; nlinarith [P.hd₁]
        have hinc_bd : |sirIncidence P (φ η) (ψ η)| ≤ (P.β / P.α) * P.s0 := by
          rw [abs_of_nonneg (sirIncidence_nonneg P (hφ_bd η).1 (hψ_bd η).1)]
          have hc := sirIncidence_le_div_α P (hφ_bd η).1 (hψ_bd η).1
          have hm := mul_le_mul_of_nonneg_left (hφ_bd η).2 (div_pos P.hβ P.hα).le
          linarith [show P.β * φ η / P.α = P.β / P.α * φ η by ring]
        have hlin_bd : |(P.β / P.α) * φ η| ≤ (P.β / P.α) * P.s0 := by
          rw [abs_mul, abs_of_pos (div_pos P.hβ P.hα), abs_of_nonneg (hφ_bd η).1]
          exact mul_le_mul_of_nonneg_left (hφ_bd η).2 (div_pos P.hβ P.hα).le
        have t1 : |P.d₁ * (φ (η + Real.sin θ) + φ (η - Real.sin θ) + φ (η + Real.cos θ) +
            φ (η - Real.cos θ)) + P.Λ| ≤ 4 * P.d₁ * P.s0 + P.Λ :=
          (abs_add_le _ _).trans (by rw [abs_of_pos P.hΛ]; linarith)
        have t2 : |P.d₁ * (φ (η + Real.sin θ) + φ (η - Real.sin θ) + φ (η + Real.cos θ) +
            φ (η - Real.cos θ)) + P.Λ - sirIncidence P (φ η) (ψ η)| ≤
            4 * P.d₁ * P.s0 + P.Λ + (P.β / P.α) * P.s0 := (abs_sub _ _).trans (by linarith)
        exact le_trans (abs_add_le _ _) (by linarith)
      have hr₁ : |truncRate₁ P * F₁ η| ≤ truncRate₁ P * P.s0 := by
        rw [abs_mul, abs_of_pos (truncRate₁_pos P), abs_of_nonneg (hF₁_bd η hη).1]
        exact mul_le_mul_of_nonneg_left (hF₁_bd η hη).2 (truncRate₁_pos P).le
      exact le_trans (abs_sub _ _) (by linarith)
    have hF₂'_bd : ∀ η ∈ Set.Icc (-X) X,
        |(truncH₂ P θ φ ψ η - truncRate₂ P * F₂ η) / c| ≤ M₂ := by
      intro η hη
      rw [abs_div, abs_of_pos hc_pos]
      refine div_le_div_of_nonneg_right ?_ hc_pos.le
      have hH₂ : |truncH₂ P θ φ ψ η| ≤ 4 * P.d₂ * cfg.I₀ + (P.β / P.α) * P.s0 := by
        rw [truncH₂_apply]
        have hs : |ψ (η + Real.sin θ) + ψ (η - Real.sin θ) + ψ (η + Real.cos θ) +
            ψ (η - Real.cos θ)| ≤ 4 * cfg.I₀ := by
          rw [abs_of_nonneg (by linarith [(hψ_bd (η + Real.sin θ)).1,
            (hψ_bd (η - Real.sin θ)).1, (hψ_bd (η + Real.cos θ)).1,
            (hψ_bd (η - Real.cos θ)).1])]
          linarith [(hψ_bd (η + Real.sin θ)).2, (hψ_bd (η - Real.sin θ)).2,
            (hψ_bd (η + Real.cos θ)).2, (hψ_bd (η - Real.cos θ)).2]
        have hd_bd : |P.d₂ * (ψ (η + Real.sin θ) + ψ (η - Real.sin θ) + ψ (η + Real.cos θ) +
            ψ (η - Real.cos θ))| ≤ 4 * P.d₂ * cfg.I₀ := by
          rw [abs_mul, abs_of_pos P.hd₂]; nlinarith [P.hd₂]
        have hinc_bd : |sirIncidence P (φ η) (ψ η)| ≤ (P.β / P.α) * P.s0 := by
          rw [abs_of_nonneg (sirIncidence_nonneg P (hφ_bd η).1 (hψ_bd η).1)]
          have hc := sirIncidence_le_div_α P (hφ_bd η).1 (hψ_bd η).1
          have hm := mul_le_mul_of_nonneg_left (hφ_bd η).2 (div_pos P.hβ P.hα).le
          linarith [show P.β * φ η / P.α = P.β / P.α * φ η by ring]
        exact (abs_add_le _ _).trans (by linarith)
      have hr₂ : |truncRate₂ P * F₂ η| ≤ truncRate₂ P * cfg.I₀ := by
        rw [abs_mul, abs_of_pos (truncRate₂_pos P), abs_of_nonneg (hF₂_bd η hη).1]
        exact mul_le_mul_of_nonneg_left (hF₂_bd η hη).2 (truncRate₂_pos P).le
      exact (abs_sub _ _) |>.trans (by linarith)
    have h1 := abs_sub_le_of_hasDerivAt_bound hM₁_nn
      (fun η ↦ hasDerivAt_truncOpFun₁ P θ hc_pos.ne' cfg X hφ_cont hψ_cont hden η)
      hF₁'_bd x.2 y.2
    have h2 := abs_sub_le_of_hasDerivAt_bound (by
      have hd₂ := P.hd₂; have hI₀ := cfg.hI₀_pos; have hβ := P.hβ; have hα := P.hα
      have hs₀ := P.s0_pos; have hr₂ := truncRate₂_pos P; positivity)
      (fun η ↦ hasDerivAt_truncOpFun₂ P θ hc_pos.ne' cfg X hφ_cont hψ_cont hden η)
      hF₂'_bd x.2 y.2
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, truncOp_apply_fst_of_mem hR hc hX hu x,
        truncOp_apply_fst_of_mem hR hc hX hu y]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · rw [Real.dist_eq, truncOp_apply_snd_of_mem hR hc hX hu x,
        truncOp_apply_snd_of_mem hR hc hX hu y]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-X) X) (ℝ × ℝ)
  let A : Set (BoundedContinuousFunction (Set.Icc (-X) X) (ℝ × ℝ)) :=
    e '' (truncOp P θ c cfg X '' truncWaveSet P θ c cfg X)
  let Q : Set (ℝ × ℝ) := Set.Icc 0 P.s0 ×ˢ Set.Icc 0 cfg.I₀
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hA_in : ∀ (f : BoundedContinuousFunction (Set.Icc (-X) X) (ℝ × ℝ))
      (x : Set.Icc (-X) X), f ∈ A → f x ∈ Q := by
    rintro f x ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    have hv := truncOp_mapsTo hR hc cfg hX hu
    have hbd := hv.1 x
    change (0 ≤ (truncOp P θ c cfg X u x).1 ∧ (truncOp P θ c cfg X u x).1 ≤ P.s0) ∧
      (0 ≤ (truncOp P θ c cfg X u x).2 ∧ (truncOp P θ c cfg X u x).2 ≤ cfg.I₀)
    refine ⟨⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ x.1).trans hbd.1,
      by simpa only [upperS_apply] using hbd.2.1⟩,
      ⟨(lowerI_nonneg _ cfg.ε₂ cfg.M₂ x.1).trans hbd.2.2.1,
      hbd.2.2.2.trans (upperI_le_const _ _ x.1)⟩⟩
  have hA_eq : Equicontinuous ((↑) : A → Set.Icc (-X) X → ℝ × ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), ?_⟩
    rintro y hy ⟨f, u, hu, rfl⟩
    rcases hu with ⟨v, hv, rfl⟩
    have hdist : dist (truncOp P θ c cfg X v y) (truncOp P θ c cfg X v x) ≤ M * dist y x :=
      hLip v hv y x
    have hm : M * dist y x < (M + 1) * (ε / (M + 1)) := by
      have h1 : M * dist y x ≤ (M + 1) * dist y x :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      have h2 : (M + 1) * dist y x < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_left hy (by positivity)
      exact h1.trans_lt h2
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    exact (dist_comm _ _).trans_lt (hdist.trans_lt hm)
  have hA_comp : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli Q hQ A hA_in hA_eq
  have he_symm_img :
      e.symm '' closure A = closure (truncOp P θ c cfg X '' truncWaveSet P θ c cfg X) := by
    have hcl : e.symm '' closure A = closure (e.symm '' A) :=
      e.toHomeomorph.symm.image_closure A
    rw [hcl]
    congr 1
    ext v
    dsimp only [A, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, ⟨w, hw, rfl⟩, rfl⟩
      simpa only [e.symm_apply_apply] using hw
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
  rw [← he_symm_img]
  exact hA_comp.image e.symm.continuous

/-- Schauder fixed-point existence: for `1 < ℜ₀`, `c > critWaveSpeed P θ`, and
`X > truncThreshold cfg`, the repaired truncated operator `truncOp` admits a fixed point in
`truncWaveSet P θ c cfg X`. -/
theorem exists_truncFixedPoint {P : SIRWaveParams} {θ c : ℝ} (hR : 1 < P.basicReprodNum)
    (hc : critWaveSpeed P θ < c) (cfg : SubSuperConfig P θ c) {X : ℝ}
    (hX : truncThreshold cfg < X) :
    ∃ u ∈ truncWaveSet P θ c cfg X, Function.IsFixedPt (truncOp P θ c cfg X) u := by
  have : CompactSpace (Set.Icc (-X) X) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_truncWaveSet P θ c cfg X) (convex_truncWaveSet P θ c cfg X)
    (nonempty_truncWaveSet P θ c cfg X) (continuousOn_truncOp hR hc hX)
    (truncOp_mapsTo hR hc cfg hX) (isCompact_closure_image_truncOp hR hc hX)

/-! ### 2. Interior differential equations and uniform `C^{1,1}` a priori bounds -/

lemma truncFixedPoint_eq_truncOpFun₁ {P : SIRWaveParams} {θ c X : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) {cfg : SubSuperConfig P θ c}
    (hX : truncThreshold cfg < X) {u : C(Set.Icc (-X) X, ℝ × ℝ)}
    (hu : u ∈ truncWaveSet P θ c cfg X) (hfix : IsFixedPt (truncOp P θ c cfg X) u)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-X) X) :
    truncExtendS P cfg.ε₁ cfg.M₁ X u ξ =
      truncOpFun₁ P θ c cfg X (truncExtendS P cfg.ε₁ cfg.M₁ X u)
        (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) ξ := by
  rw [truncExtendS_apply, truncExtend_of_mem_Icc X _ _ (fun x hx ↦ (hu.2 x hx).1) hξ,
    show (u ⟨ξ, hξ⟩).1 = (truncOp P θ c cfg X u ⟨ξ, hξ⟩).1 from
      congrArg (fun v ↦ (v ⟨ξ, hξ⟩).1) hfix.eq.symm,
    truncOp_apply_fst_of_mem hR hc hX hu ⟨ξ, hξ⟩]

lemma truncFixedPoint_eq_truncOpFun₂ {P : SIRWaveParams} {θ c X : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) {cfg : SubSuperConfig P θ c}
    (hX : truncThreshold cfg < X) {u : C(Set.Icc (-X) X, ℝ × ℝ)}
    (hu : u ∈ truncWaveSet P θ c cfg X) (hfix : IsFixedPt (truncOp P θ c cfg X) u)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-X) X) :
    truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ =
      truncOpFun₂ P θ c cfg X (truncExtendS P cfg.ε₁ cfg.M₁ X u)
        (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) ξ := by
  rw [truncExtendI_apply, truncExtend_of_mem_Icc X _ _ (fun x hx ↦ (hu.2 x hx).2) hξ,
    show (u ⟨ξ, hξ⟩).2 = (truncOp P θ c cfg X u ⟨ξ, hξ⟩).2 from
      congrArg (fun v ↦ (v ⟨ξ, hξ⟩).2) hfix.eq.symm,
    truncOp_apply_snd_of_mem hR hc hX hu ⟨ξ, hξ⟩]

/-- On `(-X, X)`, the extended fixed point `S_X` is differentiable and solves the first traveling
wave ODE. -/
theorem hasDerivAt_truncExtendS_Ioo {P : SIRWaveParams} {θ c X : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) {cfg : SubSuperConfig P θ c}
    (hX : truncThreshold cfg < X) {u : C(Set.Icc (-X) X, ℝ × ℝ)}
    (hu : u ∈ truncWaveSet P θ c cfg X) (hfix : IsFixedPt (truncOp P θ c cfg X) u)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-X) X) :
    HasDerivAt (truncExtendS P cfg.ε₁ cfg.M₁ X u)
      ((P.d₁ * waveShiftOp θ (truncExtendS P cfg.ε₁ cfg.M₁ X u) ξ + P.Λ -
          sirIncidence P (truncExtendS P cfg.ε₁ cfg.M₁ X u ξ)
            (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ) -
          P.μ₁ * truncExtendS P cfg.ε₁ cfg.M₁ X u ξ) / c) ξ := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
  have hden : ∀ η, 1 + P.α * ψ η ≠ 0 := fun η ↦ (P.one_add_α_mul_pos
    ((lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans (truncExtendI_bounds hR hc hX hu η).1)).ne'
  have hd := hasDerivAt_truncOpFun₁ P θ hc_pos.ne' cfg X (continuous_truncExtendS hX hu)
    (continuous_truncExtendI hX hu) hden ξ
  have hev : truncExtendS P cfg.ε₁ cfg.M₁ X u =ᶠ[𝓝 ξ] truncOpFun₁ P θ c cfg X φ ψ := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with η hη
    exact truncFixedPoint_eq_truncOpFun₁ hR hc hX hu hfix ⟨hη.1.le, hη.2.le⟩
  have hval : truncOpFun₁ P θ c cfg X φ ψ ξ = φ ξ :=
    (truncFixedPoint_eq_truncOpFun₁ hR hc hX hu hfix ⟨hξ.1.le, hξ.2.le⟩).symm
  have hrhs :
      (truncH₁ P θ φ ψ ξ - truncRate₁ P * truncOpFun₁ P θ c cfg X φ ψ ξ) / c =
        (P.d₁ * waveShiftOp θ φ ξ + P.Λ - sirIncidence P (φ ξ) (ψ ξ) - P.μ₁ * φ ξ) / c := by
    rw [hval, truncH₁_sub_truncRate₁_mul]
  exact hrhs ▸ hd.congr_of_eventuallyEq hev

/-- On `(-X, X)`, the extended fixed point `I_X` is differentiable and solves the second traveling
wave ODE. -/
theorem hasDerivAt_truncExtendI_Ioo {P : SIRWaveParams} {θ c X : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) {cfg : SubSuperConfig P θ c}
    (hX : truncThreshold cfg < X) {u : C(Set.Icc (-X) X, ℝ × ℝ)}
    (hu : u ∈ truncWaveSet P θ c cfg X) (hfix : IsFixedPt (truncOp P θ c cfg X) u)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-X) X) :
    HasDerivAt (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u)
      ((P.d₂ * waveShiftOp θ (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) ξ +
          sirIncidence P (truncExtendS P cfg.ε₁ cfg.M₁ X u ξ)
            (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ) -
          P.μ₂ * truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ) / c) ξ := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
  have hden : ∀ η, 1 + P.α * ψ η ≠ 0 := fun η ↦ (P.one_add_α_mul_pos
    ((lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans (truncExtendI_bounds hR hc hX hu η).1)).ne'
  have hd := hasDerivAt_truncOpFun₂ P θ hc_pos.ne' cfg X (continuous_truncExtendS hX hu)
    (continuous_truncExtendI hX hu) hden ξ
  have hev : truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u =ᶠ[𝓝 ξ]
      truncOpFun₂ P θ c cfg X φ ψ := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with η hη
    exact truncFixedPoint_eq_truncOpFun₂ hR hc hX hu hfix ⟨hη.1.le, hη.2.le⟩
  have hval : truncOpFun₂ P θ c cfg X φ ψ ξ = ψ ξ :=
    (truncFixedPoint_eq_truncOpFun₂ hR hc hX hu hfix ⟨hξ.1.le, hξ.2.le⟩).symm
  have hrhs :
      (truncH₂ P θ φ ψ ξ - truncRate₂ P * truncOpFun₂ P θ c cfg X φ ψ ξ) / c =
        (P.d₂ * waveShiftOp θ ψ ξ + sirIncidence P (φ ξ) (ψ ξ) - P.μ₂ * ψ ξ) / c := by
    rw [hval, truncH₂_sub_truncRate₂_mul]
  exact hrhs ▸ hd.congr_of_eventuallyEq hev

private lemma abs_sub_le_of_three_pieces {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (h1 : ∀ x y, x ≤ y → y ≤ a → |f x - f y| ≤ L * (y - x))
    (h2 : ∀ x y, a ≤ x → x ≤ y → y ≤ b → |f x - f y| ≤ L * (y - x))
    (h3 : ∀ x y, b ≤ x → x ≤ y → |f x - f y| ≤ L * (y - x))
    (x y : ℝ) : |f x - f y| ≤ L * |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact this hab hL h1 h2 h3 y x (le_of_not_ge hxy)
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (f x)]
  by_cases hya : y ≤ a
  · rw [abs_sub_comm (f y)]; exact h1 x y hxy hya
  have hay : a < y := lt_of_not_ge hya
  by_cases hxa : x ≤ a
  · by_cases hyb : y ≤ b
    · have ha_1 := h1 x a hxa le_rfl
      have ha_2 := h2 a y le_rfl hay.le hyb
      rw [abs_sub_comm (f x) (f a)] at ha_1
      rw [abs_sub_comm (f a) (f y)] at ha_2
      calc |f y - f x| ≤ |f y - f a| + |f a - f x| := abs_sub_le _ _ _
        _ ≤ L * (y - a) + L * (a - x) := add_le_add ha_2 ha_1
        _ = L * (y - x) := by ring
    · have hby : b < y := lt_of_not_ge hyb
      have ha_1 := h1 x a hxa le_rfl
      have ha_2 := h2 a b le_rfl hab le_rfl
      have ha_3 := h3 b y le_rfl hby.le
      rw [abs_sub_comm (f x) (f a)] at ha_1
      rw [abs_sub_comm (f a) (f b)] at ha_2
      rw [abs_sub_comm (f b) (f y)] at ha_3
      calc |f y - f x| ≤ |f y - f b| + |f b - f x| := abs_sub_le _ _ _
        _ ≤ |f y - f b| + (|f b - f a| + |f a - f x|) :=
            add_le_add_right (abs_sub_le _ _ _) _
        _ ≤ L * (y - b) + (L * (b - a) + L * (a - x)) :=
            add_le_add ha_3 (add_le_add ha_2 ha_1)
        _ = L * (y - x) := by ring
  · have hax : a < x := lt_of_not_ge hxa
    by_cases hyb : y ≤ b
    · rw [abs_sub_comm (f y)]; exact h2 x y hax.le hxy hyb
    · have hby : b < y := lt_of_not_ge hyb
      by_cases hxb : x ≤ b
      · have hb_1 := h2 x b hax.le hxb le_rfl
        have hb_2 := h3 b y le_rfl hby.le
        rw [abs_sub_comm (f x) (f b)] at hb_1
        rw [abs_sub_comm (f b) (f y)] at hb_2
        calc |f y - f x| ≤ |f y - f b| + |f b - f x| := abs_sub_le _ _ _
          _ ≤ L * (y - b) + L * (b - x) := add_le_add hb_2 hb_1
          _ = L * (y - x) := by ring
      · rw [abs_sub_comm (f y)]; exact h3 x y (lt_of_not_ge hxb).le hxy

private lemma abs_sub_le_of_Ioo_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ} (_hC : 0 ≤ C)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ ξ ∈ Set.Ioo a b, HasDerivAt f (f' ξ) ξ)
    (hbd : ∀ ξ ∈ Set.Ioo a b, |f' ξ| ≤ C)
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    |f x - f y| ≤ C * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hsub : Set.Icc x y ⊆ Set.Icc a b := fun t ht ↦ ⟨hx.trans ht.1, ht.2.trans hy⟩
  have hsub_oo : Set.Ioo x y ⊆ Set.Ioo a b :=
    fun t ht ↦ ⟨lt_of_le_of_lt hx ht.1, lt_of_lt_of_le ht.2 hy⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hcont.mono hsub)
    (fun t ht ↦ hdiff t (hsub_oo ht))
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hrew : f y - f x = f' ξ * (y - x) := ((eq_div_iff hpos.ne').mp hslope).symm
  rw [abs_sub_comm (f x), hrew, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right (hbd ξ (hsub_oo hξ)) hpos.le

/-- Uniform interior derivative bounds and global Lipschitz constants (independent of `X`) for
every fixed point `(S_X, I_X)` of `truncOp`. -/
theorem truncFixedPoint_lipschitz_global {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (cfg : SubSuperConfig P θ c) :
    ∃ (B₁ B₂ L_S L_I : ℝ), 0 < B₁ ∧ 0 < B₂ ∧ 0 < L_S ∧ 0 < L_I ∧
      ∀ {X : ℝ}, truncThreshold cfg < X →
        ∀ {u : C(Set.Icc (-X) X, ℝ × ℝ)}, u ∈ truncWaveSet P θ c cfg X →
          IsFixedPt (truncOp P θ c cfg X) u →
          (∀ ξ ∈ Set.Ioo (-X) X,
            |deriv (truncExtendS P cfg.ε₁ cfg.M₁ X u) ξ| ≤ B₁ ∧
              |deriv (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) ξ| ≤ B₂) ∧
          (∀ x y : ℝ,
            |truncExtendS P cfg.ε₁ cfg.M₁ X u x - truncExtendS P cfg.ε₁ cfg.M₁ X u y| ≤
              L_S * |x - y| ∧
            |truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u x -
                truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u y| ≤
              L_I * |x - y|) := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  have hlam₁ : 0 < subRootLambda₁ P θ c := subRootLambda₁_pos hR hc
  let B₁ : ℝ := ((8 * P.d₁ + P.μ₁) * P.s0 + P.Λ + P.β * P.s0 * cfg.I₀) / c
  let B₂ : ℝ := ((8 * P.d₂ + P.μ₂) * cfg.I₀ + P.β * P.s0 * cfg.I₀) / c
  let L_S : ℝ := max B₁ (P.s0 * cfg.M₁ * cfg.ε₁)
  let L_I : ℝ := max B₂ (subRootLambda₁ P θ c + cfg.M₂ * (subRootLambda₁ P θ c + cfg.ε₂))
  have hB₁_pos : 0 < B₁ := by
    have hd₁ := P.hd₁; have hμ₁ := P.hμ₁; have hs₀ := P.s0_pos; have hΛ := P.hΛ
    have hβ := P.hβ; have hI₀ := cfg.hI₀_pos; positivity
  have hB₂_pos : 0 < B₂ := by
    have hd₂ := P.hd₂; have hμ₂ := P.hμ₂; have hI₀ := cfg.hI₀_pos
    have hβ := P.hβ; have hs₀ := P.s0_pos; positivity
  have hL_S_pos : 0 < L_S := hB₁_pos.trans_le (le_max_left _ _)
  have hL_I_pos : 0 < L_I := hB₂_pos.trans_le (le_max_left _ _)
  refine ⟨B₁, B₂, L_S, L_I, hB₁_pos, hB₂_pos, hL_S_pos, hL_I_pos, fun {X} hX {u} hu hfix ↦ ?_⟩
  obtain ⟨hXpos, h𝔅₁_gt, _, h𝔅₂_gt, _⟩ := truncThreshold_lt_properties hX
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
  have hφ_cont : Continuous φ := continuous_truncExtendS hX hu
  have hψ_cont : Continuous ψ := continuous_truncExtendI hX hu
  have hφ_bd : ∀ η, 0 ≤ φ η ∧ φ η ≤ P.s0 := truncExtendS_nonneg_le_s0 hX hu
  have hψ_bd : ∀ η, 0 ≤ ψ η ∧ ψ η ≤ cfg.I₀ := truncExtendI_nonneg_le_I₀ hR hc hX hu
  have hIoo_deriv : ∀ ξ ∈ Set.Ioo (-X) X, |deriv φ ξ| ≤ B₁ ∧ |deriv ψ ξ| ≤ B₂ := by
    intro ξ hξ
    have hdφ := (hasDerivAt_truncExtendS_Ioo hR hc hX hu hfix hξ).deriv
    have hdψ := (hasDerivAt_truncExtendI_Ioo hR hc hX hu hfix hξ).deriv
    have hws_φ : |waveShiftOp θ φ ξ| ≤ 8 * P.s0 := by
      rw [waveShiftOp_apply]
      have hs1 : φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) +
          φ (ξ - Real.cos θ) ≤ 4 * P.s0 := by
        linarith [(hφ_bd (ξ + Real.sin θ)).2, (hφ_bd (ξ - Real.sin θ)).2,
          (hφ_bd (ξ + Real.cos θ)).2, (hφ_bd (ξ - Real.cos θ)).2]
      have hs0 : 0 ≤ φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) +
          φ (ξ - Real.cos θ) := by
        linarith [(hφ_bd (ξ + Real.sin θ)).1, (hφ_bd (ξ - Real.sin θ)).1,
          (hφ_bd (ξ + Real.cos θ)).1, (hφ_bd (ξ - Real.cos θ)).1]
      exact abs_le.mpr ⟨by linarith [(hφ_bd ξ).2], by linarith [(hφ_bd ξ).1]⟩
    have hws_ψ : |waveShiftOp θ ψ ξ| ≤ 8 * cfg.I₀ := by
      rw [waveShiftOp_apply]
      have hs1 : ψ (ξ + Real.sin θ) + ψ (ξ - Real.sin θ) + ψ (ξ + Real.cos θ) +
          ψ (ξ - Real.cos θ) ≤ 4 * cfg.I₀ := by
        linarith [(hψ_bd (ξ + Real.sin θ)).2, (hψ_bd (ξ - Real.sin θ)).2,
          (hψ_bd (ξ + Real.cos θ)).2, (hψ_bd (ξ - Real.cos θ)).2]
      have hs0 : 0 ≤ ψ (ξ + Real.sin θ) + ψ (ξ - Real.sin θ) + ψ (ξ + Real.cos θ) +
          ψ (ξ - Real.cos θ) := by
        linarith [(hψ_bd (ξ + Real.sin θ)).1, (hψ_bd (ξ - Real.sin θ)).1,
          (hψ_bd (ξ + Real.cos θ)).1, (hψ_bd (ξ - Real.cos θ)).1]
      exact abs_le.mpr ⟨by linarith [(hψ_bd ξ).2], by linarith [(hψ_bd ξ).1]⟩
    have hinc_bd : |sirIncidence P (φ ξ) (ψ ξ)| ≤ P.β * P.s0 * cfg.I₀ := by
      rw [abs_of_nonneg (sirIncidence_nonneg P (hφ_bd ξ).1 (hψ_bd ξ).1)]
      exact (sirIncidence_le_mul P (hφ_bd ξ).1 (hψ_bd ξ).1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_bd ξ).2 P.hβ.le) (hψ_bd ξ).2
          (hψ_bd ξ).1 (mul_nonneg P.hβ.le P.s0_pos.le))
    refine ⟨?_, ?_⟩
    · rw [hdφ, abs_div, abs_of_pos hc_pos]
      refine div_le_div_of_nonneg_right ?_ hc_pos.le
      have h1 : |P.d₁ * waveShiftOp θ φ ξ| ≤ 8 * P.d₁ * P.s0 := by
        rw [abs_mul, abs_of_pos P.hd₁]; nlinarith [P.hd₁]
      have h2 : |P.μ₁ * φ ξ| ≤ P.μ₁ * P.s0 := by
        rw [abs_mul, abs_of_pos P.hμ₁, abs_of_nonneg (hφ_bd ξ).1]
        exact mul_le_mul_of_nonneg_left (hφ_bd ξ).2 P.hμ₁.le
      have t1 : |P.d₁ * waveShiftOp θ φ ξ + P.Λ| ≤ 8 * P.d₁ * P.s0 + P.Λ :=
        (abs_add_le _ _).trans (by rw [abs_of_pos P.hΛ]; linarith)
      have t2 : |P.d₁ * waveShiftOp θ φ ξ + P.Λ - sirIncidence P (φ ξ) (ψ ξ)| ≤
          8 * P.d₁ * P.s0 + P.Λ + P.β * P.s0 * cfg.I₀ := (abs_sub _ _).trans (by linarith)
      have t3 := (abs_sub _ _).trans (add_le_add t2 h2)
      exact t3.trans_eq (by ring)
    · rw [hdψ, abs_div, abs_of_pos hc_pos]
      refine div_le_div_of_nonneg_right ?_ hc_pos.le
      have h1 : |P.d₂ * waveShiftOp θ ψ ξ| ≤ 8 * P.d₂ * cfg.I₀ := by
        rw [abs_mul, abs_of_pos P.hd₂]; nlinarith [P.hd₂]
      have h2 : |P.μ₂ * ψ ξ| ≤ P.μ₂ * cfg.I₀ := by
        rw [abs_mul, abs_of_pos P.hμ₂, abs_of_nonneg (hψ_bd ξ).1]
        exact mul_le_mul_of_nonneg_left (hψ_bd ξ).2 P.hμ₂.le
      have t1 : |P.d₂ * waveShiftOp θ ψ ξ + sirIncidence P (φ ξ) (ψ ξ)| ≤
          8 * P.d₂ * cfg.I₀ + P.β * P.s0 * cfg.I₀ := (abs_add_le _ _).trans (by linarith)
      have t2 := (abs_sub _ _).trans (add_le_add t1 h2)
      exact t2.trans_eq (by ring)
  have hS_lip_1 : ∀ x y : ℝ, x ≤ y → y ≤ -X → |φ x - φ y| ≤ L_S * (y - x) := by
    intro x y hxy hy
    have hlo : ∀ t ≤ -X, φ t = P.s0 * (1 - cfg.M₁ * Real.exp (cfg.ε₁ * t)) := fun t ht ↦ by
      rw [show φ t = lowerS P cfg.ε₁ cfg.M₁ t from truncExtend_of_le_neg X _ _ ht]
      exact lowerS_of_lt_cornerSLow P cfg.hε₁_pos (zero_lt_one.trans cfg.hM₁_gt_one)
        (ht.trans_lt h𝔅₁_gt)
    have hcont_lo : ContinuousOn φ (Set.Icc x y) := hφ_cont.continuousOn
    let g' : ℝ → ℝ := fun t ↦ -(P.s0 * cfg.M₁ * cfg.ε₁ * Real.exp (cfg.ε₁ * t))
    have hdiff_lo : ∀ t ∈ Set.Ioo x y, HasDerivAt φ (g' t) t := fun t ht ↦ by
      have ht_neg : t < -X := ht.2.trans_le hy
      have hev : φ =ᶠ[𝓝 t] fun s ↦ P.s0 * (1 - cfg.M₁ * Real.exp (cfg.ε₁ * s)) := by
        filter_upwards [isOpen_Iio.mem_nhds ht_neg] with s hs
        exact hlo s hs.le
      have hexp : HasDerivAt (fun s ↦ Real.exp (cfg.ε₁ * s))
          (cfg.ε₁ * Real.exp (cfg.ε₁ * t)) t := by
        have hlin : HasDerivAt (fun s ↦ cfg.ε₁ * s) cfg.ε₁ t := by
          simpa using (hasDerivAt_id t).const_mul cfg.ε₁
        exact mul_comm (Real.exp (cfg.ε₁ * t)) cfg.ε₁ ▸ hlin.exp
      have hd : HasDerivAt (fun s ↦ P.s0 * (1 - cfg.M₁ * Real.exp (cfg.ε₁ * s))) (g' t) t := by
        have h0 := ((hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul cfg.M₁)).const_mul P.s0
        convert h0 using 1
        dsimp only [g']
        ring
      exact hd.congr_of_eventuallyEq hev
    have hg'_bd : ∀ t ∈ Set.Ioo x y, |g' t| ≤ L_S := fun t ht ↦ by
      have ht_nonpos : t ≤ 0 := (ht.2.le.trans hy).trans (by linarith)
      have hexp_le : Real.exp (cfg.ε₁ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos cfg.hε₁_pos.le ht_nonpos)
      have hnonneg : 0 ≤ P.s0 * cfg.M₁ * cfg.ε₁ * Real.exp (cfg.ε₁ * t) := by
        have hs₀ := P.s0_pos; have hM₁ := cfg.hM₁_gt_one; have hε₁ := cfg.hε₁_pos; positivity
      rw [show g' t = -(P.s0 * cfg.M₁ * cfg.ε₁ * Real.exp (cfg.ε₁ * t)) from rfl,
        abs_neg, abs_of_nonneg hnonneg]
      have hprod : P.s0 * cfg.M₁ * cfg.ε₁ * Real.exp (cfg.ε₁ * t) ≤ P.s0 * cfg.M₁ * cfg.ε₁ := by
        simpa using mul_le_mul_of_nonneg_left hexp_le
          (mul_nonneg (mul_nonneg P.s0_pos.le (zero_lt_one.trans cfg.hM₁_gt_one).le)
            cfg.hε₁_pos.le)
      exact hprod.trans (le_max_right _ _)
    exact abs_sub_le_of_Ioo_hasDerivAt hL_S_pos.le hcont_lo hdiff_lo hg'_bd le_rfl hxy le_rfl
  have hS_lip_2 : ∀ x y : ℝ, -X ≤ x → x ≤ y → y ≤ X → |φ x - φ y| ≤ L_S * (y - x) :=
    fun x y hx hxy hy ↦ abs_sub_le_of_Ioo_hasDerivAt hL_S_pos.le hφ_cont.continuousOn
      (fun ξ hξ ↦ hasDerivAt_truncExtendS_Ioo hR hc hX hu hfix hξ)
      (fun ξ hξ ↦ by
        have hb := (hIoo_deriv ξ hξ).1
        rw [(hasDerivAt_truncExtendS_Ioo hR hc hX hu hfix hξ).deriv] at hb
        exact hb.trans (le_max_left _ _)) hx hxy hy
  have hS_lip_3 : ∀ x y : ℝ, X ≤ x → x ≤ y → |φ x - φ y| ≤ L_S * (y - x) := by
    intro x y hx hxy
    have hfx : φ x = (u ⟨X, ⟨by linarith, le_rfl⟩⟩).1 :=
      truncExtend_of_ge X hXpos _ _ hx
    have hfy : φ y = (u ⟨X, ⟨by linarith, le_rfl⟩⟩).1 :=
      truncExtend_of_ge X hXpos _ _ (hx.trans hxy)
    rw [hfx, hfy, sub_self, abs_zero]
    exact mul_nonneg hL_S_pos.le (sub_nonneg.mpr hxy)
  have hI_lip_1 : ∀ x y : ℝ, x ≤ y → y ≤ -X → |ψ x - ψ y| ≤ L_I * (y - x) := by
    intro x y hxy hy
    have hlo : ∀ t ≤ -X, ψ t =
        Real.exp (subRootLambda₁ P θ c * t) * (1 - cfg.M₂ * Real.exp (cfg.ε₂ * t)) := fun t ht ↦ by
      rw [show ψ t = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ t from
        truncExtend_of_le_neg X _ _ ht]
      exact lowerI_of_lt_cornerILow cfg.hε₂_pos (zero_lt_one.trans cfg.hM₂_gt_one)
        (ht.trans_lt h𝔅₂_gt)
    have hcont_lo : ContinuousOn ψ (Set.Icc x y) := hψ_cont.continuousOn
    let g' : ℝ → ℝ := fun t ↦
      subRootLambda₁ P θ c * Real.exp (subRootLambda₁ P θ c * t) -
        cfg.M₂ * (subRootLambda₁ P θ c + cfg.ε₂) *
          Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * t)
    have hdiff_lo : ∀ t ∈ Set.Ioo x y, HasDerivAt ψ (g' t) t := fun t ht ↦ by
      have ht_neg : t < -X := ht.2.trans_le hy
      have hev : ψ =ᶠ[𝓝 t] fun s ↦
          Real.exp (subRootLambda₁ P θ c * s) -
            cfg.M₂ * Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * s) := by
        filter_upwards [isOpen_Iio.mem_nhds ht_neg] with s hs
        rw [hlo s hs.le, mul_sub, mul_one, ← mul_assoc, mul_comm _ cfg.M₂, mul_assoc,
          ← Real.exp_add, add_mul]
      have hd₁ : HasDerivAt (fun s ↦ Real.exp (subRootLambda₁ P θ c * s))
          (subRootLambda₁ P θ c * Real.exp (subRootLambda₁ P θ c * t)) t := by
        have hlin : HasDerivAt (fun s ↦ subRootLambda₁ P θ c * s) (subRootLambda₁ P θ c) t := by
          simpa using (hasDerivAt_id t).const_mul (subRootLambda₁ P θ c)
        exact mul_comm (Real.exp (subRootLambda₁ P θ c * t)) (subRootLambda₁ P θ c) ▸ hlin.exp
      have hd₂ : HasDerivAt (fun s ↦ Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * s))
          ((subRootLambda₁ P θ c + cfg.ε₂) *
            Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * t)) t := by
        have hlin : HasDerivAt (fun s ↦ (subRootLambda₁ P θ c + cfg.ε₂) * s)
            (subRootLambda₁ P θ c + cfg.ε₂) t := by
          simpa using (hasDerivAt_id t).const_mul (subRootLambda₁ P θ c + cfg.ε₂)
        exact mul_comm (Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * t))
          (subRootLambda₁ P θ c + cfg.ε₂) ▸ hlin.exp
      have hd : HasDerivAt (fun s ↦ Real.exp (subRootLambda₁ P θ c * s) -
          cfg.M₂ * Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * s)) (g' t) t := by
        convert hd₁.sub (hd₂.const_mul cfg.M₂) using 1
        dsimp only [g']
        ring
      exact hd.congr_of_eventuallyEq hev
    have hg'_bd : ∀ t ∈ Set.Ioo x y, |g' t| ≤ L_I := fun t ht ↦ by
      have ht_nonpos : t ≤ 0 := (ht.2.le.trans hy).trans (by linarith)
      have he1 : Real.exp (subRootLambda₁ P θ c * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam₁.le ht_nonpos)
      have he2 : Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (add_pos hlam₁ cfg.hε₂_pos).le ht_nonpos)
      have hb₁ : |subRootLambda₁ P θ c * Real.exp (subRootLambda₁ P θ c * t)| ≤
          subRootLambda₁ P θ c := by
        rw [abs_mul, abs_of_pos hlam₁, abs_of_pos (Real.exp_pos _)]
        simpa using mul_le_of_le_one_right hlam₁.le he1
      have hb₂ : |cfg.M₂ * (subRootLambda₁ P θ c + cfg.ε₂) *
          Real.exp ((subRootLambda₁ P θ c + cfg.ε₂) * t)| ≤
          cfg.M₂ * (subRootLambda₁ P θ c + cfg.ε₂) := by
        have hcoef : 0 ≤ cfg.M₂ * (subRootLambda₁ P θ c + cfg.ε₂) :=
          mul_nonneg (zero_lt_one.trans cfg.hM₂_gt_one).le (add_pos hlam₁ cfg.hε₂_pos).le
        rw [abs_mul, abs_of_nonneg hcoef, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right hcoef he2
      exact ((abs_sub _ _).trans (add_le_add hb₁ hb₂)).trans (le_max_right _ _)
    exact abs_sub_le_of_Ioo_hasDerivAt hL_I_pos.le hcont_lo hdiff_lo hg'_bd le_rfl hxy le_rfl
  have hI_lip_2 : ∀ x y : ℝ, -X ≤ x → x ≤ y → y ≤ X → |ψ x - ψ y| ≤ L_I * (y - x) :=
    fun x y hx hxy hy ↦ abs_sub_le_of_Ioo_hasDerivAt hL_I_pos.le hψ_cont.continuousOn
      (fun ξ hξ ↦ hasDerivAt_truncExtendI_Ioo hR hc hX hu hfix hξ)
      (fun ξ hξ ↦ by
        have hb := (hIoo_deriv ξ hξ).2
        rw [(hasDerivAt_truncExtendI_Ioo hR hc hX hu hfix hξ).deriv] at hb
        exact hb.trans (le_max_left _ _)) hx hxy hy
  have hI_lip_3 : ∀ x y : ℝ, X ≤ x → x ≤ y → |ψ x - ψ y| ≤ L_I * (y - x) := by
    intro x y hx hxy
    have hfx : ψ x = (u ⟨X, ⟨by linarith, le_rfl⟩⟩).2 :=
      truncExtend_of_ge X hXpos _ _ hx
    have hfy : ψ y = (u ⟨X, ⟨by linarith, le_rfl⟩⟩).2 :=
      truncExtend_of_ge X hXpos _ _ (hx.trans hxy)
    rw [hfx, hfy, sub_self, abs_zero]
    exact mul_nonneg hL_I_pos.le (sub_nonneg.mpr hxy)
  exact ⟨hIoo_deriv, fun x y ↦
    ⟨abs_sub_le_of_three_pieces (by linarith) hL_S_pos.le hS_lip_1 hS_lip_2 hS_lip_3 x y,
     abs_sub_le_of_three_pieces (by linarith) hL_I_pos.le hI_lip_1 hI_lip_2 hI_lip_3 x y⟩⟩

/-- The `C^{1,1}([-T, T])` norm `max |f| + max |f'| + sup_{x ≠ y} |f'(x) - f'(y)| / |x - y|`
defined via `sSup`. -/
noncomputable def c11NormOn (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.Icc (-T) T) +
    sSup ((fun x ↦ |deriv f x|) '' Set.Icc (-T) T) +
    sSup { r : ℝ | ∃ x ∈ Set.Icc (-T) T, ∃ y ∈ Set.Icc (-T) T, x ≠ y ∧
      r = |deriv f x - deriv f y| / |x - y| }

lemma c11NormOn_def (T : ℝ) (f : ℝ → ℝ) :
    c11NormOn T f =
      sSup ((fun x ↦ |f x|) '' Set.Icc (-T) T) +
        sSup ((fun x ↦ |deriv f x|) '' Set.Icc (-T) T) +
        sSup { r : ℝ | ∃ x ∈ Set.Icc (-T) T, ∃ y ∈ Set.Icc (-T) T, x ≠ y ∧
          r = |deriv f x - deriv f y| / |x - y| } :=
  rfl

private lemma c11NormOn_le_of_bounds {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    {M₀ M₁ M₂ : ℝ}
    (hf₀ : ∀ x ∈ Set.Icc (-T) T, |f x| ≤ M₀)
    (hf₁ : ∀ x ∈ Set.Icc (-T) T, |deriv f x| ≤ M₁)
    (hf₂ : ∀ x ∈ Set.Icc (-T) T, ∀ y ∈ Set.Icc (-T) T, |deriv f x - deriv f y| ≤ M₂ * |x - y|) :
    c11NormOn T f ≤ M₀ + M₁ + M₂ := by
  rw [c11NormOn_def]
  have h0ne : (Set.Icc (-T) T).Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  have hs0 : sSup ((fun x ↦ |f x|) '' Set.Icc (-T) T) ≤ M₀ := by
    refine csSup_le (h0ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf₀ x hx
  have hs1 : sSup ((fun x ↦ |deriv f x|) '' Set.Icc (-T) T) ≤ M₁ := by
    refine csSup_le (h0ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf₁ x hx
  have hne2 : { r : ℝ | ∃ x ∈ Set.Icc (-T) T, ∃ y ∈ Set.Icc (-T) T, x ≠ y ∧
      r = |deriv f x - deriv f y| / |x - y| }.Nonempty :=
    ⟨|deriv f (-T) - deriv f T| / |-T - T|,
      -T, ⟨le_rfl, by linarith⟩, T, ⟨by linarith, le_rfl⟩, by linarith, rfl⟩
  have hs2 : sSup { r : ℝ | ∃ x ∈ Set.Icc (-T) T, ∃ y ∈ Set.Icc (-T) T, x ≠ y ∧
      r = |deriv f x - deriv f y| / |x - y| } ≤ M₂ := by
    refine csSup_le hne2 ?_
    rintro _ ⟨x, hx, y, hy, hne, rfl⟩
    rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
    exact hf₂ x hx y hy
  linarith

private lemma abs_waveShiftOp_sub_le {θ L : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) (ξ ρ : ℝ) :
    |waveShiftOp θ f ξ - waveShiftOp θ f ρ| ≤ 8 * L * |ξ - ρ| := by
  have heq :
      waveShiftOp θ f ξ - waveShiftOp θ f ρ =
        ((f (ξ + Real.sin θ) - f (ρ + Real.sin θ)) +
          (f (ξ - Real.sin θ) - f (ρ - Real.sin θ))) +
        ((f (ξ + Real.cos θ) - f (ρ + Real.cos θ)) +
          (f (ξ - Real.cos θ) - f (ρ - Real.cos θ))) -
        4 * (f ξ - f ρ) := by
    simp only [waveShiftOp_apply]; ring
  rw [heq]
  have h1 := hf (ξ + Real.sin θ) (ρ + Real.sin θ)
  have h2 := hf (ξ - Real.sin θ) (ρ - Real.sin θ)
  have h3 := hf (ξ + Real.cos θ) (ρ + Real.cos θ)
  have h4 := hf (ξ - Real.cos θ) (ρ - Real.cos θ)
  have h0 := hf ξ ρ
  have ha1 : (ξ + Real.sin θ) - (ρ + Real.sin θ) = ξ - ρ := by ring
  have ha2 : (ξ - Real.sin θ) - (ρ - Real.sin θ) = ξ - ρ := by ring
  have ha3 : (ξ + Real.cos θ) - (ρ + Real.cos θ) = ξ - ρ := by ring
  have ha4 : (ξ - Real.cos θ) - (ρ - Real.cos θ) = ξ - ρ := by ring
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4
  have t1 := (abs_add_le _ _).trans (add_le_add h1 h2)
  have t2 := (abs_add_le _ _).trans (add_le_add h3 h4)
  have t12 := (abs_add_le _ _).trans (add_le_add t1 t2)
  have t4 : |4 * (f ξ - f ρ)| ≤ 4 * L * |ξ - ρ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform `C^{1,1}([-T, T])` a priori bound: there exists `N > 0` independent of
`X > truncThreshold cfg` and `0 < T < X` such that every fixed point `(S_X, I_X)` of `truncOp`
satisfies `‖S_X‖_{C^{1,1}([-T, T])} ≤ N` and `‖I_X‖_{C^{1,1}([-T, T])} ≤ N`. -/
theorem truncFixedPoint_c11_bound {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (cfg : SubSuperConfig P θ c) :
    ∃ N > 0, ∀ {T X : ℝ}, 0 < T → T < X → truncThreshold cfg < X →
      ∀ {u : C(Set.Icc (-X) X, ℝ × ℝ)}, u ∈ truncWaveSet P θ c cfg X →
        IsFixedPt (truncOp P θ c cfg X) u →
        c11NormOn T (truncExtendS P cfg.ε₁ cfg.M₁ X u) ≤ N ∧
          c11NormOn T (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) ≤ N := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  obtain ⟨B₁, B₂, L_S, L_I, hB₁_pos, hB₂_pos, hL_S_pos, hL_I_pos, hglob⟩ :=
    truncFixedPoint_lipschitz_global hR hc cfg
  let K_S : ℝ := (8 * P.d₁ * L_S + (P.β / P.α + P.μ₁) * L_S + P.β * P.s0 * L_I) / c
  let K_I : ℝ := (8 * P.d₂ * L_I + (P.β / P.α) * L_S + (P.β * P.s0 + P.μ₂) * L_I) / c
  let N : ℝ := max (P.s0 + B₁ + K_S) (cfg.I₀ + B₂ + K_I) + 1
  have hK_S_nn : 0 ≤ K_S := by
    have hd₁ := P.hd₁; have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁
    have hs₀ := P.s0_pos; positivity
  have hK_I_nn : 0 ≤ K_I := by
    have hd₂ := P.hd₂; have hβ := P.hβ; have hα := P.hα; have hμ₂ := P.hμ₂
    have hs₀ := P.s0_pos; positivity
  have hN_pos : 0 < N := by
    have hs₀ := P.s0_pos; positivity
  refine ⟨N, hN_pos, fun {T X} hT hTX hX {u} hu hfix ↦ ?_⟩
  obtain ⟨hIoo, hLip⟩ := hglob hX hu hfix
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
  have hsub : Set.Icc (-T) T ⊆ Set.Ioo (-X) X := fun ξ hξ ↦ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hφ_bd : ∀ η, 0 ≤ φ η ∧ φ η ≤ P.s0 := truncExtendS_nonneg_le_s0 hX hu
  have hψ_bd : ∀ η, 0 ≤ ψ η ∧ ψ η ≤ cfg.I₀ := truncExtendI_nonneg_le_I₀ hR hc hX hu
  have hinc_lip : ∀ ξ ρ : ℝ, |sirIncidence P (φ ξ) (ψ ξ) - sirIncidence P (φ ρ) (ψ ρ)| ≤
      (P.β / P.α) * L_S * |ξ - ρ| + P.β * P.s0 * L_I * |ξ - ρ| := by
    intro ξ ρ
    have h0 := abs_sirIncidence_sub_le P (φ ξ) (φ ρ) (hψ_bd ξ).1 (hψ_bd ρ).1
    have hφρ_abs : |φ ρ| ≤ P.s0 :=
      abs_le.mpr ⟨by linarith [(hφ_bd ρ).1, P.s0_pos], (hφ_bd ρ).2⟩
    have ha := mul_le_mul_of_nonneg_right (hLip ξ ρ).1 (div_pos P.hβ P.hα).le
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left hφρ_abs P.hβ.le) (hLip ξ ρ).2 (abs_nonneg _)
      (mul_nonneg P.hβ.le P.s0_pos.le)
    linarith
  have hφ'_lip : ∀ ξ ∈ Set.Icc (-T) T, ∀ ρ ∈ Set.Icc (-T) T,
      |deriv φ ξ - deriv φ ρ| ≤ K_S * |ξ - ρ| := by
    intro ξ hξ ρ hρ
    rw [(hasDerivAt_truncExtendS_Ioo hR hc hX hu hfix (hsub hξ)).deriv,
      (hasDerivAt_truncExtendS_Ioo hR hc hX hu hfix (hsub hρ)).deriv, ← sub_div,
      abs_div, abs_of_pos hc_pos, show K_S * |ξ - ρ| =
        (8 * P.d₁ * L_S + (P.β / P.α + P.μ₁) * L_S + P.β * P.s0 * L_I) * |ξ - ρ| / c by
          dsimp only [K_S]; ring]
    refine div_le_div_of_nonneg_right ?_ hc_pos.le
    have hd_full : |P.d₁ * waveShiftOp θ φ ξ - P.d₁ * waveShiftOp θ φ ρ| ≤
        8 * P.d₁ * L_S * |ξ - ρ| := by
      rw [← mul_sub, abs_mul, abs_of_pos P.hd₁]
      exact (mul_le_mul_of_nonneg_left (abs_waveShiftOp_sub_le (fun x y ↦ (hLip x y).1) ξ ρ)
        P.hd₁.le).trans_eq (by ring)
    have hμ_diff : |P.μ₁ * φ ξ - P.μ₁ * φ ρ| ≤ P.μ₁ * L_S * |ξ - ρ| := by
      rw [← mul_sub, abs_mul, abs_of_pos P.hμ₁]
      exact (mul_le_mul_of_nonneg_left (hLip ξ ρ).1 P.hμ₁.le).trans_eq (by ring)
    have hinc_diff := hinc_lip ξ ρ
    have hfull_eq :
        (P.d₁ * waveShiftOp θ φ ξ + P.Λ - sirIncidence P (φ ξ) (ψ ξ) - P.μ₁ * φ ξ) -
          (P.d₁ * waveShiftOp θ φ ρ + P.Λ - sirIncidence P (φ ρ) (ψ ρ) - P.μ₁ * φ ρ) =
        (P.d₁ * waveShiftOp θ φ ξ - P.d₁ * waveShiftOp θ φ ρ) -
          (sirIncidence P (φ ξ) (ψ ξ) - sirIncidence P (φ ρ) (ψ ρ)) -
          (P.μ₁ * φ ξ - P.μ₁ * φ ρ) := by ring
    rw [hfull_eq]
    have t1 := (abs_sub _ _).trans (add_le_add hd_full hinc_diff)
    exact ((abs_sub _ _).trans (add_le_add t1 hμ_diff)).trans_eq (by ring)
  have hψ'_lip : ∀ ξ ∈ Set.Icc (-T) T, ∀ ρ ∈ Set.Icc (-T) T,
      |deriv ψ ξ - deriv ψ ρ| ≤ K_I * |ξ - ρ| := by
    intro ξ hξ ρ hρ
    rw [(hasDerivAt_truncExtendI_Ioo hR hc hX hu hfix (hsub hξ)).deriv,
      (hasDerivAt_truncExtendI_Ioo hR hc hX hu hfix (hsub hρ)).deriv, ← sub_div,
      abs_div, abs_of_pos hc_pos, show K_I * |ξ - ρ| =
        (8 * P.d₂ * L_I + (P.β / P.α) * L_S + (P.β * P.s0 + P.μ₂) * L_I) * |ξ - ρ| / c by
          dsimp only [K_I]; ring]
    refine div_le_div_of_nonneg_right ?_ hc_pos.le
    have hd_full : |P.d₂ * waveShiftOp θ ψ ξ - P.d₂ * waveShiftOp θ ψ ρ| ≤
        8 * P.d₂ * L_I * |ξ - ρ| := by
      rw [← mul_sub, abs_mul, abs_of_pos P.hd₂]
      exact (mul_le_mul_of_nonneg_left (abs_waveShiftOp_sub_le (fun x y ↦ (hLip x y).2) ξ ρ)
        P.hd₂.le).trans_eq (by ring)
    have hμ_diff : |P.μ₂ * ψ ξ - P.μ₂ * ψ ρ| ≤ P.μ₂ * L_I * |ξ - ρ| := by
      rw [← mul_sub, abs_mul, abs_of_pos P.hμ₂]
      exact (mul_le_mul_of_nonneg_left (hLip ξ ρ).2 P.hμ₂.le).trans_eq (by ring)
    have hinc_diff := hinc_lip ξ ρ
    have hfull_eq :
        (P.d₂ * waveShiftOp θ ψ ξ + sirIncidence P (φ ξ) (ψ ξ) - P.μ₂ * ψ ξ) -
          (P.d₂ * waveShiftOp θ ψ ρ + sirIncidence P (φ ρ) (ψ ρ) - P.μ₂ * ψ ρ) =
        (P.d₂ * waveShiftOp θ ψ ξ - P.d₂ * waveShiftOp θ ψ ρ) +
          (sirIncidence P (φ ξ) (ψ ξ) - sirIncidence P (φ ρ) (ψ ρ)) -
          (P.μ₂ * ψ ξ - P.μ₂ * ψ ρ) := by ring
    rw [hfull_eq]
    have t1 := (abs_add_le _ _).trans (add_le_add hd_full hinc_diff)
    exact ((abs_sub _ _).trans (add_le_add t1 hμ_diff)).trans_eq (by ring)
  have hS_norm := c11NormOn_le_of_bounds hT
    (fun ξ _ ↦ abs_le.mpr ⟨by linarith [(hφ_bd ξ).1, P.s0_pos], (hφ_bd ξ).2⟩)
    (fun ξ hξ ↦ (hIoo ξ (hsub hξ)).1) hφ'_lip
  have hI_norm := c11NormOn_le_of_bounds hT
    (fun ξ _ ↦ abs_le.mpr ⟨by linarith [(hψ_bd ξ).1, cfg.hI₀_pos], (hψ_bd ξ).2⟩)
    (fun ξ hξ ↦ (hIoo ξ (hsub hξ)).2) hψ'_lip
  refine ⟨hS_norm.trans ?_, hI_norm.trans ?_⟩
  · dsimp only [N]; linarith [le_max_left (P.s0 + B₁ + K_S) (cfg.I₀ + B₂ + K_I)]
  · dsimp only [N]; linarith [le_max_right (P.s0 + B₁ + K_S) (cfg.I₀ + B₂ + K_I)]

/-- Combined existence of a truncated fixed point in `truncWaveSet` together with the uniform
`C^{1,1}` bound on `[-T, T]` for `0 < T < X`. -/
theorem exists_truncFixedPoint_c11 {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (cfg : SubSuperConfig P θ c) :
    ∃ N > 0, ∀ {T X : ℝ}, 0 < T → T < X → truncThreshold cfg < X →
      ∃ u ∈ truncWaveSet P θ c cfg X, IsFixedPt (truncOp P θ c cfg X) u ∧
        c11NormOn T (truncExtendS P cfg.ε₁ cfg.M₁ X u) ≤ N ∧
        c11NormOn T (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) ≤ N := by
  obtain ⟨N, hN, hbd⟩ := truncFixedPoint_c11_bound hR hc cfg
  refine ⟨N, hN, fun {T X} hT hTX hX ↦ ?_⟩
  obtain ⟨u, hu, hfix⟩ := exists_truncFixedPoint hR hc cfg hX
  exact ⟨u, hu, hfix, hbd hT hTX hX hu hfix⟩

/-! ### 3. Counterexample to the literal-`α` truncated operator -/

/-- Literal-`α` linear damping rate `4 d₁ + μ₁ + α` from `\label{TruPro}` (`l. 488`). -/
noncomputable def literalTruncRate₁ (P : SIRWaveParams) : ℝ :=
  4 * P.d₁ + P.μ₁ + P.α

/-- Literal-`α` forcing `H₁` from `\label{TruPro}` (`ll. 498–499`), reusing the saturation
parameter `α` as the linear damping coefficient. -/
noncomputable def literalTruncH₁ (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  P.d₁ * (φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) + φ (ξ - Real.cos θ)) +
    P.Λ - sirIncidence P (φ ξ) (ψ ξ) + P.α * φ ξ

/-- Literal-`α` variation-of-constants integral operator `𝒫₁` from `\label{TruPro}` (`ll. 488, 563`)
with linear damping rate `4 d₁ + μ₁ + α`. -/
noncomputable def literalTruncOpFun₁ (P : SIRWaveParams) (θ c : ℝ)
    (cfg : SubSuperConfig P θ c) (X : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (-(literalTruncRate₁ P / c) * (ξ + X)) * lowerS P cfg.ε₁ cfg.M₁ (-X) +
    Real.exp (-(literalTruncRate₁ P / c) * ξ) / c *
      ∫ τ in (-X)..ξ, Real.exp ((literalTruncRate₁ P / c) * τ) * literalTruncH₁ P θ φ ψ τ

/-- Disproof of the literal-`α` self-mapping property on `exampleSIRWaveParams`: when `α < β / α`,
there exist a supercritical speed `c > critWaveSpeed exampleSIRWaveParams 0`, a coherent
`SubSuperConfig`, a radius `X > truncThreshold cfg`, and `u ∈ truncWaveSet` whose literal-`α`
image `literalTruncOpFun₁` drops strictly below `lowerS` (in fact becomes strictly negative) at
`ξ = X`. -/
theorem literal_truncOp₁_not_mapsTo_example :
    ∃ (c : ℝ) (_ : critWaveSpeed exampleSIRWaveParams 0 < c)
      (cfg : SubSuperConfig exampleSIRWaveParams 0 c) (X : ℝ) (_ : truncThreshold cfg < X)
      (u : C(Set.Icc (-X) X, ℝ × ℝ)),
      u ∈ truncWaveSet exampleSIRWaveParams 0 c cfg X ∧
      literalTruncOpFun₁ exampleSIRWaveParams 0 c cfg X
        (truncExtendS exampleSIRWaveParams cfg.ε₁ cfg.M₁ X u)
        (truncExtendI (subRootLambda₁ exampleSIRWaveParams 0 c) cfg.ε₂ cfg.M₂ X u) X <
        lowerS exampleSIRWaveParams cfg.ε₁ cfg.M₁ X := by
  let P := exampleSIRWaveParams
  have hR : 1 < P.basicReprodNum := exampleSIRWaveParams_basicReprodNum_gt_one
  have hc : critWaveSpeed P 0 < 5 := by
    have hleast := (isLeast_critWaveSpeed (P := P) 0 hR).1
    have hle : critWaveSpeed P 0 ≤
        (P.d₂ * dispersionKernel 0 1 + P.β * P.s0 - P.μ₂) / 1 := by
      exact csInf_le (isLeast_critWaveSpeed (P := P) 0 hR).bddBelow ⟨1, by norm_num, rfl⟩
    have hdisp : dispersionKernel 0 1 = Real.exp 1 + Real.exp (-1) - 2 := by
      simp [dispersionKernel_apply]; ring
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_neg1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hval : (P.d₂ * dispersionKernel 0 1 + P.β * P.s0 - P.μ₂) / 1 < 5 := by
      rw [div_one, hdisp, exampleSIRWaveParams_d₂, exampleSIRWaveParams_β, exampleSIRWaveParams_s0,
        exampleSIRWaveParams_μ₂]
      linarith
    exact hle.trans_lt hval
  obtain ⟨cfg, hcfg_I₀⟩ := exists_subSuperConfig_defaultI₀ hR hc
  have hI₀_eq : cfg.I₀ = 30 := by
    rw [hcfg_I₀, exampleSIRWaveParams_β, exampleSIRWaveParams_s0, exampleSIRWaveParams_μ₂,
      exampleSIRWaveParams_α]
    norm_num
  have hc_pos : (0 : ℝ) < 5 := by norm_num
  have hlam₁ : 0 < subRootLambda₁ P 0 5 := subRootLambda₁_pos hR hc
  let a : ℝ := max (truncThreshold cfg + 1) (max (cornerIUp (subRootLambda₁ P 0 5) cfg.I₀ + 2) 1)
  let X : ℝ := a + 7
  have hthresh : truncThreshold cfg < X := by
    dsimp only [X, a]
    linarith [le_max_left (truncThreshold cfg + 1)
      (max (cornerIUp (subRootLambda₁ P 0 5) cfg.I₀ + 2) 1)]
  obtain ⟨hXpos, _, h𝔅₁_lt, _, _⟩ := truncThreshold_lt_properties hthresh
  have ha_ge1 : 1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have ha_ge_cIUp : cornerIUp (subRootLambda₁ P 0 5) cfg.I₀ + 2 ≤ a :=
    (le_max_left _ _).trans (le_max_right _ _)
  let t : ℝ → ℝ := fun ξ ↦ min 1 (max 0 (ξ + X))
  have ht_cont : Continuous t :=
    continuous_const.min (continuous_const.max (continuous_id.add continuous_const))
  have ht_bounds : ∀ ξ, 0 ≤ t ξ ∧ t ξ ≤ 1 := fun ξ ↦
    ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
  have ht_negX : t (-X) = 0 := by simp [t]
  have ht_one : ∀ ξ, -X + 1 ≤ ξ → t ξ = 1 := fun ξ hξ ↦ by
    dsimp only [t]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  let u : C(Set.Icc (-X) X, ℝ × ℝ) :=
    ⟨fun x ↦ ((1 - t x.1) * lowerS P cfg.ε₁ cfg.M₁ x.1 + t x.1 * upperS P x.1,
        (1 - t x.1) * lowerI (subRootLambda₁ P 0 5) cfg.ε₂ cfg.M₂ x.1 +
          t x.1 * upperI (subRootLambda₁ P 0 5) cfg.I₀ x.1),
      ((((continuous_const.sub (ht_cont.comp continuous_subtype_val)).mul
          ((continuous_lowerS P cfg.ε₁ cfg.M₁).comp continuous_subtype_val)).add
        ((ht_cont.comp continuous_subtype_val).mul
          ((continuous_upperS P).comp continuous_subtype_val))).prodMk
      (((continuous_const.sub (ht_cont.comp continuous_subtype_val)).mul
          ((continuous_lowerI _ cfg.ε₂ cfg.M₂).comp continuous_subtype_val)).add
        ((ht_cont.comp continuous_subtype_val).mul
          ((continuous_upperI _ cfg.I₀).comp continuous_subtype_val))))⟩
  have hu : u ∈ truncWaveSet P 0 5 cfg X := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have h0 := (ht_bounds x.1).1
      have h1 : 0 ≤ 1 - t x.1 := sub_nonneg.mpr (ht_bounds x.1).2
      have hS := cfg.lowerS_le_upperS x.1
      have hI := cfg.lowerI_le_upperI x.1
      dsimp only [u, ContinuousMap.coe_mk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    · simp [u, hx, ht_negX]
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P 0 5) cfg.ε₂ cfg.M₂ X u
  have hφ_cont : Continuous φ := continuous_truncExtendS hthresh hu
  have hψ_cont : Continuous ψ := continuous_truncExtendI hthresh hu
  have hφ_bd : ∀ η, 0 ≤ φ η ∧ φ η ≤ 2 := fun η ↦ by
    have hb := truncExtendS_bounds hthresh hu η
    have hs₀ : upperS P η = 2 := by rw [upperS_apply, exampleSIRWaveParams_s0]
    exact ⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ η).trans hb.1, hs₀ ▸ hb.2⟩
  have hψ_nonneg : ∀ η, 0 ≤ ψ η := fun η ↦
    (lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans (truncExtendI_bounds hR hc hthresh hu η).1
  have hφ_top : ∀ η, a - 1 ≤ η → φ η = 2 := by
    intro η hη
    have hge_negX1 : -X + 1 ≤ η := by dsimp only [X]; linarith
    dsimp only [φ]
    by_cases hηX : η ≤ X
    · have hmem : η ∈ Set.Icc (-X) X := ⟨by linarith, hηX⟩
      rw [truncExtendS_apply, truncExtend_of_mem_Icc X _ _ (fun x hx ↦ (hu.2 x hx).1) hmem]
      simp only [u, ht_one η hge_negX1, sub_self, zero_mul, zero_add, one_mul, upperS_apply,
        ContinuousMap.coe_mk]
      exact exampleSIRWaveParams_s0
    · have hXlt : X < η := lt_of_not_ge hηX
      rw [truncExtendS_apply, truncExtend_of_ge X hXpos _ _ hXlt.le]
      simp only [u, ht_one X (by linarith), sub_self, zero_mul, zero_add, one_mul, upperS_apply,
        ContinuousMap.coe_mk]
      exact exampleSIRWaveParams_s0
  have hψ_top : ∀ η, a - 1 ≤ η → ψ η = 30 := by
    intro η hη
    have hge_negX1 : -X + 1 ≤ η := by dsimp only [X]; linarith
    have hcorner : cornerIUp (subRootLambda₁ P 0 5) cfg.I₀ < η := by linarith
    have hcornerX : cornerIUp (subRootLambda₁ P 0 5) cfg.I₀ < X := by
      dsimp only [X]; linarith
    dsimp only [ψ]
    by_cases hηX : η ≤ X
    · have hmem : η ∈ Set.Icc (-X) X := ⟨by linarith, hηX⟩
      rw [truncExtendI_apply, truncExtend_of_mem_Icc X _ _ (fun x hx ↦ (hu.2 x hx).2) hmem]
      simp only [u, ht_one η hge_negX1, sub_self, zero_mul, zero_add, one_mul,
        ContinuousMap.coe_mk]
      rw [upperI_of_gt_cornerIUp hlam₁ cfg.hI₀_pos hcorner, hI₀_eq]
    · have hXlt : X < η := lt_of_not_ge hηX
      rw [truncExtendI_apply, truncExtend_of_ge X hXpos _ _ hXlt.le]
      simp only [u, ht_one X (by linarith), sub_self, zero_mul, zero_add, one_mul,
        ContinuousMap.coe_mk]
      rw [upperI_of_gt_cornerIUp hlam₁ cfg.hI₀_pos hcornerX, hI₀_eq]
  have hr_eq : literalTruncRate₁ P = 51 / 10 := by
    rw [literalTruncRate₁, exampleSIRWaveParams_d₁, exampleSIRWaveParams_μ₁,
      exampleSIRWaveParams_α]
    norm_num
  let q : ℝ := literalTruncRate₁ P / 5
  have hq_eq : q = 51 / 50 := by dsimp only [q]; rw [hr_eq]; norm_num
  have hq_ne : q ≠ 0 := by rw [hq_eq]; norm_num
  have hq_gt_one : 1 < q := by rw [hq_eq]; norm_num
  have hH_cont : Continuous (literalTruncH₁ P 0 φ ψ) := by
    have hden : ∀ ξ, 1 + P.α * ψ ξ ≠ 0 := fun ξ ↦ (P.one_add_α_mul_pos (hψ_nonneg ξ)).ne'
    have hs := (((hφ_cont.comp (continuous_id.add (continuous_const (y := Real.sin 0)))).add
      (hφ_cont.comp (continuous_id.sub (continuous_const (y := Real.sin 0))))).add
      (hφ_cont.comp (continuous_id.add (continuous_const (y := Real.cos 0))))).add
      (hφ_cont.comp (continuous_id.sub (continuous_const (y := Real.cos 0))))
    exact (((continuous_const.mul hs).add continuous_const).sub
      (continuous_sirIncidence P hφ_cont hψ_cont hden)).add (continuous_const.mul hφ_cont)
  have hH_top : ∀ τ ∈ Set.Icc a X, literalTruncH₁ P 0 φ ψ τ = -99 / 5 := by
    intro τ hτ
    have hτ1 : a - 1 ≤ τ := by linarith [hτ.1]
    have hτ_plus : a - 1 ≤ τ + 1 := by linarith [hτ.1]
    have hτ_minus : a - 1 ≤ τ - 1 := by linarith [hτ.1]
    rw [literalTruncH₁, Real.sin_zero, Real.cos_zero, add_zero, sub_zero,
      hφ_top τ hτ1, hφ_top (τ + 1) hτ_plus, hφ_top (τ - 1) hτ_minus, hψ_top τ hτ1,
      sirIncidence_apply, exampleSIRWaveParams_d₁, exampleSIRWaveParams_Λ, exampleSIRWaveParams_β,
      exampleSIRWaveParams_α]
    norm_num
  have hH_le : ∀ τ : ℝ, literalTruncH₁ P 0 φ ψ τ ≤ 51 / 5 := by
    intro τ
    have hinc_nn : 0 ≤ sirIncidence P (φ τ) (ψ τ) :=
      sirIncidence_nonneg P (hφ_bd τ).1 (hψ_nonneg τ)
    rw [literalTruncH₁, exampleSIRWaveParams_d₁, exampleSIRWaveParams_Λ, exampleSIRWaveParams_α]
    linarith [(hφ_bd (τ + Real.sin 0)).2, (hφ_bd (τ - Real.sin 0)).2,
      (hφ_bd (τ + Real.cos 0)).2, (hφ_bd (τ - Real.cos 0)).2, (hφ_bd τ).2]
  have hint_exp_eq : ∀ u v : ℝ,
      ∫ τ in u..v, Real.exp (q * τ) = (Real.exp (q * v) - Real.exp (q * u)) / q := by
    intro u v
    have hderiv : ∀ x ∈ Set.uIcc u v,
        HasDerivAt (fun τ ↦ Real.exp (q * τ) / q) (Real.exp (q * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun τ ↦ q * τ) q x := by
        simpa using (hasDerivAt_id x).const_mul q
      have hexp : HasDerivAt (fun τ ↦ Real.exp (q * τ)) (q * Real.exp (q * x)) x :=
        mul_comm (Real.exp (q * x)) q ▸ hlin.exp
      convert hexp.div_const q using 1
      field_simp [hq_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable u v)]
    ring
  have hint_prod : ∀ u v : ℝ,
      IntervalIntegrable (fun τ ↦ Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ) volume u v := by
    intro u v
    have hcont : Continuous (fun τ ↦ Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH_cont
    exact hcont.intervalIntegrable u v
  have hsplit :
      ∫ τ in (-X)..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ =
        (∫ τ in (-X)..a, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ) +
        (∫ τ in a..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_prod (-X) a) (hint_prod a X)).symm
  have hint_left :
      ∫ τ in (-X)..a, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ ≤
        (51 / 5) * ((Real.exp (q * a) - Real.exp (q * (-X))) / q) := by
    have hle1 : ∫ τ in (-X)..a, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ ≤
        ∫ τ in (-X)..a, (51 / 5) * Real.exp (q * τ) := by
      have hcont_c : Continuous (fun τ ↦ (51 / 5 : ℝ) * Real.exp (q * τ)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine intervalIntegral.integral_mono_on (by dsimp only [X]; linarith)
        (hint_prod (-X) a) (hcont_c.intervalIntegrable _ _) fun τ _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_le τ) (Real.exp_pos _).le
    have heval : ∫ τ in (-X)..a, (51 / 5) * Real.exp (q * τ) =
        (51 / 5) * ((Real.exp (q * a) - Real.exp (q * (-X))) / q) := by
      rw [intervalIntegral.integral_const_mul, hint_exp_eq]
    exact hle1.trans_eq heval
  have hint_right :
      ∫ τ in a..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ =
        (-99 / 5) * ((Real.exp (q * X) - Real.exp (q * a)) / q) := by
    have hcongr : ∫ τ in a..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ =
        ∫ τ in a..X, (-99 / 5) * Real.exp (q * τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (by dsimp only [X]; linarith)] at hτ
      rw [hH_top τ hτ, mul_comm]
    rw [hcongr, intervalIntegral.integral_const_mul, hint_exp_eq]
  have hexp7 : Real.exp (-7) < 1 / 128 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hpow : (128 : ℝ) < (Real.exp 1) ^ 7 := by
      calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
    have he7 : (128 : ℝ) < Real.exp 7 := by
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos _) (by norm_num)]
    exact he7
  have hexpq7 : Real.exp (-(q * 7)) < 1 / 128 := by
    have hle : -(q * 7) ≤ -7 := by linarith
    exact (Real.exp_le_exp.mpr hle).trans_lt hexp7
  have hexp2X : Real.exp (-(q * (2 * X))) < 1 / 128 := by
    have hle : -(q * (2 * X)) ≤ -7 := by
      have hX_ge : 8 ≤ X := by dsimp only [X]; linarith
      nlinarith
    exact (Real.exp_le_exp.mpr hle).trans_lt hexp7
  have hb_term : Real.exp (-q * (X + X)) * lowerS P cfg.ε₁ cfg.M₁ (-X) ≤ 2 * (1 / 128) := by
    have hls : lowerS P cfg.ε₁ cfg.M₁ (-X) ≤ 2 := by
      have hs₀ : upperS P (-X) = 2 := by rw [upperS_apply, exampleSIRWaveParams_s0]
      exact hs₀ ▸ cfg.lowerS_le_upperS (-X)
    have he_eq : Real.exp (-q * (X + X)) = Real.exp (-(q * (2 * X))) := by ring_nf
    rw [he_eq]
    have hm1 : Real.exp (-(q * (2 * X))) * lowerS P cfg.ε₁ cfg.M₁ (-X) ≤
        (1 / 128) * lowerS P cfg.ε₁ cfg.M₁ (-X) :=
      mul_le_mul_of_nonneg_right hexp2X.le (lowerS_nonneg _ _ _ _)
    linarith
  have hlowX : lowerS P cfg.ε₁ cfg.M₁ X = 0 :=
    lowerS_of_gt_cornerSLow P cfg.hε₁_pos (zero_lt_one.trans cfg.hM₁_gt_one) h𝔅₁_lt
  refine ⟨5, hc, cfg, X, hthresh, u, hu, ?_⟩
  rw [hlowX, literalTruncOpFun₁]
  change Real.exp (-q * (X + X)) * lowerS P cfg.ε₁ cfg.M₁ (-X) +
      Real.exp (-q * X) / 5 * ∫ τ in (-X)..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ < 0
  rw [hsplit]
  have he_inv1 : Real.exp (-q * X) * Real.exp (q * a) = Real.exp (-(q * 7)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [X]; ring
  have he_inv2 : Real.exp (-q * X) * Real.exp (q * X) = 1 := by
    rw [← Real.exp_add, show -q * X + q * X = 0 by ring, Real.exp_zero]
  have he_left_term :
      Real.exp (-q * X) / 5 * ((51 / 5) * ((Real.exp (q * a) - Real.exp (q * (-X))) / q)) ≤
        (51 / (5 * (5 * q))) * Real.exp (-(q * 7)) := by
    have hrew :
        Real.exp (-q * X) / 5 * ((51 / 5) * ((Real.exp (q * a) - Real.exp (q * (-X))) / q)) =
        (51 / (5 * (5 * q))) * (Real.exp (-q * X) * Real.exp (q * a) -
          Real.exp (-q * X) * Real.exp (q * (-X))) := by ring
    rw [hrew, he_inv1]
    have hexp_pos : 0 ≤ Real.exp (-q * X) * Real.exp (q * (-X)) :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hcoef : 0 ≤ 51 / (5 * (5 * q)) := by rw [hq_eq]; norm_num
    nlinarith
  have he_right_term :
      Real.exp (-q * X) / 5 * ((-99 / 5) * ((Real.exp (q * X) - Real.exp (q * a)) / q)) =
        (-99 / (5 * (5 * q))) * (1 - Real.exp (-(q * 7))) := by
    have hrew : Real.exp (-q * X) / 5 * ((-99 / 5) * ((Real.exp (q * X) - Real.exp (q * a)) / q)) =
        (-99 / (5 * (5 * q))) * (Real.exp (-q * X) * Real.exp (q * X) -
          Real.exp (-q * X) * Real.exp (q * a)) := by ring
    rw [hrew, he_inv1, he_inv2]
  have h5q : 5 * q = 51 / 10 := by rw [hq_eq]; norm_num
  have hint_tot :
      Real.exp (-q * X) / 5 *
          ((∫ τ in (-X)..a, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ) +
            (∫ τ in a..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ)) ≤
        (51 / (5 * (5 * q))) * Real.exp (-(q * 7)) +
          (-99 / (5 * (5 * q))) * (1 - Real.exp (-(q * 7))) := by
    rw [mul_add]
    have h_exp_div_nn : 0 ≤ Real.exp (-q * X) / 5 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hint_left h_exp_div_nn
    have hm2 : Real.exp (-q * X) / 5 *
        (∫ τ in a..X, Real.exp (q * τ) * literalTruncH₁ P 0 φ ψ τ) =
        (-99 / (5 * (5 * q))) * (1 - Real.exp (-(q * 7))) := by
      rw [hint_right, he_right_term]
    linarith
  rw [h5q] at hint_tot
  nlinarith [hb_term, hint_tot, hexpq7]

end Papers.arxiv_2602_16172
