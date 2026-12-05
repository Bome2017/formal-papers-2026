module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian,
   "Classification in Active Dimension 2 for Weighted Residual Dynamics",
   arXiv:2603.15291 (v1), https://arxiv.org/abs/2603.15291v1.
   Original paper copyright (c) 2026 James Tian, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2603_15291.ActiveBlock
public import Papers.arxiv_2603_15291.BlockDecoupling

/-!
# Classification in Active Dimension 2 and Codimension-2 Reduction

This module formalizes the classification of weighted residual dynamics in active dimension `2`
(Theorem 4.1), the codimension-`2` classification relative to `maxReducingOrthogonal T₀ e` on
complete complex Hilbert spaces (Corollary 4.2), and the end-to-end active-dimension-`2`
classification for the original finite-dimensional rank-one projection recursion from Sections 1
and 4 of James Tian, *Classification in Active Dimension 2 for Weighted Residual Dynamics*,
`arXiv:2603.15291v1`.

When `dim E = 2`, `T₀` is strictly positive, `‖e‖ = 1`, `τ ∈ (0, 1)`, and `f ∈ (ℂ ∙ e)ᗮ` is a unit
vector, `b₀ = ⟪e, T₀ f⟫_ℂ = 0` holds iff `(ℂ ∙ e)ᗮ` reduces `T₀` (yielding `T_∞ = 0 ⊕ d₀`),
whereas `b₀ ≠ 0` forces operator-norm collapse `T_n → 0` and `T_∞ = 0`. Consequently, if
`dim (maxReducingOrthogonal T₀ e)ᗮ = 2` on any complete complex Hilbert space, `T_∞` equals
`T₀|_K ⊕ 0`. Composing with the finite-dimensional support stabilization and active-block reduction
from `ActiveBlock` yields the complete limit classification of the original rank-one projection
recursion when `activeDefectVec u R = 0` or when `dim (stabilizedSupport (rankOne ℂ u u) R) = 2`.

## Main declarations

In `namespace Papers.arxiv_2603_15291`:
* `inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two`,
  `weightedResidualLimit_eq_smul_rankOne_of_finrank_eq_two_of_inner_eq_zero`,
  `conj_orthogonalDecomposition_weightedResidualLimit_of_finrank_eq_two_of_inner_eq_zero`,
  `tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero`,
  `weightedResidualLimit_eq_zero_of_finrank_eq_two_of_inner_ne_zero`,
  `tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_not_isReducing`,
  `weightedResidualLimit_eq_zero_of_finrank_eq_two_of_not_isReducing`,
  `weightedResidualLimit_smul_rankOne_dichotomy_of_finrank_eq_two`,
  `weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two`:
  complete classification in active dimension `2` in `(e, τ)` and contraction-vector `u_E` forms.
* `tendsto_weightedResidualIter_starProjection_comp_of_finrank_orthogonal_eq_two`,
  `weightedResidualLimit_eq_starProjection_comp_of_finrank_orthogonal_eq_two`,
  `conj_maxReducingOrthogonal_weightedResidualLimit_of_finrank_orthogonal_eq_two`:
  codimension-`2` classification of `T_∞` along `maxReducingOrthogonal T₀ e` on complete complex
  Hilbert spaces.
* `weightedResidualLimit_eq_iter_stabilizedSupportStep_of_activeDefectVec_eq_zero`,
  `weightedResidualLimit_dichotomy_of_finrank_stabilizedSupport_eq_two`:
  end-to-end limit classification for the original finite-dimensional rank-one projection recursion
  composing Proposition 2.3 (`ActiveBlock`) with Theorem 4.1.
* `exists_activeDimTwo_dichotomy_witnesses_finTwo`:
  concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` exhibiting both the reducing
  (nonzero limit) and coupled (zero limit) branches of
  `weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two`.

## Source correspondence

Corresponds to `arXiv:2603.15291v1` (`wr-limit.tex`):
* `\label{thm:4-1}` (lines 959–1075): Theorem 4.1 two-dimensional active-block dichotomy
  (`inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two`,
  `weightedResidualLimit_eq_smul_rankOne_of_finrank_eq_two_of_inner_eq_zero`,
  `conj_orthogonalDecomposition_weightedResidualLimit_of_finrank_eq_two_of_inner_eq_zero`,
  `tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero`,
  `weightedResidualLimit_eq_zero_of_finrank_eq_two_of_inner_ne_zero`,
  `tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_not_isReducing`,
  `weightedResidualLimit_eq_zero_of_finrank_eq_two_of_not_isReducing`,
  `weightedResidualLimit_smul_rankOne_dichotomy_of_finrank_eq_two`,
  `weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two`).
* `\label{cor:4-2}` (lines 1077–1114): Corollary 4.2 codimension-`2` classification
  (`tendsto_weightedResidualIter_starProjection_comp_of_finrank_orthogonal_eq_two`,
  `weightedResidualLimit_eq_starProjection_comp_of_finrank_orthogonal_eq_two`,
  `conj_maxReducingOrthogonal_weightedResidualLimit_of_finrank_orthogonal_eq_two`).
* `\label{sec:1}` (lines 143–149) and `\label{sec:4}` (lines 952–955): end-to-end
  active-dimension-`2` classification of the original finite-dimensional rank-one projection
  recursion (`weightedResidualLimit_eq_iter_stabilizedSupportStep_of_activeDefectVec_eq_zero`,
  `weightedResidualLimit_dichotomy_of_finrank_stabilizedSupport_eq_two`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15291

open Filter InnerProductSpace Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Real Symmetric `2 × 2` Coupled Collapse Engine -/

section RealSymTwoEngine

private noncomputable abbrev e₀Two : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable abbrev e₁Two : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

private noncomputable def realSymTwo (a b d : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (a : ℝ) • rankOne ℂ e₀Two e₀Two +
    (b : ℝ) • (rankOne ℂ e₀Two e₁Two + rankOne ℂ e₁Two e₀Two) +
    (d : ℝ) • rankOne ℂ e₁Two e₁Two

private lemma inner_e₀Two_left (x : EuclideanSpace ℂ (Fin 2)) : ⟪e₀Two, x⟫_ℂ = x 0 := by
  simp [e₀Two, EuclideanSpace.inner_single_left]

private lemma inner_e₁Two_left (x : EuclideanSpace ℂ (Fin 2)) : ⟪e₁Two, x⟫_ℂ = x 1 := by
  simp [e₁Two, EuclideanSpace.inner_single_left]

private lemma realSymTwo_apply_zero (a b d : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    realSymTwo a b d x 0 = (a : ℂ) * x 0 + (b : ℂ) * x 1 := by
  simp [realSymTwo, rankOne_apply, inner_e₀Two_left, inner_e₁Two_left, e₀Two, e₁Two,
    EuclideanSpace.single, ← Complex.coe_smul]

private lemma realSymTwo_apply_one (a b d : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    realSymTwo a b d x 1 = (b : ℂ) * x 0 + (d : ℂ) * x 1 := by
  simp [realSymTwo, rankOne_apply, inner_e₀Two_left, inner_e₁Two_left, e₀Two, e₁Two,
    EuclideanSpace.single, ← Complex.coe_smul]

private lemma realSymTwo_ext_iff {a₁ b₁ d₁ a₂ b₂ d₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hd : d₁ = d₂) :
    realSymTwo a₁ b₁ d₁ = realSymTwo a₂ b₂ d₂ := by subst ha hb hd; rfl

private lemma one_sub_smul_rankOne_e₀Two (τ : ℝ) :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
        (τ : ℝ) • rankOne ℂ e₀Two e₀Two =
      realSymTwo (1 - τ) 0 1 := by
  ext x i; fin_cases i <;> dsimp only
  · simp [realSymTwo_apply_zero, rankOne_apply, inner_e₀Two_left, e₀Two, EuclideanSpace.single,
      ← Complex.coe_smul]; ring
  · simp [realSymTwo_apply_one, rankOne_apply, inner_e₀Two_left, e₀Two, EuclideanSpace.single]

private lemma realSymTwo_comp_diag_comp (p q r ρ : ℝ) :
    realSymTwo p q r ∘L realSymTwo ρ 0 1 ∘L realSymTwo p q r =
      realSymTwo (ρ * p ^ 2 + q ^ 2) (q * (ρ * p + r)) (ρ * q ^ 2 + r ^ 2) := by
  ext x i; fin_cases i <;> dsimp only
  · simp [realSymTwo_apply_zero, realSymTwo_apply_one]; ring
  · simp [realSymTwo_apply_zero, realSymTwo_apply_one]; ring

private lemma realSymTwo_mul_self (p q r : ℝ) :
    realSymTwo p q r * realSymTwo p q r =
      realSymTwo (p ^ 2 + q ^ 2) (q * (p + r)) (q ^ 2 + r ^ 2) := by
  have h1 : realSymTwo 1 0 1 = 1 := by
    ext x i; fin_cases i <;> dsimp only <;> simp [realSymTwo_apply_zero, realSymTwo_apply_one]
  have h := realSymTwo_comp_diag_comp p q r 1
  rw [h1, one_def, id_comp] at h
  simpa only [ContinuousLinearMap.mul_def, one_mul] using h

private lemma isSelfAdjoint_realSymTwo (a b d : ℝ) : IsSelfAdjoint (realSymTwo a b d) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  dsimp only [realSymTwo]
  rw [← Complex.coe_smul (a : ℝ), ← Complex.coe_smul (b : ℝ), ← Complex.coe_smul (d : ℝ)]
  simp only [map_add, map_smulₛₗ, Complex.conj_ofReal, InnerProductSpace.adjoint_rankOne]
  rw [add_comm (rankOne ℂ e₁Two e₀Two) (rankOne ℂ e₀Two e₁Two)]

private lemma realSymTwo_nonneg {a b d : ℝ} (ha : 0 < a) (hdet : 0 ≤ a * d - b ^ 2) :
    0 ≤ realSymTwo a b d := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_realSymTwo a b d, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply]
  have hre : RCLike.re ⟪realSymTwo a b d x, x⟫_ℂ =
      a * ((x 0).re ^ 2 + (x 0).im ^ 2) +
        2 * b * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
        d * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, realSymTwo_apply_zero, realSymTwo_apply_one,
      RCLike.re_to_complex]
    simp only [RCLike.inner_apply, map_add, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hid : a * (a * ((x 0).re ^ 2 + (x 0).im ^ 2) +
        2 * b * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
        d * ((x 1).re ^ 2 + (x 1).im ^ 2)) =
      (a * (x 0).re + b * (x 1).re) ^ 2 + (a * (x 0).im + b * (x 1).im) ^ 2 +
        (a * d - b ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by ring
  have hprod : 0 ≤ a * (a * ((x 0).re ^ 2 + (x 0).im ^ 2) +
      2 * b * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
      d * ((x 1).re ^ 2 + (x 1).im ^ 2)) := by
    rw [hid]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hdet (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  nlinarith

private lemma cfcSqrt_realSymTwo {a b d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hdet : 0 < a * d - b ^ 2) :
    CFC.sqrt (realSymTwo a b d) =
      realSymTwo
        ((a + Real.sqrt (a * d - b ^ 2)) / Real.sqrt (a + d + 2 * Real.sqrt (a * d - b ^ 2)))
        (b / Real.sqrt (a + d + 2 * Real.sqrt (a * d - b ^ 2)))
        ((d + Real.sqrt (a * d - b ^ 2)) / Real.sqrt (a + d + 2 * Real.sqrt (a * d - b ^ 2))) := by
  set δ := Real.sqrt (a * d - b ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdet
  have hδ_sq : δ ^ 2 = a * d - b ^ 2 := Real.sq_sqrt hdet.le
  have htr_pos : 0 < a + d + 2 * δ := by linarith
  set s := Real.sqrt (a + d + 2 * δ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr htr_pos
  have hs_sq : s ^ 2 = a + d + 2 * δ := Real.sq_sqrt htr_pos.le
  set p := (a + δ) / s; set q := b / s; set r := (d + δ) / s
  have hp_pos : 0 < p := div_pos (by linarith) hs_pos
  have hpqr_det : 0 ≤ p * r - q ^ 2 := by
    have h1 : p * r - q ^ 2 = ((a + δ) * (d + δ) - b ^ 2) / s ^ 2 := by
      dsimp only [p, q, r]; field_simp
    have h2 : (a + δ) * (d + δ) - b ^ 2 = δ * s ^ 2 := by nlinarith
    rw [h1, h2, mul_div_cancel_right₀ δ (ne_of_gt (sq_pos_of_pos hs_pos))]
    exact hδ_pos.le
  rw [CFC.sqrt_eq_iff (realSymTwo a b d) (realSymTwo p q r)
    (realSymTwo_nonneg ha hdet.le) (realSymTwo_nonneg hp_pos hpqr_det), realSymTwo_mul_self]
  refine realSymTwo_ext_iff ?_ ?_ ?_
  · dsimp only [p, q]; field_simp; nlinarith
  · dsimp only [p, q, r]; field_simp; rw [hs_sq]; ring
  · dsimp only [q, r]; field_simp; nlinarith

private noncomputable def realSymStep (ρ : ℝ) (t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := t.1; let b := t.2.1; let d := t.2.2
  let δ := Real.sqrt (a * d - b ^ 2); let s := Real.sqrt (a + d + 2 * δ)
  ((ρ * (a + δ) ^ 2 + b ^ 2) / s ^ 2,
   b * (ρ * (a + δ) + d + δ) / s ^ 2,
   (ρ * b ^ 2 + (d + δ) ^ 2) / s ^ 2)

private lemma weightedResidual_realSymTwo {τ : ℝ} (t : ℝ × ℝ × ℝ)
    (ha : 0 < t.1) (hd : 0 < t.2.2) (hdet : 0 < t.1 * t.2.2 - t.2.1 ^ 2) :
    weightedResidual ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo t.1 t.2.1 t.2.2) =
      realSymTwo (realSymStep (1 - τ) t).1 (realSymStep (1 - τ) t).2.1
        (realSymStep (1 - τ) t).2.2 := by
  rcases t with ⟨a, b, d⟩; dsimp only [realSymStep]
  rw [weightedResidual_def, cfcSqrt_realSymTwo ha hd hdet, one_sub_smul_rankOne_e₀Two,
    realSymTwo_comp_diag_comp]
  have hs_ne : Real.sqrt (a + d + 2 * Real.sqrt (a * d - b ^ 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by linarith [Real.sqrt_pos.mpr hdet]))
  refine realSymTwo_ext_iff ?_ ?_ ?_ <;> field_simp
  ring

private lemma realSymStep_props {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {t : ℝ × ℝ × ℝ} (ha : 0 < t.1) (hb : 0 < t.2.1) (hd : 0 < t.2.2)
    (hdet : 0 < t.1 * t.2.2 - t.2.1 ^ 2) :
    let t' := realSymStep (1 - τ) t
    0 < t'.1 ∧ 0 < t'.2.1 ∧ 0 < t'.2.2 ∧
      t'.1 * t'.2.2 - t'.2.1 ^ 2 = (1 - τ) * (t.1 * t.2.2 - t.2.1 ^ 2) ∧
      t'.2.2 ≤ t.2.2 ∧
      (t.2.1 / t.2.2) * (1 - τ * (Real.sqrt (t.1 * t.2.2 - t.2.1 ^ 2) / t.2.2)) ≤
        t'.2.1 / t'.2.2 := by
  rcases t with ⟨a, b, d⟩; dsimp only [realSymStep]
  set ρ := 1 - τ
  have hρ₀ : 0 < ρ := by linarith
  have hρ₁ : ρ < 1 := by linarith
  set δ := Real.sqrt (a * d - b ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdet
  have hδ_sq : δ ^ 2 = a * d - b ^ 2 := Real.sq_sqrt hdet.le
  have htr_pos : 0 < a + d + 2 * δ := by linarith
  set s := Real.sqrt (a + d + 2 * δ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr htr_pos
  have hs_sq : s ^ 2 = a + d + 2 * δ := Real.sq_sqrt htr_pos.le
  have hs2_ne : s ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs_pos)
  set a' := (ρ * (a + δ) ^ 2 + b ^ 2) / s ^ 2
  set b' := b * (ρ * (a + δ) + d + δ) / s ^ 2
  set d' := (ρ * b ^ 2 + (d + δ) ^ 2) / s ^ 2
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · have hfactor : (a + δ) * (d + δ) - b ^ 2 = δ * s ^ 2 := by nlinarith
    dsimp only [a', b', d']
    field_simp
    calc (ρ * (a + δ) ^ 2 + b ^ 2) * (ρ * b ^ 2 + (d + δ) ^ 2) -
            b ^ 2 * (ρ * (a + δ) + d + δ) ^ 2
        = ρ * ((a + δ) * (d + δ) - b ^ 2) ^ 2 := by ring
      _ = ρ * (δ * s ^ 2) ^ 2 := by rw [hfactor]
      _ = ρ * s ^ 4 * δ ^ 2 := by ring
      _ = ρ * s ^ 4 * (a * d - b ^ 2) := by rw [hδ_sq]
  · have hd_eq : (b ^ 2 + (d + δ) ^ 2) / s ^ 2 = d := by field_simp; nlinarith
    have hle_num : ρ * b ^ 2 + (d + δ) ^ 2 ≤ b ^ 2 + (d + δ) ^ 2 := by nlinarith [sq_nonneg b]
    exact (div_le_div_of_nonneg_right hle_num (sq_nonneg s)).trans_eq hd_eq
  · set D := ρ * b ^ 2 + (d + δ) ^ 2
    have hD_pos : 0 < D := by positivity
    have hratio : b' / d' = (b / d) * (1 - τ * δ * (d + δ) / D) := by
      dsimp only [b', d']
      have hd_ne : d ≠ 0 := hd.ne'
      have hD_ne : D ≠ 0 := hD_pos.ne'
      have hid : d * (ρ * (a + δ) + d + δ) = D - τ * δ * (d + δ) := by
        dsimp only [D, ρ]; nlinarith
      calc (b * (ρ * (a + δ) + d + δ) / s ^ 2) / (D / s ^ 2)
          = b * (d * (ρ * (a + δ) + d + δ)) / (d * D) := by field_simp
        _ = b * (D - τ * δ * (d + δ)) / (d * D) := by rw [hid]
        _ = (b / d) * (1 - τ * δ * (d + δ) / D) := by field_simp
    rw [hratio]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb.le hd.le)
    have hF : δ * (d + δ) / D ≤ δ / d := by
      rw [div_le_div_iff₀ hD_pos hd]; dsimp only [D]
      nlinarith [mul_nonneg hρ₀.le (sq_nonneg b), mul_pos hδ_pos hd]
    have hτF : τ * δ * (d + δ) / D ≤ τ * (δ / d) := by
      calc τ * δ * (d + δ) / D = τ * (δ * (d + δ) / D) := by ring
        _ ≤ τ * (δ / d) := mul_le_mul_of_nonneg_left hF hτ₀.le
    linarith

private lemma lower_bound_of_one_sub_step {ξ u : ℕ → ℝ}
    (hξ : ∀ n, 0 ≤ ξ n) (hu : ∀ n, 0 ≤ u n)
    (hstep : ∀ n, ξ n * (1 - u n) ≤ ξ (n + 1)) {N m : ℕ} (hm : N ≤ m) :
    ξ N * (1 - ∑ k ∈ Finset.Ico N m, u k) ≤ ξ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hNm ih =>
    rw [Finset.sum_Ico_succ_top hNm]
    set S := ∑ k ∈ Finset.Ico N m, u k
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hu k
    by_cases hum : u m ≤ 1
    · have h1 : ξ N * (1 - (S + u m)) ≤ ξ N * (1 - S) * (1 - u m) := by
        linarith [mul_nonneg (mul_nonneg (hξ N) hS) (hu m)]
      exact (h1.trans (mul_le_mul_of_nonneg_right ih (by linarith))).trans (hstep m)
    · push Not at hum
      exact (mul_nonpos_of_nonneg_of_nonpos (hξ N) (by linarith)).trans (hξ (m + 1))

private lemma sum_Ico_pow_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {N m : ℕ} (hm : N ≤ m) :
    ∑ k ∈ Finset.Ico N m, r ^ k ≤ r ^ N / (1 - r) := by
  rw [le_div_iff₀ (by linarith)]
  have hid : (∑ k ∈ Finset.Ico N m, r ^ k) * (1 - r) = r ^ N - r ^ m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hNm ih => rw [Finset.sum_Ico_succ_top hNm, add_mul, ih, pow_succ]; ring
  rw [hid]; linarith [pow_nonneg hr₀ m]

private lemma defectDiagEntry_e₀Two_realSymTwo (a b d : ℝ) :
    defectDiagEntry e₀Two (realSymTwo a b d) = a := by
  rw [defectDiagEntry_def, inner_e₀Two_left, realSymTwo_apply_zero]
  simp [e₀Two, EuclideanSpace.single]

private lemma realSymTwo_iter_eq {τ a₀ b₀ d₀ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hdet₀ : 0 < a₀ * d₀ - b₀ ^ 2) (n : ℕ) :
    let seq : ℕ → ℝ × ℝ × ℝ := Nat.rec (a₀, b₀, d₀) (fun _ t ↦ realSymStep (1 - τ) t)
    weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo a₀ b₀ d₀) n =
        realSymTwo (seq n).1 (seq n).2.1 (seq n).2.2 ∧
      0 < (seq n).1 ∧ 0 < (seq n).2.1 ∧ 0 < (seq n).2.2 ∧
      (seq n).1 * (seq n).2.2 - (seq n).2.1 ^ 2 = (1 - τ) ^ n * (a₀ * d₀ - b₀ ^ 2) := by
  intro seq
  induction n with
  | zero => exact ⟨rfl, ha₀, hb₀, hd₀, by simp [seq]⟩
  | succ n ih =>
    rcases ih with ⟨hiter, ha, hb, hd, hdet⟩
    have hdet_pos : 0 < (seq n).1 * (seq n).2.2 - (seq n).2.1 ^ 2 := by
      rw [hdet]; exact mul_pos (pow_pos (by linarith) n) hdet₀
    have hp := realSymStep_props hτ₀ hτ₁ ha hb hd hdet_pos
    refine ⟨?_, hp.1, hp.2.1, hp.2.2.1, ?_⟩
    · rw [weightedResidualIter_succ, hiter, weightedResidual_realSymTwo (seq n) ha hd hdet_pos]
    · change (realSymStep (1 - τ) (seq n)).1 * (realSymStep (1 - τ) (seq n)).2.2 -
          (realSymStep (1 - τ) (seq n)).2.1 ^ 2 = _
      rw [hp.2.2.2.1, hdet, pow_succ']; ring

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

private lemma tendsto_realSymTwo_coupled_zero {τ a₀ b₀ d₀ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hd₀ : 0 < d₀)
    (hdet₀ : 0 < a₀ * d₀ - b₀ ^ 2) :
    Tendsto (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo a₀ b₀ d₀))
      atTop (𝓝 0) := by
  let seq : ℕ → ℝ × ℝ × ℝ := Nat.rec (a₀, b₀, d₀) (fun _ t ↦ realSymStep (1 - τ) t)
  have hseq := realSymTwo_iter_eq hτ₀ hτ₁ ha₀ hb₀ hd₀ hdet₀
  let a : ℕ → ℝ := fun n ↦ (seq n).1; let b : ℕ → ℝ := fun n ↦ (seq n).2.1
  let d : ℕ → ℝ := fun n ↦ (seq n).2.2
  have ha_pos : ∀ n, 0 < a n := fun n ↦ (hseq n).2.1
  have hb_pos : ∀ n, 0 < b n := fun n ↦ (hseq n).2.2.1
  have hd_pos : ∀ n, 0 < d n := fun n ↦ (hseq n).2.2.2.1
  have hdet_eq : ∀ n, a n * d n - (b n) ^ 2 = (1 - τ) ^ n * (a₀ * d₀ - b₀ ^ 2) :=
    fun n ↦ (hseq n).2.2.2.2
  have hdet_pos : ∀ n, 0 < a n * d n - (b n) ^ 2 := fun n ↦ by
    rw [hdet_eq n]; exact mul_pos (pow_pos (by linarith) n) hdet₀
  have hstep_all : ∀ n, d (n + 1) ≤ d n ∧
      (b n / d n) * (1 - τ * (Real.sqrt (a n * d n - (b n) ^ 2) / d n)) ≤
        b (n + 1) / d (n + 1) := fun n ↦ by
    have hp := realSymStep_props hτ₀ hτ₁ (ha_pos n) (hb_pos n) (hd_pos n) (hdet_pos n)
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ (hstep_all n).1
  have hd_bdd : BddBelow (Set.range d) := ⟨0, Set.forall_mem_range.mpr fun n ↦ (hd_pos n).le⟩
  set d_inf := ⨅ n, d n
  have hd_lim : Tendsto d atTop (𝓝 d_inf) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hd_inf_nn : 0 ≤ d_inf := le_ciInf fun n ↦ (hd_pos n).le
  have hd_ge_inf : ∀ n, d_inf ≤ d n := fun n ↦ ciInf_le hd_bdd n
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hdiag := tendsto_defectDiagEntry_zero (by simp [e₀Two] : ‖e₀Two‖ = 1) hτ₀ hτ₁
      (realSymTwo_nonneg ha₀ hdet₀.le)
    rwa [show (fun n ↦ defectDiagEntry e₀Two
        (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo a₀ b₀ d₀) n)) = a from
      funext fun n ↦ by rw [(hseq n).1, defectDiagEntry_e₀Two_realSymTwo]] at hdiag
  have hd_inf_eq_zero : d_inf = 0 := by
    by_contra hd_ne
    have hd_inf_pos : 0 < d_inf := lt_of_le_of_ne hd_inf_nn (Ne.symm hd_ne)
    set r := Real.sqrt (1 - τ); have hr₀ : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr₁ : r < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    set Δ₀ := Real.sqrt (a₀ * d₀ - b₀ ^ 2); have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr hdet₀
    set C := τ * Δ₀ / d_inf; let ξ : ℕ → ℝ := fun n ↦ b n / d n
    let u : ℕ → ℝ := fun n ↦ τ * (Real.sqrt (a n * d n - (b n) ^ 2) / d n)
    have hu_le : ∀ k, u k ≤ C * r ^ k := fun k ↦ by
      dsimp only [u, C, r, Δ₀]
      rw [show Real.sqrt (a k * d k - (b k) ^ 2) =
          Real.sqrt (1 - τ) ^ k * Real.sqrt (a₀ * d₀ - b₀ ^ 2) by
        rw [hdet_eq k, Real.sqrt_mul (pow_nonneg (by linarith) k), sqrt_pow_nonneg (by linarith)]]
      have hdiv := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ Real.sqrt (1 - τ) ^ k * Real.sqrt (a₀ * d₀ - b₀ ^ 2))
        hd_inf_pos (hd_ge_inf k)
      calc τ * (Real.sqrt (1 - τ) ^ k * Real.sqrt (a₀ * d₀ - b₀ ^ 2) / d k)
          ≤ τ * (Real.sqrt (1 - τ) ^ k * Real.sqrt (a₀ * d₀ - b₀ ^ 2) / d_inf) :=
            mul_le_mul_of_nonneg_left hdiv hτ₀.le
        _ = (τ * Real.sqrt (a₀ * d₀ - b₀ ^ 2) / d_inf) * Real.sqrt (1 - τ) ^ k := by ring
    have htail_lim : Tendsto (fun N : ℕ ↦ C * (r ^ N / (1 - r))) atTop (𝓝 0) := by
      simpa only [zero_div, mul_zero] using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).div_const (1 - r))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp htail_lim).2 (1 / 2 : ℝ) (by norm_num))
    have hN_le := (hN N le_rfl).le
    have hξ_pos_N : 0 < ξ N := div_pos (hb_pos N) (hd_pos N)
    have ha_lower : ∀ m, N ≤ m → d_inf * (ξ N / 2) ^ 2 ≤ a m := fun m hm ↦ by
      have hsum_u : ∑ k ∈ Finset.Ico N m, u k ≤ 1 / 2 := by
        calc ∑ k ∈ Finset.Ico N m, u k
            ≤ ∑ k ∈ Finset.Ico N m, C * r ^ k := Finset.sum_le_sum fun k _ ↦ hu_le k
          _ = C * ∑ k ∈ Finset.Ico N m, r ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ C * (r ^ N / (1 - r)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_pow_le hr₀.le hr₁ hm) (by positivity)
          _ ≤ 1 / 2 := hN_le
      have hξ_m : ξ N / 2 ≤ ξ m := by
        have hlb := lower_bound_of_one_sub_step
          (fun k ↦ div_nonneg (hb_pos k).le (hd_pos k).le)
          (fun k ↦ mul_nonneg hτ₀.le (div_nonneg (Real.sqrt_nonneg _) (hd_pos k).le))
          (fun k ↦ (hstep_all k).2) hm
        linarith [mul_le_mul_of_nonneg_left hsum_u hξ_pos_N.le]
      have hsq_le : (ξ N / 2) ^ 2 ≤ (ξ m) ^ 2 := pow_le_pow_left₀ (by positivity) hξ_m 2
      have had_ge : d m * (ξ m) ^ 2 ≤ a m := by
        dsimp only [ξ]; have hd_ne : d m ≠ 0 := (hd_pos m).ne'
        have h1 : d m * (b m / d m) ^ 2 = (b m) ^ 2 / d m := by field_simp
        rw [h1, div_le_iff₀ (hd_pos m)]; linarith [hdet_pos m]
      calc d_inf * (ξ N / 2) ^ 2 ≤ d m * (ξ N / 2) ^ 2 :=
            mul_le_mul_of_nonneg_right (hd_ge_inf m) (sq_nonneg _)
        _ ≤ d m * (ξ m) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (hd_pos m).le
        _ ≤ a m := had_ge
    have hlim_le : d_inf * (ξ N / 2) ^ 2 ≤ 0 :=
      ge_of_tendsto ha_lim (eventually_atTop.mpr ⟨N, ha_lower⟩)
    linarith [show 0 < d_inf * (ξ N / 2) ^ 2 by positivity]
  rw [hd_inf_eq_zero] at hd_lim
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have had_lim : Tendsto (fun n ↦ a n * d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha_lim.mul hd_lim
    have hbsq : Tendsto (fun n ↦ (b n) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by linarith [hdet_pos n]) had_lim
    simpa only [Real.sqrt_zero, Function.comp_def, fun n ↦ Real.sqrt_sq (hb_pos n).le] using
      (Real.continuous_sqrt.tendsto 0).comp hbsq
  rw [show weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo a₀ b₀ d₀) =
      fun n ↦ (a n : ℝ) • rankOne ℂ e₀Two e₀Two +
        (b n : ℝ) • (rankOne ℂ e₀Two e₁Two + rankOne ℂ e₁Two e₀Two) +
        (d n : ℝ) • rankOne ℂ e₁Two e₁Two from funext fun n ↦ (hseq n).1]
  have h1 : Tendsto (fun n ↦ (a n : ℝ) • rankOne ℂ e₀Two e₀Two) atTop (𝓝 0) := by
    simpa only [zero_smul] using ha_lim.smul_const (rankOne ℂ e₀Two e₀Two)
  have h2 : Tendsto
      (fun n ↦ (b n : ℝ) • (rankOne ℂ e₀Two e₁Two + rankOne ℂ e₁Two e₀Two)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hb_lim.smul_const (rankOne ℂ e₀Two e₁Two + rankOne ℂ e₁Two e₀Two)
  have h3 : Tendsto (fun n ↦ (d n : ℝ) • rankOne ℂ e₁Two e₁Two) atTop (𝓝 0) := by
    simpa only [zero_smul] using hd_lim.smul_const (rankOne ℂ e₁Two e₁Two)
  simpa only [add_zero] using (h1.add h2).add h3

end RealSymTwoEngine

/-! ### Section 2: Complete Classification in Weighted Active Dimension `2` -/

section ActiveDimTwoBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma exists_unit_mem_orthogonal_of_finrank_eq_two
    (hdim : Module.finrank ℂ E = 2) {e : E} (he : ‖e‖ = 1) :
    ∃ f : E, f ∈ (ℂ ∙ e)ᗮ ∧ ‖f‖ = 1 := by
  have : FiniteDimensional ℂ E := FiniteDimensional.of_finrank_pos (by omega)
  have he_ne : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; norm_num at he
  have hdim_orth : Module.finrank ℂ ↥(ℂ ∙ e)ᗮ = 1 := by
    have h1 : Module.finrank ℂ (ℂ ∙ e) = 1 := finrank_span_singleton he_ne
    have hsum := (ℂ ∙ e).finrank_add_finrank_orthogonal
    omega
  let b_orth := (stdOrthonormalBasis ℂ ↥(ℂ ∙ e)ᗮ).reindex (finCongr hdim_orth)
  exact ⟨(b_orth 0 : E), (b_orth 0).2, (Submodule.norm_coe _).trans (b_orth.orthonormal.1 0)⟩

private lemma orthonormal_twoVec {e f : E} (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    Orthonormal ℂ ![e, f] := by
  have hef : ⟪e, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (ℂ ∙ e) f).mp hf_orth e (Submodule.mem_span_singleton_self e)
  have hfe : ⟪f, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hef, map_zero]
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [hef, hfe, inner_self_eq_norm_sq_to_K, he, hf]

private noncomputable def twoBasis (hdim : Module.finrank ℂ E = 2) {e f : E}
    (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    OrthonormalBasis (Fin 2) ℂ E := by
  have : FiniteDimensional ℂ E := FiniteDimensional.of_finrank_pos (by omega)
  exact (basisOfOrthonormalOfCardEqFinrank (orthonormal_twoVec he hf_orth hf)
    (by simp [hdim])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_twoVec he hf_orth hf)

private lemma coe_twoBasis (hdim : Module.finrank ℂ E = 2) {e f : E}
    (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    (twoBasis hdim he hf_orth hf : Fin 2 → E) = ![e, f] := by
  rw [twoBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma twoBasis_zero (hdim : Module.finrank ℂ E = 2) {e f : E}
    (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    twoBasis hdim he hf_orth hf 0 = e := congr_fun (coe_twoBasis hdim he hf_orth hf) 0

private lemma twoBasis_one (hdim : Module.finrank ℂ E = 2) {e f : E}
    (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    twoBasis hdim he hf_orth hf 1 = f := congr_fun (coe_twoBasis hdim he hf_orth hf) 1

private lemma eq_inner_smul_add_of_finrank_eq_two (hdim : Module.finrank ℂ E = 2) {e f : E}
    (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) (x : E) :
    x = ⟪e, x⟫_ℂ • e + ⟪f, x⟫_ℂ • f := by
  have hsum := ((twoBasis hdim he hf_orth hf).sum_repr' x).symm
  rwa [Fin.sum_univ_two, twoBasis_zero, twoBasis_one] at hsum

private lemma transverseProj_eq_rankOne_of_finrank_eq_two (hdim : Module.finrank ℂ E = 2)
    {e f : E} (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    transverseProj e = rankOne ℂ f f := by
  ext x; rw [transverseProj_apply, rankOne_apply]
  exact (eq_sub_of_add_eq' (eq_inner_smul_add_of_finrank_eq_two hdim he hf_orth hf x).symm).symm

/-- In complex Hilbert dimension `2`, for a positive operator `T₀`, a unit vector `e`, and a unit
vector `f ∈ (ℂ ∙ e)ᗮ`, the off-diagonal entry `⟪e, T₀ f⟫_ℂ` vanishes if and only if `(ℂ ∙ e)ᗮ`
reduces `T₀`. -/
theorem inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : 0 ≤ T₀)
    {e f : E} (he : ‖e‖ = 1) (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    ⟪e, T₀ f⟫_ℂ = 0 ↔ (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E) := by
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨fun hb₀ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hinv, _⟩ ↦ ?_⟩
  · have hex : ⟪e, x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e) x).mp hx e (Submodule.mem_span_singleton_self e)
    have hx_eq : x = ⟪f, x⟫_ℂ • f := by
      have h := eq_inner_smul_add_of_finrank_eq_two hdim he hf_orth hf x
      rwa [hex, zero_smul, zero_add] at h
    rw [hx_eq, map_smul, Submodule.mem_orthogonal]
    intro u hu; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, inner_smul_right, coe_coe, hb₀, mul_zero, mul_zero]
  · rw [Submodule.orthogonal_orthogonal (ℂ ∙ e)] at hx ⊢
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hfe : ⟪f, T₀ e⟫_ℂ = 0 := by
      rw [← (nonneg_iff_isPositive.mp hT₀).inner_left_eq_inner_right f e,
        ← inner_conj_symm (T₀ f) e, hb₀, map_zero]
    have hTe : T₀ e = ⟪e, T₀ e⟫_ℂ • e := by
      have h := eq_inner_smul_add_of_finrank_eq_two hdim he hf_orth hf (T₀ e)
      rwa [hfe, zero_smul, add_zero] at h
    rw [map_smul, coe_coe, hTe, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · exact (Submodule.mem_orthogonal (ℂ ∙ e) (T₀ f)).mp (hinv f hf_orth) e
      (Submodule.mem_span_singleton_self e)

end ActiveDimTwoBasis

section ActiveDimTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Two-dimensional reducing branch (ambient rank-one form).** In complex Hilbert dimension `2`,
if `0 ≤ T₀`, `‖e‖ = 1`, `0 < τ`, `τ < 1`, `f ∈ (ℂ ∙ e)ᗮ` with `‖f‖ = 1`, and `⟪e, T₀ f⟫_ℂ = 0`,
then `weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` equals
`(RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • rankOne ℂ f f`. -/
theorem weightedResidualLimit_eq_smul_rankOne_of_finrank_eq_two_of_inner_eq_zero
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : 0 ≤ T₀)
    {e f : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) (hb₀ : ⟪e, T₀ f⟫_ℂ = 0) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ =
      (RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • rankOne ℂ f f := by
  have hRed :=
    (inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two hdim hT₀ he hf_orth hf).mp hb₀
  rw [weightedResidualLimit_eq_compression_of_isReducing he hτ₀ hτ₁ hT₀ hRed,
    transverseProj_eq_rankOne_of_finrank_eq_two hdim he hf_orth hf]
  have hd₀ : ((RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) : ℂ) = ⟪f, T₀ f⟫_ℂ := ofReal_defectDiagEntry f hT₀
  ext x
  simp only [comp_apply, rankOne_apply, smul_apply, map_smul, ← Complex.coe_smul,
    hd₀, smul_smul, mul_comm ⟪f, x⟫_ℂ ⟪f, T₀ f⟫_ℂ]

/-- **Two-dimensional reducing branch (block-diagonal form).** In complex Hilbert dimension `2`,
under `⟪e, T₀ f⟫_ℂ = 0`, conjugating `weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` by
`(ℂ ∙ e).orthogonalDecomposition` yields `blockOp 0 0 0 ((RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • 1)`. -/
theorem conj_orthogonalDecomposition_weightedResidualLimit_of_finrank_eq_two_of_inner_eq_zero
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : 0 ≤ T₀)
    {e f : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) (hb₀ : ⟪e, T₀ f⟫_ℂ = 0) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp 0 0 0 ((RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • 1) := by
  have hRed :=
    (inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two hdim hT₀ he hf_orth hf).mp hb₀
  rw [conj_orthogonalDecomposition_weightedResidualLimit_of_isReducing he hτ₀ hτ₁ hT₀ hRed,
    blockOp_eq_iff]
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hd₀ : ((RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) : ℂ) = ⟪f, T₀ f⟫_ℂ := ofReal_defectDiagEntry f hT₀
  ext v
  have hv_eq : (v : E) = ⟪f, (v : E)⟫_ℂ • f := by
    have h0 : ⟪e, (v : E)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e) v.1).mp v.2 e (Submodule.mem_span_singleton_self e)
    have h := eq_inner_smul_add_of_finrank_eq_two hdim he hf_orth hf (v : E)
    rwa [h0, zero_smul, zero_add] at h
  simp only [defectTransverseBlock_apply, smul_apply, one_apply_eq_self,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_smul_of_tower,
    ← transverseProj_eq_starProjection he,
    transverseProj_eq_rankOne_of_finrank_eq_two hdim he hf_orth hf]
  conv_lhs => rw [hv_eq]
  rw [map_smul, rankOne_apply, inner_smul_right, ← Complex.coe_smul, hd₀,
    mul_comm ⟪f, (v : E)⟫_ℂ ⟪f, T₀ f⟫_ℂ, mul_smul, ← hv_eq]

/-- **Two-dimensional coupled collapse in operator norm.** In complex Hilbert dimension `2`, if
`T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`, `τ < 1`, `f ∈ (ℂ ∙ e)ᗮ` with `‖f‖ = 1`, and
`⟪e, T₀ f⟫_ℂ ≠ 0`, then `weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀` converges in operator
norm to `0`. -/
theorem tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀)
    {e f : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) (hb₀ : ⟪e, T₀ f⟫_ℂ ≠ 0) :
    Tendsto (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀) atTop (𝓝 0) := by
  set β : ℂ := ⟪e, T₀ f⟫_ℂ
  have hβ_norm_pos : 0 < ‖β‖ := norm_pos_iff.mpr hb₀
  have hβ_norm_ne : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_norm_pos.ne'
  let ω : ℂ := starRingEnd ℂ β / (‖β‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    simp only [ω, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hβ_norm_pos.le,
      div_self hβ_norm_pos.ne']
  let f' : E := ω • f
  have hf'_orth : f' ∈ (ℂ ∙ e)ᗮ := (ℂ ∙ e)ᗮ.smul_mem ω hf_orth
  have hf'_norm : ‖f'‖ = 1 := by rw [norm_smul, hω_norm, hf, one_mul]
  have hinner_ef' : ⟪e, T₀ f'⟫_ℂ = (‖β‖ : ℂ) := by
    dsimp only [f', ω]
    rw [map_smul, inner_smul_right, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ β) β,
      RCLike.mul_conj]
    field_simp [hβ_norm_ne]; rfl
  have hT₀_pos : T₀.IsPositive := nonneg_iff_isPositive.mp hT₀.nonneg
  have hinner_f'e : ⟪f', T₀ e⟫_ℂ = (‖β‖ : ℂ) := by
    rw [← hT₀_pos.inner_left_eq_inner_right f' e, ← inner_conj_symm (T₀ f') e, hinner_ef',
      Complex.conj_ofReal]
  let b := twoBasis hdim he hf'_orth hf'_norm
  let U : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := b.repr
  have hUe : U e = e₀Two := by
    rw [← twoBasis_zero hdim he hf'_orth hf'_norm]; exact b.repr_self 0
  have hUsym_0 : U.symm e₀Two = e :=
    (b.repr_symm_single 0).trans (twoBasis_zero hdim he hf'_orth hf'_norm)
  have hUsym_1 : U.symm e₁Two = f' :=
    (b.repr_symm_single 1).trans (twoBasis_one hdim he hf'_orth hf'_norm)
  set a₀ : ℝ := defectDiagEntry e T₀
  set d₀ : ℝ := defectDiagEntry f' T₀
  obtain ⟨_, c, hc_pos, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hT₀
  have ha₀_pos : 0 < a₀ := by
    have h := hcoer e; rw [he, one_pow, mul_one] at h; exact lt_of_lt_of_le hc_pos h
  have hd₀_pos : 0 < d₀ := by
    have h := hcoer f'; rw [hf'_norm, one_pow, mul_one] at h; exact lt_of_lt_of_le hc_pos h
  have hdet₀_pos : 0 < a₀ * d₀ - ‖β‖ ^ 2 := by
    let w : E := (d₀ : ℂ) • e - (‖β‖ : ℂ) • f'
    have he_f' : ⟪e, f'⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e) f').mp hf'_orth e (Submodule.mem_span_singleton_self e)
    have hf'_e : ⟪f', e⟫_ℂ = 0 := by rw [← inner_conj_symm, he_f', map_zero]
    have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
    have hf'f' : ⟪f', f'⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf'_norm]; norm_num
    have hw_sq : ‖w‖ ^ 2 = d₀ ^ 2 + ‖β‖ ^ 2 := by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E]; dsimp only [w]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hee, hf'f', he_f', hf'_e, mul_one, mul_zero, sub_zero, zero_sub,
        RCLike.re_to_complex, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hw_pos : 0 < RCLike.re ⟪w, T₀ w⟫_ℂ :=
      lt_of_lt_of_le (mul_pos hc_pos (by rw [hw_sq]; positivity)) (hcoer w)
    have hw_eval : RCLike.re ⟪w, T₀ w⟫_ℂ = d₀ * (a₀ * d₀ - ‖β‖ ^ 2) := by
      dsimp only [w]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, ← ofReal_defectDiagEntry e hT₀.nonneg,
        ← ofReal_defectDiagEntry f' hT₀.nonneg, hinner_ef', hinner_f'e, RCLike.re_to_complex,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [a₀, d₀]; ring
    rw [hw_eval] at hw_pos; nlinarith
  have hW_conj : (U : E →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L ((τ : ℝ) • rankOne ℂ e e) ∘L
      (U.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] E) = (τ : ℝ) • rankOne ℂ e₀Two e₀Two := by
    rw [show (U : E →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L ((τ : ℝ) • rankOne ℂ e e) ∘L
        (U.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] E) = (τ : ℝ) • ((U : E →L[ℂ] _) ∘L
          rankOne ℂ e e ∘L (U.symm : _ →L[ℂ] E)) by ext y; simp, conj_rankOne U e e, hUe]
  have hT₀_conj : (U : E →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L T₀ ∘L
      (U.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] E) = realSymTwo a₀ ‖β‖ d₀ := by
    ext y i
    have hy : U.symm y = y 0 • e + y 1 • f' := by
      conv_lhs => rw [show y = y 0 • e₀Two + y 1 • e₁Two by
        ext j; fin_cases j <;> dsimp only <;> simp [e₀Two, e₁Two, EuclideanSpace.single]]
      rw [map_add, map_smul, map_smul, hUsym_0, hUsym_1]
    change b.repr (T₀ (U.symm y)) i = realSymTwo a₀ ‖β‖ d₀ y i
    rw [b.repr_apply_apply, hy, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
      inner_smul_right]
    fin_cases i <;> dsimp only [b]
    · rw [Fin.zero_eta, twoBasis_zero, realSymTwo_apply_zero,
        ← ofReal_defectDiagEntry e hT₀.nonneg, hinner_ef']
      dsimp only [a₀]; ring
    · rw [Fin.mk_one, twoBasis_one, realSymTwo_apply_one,
        ← ofReal_defectDiagEntry f' hT₀.nonneg, hinner_f'e]
      dsimp only [d₀]; ring
  have hW1 : (τ : ℝ) • rankOne ℂ e e ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  have hiter_eq : ∀ n, weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n =
      (U.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] E) ∘L
        weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo a₀ ‖β‖ d₀) n ∘L
        (U : E →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun n ↦ by
    have hc := weightedResidualIter_conj U hW1 hT₀.nonneg n; rw [hW_conj, hT₀_conj] at hc
    ext x
    have h1 : weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two) (realSymTwo a₀ ‖β‖ d₀) n
        (U x) = U (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n (U.symm (U x))) :=
      DFunLike.congr_fun hc (U x)
    rw [U.symm_apply_apply] at h1
    change _ = U.symm (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀Two e₀Two)
      (realSymTwo a₀ ‖β‖ d₀) n (U x))
    rw [h1, U.symm_apply_apply]
  rw [funext hiter_eq]
  have hcont : Continuous (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (U.symm : _ →L[ℂ] E) ∘L A ∘L (U : E →L[ℂ] _)) := by fun_prop
  simpa only [comp_zero, zero_comp, Function.comp_def] using
    (hcont.tendsto 0).comp (tendsto_realSymTwo_coupled_zero hτ₀ hτ₁ ha₀_pos hβ_norm_pos hd₀_pos
      hdet₀_pos)

/-- In complex Hilbert dimension `2`, if `T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`, `τ < 1`,
`f ∈ (ℂ ∙ e)ᗮ` with `‖f‖ = 1`, and `⟪e, T₀ f⟫_ℂ ≠ 0`, then
`weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ = 0`. -/
theorem weightedResidualLimit_eq_zero_of_finrank_eq_two_of_inner_ne_zero
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀)
    {e f : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) (hb₀ : ⟪e, T₀ f⟫_ℂ ≠ 0) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ = 0 :=
  (eq_weightedResidualLimit_of_tendsto_norm
    (tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero
      hdim hT₀ he hτ₀ hτ₁ hf_orth hf hb₀)).symm

/-- **Basis-free two-dimensional coupled collapse in operator norm.** In complex Hilbert dimension
`2`, if `T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `(ℂ ∙ e)ᗮ` does not reduce
`T₀`, then `weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀` converges in operator norm to
`0`. -/
theorem tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_not_isReducing
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀)
    {e : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hnc : ¬ (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) :
    Tendsto (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀) atTop (𝓝 0) := by
  obtain ⟨f, hf_orth, hf⟩ := exists_unit_mem_orthogonal_of_finrank_eq_two hdim he
  have hb₀ : ⟪e, T₀ f⟫_ℂ ≠ 0 := fun h0 ↦
    hnc ((inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two hdim hT₀.nonneg he hf_orth hf).mp h0)
  exact tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero
    hdim hT₀ he hτ₀ hτ₁ hf_orth hf hb₀

/-- **Basis-free two-dimensional coupled collapse of the limit.** In complex Hilbert dimension `2`,
if `T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `(ℂ ∙ e)ᗮ` does not reduce `T₀`,
then `weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ = 0`. -/
theorem weightedResidualLimit_eq_zero_of_finrank_eq_two_of_not_isReducing
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀)
    {e : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hnc : ¬ (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ = 0 :=
  (eq_weightedResidualLimit_of_tendsto_norm
    (tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_not_isReducing
      hdim hT₀ he hτ₀ hτ₁ hnc)).symm

/-- **Complete classification in weighted active dimension `2` (`(e, τ)` parameterization).**
In complex Hilbert dimension `2`, for strictly positive `T₀`, unit `e`, `τ ∈ (0, 1)`, and unit
`f ∈ (ℂ ∙ e)ᗮ`: `⟪e, T₀ f⟫_ℂ = 0` holds iff `(ℂ ∙ e)ᗮ` reduces `T₀`, in which case `T_∞` equals
`(RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • rankOne ℂ f f` (`0 ⊕ d₀`); otherwise `T_∞ = 0`. -/
theorem weightedResidualLimit_smul_rankOne_dichotomy_of_finrank_eq_two
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀)
    {e f : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hf_orth : f ∈ (ℂ ∙ e)ᗮ) (hf : ‖f‖ = 1) :
    (⟪e, T₀ f⟫_ℂ = 0 ↔ (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) ∧
      (⟪e, T₀ f⟫_ℂ = 0 →
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ =
            (RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • rankOne ℂ f f ∧
          ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
              weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ∘L
              ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
            blockOp 0 0 0 ((RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • 1)) ∧
      (⟪e, T₀ f⟫_ℂ ≠ 0 →
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ = 0) :=
  ⟨inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two hdim hT₀.nonneg he hf_orth hf,
   fun hb₀ ↦
     ⟨weightedResidualLimit_eq_smul_rankOne_of_finrank_eq_two_of_inner_eq_zero
        hdim hT₀.nonneg he hτ₀ hτ₁ hf_orth hf hb₀,
      conj_orthogonalDecomposition_weightedResidualLimit_of_finrank_eq_two_of_inner_eq_zero
        hdim hT₀.nonneg he hτ₀ hτ₁ hf_orth hf hb₀⟩,
   fun hb₀ ↦
     weightedResidualLimit_eq_zero_of_finrank_eq_two_of_inner_ne_zero
       hdim hT₀ he hτ₀ hτ₁ hf_orth hf hb₀⟩

/-- **Complete classification in weighted active dimension `2` (`rankOne ℂ u_E u_E` contraction
form).** In complex Hilbert dimension `2`, for strictly positive `T₀`, a nonzero strict contraction
vector `u_E` (`u_E ≠ 0`, `‖u_E‖ < 1`) with `e = (‖u_E‖⁻¹ : ℝ) • u_E`, and unit `f ∈ (ℂ ∙ e)ᗮ`:
`⟪e, T₀ f⟫_ℂ = 0` holds iff `(ℂ ∙ e)ᗮ` reduces `T₀` (yielding `T_∞ = 0 ⊕ d₀`); else `T_∞ = 0`. -/
theorem weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two
    (hdim : Module.finrank ℂ E = 2) {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀)
    {u_E f : E} (hu₀ : u_E ≠ 0) (hu₁ : ‖u_E‖ < 1)
    (hf_orth : f ∈ (ℂ ∙ ((‖u_E‖⁻¹ : ℝ) • u_E))ᗮ) (hf : ‖f‖ = 1) :
    let e : E := (‖u_E‖⁻¹ : ℝ) • u_E
    (⟪e, T₀ f⟫_ℂ = 0 ↔ (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) ∧
      (⟪e, T₀ f⟫_ℂ = 0 →
        weightedResidualLimit (rankOne ℂ u_E u_E) T₀ =
            (RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • rankOne ℂ f f ∧
          ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
              weightedResidualLimit (rankOne ℂ u_E u_E) T₀ ∘L
              ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
            blockOp 0 0 0 ((RCLike.re ⟪f, T₀ f⟫_ℂ : ℝ) • 1)) ∧
      (⟪e, T₀ f⟫_ℂ ≠ 0 →
        weightedResidualLimit (rankOne ℂ u_E u_E) T₀ = 0) := by
  intro e
  have he : ‖e‖ = 1 := norm_inv_smul_eq_one hu₀
  obtain ⟨hτ₀, hτ₁⟩ := norm_sq_mem_Ioo hu₀ hu₁
  rw [weightedResidualLimit_rankOne_eq_normalize hu₀ T₀]
  exact weightedResidualLimit_smul_rankOne_dichotomy_of_finrank_eq_two
    hdim hT₀ he hτ₀ hτ₁ hf_orth hf

end ActiveDimTwo

/-! ### Section 3: Codimension-`2` Classification Relative to `maxReducingOrthogonal` -/

section CodimTwoMaxReducing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma isStrictlyPositive_restrict_of_isStrictlyPositive
    {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀) {M : Submodule ℂ E} [CompleteSpace M]
    (hM : ∀ x ∈ M, T₀ x ∈ M) :
    IsStrictlyPositive (T₀.restrict hM) := by
  obtain ⟨_, c, hc_pos, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hT₀
  have hT₀_pos : T₀.IsPositive := nonneg_iff_isPositive.mp hT₀.nonneg
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, c, hc_pos, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext x : 1; refine ext_inner_right ℂ fun y ↦ ?_
    rw [adjoint_inner_left, Submodule.coe_inner, Submodule.coe_inner, coe_restrict_apply,
      coe_restrict_apply, hT₀_pos.inner_left_eq_inner_right (x : E) (y : E)]
  · simpa only [Submodule.coe_inner, coe_restrict_apply, Submodule.norm_coe] using hcoer (x : E)

private lemma not_isReducing_transverse_on_maxReducingOrthogonal
    {T₀ : E →L[ℂ] E} {e : E} (he : ‖e‖ = 1)
    (hdim : Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2) :
    let K := maxReducingOrthogonal T₀ e
    let e_K : ↥Kᗮ := Kᗮ.orthogonalProjectionOnto e
    let S₀ : ↥Kᗮ →L[ℂ] ↥Kᗮ := T₀.restrict
      ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        (isReducing_maxReducingOrthogonal T₀ e).orthogonal_mem_invtSubmodule)
    ¬ (ℂ ∙ e_K)ᗮ.IsReducing (S₀ : Module.End ℂ ↥Kᗮ) := by
  intro K e_K S₀ hRedL
  change Module.finrank ℂ ↥Kᗮ = 2 at hdim
  have : CompleteSpace ↥Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have : FiniteDimensional ℂ ↥Kᗮ := FiniteDimensional.of_finrank_pos (by omega)
  have heK_mem : e ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro k hk; rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal (ℂ ∙ e) k).mp (maxReducingOrthogonal_le_orthogonal T₀ e hk) e
      (Submodule.mem_span_singleton_self e)
  have heK_coe : (e_K : E) = e := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
    exact heK_mem
  have heK_norm : ‖e_K‖ = 1 := by rw [← Submodule.norm_coe, heK_coe, he]
  have heK_ne : e_K ≠ 0 := by intro h0; rw [h0, norm_zero] at heK_norm; norm_num at heK_norm
  set L : Submodule ℂ ↥Kᗮ := (ℂ ∙ e_K)ᗮ
  have hdim_L : Module.finrank ℂ ↥L = 1 := by
    have h1 : Module.finrank ℂ (ℂ ∙ e_K) = 1 := finrank_span_singleton heK_ne
    have hsum := (ℂ ∙ e_K).finrank_add_finrank_orthogonal
    dsimp only [L]; rw [h1, hdim] at hsum; omega
  obtain ⟨v₀, hv₀_ne, _⟩ := finrank_eq_one_iff'.mp hdim_L
  have hv₀_val_ne : (v₀ : ↥Kᗮ) ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  set L_E : Submodule ℂ E := L.map Kᗮ.subtype
  set M : Submodule ℂ E := K ⊔ L_E
  have hKR := isReducing_maxReducingOrthogonal T₀ e
  have hK_inv := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hKR.mem_invtSubmodule
  have hL_inv := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hRedL.mem_invtSubmodule
  have hLorth_inv :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hRedL.orthogonal_mem_invtSubmodule
  have hLE_orth : L_E ≤ (ℂ ∙ e)ᗮ := by
    rintro _ ⟨w, hwL, rfl⟩; rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have h0 : ⟪e_K, w⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e_K) w).mp hwL e_K (Submodule.mem_span_singleton_self e_K)
    rw [inner_smul_left, Submodule.subtype_apply, ← heK_coe, ← Submodule.coe_inner, h0, mul_zero]
  have hM_orth : M ≤ (ℂ ∙ e)ᗮ := sup_le (maxReducingOrthogonal_le_orthogonal T₀ e) hLE_orth
  have hM_red : M.IsReducing (T₀ : Module.End ℂ E) := by
    rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
      Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨k, hk, _, ⟨w, hwL, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]; exact Submodule.add_mem_sup (hK_inv k hk) ⟨S₀ w, hL_inv w hwL, rfl⟩
    · have hxK : x ∈ Kᗮ := (Submodule.mem_orthogonal K x).mpr fun k hk ↦
        (Submodule.mem_orthogonal M x).mp hx k (Submodule.mem_sup_left hk)
      let x' : ↥Kᗮ := ⟨x, hxK⟩
      have hx'L : x' ∈ Lᗮ := (Submodule.mem_orthogonal L x').mpr fun w hwL ↦ by
        rw [Submodule.coe_inner]
        exact (Submodule.mem_orthogonal M x).mp hx (w : E) (Submodule.mem_sup_right ⟨w, hwL, rfl⟩)
      have hSx' : S₀ x' ∈ Lᗮ := hLorth_inv x' hx'L
      have hTx_eq : (T₀ : Module.End ℂ E) x = (S₀ x' : E) := rfl
      rw [Submodule.mem_orthogonal]; intro m hm
      obtain ⟨k, hk, _, ⟨w, hwL, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hm
      rw [inner_add_left, hTx_eq, Submodule.subtype_apply,
        (Submodule.mem_orthogonal K (S₀ x' : E)).mp (S₀ x').2 k hk, zero_add, ← Submodule.coe_inner]
      exact (Submodule.mem_orthogonal L (S₀ x')).mp hSx' w hwL
  have hv_in_K : ((v₀ : ↥Kᗮ) : E) ∈ K :=
    le_maxReducingOrthogonal hM_red hM_orth (Submodule.mem_sup_right ⟨(v₀ : ↥Kᗮ), v₀.2, rfl⟩)
  exact hv₀_val_ne (Subtype.ext (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal K ((v₀ : ↥Kᗮ) : E)).mp (v₀ : ↥Kᗮ).2 _ hv_in_K)))

private lemma conj_starProjection_comp_of_isReducing {M : Submodule ℂ E} [CompleteSpace M]
    {T₀ : E →L[ℂ] E} (hMR : M.IsReducing (T₀ : Module.End ℂ E)) :
    (M.orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥M × ↥Mᗮ)) ∘L
        (M.starProjection ∘L T₀ ∘L M.starProjection) ∘L
        (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[ℂ] E) =
      blockOp
        (T₀.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.mem_invtSubmodule))
        0 0 0 := by
  have hinv := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hMR.mem_invtSubmodule
  rw [conj_orthogonalDecomposition_eq_blockOp (M.starProjection ∘L T₀ ∘L M.starProjection) M,
    blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u; have hTu : T₀ (u : E) ∈ M := hinv u u.2
    simp only [subspaceBlock11_apply, comp_apply, coe_restrict_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr u.2,
      Submodule.starProjection_eq_self_iff.mpr hTu]
  · ext v; simp only [subspaceBlock12_apply, comp_apply, zero_apply, Submodule.coe_zero,
      M.starProjection_apply_eq_zero_iff.mpr v.2, map_zero]
  · ext u : 1; rw [subspaceBlock21_apply, zero_apply, comp_apply, comp_apply]
    exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (M.starProjection_apply_mem _)
  · ext v; simp only [subspaceBlock22_apply, comp_apply, zero_apply, Submodule.coe_zero,
      M.starProjection_apply_eq_zero_iff.mpr v.2, map_zero]

private lemma symm_comp_blockOp_restrict_zero {M : Submodule ℂ E} [CompleteSpace M]
    {T₀ : E →L[ℂ] E} (hMR : M.IsReducing (T₀ : Module.End ℂ E)) :
    (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[ℂ] E) ∘L
        blockOp (T₀.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.mem_invtSubmodule)) 0 0 (0 : ↥Mᗮ →L[ℂ] ↥Mᗮ) ∘L
        (M.orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥M × ↥Mᗮ)) =
      M.starProjection ∘L T₀ ∘L M.starProjection := by
  set U := M.orthogonalDecomposition
  have hc := conj_starProjection_comp_of_isReducing hMR
  ext x
  have h1 : U ((M.starProjection ∘L T₀ ∘L M.starProjection) (U.symm (U x))) =
      blockOp (T₀.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hMR.mem_invtSubmodule)) 0 0 0 (U x) := DFunLike.congr_fun hc (U x)
  rw [U.symm_apply_apply] at h1
  change U.symm (blockOp (T₀.restrict _) 0 0 0 (U x)) = _
  rw [← h1, U.symm_apply_apply]

/-- **Operator-norm convergence in codimension `2` relative to `maxReducingOrthogonal`.** On any
complete complex Hilbert space `E`, if `T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`, `τ < 1`, and
`Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2`, then
`weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀` converges in operator norm to
`(maxReducingOrthogonal T₀ e).starProjection ∘L T₀ ∘L
  (maxReducingOrthogonal T₀ e).starProjection`. -/
theorem tendsto_weightedResidualIter_starProjection_comp_of_finrank_orthogonal_eq_two
    {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀) {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hdim : Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2) :
    Tendsto (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀) atTop
      (𝓝 ((maxReducingOrthogonal T₀ e).starProjection ∘L T₀ ∘L
        (maxReducingOrthogonal T₀ e).starProjection)) := by
  set K := maxReducingOrthogonal T₀ e
  have : CompleteSpace ↥Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have hKR := isReducing_maxReducingOrthogonal T₀ e
  have hKe := maxReducingOrthogonal_le_orthogonal T₀ e
  have hW1 : (τ : ℝ) • rankOne ℂ e e ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  let e_K : ↥Kᗮ := Kᗮ.orthogonalProjectionOnto e
  let S₀ : ↥Kᗮ →L[ℂ] ↥Kᗮ := T₀.restrict
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hKR.orthogonal_mem_invtSubmodule)
  let A₀ : ↥K →L[ℂ] ↥K := T₀.restrict
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hKR.mem_invtSubmodule)
  have heK_mem : e ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro k hk; rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal (ℂ ∙ e) k).mp (hKe hk) e (Submodule.mem_span_singleton_self e)
  have heK_norm : ‖e_K‖ = 1 := by
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr heK_mem, he]
  have hS₀_sp : IsStrictlyPositive S₀ := isStrictlyPositive_restrict_of_isStrictlyPositive hT₀ _
  have hnc : ¬ (ℂ ∙ e_K)ᗮ.IsReducing (S₀ : Module.End ℂ ↥Kᗮ) :=
    not_isReducing_transverse_on_maxReducingOrthogonal he hdim
  have hS_lim : Tendsto (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀) atTop (𝓝 0) :=
    tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_not_isReducing
      hdim hS₀_sp heK_norm hτ₀ hτ₁ hnc
  set U := K.orthogonalDecomposition
  have hiter_eq : ∀ n, weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n =
      (U.symm : WithLp 2 (↥K × ↥Kᗮ) →L[ℂ] E) ∘L
        blockOp A₀ 0 0 (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀ n) ∘L
        (U : E →L[ℂ] WithLp 2 (↥K × ↥Kᗮ)) := fun n ↦ by
    have hc := conj_weightedResidualIter_of_le_orthogonal hKR hKe hW1 hT₀.nonneg n
    ext x
    have h1 : U (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n (U.symm (U x))) =
        blockOp A₀ 0 0 (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀ n) (U x) :=
      DFunLike.congr_fun hc (U x)
    rw [U.symm_apply_apply] at h1
    change _ = U.symm (blockOp A₀ 0 0 _ (U x))
    rw [← h1, U.symm_apply_apply]
  rw [funext hiter_eq, ← symm_comp_blockOp_restrict_zero hKR]
  have hblk_cont : Continuous (fun B : ↥Kᗮ →L[ℂ] ↥Kᗮ ↦ blockOp (0 : ↥K →L[ℂ] ↥K) 0 0 B) := by
    let f_lin : (↥Kᗮ →L[ℂ] ↥Kᗮ) →ₗ[ℂ] (WithLp 2 (↥K × ↥Kᗮ) →L[ℂ] WithLp 2 (↥K × ↥Kᗮ)) :=
      { toFun := fun B ↦ blockOp 0 0 0 B
        map_add' := fun B₁ B₂ ↦ by rw [← blockOp_add]; simp
        map_smul' := fun c B ↦ by ext p; apply WithLp.ofLp_injective 2; ext <;> simp }
    refine f_lin.mkContinuous 1 (fun B ↦ ?_) |>.continuous
    rw [one_mul]
    refine opNorm_le_bound _ (norm_nonneg B) fun p ↦ ?_
    have hp2 : ‖p.snd‖ ≤ ‖p‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖]
    calc ‖blockOp (0 : ↥K →L[ℂ] ↥K) 0 0 B p‖ = ‖B p.snd‖ := by
          have hsq : ‖blockOp (0 : ↥K →L[ℂ] ↥K) 0 0 B p‖ ^ 2 = ‖B p.snd‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp
          nlinarith [norm_nonneg (blockOp (0 : ↥K →L[ℂ] ↥K) 0 0 B p), norm_nonneg (B p.snd)]
      _ ≤ ‖B‖ * ‖p.snd‖ := B.le_opNorm p.snd
      _ ≤ ‖B‖ * ‖p‖ := mul_le_mul_of_nonneg_left hp2 (norm_nonneg B)
  have hblk_lim : Tendsto
      (fun n ↦ blockOp A₀ 0 0 (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀ n))
      atTop (𝓝 (blockOp A₀ 0 0 0)) := by
    rw [show (fun n ↦ blockOp A₀ 0 0 (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀ n)) =
        fun n ↦ blockOp A₀ 0 0 0 +
          blockOp 0 0 0 (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀ n) by
      ext n p; apply WithLp.ofLp_injective 2; ext <;> simp]
    have h0 : Tendsto (fun n ↦ blockOp (0 : ↥K →L[ℂ] ↥K) 0 0
        (weightedResidualIter ((τ : ℝ) • rankOne ℂ e_K e_K) S₀ n)) atTop (𝓝 0) := by
      simpa only [blockOp_zero, Function.comp_def] using (hblk_cont.tendsto 0).comp hS_lim
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hconj_cont : Continuous (fun M : WithLp 2 (↥K × ↥Kᗮ) →L[ℂ] WithLp 2 (↥K × ↥Kᗮ) ↦
      (U.symm : WithLp 2 (↥K × ↥Kᗮ) →L[ℂ] E) ∘L M ∘L (U : E →L[ℂ] WithLp 2 (↥K × ↥Kᗮ))) := by
    fun_prop
  exact (hconj_cont.tendsto _).comp hblk_lim

/-- **Ambient compression limit in codimension `2` relative to `maxReducingOrthogonal`.** On any
complete complex Hilbert space `E`, if `T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`, `τ < 1`, and
`Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2`, then
`weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` equals
`(maxReducingOrthogonal T₀ e).starProjection ∘L T₀ ∘L
  (maxReducingOrthogonal T₀ e).starProjection`. -/
theorem weightedResidualLimit_eq_starProjection_comp_of_finrank_orthogonal_eq_two
    {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀) {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hdim : Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ =
      (maxReducingOrthogonal T₀ e).starProjection ∘L T₀ ∘L
        (maxReducingOrthogonal T₀ e).starProjection :=
  (eq_weightedResidualLimit_of_tendsto_norm
    (tendsto_weightedResidualIter_starProjection_comp_of_finrank_orthogonal_eq_two
      hT₀ he hτ₀ hτ₁ hdim)).symm

/-- **Block-diagonal limit `T₀|_K ⊕ 0` in codimension `2` relative to `maxReducingOrthogonal`.**
On any complete complex Hilbert space `E`, if `T₀` is strictly positive, `‖e‖ = 1`, `0 < τ`,
`τ < 1`, and `Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2`, then conjugating
`weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` by
`(maxReducingOrthogonal T₀ e).orthogonalDecomposition` yields `blockOp (T₀|_K) 0 0 0`. -/
theorem conj_maxReducingOrthogonal_weightedResidualLimit_of_finrank_orthogonal_eq_two
    {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀) {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hdim : Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2) :
    ((maxReducingOrthogonal T₀ e).orthogonalDecomposition :
        E →L[ℂ] WithLp 2 (↥(maxReducingOrthogonal T₀ e) × ↥(maxReducingOrthogonal T₀ e)ᗮ)) ∘L
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ∘L
        ((maxReducingOrthogonal T₀ e).orthogonalDecomposition.symm :
          WithLp 2 (↥(maxReducingOrthogonal T₀ e) × ↥(maxReducingOrthogonal T₀ e)ᗮ) →L[ℂ] E) =
      blockOp
        (T₀.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_maxReducingOrthogonal T₀ e).mem_invtSubmodule))
        0 0 0 := by
  rw [weightedResidualLimit_eq_starProjection_comp_of_finrank_orthogonal_eq_two
    hT₀ he hτ₀ hτ₁ hdim]
  exact conj_starProjection_comp_of_isReducing (isReducing_maxReducingOrthogonal T₀ e)

end CodimTwoMaxReducing

/-! ### Section 4: End-to-End Active-Dimension-`2` Classification and Concrete Witnesses -/

section EndToEndActiveDimTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

private lemma eq_symm_comp_of_conj_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (h : (U : H₁ →L[ℂ] H₂) ∘L A ∘L (U.symm : H₂ →L[ℂ] H₁) = B) :
    A = (U.symm : H₂ →L[ℂ] H₁) ∘L B ∘L (U : H₁ →L[ℂ] H₂) := by
  ext x
  have h1 : U (A (U.symm (U x))) = B (U x) := DFunLike.congr_fun h (U x)
  rw [U.symm_apply_apply] at h1
  change A x = U.symm (B (U x))
  rw [← h1, U.symm_apply_apply]

omit [FiniteDimensional ℂ H] in
private lemma weightedResidualLimit_eq_subtypeL_comp_of_tendsto_shift {E : Submodule ℂ H}
    [CompleteSpace E] {W R : H →L[ℂ] H} {S : ℕ → ↥E →L[ℂ] ↥E} {L : ↥E →L[ℂ] ↥E} (N : ℕ)
    (hlim : Tendsto S atTop (𝓝 L))
    (hshift : ∀ k : ℕ, weightedResidualIter W R (k + N) =
      E.subtypeL ∘L S k ∘L E.subtypeL.adjoint) :
    weightedResidualLimit W R = E.subtypeL ∘L L ∘L E.subtypeL.adjoint := by
  have hcont : Continuous (fun A : ↥E →L[ℂ] ↥E ↦ E.subtypeL ∘L A ∘L E.subtypeL.adjoint) :=
    ((compL ℂ H ↥E H E.subtypeL).comp ((compL ℂ H ↥E ↥E).flip E.subtypeL.adjoint)).continuous
  have hlim_shift : Tendsto (fun k ↦ weightedResidualIter W R (k + N)) atTop
      (𝓝 (E.subtypeL ∘L L ∘L E.subtypeL.adjoint)) := by
    rw [funext hshift]
    exact (hcont.tendsto _).comp hlim
  exact (eq_weightedResidualLimit_of_tendsto_norm
    ((tendsto_add_atTop_iff_nat N).mp hlim_shift)).symm

omit [FiniteDimensional ℂ H] in
private lemma subtypeL_comp_smul_rankOne_comp_adjoint {E : Submodule ℂ H} [CompleteSpace E]
    (c : ℝ) (f : ↥E) :
    E.subtypeL ∘L (c • rankOne ℂ f f) ∘L E.subtypeL.adjoint =
      c • rankOne ℂ (f : H) (f : H) := by
  ext x
  have hinner : ⟪f, E.orthogonalProjectionOnto x⟫_ℂ = ⟪(f : H), x⟫_ℂ := by
    have h := E.inner_orthogonalProjectionOnto_eq_of_mem_right f x
    rw [← inner_conj_symm, h, inner_conj_symm]
  simp only [comp_apply, smul_apply, rankOne_apply, Submodule.subtypeL_apply,
    Submodule.adjoint_subtypeL, Submodule.coe_smul_of_tower, SetLike.val_smul, hinner]

/-- **Stationary active-block limit for the original rank-one projection recursion.** On a
finite-dimensional complex Hilbert space `H`, if `‖u‖ = 1`, `0 ≤ R`, and `activeDefectVec u R = 0`,
then the iteration stabilizes at step `N = stabilizedSupportStep (rankOne ℂ u u) R` and
`weightedResidualLimit (rankOne ℂ u u) R = weightedResidualIter (rankOne ℂ u u) R N`. -/
theorem weightedResidualLimit_eq_iter_stabilizedSupportStep_of_activeDefectVec_eq_zero
    {u : H} {R : H →L[ℂ] H} (hu : ‖u‖ = 1) (hR : 0 ≤ R) (huE : activeDefectVec u R = 0) :
    weightedResidualLimit (rankOne ℂ u u) R =
      weightedResidualIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R) := by
  set W : H →L[ℂ] H := rankOne ℂ u u
  have hW : W ≤ 1 := rankOne_self_le_one hu.le
  set N := stabilizedSupportStep W R
  have hconst : ∀ n ≥ N, weightedResidualIter W R n = weightedResidualIter W R N := fun n hn ↦ by
    have hn_eq := eq_symm_comp_of_conj_eq _ (conj_stabilizedSupport_weightedResidualIter hW hR hn)
    have hN_eq :=
      eq_symm_comp_of_conj_eq _ (conj_stabilizedSupport_weightedResidualIter hW hR (le_refl N))
    rw [hn_eq, hN_eq, activeBlockIter_eq_of_activeDefectVec_eq_zero hu hR huE hn]
  have hlim : Tendsto (weightedResidualIter W R) atTop (𝓝 (weightedResidualIter W R N)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (hconst n hn).symm)
  exact (eq_weightedResidualLimit_of_tendsto_norm hlim).symm

private lemma weightedResidualIter_eq_subtypeL_comp_activeBlockIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    weightedResidualIter W R n =
      (stabilizedSupport W R).subtypeL ∘L activeBlockIter W R n ∘L
        (stabilizedSupport W R).subtypeL.adjoint := by
  ext x
  have hsplit : (stabilizedSupport W R).starProjection x +
      (stabilizedSupport W R)ᗮ.starProjection x = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  have hker : weightedResidualIter W R n ((stabilizedSupport W R)ᗮ.starProjection x) = 0 := by
    have hmem : (stabilizedSupport W R)ᗮ.starProjection x ∈
        LinearMap.ker (weightedResidualIter W R n).toLinearMap := by
      rw [ker_weightedResidualIter_eq_stabilizedSupport_orthogonal hW hR hn]
      exact Submodule.starProjection_apply_mem _ x
    exact LinearMap.mem_ker.mp hmem
  calc weightedResidualIter W R n x
      = weightedResidualIter W R n
          ((stabilizedSupport W R).starProjection x +
            (stabilizedSupport W R)ᗮ.starProjection x) := by rw [hsplit]
    _ = weightedResidualIter W R n ((stabilizedSupport W R).starProjection x) := by
        rw [map_add, hker, add_zero]
    _ = (activeBlockIter W R n ((stabilizedSupport W R).orthogonalProjectionOnto x) : H) :=
        (coe_activeBlockIter_apply hW hR hn _).symm
    _ = ((stabilizedSupport W R).subtypeL ∘L activeBlockIter W R n ∘L
          (stabilizedSupport W R).subtypeL.adjoint) x := by
        simp only [comp_apply, Submodule.subtypeL_apply, Submodule.adjoint_subtypeL]

private lemma weightedResidualIter_rankOne_add_stabilizedSupportStep
    {u : H} {R : H →L[ℂ] H} (hu : ‖u‖ = 1) (hR : 0 ≤ R) (k : ℕ) :
    weightedResidualIter (rankOne ℂ u u) R (k + stabilizedSupportStep (rankOne ℂ u u) R) =
      (stabilizedSupport (rankOne ℂ u u) R).subtypeL ∘L
        weightedResidualIter (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))
          (activeBlockIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R)) k ∘L
        (stabilizedSupport (rankOne ℂ u u) R).subtypeL.adjoint := by
  have hW : rankOne ℂ u u ≤ 1 := rankOne_self_le_one hu.le
  have hn : stabilizedSupportStep (rankOne ℂ u u) R ≤
      k + stabilizedSupportStep (rankOne ℂ u u) R := Nat.le_add_left _ k
  have h1 := weightedResidualIter_eq_subtypeL_comp_activeBlockIter hW hR hn
  have h2 := activeBlockIter_rankOne_eq_weightedResidualIter hu hR hn
  have h3 : k + stabilizedSupportStep (rankOne ℂ u u) R -
      stabilizedSupportStep (rankOne ℂ u u) R = k := Nat.add_sub_cancel k _
  have h23 := h2.trans
    (congrArg (weightedResidualIter (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))
      (activeBlockIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R))) h3)
  exact h1.trans (congrArg (fun A ↦ (stabilizedSupport (rankOne ℂ u u) R).subtypeL ∘L A ∘L
    (stabilizedSupport (rankOne ℂ u u) R).subtypeL.adjoint) h23)

private lemma weightedResidualLimit_rankOne_eq_subtypeL_comp_activeBlock
    {u : H} {R : H →L[ℂ] H} (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    weightedResidualLimit (rankOne ℂ u u) R =
      (stabilizedSupport (rankOne ℂ u u) R).subtypeL ∘L
        weightedResidualLimit (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))
          (activeBlockIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R)) ∘L
        (stabilizedSupport (rankOne ℂ u u) R).subtypeL.adjoint := by
  have hW : rankOne ℂ u u ≤ 1 := rankOne_self_le_one hu.le
  have hT_N : 0 ≤ activeBlockIter (rankOne ℂ u u) R
      (stabilizedSupportStep (rankOne ℂ u u) R) :=
    activeBlockIter_nonneg hW hR _
  have huE_le : ‖activeDefectVec u R‖ ≤ 1 := (norm_activeDefectVec_le u R).trans hu.le
  exact weightedResidualLimit_eq_subtypeL_comp_of_tendsto_shift
    (E := stabilizedSupport (rankOne ℂ u u) R)
    (stabilizedSupportStep (rankOne ℂ u u) R)
    (tendsto_weightedResidualIter_norm
      (rankOne_self_nonneg (activeDefectVec u R)) (rankOne_self_le_one huE_le) hT_N)
    (weightedResidualIter_rankOne_add_stabilizedSupportStep hu hR)

/-- **End-to-end active-dimension-`2` classification for the original finite-dimensional rank-one
projection recursion.** On a finite-dimensional complex Hilbert space `H`, if `‖u‖ = 1`, `0 ≤ R`,
the stabilized support `E = stabilizedSupport (rankOne ℂ u u) R` has complex dimension `2`, and
`u_E = activeDefectVec u R ≠ 0`, then with `N = stabilizedSupportStep (rankOne ℂ u u) R`,
`T_N = activeBlockIter (rankOne ℂ u u) R N`, `e = (‖u_E‖⁻¹ : ℝ) • u_E`, and any unit vector
`f ∈ (ℂ ∙ e)ᗮ` in `↥E`: `⟪e, T_N f⟫_ℂ = 0` holds iff `(ℂ ∙ e)ᗮ` reduces `T_N`, in which case
`weightedResidualLimit (rankOne ℂ u u) R =`
`(RCLike.re ⟪f, T_N f⟫_ℂ : ℝ) • rankOne ℂ (f : H) (f : H)`;
otherwise `weightedResidualLimit (rankOne ℂ u u) R = 0`. -/
theorem weightedResidualLimit_dichotomy_of_finrank_stabilizedSupport_eq_two
    {u : H} {R : H →L[ℂ] H} (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    (hdim : Module.finrank ℂ ↥(stabilizedSupport (rankOne ℂ u u) R) = 2)
    (huE : activeDefectVec u R ≠ 0)
    {f : ↥(stabilizedSupport (rankOne ℂ u u) R)}
    (hf_orth : f ∈ (ℂ ∙ ((‖activeDefectVec u R‖⁻¹ : ℝ) • activeDefectVec u R))ᗮ)
    (hf : ‖f‖ = 1) :
    let E := stabilizedSupport (rankOne ℂ u u) R
    let N := stabilizedSupportStep (rankOne ℂ u u) R
    let T_N : ↥E →L[ℂ] ↥E := activeBlockIter (rankOne ℂ u u) R N
    let u_E : ↥E := activeDefectVec u R
    let e : ↥E := (‖u_E‖⁻¹ : ℝ) • u_E
    (⟪e, T_N f⟫_ℂ = 0 ↔ (ℂ ∙ e)ᗮ.IsReducing (T_N : Module.End ℂ ↥E)) ∧
      (⟪e, T_N f⟫_ℂ = 0 →
        weightedResidualLimit (rankOne ℂ u u) R =
          (RCLike.re ⟪f, T_N f⟫_ℂ : ℝ) • rankOne ℂ (f : H) (f : H)) ∧
      (⟪e, T_N f⟫_ℂ ≠ 0 → weightedResidualLimit (rankOne ℂ u u) R = 0) := by
  dsimp only
  have hT_N : IsStrictlyPositive
      (activeBlockIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R)) :=
    isStrictlyPositive_activeBlockIter_rankOne hu hR (le_refl _)
  obtain ⟨_, huE_lt⟩ := norm_activeDefectVec_mem_Ioo hu hR huE
  obtain ⟨hiff, hred, hcoup⟩ :=
    weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two
      hdim hT_N huE huE_lt hf_orth hf
  have hlim_eq := weightedResidualLimit_rankOne_eq_subtypeL_comp_activeBlock hu hR
  refine ⟨hiff, fun hb₀ ↦ ?_, fun hb₀ ↦ ?_⟩
  · exact hlim_eq.trans ((congrArg (fun A ↦ (stabilizedSupport (rankOne ℂ u u) R).subtypeL ∘L A ∘L
        (stabilizedSupport (rankOne ℂ u u) R).subtypeL.adjoint) (hred hb₀).1).trans
      (subtypeL_comp_smul_rankOne_comp_adjoint _ f))
  · exact hlim_eq.trans ((congrArg (fun A ↦ (stabilizedSupport (rankOne ℂ u u) R).subtypeL ∘L A ∘L
        (stabilizedSupport (rankOne ℂ u u) R).subtypeL.adjoint) (hcoup hb₀)).trans
      (by rw [zero_comp, comp_zero]))

end EndToEndActiveDimTwo

section ActiveDimTwoWitness

private lemma re_inner_realSymTwo (a b d : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    RCLike.re ⟪x, realSymTwo a b d x⟫_ℂ =
      a * ((x 0).re ^ 2 + (x 0).im ^ 2) +
        2 * b * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
        d * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, realSymTwo_apply_zero, realSymTwo_apply_one,
    RCLike.re_to_complex]
  simp only [RCLike.inner_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.re_to_complex]
  simp only [RCLike.inner_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` realizing both branches of
`weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two`: a nonzero strict
contraction `u_E`, its unit normalization `e = (‖u_E‖⁻¹ : ℝ) • u_E`, a unit vector
`f ∈ (ℂ ∙ e)ᗮ`, a strictly positive reducing operator `T_red` with `⟪e, T_red f⟫_ℂ = 0` and
nonzero limit, and a strictly positive coupled operator `T_coup` with `⟪e, T_coup f⟫_ℂ ≠ 0` and
limit `0`. -/
theorem exists_activeDimTwo_dichotomy_witnesses_finTwo :
    ∃ (u_E f : EuclideanSpace ℂ (Fin 2))
      (T_red T_coup : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      let e : EuclideanSpace ℂ (Fin 2) := (‖u_E‖⁻¹ : ℝ) • u_E
      u_E ≠ 0 ∧ ‖u_E‖ < 1 ∧ f ∈ (ℂ ∙ e)ᗮ ∧ ‖f‖ = 1 ∧
        IsStrictlyPositive T_red ∧ ⟪e, T_red f⟫_ℂ = 0 ∧
        (ℂ ∙ e)ᗮ.IsReducing (T_red : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) ∧
        weightedResidualLimit (rankOne ℂ u_E u_E) T_red ≠ 0 ∧
        IsStrictlyPositive T_coup ∧ ⟪e, T_coup f⟫_ℂ ≠ 0 ∧
        ¬ (ℂ ∙ e)ᗮ.IsReducing (T_coup : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) ∧
        weightedResidualLimit (rankOne ℂ u_E u_E) T_coup = 0 := by
  let u_E : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℝ) • e₀Two
  let f : EuclideanSpace ℂ (Fin 2) := e₁Two
  let T_red : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := realSymTwo 2 0 1
  let T_coup : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := realSymTwo 2 1 2
  have he₀_norm : ‖e₀Two‖ = 1 := by simp [e₀Two]
  have hf_norm : ‖f‖ = 1 := by simp [f, e₁Two]
  have huE_norm : ‖u_E‖ = 1 / 2 := by
    simp [u_E, norm_smul, he₀_norm]
  have huE_ne : u_E ≠ 0 := by
    intro h0; rw [h0, norm_zero] at huE_norm; norm_num at huE_norm
  have huE_lt : ‖u_E‖ < 1 := by linarith
  have he_eq : (‖u_E‖⁻¹ : ℝ) • u_E = e₀Two := by
    rw [huE_norm]; dsimp only [u_E]; rw [smul_smul]; norm_num
  have hf_orth : f ∈ (ℂ ∙ ((‖u_E‖⁻¹ : ℝ) • u_E))ᗮ := by
    rw [he_eq, Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, inner_e₀Two_left]
    simp [f, e₁Two, EuclideanSpace.single]
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  have hT_red_sp : IsStrictlyPositive T_red :=
    isStrictlyPositive_iff_exists_coercive.mpr
      ⟨isSelfAdjoint_realSymTwo 2 0 1, 1, one_pos, fun x ↦ by
        rw [re_inner_realSymTwo, norm_sq_finTwo]
        nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]⟩
  have hT_coup_sp : IsStrictlyPositive T_coup :=
    isStrictlyPositive_iff_exists_coercive.mpr
      ⟨isSelfAdjoint_realSymTwo 2 1 2, 1, one_pos, fun x ↦ by
        rw [re_inner_realSymTwo, norm_sq_finTwo]
        nlinarith [sq_nonneg ((x 0).re + (x 1).re), sq_nonneg ((x 0).im + (x 1).im)]⟩
  have hinner_red : ⟪(‖u_E‖⁻¹ : ℝ) • u_E, T_red f⟫_ℂ = 0 := by
    rw [he_eq, inner_e₀Two_left, realSymTwo_apply_zero]
    simp [f, e₁Two, EuclideanSpace.single]
  have hinner_coup : ⟪(‖u_E‖⁻¹ : ℝ) • u_E, T_coup f⟫_ℂ ≠ 0 := by
    rw [he_eq, inner_e₀Two_left, realSymTwo_apply_zero]
    simp [f, e₁Two, EuclideanSpace.single]
  have hred_dich :=
    weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two
      hdim hT_red_sp huE_ne huE_lt hf_orth hf_norm
  have hcoup_dich :=
    weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two
      hdim hT_coup_sp huE_ne huE_lt hf_orth hf_norm
  have hT_red_lim_ne : weightedResidualLimit (rankOne ℂ u_E u_E) T_red ≠ 0 := by
    rw [(hred_dich.2.1 hinner_red).1]
    intro h0
    have hval := DFunLike.congr_fun h0 f
    have hff : ⟪f, T_red f⟫_ℂ = 1 := by
      rw [inner_e₁Two_left, realSymTwo_apply_one]
      simp [f, e₁Two, EuclideanSpace.single]
    simp only [rankOne_apply, hff, RCLike.one_re, one_smul,
      inner_self_eq_norm_sq_to_K, hf_norm, zero_apply] at hval
    norm_num at hval
    rw [hval, norm_zero] at hf_norm
    norm_num at hf_norm
  exact ⟨u_E, f, T_red, T_coup, huE_ne, huE_lt, hf_orth, hf_norm, hT_red_sp, hinner_red,
    hred_dich.1.mp hinner_red, hT_red_lim_ne, hT_coup_sp, hinner_coup,
    fun hR ↦ hinner_coup (hcoup_dich.1.mpr hR), hcoup_dich.2.2 hinner_coup⟩

end ActiveDimTwoWitness

end Papers.arxiv_2603_15291
