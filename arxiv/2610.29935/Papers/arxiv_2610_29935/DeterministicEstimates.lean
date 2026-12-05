module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormDefs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Deterministic Weight, Convolution, and Multilinear Kernel Estimates

This module establishes the analytical $\ell^2$ kernel engines underlying Section 4.1 of
`arXiv:2610.29935`:

* Submultiplicativity of the Sobolev weights `weight_add_le`, `weight_add3_le`, `weight_add4_le`
  and $\ell^1(\mathbb{Z})$ summability (`summable_weight_neg_two`, `summable_abs_rpow_neg`).
* Discrete Young convolution inequality `young_conv_l1_l2`, quadrilinear kernel bounds
  `tsum_quad_kernel_1` and `tsum_quad_kernel_2` (eq. (4.13)), and Hilbert–Schmidt row $\ell^2$-norms
  `hsRowNorm`.
* General $\ell^2$-boundedness engines `cauchy_schwarz_tsum_sq`, `bilinear_weight_kernel_l2`,
  `trilinear_decoupled_kernel_l2`, and `quadrilinear_kernel_l2`, plus the weighted sequence norm
  `l2sNorm` and coefficient-based constructor `mkRealHSpaceZeroOfCoeff`.

## Main declarations

* `Papers.arxiv_2610_29935.weight_add_le`, `Papers.arxiv_2610_29935.weight_add3_le`,
  `Papers.arxiv_2610_29935.weight_add4_le`, `Papers.arxiv_2610_29935.summable_weight_neg_two`,
  `Papers.arxiv_2610_29935.summable_abs_rpow_neg`.
* `Papers.arxiv_2610_29935.young_conv_l1_l2`,
  `Papers.arxiv_2610_29935.tsum_quad_kernel_1`, `Papers.arxiv_2610_29935.tsum_quad_kernel_2`,
  `Papers.arxiv_2610_29935.hsRowNorm`,
  `Papers.arxiv_2610_29935.summable_and_tsum_sq_weight_mul_hsRowNorm`.
* `Papers.arxiv_2610_29935.cauchy_schwarz_tsum_sq`,
  `Papers.arxiv_2610_29935.bilinear_weight_kernel_l2`,
  `Papers.arxiv_2610_29935.trilinear_decoupled_kernel_l2`,
  `Papers.arxiv_2610_29935.quadrilinear_kernel_l2`,
  `Papers.arxiv_2610_29935.l2sNorm`, `Papers.arxiv_2610_29935.mkRealHSpaceZeroOfCoeff`.

## Source correspondence

* Section 4.1 (eqs. (4.2), (4.13)) of `SKdVNF_arXiv.tex`
  (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Real Set

namespace Papers.arxiv_2610_29935

/-! ### Weight, Summability, Young Convolution, and Quadrilinear Kernel Helpers -/

private theorem weight_add_le_mul {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂) ≤
      TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ := by
  simpa only [abs_of_nonneg hs] using TauCeti.CircleSobolev.weight_add_le s n₁ n₂

/-- Submultiplicativity of the Sobolev weight for $s \ge 0$ (eq. (4.2)). -/
theorem weight_add_le {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂) ≤
      (2 : ℝ) ^ s * TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
  have hmul := weight_add_le_mul hs n₁ n₂
  have hw := mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n₁)
    (TauCeti.CircleSobolev.weight_nonneg s n₂)
  calc TauCeti.CircleSobolev.weight s (n₁ + n₂)
      ≤ 1 * (TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂) := by
        simpa only [one_mul] using hmul
    _ ≤ (2 : ℝ) ^ s * (TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂) :=
        mul_le_mul_of_nonneg_right h1 hw
    _ = (2 : ℝ) ^ s * TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ := by
        ring

/-- Three-term submultiplicativity of the Sobolev weight for $s \ge 0$. -/
theorem weight_add3_le {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ n₃ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃) ≤
      TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ *
        TauCeti.CircleSobolev.weight s n₃ := by
  calc TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃)
      ≤ TauCeti.CircleSobolev.weight s (n₁ + n₂) * TauCeti.CircleSobolev.weight s n₃ :=
        weight_add_le_mul hs (n₁ + n₂) n₃
    _ ≤ (TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂) *
          TauCeti.CircleSobolev.weight s n₃ :=
        mul_le_mul_of_nonneg_right (weight_add_le_mul hs n₁ n₂)
          (TauCeti.CircleSobolev.weight_nonneg s n₃)

/-- Four-term submultiplicativity of the Sobolev weight for $s \ge 0$. -/
theorem weight_add4_le {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ n₃ n₄ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃ + n₄) ≤
      TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ *
        TauCeti.CircleSobolev.weight s n₃ * TauCeti.CircleSobolev.weight s n₄ := by
  calc TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃ + n₄)
      ≤ TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃) * TauCeti.CircleSobolev.weight s n₄ :=
        weight_add_le_mul hs (n₁ + n₂ + n₃) n₄
    _ ≤ (TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ *
          TauCeti.CircleSobolev.weight s n₃) * TauCeti.CircleSobolev.weight s n₄ :=
        mul_le_mul_of_nonneg_right (weight_add3_le hs n₁ n₂ n₃)
          (TauCeti.CircleSobolev.weight_nonneg s n₄)

private theorem one_le_abs_int_cast {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  exact_mod_cast h1

private theorem abs_rpow_neg_le_weight {p : ℝ} (hp : 0 ≤ p) {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)| ^ (-p) ≤ (2 : ℝ) ^ p * TauCeti.CircleSobolev.weight (-p) n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_int_cast hn
  have hpos : 0 < |(n : ℝ)| := by linarith
  have hle : 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by linarith
  rw [TauCeti.CircleSobolev.weight_def, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  rw [inv_le_iff_one_le_mul₀ hpos, mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity)]
  linarith

private theorem inv_abs_le_two_mul_weight_neg_one {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) n := by
  have h := abs_rpow_neg_le_weight zero_le_one hn
  simpa only [Real.rpow_neg_one, Real.rpow_one] using h

/-- Summability of the Sobolev weight $\langle n \rangle^{-2}$ over $\mathbb{Z}$. -/
theorem summable_weight_neg_two :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (-2) n) :=
  TauCeti.CircleSobolev.summable_weight (by norm_num)

/-- Summability of $|n|^{-p}$ over $\mathbb{Z}^*$ for $p > 1$. -/
theorem summable_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-p)) := by
  have hw : Summable (fun n : ℤ ↦ (2 : ℝ) ^ p * TauCeti.CircleSobolev.weight (-p) n) :=
    (TauCeti.CircleSobolev.summable_weight (by linarith)).mul_left _
  refine hw.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs with hn
    · exact mul_nonneg (by positivity) (TauCeti.CircleSobolev.weight_nonneg _ _)
    · exact abs_rpow_neg_le_weight (by linarith) hn

/-- Discrete Young convolution inequality $\ell^1(\mathbb{Z}) * \ell^2(\mathbb{Z}) \to
\ell^2(\mathbb{Z})$ for nonnegative sequences. -/
theorem young_conv_l1_l2 {u v : ℤ → ℝ} (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n)
    (hu : Summable u) (hv : Summable (fun n ↦ v n ^ 2)) :
    Summable (fun n ↦ (∑' k : ℤ, u k * v (n - k)) ^ 2) ∧
      (∑' n : ℤ, (∑' k : ℤ, u k * v (n - k)) ^ 2) ≤
        (∑' k : ℤ, u k) ^ 2 * (∑' m : ℤ, v m ^ 2) := by
  have hprod0 : Summable (fun p : ℤ × ℤ ↦ u p.1 * v p.2 ^ 2) :=
    hu.mul_of_nonneg hv hu_nn (fun n ↦ sq_nonneg _)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun q ↦ (q.1 + q.2, q.1)
      left_inv := fun ⟨n, k⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨k, m⟩ ↦ Prod.ext rfl (by ring) }
  have hprod : Summable (fun p : ℤ × ℤ ↦ u p.2 * v (p.1 - p.2) ^ 2) :=
    e.summable_iff.2 hprod0
  have hprod_split := (summable_prod_of_nonneg (f := fun p : ℤ × ℤ ↦ u p.2 * v (p.1 - p.2) ^ 2)
    (fun p ↦ mul_nonneg (hu_nn _) (sq_nonneg _))).1 hprod
  have hpoint : ∀ n : ℤ,
      (∑' k : ℤ, u k * v (n - k)) ^ 2 ≤
        (∑' k : ℤ, u k) * (∑' k : ℤ, u k * v (n - k) ^ 2) := by
    intro n
    have hf : Summable (fun k : ℤ ↦ (Real.sqrt (u k)) ^ (2 : ℝ)) :=
      hu.congr fun k ↦ by rw [Real.rpow_two, Real.sq_sqrt (hu_nn k)]
    have hg : Summable (fun k : ℤ ↦ (Real.sqrt (u k) * v (n - k)) ^ (2 : ℝ)) :=
      (hprod_split.1 n).congr fun k ↦ by
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hu_nn k)]
    have hcs := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (fun k ↦ Real.sqrt_nonneg _) (fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (hv_nn _)) hf hg).2
    have hcongr1 : (∑' k : ℤ, Real.sqrt (u k) * (Real.sqrt (u k) * v (n - k))) =
        ∑' k : ℤ, u k * v (n - k) := tsum_congr fun k ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hu_nn k)]
    have hcongr2 : (∑' k : ℤ, (Real.sqrt (u k)) ^ (2 : ℝ)) = ∑' k : ℤ, u k :=
      tsum_congr fun k ↦ by rw [Real.rpow_two, Real.sq_sqrt (hu_nn k)]
    have hcongr3 : (∑' k : ℤ, (Real.sqrt (u k) * v (n - k)) ^ (2 : ℝ)) =
        ∑' k : ℤ, u k * v (n - k) ^ 2 := tsum_congr fun k ↦ by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hu_nn k)]
    rw [hcongr1, hcongr2, hcongr3] at hcs
    have hnnL : 0 ≤ ∑' k : ℤ, u k * v (n - k) :=
      tsum_nonneg fun k ↦ mul_nonneg (hu_nn k) (hv_nn _)
    have hnnA : 0 ≤ ∑' k : ℤ, u k := tsum_nonneg hu_nn
    have hnnB : 0 ≤ ∑' k : ℤ, u k * v (n - k) ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (hu_nn k) (sq_nonneg _)
    calc (∑' k : ℤ, u k * v (n - k)) ^ 2
        ≤ ((∑' k : ℤ, u k) ^ (1 / 2 : ℝ) * (∑' k : ℤ, u k * v (n - k) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnnL hcs 2
      _ = (∑' k : ℤ, u k) * (∑' k : ℤ, u k * v (n - k) ^ 2) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
            ← Real.rpow_mul hnnA, ← Real.rpow_mul hnnB]
          norm_num
  have hdom : Summable (fun n : ℤ ↦ (∑' k : ℤ, u k) * (∑' k : ℤ, u k * v (n - k) ^ 2)) :=
    hprod_split.2.mul_left _
  have hsum_lhs : Summable (fun n : ℤ ↦ (∑' k : ℤ, u k * v (n - k)) ^ 2) :=
    hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpoint
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' n : ℤ, (∑' k : ℤ, u k * v (n - k)) ^ 2
      ≤ ∑' n : ℤ, (∑' k : ℤ, u k) * (∑' k : ℤ, u k * v (n - k) ^ 2) :=
        hsum_lhs.tsum_le_tsum hpoint hdom
    _ = (∑' k : ℤ, u k) * ∑' n : ℤ, ∑' k : ℤ, u k * v (n - k) ^ 2 := tsum_mul_left
    _ = (∑' k : ℤ, u k) * ∑' p : ℤ × ℤ, u p.2 * v (p.1 - p.2) ^ 2 := by
        rw [← hprod.tsum_prod' hprod_split.1]
    _ = (∑' k : ℤ, u k) * ∑' q : ℤ × ℤ, u q.1 * v q.2 ^ 2 := by
        congr 1
        exact e.tsum_eq (fun q ↦ u q.1 * v q.2 ^ 2)
    _ = (∑' k : ℤ, u k) * ((∑' k : ℤ, u k) * (∑' m : ℤ, v m ^ 2)) := by
        rw [hprod0.tsum_prod' (fun b : ℤ ↦ hv.mul_left (u b))]
        simp only [tsum_mul_left, tsum_mul_right]
    _ = (∑' k : ℤ, u k) ^ 2 * (∑' m : ℤ, v m ^ 2) := by ring

private theorem weight_neg_two_eq (n : ℤ) :
    TauCeti.CircleSobolev.weight (-2) n = (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
  rw [TauCeti.CircleSobolev.weight_def, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

private theorem summable_weight_neg_two_triple :
    Summable (fun q : ℤ × ℤ × ℤ ↦
      TauCeti.CircleSobolev.weight (-2) q.1 *
        TauCeti.CircleSobolev.weight (-2) q.2.1 *
        TauCeti.CircleSobolev.weight (-2) q.2.2) := by
  have h2 := summable_weight_neg_two
  have hnn : ∀ n : ℤ, 0 ≤ TauCeti.CircleSobolev.weight (-2) n :=
    fun n ↦ TauCeti.CircleSobolev.weight_nonneg (-2) n
  have hpair : Summable (fun p : ℤ × ℤ ↦
      TauCeti.CircleSobolev.weight (-2) p.1 * TauCeti.CircleSobolev.weight (-2) p.2) :=
    h2.mul_of_nonneg h2 hnn hnn
  have htriple : Summable (fun q : ℤ × ℤ × ℤ ↦
      TauCeti.CircleSobolev.weight (-2) q.1 *
        (TauCeti.CircleSobolev.weight (-2) q.2.1 * TauCeti.CircleSobolev.weight (-2) q.2.2)) :=
    h2.mul_of_nonneg hpair hnn (fun p ↦ mul_nonneg (hnn p.1) (hnn p.2))
  exact htriple.congr fun q ↦ by ring

private theorem tsum_weight_neg_two_triple :
    (∑' q : ℤ × ℤ × ℤ,
      TauCeti.CircleSobolev.weight (-2) q.1 *
        TauCeti.CircleSobolev.weight (-2) q.2.1 *
        TauCeti.CircleSobolev.weight (-2) q.2.2) =
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) ^ 3 := by
  have h2 := summable_weight_neg_two
  have hnn : ∀ n : ℤ, 0 ≤ TauCeti.CircleSobolev.weight (-2) n :=
    fun n ↦ TauCeti.CircleSobolev.weight_nonneg (-2) n
  have hpair : Summable (fun p : ℤ × ℤ ↦
      TauCeti.CircleSobolev.weight (-2) p.1 * TauCeti.CircleSobolev.weight (-2) p.2) :=
    h2.mul_of_nonneg h2 hnn hnn
  have htr := summable_weight_neg_two_triple
  calc ∑' q : ℤ × ℤ × ℤ,
        TauCeti.CircleSobolev.weight (-2) q.1 *
          TauCeti.CircleSobolev.weight (-2) q.2.1 *
          TauCeti.CircleSobolev.weight (-2) q.2.2
      = ∑' a : ℤ, ∑' p : ℤ × ℤ,
          TauCeti.CircleSobolev.weight (-2) a *
            (TauCeti.CircleSobolev.weight (-2) p.1 * TauCeti.CircleSobolev.weight (-2) p.2) := by
        rw [htr.tsum_prod' (fun a ↦ (hpair.mul_left _).congr fun p ↦ (mul_assoc _ _ _).symm)]
        refine tsum_congr fun a ↦ tsum_congr fun p ↦ by ring
    _ = (∑' a : ℤ, TauCeti.CircleSobolev.weight (-2) a) *
          (∑' p : ℤ × ℤ, TauCeti.CircleSobolev.weight (-2) p.1 *
            TauCeti.CircleSobolev.weight (-2) p.2) := by
        simp only [tsum_mul_left, tsum_mul_right]
    _ = (∑' a : ℤ, TauCeti.CircleSobolev.weight (-2) a) *
          ((∑' b : ℤ, TauCeti.CircleSobolev.weight (-2) b) *
            (∑' c : ℤ, TauCeti.CircleSobolev.weight (-2) c)) := by
        rw [hpair.tsum_prod' (fun b ↦ h2.mul_left (TauCeti.CircleSobolev.weight (-2) b))]
        simp only [tsum_mul_left, tsum_mul_right]
    _ = (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) ^ 3 := by ring

/-- First quadrilinear kernel bound in eq. (4.13) (`B12`). -/
theorem tsum_quad_kernel_1 :
    Summable (fun p : ℤ × ℤ × ℤ ↦
        (1 + |(p.2.2 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 *
          (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2) ∧
      (∑' p : ℤ × ℤ × ℤ,
        (1 + |(p.2.2 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 *
          (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2) ≤
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) ^ 3 := by
  let e : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun p ↦ (p.2.2, p.1 + p.2.1, p.2.1 + p.2.2)
      invFun := fun q ↦ (q.2.1 - q.2.2 + q.1, q.2.2 - q.1, q.1)
      left_inv := fun ⟨m, n₃, n₄⟩ ↦ Prod.ext (by ring) (Prod.ext (by ring) rfl)
      right_inv := fun ⟨a, b, c⟩ ↦ Prod.ext rfl (Prod.ext (by ring) (by ring)) }
  have hcongr : (fun p : ℤ × ℤ × ℤ ↦
      (1 + |(p.2.2 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2) =
      fun p : ℤ × ℤ × ℤ ↦ TauCeti.CircleSobolev.weight (-2) (e p).1 *
        TauCeti.CircleSobolev.weight (-2) (e p).2.1 *
        TauCeti.CircleSobolev.weight (-2) (e p).2.2 := by
    funext ⟨m, n₃, n₄⟩
    simp only [e, Equiv.coe_fn_mk, weight_neg_two_eq, Int.cast_add]
  rw [hcongr]
  refine ⟨e.summable_iff.2 summable_weight_neg_two_triple, ?_⟩
  rw [e.tsum_eq (fun q : ℤ × ℤ × ℤ ↦
    TauCeti.CircleSobolev.weight (-2) q.1 * TauCeti.CircleSobolev.weight (-2) q.2.1 *
      TauCeti.CircleSobolev.weight (-2) q.2.2),
    tsum_weight_neg_two_triple]

/-- Second quadrilinear kernel bound in eq. (4.13) (`B12`). -/
theorem tsum_quad_kernel_2 :
    Summable (fun p : ℤ × ℤ × ℤ ↦
        (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 *
          (1 + |(p.1 + p.2.2 : ℝ)|)⁻¹ ^ 2) ∧
      (∑' p : ℤ × ℤ × ℤ,
        (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 *
          (1 + |(p.1 + p.2.2 : ℝ)|)⁻¹ ^ 2) ≤
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) ^ 3 := by
  let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p ↦ (p.1 + p.2.1, p.2.1 + p.2.2, p.1 + p.2.2)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have ha : a = a' := by omega
    have hb : b = b' := by omega
    have hc : c = c' := by omega
    exact Prod.ext ha (Prod.ext hb hc)
  have hcongr : (fun p : ℤ × ℤ × ℤ ↦
      (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.1 + p.2.2 : ℝ)|)⁻¹ ^ 2) =
      (fun q : ℤ × ℤ × ℤ ↦ TauCeti.CircleSobolev.weight (-2) q.1 *
        TauCeti.CircleSobolev.weight (-2) q.2.1 *
        TauCeti.CircleSobolev.weight (-2) q.2.2) ∘ φ := by
    funext ⟨m, n₃, n₄⟩
    simp only [Function.comp_apply, φ, weight_neg_two_eq, Int.cast_add]
  rw [hcongr]
  refine ⟨summable_weight_neg_two_triple.comp_injective hφ, ?_⟩
  rw [← tsum_weight_neg_two_triple]
  exact tsum_comp_le_tsum_of_inj summable_weight_neg_two_triple
    (fun q ↦ mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (TauCeti.CircleSobolev.weight_nonneg _ _)) (TauCeti.CircleSobolev.weight_nonneg _ _))
    hφ

/-- Row $\ell^2$-norm $\|\Phi_{n \cdot}\|_{\ell^2}$ of a Hilbert–Schmidt noise operator $\Phi$
in the real trigonometric basis `realFourierBasis`. -/
@[expose] def hsRowNorm {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) : ℝ :=
  Real.sqrt (∑' k : ℤ, ‖(Φ (realFourierBasis k)).coeff n‖ ^ 2)

theorem hsRowNorm_nonneg {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    0 ≤ hsRowNorm Φ n := Real.sqrt_nonneg _

theorem norm_phiPhiStar_le_hsRowNorm {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ : Φ.IsHilbertSchmidt) (n₁ n₂ : ℤ) :
    ‖phiPhiStar Φ n₁ n₂‖ ≤ hsRowNorm Φ n₁ * hsRowNorm Φ n₂ :=
  norm_phiPhiStar_le Φ hΦ n₁ n₂

/-- Weighted $\ell^2_s$-summability and exact Hilbert–Schmidt norm identity for `hsRowNorm`. -/
theorem summable_and_tsum_sq_weight_mul_hsRowNorm {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    Summable (fun n : ℤ ↦ (TauCeti.CircleSobolev.weight s n * hsRowNorm Φ n) ^ 2) ∧
      (∑' n : ℤ, (TauCeti.CircleSobolev.weight s n * hsRowNorm Φ n) ^ 2) =
        Φ.hilbertSchmidtNorm ^ 2 := by
  let F : ℤ × ℤ → ℝ := fun p ↦
    TauCeti.CircleSobolev.weight (2 * s) p.2 * ‖(Φ (realFourierBasis p.1)).coeff p.2‖ ^ 2
  have hF_nn : 0 ≤ F := fun p ↦
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
  have hF_sum : Summable F := by
    rw [summable_prod_of_nonneg hF_nn]
    refine ⟨fun k ↦ (RealHSpace.hasSum_norm_sq (Φ (realFourierBasis k))).summable, ?_⟩
    exact ((isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ).congr
      fun k ↦ RealHSpace.norm_sq_eq_tsum (Φ (realFourierBasis k))
  have hswap : Summable (fun p : ℤ × ℤ ↦ F (p.2, p.1)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.2 hF_sum
  have hsplit := (summable_prod_of_nonneg (f := fun p : ℤ × ℤ ↦ F (p.2, p.1))
    (fun p ↦ hF_nn (p.2, p.1))).1 hswap
  have hrow_eq : ∀ n : ℤ,
      (TauCeti.CircleSobolev.weight s n * hsRowNorm Φ n) ^ 2 = ∑' k : ℤ, F (k, n) := by
    intro n
    rw [hsRowNorm, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
      sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add, ← two_mul,
      ← tsum_mul_left]
  refine ⟨hsplit.2.congr fun n ↦ (hrow_eq n).symm, ?_⟩
  calc ∑' n : ℤ, (TauCeti.CircleSobolev.weight s n * hsRowNorm Φ n) ^ 2
      = ∑' n : ℤ, ∑' k : ℤ, F (k, n) := tsum_congr hrow_eq
    _ = ∑' p : ℤ × ℤ, F (p.2, p.1) := (hswap.tsum_prod' hsplit.1).symm
    _ = ∑' p : ℤ × ℤ, F p := (Equiv.prodComm ℤ ℤ).tsum_eq F
    _ = ∑' k : ℤ, ∑' n : ℤ, F (k, n) :=
        hF_sum.tsum_prod' (fun k ↦ (RealHSpace.hasSum_norm_sq (Φ (realFourierBasis k))).summable)
    _ = Φ.hilbertSchmidtNorm ^ 2 := (sq_hilbertSchmidtNorm_eq_tsum_realBasis Φ).symm

/-! ### Core Bilinear, Trilinear, and Quadrilinear $\ell^2$ Kernel Engines -/

theorem cauchy_schwarz_tsum_sq {ι : Type*} {a b : ι → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i ↦ a i ^ 2)) (hb : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  have ha' : Summable (fun i ↦ a i ^ (2 : ℝ)) := ha.congr fun i ↦ (Real.rpow_two _).symm
  have hb' : Summable (fun i ↦ b i ^ (2 : ℝ)) := hb.congr fun i ↦ (Real.rpow_two _).symm
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two ha_nn hb_nn ha' hb'
  have h1 : (∑' i, a i ^ (2 : ℝ)) = ∑' i, a i ^ 2 := tsum_congr fun i ↦ Real.rpow_two _
  have h2 : (∑' i, b i ^ (2 : ℝ)) = ∑' i, b i ^ 2 := tsum_congr fun i ↦ Real.rpow_two _
  rw [h1, h2] at hle
  refine ⟨hs, ?_⟩
  have hnnA : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hnnB : 0 ≤ ∑' i, b i ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  calc (∑' i, a i * b i) ^ 2
      ≤ ((∑' i, a i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, b i ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (tsum_nonneg fun i ↦ mul_nonneg (ha_nn i) (hb_nn i)) hle 2
    _ = (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
          ← Real.rpow_mul hnnA, ← Real.rpow_mul hnnB]
        norm_num

theorem bilinear_weight_kernel_l2 {r : ℝ} (hr : r < -1 / 2)
    {u v : ℤ → ℝ} (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n)
    (hu : Summable (fun n ↦ u n ^ 2)) (hv : Summable (fun n ↦ v n ^ 2)) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦
        TauCeti.CircleSobolev.weight r n₁ * u n₁ * v (n - n₁))) ∧
      Summable (fun n : ℤ ↦ (∑' n₁ : ℤ,
        TauCeti.CircleSobolev.weight r n₁ * u n₁ * v (n - n₁)) ^ 2) ∧
      (∑' n : ℤ, (∑' n₁ : ℤ,
        TauCeti.CircleSobolev.weight r n₁ * u n₁ * v (n - n₁)) ^ 2) ≤
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) *
          (∑' n : ℤ, u n ^ 2) * (∑' n : ℤ, v n ^ 2) := by
  have hw2 : Summable (fun k : ℤ ↦ TauCeti.CircleSobolev.weight r k ^ 2) :=
    (TauCeti.CircleSobolev.summable_weight (by linarith : 2 * r < -1)).congr fun k ↦ by
      rw [sq, ← TauCeti.CircleSobolev.weight_add, ← two_mul]
  obtain ⟨hu1, hcs⟩ := cauchy_schwarz_tsum_sq
    (fun k ↦ TauCeti.CircleSobolev.weight_nonneg r k) hu_nn hw2 hu
  obtain ⟨hconv_sum, hconv_le⟩ := young_conv_l1_l2
    (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg r k) (hu_nn k)) hv_nn hu1 hv
  have hmode : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦
      TauCeti.CircleSobolev.weight r n₁ * u n₁ * v (n - n₁)) := by
    intro n
    have hshift : Summable (fun n₁ : ℤ ↦ v (n - n₁) ^ 2) :=
      (Equiv.subLeft n).summable_iff.2 hv
    have hu_sq : Summable (fun n₁ : ℤ ↦ (TauCeti.CircleSobolev.weight r n₁ * u n₁) ^ 2) := by
      refine hu.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n₁ ↦ ?_
      have hwle : TauCeti.CircleSobolev.weight r n₁ ≤ 1 := by
        simpa only [TauCeti.CircleSobolev.weight_zero_left] using
          TauCeti.CircleSobolev.weight_le_weight (by linarith : r ≤ 0) n₁
      have hwnn := TauCeti.CircleSobolev.weight_nonneg r n₁
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hwnn hwle)
    exact (cauchy_schwarz_tsum_sq
      (fun n₁ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg r n₁) (hu_nn n₁))
      (fun n₁ ↦ hv_nn _) hu_sq hshift).1
  refine ⟨hmode, hconv_sum, ?_⟩
  have hweq : (∑' k : ℤ, TauCeti.CircleSobolev.weight r k ^ 2) =
      ∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k :=
    tsum_congr fun k ↦ by rw [sq, ← TauCeti.CircleSobolev.weight_add, ← two_mul]
  rw [hweq] at hcs
  exact hconv_le.trans (mul_le_mul_of_nonneg_right hcs (tsum_nonneg fun _ ↦ sq_nonneg _))

theorem trilinear_decoupled_kernel_l2 {r : ℝ} (hr : r < -1 / 2)
    {u v w : ℤ → ℝ} (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n) (hw_nn : ∀ n, 0 ≤ w n)
    (hu : Summable (fun n ↦ u n ^ 2)) (hv : Summable (fun n ↦ v n ^ 2))
    (hw : Summable (fun n ↦ w n ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦
        TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
          (u p.1 * v p.2 * w (n - p.1 - p.2)))) ∧
      Summable (fun n : ℤ ↦ (∑' p : ℤ × ℤ,
        TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
          (u p.1 * v p.2 * w (n - p.1 - p.2))) ^ 2) ∧
      (∑' n : ℤ, (∑' p : ℤ × ℤ,
        TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
          (u p.1 * v p.2 * w (n - p.1 - p.2))) ^ 2) ≤
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          (∑' n : ℤ, u n ^ 2) * (∑' n : ℤ, v n ^ 2) * (∑' n : ℤ, w n ^ 2) := by
  have hw2 : Summable (fun k : ℤ ↦ TauCeti.CircleSobolev.weight (2 * r) k) :=
    TauCeti.CircleSobolev.summable_weight (by linarith : 2 * r < -1)
  have hwnn : ∀ k : ℤ, 0 ≤ TauCeti.CircleSobolev.weight (2 * r) k :=
    fun k ↦ TauCeti.CircleSobolev.weight_nonneg _ k
  have hker_sum : ∀ n : ℤ,
      Summable (fun p : ℤ × ℤ ↦
        (TauCeti.CircleSobolev.weight r (n - p.1) *
          TauCeti.CircleSobolev.weight r (n - p.2)) ^ 2) := by
    intro n
    have h1 : Summable (fun k : ℤ ↦ TauCeti.CircleSobolev.weight (2 * r) (n - k)) :=
      (Equiv.subLeft n).summable_iff.2 hw2
    refine (h1.mul_of_nonneg h1 (fun _ ↦ hwnn _) (fun _ ↦ hwnn _)).congr fun p ↦ ?_
    rw [mul_pow, sq, sq, ← TauCeti.CircleSobolev.weight_add, ← TauCeti.CircleSobolev.weight_add,
      ← two_mul]
  have hker_val : ∀ n : ℤ,
      (∑' p : ℤ × ℤ,
        (TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2)) ^ 2) =
      (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 := by
    intro n
    have h1 : Summable (fun k : ℤ ↦ TauCeti.CircleSobolev.weight (2 * r) (n - k)) :=
      (Equiv.subLeft n).summable_iff.2 hw2
    have hpair := h1.mul_of_nonneg h1 (fun _ ↦ hwnn _) (fun _ ↦ hwnn _)
    calc ∑' p : ℤ × ℤ,
          (TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2)) ^ 2
        = ∑' p : ℤ × ℤ, TauCeti.CircleSobolev.weight (2 * r) (n - p.1) *
            TauCeti.CircleSobolev.weight (2 * r) (n - p.2) :=
          tsum_congr fun p ↦ by
            rw [mul_pow, sq, sq, ← TauCeti.CircleSobolev.weight_add,
              ← TauCeti.CircleSobolev.weight_add, ← two_mul]
      _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) (n - k)) *
            (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) (n - k)) := by
          rw [hpair.tsum_prod'
            (fun b : ℤ ↦ h1.mul_left (TauCeti.CircleSobolev.weight (2 * r) (n - b)))]
          simp only [tsum_mul_left, tsum_mul_right]
      _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 := by
          have heq : (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) (n - k)) =
              ∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k :=
            (Equiv.subLeft n).tsum_eq (TauCeti.CircleSobolev.weight (2 * r))
          rw [heq, sq]
  have huv : Summable (fun p : ℤ × ℤ ↦ u p.1 ^ 2 * v p.2 ^ 2) :=
    hu.mul_of_nonneg hv (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have huvw0 : Summable (fun q : (ℤ × ℤ) × ℤ ↦ (u q.1.1 ^ 2 * v q.1.2 ^ 2) * w q.2 ^ 2) :=
    huv.mul_of_nonneg hw (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ ↦ sq_nonneg _)
  let e : ℤ × (ℤ × ℤ) ≃ (ℤ × ℤ) × ℤ :=
    { toFun := fun q ↦ ((q.2.1, q.2.2), q.1 - q.2.1 - q.2.2)
      invFun := fun r ↦ (r.1.1 + r.1.2 + r.2, (r.1.1, r.1.2))
      left_inv := fun ⟨n, n₁, n₂⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨⟨n₁, n₂⟩, n₃⟩ ↦ Prod.ext rfl (by ring) }
  have huvw : Summable (fun q : ℤ × (ℤ × ℤ) ↦ (u q.2.1 * v q.2.2 * w (q.1 - q.2.1 - q.2.2)) ^ 2) :=
    (e.summable_iff.2 huvw0).congr fun q ↦ by dsimp [e]; ring
  have huvw_split := (summable_prod_of_nonneg
    (f := fun q : ℤ × (ℤ × ℤ) ↦ (u q.2.1 * v q.2.2 * w (q.1 - q.2.1 - q.2.2)) ^ 2)
    (fun _ ↦ sq_nonneg _)).1 huvw
  have hcs : ∀ n : ℤ,
      Summable (fun p : ℤ × ℤ ↦
        TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
          (u p.1 * v p.2 * w (n - p.1 - p.2))) ∧
      (∑' p : ℤ × ℤ,
        TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
          (u p.1 * v p.2 * w (n - p.1 - p.2))) ^ 2 ≤
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          ∑' p : ℤ × ℤ, (u p.1 * v p.2 * w (n - p.1 - p.2)) ^ 2 := by
    intro n
    have h := cauchy_schwarz_tsum_sq
      (fun p : ℤ × ℤ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg r _)
        (TauCeti.CircleSobolev.weight_nonneg r _))
      (fun p : ℤ × ℤ ↦ mul_nonneg (mul_nonneg (hu_nn _) (hv_nn _)) (hw_nn _))
      (hker_sum n) (huvw_split.1 n)
    rw [hker_val n] at h
    exact h
  have hdom : Summable (fun n : ℤ ↦
      (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
        ∑' p : ℤ × ℤ, (u p.1 * v p.2 * w (n - p.1 - p.2)) ^ 2) :=
    huvw_split.2.mul_left _
  have hsum_lhs : Summable (fun n : ℤ ↦ (∑' p : ℤ × ℤ,
      TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
        (u p.1 * v p.2 * w (n - p.1 - p.2))) ^ 2) :=
    hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (hcs n).2)
  refine ⟨fun n ↦ (hcs n).1, hsum_lhs, ?_⟩
  calc ∑' n : ℤ, (∑' p : ℤ × ℤ,
        TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
          (u p.1 * v p.2 * w (n - p.1 - p.2))) ^ 2
      ≤ ∑' n : ℤ, (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          ∑' p : ℤ × ℤ, (u p.1 * v p.2 * w (n - p.1 - p.2)) ^ 2 :=
        hsum_lhs.tsum_le_tsum (fun n ↦ (hcs n).2) hdom
    _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          ∑' n : ℤ, ∑' p : ℤ × ℤ, (u p.1 * v p.2 * w (n - p.1 - p.2)) ^ 2 := tsum_mul_left
    _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          ∑' q : ℤ × (ℤ × ℤ), (u q.2.1 * v q.2.2 * w (q.1 - q.2.1 - q.2.2)) ^ 2 := by
        rw [← huvw.tsum_prod' huvw_split.1]
    _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          ∑' r : (ℤ × ℤ) × ℤ, (u r.1.1 ^ 2 * v r.1.2 ^ 2) * w r.2 ^ 2 := by
        congr 1
        rw [← e.tsum_eq (fun r : (ℤ × ℤ) × ℤ ↦ (u r.1.1 ^ 2 * v r.1.2 ^ 2) * w r.2 ^ 2)]
        exact tsum_congr fun q ↦ by dsimp [e]; ring
    _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          ((∑' n : ℤ, u n ^ 2) * (∑' n : ℤ, v n ^ 2) * (∑' n : ℤ, w n ^ 2)) := by
        congr 1
        rw [huvw0.tsum_prod' (fun p : ℤ × ℤ ↦ hw.mul_left (u p.1 ^ 2 * v p.2 ^ 2))]
        dsimp only
        simp only [tsum_mul_left, tsum_mul_right]
        rw [huv.tsum_prod' (fun a : ℤ ↦ hv.mul_left (u a ^ 2))]
        simp only [tsum_mul_left, tsum_mul_right]
    _ = (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) ^ 2 *
          (∑' n : ℤ, u n ^ 2) * (∑' n : ℤ, v n ^ 2) * (∑' n : ℤ, w n ^ 2) := by ring

private theorem quadrilinear_kernel_l2_mode {ker : ℤ × ℤ × ℤ → ℝ} (hker_nn : ∀ q, 0 ≤ ker q)
    {u₁ u₂ u₃ u₄ : ℤ → ℝ}
    (hu₁_nn : ∀ n, 0 ≤ u₁ n) (hu₂_nn : ∀ n, 0 ≤ u₂ n)
    (hu₃_nn : ∀ n, 0 ≤ u₃ n) (hu₄_nn : ∀ n, 0 ≤ u₄ n)
    (hu₁ : Summable (fun n ↦ u₁ n ^ 2)) (hu₂ : Summable (fun n ↦ u₂ n ^ 2))
    (hu₃ : Summable (fun n ↦ u₃ n ^ 2)) (hu₄ : Summable (fun n ↦ u₄ n ^ 2))
    (n : ℤ)
    (hker_n : Summable (fun q : ℤ × ℤ ↦ ker (q.1, q.2, n - q.1 - q.2) ^ 2)) :
    Summable (fun p : ℤ × ℤ × ℤ ↦
        ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) ∧
      (∑' p : ℤ × ℤ × ℤ,
        ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) ^ 2 ≤
        ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) *
          (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2)) *
          ∑' q : ℤ × ℤ, ker (q.1, q.2, n - q.1 - q.2) ^ 2 := by
  have hpair12 : ∀ m : ℤ, Summable (fun n₁ : ℤ ↦ u₁ n₁ * u₂ (m - n₁)) ∧
      (∑' n₁ : ℤ, u₁ n₁ * u₂ (m - n₁)) ^ 2 ≤ (∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) := by
    intro m
    have hshift : Summable (fun n₁ : ℤ ↦ u₂ (m - n₁) ^ 2) := (Equiv.subLeft m).summable_iff.2 hu₂
    have h := cauchy_schwarz_tsum_sq hu₁_nn (fun k ↦ hu₂_nn (m - k)) hu₁ hshift
    have h2eq : (∑' i : ℤ, u₂ (m - i) ^ 2) = ∑' k : ℤ, u₂ k ^ 2 :=
      (Equiv.subLeft m).tsum_eq (fun k ↦ u₂ k ^ 2)
    rw [h2eq] at h
    exact h
  have hconv12_le : ∀ m : ℤ, ∑' n₁ : ℤ, u₁ n₁ * u₂ (m - n₁) ≤
      Real.sqrt ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2)) :=
    fun m ↦ Real.le_sqrt_of_sq_le (hpair12 m).2
  let e34 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q ↦ (q.2, n - q.1 - q.2)
      invFun := fun r ↦ (n - r.1 - r.2, r.1)
      left_inv := fun ⟨m, n₃⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨n₃, n₄⟩ ↦ Prod.ext rfl (by ring) }
  have h34_0 : Summable (fun r : ℤ × ℤ ↦ u₃ r.1 ^ 2 * u₄ r.2 ^ 2) :=
    hu₃.mul_of_nonneg hu₄ (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have h34 : Summable (fun q : ℤ × ℤ ↦ (u₃ q.2 * u₄ (n - q.1 - q.2)) ^ 2) :=
    (e34.summable_iff.2 h34_0).congr fun q ↦ by dsimp [e34]; ring
  have h34_val : (∑' q : ℤ × ℤ, (u₃ q.2 * u₄ (n - q.1 - q.2)) ^ 2) =
      (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2) := by
    calc ∑' q : ℤ × ℤ, (u₃ q.2 * u₄ (n - q.1 - q.2)) ^ 2
        = ∑' q : ℤ × ℤ, u₃ (e34 q).1 ^ 2 * u₄ (e34 q).2 ^ 2 :=
          tsum_congr fun q ↦ by dsimp [e34]; ring
      _ = ∑' r : ℤ × ℤ, u₃ r.1 ^ 2 * u₄ r.2 ^ 2 :=
          e34.tsum_eq (fun r : ℤ × ℤ ↦ u₃ r.1 ^ 2 * u₄ r.2 ^ 2)
      _ = (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2) := by
          rw [h34_0.tsum_prod' (fun a : ℤ ↦ hu₄.mul_left (u₃ a ^ 2))]
          simp only [tsum_mul_left, tsum_mul_right]
  have hinner := cauchy_schwarz_tsum_sq
    (fun q : ℤ × ℤ ↦ hker_nn (q.1, q.2, n - q.1 - q.2))
    (fun q : ℤ × ℤ ↦ mul_nonneg (hu₃_nn q.2) (hu₄_nn (n - q.1 - q.2)))
    hker_n h34
  rw [h34_val] at hinner
  let a34 : ℤ × ℤ → ℝ := fun q ↦
    ker (q.1, q.2, n - q.1 - q.2) * (u₃ q.2 * u₄ (n - q.1 - q.2))
  have ha34_nn : ∀ q, 0 ≤ a34 q :=
    fun q ↦ mul_nonneg (hker_nn _) (mul_nonneg (hu₃_nn _) (hu₄_nn _))
  let G : (ℤ × ℤ) × ℤ → ℝ := fun r ↦ a34 r.1 * (u₁ r.2 * u₂ (r.1.1 - r.2))
  have hG_nn : 0 ≤ G := fun r ↦ mul_nonneg (ha34_nn r.1) (mul_nonneg (hu₁_nn _) (hu₂_nn _))
  set C12 := Real.sqrt ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2))
  have hrow_sum : ∀ q : ℤ × ℤ, Summable (fun n₁ : ℤ ↦ G (q, n₁)) :=
    fun q ↦ (hpair12 q.1).1.mul_left (a34 q)
  have hG_sum : Summable G := by
    rw [summable_prod_of_nonneg hG_nn]
    refine ⟨hrow_sum, (hinner.1.mul_right C12).of_nonneg_of_le
      (fun q ↦ tsum_nonneg fun n₁ ↦ hG_nn (q, n₁)) fun q ↦ ?_⟩
    change ∑' n₁ : ℤ, a34 q * (u₁ n₁ * u₂ (q.1 - n₁)) ≤ a34 q * C12
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hconv12_le q.1) (ha34_nn q)
  let ep : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun r ↦ (r.2, r.1.1 - r.2, r.1.2)
      invFun := fun p ↦ ((p.1 + p.2.1, p.2.2), p.1)
      left_inv := fun ⟨⟨m, n₃⟩, n₁⟩ ↦ Prod.ext (Prod.ext (by ring) rfl) rfl
      right_inv := fun ⟨n₁, n₂, n₃⟩ ↦ Prod.ext rfl (Prod.ext (by ring) rfl) }
  let fp : ℤ × ℤ × ℤ → ℝ := fun p ↦
    ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
      (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))
  have hG_eq : ∀ r : (ℤ × ℤ) × ℤ, fp (ep r) = G r := by
    rintro ⟨⟨m, n₃⟩, n₁⟩
    have h1 : n₁ + (m - n₁) = m := by ring
    have h2 : n - n₁ - (m - n₁) - n₃ = n - m - n₃ := by ring
    change ker (n₁ + (m - n₁), n₃, n - n₁ - (m - n₁) - n₃) *
        (u₁ n₁ * u₂ (m - n₁) * u₃ n₃ * u₄ (n - n₁ - (m - n₁) - n₃)) =
      a34 (m, n₃) * (u₁ n₁ * u₂ (m - n₁))
    rw [h1, h2]
    dsimp only [a34]
    ring
  have hp_sum : Summable fp := ep.summable_iff.1 (hG_sum.congr fun r ↦ (hG_eq r).symm)
  refine ⟨hp_sum, ?_⟩
  have hrow_tsum_sum := ((summable_prod_of_nonneg hG_nn).1 hG_sum).2
  have htsum_le : ∑' p : ℤ × ℤ × ℤ, fp p ≤ C12 * ∑' q : ℤ × ℤ, a34 q := by
    calc ∑' p : ℤ × ℤ × ℤ, fp p
        = ∑' r : (ℤ × ℤ) × ℤ, fp (ep r) := (ep.tsum_eq fp).symm
      _ = ∑' r : (ℤ × ℤ) × ℤ, G r := tsum_congr hG_eq
      _ = ∑' q : ℤ × ℤ, ∑' n₁ : ℤ, G (q, n₁) := hG_sum.tsum_prod' hrow_sum
      _ ≤ ∑' q : ℤ × ℤ, C12 * a34 q := by
          refine hrow_tsum_sum.tsum_le_tsum (fun q ↦ ?_) (hinner.1.mul_left C12)
          change ∑' n₁ : ℤ, a34 q * (u₁ n₁ * u₂ (q.1 - n₁)) ≤ C12 * a34 q
          rw [tsum_mul_left, mul_comm C12]
          exact mul_le_mul_of_nonneg_left (hconv12_le q.1) (ha34_nn q)
      _ = C12 * ∑' q : ℤ × ℤ, a34 q := tsum_mul_left
  have hnnL : 0 ≤ ∑' p : ℤ × ℤ × ℤ, fp p := tsum_nonneg fun p ↦
    mul_nonneg (hker_nn _) (mul_nonneg (mul_nonneg (mul_nonneg (hu₁_nn _) (hu₂_nn _))
      (hu₃_nn _)) (hu₄_nn _))
  calc (∑' p : ℤ × ℤ × ℤ, fp p) ^ 2
      ≤ (C12 * ∑' q : ℤ × ℤ, a34 q) ^ 2 := pow_le_pow_left₀ hnnL htsum_le 2
    _ = ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2)) * (∑' q : ℤ × ℤ, a34 q) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _))]
    _ ≤ ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2)) *
          ((∑' q : ℤ × ℤ, ker (q.1, q.2, n - q.1 - q.2) ^ 2) *
            ((∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2))) :=
        mul_le_mul_of_nonneg_left hinner.2 (mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _))
    _ = ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) *
          (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2)) *
          ∑' q : ℤ × ℤ, ker (q.1, q.2, n - q.1 - q.2) ^ 2 := by ring

theorem quadrilinear_kernel_l2 {ker : ℤ × ℤ × ℤ → ℝ} (hker_nn : ∀ q, 0 ≤ ker q)
    (hker_sq : Summable (fun q ↦ ker q ^ 2))
    {u₁ u₂ u₃ u₄ : ℤ → ℝ}
    (hu₁_nn : ∀ n, 0 ≤ u₁ n) (hu₂_nn : ∀ n, 0 ≤ u₂ n)
    (hu₃_nn : ∀ n, 0 ≤ u₃ n) (hu₄_nn : ∀ n, 0 ≤ u₄ n)
    (hu₁ : Summable (fun n ↦ u₁ n ^ 2)) (hu₂ : Summable (fun n ↦ u₂ n ^ 2))
    (hu₃ : Summable (fun n ↦ u₃ n ^ 2)) (hu₄ : Summable (fun n ↦ u₄ n ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
        ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2)))) ∧
      Summable (fun n : ℤ ↦ (∑' p : ℤ × ℤ × ℤ,
        ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) ^ 2) ∧
      (∑' n : ℤ, (∑' p : ℤ × ℤ × ℤ,
        ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) ^ 2) ≤
        (∑' q : ℤ × ℤ × ℤ, ker q ^ 2) *
          (∑' n : ℤ, u₁ n ^ 2) * (∑' n : ℤ, u₂ n ^ 2) *
          (∑' n : ℤ, u₃ n ^ 2) * (∑' n : ℤ, u₄ n ^ 2) := by
  let ek : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ :=
    { toFun := fun q ↦ (q.2.1, q.2.2, q.1 - q.2.1 - q.2.2)
      invFun := fun r ↦ (r.1 + r.2.1 + r.2.2, (r.1, r.2.1))
      left_inv := fun ⟨n, m, n₃⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨m, n₃, n₄⟩ ↦ Prod.ext rfl (Prod.ext rfl (by ring)) }
  have hker_n : Summable (fun q : ℤ × (ℤ × ℤ) ↦ ker (q.2.1, q.2.2, q.1 - q.2.1 - q.2.2) ^ 2) :=
    ek.summable_iff.2 hker_sq
  have hker_split := (summable_prod_of_nonneg
    (f := fun q : ℤ × (ℤ × ℤ) ↦ ker (q.2.1, q.2.2, q.1 - q.2.1 - q.2.2) ^ 2)
    (fun _ ↦ sq_nonneg _)).1 hker_n
  have hmode := fun n : ℤ ↦ quadrilinear_kernel_l2_mode hker_nn hu₁_nn hu₂_nn hu₃_nn hu₄_nn
    hu₁ hu₂ hu₃ hu₄ n (hker_split.1 n)
  have hdom : Summable (fun n : ℤ ↦
      ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) *
        (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2)) *
        ∑' q : ℤ × ℤ, ker (q.1, q.2, n - q.1 - q.2) ^ 2) :=
    hker_split.2.mul_left _
  have hsum_lhs : Summable (fun n : ℤ ↦ (∑' p : ℤ × ℤ × ℤ,
      ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
        (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) ^ 2) :=
    hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (hmode n).2)
  refine ⟨fun n ↦ (hmode n).1, hsum_lhs, ?_⟩
  calc ∑' n : ℤ, (∑' p : ℤ × ℤ × ℤ,
        ker (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) ^ 2
      ≤ ∑' n : ℤ, ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) *
          (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2)) *
          ∑' q : ℤ × ℤ, ker (q.1, q.2, n - q.1 - q.2) ^ 2 :=
        hsum_lhs.tsum_le_tsum (fun n ↦ (hmode n).2) hdom
    _ = ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) *
          (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2)) *
          ∑' n : ℤ, ∑' q : ℤ × ℤ, ker (q.1, q.2, n - q.1 - q.2) ^ 2 := tsum_mul_left
    _ = ((∑' k : ℤ, u₁ k ^ 2) * (∑' k : ℤ, u₂ k ^ 2) *
          (∑' k : ℤ, u₃ k ^ 2) * (∑' k : ℤ, u₄ k ^ 2)) *
          ∑' q : ℤ × ℤ × ℤ, ker q ^ 2 := by
        rw [← hker_n.tsum_prod' hker_split.1]
        congr 1
        exact ek.tsum_eq (fun r : ℤ × ℤ × ℤ ↦ ker r ^ 2)
    _ = (∑' q : ℤ × ℤ × ℤ, ker q ^ 2) *
          (∑' n : ℤ, u₁ n ^ 2) * (∑' n : ℤ, u₂ n ^ 2) *
          (∑' n : ℤ, u₃ n ^ 2) * (∑' n : ℤ, u₄ n ^ 2) := by ring

/-! ### Weighted Sequence Norm $\ell^2_s$ and Coefficient Constructor for $H^s_0$ -/

/-- Weighted $\ell^2_s(\mathbb{Z}; \mathbb{C})$ norm of a Fourier coefficient sequence. -/
def l2sNorm (s : ℝ) (a : ℤ → ℂ) : ℝ :=
  Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2)

theorem l2sNorm_nonneg (s : ℝ) (a : ℤ → ℂ) : 0 ≤ l2sNorm s a :=
  Real.sqrt_nonneg _

theorem l2sNorm_sq (s : ℝ) (a : ℤ → ℂ) :
    l2sNorm s a ^ 2 = ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ n)
    (sq_nonneg _))

theorem l2sNorm_le_of_tsum_sq_le {s C : ℝ} (hC : 0 ≤ C) {a : ℤ → ℂ}
    (h : ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2 ≤ C ^ 2) :
    l2sNorm s a ≤ C :=
  (Real.sqrt_le_iff).2 ⟨hC, h⟩

@[simp] theorem l2sNorm_coeff_realHSpace {s : ℝ} (f : RealHSpace s) :
    l2sNorm s f.coeff = ‖f‖ := by
  rw [l2sNorm, ← RealHSpace.norm_sq_eq_tsum f, Real.sqrt_sq (norm_nonneg f)]

@[simp] theorem l2sNorm_coeff_realHSpaceZero {s : ℝ} (f : RealHSpaceZero s) :
    l2sNorm s f.coeff = ‖f‖ :=
  l2sNorm_coeff_realHSpace f.1

/-- Construct a mean-zero real Sobolev function $f \in H^s_0(\mathbb{T}; \mathbb{R})$ directly
from a sequence of Fourier coefficients satisfying the $\ell^2_s$ summability, Hermitian symmetry,
and zero-mode conditions. -/
def mkRealHSpaceZeroOfCoeff (s : ℝ) (a : ℤ → ℂ)
    (hmem : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hreal : ∀ n : ℤ, a (-n) = star (a n))
    (hzero : a 0 = 0) : RealHSpaceZero s :=
  ⟨⟨⟨a, (TauCeti.CircleSobolev.memℓp_weight_smul_iff (s := s) a).2 <| hmem.congr fun n ↦ by
      rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n),
        ← TauCeti.CircleSobolev.weight_add, two_mul]⟩,
    hreal⟩, hzero⟩

@[simp] theorem coeff_mkRealHSpaceZeroOfCoeff (s : ℝ) (a : ℤ → ℂ)
    (hmem : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hreal : ∀ n : ℤ, a (-n) = star (a n)) (hzero : a 0 = 0) (n : ℤ) :
    (mkRealHSpaceZeroOfCoeff s a hmem hreal hzero).coeff n = a n := by rfl

theorem norm_mkRealHSpaceZeroOfCoeff_sq (s : ℝ) (a : ℤ → ℂ)
    (hmem : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hreal : ∀ n : ℤ, a (-n) = star (a n)) (hzero : a 0 = 0) :
    ‖mkRealHSpaceZeroOfCoeff s a hmem hreal hzero‖ ^ 2 =
      ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2 := by
  rw [← RealHSpaceZero.norm_coe, RealHSpace.norm_sq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [show (mkRealHSpaceZeroOfCoeff s a hmem hreal hzero).1.coeff n =
      (mkRealHSpaceZeroOfCoeff s a hmem hreal hzero).coeff n from rfl,
    coeff_mkRealHSpaceZeroOfCoeff]

theorem norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm (s : ℝ) (a : ℤ → ℂ)
    (hmem : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hreal : ∀ n : ℤ, a (-n) = star (a n)) (hzero : a 0 = 0) :
    ‖mkRealHSpaceZeroOfCoeff s a hmem hreal hzero‖ = l2sNorm s a := by
  rw [← l2sNorm_coeff_realHSpaceZero (mkRealHSpaceZeroOfCoeff s a hmem hreal hzero)]
  exact congrArg (l2sNorm s) (funext (coeff_mkRealHSpaceZeroOfCoeff s a hmem hreal hzero))

theorem norm_mkRealHSpaceZeroOfCoeff_le {s C : ℝ} (hC : 0 ≤ C) (a : ℤ → ℂ)
    (hmem : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hreal : ∀ n : ℤ, a (-n) = star (a n)) (hzero : a 0 = 0)
    (h : ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2 ≤ C ^ 2) :
    ‖mkRealHSpaceZeroOfCoeff s a hmem hreal hzero‖ ≤ C := by
  rw [norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  exact l2sNorm_le_of_tsum_sq_le hC h

end Papers.arxiv_2610_29935
