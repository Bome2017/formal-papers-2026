module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "On non-symmetric
   $t$-convexity", arXiv:2608.00067 (v1), https://arxiv.org/abs/2608.00067. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_00067/README.md.
-/

public import PaperLib.Analysis.Convex.NonSymmetricConvex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Certificate Criterion and Solution to P\'ales's Problem at $t = \frac{1}{3}$

This module formalizes Sections 1 and 2 of Paolo Leonetti, *On non-symmetric $t$-convexity*
(`arXiv:2608.00067v1`), establishing the $J_{t, \varphi}$ functional characterization of
non-symmetric $t$-convexity, the set $\mathcal{T}$ of parameters $t \in (0, 1)$ for which every
non-symmetric $t$-convex function on $\mathbb{R}$ is $t$-convex, the general algebraic certificate
criterion (`general_criterion`), and the negative answer to Zsolt P\'ales's question at
$t = \frac{1}{3}$ (`nonSymmTConvex_one_third_imp_tConvex`).

## Main declarations

* `Papers.arxiv_2608_00067.jFunctional`,
  `Papers.arxiv_2608_00067.nonSymmTConvex_iff_jFunctional_nonneg`:
  the defect functional
  $J_{t, \varphi}(u, v) = t \varphi(u) + (1 - t) \varphi(v) - \varphi(t u + (1 - t) v)$.
* `Papers.arxiv_2608_00067.tConvexEquivSet`:
  the set $\mathcal{T} \subseteq (0, 1)$ of parameters where non-symmetric $t$-convexity implies
  $t$-convexity.
* `Papers.arxiv_2608_00067.general_criterion`,
  `Papers.arxiv_2608_00067.general_criterion_mem_tConvexEquivSet`:
  the sufficient certificate identity criterion for $t \in \mathcal{T}$.
* `Papers.arxiv_2608_00067.one_third_certificate`,
  `Papers.arxiv_2608_00067.nonSymmTConvex_one_third_imp_tConvex`,
  `Papers.arxiv_2608_00067.one_third_mem_tConvexEquivSet`,
  `Papers.arxiv_2608_00067.no_nonSymmTConvex_not_tConvex_one_third`,
  `Papers.arxiv_2608_00067.nonSymmTConvex_one_third_imp_isMidConvex`:
  explicit three-term certificate at $t = \frac{1}{3}$ and negative resolution of P\'ales's
  question.
* `Papers.arxiv_2608_00067.transcendental_not_mem_tConvexEquivSet`:
  transcendental parameters $t \in (0, 1)$ lie outside $\mathcal{T}$.

## Source correspondence

*  (`pales.tex:130`):
  `Real.NonSymmTConvex`, `nonSymmTConvex_iff_jFunctional_nonneg`.
*  (`pales.tex:139`):
  `transcendental_not_mem_tConvexEquivSet`.
*  (`pales.tex:144`):
  `no_nonSymmTConvex_not_tConvex_one_third`.
*  (`pales.tex:151`):
  `nonSymmTConvex_one_third_imp_tConvex`, `one_third_mem_tConvexEquivSet`,
  `nonSymmTConvex_one_third_imp_isMidConvex`.
*  &
  (`pales.tex:167`, `173`):
  `general_criterion`, `general_criterion_mem_tConvexEquivSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_00067

/-! ### Defect Functional and Parameter Equivalence Set $\mathcal{T}$ -/

/-- The $t$-convexity defect functional
$J_{t, \varphi}(u, v) = t \varphi(u) + (1 - t) \varphi(v) - \varphi(t u + (1 - t) v)$. -/
def jFunctional (t : ℝ) (φ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  t * φ u + (1 - t) * φ v - φ (t * u + (1 - t) * v)

/-- Definitional unfolding of `jFunctional`. -/
theorem jFunctional_def (t : ℝ) (φ : ℝ → ℝ) (u v : ℝ) :
    jFunctional t φ u v = t * φ u + (1 - t) * φ v - φ (t * u + (1 - t) * v) :=
  rfl

/-- Evaluation lemma for `jFunctional`. -/
@[simp, grind =]
theorem jFunctional_apply (t : ℝ) (φ : ℝ → ℝ) (u v : ℝ) :
    jFunctional t φ u v = t * φ u + (1 - t) * φ v - φ (t * u + (1 - t) * v) :=
  rfl

/-- A function `φ : ℝ → ℝ` is non-symmetric `t`-convex if and only if `0 ≤ jFunctional t φ u v`
for all `u ≤ v`. -/
theorem nonSymmTConvex_iff_jFunctional_nonneg {t : ℝ} {φ : ℝ → ℝ} :
    Real.NonSymmTConvex t φ ↔ ∀ ⦃u v : ℝ⦄, u ≤ v → 0 ≤ jFunctional t φ u v := by
  simp only [Real.nonSymmTConvex_iff, jFunctional_apply, sub_nonneg]

/-- The set $\mathcal{T} \subseteq (0, 1)$ of parameters $t \in (0, 1)$ for which every
non-symmetric $t$-convex function $f : \mathbb{R} \to \mathbb{R}$ is $t$-convex. -/
def tConvexEquivSet : Set ℝ :=
  {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ f : ℝ → ℝ, Real.NonSymmTConvex t f → Real.TConvex t f}

/-- Definitional equality for `tConvexEquivSet`. -/
theorem tConvexEquivSet_def :
    tConvexEquivSet =
      {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ f : ℝ → ℝ, Real.NonSymmTConvex t f → Real.TConvex t f} :=
  rfl

/-- Membership characterization of `tConvexEquivSet`. -/
@[simp, grind =]
theorem mem_tConvexEquivSet_iff {t : ℝ} :
    t ∈ tConvexEquivSet ↔
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ f : ℝ → ℝ, Real.NonSymmTConvex t f → Real.TConvex t f :=
  Iff.rfl

/-! ### Affine Normalization and Amplification Steps -/

/-- If `f` is non-symmetric `t`-convex on `ℝ` (`t ∈ (0, 1)`) and fails `t`-convexity, there exists
a non-symmetric `t`-convex function `F : ℝ → ℝ` with `F 0 = 0`, `F 1 = 0`, and `0 < F t`. -/
theorem exists_normalized_nonSymmTConvex_of_not_tConvex {t : ℝ} {f : ℝ → ℝ}
    (hf : Real.NonSymmTConvex t f) (hnot : ¬ Real.TConvex t f) :
    ∃ F : ℝ → ℝ, Real.NonSymmTConvex t F ∧ F 0 = 0 ∧ F 1 = 0 ∧ 0 < F t := by
  rw [Real.tConvex_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨b, a, hba_gt⟩
  have hab : a < b := by
    by_contra hle
    exact hba_gt.not_ge (hf (not_lt.mp hle))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let F : ℝ → ℝ := fun x ↦ f (a + (b - a) * x) - ((1 - x) * f a + x * f b)
  have hF_conv : Real.NonSymmTConvex t F := by
    have h1 : Real.NonSymmTConvex t (fun x ↦ f (a + (b - a) * x)) :=
      hf.comp_affine hba_pos.le
    have h2 : Real.NonSymmTConvex t (fun x ↦ f (a + (b - a) * x) +
        ((f a - f b) * x + (-f a))) := h1.add_affine
    convert h2 using 2 with x
    ring
  have hF0 : F 0 = 0 := by
    dsimp [F]
    have harg : a + (b - a) * 0 = a := by ring
    rw [harg]
    ring
  have hF1 : F 1 = 0 := by
    dsimp [F]
    have harg : a + (b - a) * 1 = b := by ring
    rw [harg]
    ring
  have hFt : 0 < F t := by
    dsimp [F]
    have harg : a + (b - a) * t = t * b + (1 - t) * a := by ring
    rw [harg]
    linarith
  exact ⟨F, hF_conv, hF0, hF1, hFt⟩

private lemma amplification_of_certificate {t C η : ℝ} {ι : Type*} [Fintype ι]
    {u v μ : ι → ℝ} (huv : ∀ i, u i ≤ v i) (hμ : ∀ i, 0 ≤ μ i)
    (hcert : ∀ φ : ℝ → ℝ,
      ∑ i, μ i * jFunctional t φ (u i) (v i) =
        φ (t ^ 2) - (t + C) * φ t + C * t * φ 1 + η * φ 0)
    {F : ℝ → ℝ} (hF : Real.NonSymmTConvex t F) (hF0 : F 0 = 0)
    {h : ℝ} (hh : 0 < h) :
    C * (F (t * h) - t * F h) ≤ F (t ^ 2 * h) - t * F (t * h) := by
  let g : ℝ → ℝ := fun x ↦ F (0 + h * x)
  have hg : Real.NonSymmTConvex t g := hF.comp_affine hh.le
  have hsum_nonneg : 0 ≤ ∑ i, μ i * jFunctional t g (u i) (v i) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) ?_
    exact (nonSymmTConvex_iff_jFunctional_nonneg.mp hg) (huv i)
  have hid := hcert g
  dsimp [g] at hid hsum_nonneg
  simp only [zero_add] at hsum_nonneg
  simp only [zero_add, mul_zero, mul_one, hF0] at hid
  rw [mul_comm h (t ^ 2), mul_comm h t] at hid
  linarith

private lemma geom_growth_bound {t C : ℝ} (ht0 : 0 < t) (hCt : t < C)
    {G : ℕ → ℝ} (hG0 : 0 < G 0) (hGstep : ∀ n, C * G n ≤ G (n + 1)) (n : ℕ) :
    0 < G n ∧ (C / t) ^ n * (G 0 / t) ≤ G n / t ^ (n + 1) := by
  have hC0 : 0 < C := lt_trans ht0 hCt
  have hGpos : ∀ k, 0 < G k := by
    intro k
    induction k with
    | zero => exact hG0
    | succ k ih => exact lt_of_lt_of_le (mul_pos hC0 ih) (hGstep k)
  have hHstep : ∀ k, (C / t) * (G k / t ^ (k + 1)) ≤ G (k + 1) / t ^ (k + 2) := by
    intro k
    have htpow : 0 < t ^ (k + 2) := pow_pos ht0 (k + 2)
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos ht0 (pow_pos ht0 (k + 1))) htpow]
    have hpow_eq : t * t ^ (k + 1) = t ^ (k + 2) := by ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right (hGstep k) htpow.le
  have hHpow : ∀ k, (C / t) ^ k * (G 0 / t) ≤ G k / t ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (C / t) ^ (k + 1) * (G 0 / t) = (C / t) * ((C / t) ^ k * (G 0 / t)) := by ring
        _ ≤ (C / t) * (G k / t ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hC0.le ht0.le)
        _ ≤ G (k + 1) / t ^ (k + 2) := hHstep k
  exact ⟨hGpos n, hHpow n⟩

private lemma geom_back_bound {t C : ℝ} (ht0 : 0 < t) (hCt : t < C)
    {G : ℕ → ℝ} (hGstep : ∀ n, C * G n ≤ G (n + 1)) {j n : ℕ} (hjn : j ≤ n) :
    (C / t) ^ (n - j) * (G j / t ^ (j + 1)) ≤ G n / t ^ (n + 1) := by
  have hC0 : 0 < C := lt_trans ht0 hCt
  have hHstep : ∀ k, (C / t) * (G k / t ^ (k + 1)) ≤ G (k + 1) / t ^ (k + 2) := by
    intro k
    have htpow : 0 < t ^ (k + 2) := pow_pos ht0 (k + 2)
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos ht0 (pow_pos ht0 (k + 1))) htpow]
    have hpow_eq : t * t ^ (k + 1) = t ^ (k + 2) := by ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right (hGstep k) htpow.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  rw [Nat.add_sub_cancel_left]
  clear hjn
  induction d with
  | zero => simp
  | succ d ih =>
    have hidx1 : j + (d + 1) = j + d + 1 := by omega
    have hidx2 : j + d + 1 + 1 = j + d + 2 := by omega
    rw [hidx1, hidx2]
    calc
      (C / t) ^ (d + 1) * (G j / t ^ (j + 1))
        = (C / t) * ((C / t) ^ d * (G j / t ^ (j + 1))) := by ring
      _ ≤ (C / t) * (G (j + d) / t ^ (j + d + 1)) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg hC0.le ht0.le)
      _ ≤ G (j + d + 1) / t ^ (j + d + 2) := hHstep (j + d)

private lemma negative_iteration_bound {t : ℝ} (ht0 : 0 < t) (ht_half : t < 1 / 2)
    {F : ℝ → ℝ} (hF : Real.NonSymmTConvex t F) (hF0 : F 0 = 0) (hF1 : F 1 = 0) (n : ℕ) :
    let α := (1 - 2 * t) / t
    let H := fun k ↦ (F (t ^ (k + 1)) - t * F (t ^ k)) / t ^ (k + 1)
    H n - α * ∑ j ∈ Finset.range n, H j ≤ F (-α) := by
  intro α H
  have hα_pos : 0 < α := div_pos (by linarith) ht0
  have htel : ∑ j ∈ Finset.range n, H j = F (t ^ n) / t ^ n := by
    induction n with
    | zero => simp [hF1]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [H]
      have htk0 : t ^ k ≠ 0 := pow_ne_zero k ht0.ne'
      have htk1 : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0.ne'
      rw [div_add_div _ _ htk0 htk1, div_eq_div_iff (mul_ne_zero htk0 htk1) htk1, pow_succ']
      ring
  have hneg_step : ∀ k, F (-α * t ^ (k + 1)) ≤ t * F (-α * t ^ k) := by
    intro k
    have hxk_pos : 0 < t ^ k := pow_pos ht0 k
    have hle : -α * t ^ k ≤ 0 := by nlinarith
    have h := hF hle
    have harg : t * (-α * t ^ k) + (1 - t) * 0 = -α * t ^ (k + 1) := by ring
    rw [harg, hF0] at h
    linarith
  have hneg_iter : F (-α * t ^ n) ≤ t ^ n * F (-α) := by
    clear htel
    induction n with
    | zero => simp
    | succ k ih =>
      calc
        F (-α * t ^ (k + 1)) ≤ t * F (-α * t ^ k) := hneg_step k
        _ ≤ t * (t ^ k * F (-α)) := mul_le_mul_of_nonneg_left ih ht0.le
        _ = t ^ (k + 1) * F (-α) := by ring
  have hxn_pos : 0 < t ^ n := pow_pos ht0 n
  have hle_xn : -α * t ^ n ≤ t ^ n := by nlinarith
  have hconv_n := hF hle_xn
  have harg_n : t * (-α * t ^ n) + (1 - t) * t ^ n = t ^ (n + 1) := by
    dsimp [α]
    field_simp [ht0.ne']
    ring
  rw [harg_n] at hconv_n
  rw [htel]
  dsimp [H, α]
  have htn_ne : t ^ n ≠ 0 := hxn_pos.ne'
  have htn1_ne : t ^ (n + 1) ≠ 0 := (pow_pos ht0 (n + 1)).ne'
  have hbound :
      (F (t ^ (n + 1)) - t * F (t ^ n)) / t ^ (n + 1) -
        ((1 - 2 * t) / t) * (F (t ^ n) / t ^ n) ≤ F (-((1 - 2 * t) / t)) := by
    have hmul :
        t ^ (n + 1) *
          ((F (t ^ (n + 1)) - t * F (t ^ n)) / t ^ (n + 1) -
            ((1 - 2 * t) / t) * (F (t ^ n) / t ^ n)) ≤
          t ^ (n + 1) * F (-((1 - 2 * t) / t)) := by
      have h1 :
          t ^ (n + 1) *
            ((F (t ^ (n + 1)) - t * F (t ^ n)) / t ^ (n + 1) -
              ((1 - 2 * t) / t) * (F (t ^ n) / t ^ n)) =
            F (t ^ (n + 1)) - (1 - t) * F (t ^ n) := by
        field_simp [ht0.ne', htn_ne, htn1_ne]
        ring
      have h2 : t ^ (n + 1) * F (-((1 - 2 * t) / t)) = t * (t ^ n * F (-α)) := by
        dsimp [α]
        ring
      rw [h1, h2]
      have h3 : t * F (-α * t ^ n) ≤ t * (t ^ n * F (-α)) :=
        mul_le_mul_of_nonneg_left hneg_iter ht0.le
      dsimp [α] at hconv_n
      linarith
    exact le_of_mul_le_mul_left hmul (pow_pos ht0 (n + 1))
  exact hbound

/-! ### General Algebraic Certificate Criterion -/

/-- **General Certificate Criterion.**
Fix $t \in (0, \frac{1}{2})$. Suppose there exist $C > 1 - t$, a finite family of ordered pairs
$(u_i, v_i)$ with $u_i \le v_i$, nonnegative weights $\mu_i \ge 0$, and $\eta \in \mathbb{R}$
such that for every function $\varphi : \mathbb{R} \to \mathbb{R}$,
$$\sum_i \mu_i J_{t, \varphi}(u_i, v_i)
  = \varphi(t^2) - (t + C) \varphi(t) + C t \varphi(1) + \eta \varphi(0).$$
Then every non-symmetric $t$-convex function $f : \mathbb{R} \to \mathbb{R}$ is $t$-convex. -/
theorem general_criterion {t C η : ℝ} (ht0 : 0 < t) (ht_half : t < 1 / 2)
    (hC : 1 - t < C) {ι : Type*} [Fintype ι] {u v μ : ι → ℝ}
    (huv : ∀ i, u i ≤ v i) (hμ : ∀ i, 0 ≤ μ i)
    (hcert : ∀ φ : ℝ → ℝ,
      ∑ i, μ i * jFunctional t φ (u i) (v i) =
        φ (t ^ 2) - (t + C) * φ t + C * t * φ 1 + η * φ 0)
    {f : ℝ → ℝ} (hf : Real.NonSymmTConvex t f) :
    Real.TConvex t f := by
  by_contra hnot
  obtain ⟨F, hF, hF0, hF1, hFt⟩ := exists_normalized_nonSymmTConvex_of_not_tConvex hf hnot
  have hCt : t < C := by linarith
  let G : ℕ → ℝ := fun n ↦ F (t ^ (n + 1)) - t * F (t ^ n)
  let H : ℕ → ℝ := fun n ↦ G n / t ^ (n + 1)
  have hG0 : 0 < G 0 := by
    dsimp [G]
    simp only [pow_one, pow_zero, hF1, mul_zero, sub_zero]
    exact hFt
  have hGstep : ∀ n, C * G n ≤ G (n + 1) := by
    intro n
    have h := amplification_of_certificate huv hμ hcert hF hF0 (pow_pos ht0 n)
    have h1 : t ^ 2 * t ^ n = t ^ (n + 2) := by ring
    have h2 : t * t ^ n = t ^ (n + 1) := by ring
    dsimp [G]
    rw [h1, h2] at h
    exact h
  let ρ : ℝ := C / t
  have hρ : 1 < ρ := (one_lt_div ht0).mpr hCt
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ_sub_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  let α : ℝ := (1 - 2 * t) / t
  have hα_pos : 0 < α := div_pos (by linarith) ht0
  have hH0_pos : 0 < H 0 := div_pos hG0 (pow_pos ht0 1)
  have hcoef_pos : 0 < 1 - α / (ρ - 1) := by
    have hρ1 : ρ - 1 = (C - t) / t := by
      dsimp [ρ]
      exact div_sub_one ht0.ne'
    have h1 : 1 - α / (ρ - 1) = (C - (1 - t)) / (C - t) := by
      rw [hρ1]
      dsimp [α]
      rw [div_div_div_cancel_right₀ ht0.ne', one_sub_div (sub_ne_zero.mpr hCt.ne')]
      ring
    rw [h1]
    exact div_pos (by linarith) (by linarith)
  have hHpow : ∀ n, ρ ^ n * H 0 ≤ H n := by
    intro n
    dsimp [ρ, H]
    simpa only [zero_add, pow_one] using (geom_growth_bound ht0 hCt hG0 hGstep n).2
  have hH_pos : ∀ n, 0 < H n := fun n ↦
    div_pos (geom_growth_bound ht0 hCt hG0 hGstep n).1 (pow_pos ht0 (n + 1))
  have htail : ∀ n, ∑ j ∈ Finset.range n, H j ≤ H n / (ρ - 1) := by
    intro n
    have hsum_le : ∑ j ∈ Finset.range n, H j ≤
        ∑ j ∈ Finset.range n, (ρ⁻¹) ^ (n - j) * H n := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_range.mp hj).le
      have hb := geom_back_bound ht0 hCt hGstep hjn
      have hρpow_pos : 0 < ρ ^ (n - j) := pow_pos hρ_pos (n - j)
      have h1 : H j ≤ H n / ρ ^ (n - j) := (le_div_iff₀' hρpow_pos).mpr hb
      rwa [div_eq_inv_mul, ← inv_pow] at h1
    have hgeom : ∑ j ∈ Finset.range n, (ρ⁻¹) ^ (n - j) ≤ 1 / (ρ - 1) := by
      have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
      have hinv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
      have hsum_eq : ∑ j ∈ Finset.range n, (ρ⁻¹) ^ (n - j) =
          ρ⁻¹ * ∑ k ∈ Finset.range n, (ρ⁻¹) ^ k := by
        clear hsum_le
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          have hsub0 : m + 1 - m = 1 := by omega
          rw [hsub0, pow_one, pow_zero]
          have hshift : ∑ x ∈ Finset.range m, (ρ⁻¹) ^ (m + 1 - x) =
              ρ⁻¹ * ∑ x ∈ Finset.range m, (ρ⁻¹) ^ (m - x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxm : x ≤ m := (Finset.mem_range.mp hx).le
            have hsub : m + 1 - x = (m - x) + 1 := by omega
            rw [hsub, pow_succ']
          have hshift2 : ∑ x ∈ Finset.range m, (ρ⁻¹) ^ (x + 1) =
              ρ⁻¹ * ∑ x ∈ Finset.range m, (ρ⁻¹) ^ x := by
            simp only [pow_succ', ← Finset.mul_sum]
          rw [hshift, hshift2, ih]
          ring
      rw [hsum_eq]
      have hgeom_le : ∑ k ∈ Finset.range n, (ρ⁻¹) ^ k ≤ 1 / (1 - ρ⁻¹) := by
        have h1 : (1 - ρ⁻¹) * ∑ k ∈ Finset.range n, (ρ⁻¹) ^ k = 1 - (ρ⁻¹) ^ n := by
          clear hsum_le hsum_eq
          induction n with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            ring
        rw [le_div_iff₀' (sub_pos.mpr hinv_lt), h1]
        linarith [pow_nonneg hinv_nn n]
      calc
        ρ⁻¹ * ∑ k ∈ Finset.range n, (ρ⁻¹) ^ k ≤ ρ⁻¹ * (1 / (1 - ρ⁻¹)) :=
          mul_le_mul_of_nonneg_left hgeom_le hinv_nn
        _ = 1 / (ρ - 1) := by
          rw [mul_one_div, div_eq_div_iff (sub_ne_zero.mpr hinv_lt.ne') hρ_sub_pos.ne']
          calc
            ρ⁻¹ * (ρ - 1) = 1 - ρ⁻¹ := by
              rw [mul_sub, inv_mul_cancel₀ hρ_pos.ne', mul_one]
            _ = 1 * (1 - ρ⁻¹) := (one_mul _).symm
    calc
      ∑ j ∈ Finset.range n, H j ≤ ∑ j ∈ Finset.range n, (ρ⁻¹) ^ (n - j) * H n := hsum_le
      _ = (∑ j ∈ Finset.range n, (ρ⁻¹) ^ (n - j)) * H n := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (ρ - 1)) * H n := mul_le_mul_of_nonneg_right hgeom (hH_pos n).le
      _ = H n / (ρ - 1) := by ring
  have hmain_bound : ∀ n, H n * (1 - α / (ρ - 1)) ≤ F (-α) := by
    intro n
    have h1 := negative_iteration_bound ht0 ht_half hF hF0 hF1 n
    have h2 := htail n
    have h3 : α * ∑ j ∈ Finset.range n, H j ≤ α * (H n / (ρ - 1)) :=
      mul_le_mul_of_nonneg_left h2 hα_pos.le
    have h4 : H n * (1 - α / (ρ - 1)) = H n - α * (H n / (ρ - 1)) := by ring
    rw [h4]
    linarith
  have hbern_all : ∀ k : ℕ, 1 + (k : ℝ) * (ρ - 1) ≤ ρ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have hpos : 0 ≤ (k : ℝ) * (ρ - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
      nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (F (-α) / (H 0 * (1 - α / (ρ - 1)) * (ρ - 1)))
  have hbern : 1 + (N : ℝ) * (ρ - 1) ≤ ρ ^ N := hbern_all N
  have hHN : H 0 * (1 + (N : ℝ) * (ρ - 1)) ≤ H N := by
    calc
      H 0 * (1 + (N : ℝ) * (ρ - 1)) ≤ H 0 * ρ ^ N :=
        mul_le_mul_of_nonneg_left hbern hH0_pos.le
      _ = ρ ^ N * H 0 := by ring
      _ ≤ H N := hHpow N
  have hcontra : F (-α) < H N * (1 - α / (ρ - 1)) := by
    have hpos_denom : 0 < H 0 * (1 - α / (ρ - 1)) * (ρ - 1) :=
      mul_pos (mul_pos hH0_pos hcoef_pos) hρ_sub_pos
    have hN' : F (-α) < (N : ℝ) * (H 0 * (1 - α / (ρ - 1)) * (ρ - 1)) :=
      (div_lt_iff₀ hpos_denom).mp hN
    have hpos_lin : 0 < H 0 * (1 - α / (ρ - 1)) := mul_pos hH0_pos hcoef_pos
    calc
      F (-α) < H 0 * (1 - α / (ρ - 1)) * ((N : ℝ) * (ρ - 1)) := by linarith
      _ < H 0 * (1 - α / (ρ - 1)) * (1 + (N : ℝ) * (ρ - 1)) := by nlinarith
      _ = (H 0 * (1 + (N : ℝ) * (ρ - 1))) * (1 - α / (ρ - 1)) := by ring
      _ ≤ H N * (1 - α / (ρ - 1)) := mul_le_mul_of_nonneg_right hHN hcoef_pos.le
  exact hcontra.not_ge (hmain_bound N)

/-- Membership form of `general_criterion` in `tConvexEquivSet`. -/
theorem general_criterion_mem_tConvexEquivSet {t C η : ℝ} (ht0 : 0 < t) (ht_half : t < 1 / 2)
    (hC : 1 - t < C) {ι : Type*} [Fintype ι] {u v μ : ι → ℝ}
    (huv : ∀ i, u i ≤ v i) (hμ : ∀ i, 0 ≤ μ i)
    (hcert : ∀ φ : ℝ → ℝ,
      ∑ i, μ i * jFunctional t φ (u i) (v i) =
        φ (t ^ 2) - (t + C) * φ t + C * t * φ 1 + η * φ 0) :
    t ∈ tConvexEquivSet :=
  ⟨⟨ht0, by linarith⟩, fun _ hf ↦ general_criterion ht0 ht_half hC huv hμ hcert hf⟩

/-! ### Main Theorem at $t = \frac{1}{3}$ and P\'ales's Question -/

/-- Explicit three-term algebraic certificate at $t = \frac{1}{3}$ with $C = \frac{8}{3}$ and
$\eta = \frac{10}{9}$. -/
theorem one_third_certificate (φ : ℝ → ℝ) :
    3 * jFunctional (1 / 3) φ (1 / 9) (4 / 9) +
      2 * jFunctional (1 / 3) φ 0 (2 / 3) +
      (4 / 3) * jFunctional (1 / 3) φ 0 1 =
      φ ((1 / 3 : ℝ) ^ 2) - (1 / 3 + 8 / 3) * φ (1 / 3) +
        (8 / 3) * (1 / 3) * φ 1 + (10 / 9) * φ 0 := by
  simp only [jFunctional_apply]
  have h1 : (1 / 3 : ℝ) * (1 / 9) + (1 - 1 / 3) * (4 / 9) = 1 / 3 := by norm_num
  have h2 : (1 / 3 : ℝ) * 0 + (1 - 1 / 3) * (2 / 3) = 4 / 9 := by norm_num
  have h3 : (1 / 3 : ℝ) * 0 + (1 - 1 / 3) * 1 = 2 / 3 := by norm_num
  have h4 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  rw [h1, h2, h3, h4]
  ring

/-- **Main Theorem.** Fix $t = \frac{1}{3}$. Every non-symmetric
$\frac{1}{3}$-convex function $f : \mathbb{R} \to \mathbb{R}$ is $\frac{1}{3}$-convex. -/
theorem nonSymmTConvex_one_third_imp_tConvex {f : ℝ → ℝ}
    (hf : Real.NonSymmTConvex (1 / 3) f) :
    Real.TConvex (1 / 3) f := by
  let u : Fin 3 → ℝ := ![1 / 9, 0, 0]
  let v : Fin 3 → ℝ := ![4 / 9, 2 / 3, 1]
  let μ : Fin 3 → ℝ := ![3, 2, 4 / 3]
  refine general_criterion (ι := Fin 3) (u := u) (v := v) (μ := μ)
    (C := 8 / 3) (η := 10 / 9) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ hf
  · intro i
    fin_cases i <;> norm_num [u, v]
  · intro i
    fin_cases i <;> norm_num [μ]
  · intro φ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, u, v, μ]
    exact one_third_certificate φ

/-- $\frac{1}{3} \in \mathcal{T}$. -/
theorem one_third_mem_tConvexEquivSet : (1 / 3 : ℝ) ∈ tConvexEquivSet :=
  ⟨by norm_num, fun _ hf ↦ nonSymmTConvex_one_third_imp_tConvex hf⟩

/-- **Negative Resolution of P\'ales's Question.** There does not exist a
non-symmetric $\frac{1}{3}$-convex function $f : \mathbb{R} \to \mathbb{R}$ that fails to be
$\frac{1}{3}$-convex. -/
theorem no_nonSymmTConvex_not_tConvex_one_third :
    ¬ ∃ f : ℝ → ℝ, Real.NonSymmTConvex (1 / 3) f ∧ ¬ Real.TConvex (1 / 3) f := by
  rintro ⟨f, hf, hnot⟩
  exact hnot (nonSymmTConvex_one_third_imp_tConvex hf)

/-- Every non-symmetric $\frac{1}{3}$-convex function $f : \mathbb{R} \to \mathbb{R}$ is
midconvex (`Real.IsMidConvex`). -/
theorem nonSymmTConvex_one_third_imp_isMidConvex {f : ℝ → ℝ}
    (hf : Real.NonSymmTConvex (1 / 3) f) :
    Real.IsMidConvex f :=
  Real.tConvex_one_third_iff_isMidConvex.mp (nonSymmTConvex_one_third_imp_tConvex hf)

/-- **Transcendental Exclusion.** No transcendental number
$t \in (0, 1)$ over $\mathbb{Q}$ belongs to $\mathcal{T}$. -/
theorem transcendental_not_mem_tConvexEquivSet {t : ℝ} (ht : Transcendental ℚ t) :
    t ∉ tConvexEquivSet := by
  rintro ⟨_, hmem⟩
  obtain ⟨f, hf, hnot⟩ := Real.exists_nonSymmTConvex_not_tConvex_of_transcendental ht
  exact hnot (hmem f hf)

end Papers.arxiv_2608_00067
