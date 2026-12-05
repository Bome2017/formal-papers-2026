module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.KusminLandau
public import PaperLib.NumberTheory.ExponentialSum.VanDerCorput

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weyl–van der Corput $A$-Process and Non-Integer Power Phase Bounds

Weyl–van der Corput $A$-process iteration on smooth derivative-scale phases
(`CircleMethod.HasSmoothDerivScale`), yielding the Graham–Kolesnik exponent pairs
$(\frac{1}{4Q - 2}, 1 - \frac{q + 1}{4Q - 2})$ ($Q = 2^q$) and exponential sum bounds for
non-integer power phases $c x^{r_1}$ ($r_1 > 1$, $r_1 \notin \mathbb{N}$), supporting Lemma 3.3
and Lemma 3.4 in Yuchen Ding and Liangxun Li, *On a conjecture
on Romanoff type sumsets* (`arXiv:2606.06118`).

## Main declarations

- `Papers.arxiv_2606_06118.HasSmoothDerivScaleAt`: interior-$C^\infty$ smooth derivative-scale
  condition on $[B, B + h]$ closed under Weyl forward differencing.
- `Papers.arxiv_2606_06118.hasSmoothDerivScaleAt_const_mul_rpow_of_not_nat`: verification of
  `HasSmoothDerivScaleAt` for $x \mapsto c x^{r_1}$ when $r_1 > 1$ is not a natural number.
- `Papers.arxiv_2606_06118.norm_sum_stdExp_le_aProcess`: $q$-fold Weyl–van der Corput $A$-process
  exponential sum bound with exponents $\kappa_q = \frac{1}{4 \cdot 2^q - 2}$ and
  $\lambda_q = 1 - \frac{q + 1}{4 \cdot 2^q - 2}$.

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.3 (`\label{lem-3}`, lines 390–396) and Lemma 3.4 (`\label{lem-4}`, lines 496–504).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_06118

open Finset

section AProcess

/-- Smooth derivative-scale condition on $[B, B + h]$ with $C^\infty$ regularity on an open
neighborhood of every point of $[B, B + h]$. -/
def HasSmoothDerivScaleAt (g : ℝ → ℝ) (B h A : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc B (B + h), ContDiffAt ℝ ⊤ g x) ∧
    ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
      ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
        |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ)))

lemma HasSmoothDerivScaleAt.hasSmoothDerivScale {g : ℝ → ℝ} {B h A : ℝ} {c₁ c₂ : ℕ → ℝ}
    (hg : HasSmoothDerivScaleAt g B h A c₁ c₂) :
    CircleMethod.HasSmoothDerivScale g B h A c₁ c₂ :=
  CircleMethod.hasSmoothDerivScale_iff.mpr ⟨fun x hx ↦ (hg.1 x hx).contDiffWithinAt, hg.2⟩

private lemma contDiffAt_iteratedDeriv_top {g : ℝ → ℝ} {x : ℝ} (hcd : ContDiffAt ℝ ⊤ g x) :
    ∀ j : ℕ, ContDiffAt ℝ ⊤ (iteratedDeriv j g) x
  | 0 => by simpa [iteratedDeriv_zero] using hcd
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact ContDiffAt.derivWithin (m := ⊤) (contDiffAt_iteratedDeriv_top hcd j) (by simp)

private lemma contDiffAt_iteratedDeriv_one {g : ℝ → ℝ} {x : ℝ} (hcd : ContDiffAt ℝ ⊤ g x) (j : ℕ) :
    ContDiffAt ℝ 1 (iteratedDeriv j g) x :=
  (contDiffAt_iteratedDeriv_top hcd j).of_le le_top

private lemma iteratedDeriv_sub_shift (g : ℝ → ℝ) (r : ℝ) :
    ∀ (j : ℕ) (x : ℝ), ContDiffAt ℝ ⊤ g x → ContDiffAt ℝ ⊤ g (x + r) →
      iteratedDeriv j (fun t : ℝ ↦ g (t + r) - g t) x =
        iteratedDeriv j g (x + r) - iteratedDeriv j g x
  | 0, _, _, _ => by simp
  | j + 1, x, hx, hxr => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hcont_add : ContinuousAt (fun t : ℝ ↦ t + r) x :=
      (continuous_id.add continuous_const).continuousAt
    have hev_x : ∀ᶠ t in nhds x, ContDiffAt ℝ ⊤ g t := hx.eventually (by simp)
    have hev_xr : ∀ᶠ t in nhds x, ContDiffAt ℝ ⊤ g (t + r) :=
      hcont_add.preimage_mem_nhds (hxr.eventually (by simp))
    have hev : iteratedDeriv j (fun t : ℝ ↦ g (t + r) - g t) =ᶠ[nhds x]
        fun t : ℝ ↦ iteratedDeriv j g (t + r) - iteratedDeriv j g t := by
      filter_upwards [hev_x, hev_xr] with t ht htr
      exact iteratedDeriv_sub_shift g r j t ht htr
    rw [hev.deriv_eq]
    have hd1 : DifferentiableAt ℝ (iteratedDeriv j g) (x + r) :=
      (contDiffAt_iteratedDeriv_one hxr j).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      (contDiffAt_iteratedDeriv_one hx j).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv j g (t + r))
        (deriv (iteratedDeriv j g) (x + r)) x := by
      have hcomp0 := (hd1.hasDerivAt).comp x ((hasDerivAt_id x).add_const r)
      rw [mul_one] at hcomp0
      exact hcomp0
    exact (hcomp.sub hd2.hasDerivAt).deriv

lemma HasSmoothDerivScaleAt.fwdDiff {g : ℝ → ℝ} {B h A : ℝ} {c₁ c₂ : ℕ → ℝ}
    (hg : HasSmoothDerivScaleAt g B h A c₁ c₂) (hB : 1 ≤ B) (_hA : 0 < A)
    {r : ℕ} (hr : 1 ≤ r) (_hhr : 0 < h - (r : ℝ)) :
    HasSmoothDerivScaleAt (fun x ↦ g (x + (r : ℝ)) - g x) B (h - (r : ℝ))
      ((r : ℝ) * A / B) (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hB_pos : 0 < B := by linarith
  refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · have hx1 : x ∈ Set.Icc B (B + h) := ⟨hx.1, by linarith [hx.2]⟩
    have hx2 : x + (r : ℝ) ∈ Set.Icc B (B + h) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcont_add : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t + (r : ℝ)) x :=
      contDiffAt_id.add contDiffAt_const
    exact ((hg.1 (x + (r : ℝ)) hx2).comp x hcont_add).sub (hg.1 x hx1)
  · obtain ⟨hc1_pos, hc1_le_c2, hd_bd⟩ := hg.2 (j + 1) (by omega)
    refine ⟨hc1_pos, hc1_le_c2, fun x hx ↦ ?_⟩
    have hx1 : x ∈ Set.Icc B (B + h) := ⟨hx.1, by linarith [hx.2]⟩
    have hx2 : x + (r : ℝ) ∈ Set.Icc B (B + h) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [iteratedDeriv_sub_shift g (r : ℝ) j x (hg.1 x hx1) (hg.1 (x + (r : ℝ)) hx2)]
    have hcont_on : ContinuousOn (iteratedDeriv j g) (Set.Icc x (x + (r : ℝ))) := fun t ht ↦
      (contDiffAt_iteratedDeriv_one (hg.1 t ⟨hx.1.trans ht.1, by linarith [ht.2, hx.2]⟩)
        j).continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo x (x + (r : ℝ))) :=
      fun t ht ↦
        ((contDiffAt_iteratedDeriv_one (hg.1 t ⟨hx.1.trans ht.1.le, by linarith [ht.2, hx.2]⟩)
          j).differentiableAt (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv j g)
      (by linarith : x < x + (r : ℝ)) hcont_on hdiff_on
    rw [add_sub_cancel_left, ← iteratedDeriv_succ] at hslope
    have hdiff_eq : iteratedDeriv j g (x + (r : ℝ)) - iteratedDeriv j g x =
        iteratedDeriv (j + 1) g ξ * (r : ℝ) :=
      ((eq_div_iff hr_pos.ne').mp hslope).symm
    have hξ_mem : ξ ∈ Set.Icc B (B + h) := ⟨hx.1.trans hξ.1.le, by linarith [hξ.2, hx.2]⟩
    obtain ⟨hlo, hhi⟩ := hd_bd ξ hξ_mem
    have hscale_eq : ((r : ℝ) * A / B) * B ^ (1 - (j : ℤ)) =
        (r : ℝ) * (A * B ^ (1 - ((j + 1 : ℕ) : ℤ))) := by
      have hzpow : B ^ (1 - ((j + 1 : ℕ) : ℤ)) = B⁻¹ * B ^ (1 - (j : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hB_pos.ne']
        congr 1; push_cast; omega
      rw [hzpow, div_eq_mul_inv]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hr_pos, hscale_eq]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma iteratedDeriv_const_mul_rpow_pos (c r : ℝ) :
    ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ c * t ^ r) x =
        c * (∏ i ∈ Finset.range j, (r - (i : ℝ))) * x ^ (r - (j : ℝ))
  | 0, _, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ c * t ^ r) =ᶠ[nhds x]
        fun t : ℝ ↦ c * (∏ i ∈ Finset.range j, (r - (i : ℝ))) * t ^ (r - (j : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow_pos c r j t ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := r - (j : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]
    ring_nf

lemma hasSmoothDerivScaleAt_const_mul_rpow_of_not_nat {c r B h : ℝ}
    (hr1 : 1 < r) (hr_not_nat : ∀ n : ℕ, r ≠ (n : ℝ)) (hc : c ≠ 0)
    (hB : 1 ≤ B) (_hh1 : 1 ≤ h) (hhB : h ≤ B) :
    HasSmoothDerivScaleAt (fun x ↦ c * x ^ r) B h (|c| * B ^ (r - 1))
      (fun j ↦ (2 : ℝ) ^ (-(r + (j : ℝ))) * ∏ i ∈ Finset.range j, |r - (i : ℝ)|)
      (fun j ↦ (2 : ℝ) ^ r * ∏ i ∈ Finset.range j, |r - (i : ℝ)|) := by
  have hB_pos : 0 < B := by linarith
  refine ⟨fun x hx ↦ contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hB_pos hx.1).ne'), fun j hj ↦ ?_⟩
  have hprod_pos : 0 < ∏ i ∈ Finset.range j, |r - (i : ℝ)| :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hr_not_nat i))
  have hc1_le_c2 :
      (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) ≤
        (2 : ℝ) ^ r * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) :=
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      hprod_pos.le
  refine ⟨by positivity, hc1_le_c2, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
  have hx_le_2B : x ≤ 2 * B := by linarith [hx.2]
  rw [iteratedDeriv_const_mul_rpow_pos c r j x hx_pos, abs_mul, abs_mul, Finset.abs_prod,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    show |c| * B ^ (r - 1) * B ^ (1 - (j : ℤ)) = |c| * B ^ (r - (j : ℝ)) by
      rw [mul_assoc, ← Real.rpow_intCast B (1 - (j : ℤ)), ← Real.rpow_add hB_pos]
      congr 2; push_cast; ring]
  rcases le_or_gt r (j : ℝ) with hrj | hrj
  · have hnonpos : r - (j : ℝ) ≤ 0 := by linarith
    have hx_ge : (2 * B) ^ (r - (j : ℝ)) ≤ x ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hx_le_2B hnonpos
    have hx_le : x ^ (r - (j : ℝ)) ≤ B ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hB_pos hx.1 hnonpos
    have h2B_eq : (2 * B) ^ (r - (j : ℝ)) = (2 : ℝ) ^ (-(r + (j : ℝ))) *
        ((2 : ℝ) ^ (2 * r) * B ^ (r - (j : ℝ))) := by
      rw [Real.mul_rpow zero_le_two hB_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
      congr 2; ring
    have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := Real.one_le_rpow one_le_two (by linarith)
    have h2r_le : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow one_le_two (by linarith)
    refine ⟨?_, ?_⟩
    · have hB_le_2r : B ^ (r - (j : ℝ)) ≤ (2 : ℝ) ^ (2 * r) * B ^ (r - (j : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h2r_ge1 (by positivity : 0 ≤ B ^ (r - (j : ℝ)))
        linarith
      calc (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ)))
          ≤ (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * ((2 : ℝ) ^ (2 * r) * B ^ (r - (j : ℝ)))) := by gcongr
        _ = |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * (2 * B) ^ (r - (j : ℝ)) := by
              rw [h2B_eq]; ring
        _ ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ)) := by gcongr
    · calc |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ))
          ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ)) := by gcongr
        _ ≤ (2 : ℝ) ^ r * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ))) := by
              have : 1 * (|c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ))) ≤
                  (2 : ℝ) ^ r * (|c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ))) :=
                mul_le_mul_of_nonneg_right h2r_le (by positivity)
              linarith
  · have hpos_exp : 0 ≤ r - (j : ℝ) := by linarith
    have hx_ge : B ^ (r - (j : ℝ)) ≤ x ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow hB_pos.le hx.1 hpos_exp
    have hx_le : x ^ (r - (j : ℝ)) ≤ (2 * B) ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow hx_pos.le hx_le_2B hpos_exp
    have h2_le1 : (2 : ℝ) ^ (-(r + (j : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h2B_le : (2 * B) ^ (r - (j : ℝ)) ≤ (2 : ℝ) ^ r * B ^ (r - (j : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hB_pos.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        (by positivity)
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ)))
          ≤ 1 * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * (|c| * B ^ (r - (j : ℝ))) := by gcongr
        _ = |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ)) := by ring
        _ ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ)) := by gcongr
    · calc |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ))
          ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * (2 * B) ^ (r - (j : ℝ)) := by gcongr
        _ ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              ((2 : ℝ) ^ r * B ^ (r - (j : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ r * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ))) := by ring

private lemma norm_sum_stdExp_le_kusmin_small_A_pos_d2 {g : ℝ → ℝ} {B h A : ℝ}
    {c₁ c₂ : ℕ → ℝ} (_hB : 1 ≤ B) (hA : 0 < A)
    (hA_small : c₂ 1 * A ≤ 1 / 4) (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂)
    {M N : ℕ} (hMN : M + 2 < N) (hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h))
    (hd2_pos : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 g x) :
    ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + (1 / c₁ 1) * A⁻¹ := by
  obtain ⟨hc1_1_pos, hc1_le_c2_1, hd1_bd⟩ := hscale.2 1 le_rfl
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hd1_pos_abs : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      c₁ 1 * A ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂ 1 * A := fun x hx ↦ by
    simpa [Nat.cast_one, sub_self, zpow_zero, mul_one] using hd1_bd x (hsub_Icc hx)
  have hd1_cont : ContinuousOn (iteratedDeriv 1 g) (Set.Icc (M : ℝ) (N : ℝ)) := fun x hx ↦
    (contDiffAt_iteratedDeriv_one (hscale.1 x (hsub_Icc hx)) 1).continuousAt.continuousWithinAt
  have hMN_lt : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
  have hd1_sign : (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      c₁ 1 * A ≤ iteratedDeriv 1 g x ∧ iteratedDeriv 1 g x ≤ c₂ 1 * A) ∨
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        -(c₂ 1 * A) ≤ iteratedDeriv 1 g x ∧ iteratedDeriv 1 g x ≤ -(c₁ 1 * A)) := by
    by_cases hM1 : 0 < iteratedDeriv 1 g (M : ℝ)
    · left
      intro x hx
      have hx_pos : 0 < iteratedDeriv 1 g x := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
        · exact hM1
        · by_contra hle; push Not at hle
          obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx_gt.le
            (hd1_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hle, hM1.le⟩
          have := (hd1_pos_abs z ⟨hz.1, hz.2.trans hx.2⟩).1
          rw [hz0, abs_zero] at this; linarith [mul_pos hc1_1_pos hA]
      obtain ⟨hlo, hhi⟩ := hd1_pos_abs x hx
      rw [abs_of_pos hx_pos] at hlo hhi
      exact ⟨hlo, hhi⟩
    · right
      have hM1_neg : iteratedDeriv 1 g (M : ℝ) < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hM1) with hlt | h0
        · exact hlt
        · have := (hd1_pos_abs (M : ℝ) ⟨le_rfl, hMN_lt.le⟩).1
          rw [h0, abs_zero] at this; linarith [mul_pos hc1_1_pos hA]
      intro x hx
      have hx_neg : iteratedDeriv 1 g x < 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
        · exact hM1_neg
        · by_contra hge; push Not at hge
          obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx_gt.le
            (hd1_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hM1_neg.le, hge⟩
          have := (hd1_pos_abs z ⟨hz.1, hz.2.trans hx.2⟩).1
          rw [hz0, abs_zero] at this; linarith [mul_pos hc1_1_pos hA]
      obtain ⟨hlo, hhi⟩ := hd1_pos_abs x hx
      rw [abs_of_neg hx_neg] at hlo hhi
      exact ⟨by linarith, by linarith⟩
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Icc (M : ℝ) (N : ℝ),
        g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = iteratedDeriv 1 g ξ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt
      (fun t ht ↦ (hscale.1 t (hsub_Icc (hsub ht))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ContDiffAt.differentiableAt (hscale.1 t (hsub_Icc (hsub ⟨ht.1.le, ht.2.le⟩)))
        (by simp)).differentiableWithinAt)
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one,
      ← iteratedDeriv_one] at hslope
    exact ⟨ξ, hsub ⟨hξ.1.le, hξ.2.le⟩, hslope.symm⟩
  have hstep_Δ : ∀ n ∈ Finset.Ico (M + 1) (N - 1),
      g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ g ((n + 2 : ℕ) : ℝ) - g ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hsub : Set.Icc (n : ℝ) ((n + 2 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 2 ≤ N by omega))
    have hlt1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hlt2 : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_deriv_eq_slope g hlt1
      (fun t ht ↦ (hscale.1 t (hsub_Icc (hsub ⟨ht.1,
        ht.2.trans (by push_cast; linarith)⟩))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ContDiffAt.differentiableAt (hscale.1 t (hsub_Icc (hsub ⟨ht.1.le,
        ht.2.le.trans (by push_cast; linarith)⟩))) (by simp)).differentiableWithinAt)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_deriv_eq_slope g hlt2
      (fun t ht ↦ (hscale.1 t (hsub_Icc (hsub ⟨hn_le.trans ht.1,
        ht.2⟩))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ContDiffAt.differentiableAt (hscale.1 t (hsub_Icc (hsub ⟨hn_le.trans ht.1.le,
        ht.2.le⟩))) (by simp)).differentiableWithinAt)
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one,
      ← iteratedDeriv_one] at hs₁
    rw [show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, div_one,
      ← iteratedDeriv_one] at hs₂
    have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
    obtain ⟨ζ, hζ, hs_d2⟩ := exists_deriv_eq_slope (iteratedDeriv 1 g) hξ₁_lt_ξ₂
      (fun t ht ↦ (contDiffAt_iteratedDeriv_one
        (hscale.1 t (hsub_Icc (hsub ⟨hξ₁.1.le.trans ht.1, ht.2.trans hξ₂.2.le⟩)))
        1).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((contDiffAt_iteratedDeriv_one
        (hscale.1 t (hsub_Icc (hsub ⟨hξ₁.1.le.trans ht.1.le, ht.2.le.trans hξ₂.2.le⟩)))
        1).differentiableAt (by simp)).differentiableWithinAt)
    rw [← iteratedDeriv_succ] at hs_d2
    have hζ_mem : ζ ∈ Set.Icc (M : ℝ) (N : ℝ) :=
      hsub ⟨hξ₁.1.le.trans hζ.1.le, hζ.2.le.trans hξ₂.2.le⟩
    have hnonneg : 0 ≤ (iteratedDeriv 1 g ξ₂ - iteratedDeriv 1 g ξ₁) / (ξ₂ - ξ₁) := by
      rw [← hs_d2]; exact (hd2_pos ζ hζ_mem).le
    rw [div_nonneg_iff] at hnonneg
    rcases hnonneg with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
      g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) := by
    intro n₁ hn₁ n₂ hn₂ hle
    rw [Finset.mem_Ico] at hn₁ hn₂
    induction n₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
        have hk_mem : k ∈ Finset.Ico (M + 1) (N - 1) :=
          Finset.mem_Ico.mpr ⟨hn₁.1.trans hk, by omega⟩
        exact (ih (by omega)).trans (hstep_Δ k hk_mem)
  have hθ_pos : 0 < c₁ 1 * A := mul_pos hc1_1_pos hA
  have hθ_half : c₁ 1 * A ≤ 1 / 2 := by nlinarith
  have hkl : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + 1 / (c₁ 1 * A) := by
    rcases hd1_sign with hd1_pos | hd1_neg
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl hmono_Δ)
      obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_pos ξ hξ
      rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl hmono_Δ)
      obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_neg ξ hξ
      rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩
  have hinv_eq : 1 / (c₁ 1 * A) = (1 / c₁ 1) * A⁻¹ := by field_simp [hc1_1_pos.ne', hA.ne']
  linarith

private lemma norm_sum_stdExp_le_kusmin_small_A {g : ℝ → ℝ} {B h A : ℝ}
    {c₁ c₂ : ℕ → ℝ} (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hA : 0 < A)
    (hA_small : c₂ 1 * A ≤ 1 / 4) (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
      3 + (1 / c₁ 1) * A⁻¹ := by
  obtain ⟨hc1_1_pos, hc1_le_c2_1, _⟩ := hscale.2 1 le_rfl
  obtain ⟨hc1_2_pos, hc1_le_c2_2, hd2_bd⟩ := hscale.2 2 (by decide)
  have hB_pos : 0 < B := by linarith
  set M₀ : ℕ := ⌊B⌋₊; set N : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc M₀ N).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    calc ‖∑ n ∈ Finset.Ioc M₀ N, CircleMethod.stdExp (g n)‖
        ≤ 3 := ((norm_sum_le _ _).trans_eq (by simp)).trans hcard
      _ ≤ 3 + (1 / c₁ 1) * A⁻¹ := by
          have : 0 ≤ (1 / c₁ 1) * A⁻¹ := by positivity
          linarith
  push Not at hMN
  have hM_ge_B : B ≤ (M : ℝ) := by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hM_ge_B hN_le_Bh
  rw [show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri_M : ‖CircleMethod.stdExp (g M) + ∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [CircleMethod.norm_stdExp])
  have hd2_pos : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < |iteratedDeriv 2 g x| := fun x hx ↦
    lt_of_lt_of_le (mul_pos hc1_2_pos (mul_pos hA (zpow_pos hB_pos _))) (hd2_bd x (hsub_Icc hx)).1
  have hd2_cont : ContinuousOn (iteratedDeriv 2 g) (Set.Icc (M : ℝ) (N : ℝ)) := fun x hx ↦
    (contDiffAt_iteratedDeriv_one (hscale.1 x (hsub_Icc hx)) 2).continuousAt.continuousWithinAt
  have hMN_lt : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
  have hsign : (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 g x) ∨
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), iteratedDeriv 2 g x < 0) := by
    by_cases hM_pos : 0 < iteratedDeriv 2 g (M : ℝ)
    · left
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · exact hM_pos
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have := hd2_pos x hx; rw [h0, abs_zero] at this; linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx_gt.le
            (hd2_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hneg.le, hM_pos.le⟩
          have := hd2_pos z ⟨hz.1, hz.2.trans hx.2⟩; rw [hz0, abs_zero] at this; linarith
    · right
      have hM_neg : iteratedDeriv 2 g (M : ℝ) < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hM_pos) with hlt | h0
        · exact hlt
        · have := hd2_pos (M : ℝ) ⟨le_rfl, hMN_lt.le⟩; rw [h0, abs_zero] at this; linarith
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · exact hM_neg
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with h0 | hpos
        · have := hd2_pos x hx; rw [← h0, abs_zero] at this; linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx_gt.le
            (hd2_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hM_neg.le, hpos.le⟩
          have := hd2_pos z ⟨hz.1, hz.2.trans hx.2⟩; rw [hz0, abs_zero] at this; linarith
  have hkl : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + (1 / c₁ 1) * A⁻¹ := by
    rcases hsign with hp | hneg
    · exact norm_sum_stdExp_le_kusmin_small_A_pos_d2 hB hA hA_small hscale hMN hsub_Icc hp
    · have hneg_scale : HasSmoothDerivScaleAt (-g) B h A c₁ c₂ :=
        ⟨fun x hx ↦ (hscale.1 x hx).neg, fun j hj ↦ by
          obtain ⟨hc1, hc2, hbd⟩ := hscale.2 j hj
          refine ⟨hc1, hc2, fun x hx ↦ ?_⟩
          rw [iteratedDeriv_neg, abs_neg]; exact hbd x hx⟩
      rw [show ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ =
          ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp ((-g) n)‖ by
        rw [← norm_star, star_sum]; congr 1
        exact Finset.sum_congr rfl fun n _ ↦ CircleMethod.star_stdExp (g n)]
      exact norm_sum_stdExp_le_kusmin_small_A_pos_d2 hB hA hA_small hneg_scale hMN hsub_Icc
        fun x hx ↦ by
          rw [iteratedDeriv_neg]; linarith [hneg x hx]
  linarith

private lemma aProcess_offDiag_term {ε C_ih κ lam B h A : ℝ} {c₁ c₂ : ℕ → ℝ} {g : ℝ → ℝ}
    (hC_ih_pos : 0 < C_ih) (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂)
    (h_ih : ∀ {B' h' A' : ℝ} {g' : ℝ → ℝ},
      1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
        HasSmoothDerivScaleAt g' B' h' A' (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) →
          ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, CircleMethod.stdExp (g' n)‖ ≤
            C_ih * (A' ^ κ * B' ^ (lam + ε) + A'⁻¹))
    {r : ℕ} (hr1 : 1 ≤ r) :
    ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), CircleMethod.stdExp (g (m + r) - g m)‖ ≤
      C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ + ε)) + (B / A) * (r : ℝ)⁻¹) +
        if r = ⌊h⌋₊ then 1 else 0 := by
  have hB_pos : 0 < B := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  by_cases hhr : h - (r : ℝ) < 1
  · by_cases hr_eq : r = ⌊h⌋₊
    · rw [ite_eq_left hr_eq]
      have hcard1 : (Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r)).card ≤ 1 := by
        rw [Nat.card_Ioc]
        by_contra hgt; push Not at hgt
        have h1 : (⌊B⌋₊ + 2 + r : ℝ) ≤ (⌊B + h⌋₊ : ℝ) := by
          exact_mod_cast (show ⌊B⌋₊ + 2 + r ≤ ⌊B + h⌋₊ by omega)
        have h2 : B < (⌊B⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one B
        have h3 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
        linarith
      have hnorm_le1 :
          ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), CircleMethod.stdExp (g (m + r) - g m)‖ ≤ 1 := by
        calc ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), CircleMethod.stdExp (g (m + r) - g m)‖
            ≤ ∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), ‖CircleMethod.stdExp (g (m + r) - g m)‖ :=
              norm_sum_le _ _
          _ = ((Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r)).card : ℝ) := by simp [CircleMethod.norm_stdExp]
          _ ≤ 1 := by exact_mod_cast hcard1
      have hnonneg :
          0 ≤ C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ + ε)) + (B / A) * (r : ℝ)⁻¹) := by
        positivity
      linarith
    · have hr_gt : ⌊h⌋₊ < r := by
        have hle : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (by linarith)
        have : (⌊h⌋₊ : ℝ) < (r : ℝ) + 1 := by linarith
        have : ⌊h⌋₊ < r + 1 := by exact_mod_cast this
        omega
      have hempty : Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r) = ∅ := by
        rw [Finset.Ioc_eq_empty_iff, not_lt]
        by_contra hlt; push Not at hlt
        have h1 : (⌊B⌋₊ + 1 + r : ℝ) ≤ (⌊B + h⌋₊ : ℝ) := by
          exact_mod_cast (show ⌊B⌋₊ + 1 + r ≤ ⌊B + h⌋₊ by omega)
        have h2 : B < (⌊B⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one B
        have h3 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
        have h4 : h < (⌊h⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one h
        have h5 : ((⌊h⌋₊ + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_gt
        push_cast at h5; linarith
      rw [hempty, Finset.sum_empty, norm_zero]
      split_ifs; positivity
  · push Not at hhr
    have hfl_eq : ⌊B + h⌋₊ - r = ⌊B + (h - (r : ℝ))⌋₊ := by
      rw [show B + (h - (r : ℝ)) = (B + h) - (r : ℝ) by ring, Nat.floor_sub_natCast]
    rw [hfl_eq]
    have hih_r := h_ih hB hhr (by linarith) (by positivity)
      (hscale.fwdDiff hB hA hr1 (by linarith))
    have hpow_eq : ((r : ℝ) * A / B) ^ κ * B ^ (lam + ε) =
        (r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ + ε)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hr_pos.le hA.le, Real.inv_rpow hB_pos.le]
      calc (r : ℝ) ^ κ * A ^ κ * (B ^ κ)⁻¹ * B ^ (lam + ε)
          = (r : ℝ) ^ κ * (A ^ κ * (B ^ (-κ) * B ^ (lam + ε))) := by
              rw [Real.rpow_neg hB_pos.le]; ring
        _ = (r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ + ε)) := by
              rw [← Real.rpow_add hB_pos]; congr 3; ring
    have hinv_eq : ((r : ℝ) * A / B)⁻¹ = (B / A) * (r : ℝ)⁻¹ := by
      field_simp [hr_pos.ne', hA.ne', hB_pos.ne']
    rw [hpow_eq, hinv_eq] at hih_r
    have h0_le : 0 ≤ (if r = ⌊h⌋₊ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith

private lemma inv_le_rpow_sub_rpow {η : ℝ} (hη_pos : 0 < η) (hη_le_half : η ≤ 1 / 2)
    (r : ℕ) (hr1 : 1 ≤ r) :
    (r : ℝ)⁻¹ ≤ (2 / η) * (((r + 1 : ℕ) : ℝ) ^ η - (r : ℝ) ^ η) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  let u : ℝ := (r : ℝ)⁻¹
  have hu_nn : 0 ≤ u := by positivity
  have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ hr_ge1
  let t : ℝ := u / (1 + u)
  have ht_nn : 0 ≤ t := by positivity
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp [t]; rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hu_half_le_t : u / 2 ≤ t := by
    dsimp [t]; rw [div_le_div_iff₀ two_pos (by linarith)]; nlinarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hη_pos.le (by linarith : 0 ≤ 1 - η)
    (by linarith : 0 ≤ 1 - t) zero_le_one (by ring : η + (1 - η) = 1)
  rw [Real.one_rpow, mul_one] at hgm
  have hrpow_η : (1 - t) ^ η ≤ 1 - η * t := by linarith
  have h1u_inv : 1 - t = (1 + u)⁻¹ := by
    dsimp [t]; field_simp [show 1 + u ≠ 0 by linarith]; ring
  rw [h1u_inv, Real.inv_rpow (by linarith)] at hrpow_η
  have h1u_ge1 : (1 : ℝ) ≤ (1 + u) ^ η := Real.one_le_rpow (by linarith) hη_pos.le
  have hmul1 : (1 : ℝ) ≤ (1 + u) ^ η * (1 - η * t) := by
    calc (1 : ℝ) = (1 + u) ^ η * ((1 + u) ^ η)⁻¹ :=
          (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (1 + u) ^ η * (1 - η * t) :=
          mul_le_mul_of_nonneg_left hrpow_η (by positivity)
  have h1u_diff : (η / 2) * u ≤ (1 + u) ^ η - 1 := by
    have hηt_nn : 0 ≤ η * t := mul_nonneg hη_pos.le ht_nn
    have : (1 + u) ^ η * (1 - η * t) ≤ (1 + u) ^ η - η * t := by nlinarith
    nlinarith
  have hnext : ((r + 1 : ℕ) : ℝ) ^ η - (r : ℝ) ^ η =
      (r : ℝ) ^ η * ((1 + u) ^ η - 1) := by
    have h1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) * (1 + u) := by
      dsimp [u]; push_cast; field_simp [hr_pos.ne']
    rw [h1, Real.mul_rpow hr_pos.le (by linarith)]
    ring
  have hrη_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ η := Real.one_le_rpow hr_ge1 hη_pos.le
  rw [hnext, div_mul_eq_mul_div, le_div_iff₀ hη_pos]
  have : (η / 2) * u ≤ (r : ℝ) ^ η * ((1 + u) ^ η - 1) := by nlinarith
  dsimp [u] at this; linarith

private lemma aProcess_huge_A_sq_bound {A B κ lam κ' lam' ε : ℝ}
    (hB : 1 ≤ B) (hA : 0 < A) (hε : 0 < ε)
    (hκ_pos : 0 < κ)
    (hκ_step : 2 * κ' = κ / (1 + κ)) (hlam_step : 2 * lam' = (κ + lam + 1) / (1 + κ))
    (hA_huge : B ^ ((1 + κ - lam) / κ) ≤ A) :
    B ^ 2 ≤ (A ^ κ' * B ^ (lam' + ε)) ^ 2 := by
  have hB_pos : 0 < B := by linarith
  have hA_pow : B ^ (1 + κ - lam) ≤ A ^ κ := by
    calc B ^ (1 + κ - lam) = (B ^ ((1 + κ - lam) / κ)) ^ κ := by
          rw [← Real.rpow_mul hB_pos.le, div_mul_cancel₀ _ hκ_pos.ne']
      _ ≤ A ^ κ := Real.rpow_le_rpow (by positivity) hA_huge hκ_pos.le
  have hstep1 : B ^ (2 * (1 + κ)) ≤ (A ^ κ' * B ^ lam') ^ (2 * (1 + κ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le,
      show κ' * (2 * (1 + κ)) = (2 * κ') * (1 + κ) by ring,
      show lam' * (2 * (1 + κ)) = (2 * lam') * (1 + κ) by ring,
      hκ_step, hlam_step,
      div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
    calc B ^ (2 * (1 + κ))
        = B ^ (1 + κ - lam) * B ^ (κ + lam + 1) := by
          rw [← Real.rpow_add hB_pos]; congr 2; ring
      _ ≤ A ^ κ * B ^ (κ + lam + 1) :=
          mul_le_mul_of_nonneg_right hA_pow (by positivity)
  have hstep2 : B ^ 2 ≤ (A ^ κ' * B ^ lam') ^ 2 := by
    have hexp2 : 2 * (1 + κ) * (1 / (1 + κ)) = (2 : ℝ) := by
      field_simp [show 1 + κ ≠ 0 by positivity]
    have hAB_nn : 0 ≤ A ^ κ' * B ^ lam' :=
      mul_nonneg (Real.rpow_nonneg hA.le κ') (Real.rpow_nonneg hB_pos.le lam')
    have hpow_B : (B ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) = B ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hB_pos.le, hexp2]
    have hpow_AB : ((A ^ κ' * B ^ lam') ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) =
        (A ^ κ' * B ^ lam') ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hAB_nn, hexp2]
    have hrpow_le : (B ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) ≤
        ((A ^ κ' * B ^ lam') ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le (2 * (1 + κ))) hstep1
        (div_nonneg zero_le_one (by linarith))
    rw [hpow_B, hpow_AB] at hrpow_le
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast] at hrpow_le
  have hBlam_le : B ^ lam' ≤ B ^ (lam' + ε) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  exact hstep2.trans
    (pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hA.le κ') (Real.rpow_nonneg hB_pos.le lam'))
      (mul_le_mul_of_nonneg_left hBlam_le (Real.rpow_nonneg hA.le κ')) 2)

private lemma norm_sum_stdExp_le_aProcess_medium_A
    {ε C_ih κ lam κ' lam' η K_A C_sq B h A : ℝ} {c₁ c₂ : ℕ → ℝ} {g : ℝ → ℝ}
    (hC_ih_pos : 0 < C_ih) (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂)
    (h_ih : ∀ {B' h' A' : ℝ} {g' : ℝ → ℝ},
      1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
        HasSmoothDerivScaleAt g' B' h' A' (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) →
          ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, CircleMethod.stdExp (g' n)‖ ≤
            C_ih * (A' ^ κ * B' ^ (lam + ε) + A'⁻¹))
    (hκ_pos : 0 < κ) (hκ'_pos : 0 < κ')
    (hκ_step : 2 * κ' = κ / (1 + κ)) (hlam_step : 2 * lam' = (κ + lam + 1) / (1 + κ))
    (hη_pos : 0 < η) (hη_le_half : η ≤ 1 / 2) (hη_le_eps : η ≤ ε / 2)
    (hKA_ge1 : 1 ≤ K_A) (hA_inv_le : A⁻¹ ≤ K_A)
    (hC_sq_def : C_sq = (3 + 1 / c₁ 1) ^ 2 + 24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η))
    (hlam_nn : 0 ≤ lam) (h1kl_pos : 0 < 1 + κ - lam)
    (hA_huge : A < B ^ ((1 + κ - lam) / κ)) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
      (C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) := by
  have hB_pos : 0 < B := by linarith
  have hε : 0 < ε := by linarith
  obtain ⟨hc1_1_pos, _, _⟩ := hscale.2 1 le_rfl
  have h2lam'_ge1 : 1 ≤ 2 * lam' := by
    rw [hlam_step, one_le_div (by positivity)]; linarith
  have h2κ'_le1 : 2 * κ' ≤ 1 := by
    rw [hκ_step, div_le_one (by positivity)]; linarith
  set M₁ : ℕ := ⌊B⌋₊
  set M₂ : ℕ := ⌊B + h⌋₊
  have hM_diff_le : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * B := by
    have hM₂_le : (M₂ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have hsub : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast Nat.sub_le M₂ M₁
    linarith
  have h1_le_KA_A : 1 ≤ K_A * A ^ (2 * κ') := by
    have hKA_inv_le : K_A⁻¹ ≤ A := (inv_le_comm₀ (by positivity) hA).mpr hA_inv_le
    have h1 : 1 ≤ (K_A * A) ^ (2 * κ') :=
      Real.one_le_rpow ((inv_le_iff_one_le_mul₀' (by positivity)).mp hKA_inv_le) (by positivity)
    rw [Real.mul_rpow (by positivity) hA.le] at h1
    have hKA_pow : K_A ^ (2 * κ') ≤ K_A := by
      calc K_A ^ (2 * κ') ≤ K_A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKA_ge1 h2κ'_le1
        _ = K_A := Real.rpow_one K_A
    exact h1.trans (mul_le_mul_of_nonneg_right hKA_pow (by positivity))
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = (B ^ (1 + κ - lam) * A ^ (-κ)) ^ (1 / (1 + κ)) := ⟨_, rfl⟩
  have hT_pos : 0 < T := by rw [hT_def]; positivity
  have hT_gt1 : 1 < T := by
    rw [hT_def]
    refine Real.one_lt_rpow ?_ (by positivity)
    have hA_lt : A ^ κ < B ^ (1 + κ - lam) := by
      calc A ^ κ < (B ^ ((1 + κ - lam) / κ)) ^ κ :=
            Real.rpow_lt_rpow hA.le hA_huge hκ_pos
        _ = B ^ (1 + κ - lam) := by
            rw [← Real.rpow_mul hB_pos.le, div_mul_cancel₀ _ hκ_pos.ne']
    rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, one_lt_div (by positivity)]
    exact hA_lt
  have hT_pow : T ^ (1 + κ) = B ^ (1 + κ - lam) * A ^ (-κ) := by
    rw [hT_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  have hB2_div_T : B ^ 2 / T = A ^ (2 * κ') * B ^ (2 * lam') := by
    have hT_inv : T⁻¹ = B ^ (-((1 + κ - lam) / (1 + κ))) * A ^ (κ / (1 + κ)) := by
      rw [hT_def, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
      congr 2 <;> ring
    rw [div_eq_mul_inv, hT_inv, ← Real.rpow_natCast B 2, Nat.cast_ofNat,
      hκ_step, hlam_step]
    calc B ^ (2 : ℝ) * (B ^ (-((1 + κ - lam) / (1 + κ))) * A ^ (κ / (1 + κ)))
        = A ^ (κ / (1 + κ)) * (B ^ (2 : ℝ) * B ^ (-((1 + κ - lam) / (1 + κ)))) := by ring
      _ = A ^ (κ / (1 + κ)) * B ^ ((κ + lam + 1) / (1 + κ)) := by
          rw [← Real.rpow_add hB_pos]
          congr 2; field_simp [show 1 + κ ≠ 0 by positivity]; ring
  set H : ℕ := ⌊T⌋₊
  have hH_ge1 : 1 ≤ H := Nat.le_floor (by exact_mod_cast hT_gt1.le)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
  have hH_le_T : (H : ℝ) ≤ T := Nat.floor_le (by positivity)
  have hT_lt_2H : T < 2 * (H : ℝ) := by
    have hH_real1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
    have : T < (H : ℝ) + 1 := Nat.lt_floor_add_one T
    linarith
  have hw := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
    (M₁ := M₁) (M₂ := M₂) (ξ := fun m ↦ CircleMethod.stdExp (g m)) hH_ge1
  simp only [Nat.cast_add] at hw
  have hratio_le : (((M₂ - M₁ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) ≤ 4 * B / T + 1 := by
    rw [add_div, div_self hH_pos.ne', add_le_add_iff_right]
    calc ((M₂ - M₁ : ℕ) : ℝ) / (H : ℝ) ≤ (2 * B) / (H : ℝ) :=
          div_le_div_of_nonneg_right hM_diff_le hH_pos.le
      _ ≤ (4 * B) / T := by
          rw [div_le_div_iff₀ hH_pos hT_pos]
          calc (2 * B) * T ≤ (2 * B) * (2 * (H : ℝ)) :=
                mul_le_mul_of_nonneg_left hT_lt_2H.le (by positivity)
            _ = (4 * B) * (H : ℝ) := by ring
  have hB_le_KA : B ≤ K_A * (A ^ (2 * κ') * B ^ (2 * lam')) := by
    have hB_pow : B ≤ B ^ (2 * lam') := by
      calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
        _ ≤ B ^ (2 * lam') := Real.rpow_le_rpow_of_exponent_le hB h2lam'_ge1
    calc B = 1 * B := (one_mul B).symm
      _ ≤ (K_A * A ^ (2 * κ')) * B ^ (2 * lam') :=
          mul_le_mul h1_le_KA_A hB_pow hB_pos.le (by positivity)
      _ = K_A * (A ^ (2 * κ') * B ^ (2 * lam')) := by ring
  have hoff_term : ∀ r ∈ Finset.Ico 1 H,
      ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ ≤
        C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ + ε)) + (B / A) * (r : ℝ)⁻¹) +
          if r = ⌊h⌋₊ then 1 else 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    exact aProcess_offDiag_term hC_ih_pos hB hh1 hhB hA hscale h_ih hr.1
  have hoff_sum1 : (∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ) ≤ B ^ (1 + κ - lam) * A ^ (-κ) := by
    calc (∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ)
        ≤ ∑ _r ∈ Finset.Ico 1 H, T ^ κ := Finset.sum_le_sum fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          exact Real.rpow_le_rpow (Nat.cast_nonneg r)
            ((Nat.cast_le.mpr hr.2.le).trans hH_le_T) hκ_pos.le
      _ = ((H - 1 : ℕ) : ℝ) * T ^ κ := by simp [Nat.card_Ico]
      _ ≤ T * T ^ κ := by
          have : ((H - 1 : ℕ) : ℝ) ≤ T :=
            (Nat.cast_le.mpr (Nat.sub_le H 1)).trans hH_le_T
          gcongr
      _ = T ^ (1 : ℝ) * T ^ κ := by rw [Real.rpow_one]
      _ = T ^ (1 + κ) := (Real.rpow_add hT_pos 1 κ).symm
      _ = B ^ (1 + κ - lam) * A ^ (-κ) := hT_pow
  have hoff_sum2 : (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹) ≤ (2 / η) * T ^ η := by
    have hstep_rpow : ∀ r : ℕ, 1 ≤ r →
        (r : ℝ)⁻¹ ≤ (2 / η) * (((r + 1 : ℕ) : ℝ) ^ η - (r : ℝ) ^ η) :=
      inv_le_rpow_sub_rpow hη_pos hη_le_half
    have htel : ∀ n : ℕ, 1 ≤ n →
        (∑ r ∈ Finset.Ico 1 n, (r : ℝ)⁻¹) ≤ (2 / η) * (n : ℝ) ^ η := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
          simp only [Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty, Nat.cast_one,
            Real.one_rpow, mul_one]
          positivity
      | succ k hk ihk =>
          rw [Finset.sum_Ico_succ_top hk]
          have hstep := hstep_rpow k hk
          linarith
    calc (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹)
        ≤ (2 / η) * (H : ℝ) ^ η := htel H hH_ge1
      _ ≤ (2 / η) * T ^ η :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH_pos.le hH_le_T hη_pos.le) (by positivity)
  have hdiag : (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2) ≤ 2 * B := by
    calc (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2)
        = ((M₂ - M₁ : ℕ) : ℝ) := by simp [CircleMethod.norm_stdExp, Nat.card_Ioc]
      _ ≤ 2 * B := hM_diff_le
  have hoff_total :
      (∑ r ∈ Finset.Ico 1 H,
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) ≤
        (C_ih + 1) * B ^ (1 + ε) + C_ih * ((2 / η) * (B / A) * T ^ η) := by
    have hsum_ite1 : (∑ r ∈ Finset.Ico 1 H, if r = ⌊h⌋₊ then (1 : ℝ) else 0) ≤ B ^ (1 + ε) := by
      have h1 : (∑ r ∈ Finset.Ico 1 H, if r = ⌊h⌋₊ then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num
      exact h1.trans (Real.one_le_rpow hB (by positivity))
    calc (∑ r ∈ Finset.Ico 1 H,
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖)
        ≤ ∑ r ∈ Finset.Ico 1 H,
            (C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ + ε)) + (B / A) * (r : ℝ)⁻¹) +
              if r = ⌊h⌋₊ then 1 else 0) :=
          Finset.sum_le_sum hoff_term
      _ = C_ih * ((∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ) * (A ^ κ * B ^ (lam - κ + ε)) +
            (B / A) * (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹)) +
            (∑ r ∈ Finset.Ico 1 H, if r = ⌊h⌋₊ then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C_ih * ((B ^ (1 + κ - lam) * A ^ (-κ)) * (A ^ κ * B ^ (lam - κ + ε)) +
            (B / A) * ((2 / η) * T ^ η)) + B ^ (1 + ε) := by gcongr
      _ = (C_ih + 1) * B ^ (1 + ε) + C_ih * ((2 / η) * (B / A) * T ^ η) := by
          have hA_cancel : A ^ (-κ) * A ^ κ = 1 := by
            rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
          have hB_comb : B ^ (1 + κ - lam) * B ^ (lam - κ + ε) = B ^ (1 + ε) := by
            rw [← Real.rpow_add hB_pos]; congr 1; ring
          calc C_ih * (B ^ (1 + κ - lam) * A ^ (-κ) * (A ^ κ * B ^ (lam - κ + ε)) +
                B / A * ((2 / η) * T ^ η)) + B ^ (1 + ε)
              = C_ih * ((B ^ (1 + κ - lam) * B ^ (lam - κ + ε)) * (A ^ (-κ) * A ^ κ) +
                  (2 / η) * (B / A) * T ^ η) + B ^ (1 + ε) := by ring
            _ = (C_ih + 1) * B ^ (1 + ε) + C_ih * ((2 / η) * (B / A) * T ^ η) := by
                rw [hB_comb, hA_cancel]; ring
  obtain ⟨Y, hY_def⟩ : ∃ Y : ℝ, Y = A ^ (2 * κ') * B ^ (2 * (lam' + ε)) := ⟨_, rfl⟩
  have hY_eq : Y = (A ^ κ' * B ^ (lam' + ε)) ^ 2 := by
    rw [hY_def, mul_pow, ← Real.rpow_natCast (_ ^ κ') 2, ← Real.rpow_natCast (_ ^ (lam' + ε)) 2,
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le, Nat.cast_ofNat]
    congr 2 <;> ring
  have hB2_div_T_le_Y : B ^ 2 / T ≤ Y := by
    rw [hB2_div_T, hY_def]
    have hBlam_le : B ^ (2 * lam') ≤ B ^ (2 * (lam' + ε)) :=
      Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    gcongr
  have hB_le_KAY : B ≤ K_A * Y := by
    refine hB_le_KA.trans ?_
    rw [hY_def]
    have hBlam_le : B ^ (2 * lam') ≤ B ^ (2 * (lam' + ε)) :=
      Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    gcongr
  have hB1eps_div_T_le_Y : (B / T) * B ^ (1 + ε) ≤ Y := by
    calc (B / T) * B ^ (1 + ε) = (B ^ 2 / T) * B ^ ε := by
          rw [Real.rpow_add hB_pos 1 ε, Real.rpow_one, div_mul_eq_mul_div, ← mul_assoc, ← sq,
            mul_div_right_comm]
      _ = A ^ (2 * κ') * (B ^ (2 * lam') * B ^ ε) := by rw [hB2_div_T]; ring
      _ ≤ Y := by
          rw [hY_def, ← Real.rpow_add hB_pos]
          have hBlam_le : B ^ (2 * lam' + ε) ≤ B ^ (2 * (lam' + ε)) :=
            Real.rpow_le_rpow_of_exponent_le hB (by linarith)
          exact mul_le_mul_of_nonneg_left hBlam_le (by positivity)
  have hB1eps_le_KAY : B ^ (1 + ε) ≤ K_A * Y := by
    have hB1_le : B ≤ B ^ (2 * lam') := by
      calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
        _ ≤ B ^ (2 * lam') := Real.rpow_le_rpow_of_exponent_le hB h2lam'_ge1
    calc B ^ (1 + ε) = B * B ^ ε := by
          rw [Real.rpow_add hB_pos 1 ε, Real.rpow_one]
      _ ≤ (K_A * A ^ (2 * κ') * B ^ (2 * lam')) * B ^ ε := by
          have hB_le' : B ≤ K_A * A ^ (2 * κ') * B ^ (2 * lam') := by linarith [hB_le_KA]
          exact mul_le_mul_of_nonneg_right hB_le' (by positivity)
      _ = K_A * (A ^ (2 * κ') * (B ^ (2 * lam') * B ^ ε)) := by ring
      _ ≤ K_A * Y := by
          rw [hY_def, ← Real.rpow_add hB_pos]
          have hBlam_le : B ^ (2 * lam' + ε) ≤ B ^ (2 * (lam' + ε)) :=
            Real.rpow_le_rpow_of_exponent_le hB (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hBlam_le (by positivity)) (by positivity)
  have hA_eta_term : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 →
      A⁻¹ * T ^ (θ - 1) ≤ K_A ^ 3 * (A ^ (2 * κ') * B ^ ((θ - 1) * ((1 + κ - lam) / (1 + κ)))) := by
    intro θ hθ0 hθ2
    have hT_rpow : T ^ (θ - 1) =
        B ^ ((θ - 1) * ((1 + κ - lam) / (1 + κ))) * A ^ ((1 - θ) * (2 * κ')) := by
      rw [hT_def, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le, hκ_step]
      congr 2
      · field_simp [show 1 + κ ≠ 0 by positivity]
      · ring
    rw [hT_rpow, ← Real.rpow_neg_one A]
    have hA_comb : A ^ (-1 : ℝ) * A ^ ((1 - θ) * (2 * κ')) =
        (A⁻¹) ^ (1 + θ * (2 * κ')) * A ^ (2 * κ') := by
      rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le,
        ← Real.rpow_add hA (-1 : ℝ), ← Real.rpow_add hA (-(1 + θ * (2 * κ')))]
      congr 1; ring
    have hexp_le3 : 1 + θ * (2 * κ') ≤ 3 := by
      have hθ_mul : θ * (2 * κ') ≤ 2 * 1 := mul_le_mul hθ2 h2κ'_le1 (by positivity) zero_le_two
      linarith
    have hKA3 : (A⁻¹) ^ (1 + θ * (2 * κ')) ≤ K_A ^ 3 := by
      calc (A⁻¹) ^ (1 + θ * (2 * κ')) ≤ K_A ^ (1 + θ * (2 * κ')) :=
            Real.rpow_le_rpow (by positivity) hA_inv_le (by positivity)
        _ ≤ K_A ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKA_ge1 hexp_le3
        _ = K_A ^ 3 := Real.rpow_natCast K_A 3
    calc A ^ (-1 : ℝ) * (B ^ ((θ - 1) * ((1 + κ - lam) / (1 + κ))) * A ^ ((1 - θ) * (2 * κ')))
        = ((A⁻¹) ^ (1 + θ * (2 * κ')) * A ^ (2 * κ')) *
            B ^ ((θ - 1) * ((1 + κ - lam) / (1 + κ))) := by rw [← hA_comb]; ring
      _ ≤ (K_A ^ 3 * A ^ (2 * κ')) * B ^ ((θ - 1) * ((1 + κ - lam) / (1 + κ))) := by gcongr
      _ = K_A ^ 3 * (A ^ (2 * κ') * B ^ ((θ - 1) * ((1 + κ - lam) / (1 + κ)))) := by ring
  have hT_eta1_le : (B / T) * ((B / A) * T ^ η) ≤ K_A ^ 3 * Y := by
    have h1 : (B / T) * ((B / A) * T ^ η) = B ^ 2 * (A⁻¹ * T ^ (η - 1)) := by
      have hT_split : T ^ (η - 1) = T ^ η * T⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hT_pos, Real.rpow_neg_one]
      rw [hT_split]; ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left
      (hA_eta_term η hη_pos.le (by linarith)) (by positivity)).trans ?_
    have hB_exp : B ^ 2 * B ^ ((η - 1) * ((1 + κ - lam) / (1 + κ))) ≤ B ^ (2 * (lam' + ε)) := by
      rw [← Real.rpow_natCast B 2, Nat.cast_ofNat, ← Real.rpow_add hB_pos]
      refine Real.rpow_le_rpow_of_exponent_le hB ?_
      have hfrac_le1 : (1 + κ - lam) / (1 + κ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2lam_id : 2 - (1 + κ - lam) / (1 + κ) = 2 * lam' := by
        rw [hlam_step]; field_simp [show 1 + κ ≠ 0 by positivity]; ring
      have hη_mul : η * ((1 + κ - lam) / (1 + κ)) ≤ 2 * ε := by
        calc η * ((1 + κ - lam) / (1 + κ)) ≤ (ε / 2) * 1 :=
              mul_le_mul hη_le_eps hfrac_le1 (by positivity) (by positivity)
          _ ≤ 2 * ε := by linarith
      linarith
    calc B ^ 2 * (K_A ^ 3 * (A ^ (2 * κ') * B ^ ((η - 1) * ((1 + κ - lam) / (1 + κ)))))
        = K_A ^ 3 * (A ^ (2 * κ') * (B ^ 2 * B ^ ((η - 1) * ((1 + κ - lam) / (1 + κ))))) := by
            ring
      _ ≤ K_A ^ 3 * Y := by
          rw [hY_def]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB_exp (by positivity)) (by positivity)
  have hT_eta2_le : 1 * ((B / A) * T ^ η) ≤ K_A ^ 3 * Y := by
    have h1 : 1 * ((B / A) * T ^ η) = B * (A⁻¹ * T ^ ((η + 1) - 1)) := by
      rw [add_sub_cancel_right]; ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left
      (hA_eta_term (η + 1) (by linarith) (by linarith)) hB_pos.le).trans ?_
    have hB_exp : B * B ^ (((η + 1) - 1) * ((1 + κ - lam) / (1 + κ))) ≤ B ^ (2 * (lam' + ε)) := by
      rw [show B * B ^ (((η + 1) - 1) * ((1 + κ - lam) / (1 + κ))) =
        B ^ (1 : ℝ) * B ^ (((η + 1) - 1) * ((1 + κ - lam) / (1 + κ))) by rw [Real.rpow_one],
        ← Real.rpow_add hB_pos]
      refine Real.rpow_le_rpow_of_exponent_le hB ?_
      have hfrac_le1 : (1 + κ - lam) / (1 + κ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hη_mul : ((η + 1) - 1) * ((1 + κ - lam) / (1 + κ)) ≤ 2 * ε := by
        rw [add_sub_cancel_right]
        calc η * ((1 + κ - lam) / (1 + κ)) ≤ (ε / 2) * 1 :=
              mul_le_mul hη_le_eps hfrac_le1 (by positivity) (by positivity)
          _ ≤ 2 * ε := by linarith
      linarith
    calc B * (K_A ^ 3 * (A ^ (2 * κ') * B ^ (((η + 1) - 1) * ((1 + κ - lam) / (1 + κ)))))
        = K_A ^ 3 * (A ^ (2 * κ') * (B * B ^ (((η + 1) - 1) * ((1 + κ - lam) / (1 + κ))))) := by
            ring
      _ ≤ K_A ^ 3 * Y := by
          rw [hY_def]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB_exp (by positivity)) (by positivity)
  have hKA_le_KA3 : K_A ≤ K_A ^ 3 := by
    calc K_A = K_A ^ 1 := (pow_one K_A).symm
      _ ≤ K_A ^ 3 := pow_le_pow_right₀ hKA_ge1 (by decide)
  have hmain_sq : ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2 ≤
      (24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η)) * Y := by
    have hoff_re_le :
        (∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
          (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
            CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re) ≤
        ∑ r ∈ Finset.Ico 1 H,
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hr_le : (r : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hr.2.le
      have hwt_nn : 0 ≤ 1 - (r : ℝ) / (H : ℝ) := sub_nonneg.mpr ((div_le_one hH_pos).mpr hr_le)
      have hwt_le1 : 1 - (r : ℝ) / (H : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      have hre_le :
          (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
            CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re ≤
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ := by
        have hsum_eq :
            ∑ m ∈ Finset.Ioc M₁ (M₂ - r),
              CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m)) =
            ∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← sub_eq_add_neg]
        rw [hsum_eq]
        exact Complex.re_le_norm _
      calc (1 - (r : ℝ) / (H : ℝ)) *
            (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
              CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re
          ≤ (1 - (r : ℝ) / (H : ℝ)) *
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ :=
            mul_le_mul_of_nonneg_left hre_le hwt_nn
        _ ≤ 1 * ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ :=
            mul_le_mul_of_nonneg_right hwt_le1 (norm_nonneg _)
        _ = ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ := one_mul _
    have hw_factored : ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2 ≤
        (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
          (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
            2 * ∑ r ∈ Finset.Ico 1 H,
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) := by
      have hcoeff_nn : 0 ≤ 2 * ((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ) := by positivity
      calc ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2
          ≤ (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
              ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
              (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
                ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
                  (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
                    CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re := hw
        _ ≤ (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
              ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
              (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
                ∑ r ∈ Finset.Ico 1 H,
                  ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hoff_re_le hcoeff_nn)
        _ = (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
              (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
                2 * ∑ r ∈ Finset.Ico 1 H,
                  ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) := by
            ring
    have hinner : (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
          2 * ∑ r ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) ≤
        2 * B + 2 * ((C_ih + 1) * B ^ (1 + ε) + C_ih * ((2 / η) * (B / A) * T ^ η)) :=
      add_le_add hdiag (mul_le_mul_of_nonneg_left hoff_total two_pos.le)
    calc ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2
        ≤ (4 * B / T + 1) *
            (2 * B + 2 * ((C_ih + 1) * B ^ (1 + ε) + C_ih * ((2 / η) * (B / A) * T ^ η))) :=
          hw_factored.trans (mul_le_mul hratio_le hinner (by positivity) (by positivity))
      _ = 8 * (B ^ 2 / T) + 2 * B + 8 * (C_ih + 1) * ((B / T) * B ^ (1 + ε)) +
            2 * (C_ih + 1) * B ^ (1 + ε) + (16 * C_ih / η) * ((B / T) * ((B / A) * T ^ η)) +
            (4 * C_ih / η) * (1 * ((B / A) * T ^ η)) := by ring
      _ ≤ 8 * Y + 2 * (K_A * Y) + 8 * (C_ih + 1) * Y + 2 * (C_ih + 1) * (K_A * Y) +
            (16 * C_ih / η) * (K_A ^ 3 * Y) + (4 * C_ih / η) * (K_A ^ 3 * Y) := by
          have h1 : 8 * (B ^ 2 / T) ≤ 8 * Y := by linarith
          have h2 : 2 * B ≤ 2 * (K_A * Y) := by linarith
          have h3 : 8 * (C_ih + 1) * ((B / T) * B ^ (1 + ε)) ≤ 8 * (C_ih + 1) * Y :=
            mul_le_mul_of_nonneg_left hB1eps_div_T_le_Y (by positivity)
          have h4 : 2 * (C_ih + 1) * B ^ (1 + ε) ≤ 2 * (C_ih + 1) * (K_A * Y) :=
            mul_le_mul_of_nonneg_left hB1eps_le_KAY (by positivity)
          have h5 : (16 * C_ih / η) * ((B / T) * ((B / A) * T ^ η)) ≤
              (16 * C_ih / η) * (K_A ^ 3 * Y) :=
            mul_le_mul_of_nonneg_left hT_eta1_le (by positivity)
          have h6 : (4 * C_ih / η) * (1 * ((B / A) * T ^ η)) ≤
              (4 * C_ih / η) * (K_A ^ 3 * Y) :=
            mul_le_mul_of_nonneg_left hT_eta2_le (by positivity)
          linarith
      _ ≤ (24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η)) * Y := by
          have hY_nn : 0 ≤ Y := by rw [hY_def]; positivity
          have h1_le_KA3 : 1 ≤ K_A ^ 3 := le_trans hKA_ge1 hKA_le_KA3
          have h_coeff : 8 + 2 * K_A + 8 * (C_ih + 1) + 2 * (C_ih + 1) * K_A +
              (16 * C_ih / η) * K_A ^ 3 + (4 * C_ih / η) * K_A ^ 3 ≤
              24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η) := by
            have hdiv_eq : (16 * C_ih / η) * K_A ^ 3 + (4 * C_ih / η) * K_A ^ 3 =
                20 * C_ih * K_A ^ 3 * (1 / η) := by ring
            have h10 : 8 * C_ih + 2 * C_ih * K_A ≤ 24 * C_ih * K_A ^ 3 := by
              have h8 : 8 * C_ih ≤ 8 * (C_ih * K_A ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_right hC_ih_pos.le h1_le_KA3) (by norm_num)
              have h2 : 2 * (C_ih * K_A) ≤ 2 * (C_ih * K_A ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hKA_le_KA3 hC_ih_pos.le) (by norm_num)
              linarith
            have h20 : 20 * C_ih * K_A ^ 3 * (1 / η) ≤ 24 * C_ih * K_A ^ 3 * (1 / η) := by
              have : 0 ≤ C_ih * K_A ^ 3 * (1 / η) := by positivity
              linarith
            have h2KA : 2 * K_A ≤ 2 * K_A ^ 3 := by linarith
            linarith [show (C_ih + 1) * K_A = C_ih * K_A + K_A by ring,
              show 24 * C_ih * K_A ^ 3 * (1 + 1 / η) =
                24 * C_ih * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 / η) by ring]
          calc 8 * Y + 2 * (K_A * Y) + 8 * (C_ih + 1) * Y + 2 * (C_ih + 1) * (K_A * Y) +
                (16 * C_ih / η) * (K_A ^ 3 * Y) + (4 * C_ih / η) * (K_A ^ 3 * Y)
              = (8 + 2 * K_A + 8 * (C_ih + 1) + 2 * (C_ih + 1) * K_A +
                  (16 * C_ih / η) * K_A ^ 3 + (4 * C_ih / η) * K_A ^ 3) * Y := by ring
            _ ≤ (24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η)) * Y :=
                mul_le_mul_of_nonneg_right h_coeff hY_nn
  have h6_le : 24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η) ≤ C_sq + 1 := by
    rw [hC_sq_def]; linarith [sq_nonneg (3 + 1 / c₁ 1)]
  have h2 : 1 ≤ C_sq + 1 := by
    have hKA3 : (1 : ℝ) ≤ K_A ^ 3 := one_le_pow₀ hKA_ge1
    have h1_le_24 : (1 : ℝ) ≤ 24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η) := by
      linarith [show 0 ≤ 24 * C_ih * K_A ^ 3 * (1 + 1 / η) by positivity]
    exact h1_le_24.trans h6_le
  have hCsq1_nn : 0 ≤ C_sq + 1 := by linarith
  suffices hsq_final : ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g n)‖ ^ 2 ≤
      ((C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹)) ^ 2 by
    exact (abs_le_of_sq_le_sq' hsq_final (mul_nonneg hCsq1_nn (by positivity))).2
  have hC_le : 24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η) ≤ (C_sq + 1) ^ 2 := by
    have hsq : C_sq + 1 ≤ (C_sq + 1) * (C_sq + 1) :=
      le_mul_of_one_le_left hCsq1_nn h2
    linarith [show (C_sq + 1) ^ 2 = (C_sq + 1) * (C_sq + 1) by ring]
  have hY_sum : Y ≤ (A ^ κ' * B ^ (lam' + ε) + A⁻¹) ^ 2 := by
    rw [hY_eq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [inv_nonneg.mpr hA.le]) 2
  calc ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g n)‖ ^ 2
      ≤ (24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η)) * Y := hmain_sq
    _ ≤ (C_sq + 1) ^ 2 * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) ^ 2 :=
        mul_le_mul hC_le hY_sum (by rw [hY_def]; positivity) (sq_nonneg (C_sq + 1))
    _ = ((C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹)) ^ 2 := (mul_pow _ _ 2).symm

private lemma norm_sum_stdExp_le_aProcess_succ (q : ℕ) {ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℕ → ℝ)
    (h_ih_raw : ∀ (c₁' c₂' : ℕ → ℝ), ∃ C : ℝ, 0 < C ∧ ∀ {B h A : ℝ} {g : ℝ → ℝ},
      1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasSmoothDerivScaleAt g B h A c₁' c₂' →
        ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
          C * (A ^ (1 / (4 * (2 : ℝ) ^ q - 2)) *
            B ^ (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2) + ε) + A⁻¹)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B h A : ℝ} {g : ℝ → ℝ},
      1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasSmoothDerivScaleAt g B h A c₁ c₂ →
        ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
          C * (A ^ (1 / (4 * (2 : ℝ) ^ (q + 1) - 2)) *
            B ^ (1 - (((q + 1 : ℕ) : ℝ) + 1) / (4 * (2 : ℝ) ^ (q + 1) - 2) + ε) + A⁻¹) := by
  obtain ⟨C_ih, hC_ih_pos, h_ih⟩ := h_ih_raw
    (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1))
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = (2 : ℝ) ^ q := ⟨_, rfl⟩
  have hQ_ge1 : 1 ≤ Q := by rw [hQ_def]; exact one_le_pow₀ one_le_two
  have h4Q_pos : 0 < 4 * Q - 2 := by linarith
  obtain ⟨Q', hQ'_def⟩ : ∃ Q' : ℝ, Q' = (2 : ℝ) ^ (q + 1) := ⟨_, rfl⟩
  have hQ'_ge1 : 1 ≤ Q' := by rw [hQ'_def]; exact one_le_pow₀ one_le_two
  have h4Q'_pos : 0 < 4 * Q' - 2 := by linarith
  have hQ'_eq : Q' = 2 * Q := by rw [hQ'_def, hQ_def, pow_succ']
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = 1 / (4 * Q - 2) := ⟨_, rfl⟩
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = 1 - ((q : ℝ) + 1) / (4 * Q - 2) := ⟨_, rfl⟩
  obtain ⟨κ', hκ'_def⟩ : ∃ κ' : ℝ, κ' = 1 / (4 * Q' - 2) := ⟨_, rfl⟩
  obtain ⟨lam', hlam'_def⟩ : ∃ lam' : ℝ, lam' = 1 - (((q + 1 : ℕ) : ℝ) + 1) / (4 * Q' - 2) :=
    ⟨_, rfl⟩
  rw [← hQ_def, ← hκ_def, ← hlam_def] at h_ih
  have hκ_pos : 0 < κ := by rw [hκ_def]; exact div_pos zero_lt_one h4Q_pos
  have hκ'_pos : 0 < κ' := by rw [hκ'_def]; exact div_pos zero_lt_one h4Q'_pos
  have hq_le_Q : (q : ℝ) + 1 ≤ 2 * Q := by
    have h1 : (q + 1 : ℝ) ≤ 2 ^ (q + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := q + 1)).le
    rw [hQ_def]; rw [pow_succ'] at h1; linarith
  have hlam_nn : 0 ≤ lam := by
    rw [hlam_def, sub_nonneg, div_le_one h4Q_pos]; linarith
  have h1kl_pos : 0 < 1 + κ - lam := by
    have h_id : 1 + κ - lam = ((q : ℝ) + 2) / (4 * Q - 2) := by rw [hκ_def, hlam_def]; ring
    rw [h_id]; exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) q]) h4Q_pos
  have hκ_step : 2 * κ' = κ / (1 + κ) := by
    rw [hκ'_def, hκ_def, hQ'_eq]
    have h1 : 4 * (2 * Q) - 2 ≠ 0 := by linarith
    have h2 : 4 * Q - 2 ≠ 0 := by linarith
    have h3 : 4 * Q - 1 ≠ 0 := by linarith
    have h4 : 1 + 1 / (4 * Q - 2) ≠ 0 := by positivity
    field_simp; ring
  have hlam_step : 2 * lam' = (κ + lam + 1) / (1 + κ) := by
    rw [hlam'_def, hκ_def, hlam_def, hQ'_eq]
    have h1 : 4 * (2 * Q) - 2 ≠ 0 := by linarith
    have h2 : 4 * Q - 2 ≠ 0 := by linarith
    have h3 : 4 * Q - 1 ≠ 0 := by linarith
    have h4 : 1 + 1 / (4 * Q - 2) ≠ 0 := by positivity
    push_cast; field_simp; ring
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (ε / 2) (1 / 2) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min (by linarith) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := by rw [hη_def]; exact min_le_right _ _
  have hη_le_eps : η ≤ ε / 2 := by rw [hη_def]; exact min_le_left _ _
  obtain ⟨K_A, hKA_def⟩ : ∃ K_A : ℝ, K_A = |4 * c₂ 1| + 1 := ⟨_, rfl⟩
  have hKA_ge1 : 1 ≤ K_A := by rw [hKA_def]; linarith [abs_nonneg (4 * c₂ 1)]
  obtain ⟨C_sq, hC_sq_def⟩ : ∃ C_sq : ℝ,
      C_sq = (3 + 1 / c₁ 1) ^ 2 + 24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η) := ⟨_, rfl⟩
  refine ⟨C_sq + 1, by
    have : 0 ≤ C_sq := by rw [hC_sq_def]; positivity
    linarith, fun {B h A g} hB hh1 hhB hA hscale ↦ ?_⟩
  rw [← hQ'_def, ← hκ'_def, ← hlam'_def]
  have hB_pos : 0 < B := by linarith
  obtain ⟨hc1_1_pos, hc1_le_c2_1, _⟩ := hscale.2 1 le_rfl
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hC_sq_nonneg : 0 ≤ C_sq := by rw [hC_sq_def]; positivity
  have h2lam'_ge1 : 1 ≤ 2 * lam' := by
    rw [hlam_step, one_le_div (by positivity)]; linarith
  have h2κ'_le1 : 2 * κ' ≤ 1 := by
    rw [hκ_step, div_le_one (by positivity)]; linarith
  by_cases hA_small : c₂ 1 * A ≤ 1 / 4
  · have hks := norm_sum_stdExp_le_kusmin_small_A hB hh1 hA hA_small hscale
    have hK_le : 3 + 1 / c₁ 1 ≤ C_sq + 1 := by
      have h1 : 3 + 1 / c₁ 1 ≤ (3 + 1 / c₁ 1) ^ 2 := by
        have : 1 ≤ 3 + 1 / c₁ 1 := by linarith [show 0 ≤ 1 / c₁ 1 by positivity]
        nlinarith
      have h2 : (3 + 1 / c₁ 1) ^ 2 ≤ C_sq := by
        rw [hC_sq_def]
        linarith [show 0 ≤ 24 * K_A ^ 3 + 24 * C_ih * K_A ^ 3 * (1 + 1 / η) by positivity]
      linarith
    rcases le_or_gt A 1 with hA_le1 | hA_gt1
    · have h1_le_Ainv : 1 ≤ A⁻¹ := (one_le_inv₀ hA).mpr hA_le1
      have h3_le : 3 ≤ 3 * A⁻¹ := by linarith
      calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
          ≤ 3 + (1 / c₁ 1) * A⁻¹ := hks
        _ ≤ (3 + 1 / c₁ 1) * A⁻¹ := by
            linarith [show (3 + 1 / c₁ 1) * A⁻¹ = 3 * A⁻¹ + (1 / c₁ 1) * A⁻¹ by ring]
        _ ≤ (C_sq + 1) * A⁻¹ := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ ≤ (C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) := by
            have hprod_nn : 0 ≤ (C_sq + 1) * (A ^ κ' * B ^ (lam' + ε)) := by positivity
            linarith [show (C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) =
              (C_sq + 1) * (A ^ κ' * B ^ (lam' + ε)) + (C_sq + 1) * A⁻¹ by ring]
    · have h1_le_prod : 1 ≤ A ^ κ' * B ^ (lam' + ε) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA_gt1.le hκ'_pos.le)
          (Real.one_le_rpow hB (by linarith))
      have hstep_gt : 3 + (1 / c₁ 1) * A⁻¹ ≤
          (3 + 1 / c₁ 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) := by
        have h1 : 0 ≤ (1 / c₁ 1) * (A ^ κ' * B ^ (lam' + ε)) := by positivity
        have h2 : 0 ≤ 3 * A⁻¹ := by positivity
        have h3 : 3 ≤ 3 * (A ^ κ' * B ^ (lam' + ε)) := by linarith
        linarith [show (3 + 1 / c₁ 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) =
          3 * (A ^ κ' * B ^ (lam' + ε)) + (1 / c₁ 1) * (A ^ κ' * B ^ (lam' + ε)) +
            3 * A⁻¹ + (1 / c₁ 1) * A⁻¹ by ring]
      calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
          ≤ 3 + (1 / c₁ 1) * A⁻¹ := hks
        _ ≤ (3 + 1 / c₁ 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) := hstep_gt
        _ ≤ (C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
  push Not at hA_small
  have hA_inv_le : A⁻¹ ≤ K_A := by
    have h1 : (4 * c₂ 1)⁻¹ < A :=
      (inv_lt_iff_one_lt_mul₀' (by positivity)).mpr (by linarith)
    have h2 : A⁻¹ ≤ 4 * c₂ 1 := by
      rw [inv_le_comm₀ hA (by positivity)]; linarith
    rw [hKA_def]; linarith [le_abs_self (4 * c₂ 1)]
  set M₁ : ℕ := ⌊B⌋₊
  set M₂ : ℕ := ⌊B + h⌋₊
  have hM_diff_le : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * B := by
    have hM₂_le : (M₂ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have hsub : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast Nat.sub_le M₂ M₁
    linarith
  have h1_le_KA_A : 1 ≤ K_A * A ^ (2 * κ') := by
    have hKA_inv_le : K_A⁻¹ ≤ A := (inv_le_comm₀ (by positivity) hA).mpr hA_inv_le
    have h1 : 1 ≤ (K_A * A) ^ (2 * κ') :=
      Real.one_le_rpow ((inv_le_iff_one_le_mul₀' (by positivity)).mp hKA_inv_le) (by positivity)
    rw [Real.mul_rpow (by positivity) hA.le] at h1
    have hKA_pow : K_A ^ (2 * κ') ≤ K_A := by
      calc K_A ^ (2 * κ') ≤ K_A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKA_ge1 h2κ'_le1
        _ = K_A := Real.rpow_one K_A
    exact h1.trans (mul_le_mul_of_nonneg_right hKA_pow (by positivity))
  by_cases hA_huge : B ^ ((1 + κ - lam) / κ) ≤ A
  · have hw := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
      (M₁ := M₁) (M₂ := M₂) (ξ := fun m ↦ CircleMethod.stdExp (g m)) (H := 1) le_rfl
    simp only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, div_one] at hw
    have hdiag : (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2) ≤ 2 * B := by
      calc (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2)
          = ((M₂ - M₁ : ℕ) : ℝ) := by simp [CircleMethod.norm_stdExp, Nat.card_Ioc]
        _ ≤ 2 * B := hM_diff_le
    have hB_sq_le : B ^ 2 ≤ (A ^ κ' * B ^ (lam' + ε)) ^ 2 :=
      aProcess_huge_A_sq_bound hB hA hε hκ_pos hκ_step hlam_step hA_huge
    have hsq_le : ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g n)‖ ^ 2 ≤
        ((C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹)) ^ 2 := by
      calc ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g n)‖ ^ 2
          ≤ (((M₂ - M₁ : ℕ) : ℝ) + 1) * (2 * B) :=
            hw.trans (mul_le_mul_of_nonneg_left hdiag (by positivity))
        _ ≤ (3 * B) * (2 * B) := by
            have : ((M₂ - M₁ : ℕ) : ℝ) + 1 ≤ 3 * B := by linarith
            gcongr
        _ = 6 * B ^ 2 := by ring
        _ ≤ (C_sq + 1) ^ 2 * (A ^ κ' * B ^ (lam' + ε) + A⁻¹) ^ 2 := by
            have h6_le : (6 : ℝ) ≤ C_sq + 1 := by
              rw [hC_sq_def]
              linarith [show 0 ≤ (3 + 1 / c₁ 1) ^ 2 +
                24 * C_ih * K_A ^ 3 * (1 + 1 / η) by positivity,
                show (1 : ℝ) ≤ K_A ^ 3 by exact one_le_pow₀ hKA_ge1]
            have hC6 : (6 : ℝ) ≤ (C_sq + 1) ^ 2 :=
              (by norm_num : (6 : ℝ) ≤ 6 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h6_le 2)
            have hsum_le : (A ^ κ' * B ^ (lam' + ε)) ^ 2 ≤
                (A ^ κ' * B ^ (lam' + ε) + A⁻¹) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith [inv_nonneg.mpr hA.le]) 2
            exact mul_le_mul hC6 (hB_sq_le.trans hsum_le) (by positivity) (by positivity)
        _ = ((C_sq + 1) * (A ^ κ' * B ^ (lam' + ε) + A⁻¹)) ^ 2 := (mul_pow _ _ 2).symm
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  push Not at hA_huge
  dsimp only [M₁, M₂]
  exact norm_sum_stdExp_le_aProcess_medium_A hC_ih_pos hB hh1 hhB hA hscale h_ih
    hκ_pos hκ'_pos hκ_step hlam_step hη_pos hη_le_half hη_le_eps hKA_ge1 hA_inv_le hC_sq_def
    hlam_nn h1kl_pos hA_huge

/-- **$q$-fold Weyl–van der Corput $A$-process bound**: for every $q \in \mathbb{N}$ ($Q = 2^q$),
$\varepsilon > 0$, and derivative-scale functions $c_1, c_2$, there exists $C > 0$ such that for
all $B \ge 1$, $1 \le h \le B$, $A > 0$, and $g$ satisfying `HasSmoothDerivScaleAt g B h A c₁ c₂`,
$$\Bigl|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\Bigr| \le
  C \bigl(A^{\kappa_q} B^{\lambda_q + \varepsilon} + A^{-1}\bigr),$$
where $\kappa_q = \frac{1}{4 \cdot 2^q - 2}$ and $\lambda_q = 1 - \frac{q + 1}{4 \cdot 2^q - 2}$. -/
theorem norm_sum_stdExp_le_aProcess (q : ℕ) (ε : ℝ) (hε : 0 < ε) (c₁ c₂ : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B h A : ℝ} {g : ℝ → ℝ},
      1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasSmoothDerivScaleAt g B h A c₁ c₂ →
        ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
          C * (A ^ (1 / (4 * (2 : ℝ) ^ q - 2)) *
            B ^ (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2) + ε) + A⁻¹) := by
  induction q generalizing c₁ c₂ with
  | zero =>
    let C₀ : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
    refine ⟨|C₀| + 1, by positivity, fun {B h A g} hB hh1 hhB hA hscale ↦ ?_⟩
    have hbase := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale hB hh1 hhB hA
      hscale.hasSmoothDerivScale
    have hpow_le : B ^ (1 / 2 : ℝ) ≤
        B ^ (1 - (((0 : ℕ) : ℝ) + 1) / (4 * (2 : ℝ) ^ 0 - 2) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hB (by norm_num; linarith)
    have hkap_eq : (1 : ℝ) / (4 * (2 : ℝ) ^ 0 - 2) = 1 / 2 := by norm_num
    rw [hkap_eq]
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
        ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := hbase
      _ ≤ (|C₀| + 1) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) :=
          mul_le_mul_of_nonneg_right ((le_abs_self C₀).trans (by linarith)) (by positivity)
      _ ≤ (|C₀| + 1) * (A ^ (1 / 2 : ℝ) *
            B ^ (1 - (((0 : ℕ) : ℝ) + 1) / (4 * (2 : ℝ) ^ 0 - 2) + ε) + A⁻¹) := by gcongr
  | succ q h_ih_raw => exact norm_sum_stdExp_le_aProcess_succ q hε c₁ c₂ h_ih_raw

end AProcess

end Papers.arxiv_2606_06118
