module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth flat-endpoint ramps and parameter rectangle loops

Smooth flat-endpoint step functions `smoothRamp` and multi-lap parameter rectangle loops
`rectLoopA`, `rectLoopC`, `rectLoop` used in the transverse shift construction of Section 3.1 of
*Single Lie Brackets on Closed Manifolds* (Zeyu Zeng, `arXiv:2609.05958`).

## Main declarations

* `Papers.«arxiv-2609.05958».VectorField.smoothRamp`: smooth step from `0` on `(-∞, a]` to `1` on
  `[b, ∞)` (`a < b`).
* `Papers.«arxiv-2609.05958».VectorField.rectLoopA`,
  `Papers.«arxiv-2609.05958».VectorField.rectLoopC`,
  `Papers.«arxiv-2609.05958».VectorField.rectLoop`: smooth closed loop in `[t₀, t₁]` traversing
  the boundary of `[0, α] × [0, 1]` counterclockwise `N` times, equal to `(0, 0)` near
  `(-∞, t₀]` and `[t₁, ∞)`.

## Source correspondence

* Section 3.1, Lemma 3.1 (`\label{lem:kick}`) of `main.tex`
  (lines 230–252).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2609_05958

namespace VectorField

/-! ### Smooth flat-endpoint step -/

/-- A smooth step equal to `0` on `(-∞, a]` and `1` on `[b, ∞)` for `a < b`. -/
def smoothRamp (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))
/-- Definitional expansion of `VectorField.smoothRamp`. -/
theorem smoothRamp_def (a b t : ℝ) :
    smoothRamp a b t = Real.smoothTransition ((t - a) / (b - a)) := by rw [smoothRamp]
/-- `VectorField.smoothRamp a b` is infinitely differentiable on `ℝ`. -/
theorem contDiff_smoothRamp (a b : ℝ) : ContDiff ℝ ∞ (smoothRamp a b) := by
  rw [show smoothRamp a b = fun t ↦ Real.smoothTransition ((t - a) / (b - a)) from rfl]
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
/-- `VectorField.smoothRamp a b` equals `0` on `(-∞, a]` when `a < b`. -/
theorem smoothRamp_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : smoothRamp a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hab).le)
/-- `VectorField.smoothRamp a b` equals `1` on `[b, ∞)` when `a < b`. -/
theorem smoothRamp_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : smoothRamp a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))
/-- `VectorField.smoothRamp` is nonnegative everywhere. -/
theorem smoothRamp_nonneg (a b t : ℝ) : 0 ≤ smoothRamp a b t := Real.smoothTransition.nonneg _
/-- `VectorField.smoothRamp` is at most `1` everywhere. -/
theorem smoothRamp_le_one (a b t : ℝ) : smoothRamp a b t ≤ 1 := Real.smoothTransition.le_one _
/-- `VectorField.smoothRamp` takes values in `[0, 1]`. -/
theorem smoothRamp_mem_Icc (a b t : ℝ) : smoothRamp a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothRamp_nonneg a b t, smoothRamp_le_one a b t⟩
/-- `VectorField.smoothRamp a b` is monotone when `a < b`. -/
theorem monotone_smoothRamp {a b : ℝ} (hab : a < b) : Monotone (smoothRamp a b) :=
  fun _ _ hst ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hst a) (sub_pos.2 hab).le)
/-- `VectorField.smoothRamp a b` has zero derivative on `(-∞, a)` when `a < b`. -/
theorem deriv_smoothRamp_of_lt {a b t : ℝ} (hab : a < b) (ht : t < a) :
    deriv (smoothRamp a b) t = 0 := by
  have hev : smoothRamp a b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ smoothRamp_of_le hab hs.le
  rw [hev.deriv_eq, deriv_const]
/-- `VectorField.smoothRamp a b` has zero derivative on `(b, ∞)` when `a < b`. -/
theorem deriv_smoothRamp_of_gt {a b t : ℝ} (hab : a < b) (ht : b < t) :
    deriv (smoothRamp a b) t = 0 := by
  have hev : smoothRamp a b =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ smoothRamp_of_ge hab hs.le
  rw [hev.deriv_eq, deriv_const]
/-- `VectorField.smoothRamp a b` has nonnegative derivative everywhere when `a < b`. -/
theorem deriv_smoothRamp_nonneg {a b t : ℝ} (hab : a < b) : 0 ≤ deriv (smoothRamp a b) t :=
  (monotone_smoothRamp hab).deriv_nonneg

/-! ### Smooth parameter rectangle loop -/
private def lapA (α s : ℝ) : ℝ :=
  α * (smoothRamp (1 / 4) (3 / 4) s - smoothRamp (9 / 4) (11 / 4) s)
private def lapC (s : ℝ) : ℝ := smoothRamp (5 / 4) (7 / 4) s - smoothRamp (13 / 4) (15 / 4) s
private theorem lapA_zero_le {α s : ℝ} (hs : s ≤ 1 / 4) : lapA α s = 0 := by
  rw [lapA, smoothRamp_of_le (by norm_num : (1 / 4 : ℝ) < 3 / 4) hs,
    smoothRamp_of_le (by norm_num : (9 / 4 : ℝ) < 11 / 4) (by linarith), sub_self, mul_zero]
private theorem lapA_zero_ge {α s : ℝ} (hs : 11 / 4 ≤ s) : lapA α s = 0 := by
  rw [lapA, smoothRamp_of_ge (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by linarith),
    smoothRamp_of_ge (by norm_num : (9 / 4 : ℝ) < 11 / 4) hs, sub_self, mul_zero]
private theorem lapC_zero_le {s : ℝ} (hs : s ≤ 5 / 4) : lapC s = 0 := by
  rw [lapC, smoothRamp_of_le (by norm_num : (5 / 4 : ℝ) < 7 / 4) hs,
    smoothRamp_of_le (by norm_num : (13 / 4 : ℝ) < 15 / 4) (by linarith), sub_self]
private theorem lapC_zero_ge {s : ℝ} (hs : 15 / 4 ≤ s) : lapC s = 0 := by
  rw [lapC, smoothRamp_of_ge (by norm_num : (5 / 4 : ℝ) < 7 / 4) (by linarith),
    smoothRamp_of_ge (by norm_num : (13 / 4 : ℝ) < 15 / 4) hs, sub_self]
private theorem lapA_mem_Icc {α s : ℝ} (hα : 0 ≤ α) : lapA α s ∈ Icc (0 : ℝ) α := by
  have h1 : smoothRamp (9 / 4) (11 / 4) s ≤ smoothRamp (1 / 4) (3 / 4) s := by
    rcases le_or_gt s (9 / 4) with hs | hs
    · rw [smoothRamp_of_le (by norm_num : (9 / 4 : ℝ) < 11 / 4) hs]; exact smoothRamp_nonneg _ _ _
    · rw [smoothRamp_of_ge (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by linarith)]
      exact smoothRamp_le_one _ _ _
  have h2 : smoothRamp (1 / 4) (3 / 4) s - smoothRamp (9 / 4) (11 / 4) s ≤ 1 := by
    linarith [smoothRamp_le_one (1 / 4) (3 / 4) s, smoothRamp_nonneg (9 / 4) (11 / 4) s]
  rw [lapA]; exact ⟨mul_nonneg hα (sub_nonneg.2 h1),
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hα⟩
private theorem lapC_mem_Icc (s : ℝ) : lapC s ∈ Icc (0 : ℝ) 1 := by
  have h1 : smoothRamp (13 / 4) (15 / 4) s ≤ smoothRamp (5 / 4) (7 / 4) s := by
    rcases le_or_gt s (13 / 4) with hs | hs
    · rw [smoothRamp_of_le (by norm_num : (13 / 4 : ℝ) < 15 / 4) hs]; exact smoothRamp_nonneg _ _ _
    · rw [smoothRamp_of_ge (by norm_num : (5 / 4 : ℝ) < 7 / 4) (by linarith)]
      exact smoothRamp_le_one _ _ _
  have h2 : lapC s ≤ 1 := by
    dsimp [lapC]
    linarith [smoothRamp_le_one (5 / 4) (7 / 4) s, smoothRamp_nonneg (13 / 4) (15 / 4) s]
  exact ⟨sub_nonneg.2 h1, h2⟩
private theorem lap_mem_boundary (α s : ℝ) :
    lapA α s = 0 ∨ lapA α s = α ∨ lapC s = 0 ∨ lapC s = 1 := by
  rcases le_or_gt s (5 / 4) with h1 | h1
  · exact Or.inr (Or.inr (Or.inl (lapC_zero_le h1)))
  · rcases le_or_gt s (9 / 4) with h2 | h2
    · right; left; rw [lapA, smoothRamp_of_ge (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by linarith),
        smoothRamp_of_le (by norm_num : (9 / 4 : ℝ) < 11 / 4) h2, sub_zero, mul_one]
    · rcases le_or_gt s (13 / 4) with h3 | h3
      · right; right; right
        rw [lapC, smoothRamp_of_ge (by norm_num : (5 / 4 : ℝ) < 7 / 4) (by linarith),
          smoothRamp_of_le (by norm_num : (13 / 4 : ℝ) < 15 / 4) h3, sub_zero]
      · exact Or.inl (lapA_zero_ge (by linarith))
private def lapCoord (t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) : ℝ := (N : ℝ) * (t - t₀) / (t₁ - t₀)
/-- First coordinate `A(t)` of the smooth `N`-turn counterclockwise loop around `[0, α] × [0, 1]`
supported in `(t₀, t₁)`. -/
def rectLoopA (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, lapA α (4 * (lapCoord t₀ t₁ N t - k))
/-- Second coordinate `C(t)` of the smooth `N`-turn counterclockwise loop around `[0, α] × [0, 1]`
supported in `(t₀, t₁)`. -/
def rectLoopC (t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, lapC (4 * (lapCoord t₀ t₁ N t - k))
/-- Smooth closed loop `(A(t), C(t))` in `[t₀, t₁]` traversing the boundary of `[0, α] × [0, 1]`
counterclockwise `N` times, constant `(0, 0)` near `(-∞, t₀]` and `[t₁, ∞)`. -/
def rectLoop (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) : ℝ × ℝ := (rectLoopA α t₀ t₁ N t, rectLoopC t₀ t₁ N t)
/-- Definitional expansion of `VectorField.rectLoop`. -/
theorem rectLoop_def (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) :
    rectLoop α t₀ t₁ N t = (rectLoopA α t₀ t₁ N t, rectLoopC t₀ t₁ N t) := by rw [rectLoop]
/-- First component of `VectorField.rectLoop`. -/
@[simp, grind =]
theorem rectLoop_fst (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) :
    (rectLoop α t₀ t₁ N t).1 = rectLoopA α t₀ t₁ N t := by rw [rectLoop_def]
/-- Second component of `VectorField.rectLoop`. -/
@[simp, grind =]
theorem rectLoop_snd (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) :
    (rectLoop α t₀ t₁ N t).2 = rectLoopC t₀ t₁ N t := by rw [rectLoop_def]
private theorem contDiff_lapCoord (t₀ t₁ : ℝ) (N : ℕ) : ContDiff ℝ ∞ (lapCoord t₀ t₁ N) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (t₁ - t₀)
/-- `VectorField.rectLoopA` is infinitely differentiable on `ℝ`. -/
theorem contDiff_rectLoopA (α t₀ t₁ : ℝ) (N : ℕ) : ContDiff ℝ ∞ (rectLoopA α t₀ t₁ N) := by
  rw [show rectLoopA α t₀ t₁ N =
      fun t ↦ ∑ k ∈ Finset.range N, lapA α (4 * (lapCoord t₀ t₁ N t - k)) from rfl]
  exact ContDiff.sum fun _ _ ↦
    (contDiff_const.mul ((contDiff_smoothRamp _ _).sub (contDiff_smoothRamp _ _))).comp
      (contDiff_const.mul ((contDiff_lapCoord t₀ t₁ N).sub contDiff_const))
/-- `VectorField.rectLoopC` is infinitely differentiable on `ℝ`. -/
theorem contDiff_rectLoopC (t₀ t₁ : ℝ) (N : ℕ) : ContDiff ℝ ∞ (rectLoopC t₀ t₁ N) := by
  rw [show rectLoopC t₀ t₁ N =
      fun t ↦ ∑ k ∈ Finset.range N, lapC (4 * (lapCoord t₀ t₁ N t - k)) from rfl]
  exact ContDiff.sum fun _ _ ↦ ((contDiff_smoothRamp _ _).sub (contDiff_smoothRamp _ _)).comp
      (contDiff_const.mul ((contDiff_lapCoord t₀ t₁ N).sub contDiff_const))
/-- `VectorField.rectLoop` is infinitely differentiable on `ℝ`. -/
theorem contDiff_rectLoop (α t₀ t₁ : ℝ) (N : ℕ) : ContDiff ℝ ∞ (rectLoop α t₀ t₁ N) := by
  rw [show rectLoop α t₀ t₁ N = fun t ↦ (rectLoopA α t₀ t₁ N t, rectLoopC t₀ t₁ N t) from rfl]
  exact (contDiff_rectLoopA α t₀ t₁ N).prodMk (contDiff_rectLoopC t₀ t₁ N)
private theorem rectLoop_eq_of_mem_Icc (α : ℝ) {t₀ t₁ : ℝ} {N k : ℕ} (hk : k < N) {t : ℝ}
    (ht : lapCoord t₀ t₁ N t ∈ Icc (k : ℝ) (k + 1)) :
    rectLoopA α t₀ t₁ N t = lapA α (4 * (lapCoord t₀ t₁ N t - k)) ∧
      rectLoopC t₀ t₁ N t = lapC (4 * (lapCoord t₀ t₁ N t - k)) := by
  have hvan : ∀ j ≠ k, lapA α (4 * (lapCoord t₀ t₁ N t - j)) = 0 ∧
      lapC (4 * (lapCoord t₀ t₁ N t - j)) = 0 := fun j hj ↦ by
    rcases lt_or_gt_of_ne hj with h | h
    · have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact ⟨lapA_zero_ge (by linarith [ht.1]), lapC_zero_ge (by linarith [ht.1])⟩
    · have hkj : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact ⟨lapA_zero_le (by linarith [ht.2]), lapC_zero_le (by linarith [ht.2])⟩
  dsimp [rectLoopA, rectLoopC]; exact ⟨Finset.sum_eq_single k (fun j _ hj ↦ (hvan j hj).1)
      (fun h ↦ absurd (Finset.mem_range.2 hk) h),
    Finset.sum_eq_single k (fun j _ hj ↦ (hvan j hj).2) (fun h ↦ absurd (Finset.mem_range.2 hk) h)⟩
private theorem rectLoop_cases (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) :
    (rectLoopA α t₀ t₁ N t = 0 ∧ rectLoopC t₀ t₁ N t = 0) ∨
      ∃ k < N, lapCoord t₀ t₁ N t ∈ Icc (k : ℝ) (k + 1) := by
  set σ := lapCoord t₀ t₁ N t
  rcases le_or_gt σ 0 with h0 | h0
  · refine Or.inl ⟨Finset.sum_eq_zero fun k _ ↦ lapA_zero_le ?_,
      Finset.sum_eq_zero fun k _ ↦ lapC_zero_le ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · rcases le_or_gt (N : ℝ) σ with hN | hN
    · refine Or.inl ⟨Finset.sum_eq_zero fun k hk ↦ lapA_zero_ge ?_,
        Finset.sum_eq_zero fun k hk ↦ lapC_zero_ge ?_⟩ <;>
        · have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
          linarith
    · exact Or.inr ⟨Nat.floor σ, by exact_mod_cast (Nat.floor_le h0.le).trans_lt hN,
        Nat.floor_le h0.le, (Nat.lt_floor_add_one σ).le⟩
/-- The `A`-coordinate of `VectorField.rectLoop` lies in `[0, α]` when `0 ≤ α`. -/
theorem rectLoopA_mem_Icc {α : ℝ} (hα : 0 ≤ α) (t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) :
    rectLoopA α t₀ t₁ N t ∈ Icc (0 : ℝ) α := by
  rcases rectLoop_cases α t₀ t₁ N t with ⟨hA, _⟩ | ⟨k, hk, hmem⟩
  · rw [hA]; exact ⟨le_rfl, hα⟩
  · rw [(rectLoop_eq_of_mem_Icc α hk hmem).1]; exact lapA_mem_Icc hα
/-- The `C`-coordinate of `VectorField.rectLoop` lies in `[0, 1]`. -/
theorem rectLoopC_mem_Icc (t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) : rectLoopC t₀ t₁ N t ∈ Icc (0 : ℝ) 1 := by
  rcases rectLoop_cases 1 t₀ t₁ N t with ⟨_, hC⟩ | ⟨k, hk, hmem⟩
  · rw [hC]; exact ⟨le_rfl, zero_le_one⟩
  · rw [(rectLoop_eq_of_mem_Icc 1 hk hmem).2]; exact lapC_mem_Icc _
/-- Every point on `VectorField.rectLoop` lies on the boundary of `[0, α] × [0, 1]`. -/
theorem rectLoop_mem_boundary (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) :
    rectLoopA α t₀ t₁ N t = 0 ∨ rectLoopA α t₀ t₁ N t = α ∨
      rectLoopC t₀ t₁ N t = 0 ∨ rectLoopC t₀ t₁ N t = 1 := by
  rcases rectLoop_cases α t₀ t₁ N t with ⟨hA, _⟩ | ⟨k, hk, hmem⟩
  · exact Or.inl hA
  · obtain ⟨hA, hC⟩ := rectLoop_eq_of_mem_Icc α hk hmem; rw [hA, hC]; exact lap_mem_boundary α _
/-- `VectorField.rectLoop` vanishes on `(-∞, t₀ + (t₁ - t₀) / (16 * N)]`. -/
theorem rectLoop_eq_zero_of_lt {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N) {t : ℝ}
    (hs : t ≤ t₀ + (t₁ - t₀) / (16 * N)) : rectLoop α t₀ t₁ N t = (0, 0) := by
  have hdt : 0 < t₁ - t₀ := sub_pos.2 ht
  have hσ : lapCoord t₀ t₁ N t ≤ 1 / 16 := by
    rw [lapCoord, div_le_iff₀ hdt]
    calc (N : ℝ) * (t - t₀) ≤ (N : ℝ) * ((t₁ - t₀) / (16 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
      _ = (1 / 16) * (t₁ - t₀) := by field_simp [(Nat.cast_pos.2 hN).ne']
  rw [rectLoop_def, Prod.mk.injEq]; dsimp [rectLoopA, rectLoopC]
  exact ⟨Finset.sum_eq_zero fun k _ ↦ lapA_zero_le (by linarith [Nat.cast_nonneg (α := ℝ) k]),
    Finset.sum_eq_zero fun k _ ↦ lapC_zero_le (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
/-- `VectorField.rectLoop` vanishes on `[t₁ - (t₁ - t₀) / (16 * N), ∞)`. -/
theorem rectLoop_eq_zero_of_gt {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N) {t : ℝ}
    (hs : t₁ - (t₁ - t₀) / (16 * N) ≤ t) : rectLoop α t₀ t₁ N t = (0, 0) := by
  have hdt : 0 < t₁ - t₀ := sub_pos.2 ht
  have hσ : (N : ℝ) - 1 / 16 ≤ lapCoord t₀ t₁ N t := by
    rw [lapCoord, le_div_iff₀ hdt]
    calc ((N : ℝ) - 1 / 16) * (t₁ - t₀)
        = (N : ℝ) * ((t₁ - t₀) - (t₁ - t₀) / (16 * N)) := by field_simp [(Nat.cast_pos.2 hN).ne']
      _ ≤ (N : ℝ) * (t - t₀) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  rw [rectLoop_def, Prod.mk.injEq]; dsimp [rectLoopA, rectLoopC]
  refine ⟨Finset.sum_eq_zero fun k hk ↦ lapA_zero_ge ?_,
    Finset.sum_eq_zero fun k hk ↦ lapC_zero_ge ?_⟩ <;>
    · have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
      linarith
/-- Quarter-lap breakpoint `t₀ + ((k + q / 4) * (t₁ - t₀)) / N` on lap `k`. -/
def lapPt (t₀ t₁ : ℝ) (N k q : ℕ) : ℝ := t₀ + ((k : ℝ) + (q : ℝ) / 4) * (t₁ - t₀) / N
/-- Definitional expansion of `VectorField.lapPt`. -/
theorem lapPt_def (t₀ t₁ : ℝ) (N k q : ℕ) :
    lapPt t₀ t₁ N k q = t₀ + ((k : ℝ) + (q : ℝ) / 4) * (t₁ - t₀) / N := by
  rw [lapPt]
private theorem lapCoord_lapPt (t₀ t₁ : ℝ) {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N) (k q : ℕ) :
    lapCoord t₀ t₁ N (lapPt t₀ t₁ N k q) = (k : ℝ) + (q : ℝ) / 4 := by
  have hdt : (t₁ - t₀) ≠ 0 := (sub_pos.2 ht).ne'; have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  simp [lapCoord, lapPt]; field_simp
/-- Quarter-lap values and zero derivatives of `rectLoopA` and `rectLoopC` on each edge of
lap `k`. -/
theorem rectLoop_quarter_eval {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N)
    {k : ℕ} (hk : k < N) : (∀ t ∈ Icc (lapPt t₀ t₁ N k 0) (lapPt t₀ t₁ N k 1),
      rectLoopC t₀ t₁ N t = 0 ∧ deriv (rectLoopC t₀ t₁ N) t = 0) ∧
    (∀ t ∈ Icc (lapPt t₀ t₁ N k 1) (lapPt t₀ t₁ N k 2),
      rectLoopA α t₀ t₁ N t = α ∧ deriv (rectLoopA α t₀ t₁ N) t = 0) ∧
    (∀ t ∈ Icc (lapPt t₀ t₁ N k 2) (lapPt t₀ t₁ N k 3),
      rectLoopC t₀ t₁ N t = 1 ∧ deriv (rectLoopC t₀ t₁ N) t = 0) ∧
    (∀ t ∈ Icc (lapPt t₀ t₁ N k 3) (lapPt t₀ t₁ N k 4),
      rectLoopA α t₀ t₁ N t = 0 ∧ deriv (rectLoopA α t₀ t₁ N) t = 0) := by
  have hcont : Continuous (lapCoord t₀ t₁ N) := (contDiff_lapCoord t₀ t₁ N).continuous
  have quarter_const (f : ℝ → ℝ) (c a b : ℝ)
      (hopen : ∀ t, a < 4 * (lapCoord t₀ t₁ N t - k) → 4 * (lapCoord t₀ t₁ N t - k) < b →
        f t = c) (q : ℕ) (ha : a < q) (hb : (q : ℝ) + 1 < b) :
      ∀ t ∈ Icc (lapPt t₀ t₁ N k q) (lapPt t₀ t₁ N k (q + 1)), f t = c ∧ deriv f t = 0 := by
    intro t ht_mem
    have hmono : Monotone (lapCoord t₀ t₁ N) := fun x y hxy ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) (Nat.cast_pos.2 hN).le) (sub_pos.2 ht).le
    have hlo := hmono ht_mem.1; rw [lapCoord_lapPt t₀ t₁ ht hN k q] at hlo
    have hhi := hmono ht_mem.2; rw [lapCoord_lapPt t₀ t₁ ht hN k (q + 1)] at hhi; push_cast at hhi
    have hU : IsOpen {s : ℝ | a < 4 * (lapCoord t₀ t₁ N s - k) ∧
        4 * (lapCoord t₀ t₁ N s - k) < b} :=
      (isOpen_lt continuous_const (continuous_const.mul (hcont.sub continuous_const))).inter
        (isOpen_lt (continuous_const.mul (hcont.sub continuous_const)) continuous_const)
    have hev : f =ᶠ[𝓝 t] fun _ ↦ c :=
      eventually_of_mem (hU.mem_nhds ⟨by linarith, by linarith⟩) fun s hs ↦ hopen s hs.1 hs.2
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
  have h_sumA : ∀ t, 3 / 4 < 4 * (lapCoord t₀ t₁ N t - k) → 4 * (lapCoord t₀ t₁ N t - k) < 13 / 4 →
      rectLoopA α t₀ t₁ N t = lapA α (4 * (lapCoord t₀ t₁ N t - k)) := fun t hlo hhi ↦ by
    dsimp [rectLoopA]
    refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_range.2 hk) h)
    rcases lt_or_gt_of_ne hj with hjk | hjk
    · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      exact lapA_zero_ge (by linarith)
    · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      exact lapA_zero_le (by linarith)
  have h_sumC : ∀ t, 3 / 4 < 4 * (lapCoord t₀ t₁ N t - k) → 4 * (lapCoord t₀ t₁ N t - k) < 17 / 4 →
      rectLoopC t₀ t₁ N t = lapC (4 * (lapCoord t₀ t₁ N t - k)) := fun t hlo hhi ↦ by
    dsimp [rectLoopC]
    refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_range.2 hk) h)
    rcases lt_or_gt_of_ne hj with hjk | hjk
    · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      exact lapC_zero_ge (by linarith)
    · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      exact lapC_zero_le (by linarith)
  refine ⟨quarter_const (rectLoopC t₀ t₁ N) 0 (-1 / 4) (5 / 4) (fun t _ hhi ↦ ?_) 0
      (by norm_num) (by norm_num),
    quarter_const (rectLoopA α t₀ t₁ N) α (3 / 4) (9 / 4) (fun t hlo hhi ↦ ?_) 1
      (by norm_num) (by norm_num),
    quarter_const (rectLoopC t₀ t₁ N) 1 (7 / 4) (13 / 4) (fun t hlo hhi ↦ ?_) 2
      (by norm_num) (by norm_num),
    quarter_const (rectLoopA α t₀ t₁ N) 0 (11 / 4) (17 / 4) (fun t hlo _ ↦ ?_) 3
      (by norm_num) (by norm_num)⟩
  · dsimp [rectLoopC]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      exact lapC_zero_ge (by linarith)
    · exact lapC_zero_le (by linarith)
    · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      exact lapC_zero_le (by linarith)
  · rw [h_sumA t hlo (by linarith), lapA,
      smoothRamp_of_ge (by norm_num : (1 / 4 : ℝ) < 3 / 4) hlo.le,
      smoothRamp_of_le (by norm_num : (9 / 4 : ℝ) < 11 / 4) hhi.le, sub_zero, mul_one]
  · rw [h_sumC t (by linarith) (by linarith), lapC,
      smoothRamp_of_ge (by norm_num : (5 / 4 : ℝ) < 7 / 4) hlo.le,
      smoothRamp_of_le (by norm_num : (13 / 4 : ℝ) < 15 / 4) hhi.le, sub_zero]
  · dsimp [rectLoopA]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      exact lapA_zero_ge (by linarith)
    · exact lapA_zero_ge hlo.le
    · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      exact lapA_zero_le (by linarith)
/-- Endpoint values of `rectLoopA` and `rectLoopC` at the quarter-lap partition points. -/
theorem rectLoop_at_lapPt {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N)
    {k : ℕ} (hk : k < N) :
    rectLoopA α t₀ t₁ N (lapPt t₀ t₁ N k 0) = 0 ∧ rectLoopA α t₀ t₁ N (lapPt t₀ t₁ N k 1) = α ∧
    rectLoopA α t₀ t₁ N (lapPt t₀ t₁ N k 2) = α ∧ rectLoopA α t₀ t₁ N (lapPt t₀ t₁ N k 3) = 0 ∧
    rectLoopA α t₀ t₁ N (lapPt t₀ t₁ N k 4) = 0 ∧ rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k 0) = 0 ∧
    rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k 1) = 0 ∧ rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k 2) = 1 ∧
    rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k 3) = 1 ∧ rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k 4) = 0 := by
  have hle : ∀ q : ℕ, lapPt t₀ t₁ N k q ≤ lapPt t₀ t₁ N k (q + 1) := fun q ↦ by
    simp only [lapPt]; gcongr; norm_num
  have hq := rectLoop_quarter_eval (α := α) ht hN hk
  refine ⟨?_, (hq.2.1 _ ⟨le_rfl, hle 1⟩).1, (hq.2.1 _ ⟨hle 1, le_rfl⟩).1,
    (hq.2.2.2 _ ⟨le_rfl, hle 3⟩).1, (hq.2.2.2 _ ⟨hle 3, le_rfl⟩).1,
    (hq.1 _ ⟨le_rfl, hle 0⟩).1, (hq.1 _ ⟨hle 0, le_rfl⟩).1,
    (hq.2.2.1 _ ⟨le_rfl, hle 2⟩).1, (hq.2.2.1 _ ⟨hle 2, le_rfl⟩).1, ?_⟩
  · have hmem : lapCoord t₀ t₁ N (lapPt t₀ t₁ N k 0) ∈ Icc (k : ℝ) (k + 1) := by
      rw [lapCoord_lapPt t₀ t₁ ht hN k 0]; exact ⟨by norm_num, by norm_num⟩
    rw [(rectLoop_eq_of_mem_Icc α hk hmem).1, lapCoord_lapPt t₀ t₁ ht hN k 0]
    exact lapA_zero_le (by norm_num)
  · have hmem : lapCoord t₀ t₁ N (lapPt t₀ t₁ N k 4) ∈ Icc (k : ℝ) (k + 1) := by
      rw [lapCoord_lapPt t₀ t₁ ht hN k 4]; exact ⟨by norm_num, by norm_num⟩
    rw [(rectLoop_eq_of_mem_Icc α hk hmem).2, lapCoord_lapPt t₀ t₁ ht hN k 4]
    exact lapC_zero_ge (by norm_num)

end VectorField

end Papers.arxiv_2609_05958
