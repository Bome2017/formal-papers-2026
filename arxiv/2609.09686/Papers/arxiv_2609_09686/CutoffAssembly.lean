module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09686.SmoothBlocks
public import Papers.arxiv_2609_09686.TubeGeom

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Tubular Cutoff Assembly

Formalization of the smooth cutoff construction (`r_∘`, `V_k`, `W`, `A_k`, `Φ`, `ζ = S ∘ Φ`),
local finiteness, core plateau property, support containment, and uniform first- and
second-derivative bounds from Section 4.3 (`lines 899–982` and `1084–1092`) of Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`).

## Main declarations

- **Cutoff components**: `innerRadius`, `vertexBump`, `transCutoff`, `axialWindow`, `segBump`,
  `bumpSum`, `tubeCutoff`.
- **Smoothness and local finiteness**: `contDiff_vertexBump`, `contDiff_transCutoff`,
  `contDiff_axialWindow`, `contDiff_segBump`, `exists_ball_bumpSum_eq`, `contDiff_bumpSum`,
  `contDiff_tubeCutoff`.
- **Core plateau and support**: `tubeCutoff_mem_Icc`, `bumpSum_nonneg`,
  `bumpSum_eq_zero_of_not_mem`, `tubeCutoff_eq_zero_of_not_mem`, `tsupport_tubeCutoff_subset`,
  `bumpSum_ge_one_of_mem_innerDisk`, `bumpSum_ge_one_of_mem_orbitPolyline`,
  `tubeCutoff_eq_one_of_mem_innerDisk`, `tubeCutoff_eq_one_of_mem_orbitPolyline`,
  `fderiv_tubeCutoff_eq_zero_of_mem_orbitPolyline`, `fderiv_tubeCutoff_eq_zero_of_mem_innerDisk`.
- **General Fréchet chain and product norm bounds**: `norm_fderiv_comp_real_le`,
  `norm_fderiv_fderiv_comp_real_le`, `norm_fderiv_mul_le`, `norm_fderiv_fderiv_mul_le`.
- **Uniform first and second Fréchet derivative bounds**: `norm_fderiv_vertexBump_le`,
  `norm_fderiv_fderiv_vertexBump_le`, `norm_fderiv_segBump_le`, `norm_fderiv_fderiv_segBump_le`,
  `norm_fderiv_bumpSum_le`, `norm_fderiv_fderiv_bumpSum_le`, `norm_fderiv_tubeCutoff_le`,
  `norm_fderiv_fderiv_tubeCutoff_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 4.3):
- `\label{eq:Vk}`, `\label{eq:zetadef}`: `innerRadius`, `vertexBump`, `transCutoff`,
  `axialWindow`, `segBump`, `bumpSum`, `tubeCutoff`.
- `\label{lem:core}` (`lines 959–981`): `bumpSum_ge_one_of_mem_innerDisk`,
  `bumpSum_ge_one_of_mem_orbitPolyline`, `tubeCutoff_eq_one_of_mem_innerDisk`,
  `tubeCutoff_eq_one_of_mem_orbitPolyline`, `fderiv_tubeCutoff_eq_zero_of_mem_orbitPolyline`,
  `fderiv_tubeCutoff_eq_zero_of_mem_innerDisk`, `tsupport_tubeCutoff_subset`.
- Derivative scaling (`lines 1084–1092`): `norm_fderiv_tubeCutoff_le`,
  `norm_fderiv_fderiv_tubeCutoff_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

/-! ### 1. Component Profiles and Cutoff Definitions -/

/-- Inner vertex-plateau radius `r_∘ = (3 / 5) δ`. -/
def innerRadius (δ : ℝ) : ℝ := (3 / 5 : ℝ) * δ

/-- Definitional unfolding of `innerRadius`. -/
theorem innerRadius_def (δ : ℝ) : innerRadius δ = (3 / 5 : ℝ) * δ := by rw [innerRadius]

/-- Radial vertex bump `V_k(x) = 1 - S(‖x - x_k‖; r_∘, δ)`. -/
def vertexBump (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - smoothStep (innerRadius δ) δ ‖x - orbitPt k‖

/-- Definitional unfolding of `vertexBump`. -/
theorem vertexBump_def (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    vertexBump δ k x = 1 - smoothStep (innerRadius δ) δ ‖x - orbitPt k‖ := by rw [vertexBump]

/-- Even transverse window `W(n) = 1 - S(|n|; r_∘, δ)`. -/
def transCutoff (δ n : ℝ) : ℝ := 1 - smoothStep (innerRadius δ) δ |n|

/-- Definitional unfolding of `transCutoff`. -/
theorem transCutoff_def (δ n : ℝ) :
    transCutoff δ n = 1 - smoothStep (innerRadius δ) δ |n| := by rw [transCutoff]

/-- Axial window `A_k(τ)` (`A_0` covers `[-r_∘, 1 - r_∘]`, `A_{k+1}` covers `[r_∘, 1 - r_∘]`). -/
def axialWindow (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, τ => smoothWindow (-δ) (-innerRadius δ) (1 - innerRadius δ) 1 τ
  | _ + 1, τ => smoothWindow 0 (innerRadius δ) (1 - innerRadius δ) 1 τ

/-- Definitional unfolding of `axialWindow δ 0`. -/
theorem axialWindow_zero_def (δ τ : ℝ) :
    axialWindow δ 0 τ = smoothWindow (-δ) (-innerRadius δ) (1 - innerRadius δ) 1 τ := by
  rw [axialWindow]

/-- Definitional unfolding of `axialWindow δ (k + 1)`. -/
theorem axialWindow_succ_def (δ : ℝ) (k : ℕ) (τ : ℝ) :
    axialWindow δ (k + 1) τ = smoothWindow 0 (innerRadius δ) (1 - innerRadius δ) 1 τ := by
  rw [axialWindow]

/-- Segment bump `A_k(τ_k(x)) W(n_k(x))`. -/
def segBump (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  axialWindow δ k (fermiTau k x) * transCutoff δ (fermiN k x)

/-- Definitional unfolding of `segBump`. -/
theorem segBump_def (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    segBump δ k x = axialWindow δ k (fermiTau k x) * transCutoff δ (fermiN k x) := by
  rw [segBump]

/-- Unnormalized nonnegative bump sum `Φ(x) = ∑_{k ≥ 1} V_k(x) + ∑_{k ≥ 0} A_k(τ_k) W(n_k)`. -/
def bumpSum (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑' k : ℕ, vertexBump δ (k + 1) x) + (∑' k : ℕ, segBump δ k x)

/-- Definitional unfolding of `bumpSum`. -/
theorem bumpSum_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bumpSum δ x = (∑' k : ℕ, vertexBump δ (k + 1) x) + (∑' k : ℕ, segBump δ k x) := by
  rw [bumpSum]

/-- Smooth cutoff `ζ(x) = S(Φ(x))`. -/
def tubeCutoff (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (bumpSum δ x)

/-- Definitional unfolding of `tubeCutoff`. -/
theorem tubeCutoff_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tubeCutoff δ x = Real.smoothTransition (bumpSum δ x) := by rw [tubeCutoff]

/-! ### 2. Value Bounds, Supports, and Smoothness of Elementary Bumps -/

theorem innerRadius_pos {δ : ℝ} (hδ : 0 < δ) : 0 < innerRadius δ := by
  rw [innerRadius_def]; positivity

theorem innerRadius_lt {δ : ℝ} (hδ : 0 < δ) : innerRadius δ < δ := by
  rw [innerRadius_def]; linarith

theorem delta_sub_innerRadius {δ : ℝ} : δ - innerRadius δ = (2 / 5 : ℝ) * δ := by
  rw [innerRadius_def]; ring

theorem vertexBump_mem_Icc (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    vertexBump δ k x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [vertexBump_def]
  have h := smoothStep_mem_Icc (innerRadius δ) δ ‖x - orbitPt k‖
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

theorem vertexBump_nonneg (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ vertexBump δ k x :=
  (vertexBump_mem_Icc δ k x).1

theorem vertexBump_eq_one_of_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x - orbitPt k‖ ≤ innerRadius δ) :
    vertexBump δ k x = 1 := by
  rw [vertexBump_def, smoothStep_eq_zero_of_le (innerRadius_lt hδ) hx, sub_zero]

theorem vertexBump_eq_zero_of_not_mem {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ vertexDisk δ k) :
    vertexBump δ k x = 0 := by
  rw [mem_vertexDisk_iff, not_lt] at hx
  rw [vertexBump_def, smoothStep_eq_one_of_ge (innerRadius_lt hδ) hx, sub_self]

theorem transCutoff_mem_Icc (δ n : ℝ) : transCutoff δ n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [transCutoff_def]
  have h := smoothStep_mem_Icc (innerRadius δ) δ |n|
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

theorem transCutoff_nonneg (δ n : ℝ) : 0 ≤ transCutoff δ n := (transCutoff_mem_Icc δ n).1
theorem transCutoff_le_one (δ n : ℝ) : transCutoff δ n ≤ 1 := (transCutoff_mem_Icc δ n).2

theorem transCutoff_eq_one_of_abs_le {δ : ℝ} (hδ : 0 < δ) {n : ℝ} (hn : |n| ≤ innerRadius δ) :
    transCutoff δ n = 1 := by
  rw [transCutoff_def, smoothStep_eq_zero_of_le (innerRadius_lt hδ) hn, sub_zero]

theorem transCutoff_eq_zero_of_abs_ge {δ : ℝ} (hδ : 0 < δ) {n : ℝ} (hn : δ ≤ |n|) :
    transCutoff δ n = 0 := by
  rw [transCutoff_def, smoothStep_eq_one_of_ge (innerRadius_lt hδ) hn, sub_self]

theorem axialWindow_mem_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) (τ : ℝ) :
    axialWindow δ k τ ∈ Set.Icc (0 : ℝ) 1 := by
  have hlt1 : 1 - innerRadius δ < 1 := by linarith [innerRadius_pos hδ0]
  cases k with
  | zero =>
    rw [axialWindow_zero_def]
    exact smoothWindow_mem_Icc (by rw [innerRadius_def]; linarith)
      (by linarith) hlt1 τ
  | succ m =>
    rw [axialWindow_succ_def]
    exact smoothWindow_mem_Icc (innerRadius_pos hδ0)
      (by rw [innerRadius_def]; linarith) hlt1 τ

/-- `axialWindow δ k` equals `1` across its plateau `[-r_∘, 1 - r_∘]` (for `k = 0`) or
`[r_∘, 1 - r_∘]` (for `k ≥ 1`). -/
theorem axialWindow_eq_one_of_mem {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) {τ : ℝ}
    (hτ : (k = 0 → τ ∈ Set.Icc (-innerRadius δ) (1 - innerRadius δ)) ∧
      (1 ≤ k → τ ∈ Set.Icc (innerRadius δ) (1 - innerRadius δ))) :
    axialWindow δ k τ = 1 := by
  have hlt1 : 1 - innerRadius δ < 1 := by linarith [innerRadius_pos hδ0]
  cases k with
  | zero =>
    rw [axialWindow_zero_def]
    exact smoothWindow_eq_one_of_mem_Icc (by rw [innerRadius_def]; linarith) hlt1 (hτ.1 rfl)
  | succ m =>
    rw [axialWindow_succ_def]
    exact smoothWindow_eq_one_of_mem_Icc (innerRadius_pos hδ0) hlt1 (hτ.2 (Nat.succ_pos m))

theorem segBump_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ segBump δ k x := by
  rw [segBump_def]
  exact mul_nonneg (axialWindow_mem_Icc hδ0 hδ20 k _).1 (transCutoff_nonneg δ _)

theorem segBump_eq_zero_of_not_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ segStrip δ k) : segBump δ k x = 0 := by
  have hlt1 : 1 - innerRadius δ < 1 := by linarith [innerRadius_pos hδ0]
  rw [segBump_def]
  cases k with
  | zero =>
    have h01 : -δ < -innerRadius δ := by rw [innerRadius_def]; linarith
    have h12 : -innerRadius δ ≤ 1 - innerRadius δ := by linarith
    rw [mem_segStrip_zero_iff, not_and_or] at hx
    rcases hx with htau | hN
    · rw [mem_Ioc, not_and_or, not_lt, not_le] at htau
      rcases htau with hle | hgt
      · rw [axialWindow_zero_def, smoothWindow_eq_zero_of_le h01 h12 hlt1 hle, zero_mul]
      · rw [axialWindow_zero_def, smoothWindow_eq_zero_of_ge h01 h12 hlt1 hgt.le, zero_mul]
    · rw [not_lt] at hN
      rw [transCutoff_eq_zero_of_abs_ge hδ0 hN, mul_zero]
  | succ m =>
    have h12 : innerRadius δ ≤ 1 - innerRadius δ := by rw [innerRadius_def]; linarith
    rw [mem_segStrip_succ_iff, not_and_or] at hx
    rcases hx with htau | hN
    · rw [mem_Icc, not_and_or, not_le, not_le] at htau
      rcases htau with hlt | hgt
      · rw [axialWindow_succ_def,
          smoothWindow_eq_zero_of_le (innerRadius_pos hδ0) h12 hlt1 hlt.le, zero_mul]
      · rw [axialWindow_succ_def,
          smoothWindow_eq_zero_of_ge (innerRadius_pos hδ0) h12 hlt1 hgt.le, zero_mul]
    · rw [not_lt] at hN
      rw [transCutoff_eq_zero_of_abs_ge hδ0 hN, mul_zero]

/-- `vertexBump δ k` is `C^∞` on `ℝ²` whenever `0 < δ`. -/
@[fun_prop]
theorem contDiff_vertexBump {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (vertexBump δ k) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x = orbitPt k
  · subst hx
    have hev : vertexBump δ k =ᶠ[𝓝 (orbitPt k)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (orbitPt k) (innerRadius_pos hδ)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact vertexBump_eq_one_of_le hδ k hy.le
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev
  · have heq : vertexBump δ k = fun y ↦ 1 - smoothStep (innerRadius δ) δ ‖y - orbitPt k‖ :=
      funext fun y ↦ vertexBump_def δ k y
    rw [heq]
    have hnorm : ContDiffAt ℝ n (fun y ↦ ‖y - orbitPt k‖) x :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
    exact contDiffAt_const.sub ((contDiff_smoothStep (innerRadius δ) δ).contDiffAt.comp x hnorm)

/-- `transCutoff δ` is `C^∞` on `ℝ` whenever `0 < δ`. -/
@[fun_prop]
theorem contDiff_transCutoff {δ : ℝ} (hδ : 0 < δ) {n : ℕ∞} : ContDiff ℝ n (transCutoff δ) := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hev : transCutoff δ =ᶠ[𝓝 t] fun u ↦ 1 - smoothStep (innerRadius δ) δ (-u) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [transCutoff_def, abs_of_neg hu]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact contDiffAt_const.sub ((contDiff_smoothStep (innerRadius δ) δ).contDiffAt.comp t
      contDiffAt_id.neg)
  · subst ht
    have hev : transCutoff δ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (innerRadius_pos hδ)) (innerRadius_pos hδ)]
        with u hu
      exact transCutoff_eq_one_of_abs_le hδ (abs_lt.mpr hu).le
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev
  · have hev : transCutoff δ =ᶠ[𝓝 t] fun u ↦ 1 - smoothStep (innerRadius δ) δ u := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [transCutoff_def, abs_of_pos hu]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact contDiffAt_const.sub ((contDiff_smoothStep (innerRadius δ) δ).contDiffAt.comp t
      contDiffAt_id)

/-- `axialWindow δ k` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_axialWindow (δ : ℝ) (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (axialWindow δ k) := by
  cases k with
  | zero =>
    have heq : axialWindow δ 0 =
        fun τ ↦ smoothWindow (-δ) (-innerRadius δ) (1 - innerRadius δ) 1 τ :=
      funext fun τ ↦ axialWindow_zero_def δ τ
    rw [heq]; exact contDiff_smoothWindow _ _ _ _
  | succ m =>
    have heq : axialWindow δ (m + 1) =
        fun τ ↦ smoothWindow 0 (innerRadius δ) (1 - innerRadius δ) 1 τ :=
      funext fun τ ↦ axialWindow_succ_def δ m τ
    rw [heq]; exact contDiff_smoothWindow _ _ _ _

/-- `segBump δ k` is `C^∞` on `ℝ²` whenever `0 < δ`. -/
@[fun_prop]
theorem contDiff_segBump {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (segBump δ k) := by
  have heq : segBump δ k = fun x ↦ axialWindow δ k (fermiTau k x) * transCutoff δ (fermiN k x) :=
    funext fun x ↦ segBump_def δ k x
  rw [heq]
  have htau : ContDiff ℝ n (fermiTau k) := contDiff_fermiTau k
  have hN : ContDiff ℝ n (fermiN k) := contDiff_fermiN k
  exact ((contDiff_axialWindow δ k).comp htau).mul ((contDiff_transCutoff hδ).comp hN)

/-! ### 3. Local Finiteness, Smoothness, and Core Plateau -/

private lemma exists_ball_bumpSum_eq_pieces {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ r > 0, ∃ k₀ i₀ : ℕ, 1 ≤ k₀ ∧
      (∀ y ∈ Metric.ball p r, ∀ k : ℕ, 1 ≤ k → k ≠ k₀ → vertexBump δ k y = 0) ∧
      (∀ y ∈ Metric.ball p r, ∀ j : ℕ, j ≠ i₀ → j ≠ i₀ + 1 → segBump δ j y = 0) ∧
      (∀ y ∈ Metric.ball p r,
        bumpSum δ y = vertexBump δ k₀ y + (segBump δ i₀ y + segBump δ (i₀ + 1) y)) := by
  classical
  obtain ⟨r, hr, hS_ball, hB_ball⟩ := exists_ball_meets_only_containing_closures hδ20 p
  obtain ⟨hS_gap, hB_uniq, _⟩ := ball_meets_at_most_two_strips_one_disk (δ := δ) p
  have hB_one : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, 1 ≤ k → p ∈ closure (vertexDisk δ k) → k = k₀ := by
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ p ∈ closure (vertexDisk δ k)
    · rcases hex with ⟨k₀, hk₀, hp₀⟩
      refine ⟨k₀, hk₀, fun k _ hpk ↦ ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_closure_vertexDisk hδ20 hne) hpk hp₀
    · exact ⟨1, le_rfl, fun k hk hpk ↦ absurd ⟨k, hk, hpk⟩ hex⟩
  have hS_two : ∃ i₀ : ℕ, ∀ j : ℕ, p ∈ closure (segStrip δ j) → j = i₀ ∨ j = i₀ + 1 := by
    by_cases hex : ∃ i : ℕ, p ∈ closure (segStrip δ i)
    · let i₀ := Nat.find hex
      refine ⟨i₀, fun j hpj ↦ ?_⟩
      have hle : i₀ ≤ j := Nat.find_min' hex hpj
      have hnot : ¬ (2 ≤ Int.natAbs ((i₀ : ℤ) - j)) := fun h2 ↦
        Set.disjoint_left.mp (disjoint_closure_segStrip hδ20 h2) (Nat.find_spec hex) hpj
      omega
    · exact ⟨0, fun j hpj ↦ absurd ⟨j, hpj⟩ hex⟩
  rcases hB_one with ⟨k₀, hk₀, hB_only⟩
  rcases hS_two with ⟨i₀, hS_only⟩
  have hV0 : ∀ y ∈ Metric.ball p r, ∀ k : ℕ, 1 ≤ k → k ≠ k₀ → vertexBump δ k y = 0 := by
    intro y hy k hk hne
    have hnot : y ∉ closure (vertexDisk δ k) := by
      intro hyc
      exact hne (hB_only k hk (hB_ball k hk ⟨y, hy, hyc⟩))
    exact vertexBump_eq_zero_of_not_mem hδ0 k fun hmem ↦ hnot (subset_closure hmem)
  have hS0 : ∀ y ∈ Metric.ball p r, ∀ j : ℕ, j ≠ i₀ → j ≠ i₀ + 1 → segBump δ j y = 0 := by
    intro y hy j hj1 hj2
    have hnot : y ∉ closure (segStrip δ j) := by
      intro hyc
      rcases hS_only j (hS_ball j ⟨y, hy, hyc⟩) with rfl | rfl <;> contradiction
    exact segBump_eq_zero_of_not_mem hδ0 hδ20 j fun hmem ↦ hnot (subset_closure hmem)
  refine ⟨r, hr, k₀, i₀, hk₀, hV0, hS0, fun y hy ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
  have htV : (∑' k : ℕ, vertexBump δ (k + 1) y) = vertexBump δ (m + 1) y := by
    refine tsum_eq_single m fun k hk ↦ ?_
    exact hV0 y hy (k + 1) (Nat.succ_pos k) (fun h ↦ hk (by omega))
  have htS : (∑' j : ℕ, segBump δ j y) = segBump δ i₀ y + segBump δ (i₀ + 1) y := by
    have hfin : ∀ j ∉ ({i₀, i₀ + 1} : Finset ℕ), segBump δ j y = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hS0 y hy j hj.1 hj.2
    rw [tsum_eq_sum hfin, Finset.sum_pair (by omega)]
  rw [bumpSum_def, htV, htS]

/-- Local finiteness representation: around any `p`, `Φ` agrees on a ball `B(p, r)` with the sum
of at most one vertex bump `V_{k₀}` (`k₀ ≥ 1`) and two consecutive segment bumps `A_{i₀}W`,
`A_{i₀+1}W`. -/
theorem exists_ball_bumpSum_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ r > 0, ∃ k₀ i₀ : ℕ, 1 ≤ k₀ ∧ ∀ y ∈ Metric.ball p r,
      bumpSum δ y = vertexBump δ k₀ y + (segBump δ i₀ y + segBump δ (i₀ + 1) y) := by
  obtain ⟨r, hr, k₀, i₀, hk₀, _, _, heq⟩ := exists_ball_bumpSum_eq_pieces hδ0 hδ20 p
  exact ⟨r, hr, k₀, i₀, hk₀, heq⟩

/-- Smoothness `Φ ∈ C^∞(ℝ²)` for `0 < δ ≤ 1 / 20`. -/
@[fun_prop]
theorem contDiff_bumpSum {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) {n : ℕ∞} :
    ContDiff ℝ n (bumpSum δ) := by
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  obtain ⟨r, hr, k₀, i₀, _, heq⟩ := exists_ball_bumpSum_eq hδ0 hδ20 p
  have hev : bumpSum δ =ᶠ[𝓝 p]
      fun y ↦ vertexBump δ k₀ y + (segBump δ i₀ y + segBump δ (i₀ + 1) y) := by
    filter_upwards [Metric.ball_mem_nhds p hr] with y hy
    exact heq y hy
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (contDiff_vertexBump hδ0 k₀).contDiffAt.add
    ((contDiff_segBump hδ0 i₀).contDiffAt.add (contDiff_segBump hδ0 (i₀ + 1)).contDiffAt)

/-- Smoothness `ζ ∈ C^∞(ℝ²)` for `0 < δ ≤ 1 / 20`. -/
@[fun_prop]
theorem contDiff_tubeCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) {n : ℕ∞} :
    ContDiff ℝ n (tubeCutoff δ) := by
  have heq : tubeCutoff δ = fun x ↦ Real.smoothTransition (bumpSum δ x) :=
    funext fun x ↦ tubeCutoff_def δ x
  rw [heq]
  exact Real.smoothTransition.contDiff.comp (contDiff_bumpSum hδ0 hδ20)

/-- Value range `ζ(x) ∈ [0, 1]`. -/
theorem tubeCutoff_mem_Icc (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tubeCutoff δ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tubeCutoff_def]; exact smoothTransition_mem_Icc _

theorem tubeCutoff_nonneg (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ tubeCutoff δ x :=
  (tubeCutoff_mem_Icc δ x).1

theorem tubeCutoff_le_one (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tubeCutoff δ x ≤ 1 :=
  (tubeCutoff_mem_Icc δ x).2

/-- Nonnegativity `0 ≤ Φ(x)` for `0 < δ ≤ 1 / 20`. -/
theorem bumpSum_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ bumpSum δ x := by
  obtain ⟨r, hr, k₀, i₀, _, heq⟩ := exists_ball_bumpSum_eq hδ0 hδ20 x
  rw [heq x (Metric.mem_ball_self hr)]
  exact add_nonneg (vertexBump_nonneg δ k₀ x)
    (add_nonneg (segBump_nonneg hδ0 hδ20 i₀ x) (segBump_nonneg hδ0 hδ20 (i₀ + 1) x))

/-- Termwise lower bound on `Φ(x)` by any vertex bump `V_k(x)` (`k ≥ 1`). -/
theorem vertexBump_le_bumpSum {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) : vertexBump δ k x ≤ bumpSum δ x := by
  obtain ⟨r, hr, k₀, i₀, hk₀, hV0, _, heq⟩ := exists_ball_bumpSum_eq_pieces hδ0 hδ20 x
  rw [heq x (Metric.mem_ball_self hr)]
  have hS : 0 ≤ segBump δ i₀ x + segBump δ (i₀ + 1) x :=
    add_nonneg (segBump_nonneg hδ0 hδ20 i₀ x) (segBump_nonneg hδ0 hδ20 (i₀ + 1) x)
  by_cases hkk₀ : k = k₀
  · rw [hkk₀]; linarith
  · rw [hV0 x (Metric.mem_ball_self hr) k hk hkk₀]
    linarith [vertexBump_nonneg δ k₀ x]

/-- Termwise lower bound on `Φ(x)` by any segment bump `segBump δ k x`. -/
theorem segBump_le_bumpSum {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : segBump δ k x ≤ bumpSum δ x := by
  obtain ⟨r, hr, k₀, i₀, _, _, hS0, heq⟩ := exists_ball_bumpSum_eq_pieces hδ0 hδ20 x
  rw [heq x (Metric.mem_ball_self hr)]
  have hV := vertexBump_nonneg δ k₀ x
  have hi0 := segBump_nonneg hδ0 hδ20 i₀ x
  have hi1 := segBump_nonneg hδ0 hδ20 (i₀ + 1) x
  by_cases h1 : k = i₀
  · rw [h1]; linarith
  · by_cases h2 : k = i₀ + 1
    · rw [h2]; linarith
    · rw [hS0 x (Metric.mem_ball_self hr) k h1 h2]; linarith

/-- Outside `U = tubeDomain δ`, `Φ(x) = 0`. -/
theorem bumpSum_eq_zero_of_not_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ tubeDomain δ) : bumpSum δ x = 0 := by
  have hV : ∀ k : ℕ, vertexBump δ (k + 1) x = 0 := fun k ↦
    vertexBump_eq_zero_of_not_mem hδ0 (k + 1)
      fun h ↦ hx (vertexDisk_subset_tubeDomain (Nat.succ_pos k) h)
  have hS : ∀ k : ℕ, segBump δ k x = 0 := fun k ↦
    segBump_eq_zero_of_not_mem hδ0 hδ20 k fun h ↦ hx (segStrip_subset_tubeDomain δ k h)
  simp [bumpSum_def, hV, hS]

/-- Outside `U = tubeDomain δ`, `ζ(x) = 0`. -/
theorem tubeCutoff_eq_zero_of_not_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ tubeDomain δ) : tubeCutoff δ x = 0 := by
  rw [tubeCutoff_def, bumpSum_eq_zero_of_not_mem hδ0 hδ20 hx,
    Real.smoothTransition.zero_of_nonpos le_rfl]

/-- Support containment `supp ζ ⊆ closure U`. -/
theorem tsupport_tubeCutoff_subset {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) :
    tsupport (tubeCutoff δ) ⊆ closure (tubeDomain δ) :=
  closure_minimal
    (fun _ hx ↦ subset_closure
      (by_contra fun hnot ↦ hx (tubeCutoff_eq_zero_of_not_mem hδ0 hδ20 hnot)))
    isClosed_closure

/-- Inner vertex disk plateau `1 ≤ Φ(x)` on `closedBall (orbitPt k) (innerRadius δ)` (`k ≥ 1`). -/
theorem bumpSum_ge_one_of_mem_closedBall {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (orbitPt k) (innerRadius δ)) : 1 ≤ bumpSum δ x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  calc
    (1 : ℝ) = vertexBump δ k x := (vertexBump_eq_one_of_le hδ0 k hx).symm
    _ ≤ bumpSum δ x := vertexBump_le_bumpSum hδ0 hδ20 hk x

/-- Inner vertex disk plateau `1 ≤ Φ(x)` on `B(x_k, r_∘)` (`k ≥ 1`). -/
theorem bumpSum_ge_one_of_mem_innerDisk {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (orbitPt k) (innerRadius δ)) : 1 ≤ bumpSum δ x :=
  bumpSum_ge_one_of_mem_closedBall hδ0 hδ20 hk (Metric.ball_subset_closedBall hx)

/-- Polyline plateau `1 ≤ Φ(x)` on `orbitPolyline`. -/
theorem bumpSum_ge_one_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ orbitPolyline) : 1 ≤ bumpSum δ x := by
  rw [mem_orbitPolyline_iff] at hx
  rcases hx with ⟨k, hk⟩
  rw [mem_orbitSegment_iff] at hk
  rcases hk with ⟨τ, hτ, rfl⟩
  have htau : fermiTau k (orbitPt k + τ • stepDir k) = τ := by
    rw [fermiTau_def, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_stepDir, one_pow, mul_one]
  have hN : fermiN k (orbitPt k + τ • stepDir k) = 0 := by
    rw [fermiN_def, add_sub_cancel_left, real_inner_smul_left, inner_stepDir_normalDir, mul_zero]
  have hW : transCutoff δ (fermiN k (orbitPt k + τ • stepDir k)) = 1 := by
    rw [hN]
    exact transCutoff_eq_one_of_abs_le hδ0 (by rw [abs_zero]; exact (innerRadius_pos hδ0).le)
  have hr_pos : 0 ≤ innerRadius δ := (innerRadius_pos hδ0).le
  by_cases hright : 1 - innerRadius δ ≤ τ
  · refine bumpSum_ge_one_of_mem_closedBall hδ0 hδ20 (Nat.succ_pos k) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, orbitPt_succ]
    have hdiff : (orbitPt k + τ • stepDir k) - (orbitPt k + stepDir k) =
        (τ - 1) • stepDir k := by rw [sub_smul, one_smul]; abel
    rw [hdiff, norm_smul, norm_stepDir, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith [hτ.2]⟩
  · have hlt : τ ≤ 1 - innerRadius δ := (not_le.mp hright).le
    cases k with
    | zero =>
      calc
        (1 : ℝ) = segBump δ 0 (orbitPt 0 + τ • stepDir 0) := by
          rw [segBump_def, hW, mul_one]
          refine (axialWindow_eq_one_of_mem hδ0 0 ⟨?_, fun h ↦ absurd h (by omega)⟩).symm
          intro _
          rw [htau]; exact ⟨by linarith [hτ.1], hlt⟩
        _ ≤ bumpSum δ (orbitPt 0 + τ • stepDir 0) := segBump_le_bumpSum hδ0 hδ20 0 _
    | succ m =>
      by_cases hleft : τ ≤ innerRadius δ
      · refine bumpSum_ge_one_of_mem_closedBall hδ0 hδ20 (Nat.succ_pos m) ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_stepDir,
          mul_one, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        exact hleft
      · have hge : innerRadius δ ≤ τ := (not_le.mp hleft).le
        calc
          (1 : ℝ) = segBump δ (m + 1) (orbitPt (m + 1) + τ • stepDir (m + 1)) := by
            rw [segBump_def, hW, mul_one]
            refine (axialWindow_eq_one_of_mem hδ0 (m + 1)
              ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩).symm
            rw [htau]; exact ⟨hge, hlt⟩
          _ ≤ bumpSum δ (orbitPt (m + 1) + τ • stepDir (m + 1)) :=
            segBump_le_bumpSum hδ0 hδ20 (m + 1) _

/-- `ζ ≡ 1` and `∇ζ = 0` wherever `1 ≤ Φ(x)`. -/
theorem tubeCutoff_and_fderiv_of_one_le_bumpSum {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hΦ : 1 ≤ bumpSum δ x) :
    tubeCutoff δ x = 1 ∧ fderiv ℝ (tubeCutoff δ) x = 0 := by
  refine ⟨by rw [tubeCutoff_def, Real.smoothTransition.one_of_one_le hΦ], ?_⟩
  have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (bumpSum δ x))
      (bumpSum δ x) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
  have hΦ_diff : HasFDerivAt (bumpSum δ) (fderiv ℝ (bumpSum δ) x) x :=
    ((contDiff_bumpSum hδ0 hδ20 (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have hcomp : HasFDerivAt (tubeCutoff δ)
      (deriv Real.smoothTransition (bumpSum δ x) • fderiv ℝ (bumpSum δ) x) x := by
    have heq : tubeCutoff δ = fun y ↦ Real.smoothTransition (bumpSum δ y) :=
      funext fun y ↦ tubeCutoff_def δ y
    rw [heq]
    exact hS.comp_hasFDerivAt x hΦ_diff
  have h0 : deriv Real.smoothTransition (bumpSum δ x) = 0 :=
    deriv_smoothTransition_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.2]
  rw [hcomp.fderiv, h0, zero_smul]

/-- On each inner vertex disk `B(x_k, r_∘)` (`k ≥ 1`), `tubeCutoff δ x = 1`. -/
theorem tubeCutoff_eq_one_of_mem_innerDisk {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (orbitPt k) (innerRadius δ)) : tubeCutoff δ x = 1 :=
  (tubeCutoff_and_fderiv_of_one_le_bumpSum hδ0 hδ20
    (bumpSum_ge_one_of_mem_innerDisk hδ0 hδ20 hk hx)).1

/-- On each inner vertex disk `B(x_k, r_∘)` (`k ≥ 1`), `fderiv ℝ (tubeCutoff δ) x = 0`. -/
theorem fderiv_tubeCutoff_eq_zero_of_mem_innerDisk {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (orbitPt k) (innerRadius δ)) : fderiv ℝ (tubeCutoff δ) x = 0 :=
  (tubeCutoff_and_fderiv_of_one_le_bumpSum hδ0 hδ20
    (bumpSum_ge_one_of_mem_innerDisk hδ0 hδ20 hk hx)).2

/-- On each inner vertex disk `B(x_k, r_∘)` (`k ≥ 1`), `gradient (tubeCutoff δ) x = 0`. -/
theorem gradient_tubeCutoff_eq_zero_of_mem_innerDisk {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (orbitPt k) (innerRadius δ)) : gradient (tubeCutoff δ) x = 0 := by
  simp [gradient, fderiv_tubeCutoff_eq_zero_of_mem_innerDisk hδ0 hδ20 hk hx]

/-- Along the orbit polyline `P`, `tubeCutoff δ x = 1`. -/
theorem tubeCutoff_eq_one_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ orbitPolyline) : tubeCutoff δ x = 1 :=
  (tubeCutoff_and_fderiv_of_one_le_bumpSum hδ0 hδ20
    (bumpSum_ge_one_of_mem_orbitPolyline hδ0 hδ20 hx)).1

/-- Along the orbit polyline `P`, `fderiv ℝ (tubeCutoff δ) x = 0`. -/
theorem fderiv_tubeCutoff_eq_zero_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ orbitPolyline) : fderiv ℝ (tubeCutoff δ) x = 0 :=
  (tubeCutoff_and_fderiv_of_one_le_bumpSum hδ0 hδ20
    (bumpSum_ge_one_of_mem_orbitPolyline hδ0 hδ20 hx)).2

/-- Along the orbit polyline `P`, `gradient (tubeCutoff δ) x = 0`. -/
theorem gradient_tubeCutoff_eq_zero_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ orbitPolyline) : gradient (tubeCutoff δ) x = 0 := by
  simp [gradient, fderiv_tubeCutoff_eq_zero_of_mem_orbitPolyline hδ0 hδ20 hx]

/-! ### 4. Uniform First and Second Fréchet Derivative Bounds -/

/-- First Fréchet derivative norm bound for scalar composition `y ↦ g (φ y)`. -/
theorem norm_fderiv_comp_real_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {φ : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    ‖fderiv ℝ (fun y ↦ g (φ y)) x‖ ≤ |deriv g (φ x)| * ‖fderiv ℝ φ x‖ := by
  have hcomp : HasFDerivAt (fun y ↦ g (φ y)) (deriv g (φ x) • fderiv ℝ φ x) x :=
    hg.hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt
  rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]

/-- Second Fréchet derivative norm bound for scalar composition `y ↦ g (φ y)`. -/
theorem norm_fderiv_fderiv_comp_real_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {φ : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ g (φ y))) x‖ ≤
      |deriv (deriv g) (φ x)| * ‖fderiv ℝ φ x‖ ^ 2 +
        |deriv g (φ x)| * ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
  have hev : fderiv ℝ (fun y ↦ g (φ y)) =ᶠ[𝓝 x] fun y ↦ deriv g (φ y) • fderiv ℝ φ y := by
    filter_upwards [hφ.continuousAt.tendsto (hg.eventually (by norm_num)),
      hφ.eventually (by norm_num)] with y hy_g hy_φ
    have hy_g' : ContDiffAt ℝ 2 g (φ y) := hy_g
    exact ((hy_g'.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (hy_φ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hdg_cd : ContDiffAt ℝ 1 (deriv g) (φ x) := by
    have hev_dg : deriv g = fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ g t) := rfl
    rw [hev_dg]
    exact ContDiff.comp_contDiffAt (φ x) (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff
      (hg.fderiv_right (m := 1) (by norm_num))
  have hdg : DifferentiableAt ℝ (deriv g) (φ x) := hdg_cd.differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun y ↦ deriv g (φ y)) (deriv (deriv g) (φ x) • fderiv ℝ φ x) x :=
    hdg.hasDerivAt.comp_hasFDerivAt x hφd.hasFDerivAt
  have hF : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsmul : HasFDerivAt (fun y ↦ deriv g (φ y) • fderiv ℝ φ y)
      (deriv g (φ x) • fderiv ℝ (fderiv ℝ φ) x +
        (deriv (deriv g) (φ x) • fderiv ℝ φ x).smulRight (fderiv ℝ φ x)) x :=
    hc.fun_smul hF
  rw [hev.fderiv_eq, hsmul.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
    norm_smul, Real.norm_eq_abs]
  have halg : |deriv g (φ x)| * ‖fderiv ℝ (fderiv ℝ φ) x‖ +
      |deriv (deriv g) (φ x)| * ‖fderiv ℝ φ x‖ * ‖fderiv ℝ φ x‖ =
      |deriv (deriv g) (φ x)| * ‖fderiv ℝ φ x‖ ^ 2 +
        |deriv g (φ x)| * ‖fderiv ℝ (fderiv ℝ φ) x‖ := by ring
  exact halg.le

/-- First Fréchet derivative norm bound for scalar-valued product `y ↦ u y * v y`. -/
theorem norm_fderiv_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun y ↦ u y * v y) x‖ ≤
      |u x| * ‖fderiv ℝ v x‖ + |v x| * ‖fderiv ℝ u x‖ := by
  rw [(hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Second Fréchet derivative norm bound for scalar-valued product `y ↦ u y * v y`. -/
theorem norm_fderiv_fderiv_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y * v y)) x‖ ≤
      |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ + 2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ +
        |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have hev : fderiv ℝ (fun y ↦ u y * v y) =ᶠ[𝓝 x]
      fun y ↦ u y • fderiv ℝ v y + v y • fderiv ℝ u y := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with y hyu hyv
    exact ((hyu.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hyv.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hud : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hu2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hv2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hb1 : ‖u x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ u x).smulRight (fderiv ℝ v x)‖ ≤
      |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ + ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
  have hb2 : ‖v x • fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ v x).smulRight (fderiv ℝ u x)‖ ≤
      |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ v x‖ * ‖fderiv ℝ u x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
  rw [hev.fderiv_eq, ((hud.hasFDerivAt.fun_smul hv2).fun_add (hvd.hasFDerivAt.fun_smul hu2)).fderiv]
  have hadd := (norm_add_le _ _).trans (add_le_add hb1 hb2)
  linarith

private lemma fderiv_norm_sub_eq {p x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ p) :
    fderiv ℝ (fun y ↦ ‖y - p‖) x = ‖x - p‖⁻¹ • innerSL ℝ (x - p) := by
  have hsq : HasFDerivAt (fun y ↦ ‖y - p‖ ^ 2) (2 • innerSL ℝ (x - p)) x :=
    ((hasFDerivAt_id x).sub_const p).norm_sq
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x - p‖ ^ 2))) (‖x - p‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_pos hr 2).ne'
  have heq : (Real.sqrt ∘ fun y ↦ ‖y - p‖ ^ 2) = fun y ↦ ‖y - p‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  have hcomp : HasFDerivAt (fun y ↦ ‖y - p‖)
      ((1 / (2 * ‖x - p‖)) • (2 • innerSL ℝ (x - p))) x := by
    have h0 := hsqrt.comp_hasFDerivAt x hsq
    rw [heq, Real.sqrt_sq hr.le] at h0
    exact h0
  rw [hcomp.fderiv]
  ext v
  simp [two_smul]
  field_simp [hr.ne']; ring

private lemma norm_fderiv_norm_sub_le {p x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ p) :
    ‖fderiv ℝ (fun y ↦ ‖y - p‖) x‖ ≤ 1 := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hdual : ‖innerSL ℝ (x - p)‖ = ‖x - p‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (x - p)
  rw [fderiv_norm_sub_eq hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
    hdual, inv_mul_cancel₀ hr.ne']

private lemma norm_fderiv_fderiv_norm_sub_le {p x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ p) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ ‖y - p‖)) x‖ ≤ 2 / ‖x - p‖ := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hev : fderiv ℝ (fun y ↦ ‖y - p‖) =ᶠ[𝓝 x] fun y ↦ ‖y - p‖⁻¹ • innerSL ℝ (y - p) := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hyne : y ≠ p := fun h ↦ by
      rw [h, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
      exact lt_irrefl _ hy
    exact fderiv_norm_sub_eq hyne
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖y - p‖) x :=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)).differentiableAt one_ne_zero
  have hinv_diff : HasFDerivAt (fun y ↦ (‖y - p‖)⁻¹)
      (fderiv ℝ (fun y ↦ (‖y - p‖)⁻¹) x) x :=
    (hnorm_diff.inv hr.ne').hasFDerivAt
  have hinv_bd : ‖fderiv ℝ (fun y ↦ (‖y - p‖)⁻¹) x‖ ≤ (‖x - p‖ ^ 2)⁻¹ := by
    have hbd := norm_fderiv_comp_real_le (g := fun t : ℝ ↦ t⁻¹)
      (φ := fun y ↦ ‖y - p‖) (x := x) (differentiableAt_inv hr.ne') hnorm_diff
    rw [(hasDerivAt_inv hr.ne').deriv, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] at hbd
    exact hbd.trans (mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg _))
      (norm_fderiv_norm_sub_le hx))
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toContinuousLinearMap
  have hD_bd : ‖D‖ ≤ 1 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry
      |>.norm_toContinuousLinearMap.le
  have hL : HasFDerivAt (fun y ↦ innerSL ℝ (y - p)) D x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - p)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const p
    have hcomp := D.hasFDerivAt.comp x hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hsmul := hinv_diff.fun_smul hL
  have hdual : ‖innerSL ℝ (x - p)‖ = ‖x - p‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (x - p)
  rw [hev.fderiv_eq, hsmul.fderiv]
  refine (norm_add_le
    (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
    ContinuousLinearMap.norm_smulRight_apply, hdual]
  have h1 : ‖x - p‖⁻¹ * ‖D‖ ≤ ‖x - p‖⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr hr.le) hD_bd
  have h2 : ‖fderiv ℝ (fun y ↦ ‖y - p‖⁻¹) x‖ * ‖x - p‖ ≤ (‖x - p‖ ^ 2)⁻¹ * ‖x - p‖ :=
    mul_le_mul_of_nonneg_right hinv_bd hr.le
  have halg : ‖x - p‖⁻¹ + (‖x - p‖ ^ 2)⁻¹ * ‖x - p‖ = 2 / ‖x - p‖ := by
    field_simp [hr.ne']; ring
  exact (add_le_add h1 h2).trans_eq halg

private lemma norm_fderiv_fermiTau_le (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fermiTau k) x‖ ≤ 1 := by
  have h := (hasGradientAt_fermiTau k x).hasFDerivAt
  rw [h.fderiv]
  simp [norm_stepDir]

private lemma fderiv_fderiv_fermiTau_eq_zero (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fermiTau k)) x = 0 := by
  have heq : fderiv ℝ (fermiTau k) =
      fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (stepDir k) :=
    funext fun y ↦ (hasGradientAt_fermiTau k y).hasFDerivAt.fderiv
  rw [heq, fderiv_const_apply]

private lemma norm_fderiv_fermiN_le (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fermiN k) x‖ ≤ 1 := by
  have h := (hasGradientAt_fermiN k x).hasFDerivAt
  rw [h.fderiv]
  simp [norm_normalDir]

private lemma fderiv_fderiv_fermiN_eq_zero (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fermiN k)) x = 0 := by
  have heq : fderiv ℝ (fermiN k) =
      fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (normalDir k) :=
    funext fun y ↦ (hasGradientAt_fermiN k y).hasFDerivAt.fderiv
  rw [heq, fderiv_const_apply]

/-- Uniform first-derivative bound on `vertexBump δ k`:
`‖fderiv ℝ (vertexBump δ k) x‖ ≤ (5 / 2) * C₁ / δ`. -/
theorem norm_fderiv_vertexBump_le {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (vertexBump δ k) x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  by_cases hlt : ‖x - orbitPt k‖ < innerRadius δ
  · have hev : vertexBump δ k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ‖y - orbitPt k‖ < innerRadius δ} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact vertexBump_eq_one_of_le hδ0 k hy.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  · have hge : innerRadius δ ≤ ‖x - orbitPt k‖ := not_lt.mp hlt
    have hxne : x ≠ orbitPt k := fun h ↦ by
      rw [h, sub_self, norm_zero] at hge
      linarith [innerRadius_pos hδ0]
    have hneg : fderiv ℝ (vertexBump δ k) x =
        -fderiv ℝ (fun y ↦ smoothStep (innerRadius δ) δ ‖y - orbitPt k‖) x := by
      have heq : vertexBump δ k =
          (fun _ ↦ (1 : ℝ)) - fun y ↦ smoothStep (innerRadius δ) δ ‖y - orbitPt k‖ :=
        funext fun y ↦ vertexBump_def δ k y
      have hdiff : DifferentiableAt ℝ
          (fun y ↦ smoothStep (innerRadius δ) δ ‖y - orbitPt k‖) x :=
        ((contDiff_smoothStep (innerRadius δ) δ (n := 1)).contDiffAt.comp x
          ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxne))).differentiableAt
          one_ne_zero
      rw [heq, fderiv_sub (differentiableAt_const 1) hdiff, fderiv_const_apply, zero_sub]
    rw [hneg, norm_neg]
    have hcomp := norm_fderiv_comp_real_le
      ((contDiff_smoothStep (innerRadius δ) δ (n := 1)).differentiable one_ne_zero _)
      (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxne)).differentiableAt
        one_ne_zero)
    have hstep := abs_deriv_smoothStep_le (innerRadius_lt hδ0) ‖x - orbitPt k‖
    rw [delta_sub_innerRadius] at hstep
    have hmul := hcomp.trans (mul_le_mul hstep (norm_fderiv_norm_sub_le hxne)
      (norm_nonneg _) (div_nonneg hC1 (by linarith)))
    refine hmul.trans_eq ?_
    field_simp [hδ0.ne']

/-- Uniform second-derivative bound on `vertexBump δ k`:
`‖fderiv ℝ (fderiv ℝ (vertexBump δ k)) x‖ ≤ ((25 / 4) * C₂ + (25 / 3) * C₁) / δ²`. -/
theorem norm_fderiv_fderiv_vertexBump_le {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ (vertexBump δ k)) x‖ ≤
      ((25 / 4 : ℝ) * smoothSwitchDerivBound 2 +
        (25 / 3 : ℝ) * smoothSwitchDerivBound 1) / δ ^ 2 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  by_cases hlt : ‖x - orbitPt k‖ < innerRadius δ
  · have hev : vertexBump δ k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ‖y - orbitPt k‖ < innerRadius δ} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact vertexBump_eq_one_of_le hδ0 k hy.le
    have hfc : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = fun _ ↦ 0 :=
      funext fun y ↦ fderiv_const_apply 1
    rw [hev.fderiv.fderiv_eq, hfc,
      fderiv_const_apply (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      norm_zero (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)]
    exact div_nonneg (by positivity) (sq_nonneg _)
  · have hge : innerRadius δ ≤ ‖x - orbitPt k‖ := not_lt.mp hlt
    have hr : 0 < ‖x - orbitPt k‖ := (innerRadius_pos hδ0).trans_le hge
    have hxne : x ≠ orbitPt k := sub_ne_zero.mp (norm_pos_iff.mp hr)
    have hev : fderiv ℝ (vertexBump δ k) =ᶠ[𝓝 x]
        fun y ↦ -fderiv ℝ (fun z ↦ smoothStep (innerRadius δ) δ ‖z - orbitPt k‖) y := by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      have hyne : y ≠ orbitPt k := fun h ↦ by
        rw [h, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
        exact lt_irrefl _ hy
      have heq : vertexBump δ k =
          (fun _ ↦ (1 : ℝ)) - fun z ↦ smoothStep (innerRadius δ) δ ‖z - orbitPt k‖ :=
        funext fun z ↦ vertexBump_def δ k z
      have hdiff : DifferentiableAt ℝ
          (fun z ↦ smoothStep (innerRadius δ) δ ‖z - orbitPt k‖) y :=
        ((contDiff_smoothStep (innerRadius δ) δ (n := 1)).contDiffAt.comp y
          ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hyne))).differentiableAt
          one_ne_zero
      rw [heq, fderiv_sub (differentiableAt_const 1) hdiff, fderiv_const_apply, zero_sub]
    rw [hev.fderiv_eq, fderiv_fun_neg, norm_neg]
    have hcomp := norm_fderiv_fderiv_comp_real_le
      (contDiff_smoothStep (innerRadius δ) δ (n := (2 : ℕ∞))).contDiffAt
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxne))
    have h1 := abs_deriv_smoothStep_le (innerRadius_lt hδ0) ‖x - orbitPt k‖
    have h2 := abs_deriv_deriv_smoothStep_le (innerRadius_lt hδ0) ‖x - orbitPt k‖
    rw [delta_sub_innerRadius] at h1 h2
    have hnr1 := norm_fderiv_norm_sub_le hxne
    have hnr2 : ‖fderiv ℝ (fderiv ℝ (fun y ↦ ‖y - orbitPt k‖)) x‖ ≤
        2 / innerRadius δ :=
      (norm_fderiv_fderiv_norm_sub_le hxne).trans
        (div_le_div_of_nonneg_left zero_le_two (innerRadius_pos hδ0) hge)
    rw [innerRadius_def] at hnr2
    have hsq1 : ‖fderiv ℝ (fun y ↦ ‖y - orbitPt k‖) x‖ ^ 2 ≤ 1 := by
      have : ‖fderiv ℝ (fun y ↦ ‖y - orbitPt k‖) x‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnr1 2
      simpa using this
    have ht1 : |deriv (deriv (smoothStep (innerRadius δ) δ)) ‖x - orbitPt k‖| *
        ‖fderiv ℝ (fun y ↦ ‖y - orbitPt k‖) x‖ ^ 2 ≤
        smoothSwitchDerivBound 2 / ((2 / 5 : ℝ) * δ) ^ 2 := by
      simpa using mul_le_mul h2 hsq1 (sq_nonneg _) (div_nonneg hC2 (sq_nonneg _))
    have ht2 : |deriv (smoothStep (innerRadius δ) δ) ‖x - orbitPt k‖| *
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ ‖y - orbitPt k‖)) x‖ ≤
        (smoothSwitchDerivBound 1 / ((2 / 5 : ℝ) * δ)) * (2 / ((3 / 5 : ℝ) * δ)) :=
      mul_le_mul h1 hnr2 (norm_nonneg _) (div_nonneg hC1 (by linarith))
    have halg : smoothSwitchDerivBound 2 / ((2 / 5 : ℝ) * δ) ^ 2 +
        (smoothSwitchDerivBound 1 / ((2 / 5 : ℝ) * δ)) * (2 / ((3 / 5 : ℝ) * δ)) =
        ((25 / 4 : ℝ) * smoothSwitchDerivBound 2 +
          (25 / 3 : ℝ) * smoothSwitchDerivBound 1) / δ ^ 2 := by
      field_simp [hδ0.ne']; ring
    exact (hcomp.trans (add_le_add ht1 ht2)).trans_eq halg

private lemma abs_deriv_axialWindow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (τ : ℝ) : |deriv (axialWindow δ k) τ| ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hr_lt : innerRadius δ < 1 - innerRadius δ := by rw [innerRadius_def]; linarith
  have hlt1 : 1 - innerRadius δ < 1 := by linarith [innerRadius_pos hδ0]
  cases k with
  | zero =>
    have heq : axialWindow δ 0 =
        smoothWindow (-δ) (-innerRadius δ) (1 - innerRadius δ) 1 :=
      funext fun u ↦ axialWindow_zero_def δ u
    rw [heq]
    have hmin : min (-innerRadius δ - (-δ)) (1 - (1 - innerRadius δ)) = (2 / 5 : ℝ) * δ := by
      rw [innerRadius_def]
      have h1 : -((3 / 5 : ℝ) * δ) - -δ = (2 / 5 : ℝ) * δ := by ring
      have h2 : 1 - (1 - (3 / 5 : ℝ) * δ) = (3 / 5 : ℝ) * δ := by ring
      rw [h1, h2, min_eq_left (by linarith)]
    have hbd := abs_deriv_smoothWindow_le (t₀ := -δ) (t₁ := -innerRadius δ)
      (t₂ := 1 - innerRadius δ) (t₃ := 1)
      (by rw [innerRadius_def]; linarith) (by rw [innerRadius_def]; linarith) hlt1 τ
    rw [hmin] at hbd
    exact hbd.trans_eq (by field_simp [hδ0.ne'])
  | succ m =>
    have heq : axialWindow δ (m + 1) =
        smoothWindow 0 (innerRadius δ) (1 - innerRadius δ) 1 :=
      funext fun u ↦ axialWindow_succ_def δ m u
    rw [heq]
    have hmin : min (innerRadius δ - 0) (1 - (1 - innerRadius δ)) = (3 / 5 : ℝ) * δ := by
      rw [innerRadius_def]; simp [sub_zero]
    have hbd := abs_deriv_smoothWindow_le (t₀ := 0) (t₁ := innerRadius δ)
      (t₂ := 1 - innerRadius δ) (t₃ := 1) (innerRadius_pos hδ0) hr_lt.le hlt1 τ
    rw [hmin] at hbd
    have halg : (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ =
        smoothSwitchDerivBound 1 / ((2 / 5 : ℝ) * δ) := by
      field_simp [hδ0.ne']
    rw [halg]
    exact hbd.trans (div_le_div_of_nonneg_left hC1 (by positivity) (by linarith))

private lemma abs_deriv_deriv_axialWindow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (τ : ℝ) :
    |deriv (deriv (axialWindow δ k)) τ| ≤ (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 := by
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have hr_lt : innerRadius δ < 1 - innerRadius δ := by rw [innerRadius_def]; linarith
  have hlt1 : 1 - innerRadius δ < 1 := by linarith [innerRadius_pos hδ0]
  cases k with
  | zero =>
    have heq : axialWindow δ 0 =
        smoothWindow (-δ) (-innerRadius δ) (1 - innerRadius δ) 1 :=
      funext fun u ↦ axialWindow_zero_def δ u
    rw [heq]
    have hmin : min (-innerRadius δ - (-δ)) (1 - (1 - innerRadius δ)) = (2 / 5 : ℝ) * δ := by
      rw [innerRadius_def]
      have h1 : -((3 / 5 : ℝ) * δ) - -δ = (2 / 5 : ℝ) * δ := by ring
      have h2 : 1 - (1 - (3 / 5 : ℝ) * δ) = (3 / 5 : ℝ) * δ := by ring
      rw [h1, h2, min_eq_left (by linarith)]
    have hbd := abs_deriv_deriv_smoothWindow_le (t₀ := -δ) (t₁ := -innerRadius δ)
      (t₂ := 1 - innerRadius δ) (t₃ := 1)
      (by rw [innerRadius_def]; linarith) (by rw [innerRadius_def]; linarith) hlt1 τ
    rw [hmin] at hbd
    exact hbd.trans_eq (by field_simp [hδ0.ne']; ring)
  | succ m =>
    have heq : axialWindow δ (m + 1) =
        smoothWindow 0 (innerRadius δ) (1 - innerRadius δ) 1 :=
      funext fun u ↦ axialWindow_succ_def δ m u
    rw [heq]
    have hmin : min (innerRadius δ - 0) (1 - (1 - innerRadius δ)) = (3 / 5 : ℝ) * δ := by
      rw [innerRadius_def]; simp [sub_zero]
    have hbd := abs_deriv_deriv_smoothWindow_le (t₀ := 0) (t₁ := innerRadius δ)
      (t₂ := 1 - innerRadius δ) (t₃ := 1) (innerRadius_pos hδ0) hr_lt.le hlt1 τ
    rw [hmin] at hbd
    have halg : (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 =
        smoothSwitchDerivBound 2 / ((2 / 5 : ℝ) * δ) ^ 2 := by
      field_simp [hδ0.ne']; ring
    rw [halg]
    refine hbd.trans (div_le_div_of_nonneg_left hC2 (by positivity) ?_)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

private lemma abs_deriv_transCutoff_le {δ : ℝ} (hδ0 : 0 < δ) (n : ℝ) :
    |deriv (transCutoff δ) n| ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hev : transCutoff δ =ᶠ[𝓝 n] fun u ↦ 1 - smoothStep (innerRadius δ) δ (-u) := by
      filter_upwards [Iio_mem_nhds hn] with u hu
      rw [transCutoff_def, abs_of_neg hu]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun u ↦ 1 - smoothStep (innerRadius δ) δ (-u))
        (deriv (smoothStep (innerRadius δ) δ) (-n)) n := by
      have hs := (contDiff_smoothStep (innerRadius δ) δ (n := 1)).differentiable
        one_ne_zero (-n) |>.hasDerivAt
      have hc : HasDerivAt (fun u ↦ smoothStep (innerRadius δ) δ (-u))
          (-deriv (smoothStep (innerRadius δ) δ) (-n)) n := by
        simpa [Function.comp_def, mul_neg_one] using hs.comp n (hasDerivAt_id' n).neg
      convert ((hasDerivAt_const n (1 : ℝ)).fun_sub hc) using 1
      ring
    rw [hd.deriv]
    have hbd := abs_deriv_smoothStep_le (innerRadius_lt hδ0) (-n)
    rw [delta_sub_innerRadius] at hbd
    exact hbd.trans_eq (by field_simp [hδ0.ne'])
  · have hev : transCutoff δ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (innerRadius_pos hδ0)) (innerRadius_pos hδ0)]
        with u hu
      exact transCutoff_eq_one_of_abs_le hδ0 (abs_lt.mpr hu).le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    positivity
  · have hev : transCutoff δ =ᶠ[𝓝 n] fun u ↦ 1 - smoothStep (innerRadius δ) δ u := by
      filter_upwards [Ioi_mem_nhds hn] with u hu
      rw [transCutoff_def, abs_of_pos hu]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun u ↦ 1 - smoothStep (innerRadius δ) δ u)
        (-deriv (smoothStep (innerRadius δ) δ) n) n := by
      have hs := (contDiff_smoothStep (innerRadius δ) δ (n := 1)).differentiable
        one_ne_zero n |>.hasDerivAt
      convert ((hasDerivAt_const n (1 : ℝ)).fun_sub hs) using 1
      ring
    rw [hd.deriv, abs_neg]
    have hbd := abs_deriv_smoothStep_le (innerRadius_lt hδ0) n
    rw [delta_sub_innerRadius] at hbd
    exact hbd.trans_eq (by field_simp [hδ0.ne'])

private lemma abs_deriv_deriv_transCutoff_le {δ : ℝ} (hδ0 : 0 < δ) (n : ℝ) :
    |deriv (deriv (transCutoff δ)) n| ≤ (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 := by
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hev : deriv (transCutoff δ) =ᶠ[𝓝 n] fun u ↦ deriv (smoothStep (innerRadius δ) δ) (-u) := by
      filter_upwards [Iio_mem_nhds hn] with u hu
      have hev_u : transCutoff δ =ᶠ[𝓝 u] fun v ↦ 1 - smoothStep (innerRadius δ) δ (-v) := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        rw [transCutoff_def, abs_of_neg hv]
      have hd : HasDerivAt (fun v ↦ 1 - smoothStep (innerRadius δ) δ (-v))
          (deriv (smoothStep (innerRadius δ) δ) (-u)) u := by
        have hs := (contDiff_smoothStep (innerRadius δ) δ (n := 1)).differentiable
          one_ne_zero (-u) |>.hasDerivAt
        have hc : HasDerivAt (fun v ↦ smoothStep (innerRadius δ) δ (-v))
            (-deriv (smoothStep (innerRadius δ) δ) (-u)) u := by
          simpa [Function.comp_def, mul_neg_one] using hs.comp u (hasDerivAt_id' u).neg
        convert ((hasDerivAt_const u (1 : ℝ)).fun_sub hc) using 1
        ring
      rw [hev_u.deriv_eq, hd.deriv]
    rw [hev.deriv_eq]
    have hcd1 : ContDiff ℝ 1 (deriv (smoothStep (innerRadius δ) δ)) := by
      have hev_d : deriv (smoothStep (innerRadius δ) δ) =
          fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
            (fderiv ℝ (smoothStep (innerRadius δ) δ) t) := rfl
      rw [hev_d]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        ((contDiff_smoothStep (innerRadius δ) δ (n := 2)).fderiv_right (m := 1) (by norm_num))
    have hd2 : HasDerivAt (fun u ↦ deriv (smoothStep (innerRadius δ) δ) (-u))
        (-deriv (deriv (smoothStep (innerRadius δ) δ)) (-n)) n := by
      have hs := (hcd1.differentiable one_ne_zero (-n)).hasDerivAt
      simpa [Function.comp_def] using hs.comp n (hasDerivAt_id' n).neg
    rw [hd2.deriv, abs_neg]
    have hbd := abs_deriv_deriv_smoothStep_le (innerRadius_lt hδ0) (-n)
    rw [delta_sub_innerRadius] at hbd
    exact hbd.trans_eq (by field_simp [hδ0.ne']; ring)
  · have hev : deriv (transCutoff δ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (innerRadius_pos hδ0)) (innerRadius_pos hδ0)]
        with u hu
      have hev_u : transCutoff δ =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact transCutoff_eq_one_of_abs_le hδ0 (abs_lt.mpr hv).le
      rw [hev_u.deriv_eq, deriv_const]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    positivity
  · have hev : deriv (transCutoff δ) =ᶠ[𝓝 n] fun u ↦ -deriv (smoothStep (innerRadius δ) δ) u := by
      filter_upwards [Ioi_mem_nhds hn] with u hu
      have hev_u : transCutoff δ =ᶠ[𝓝 u] fun v ↦ 1 - smoothStep (innerRadius δ) δ v := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        rw [transCutoff_def, abs_of_pos hv]
      have hd : HasDerivAt (fun v ↦ 1 - smoothStep (innerRadius δ) δ v)
          (-deriv (smoothStep (innerRadius δ) δ) u) u :=
        ((contDiff_smoothStep (innerRadius δ) δ (n := 1)).differentiable one_ne_zero u
          |>.hasDerivAt).const_sub 1
      rw [hev_u.deriv_eq, hd.deriv]
    have hcd1 : ContDiff ℝ 1 (deriv (smoothStep (innerRadius δ) δ)) := by
      have hev_d : deriv (smoothStep (innerRadius δ) δ) =
          fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
            (fderiv ℝ (smoothStep (innerRadius δ) δ) t) := rfl
      rw [hev_d]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        ((contDiff_smoothStep (innerRadius δ) δ (n := 2)).fderiv_right (m := 1) (by norm_num))
    have hd2 : HasDerivAt (fun u ↦ -deriv (smoothStep (innerRadius δ) δ) u)
        (-deriv (deriv (smoothStep (innerRadius δ) δ)) n) n :=
      (hcd1.differentiable one_ne_zero n).hasDerivAt.neg
    rw [hev.deriv_eq, hd2.deriv, abs_neg]
    have hbd := abs_deriv_deriv_smoothStep_le (innerRadius_lt hδ0) n
    rw [delta_sub_innerRadius] at hbd
    exact hbd.trans_eq (by field_simp [hδ0.ne']; ring)

/-- Uniform first-derivative bound on `segBump δ k`:
`‖fderiv ℝ (segBump δ k) x‖ ≤ 5 * C₁ / δ`. -/
theorem norm_fderiv_segBump_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (segBump δ k) x‖ ≤ 5 * smoothSwitchDerivBound 1 / δ := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ axialWindow δ k (fermiTau k y)
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ transCutoff δ (fermiN k y)
  have heq : segBump δ k = fun y ↦ u y * v y := funext fun y ↦ segBump_def δ k y
  have hu_cd : ContDiff ℝ 1 u := (contDiff_axialWindow δ k).comp (contDiff_fermiTau k)
  have hv_cd : ContDiff ℝ 1 v := (contDiff_transCutoff hδ0).comp (contDiff_fermiN k)
  have hu_bd : |u x| ≤ 1 := by
    have hmem := axialWindow_mem_Icc hδ0 hδ20 k (fermiTau k x)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hv_bd : |v x| ≤ 1 := by
    have hmem := transCutoff_mem_Icc δ (fermiN k x)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hdu : ‖fderiv ℝ u x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
    have h1 := norm_fderiv_comp_real_le (x := x)
      ((contDiff_axialWindow δ k (n := 1)).differentiable one_ne_zero (fermiTau k x))
      ((contDiff_fermiTau k (n := 1)).differentiable one_ne_zero x)
    exact h1.trans ((mul_le_of_le_one_right (abs_nonneg _) (norm_fderiv_fermiTau_le k x)).trans
      (abs_deriv_axialWindow_le hδ0 hδ20 k _))
  have hdv : ‖fderiv ℝ v x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
    have h1 := norm_fderiv_comp_real_le (x := x)
      ((contDiff_transCutoff hδ0 (n := 1)).differentiable one_ne_zero (fermiN k x))
      ((contDiff_fermiN k (n := 1)).differentiable one_ne_zero x)
    exact h1.trans ((mul_le_of_le_one_right (abs_nonneg _) (norm_fderiv_fermiN_le k x)).trans
      (abs_deriv_transCutoff_le hδ0 _))
  rw [heq]
  have hmul := norm_fderiv_mul_le (hu_cd.differentiable one_ne_zero x)
    (hv_cd.differentiable one_ne_zero x)
  have hb1 : |u x| * ‖fderiv ℝ v x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ :=
    (mul_le_mul hu_bd hdv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb2 : |v x| * ‖fderiv ℝ u x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ :=
    (mul_le_mul hv_bd hdu (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (hmul.trans (add_le_add hb1 hb2)).trans_eq (by ring)

/-- Uniform second-derivative bound on `segBump δ k`:
`‖fderiv ℝ (fderiv ℝ (segBump δ k)) x‖ ≤ ((25 / 2) * C₂ + (25 / 2) * C₁²) / δ²`. -/
theorem norm_fderiv_fderiv_segBump_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ (segBump δ k)) x‖ ≤
      ((25 / 2 : ℝ) * smoothSwitchDerivBound 2 +
        (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ axialWindow δ k (fermiTau k y)
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ transCutoff δ (fermiN k y)
  have heq : segBump δ k = fun y ↦ u y * v y := funext fun y ↦ segBump_def δ k y
  have hu_cd : ContDiff ℝ 2 u :=
    (contDiff_axialWindow δ k (n := (2 : ℕ∞))).comp (contDiff_fermiTau k)
  have hv_cd : ContDiff ℝ 2 v :=
    (contDiff_transCutoff hδ0 (n := (2 : ℕ∞))).comp (contDiff_fermiN k)
  have hu_bd : |u x| ≤ 1 := by
    have hmem := axialWindow_mem_Icc hδ0 hδ20 k (fermiTau k x)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hv_bd : |v x| ≤ 1 := by
    have hmem := transCutoff_mem_Icc δ (fermiN k x)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hdu : ‖fderiv ℝ u x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
    have h1 := norm_fderiv_comp_real_le (x := x)
      ((contDiff_axialWindow δ k (n := 1)).differentiable one_ne_zero (fermiTau k x))
      ((contDiff_fermiTau k (n := 1)).differentiable one_ne_zero x)
    exact h1.trans ((mul_le_of_le_one_right (abs_nonneg _) (norm_fderiv_fermiTau_le k x)).trans
      (abs_deriv_axialWindow_le hδ0 hδ20 k _))
  have hdv : ‖fderiv ℝ v x‖ ≤ (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
    have h1 := norm_fderiv_comp_real_le (x := x)
      ((contDiff_transCutoff hδ0 (n := 1)).differentiable one_ne_zero (fermiN k x))
      ((contDiff_fermiN k (n := 1)).differentiable one_ne_zero x)
    exact h1.trans ((mul_le_of_le_one_right (abs_nonneg _) (norm_fderiv_fermiN_le k x)).trans
      (abs_deriv_transCutoff_le hδ0 _))
  have hd2u : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 := by
    have h2 := norm_fderiv_fderiv_comp_real_le (x := x)
      (contDiff_axialWindow δ k (n := (2 : ℕ∞))).contDiffAt (contDiff_fermiTau k).contDiffAt
    rw [fderiv_fderiv_fermiTau_eq_zero k x,
      norm_zero (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      mul_zero, add_zero] at h2
    have hsq : ‖fderiv ℝ (fermiTau k) x‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_fermiTau_le k x) 2
    exact h2.trans (by
      simpa using mul_le_mul (abs_deriv_deriv_axialWindow_le hδ0 hδ20 k _) hsq
        (sq_nonneg _) (by positivity))
  have hd2v : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 := by
    have h2 := norm_fderiv_fderiv_comp_real_le (x := x)
      (contDiff_transCutoff hδ0 (n := (2 : ℕ∞))).contDiffAt (contDiff_fermiN k).contDiffAt
    rw [fderiv_fderiv_fermiN_eq_zero k x,
      norm_zero (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      mul_zero, add_zero] at h2
    have hsq : ‖fderiv ℝ (fermiN k) x‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_fermiN_le k x) 2
    exact h2.trans (by
      simpa using mul_le_mul (abs_deriv_deriv_transCutoff_le hδ0 _) hsq
        (sq_nonneg _) (by positivity))
  rw [heq]
  have hmul := norm_fderiv_fderiv_mul_le (hu_cd.contDiffAt (x := x)) (hv_cd.contDiffAt (x := x))
  have hb1 : |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ ≤
      (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 :=
    (mul_le_mul hu_bd hd2v (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb2 : |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 :=
    (mul_le_mul hv_bd hd2u (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb12 : 2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ ≤
      (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2 / δ ^ 2 := by
    have hprod := mul_le_mul hdu hdv (norm_nonneg _) (by positivity)
    have h2 : 2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ = 2 * (‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖) := by
      ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_left hprod zero_le_two).trans_eq ?_
    ring
  have halg : (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 +
      (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2 / δ ^ 2 +
      (25 / 4 : ℝ) * smoothSwitchDerivBound 2 / δ ^ 2 =
      ((25 / 2 : ℝ) * smoothSwitchDerivBound 2 +
        (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2 := by ring
  exact (hmul.trans (add_le_add (add_le_add hb1 hb12) hb2)).trans_eq halg

/-- Uniform first-derivative bound on `bumpSum δ`:
`‖fderiv ℝ (bumpSum δ) x‖ ≤ (25 / 2) * C₁ / δ`. -/
theorem norm_fderiv_bumpSum_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (bumpSum δ) x‖ ≤ (25 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
  obtain ⟨r, hr, k₀, i₀, _, heq⟩ := exists_ball_bumpSum_eq hδ0 hδ20 x
  have hev : bumpSum δ =ᶠ[𝓝 x]
      fun y ↦ vertexBump δ k₀ y + (segBump δ i₀ y + segBump δ (i₀ + 1) y) := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact heq y hy
  have hv := ((contDiff_vertexBump hδ0 k₀ (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have hs0 := ((contDiff_segBump hδ0 i₀ (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have hs1 := ((contDiff_segBump hδ0 (i₀ + 1) (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  rw [hev.fderiv_eq, (hv.fun_add (hs0.fun_add hs1)).fderiv]
  have htri : ‖fderiv ℝ (vertexBump δ k₀) x +
      (fderiv ℝ (segBump δ i₀) x + fderiv ℝ (segBump δ (i₀ + 1)) x)‖ ≤
      ‖fderiv ℝ (vertexBump δ k₀) x‖ +
        (‖fderiv ℝ (segBump δ i₀) x‖ + ‖fderiv ℝ (segBump δ (i₀ + 1)) x‖) :=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have halg : (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ +
      (5 * smoothSwitchDerivBound 1 / δ + 5 * smoothSwitchDerivBound 1 / δ) =
      (25 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by ring
  exact (htri.trans (add_le_add (norm_fderiv_vertexBump_le hδ0 k₀ x)
    (add_le_add (norm_fderiv_segBump_le hδ0 hδ20 i₀ x)
      (norm_fderiv_segBump_le hδ0 hδ20 (i₀ + 1) x)))).trans_eq halg

/-- Uniform second-derivative bound on `bumpSum δ`:
`‖fderiv ℝ (fderiv ℝ (bumpSum δ)) x‖ ≤ ((125 / 4) * C₂ + (25 / 3) * C₁ + 25 * C₁²) / δ²`. -/
theorem norm_fderiv_fderiv_bumpSum_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ (bumpSum δ)) x‖ ≤
      ((125 / 4 : ℝ) * smoothSwitchDerivBound 2 + (25 / 3 : ℝ) * smoothSwitchDerivBound 1 +
        25 * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2 := by
  obtain ⟨r, hr, k₀, i₀, _, heq⟩ := exists_ball_bumpSum_eq hδ0 hδ20 x
  have hev : fderiv ℝ (bumpSum δ) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (vertexBump δ k₀) y +
        (fderiv ℝ (segBump δ i₀) y + fderiv ℝ (segBump δ (i₀ + 1)) y) := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hev_y : bumpSum δ =ᶠ[𝓝 y]
        fun z ↦ vertexBump δ k₀ z + (segBump δ i₀ z + segBump δ (i₀ + 1) z) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) heq
    have hv := ((contDiff_vertexBump hδ0 k₀ (n := 1)).differentiable one_ne_zero y).hasFDerivAt
    have hs0 := ((contDiff_segBump hδ0 i₀ (n := 1)).differentiable one_ne_zero y).hasFDerivAt
    have hs1 := ((contDiff_segBump hδ0 (i₀ + 1) (n := 1)).differentiable one_ne_zero y).hasFDerivAt
    rw [hev_y.fderiv_eq, (hv.fun_add (hs0.fun_add hs1)).fderiv]
  have hv2 : HasFDerivAt (fderiv ℝ (vertexBump δ k₀))
      (fderiv ℝ (fderiv ℝ (vertexBump δ k₀)) x) x :=
    ((((contDiff_vertexBump hδ0 k₀ (n := (2 : ℕ∞))).contDiffAt (x := x)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hs02 : HasFDerivAt (fderiv ℝ (segBump δ i₀))
      (fderiv ℝ (fderiv ℝ (segBump δ i₀)) x) x :=
    ((((contDiff_segBump hδ0 i₀ (n := (2 : ℕ∞))).contDiffAt (x := x)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hs12 : HasFDerivAt (fderiv ℝ (segBump δ (i₀ + 1)))
      (fderiv ℝ (fderiv ℝ (segBump δ (i₀ + 1))) x) x :=
    ((((contDiff_segBump hδ0 (i₀ + 1) (n := (2 : ℕ∞))).contDiffAt (x := x)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [hev.fderiv_eq, (hv2.fun_add (hs02.fun_add hs12)).fderiv]
  calc ‖fderiv ℝ (fderiv ℝ (vertexBump δ k₀)) x +
        (fderiv ℝ (fderiv ℝ (segBump δ i₀)) x +
          fderiv ℝ (fderiv ℝ (segBump δ (i₀ + 1))) x)‖
      ≤ ‖fderiv ℝ (fderiv ℝ (vertexBump δ k₀)) x‖ +
          ‖fderiv ℝ (fderiv ℝ (segBump δ i₀)) x +
            fderiv ℝ (fderiv ℝ (segBump δ (i₀ + 1))) x‖ :=
        norm_add_le (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ (vertexBump δ k₀)) x‖ +
          (‖fderiv ℝ (fderiv ℝ (segBump δ i₀)) x‖ +
            ‖fderiv ℝ (fderiv ℝ (segBump δ (i₀ + 1))) x‖) :=
        add_le_add_right
          (norm_add_le (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) _ _) _
    _ ≤ ((25 / 4 : ℝ) * smoothSwitchDerivBound 2 +
          (25 / 3 : ℝ) * smoothSwitchDerivBound 1) / δ ^ 2 +
        (((25 / 2 : ℝ) * smoothSwitchDerivBound 2 +
          (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2 +
         ((25 / 2 : ℝ) * smoothSwitchDerivBound 2 +
          (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2) :=
        add_le_add (norm_fderiv_fderiv_vertexBump_le hδ0 k₀ x)
          (add_le_add (norm_fderiv_fderiv_segBump_le hδ0 hδ20 i₀ x)
            (norm_fderiv_fderiv_segBump_le hδ0 hδ20 (i₀ + 1) x))
    _ = ((125 / 4 : ℝ) * smoothSwitchDerivBound 2 + (25 / 3 : ℝ) * smoothSwitchDerivBound 1 +
          25 * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2 := by ring

/-- Uniform first-derivative bound on `tubeCutoff δ`:
`‖fderiv ℝ (tubeCutoff δ) x‖ ≤ (25 / 2) * C₁² / δ`. -/
theorem norm_fderiv_tubeCutoff_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (tubeCutoff δ) x‖ ≤ (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2 / δ := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have heq : tubeCutoff δ = fun y ↦ Real.smoothTransition (bumpSum δ y) :=
    funext fun y ↦ tubeCutoff_def δ y
  rw [heq]
  have hcomp := norm_fderiv_comp_real_le (x := x)
    (Real.smoothTransition.contDiff (n := 1) |>.differentiable one_ne_zero (bumpSum δ x))
    ((contDiff_bumpSum hδ0 hδ20 (n := 1)).differentiable one_ne_zero x)
  have hmul := hcomp.trans (mul_le_mul (abs_deriv_smoothTransition_le (bumpSum δ x))
    (norm_fderiv_bumpSum_le hδ0 hδ20 x) (norm_nonneg _) hC1)
  refine hmul.trans_eq ?_
  ring

/-- Uniform second-derivative bound on `tubeCutoff δ`:
`‖fderiv ℝ (fderiv ℝ (tubeCutoff δ)) x‖ ≤
  ((625 / 4) C₂ C₁² + (125 / 4) C₁ C₂ + (25 / 3) C₁² + 25 C₁³) / δ²`. -/
theorem norm_fderiv_fderiv_tubeCutoff_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ (tubeCutoff δ)) x‖ ≤
      ((625 / 4 : ℝ) * smoothSwitchDerivBound 2 * smoothSwitchDerivBound 1 ^ 2 +
        (125 / 4 : ℝ) * smoothSwitchDerivBound 1 * smoothSwitchDerivBound 2 +
        (25 / 3 : ℝ) * smoothSwitchDerivBound 1 ^ 2 +
        25 * smoothSwitchDerivBound 1 ^ 3) / δ ^ 2 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have heq : tubeCutoff δ = fun y ↦ Real.smoothTransition (bumpSum δ y) :=
    funext fun y ↦ tubeCutoff_def δ y
  rw [heq]
  have hcomp := norm_fderiv_fderiv_comp_real_le (x := x)
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).contDiffAt
    ((contDiff_bumpSum hδ0 hδ20 (n := (2 : ℕ∞))).contDiffAt)
  have hsq : ‖fderiv ℝ (bumpSum δ) x‖ ^ 2 ≤
      ((25 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_bumpSum_le hδ0 hδ20 x) 2
  have ht1 : |deriv (deriv Real.smoothTransition) (bumpSum δ x)| *
      ‖fderiv ℝ (bumpSum δ) x‖ ^ 2 ≤
      smoothSwitchDerivBound 2 * ((25 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ) ^ 2 :=
    mul_le_mul (abs_deriv_deriv_smoothTransition_le (bumpSum δ x)) hsq (sq_nonneg _) hC2
  have ht2 : |deriv Real.smoothTransition (bumpSum δ x)| *
      ‖fderiv ℝ (fderiv ℝ (bumpSum δ)) x‖ ≤
      smoothSwitchDerivBound 1 *
        (((125 / 4 : ℝ) * smoothSwitchDerivBound 2 + (25 / 3 : ℝ) * smoothSwitchDerivBound 1 +
          25 * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2) :=
    mul_le_mul (abs_deriv_smoothTransition_le (bumpSum δ x))
      (norm_fderiv_fderiv_bumpSum_le hδ0 hδ20 x)
      (norm_nonneg (fderiv ℝ (fderiv ℝ (bumpSum δ)) x)) hC1
  have halg : smoothSwitchDerivBound 2 * ((25 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ) ^ 2 +
      smoothSwitchDerivBound 1 *
        (((125 / 4 : ℝ) * smoothSwitchDerivBound 2 + (25 / 3 : ℝ) * smoothSwitchDerivBound 1 +
          25 * smoothSwitchDerivBound 1 ^ 2) / δ ^ 2) =
      ((625 / 4 : ℝ) * smoothSwitchDerivBound 2 * smoothSwitchDerivBound 1 ^ 2 +
        (125 / 4 : ℝ) * smoothSwitchDerivBound 1 * smoothSwitchDerivBound 2 +
        (25 / 3 : ℝ) * smoothSwitchDerivBound 1 ^ 2 +
        25 * smoothSwitchDerivBound 1 ^ 3) / δ ^ 2 := by
    field_simp [hδ0.ne']; ring
  exact (hcomp.trans (add_le_add ht1 ht2)).trans_eq halg

end

end Papers.arxiv_2609_09686
