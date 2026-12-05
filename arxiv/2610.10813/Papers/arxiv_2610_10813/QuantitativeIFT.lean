module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Quantitative Implicit Function Theorem and `C^2` Sharpness (`arXiv:2610.10813`)

Formalizes the quantitative Banach-contraction implicit function lemma (`lem:quantitative-IFT`
from `Legendre_paper.tex`) for `C^m` maps (`2 ≤ m` in `ℕ∞ω`),
both around a single base point and uniformly across a compact zero locus, together with the
`C^2 ⇏ C^3` sharpness counterexample `Φ (p, y) = y - |p| ^ (5 / 2)`, using standard Lean axioms.

## Main declarations

* `quantitative_implicit_function_unique_exists`: unique zero in `Metric.ball y₀ ρ` and
  `Metric.closedBall y₀ ρ` for every `p ∈ Metric.ball p₀ r` via Newton contraction.
* `quantitative_implicit_function_branch_contDiffOn`: any solution branch into `closedBall y₀ ρ`
  agrees with the unique branch, stays in `Metric.ball y₀ ρ`, and is `ContDiffOn ℝ m`.
* `quantitative_implicit_function`: full quantitative implicit function theorem at `(p₀, y₀)`
  yielding `ContDiffOn ℝ m g (Metric.ball p₀ r)` for `(2 : ℕ∞ω) ≤ m`.
* `quantitative_implicit_function_uniform`: uniform quantitative implicit function theorem over a
  set `K` inside a neighborhood `Nbh ⊆ U` with uniform `M, L, N, r, ρ` bounds.
* `quantitative_implicit_function_compact`: existence of uniform radii `r, ρ > 0` and local `C^m`
  implicit branches along a compact zero locus `K ⊆ U` with invertible `D_y Φ`.
* `quantitative_implicit_function_finiteDimensional`,
  `quantitative_implicit_function_compact_finiteDimensional`: finite-dimensional normed space
  specializations matching `lem:quantitative-IFT`.
* `sharpnessFun`, `sharpnessEquation`, `contDiff_sharpnessEquation`,
  `not_contDiffAt_three_sharpnessFun`,
  `not_contDiffAt_three_of_eventually_sharpnessEquation_eq_zero`: `C^2` sharpness
  counterexample `Φ (p, y) = y - |p| ^ (5 / 2)`.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Metric Set Filter ContinuousLinearMap
open scoped ContDiff NNReal Topology

public section

/-! ### Partial derivative helpers on product spaces -/

section Helpers

private lemma hasFDerivAt_prod_snd {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : P) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ (p, y')) (ContinuousLinearMap.inr ℝ P Y) y := by
  refine ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y)).congr_fderiv ?_
  ext v <;> simp

private lemma hasFDerivAt_prod_fst {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : P) (y : Y) :
    HasFDerivAt (fun p' : P ↦ (p', y)) (ContinuousLinearMap.inl ℝ P Y) p := by
  refine ((hasFDerivAt_id p).prodMk (hasFDerivAt_const y p)).congr_fderiv ?_
  ext v <;> simp

private lemma fderiv_slice_snd_eq {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : P × Y → Z} {p : P} {y : Y} (hΦ : DifferentiableAt ℝ Φ (p, y)) :
    fderiv ℝ (fun y' ↦ Φ (p, y')) y = fderiv ℝ Φ (p, y) ∘L ContinuousLinearMap.inr ℝ P Y :=
  (hΦ.hasFDerivAt.comp y (hasFDerivAt_prod_snd p y)).fderiv

private lemma fderiv_slice_fst_eq {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : P × Y → Z} {p : P} {y : Y} (hΦ : DifferentiableAt ℝ Φ (p, y)) :
    fderiv ℝ (fun p' ↦ Φ (p', y)) p = fderiv ℝ Φ (p, y) ∘L ContinuousLinearMap.inl ℝ P Y :=
  (hΦ.hasFDerivAt.comp p (hasFDerivAt_prod_fst p y)).fderiv

private lemma norm_prod_sub_le_add {P Y : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup Y]
    {p p₀ : P} {y y₀ : Y} {r ρ : ℝ}
    (hp : p ∈ Metric.closedBall p₀ r) (hy : y ∈ Metric.closedBall y₀ ρ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    ‖(p, y) - (p₀, y₀)‖ ≤ r + ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hp hy
  rw [Prod.norm_def]
  exact max_le (hp.trans (le_add_of_nonneg_right hρ)) (hy.trans (le_add_of_nonneg_left hr))

private lemma opNorm_inl_le_one {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ‖ContinuousLinearMap.inl ℝ P Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  simp [Prod.norm_def]

private lemma opNorm_inr_le_one {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ‖ContinuousLinearMap.inr ℝ P Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  simp [Prod.norm_def]

private lemma m_ne_zero_of_one_le {m : ℕ∞ω} (hm : (1 : ℕ∞ω) ≤ m) : m ≠ 0 := by
  intro h0
  rw [h0] at hm
  exact absurd hm (by decide)

private lemma one_le_of_two_le {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m) : (1 : ℕ∞ω) ≤ m :=
  le_trans (by decide) hm

private lemma mul_norm_sub_le_half {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A B : Y →L[ℝ] Z} {p p₀ : P} {y y₀ : Y} {r ρ M L : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hp : p ∈ Metric.closedBall p₀ r) (hy : y ∈ Metric.closedBall y₀ ρ)
    (hM : ‖A.inverse‖ ≤ M) (hL : ‖B - A‖ ≤ L * ‖(p, y) - (p₀, y₀)‖)
    (hML : M * L * (r + ρ) ≤ 1 / 2) :
    M * ‖B - A‖ ≤ 1 / 2 := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  rcases eq_or_lt_of_le (norm_nonneg ((p, y) - (p₀, y₀))) with hz | hz_pos
  · have hzero : ‖B - A‖ = 0 := by
      rw [← hz, mul_zero] at hL
      exact le_antisymm hL (norm_nonneg _)
    rw [hzero, mul_zero]
    norm_num
  · have hL₀ : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hL) hz_pos
    have h_prod : ‖(p, y) - (p₀, y₀)‖ ≤ r + ρ := norm_prod_sub_le_add hp hy hr hρ
    calc M * ‖B - A‖ ≤ M * (L * ‖(p, y) - (p₀, y₀)‖) := mul_le_mul_of_nonneg_left hL hM₀
      _ ≤ M * (L * (r + ρ)) := by gcongr
      _ = M * L * (r + ρ) := by ring
      _ ≤ 1 / 2 := hML

end Helpers

/-! ### Quantitative implicit function theorem -/

section QuantitativeIFT

/-- **Quantitative existence and uniqueness** (Newton contraction on a closed ball):
if `Φ` is `C^m` (`1 ≤ m`) on an open set `U` containing `closedBall p₀ r ×ˢ closedBall y₀ ρ`,
`Φ (p₀, y₀) = 0`, `A := D_y Φ(p₀, y₀)` is invertible with `‖A⁻¹‖ ≤ M`, `‖D_y Φ(p, y) - A‖ ≤ L *
‖(p, y) - (p₀, y₀)‖`, `‖D_p Φ(p, y₀)‖ ≤ N`, `M * L * (r + ρ) ≤ 1 / 2`, and `M * N * r ≤ ρ / 2`,
then for every `p ∈ ball p₀ r`, `Φ (p, y) = 0` has a unique solution in `closedBall y₀ ρ`, and
this solution lies in `ball y₀ ρ`. -/
theorem quantitative_implicit_function_unique_exists
    {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ∞ω} (hm : (1 : ℕ∞ω) ≤ m)
    {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z} (hΦ : ContDiffOn ℝ m Φ U)
    {p₀ : P} {y₀ : Y} {r ρ M L N : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsub : Metric.closedBall p₀ r ×ˢ Metric.closedBall y₀ ρ ⊆ U)
    (hΦ₀ : Φ (p₀, y₀) = 0)
    (hinv : (fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).IsInvertible)
    (hM : ‖(fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).inverse‖ ≤ M)
    (hL : ∀ p ∈ Metric.closedBall p₀ r, ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖fderiv ℝ (fun y' ↦ Φ (p, y')) y - fderiv ℝ (fun y' ↦ Φ (p₀, y')) y₀‖ ≤
        L * ‖(p, y) - (p₀, y₀)‖)
    (hN : ∀ p ∈ Metric.closedBall p₀ r, ‖fderiv ℝ (fun p' ↦ Φ (p', y₀)) p‖ ≤ N)
    (hML : M * L * (r + ρ) ≤ 1 / 2)
    (hMN : M * N * r ≤ ρ / 2) :
    (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.ball y₀ ρ, Φ (p, y) = 0) ∧
    (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.closedBall y₀ ρ, Φ (p, y) = 0) := by
  have hm₀ : m ≠ 0 := m_ne_zero_of_one_le hm
  set A : Y →L[ℝ] Z := fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN p₀ (Metric.mem_closedBall_self hr.le))
  have hΦ_diff : ∀ p ∈ Metric.closedBall p₀ r, ∀ y ∈ Metric.closedBall y₀ ρ,
      DifferentiableAt ℝ Φ (p, y) := fun p hp y hy ↦
    (hΦ.contDiffAt (hU.mem_nhds (hsub ⟨hp, hy⟩))).differentiableAt hm₀
  have hkey : ∀ p ∈ Metric.ball p₀ r, ∃ y ∈ Metric.ball y₀ ρ,
      Φ (p, y) = 0 ∧ ∀ y' ∈ Metric.closedBall y₀ ρ, Φ (p, y') = 0 → y' = y := by
    intro p hp
    have hp_cb : p ∈ Metric.closedBall p₀ r := Metric.ball_subset_closedBall hp
    let T : Y → Y := fun y ↦ y - A.inverse (Φ (p, y))
    have hT_deriv : ∀ y ∈ Metric.closedBall y₀ ρ,
        HasFDerivAt T (.id ℝ Y - A.inverse.comp (fderiv ℝ (fun y' ↦ Φ (p, y')) y)) y := by
      intro y hy
      have hΦy : DifferentiableAt ℝ (fun y' ↦ Φ (p, y')) y :=
        (hΦ_diff p hp_cb y hy).comp y (hasFDerivAt_prod_snd p y).differentiableAt
      exact (hasFDerivAt_id y).sub (A.inverse.hasFDerivAt.comp y hΦy.hasFDerivAt)
    have hT_bound : ∀ y ∈ Metric.closedBall y₀ ρ,
        ‖.id ℝ Y - A.inverse.comp (fderiv ℝ (fun y' ↦ Φ (p, y')) y)‖ ≤ 1 / 2 := by
      intro y hy
      have hid : .id ℝ Y - A.inverse.comp (fderiv ℝ (fun y' ↦ Φ (p, y')) y) =
          A.inverse.comp (A - fderiv ℝ (fun y' ↦ Φ (p, y')) y) := by
        ext v
        simp [ContinuousLinearMap.comp_sub, hinv.inverse_apply_self]
      rw [hid]
      have h1 : ‖A.inverse.comp (A - fderiv ℝ (fun y' ↦ Φ (p, y')) y)‖ ≤
          ‖A.inverse‖ * ‖fderiv ℝ (fun y' ↦ Φ (p, y')) y - A‖ := by
        rw [norm_sub_rev]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      refine h1.trans ?_
      exact (mul_le_mul_of_nonneg_right hM (norm_nonneg _)).trans
        (mul_norm_sub_le_half hr.le hρ.le hp_cb hy hM (hL p hp_cb y hy) hML)
    have hT_lip : LipschitzOnWith (1 / 2 : ℝ≥0) T (Metric.closedBall y₀ ρ) := by
      refine (convex_closedBall y₀ ρ).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun y hy ↦ (hT_deriv y hy).hasFDerivWithinAt) (fun y hy ↦ ?_)
      change (‖.id ℝ Y - A.inverse.comp (fderiv ℝ (fun y' ↦ Φ (p, y')) y)‖ : ℝ) ≤ (1 / 2 : ℝ≥0)
      simpa using hT_bound y hy
    have hΦ_p_lip : ‖Φ (p, y₀) - Φ (p₀, y₀)‖ ≤ N * ‖p - p₀‖ := by
      have hy₀_cb : y₀ ∈ Metric.closedBall y₀ ρ := Metric.mem_closedBall_self hρ.le
      have hp₀_cb : p₀ ∈ Metric.closedBall p₀ r := Metric.mem_closedBall_self hr.le
      refine (convex_closedBall p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun q ↦ Φ (q, y₀)) (f' := fun q ↦ fderiv ℝ (fun p' ↦ Φ (p', y₀)) q)
        (fun q hq ↦ ?_) (fun q hq ↦ hN q hq) hp₀_cb hp_cb
      have hΦq : DifferentiableAt ℝ (fun p' ↦ Φ (p', y₀)) q :=
        (hΦ_diff q hq y₀ hy₀_cb).comp q (hasFDerivAt_prod_fst q y₀).differentiableAt
      exact hΦq.hasFDerivAt.hasFDerivWithinAt
    have hT_y0 : dist (T y₀) y₀ < ρ / 2 := by
      have hdist : dist (T y₀) y₀ = ‖A.inverse (Φ (p, y₀))‖ := by simp [T]
      rw [hdist]
      have h1 : ‖A.inverse (Φ (p, y₀))‖ ≤ M * N * ‖p - p₀‖ := by
        have h0 : Φ (p, y₀) = Φ (p, y₀) - Φ (p₀, y₀) := by rw [hΦ₀, sub_zero]
        calc ‖A.inverse (Φ (p, y₀))‖
            ≤ ‖A.inverse‖ * ‖Φ (p, y₀)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A.inverse‖ * ‖Φ (p, y₀) - Φ (p₀, y₀)‖ := by rw [← h0]
          _ ≤ ‖A.inverse‖ * (N * ‖p - p₀‖) := mul_le_mul_of_nonneg_left hΦ_p_lip (norm_nonneg _)
          _ ≤ M * (N * ‖p - p₀‖) := by gcongr
          _ = M * N * ‖p - p₀‖ := by ring
      refine h1.trans_lt ?_
      rcases eq_or_lt_of_le (mul_nonneg hM₀ hN₀) with hMN0 | hMN_pos
      · rw [← hMN0, zero_mul]; exact half_pos hρ
      · rw [Metric.mem_ball, dist_eq_norm] at hp
        exact (mul_lt_mul_of_pos_left hp hMN_pos).trans_le hMN
    have hT_ball : ∀ y ∈ Metric.closedBall y₀ ρ, T y ∈ Metric.ball y₀ ρ := by
      intro y hy
      rw [Metric.mem_ball]
      have hdy : dist y y₀ ≤ ρ := Metric.mem_closedBall.mp hy
      have hlip : ((1 / 2 : ℝ≥0) : ℝ) * dist y y₀ ≤ (1 / 2 : ℝ) * ρ := by norm_num; linarith
      calc dist (T y) y₀ ≤ dist (T y) (T y₀) + dist (T y₀) y₀ := dist_triangle _ _ _
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y y₀ + dist (T y₀) y₀ := by
            gcongr; exact hT_lip.dist_le_mul y hy y₀ (Metric.mem_closedBall_self hρ.le)
        _ < (1 / 2 : ℝ) * ρ + ρ / 2 := by linarith
        _ = ρ := by ring
    have hT_maps : Set.MapsTo T (Metric.closedBall y₀ ρ) (Metric.closedBall y₀ ρ) :=
      fun y hy ↦ Metric.ball_subset_closedBall (hT_ball y hy)
    have hT_contr : ContractingWith (1 / 2 : ℝ≥0)
        (hT_maps.restrict T (Metric.closedBall y₀ ρ) (Metric.closedBall y₀ ρ)) :=
      ⟨by norm_num, hT_lip.mapsToRestrict hT_maps⟩
    obtain ⟨y, hy_cb, hy_fix, -, -⟩ := hT_contr.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hT_maps (Metric.mem_closedBall_self hρ.le)
      (edist_ne_top _ _)
    have hy_ball : y ∈ Metric.ball y₀ ρ := by
      have := hT_ball y hy_cb; rwa [hy_fix.eq] at this
    have hfix_iff : ∀ z : Y, Function.IsFixedPt T z ↔ Φ (p, z) = 0 := by
      intro z
      change z - A.inverse (Φ (p, z)) = z ↔ Φ (p, z) = 0
      rw [sub_eq_self]
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, map_zero]⟩
      have := congrArg A hz; rwa [hinv.self_apply_inverse, map_zero] at this
    refine ⟨y, hy_ball, (hfix_iff y).mp hy_fix, fun y' hy'_cb hΦy' ↦ ?_⟩
    have h1 : Function.IsFixedPt
        (hT_maps.restrict T (Metric.closedBall y₀ ρ) (Metric.closedBall y₀ ρ)) ⟨y', hy'_cb⟩ :=
      Subtype.ext ((hfix_iff y').mpr hΦy').eq
    have h2 : Function.IsFixedPt
        (hT_maps.restrict T (Metric.closedBall y₀ ρ) (Metric.closedBall y₀ ρ)) ⟨y, hy_cb⟩ :=
      Subtype.ext hy_fix.eq
    exact congrArg Subtype.val (hT_contr.fixedPoint_unique' h1 h2)
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨y, hy_ball, hΦy, hy_uniq⟩ := hkey p hp
    exact ⟨y, ⟨hy_ball, hΦy⟩, fun y' ⟨hy'_ball, hΦy'⟩ ↦
      hy_uniq y' (Metric.ball_subset_closedBall hy'_ball) hΦy'⟩
  · obtain ⟨y, hy_ball, hΦy, hy_uniq⟩ := hkey p hp
    exact ⟨y, ⟨Metric.ball_subset_closedBall hy_ball, hΦy⟩, fun y' ⟨hy'_cb, hΦy'⟩ ↦
      hy_uniq y' hy'_cb hΦy'⟩

/-- **Smoothness of any implicit branch** under the quantitative hypotheses:
if `g : P → Y` maps `ball p₀ r` into `closedBall y₀ ρ` and solves `Φ (p, g p) = 0` on
`ball p₀ r`, then `g p₀ = y₀`, `g p ∈ ball y₀ ρ` for all `p ∈ ball p₀ r`, and
`ContDiffOn ℝ m g (Metric.ball p₀ r)`. -/
theorem quantitative_implicit_function_branch_contDiffOn
    {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m)
    {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z} (hΦ : ContDiffOn ℝ m Φ U)
    {p₀ : P} {y₀ : Y} {r ρ M L N : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsub : Metric.closedBall p₀ r ×ˢ Metric.closedBall y₀ ρ ⊆ U)
    (hΦ₀ : Φ (p₀, y₀) = 0)
    (hinv : (fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).IsInvertible)
    (hM : ‖(fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).inverse‖ ≤ M)
    (hL : ∀ p ∈ Metric.closedBall p₀ r, ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖fderiv ℝ (fun y' ↦ Φ (p, y')) y - fderiv ℝ (fun y' ↦ Φ (p₀, y')) y₀‖ ≤
        L * ‖(p, y) - (p₀, y₀)‖)
    (hN : ∀ p ∈ Metric.closedBall p₀ r, ‖fderiv ℝ (fun p' ↦ Φ (p', y₀)) p‖ ≤ N)
    (hML : M * L * (r + ρ) ≤ 1 / 2)
    (hMN : M * N * r ≤ ρ / 2)
    {g : P → Y}
    (hg : ∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.closedBall y₀ ρ ∧ Φ (p, g p) = 0) :
    g p₀ = y₀ ∧
    (∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.ball y₀ ρ) ∧
    ContDiffOn ℝ m g (Metric.ball p₀ r) := by
  have hm1 : (1 : ℕ∞ω) ≤ m := one_le_of_two_le hm
  have hm₀ : m ≠ 0 := m_ne_zero_of_one_le hm1
  obtain ⟨huniq_open, huniq_closed⟩ := quantitative_implicit_function_unique_exists
    hm1 hU hΦ hr hρ hsub hΦ₀ hinv hM hL hN hML hMN
  have hg_ball : ∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.ball y₀ ρ := by
    intro p hp
    obtain ⟨y, ⟨hy_ball, hΦy⟩, _⟩ := huniq_open p hp
    obtain ⟨y', _, hy'_uniq⟩ := huniq_closed p hp
    have hgy : g p = y' := hy'_uniq (g p) (hg p hp)
    have hyy : y = y' := hy'_uniq y ⟨Metric.ball_subset_closedBall hy_ball, hΦy⟩
    rwa [hgy, ← hyy]
  have hg₀ : g p₀ = y₀ := by
    obtain ⟨_, _, hy_uniq⟩ := huniq_closed p₀ (Metric.mem_ball_self hr)
    exact (hy_uniq (g p₀) (hg p₀ (Metric.mem_ball_self hr))).trans
      (hy_uniq y₀ ⟨Metric.mem_closedBall_self hρ.le, hΦ₀⟩).symm
  have hg_cd : ContDiffOn ℝ m g (Metric.ball p₀ r) := by
    intro p hp
    have hp_cb : p ∈ Metric.closedBall p₀ r := Metric.ball_subset_closedBall hp
    have hy_ball : g p ∈ Metric.ball y₀ ρ := hg_ball p hp
    have hy_cb : g p ∈ Metric.closedBall y₀ ρ := Metric.ball_subset_closedBall hy_ball
    have hmemU : (p, g p) ∈ U := hsub ⟨hp_cb, hy_cb⟩
    have hΦ_at : ContDiffAt ℝ m Φ (p, g p) := hΦ.contDiffAt (hU.mem_nhds hmemU)
    have hΦ_diff : DifferentiableAt ℝ Φ (p, g p) := hΦ_at.differentiableAt hm₀
    set A : Y →L[ℝ] Z := fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀
    set B : Y →L[ℝ] Z := fderiv ℝ (fun y' ↦ Φ (p, y')) (g p)
    have hBA_lt : M * ‖B - A‖ < 1 :=
      lt_of_le_of_lt
        (mul_norm_sub_le_half hr.le hρ.le hp_cb hy_cb hM (hL p hp_cb (g p) hy_cb) hML)
        (by norm_num)
    have hB_inv : B.IsInvertible := hinv.of_mul_norm_sub_lt hM hBA_lt
    have hB_eq : fderiv ℝ Φ (p, g p) ∘L ContinuousLinearMap.inr ℝ P Y = B :=
      (fderiv_slice_snd_eq hΦ_diff).symm
    have hinv_p : (fderiv ℝ Φ (p, g p) ∘L ContinuousLinearMap.inr ℝ P Y).IsInvertible := by
      rw [hB_eq]
      exact hB_inv
    let ψ : P → Y := hΦ_at.implicitFunction hm₀ hinv_p
    have hψ_cd : ContDiffAt ℝ m ψ p := hΦ_at.contDiffAt_implicitFunction hm₀ hinv_p
    have hψ_self : ψ p = g p := hΦ_at.implicitFunction_apply_self hm₀ hinv_p
    have hψ_eq : ∀ᶠ p' in 𝓝 p, Φ (p', ψ p') = Φ (p, g p) :=
      hΦ_at.eventually_apply_implicitFunction hm₀ hinv_p
    have hψ_cont : ContinuousAt ψ p := hψ_cd.continuousAt
    have hp_nhds : ∀ᶠ p' in 𝓝 p, p' ∈ Metric.ball p₀ r := Metric.isOpen_ball.mem_nhds hp
    have hψ_ball : ∀ᶠ p' in 𝓝 p, ψ p' ∈ Metric.ball y₀ ρ :=
      hψ_cont.tendsto.eventually (Metric.isOpen_ball.mem_nhds (hψ_self.symm ▸ hy_ball))
    have h_ev : g =ᶠ[𝓝 p] ψ := by
      filter_upwards [hp_nhds, hψ_ball, hψ_eq] with p' hp' hψ' hΦ'
      have hΦp' : Φ (p', ψ p') = 0 := hΦ'.trans (hg p hp).2
      obtain ⟨y', _, hy'_uniq⟩ := huniq_open p' hp'
      have hg_eq : g p' = y' := hy'_uniq (g p') ⟨hg_ball p' hp', (hg p' hp').2⟩
      have hψ_eq' : ψ p' = y' := hy'_uniq (ψ p') ⟨hψ', hΦp'⟩
      exact hg_eq.trans hψ_eq'.symm
    exact (hψ_cd.congr_of_eventuallyEq h_ev).contDiffWithinAt
  exact ⟨hg₀, hg_ball, hg_cd⟩

/-- **Quantitative implicit function theorem** (`lem:quantitative-IFT`, single-basepoint form):
under the quantitative contraction and perturbation bounds around `(p₀, y₀)`, on `Metric.ball p₀ r`
there is a unique branch `g : P → Y` into `Metric.ball y₀ ρ` (also unique in `closedBall y₀ ρ`)
satisfying `Φ (p, g p) = 0`, `g p₀ = y₀`, and `ContDiffOn ℝ m g (Metric.ball p₀ r)` for any
`(2 : ℕ∞ω) ≤ m`. -/
theorem quantitative_implicit_function
    {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m)
    {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z} (hΦ : ContDiffOn ℝ m Φ U)
    {p₀ : P} {y₀ : Y} {r ρ M L N : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsub : Metric.closedBall p₀ r ×ˢ Metric.closedBall y₀ ρ ⊆ U)
    (hΦ₀ : Φ (p₀, y₀) = 0)
    (hinv : (fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).IsInvertible)
    (hM : ‖(fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).inverse‖ ≤ M)
    (hL : ∀ p ∈ Metric.closedBall p₀ r, ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖fderiv ℝ (fun y' ↦ Φ (p, y')) y - fderiv ℝ (fun y' ↦ Φ (p₀, y')) y₀‖ ≤
        L * ‖(p, y) - (p₀, y₀)‖)
    (hN : ∀ p ∈ Metric.closedBall p₀ r, ‖fderiv ℝ (fun p' ↦ Φ (p', y₀)) p‖ ≤ N)
    (hML : M * L * (r + ρ) ≤ 1 / 2)
    (hMN : M * N * r ≤ ρ / 2) :
    (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.ball y₀ ρ, Φ (p, y) = 0) ∧
    (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.closedBall y₀ ρ, Φ (p, y) = 0) ∧
    ∃ g : P → Y,
      g p₀ = y₀ ∧
      (∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.ball y₀ ρ ∧ Φ (p, g p) = 0) ∧
      ContDiffOn ℝ m g (Metric.ball p₀ r) := by
  classical
  have hm1 : (1 : ℕ∞ω) ≤ m := one_le_of_two_le hm
  obtain ⟨huniq_open, huniq_closed⟩ := quantitative_implicit_function_unique_exists
    hm1 hU hΦ hr hρ hsub hΦ₀ hinv hM hL hN hML hMN
  let g : P → Y := fun p ↦ if hp : p ∈ Metric.ball p₀ r then
    Classical.choose (huniq_open p hp) else y₀
  have hg_spec : ∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.closedBall y₀ ρ ∧ Φ (p, g p) = 0 := by
    intro p hp
    have hch := Classical.choose_spec (huniq_open p hp)
    dsimp only [g]
    split_ifs
    exact ⟨Metric.ball_subset_closedBall hch.1.1, hch.1.2⟩
  obtain ⟨hg₀, hg_ball, hg_cd⟩ := quantitative_implicit_function_branch_contDiffOn
    hm hU hΦ hr hρ hsub hΦ₀ hinv hM hL hN hML hMN hg_spec
  refine ⟨huniq_open, huniq_closed, g, hg₀, fun p hp ↦ ⟨hg_ball p hp, (hg_spec p hp).2⟩, hg_cd⟩

/-- **Uniform quantitative implicit function lemma** (`lem:quantitative-IFT`, uniform-bounds form
on a set `K` with neighborhood `Nbh ⊆ U`): given `M`, `L`, `N`, `r`, `ρ > 0` satisfying
`M * L * (r + ρ) ≤ 1 / 2`, `M * N * r ≤ ρ / 2`, and `closedBall ζ.1 r ×ˢ closedBall ζ.2 ρ ⊆ Nbh`
for all `ζ ∈ K`, every `(p₀, y₀) ∈ K` admits a unique `C^m` implicit branch on `ball p₀ r` into
`ball y₀ ρ`. -/
theorem quantitative_implicit_function_uniform
    {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m)
    {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z} (hΦ : ContDiffOn ℝ m Φ U)
    {K Nbh : Set (P × Y)} (hNbh_sub : Nbh ⊆ U)
    {r ρ M L N : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hK₀ : ∀ ζ ∈ K, Φ ζ = 0)
    (hinv : ∀ ζ ∈ K, (fderiv ℝ (fun y ↦ Φ (ζ.1, y)) ζ.2).IsInvertible)
    (hM : ∀ ζ ∈ K, ‖(fderiv ℝ (fun y ↦ Φ (ζ.1, y)) ζ.2).inverse‖ ≤ M)
    (hL : ∀ z₁ ∈ Nbh, ∀ z₂ ∈ Nbh,
      ‖fderiv ℝ (fun y ↦ Φ (z₁.1, y)) z₁.2 - fderiv ℝ (fun y ↦ Φ (z₂.1, y)) z₂.2‖ ≤
        L * ‖z₁ - z₂‖)
    (hN : ∀ z ∈ Nbh, ‖fderiv ℝ (fun p ↦ Φ (p, z.2)) z.1‖ ≤ N)
    (hball_sub : ∀ ζ ∈ K, Metric.closedBall ζ.1 r ×ˢ Metric.closedBall ζ.2 ρ ⊆ Nbh)
    (hML : M * L * (r + ρ) ≤ 1 / 2)
    (hMN : M * N * r ≤ ρ / 2) :
    ∀ ζ ∈ K,
      (∀ p ∈ Metric.ball ζ.1 r, ∃! y ∈ Metric.ball ζ.2 ρ, Φ (p, y) = 0) ∧
      (∀ p ∈ Metric.ball ζ.1 r, ∃! y ∈ Metric.closedBall ζ.2 ρ, Φ (p, y) = 0) ∧
      ∃ g : P → Y,
        g ζ.1 = ζ.2 ∧
        (∀ p ∈ Metric.ball ζ.1 r, g p ∈ Metric.ball ζ.2 ρ ∧ Φ (p, g p) = 0) ∧
        ContDiffOn ℝ m g (Metric.ball ζ.1 r) := by
  intro ζ hζ
  have hsubζ : Metric.closedBall ζ.1 r ×ˢ Metric.closedBall ζ.2 ρ ⊆ Nbh := hball_sub ζ hζ
  have hζ_mem : ζ ∈ Nbh :=
    hsubζ ⟨Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self hρ.le⟩
  refine quantitative_implicit_function hm hU hΦ hr hρ (hsubζ.trans hNbh_sub) (hK₀ ζ hζ)
    (hinv ζ hζ) (hM ζ hζ) (fun p hp y hy ↦ hL (p, y) (hsubζ ⟨hp, hy⟩) ζ hζ_mem)
    (fun p hp ↦ hN (p, ζ.2) (hsubζ ⟨hp, Metric.mem_closedBall_self hρ.le⟩)) hML hMN

/-- **Compact-set quantitative implicit function lemma** (`lem:quantitative-IFT`):
if `Φ : P × Y → Z` is `C^m` (`(2 : ℕ∞ω) ≤ m`) on an open set `U`, `K ⊆ U` is compact with
`Φ ≡ 0` on `K`, and `D_y Φ` is invertible at every point of `K`, then there exist uniform radii
`r > 0` and `ρ > 0` (independent of `ζ ∈ K`) such that for every `ζ ∈ K` and `p ∈ ball ζ.1 r`,
`Φ (p, y) = 0` has a unique solution in `ball ζ.2 ρ` (and in `closedBall ζ.2 ρ`), forming a
`ContDiffOn ℝ m` branch on `ball ζ.1 r`. -/
theorem quantitative_implicit_function_compact
    {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m)
    {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z} (hΦ : ContDiffOn ℝ m Φ U)
    {K : Set (P × Y)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hK₀ : ∀ ζ ∈ K, Φ ζ = 0)
    (hinv : ∀ ζ ∈ K, (fderiv ℝ (fun y ↦ Φ (ζ.1, y)) ζ.2).IsInvertible) :
    ∃ r > 0, ∃ ρ > 0, ∀ ζ ∈ K,
      (∀ p ∈ Metric.ball ζ.1 r, ∃! y ∈ Metric.ball ζ.2 ρ, Φ (p, y) = 0) ∧
      (∀ p ∈ Metric.ball ζ.1 r, ∃! y ∈ Metric.closedBall ζ.2 ρ, Φ (p, y) = 0) ∧
      ∃ g : P → Y,
        g ζ.1 = ζ.2 ∧
        (∀ p ∈ Metric.ball ζ.1 r, g p ∈ Metric.ball ζ.2 ρ ∧ Φ (p, g p) = 0) ∧
        ContDiffOn ℝ m g (Metric.ball ζ.1 r) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, fun _ h ↦ h.elim⟩
  have hm₀ : m ≠ 0 := m_ne_zero_of_one_le (one_le_of_two_le hm)
  have hΦ2 : ContDiffOn ℝ 2 Φ U := hΦ.of_le hm
  have hDf_cd : ContDiffOn ℝ 1 (fderiv ℝ Φ) U :=
    hΦ2.fderiv_of_isOpen hU (m := (1 : ℕ∞ω)) (by norm_num)
  have hDy_cont : ContinuousOn
      (fun z : P × Y ↦ (fderiv ℝ Φ z ∘L ContinuousLinearMap.inr ℝ P Y).inverse) K := by
    intro z hz
    have hcomp : ContDiffAt ℝ 0
        (fun w : P × Y ↦ fderiv ℝ Φ w ∘L ContinuousLinearMap.inr ℝ P Y) z := by
      have hzU : z ∈ U := hKU hz
      have hdf : ContDiffAt ℝ 1 (fderiv ℝ Φ) z := hDf_cd.contDiffAt (hU.mem_nhds hzU)
      exact (((ContinuousLinearMap.compL ℝ Y (P × Y) Z).flip
        (ContinuousLinearMap.inr ℝ P Y)).contDiff.contDiffAt.comp z (hdf.of_le (by simp)))
    have hinv_z : (fderiv ℝ Φ z ∘L ContinuousLinearMap.inr ℝ P Y).IsInvertible := by
      have hdiff_z : DifferentiableAt ℝ Φ z :=
        (hΦ.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt hm₀
      rw [← fderiv_slice_snd_eq hdiff_z]
      exact hinv z hz
    exact (hcomp.clm_inverse hinv_z).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀_bound⟩ := hK.exists_bound_of_continuousOn hDy_cont
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ ζ ∈ K, ‖(fderiv ℝ (fun y ↦ Φ (ζ.1, y)) ζ.2).inverse‖ ≤ M := by
    intro ζ hζ
    have hdiff_ζ : DifferentiableAt ℝ Φ ζ :=
      (hΦ.contDiffAt (hU.mem_nhds (hKU hζ))).differentiableAt hm₀
    rw [fderiv_slice_snd_eq hdiff_ζ]
    exact (hM₀_bound ζ hζ).trans (le_max_left _ _)
  have hloc : ∀ ζ ∈ K, ∃ δ > 0, ∃ Lζ ≥ 0, ∃ Nζ ≥ 0,
      Metric.ball ζ δ ⊆ U ∧
      (∀ z₁ ∈ Metric.ball ζ δ, ∀ z₂ ∈ Metric.ball ζ δ,
        ‖fderiv ℝ Φ z₁ - fderiv ℝ Φ z₂‖ ≤ Lζ * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.ball ζ δ, ‖fderiv ℝ Φ z‖ ≤ Nζ) := by
    intro ζ hζ
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ Φ) ζ := hDf_cd.contDiffAt (hU.mem_nhds (hKU hζ))
    obtain ⟨f'', u, hu_nhds, hf''_cont, hf''_deriv⟩ := contDiffAt_one_iff.mp hdf
    have hDf_cont : ContinuousAt (fderiv ℝ Φ) ζ := hdf.continuousAt
    obtain ⟨δ₁, hδ₁, hsub₁⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds (hKU hζ)) hu_nhds)
    have hf''_nhds : ∀ᶠ z in 𝓝 ζ, ‖f'' z‖ ≤ ‖f'' ζ‖ + 1 :=
      (hf''_cont.continuousAt hu_nhds).norm.eventually_le_const (lt_add_one _)
    have hDf_nhds : ∀ᶠ z in 𝓝 ζ, ‖fderiv ℝ Φ z‖ ≤ ‖fderiv ℝ Φ ζ‖ + 1 :=
      hDf_cont.norm.eventually_le_const (lt_add_one _)
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hf''_nhds hDf_nhds)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ‖f'' ζ‖ + 1, add_nonneg (norm_nonneg _) zero_le_one,
      ‖fderiv ℝ Φ ζ‖ + 1, add_nonneg (norm_nonneg _) zero_le_one, ?_, ?_, ?_⟩
    · exact fun z hz ↦ (hsub₁ ((Metric.ball_subset_ball (min_le_left _ _)) hz)).1
    · intro z₁ hz₁ z₂ hz₂
      refine (convex_ball ζ (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (hf''_deriv z (hsub₁ ((Metric.ball_subset_ball
          (min_le_left _ _)) hz)).2).hasFDerivWithinAt)
        (fun z hz ↦ (hsub₂ ((Metric.ball_subset_ball (min_le_right _ _)) hz)).1) hz₂ hz₁
    · intro z hz
      exact (hsub₂ ((Metric.ball_subset_ball (min_le_right _ _)) hz)).2
  choose δ hδ_pos Lζ hLζ_nn Nζ hNζ_nn hδ_U hδ_L hδ_N using
    fun ζ (hζ : ζ ∈ K) ↦ hloc ζ hζ
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun ξ : K ↦ Metric.ball ξ.1 (δ ξ.1 ξ.2 / 2))
    (fun ξ ↦ Metric.isOpen_ball)
    (fun ζ hζ ↦ Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Metric.mem_ball_self (half_pos (hδ_pos ζ hζ))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hKne
    obtain ⟨ξ, hξs, -⟩ := Set.mem_iUnion₂.mp (hs_cov hζ)
    exact ⟨ξ, hξs⟩
  let δ₀ : ℝ := s.inf' hs_ne (fun ξ ↦ δ ξ.1 ξ.2 / 2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun ξ _ ↦ half_pos (hδ_pos ξ.1 ξ.2)
  let L : ℝ := max (s.sup' hs_ne (fun ξ ↦ Lζ ξ.1 ξ.2)) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let N : ℝ := max (s.sup' hs_ne (fun ξ ↦ Nζ ξ.1 ξ.2)) 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ρ : ℝ := min (δ₀ / 2) (1 / (4 * M * L))
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ₀_pos) (by positivity)
  let r : ℝ := min ρ (ρ / (2 * M * N))
  have hr_pos : 0 < r := lt_min hρ_pos (by positivity)
  refine ⟨r, hr_pos, ρ, hρ_pos, fun ζ hζ ↦ ?_⟩
  obtain ⟨ξ, hξs, hζξ⟩ := Set.mem_iUnion₂.mp (hs_cov hζ)
  have hδ₀_le : δ₀ ≤ δ ξ.1 ξ.2 / 2 := Finset.inf'_le (fun x : K ↦ δ x.1 x.2 / 2) hξs
  have hr_le_ρ : r ≤ ρ := min_le_left _ _
  have hρ_le_δ₀ : ρ ≤ δ₀ := (min_le_left _ _).trans (half_le_self hδ₀_pos.le)
  have hsub_ξ : ∀ p ∈ Metric.closedBall ζ.1 r, ∀ y ∈ Metric.closedBall ζ.2 ρ,
      (p, y) ∈ Metric.ball ξ.1 (δ ξ.1 ξ.2) := by
    intro p hp y hy
    have hdist_ζ : dist (p, y) ζ ≤ ρ := by
      rw [Prod.dist_eq]
      exact max_le ((Metric.mem_closedBall.mp hp).trans hr_le_ρ) (Metric.mem_closedBall.mp hy)
    have hdist_ξ : dist ζ ξ.1 < δ ξ.1 ξ.2 / 2 := Metric.mem_ball.mp hζξ
    rw [Metric.mem_ball]
    calc dist (p, y) ξ.1 ≤ dist (p, y) ζ + dist ζ ξ.1 := dist_triangle _ _ _
      _ < ρ + δ ξ.1 ξ.2 / 2 := add_lt_add_of_le_of_lt hdist_ζ hdist_ξ
      _ ≤ δ₀ + δ ξ.1 ξ.2 / 2 := by gcongr
      _ ≤ δ ξ.1 ξ.2 / 2 + δ ξ.1 ξ.2 / 2 := by gcongr
      _ = δ ξ.1 ξ.2 := add_halves _
  have hsubζ : Metric.closedBall ζ.1 r ×ˢ Metric.closedBall ζ.2 ρ ⊆ U :=
    fun ⟨p, y⟩ ⟨hp, hy⟩ ↦ hδ_U ξ.1 ξ.2 (hsub_ξ p hp y hy)
  have hζ_mem : ζ ∈ Metric.ball ξ.1 (δ ξ.1 ξ.2) :=
    hsub_ξ ζ.1 (Metric.mem_closedBall_self hr_pos.le) ζ.2 (Metric.mem_closedBall_self hρ_pos.le)
  have hL_le : Lζ ξ.1 ξ.2 ≤ L :=
    (Finset.le_sup' (fun x : K ↦ Lζ x.1 x.2) hξs).trans (le_max_left _ _)
  have hN_le : Nζ ξ.1 ξ.2 ≤ N :=
    (Finset.le_sup' (fun x : K ↦ Nζ x.1 x.2) hξs).trans (le_max_left _ _)
  have hL_bound : ∀ p ∈ Metric.closedBall ζ.1 r, ∀ y ∈ Metric.closedBall ζ.2 ρ,
      ‖fderiv ℝ (fun y' ↦ Φ (p, y')) y - fderiv ℝ (fun y' ↦ Φ (ζ.1, y')) ζ.2‖ ≤
        L * ‖(p, y) - ζ‖ := by
    intro p hp y hy
    have h1 :=
      (hΦ.contDiffAt (hU.mem_nhds (hsubζ (Set.mk_mem_prod hp hy)))).differentiableAt hm₀
    have h2 := (hΦ.contDiffAt (hU.mem_nhds (hKU hζ))).differentiableAt hm₀
    rw [fderiv_slice_snd_eq h1, fderiv_slice_snd_eq h2, ← ContinuousLinearMap.sub_comp]
    calc ‖(fderiv ℝ Φ (p, y) - fderiv ℝ Φ ζ) ∘L ContinuousLinearMap.inr ℝ P Y‖
        ≤ ‖fderiv ℝ Φ (p, y) - fderiv ℝ Φ ζ‖ * ‖ContinuousLinearMap.inr ℝ P Y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (p, y) - fderiv ℝ Φ ζ‖ * 1 :=
          mul_le_mul_of_nonneg_left opNorm_inr_le_one (norm_nonneg _)
      _ ≤ Lζ ξ.1 ξ.2 * ‖(p, y) - ζ‖ := by
          simpa only [mul_one] using hδ_L ξ.1 ξ.2 (p, y) (hsub_ξ p hp y hy) ζ hζ_mem
      _ ≤ L * ‖(p, y) - ζ‖ := mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
  have hN_bound : ∀ p ∈ Metric.closedBall ζ.1 r, ‖fderiv ℝ (fun p' ↦ Φ (p', ζ.2)) p‖ ≤ N := by
    intro p hp
    have hy0 : ζ.2 ∈ Metric.closedBall ζ.2 ρ := Metric.mem_closedBall_self hρ_pos.le
    have h1 :=
      (hΦ.contDiffAt (hU.mem_nhds (hsubζ (Set.mk_mem_prod hp hy0)))).differentiableAt hm₀
    rw [fderiv_slice_fst_eq h1]
    calc ‖fderiv ℝ Φ (p, ζ.2) ∘L ContinuousLinearMap.inl ℝ P Y‖
        ≤ ‖fderiv ℝ Φ (p, ζ.2)‖ * ‖ContinuousLinearMap.inl ℝ P Y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (p, ζ.2)‖ * 1 :=
          mul_le_mul_of_nonneg_left opNorm_inl_le_one (norm_nonneg _)
      _ ≤ N := by
          simpa only [mul_one] using
            (hδ_N ξ.1 ξ.2 (p, ζ.2) (hsub_ξ p hp ζ.2 hy0)).trans hN_le
  have hML : M * L * (r + ρ) ≤ 1 / 2 := by
    have h2 : ρ ≤ 1 / (4 * M * L) := min_le_right _ _
    calc M * L * (r + ρ) ≤ M * L * (2 * ρ) := by gcongr; linarith
      _ ≤ M * L * (2 * (1 / (4 * M * L))) := by gcongr
      _ = 1 / 2 := by field_simp [hM_pos.ne', hL_pos.ne']; ring
  have hMN : M * N * r ≤ ρ / 2 := by
    have h1 : r ≤ ρ / (2 * M * N) := min_le_right _ _
    calc M * N * r ≤ M * N * (ρ / (2 * M * N)) := by gcongr
      _ = ρ / 2 := by field_simp [hM_pos.ne', hN_pos.ne']
  exact quantitative_implicit_function hm hU hΦ hr_pos hρ_pos hsubζ (hK₀ ζ hζ)
    (hinv ζ hζ) (hM_bound ζ hζ) hL_bound hN_bound hML hMN

/-- Finite-dimensional specialization of `quantitative_implicit_function`, directly matching
the normed-space assumptions of `lem:quantitative-IFT`. -/
theorem quantitative_implicit_function_finiteDimensional
    {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m) {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z}
    (hΦ : ContDiffOn ℝ m Φ U) {p₀ : P} {y₀ : Y} {r ρ M L N : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsub : Metric.closedBall p₀ r ×ˢ Metric.closedBall y₀ ρ ⊆ U) (hΦ₀ : Φ (p₀, y₀) = 0)
    (hinv : (fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).IsInvertible)
    (hM : ‖(fderiv ℝ (fun y ↦ Φ (p₀, y)) y₀).inverse‖ ≤ M)
    (hL : ∀ p ∈ Metric.closedBall p₀ r, ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖fderiv ℝ (fun y' ↦ Φ (p, y')) y - fderiv ℝ (fun y' ↦ Φ (p₀, y')) y₀‖ ≤
        L * ‖(p, y) - (p₀, y₀)‖)
    (hN : ∀ p ∈ Metric.closedBall p₀ r, ‖fderiv ℝ (fun p' ↦ Φ (p', y₀)) p‖ ≤ N)
    (hML : M * L * (r + ρ) ≤ 1 / 2) (hMN : M * N * r ≤ ρ / 2) :
    (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.ball y₀ ρ, Φ (p, y) = 0) ∧
    (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.closedBall y₀ ρ, Φ (p, y) = 0) ∧
    ∃ g : P → Y, g p₀ = y₀ ∧ (∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.ball y₀ ρ ∧ Φ (p, g p) = 0) ∧
      ContDiffOn ℝ m g (Metric.ball p₀ r) :=
  have := FiniteDimensional.completeSpace ℝ P
  have := FiniteDimensional.completeSpace ℝ Y
  have := FiniteDimensional.completeSpace ℝ Z
  quantitative_implicit_function hm hU hΦ hr hρ hsub hΦ₀ hinv hM hL hN hML hMN

/-- Finite-dimensional specialization of `quantitative_implicit_function_compact`. -/
theorem quantitative_implicit_function_compact_finiteDimensional
    {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {m : ℕ∞ω} (hm : (2 : ℕ∞ω) ≤ m) {U : Set (P × Y)} (hU : IsOpen U) {Φ : P × Y → Z}
    (hΦ : ContDiffOn ℝ m Φ U) {K : Set (P × Y)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hK₀ : ∀ ζ ∈ K, Φ ζ = 0)
    (hinv : ∀ ζ ∈ K, (fderiv ℝ (fun y ↦ Φ (ζ.1, y)) ζ.2).IsInvertible) :
    ∃ r > 0, ∃ ρ > 0, ∀ ζ ∈ K,
      (∀ p ∈ Metric.ball ζ.1 r, ∃! y ∈ Metric.ball ζ.2 ρ, Φ (p, y) = 0) ∧
      (∀ p ∈ Metric.ball ζ.1 r, ∃! y ∈ Metric.closedBall ζ.2 ρ, Φ (p, y) = 0) ∧
      ∃ g : P → Y, g ζ.1 = ζ.2 ∧
        (∀ p ∈ Metric.ball ζ.1 r, g p ∈ Metric.ball ζ.2 ρ ∧ Φ (p, g p) = 0) ∧
        ContDiffOn ℝ m g (Metric.ball ζ.1 r) :=
  have := FiniteDimensional.completeSpace ℝ P
  have := FiniteDimensional.completeSpace ℝ Y
  have := FiniteDimensional.completeSpace ℝ Z
  quantitative_implicit_function_compact hm hU hΦ hK hKU hK₀ hinv

end QuantitativeIFT

/-! ### Sharpness counterexample: `C^2` does not imply `C^3` -/

section Sharpness

/-- Sharpness counterexample branch `g (p) = |p| ^ (5 / 2)` on `ℝ`. -/
def sharpnessFun (p : ℝ) : ℝ := |p| ^ (5 / 2 : ℝ)

theorem sharpnessFun_def : sharpnessFun = fun p : ℝ ↦ |p| ^ (5 / 2 : ℝ) := by rfl

@[simp]
theorem sharpnessFun_apply (p : ℝ) : sharpnessFun p = |p| ^ (5 / 2 : ℝ) := by rfl

/-- Sharpness implicit equation `Φ (p, y) = y - |p| ^ (5 / 2)` on `ℝ × ℝ`. -/
def sharpnessEquation (z : ℝ × ℝ) : ℝ := z.2 - |z.1| ^ (5 / 2 : ℝ)

theorem sharpnessEquation_def :
    sharpnessEquation = fun z : ℝ × ℝ ↦ z.2 - |z.1| ^ (5 / 2 : ℝ) := by rfl

@[simp]
theorem sharpnessEquation_apply (z : ℝ × ℝ) :
    sharpnessEquation z = z.2 - |z.1| ^ (5 / 2 : ℝ) := by rfl

private def sharpnessDeriv1 (p : ℝ) : ℝ := (5 / 2 : ℝ) * p * |p| ^ (1 / 2 : ℝ)

private def sharpnessDeriv2 (p : ℝ) : ℝ := (15 / 4 : ℝ) * |p| ^ (1 / 2 : ℝ)

private lemma hasDerivAt_sharpnessFun (p : ℝ) :
    HasDerivAt sharpnessFun (sharpnessDeriv1 p) p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have h_ev : sharpnessFun =ᶠ[𝓝 p] fun x ↦ (-x) ^ (5 / 2 : ℝ) :=
      Eventually.mono (Iio_mem_nhds hp) fun x hx ↦ by simp [sharpnessFun_apply, abs_of_neg hx]
    have h_rpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (5 / 2 : ℝ))
        ((-1) * (5 / 2 : ℝ) * (-p) ^ (5 / 2 - 1 : ℝ)) p :=
      (hasDerivAt_neg p).rpow_const (Or.inr (by norm_num))
    refine (h_rpow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    have hpow : (-p) ^ (5 / 2 - 1 : ℝ) = (-p) * (-p) ^ (1 / 2 : ℝ) := by
      rw [show (5 / 2 - 1 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (neg_pos.mpr hp),
        Real.rpow_one]
    rw [hpow, sharpnessDeriv1, abs_of_neg hp]; ring
  · rw [hasDerivAt_iff_tendsto_slope, show sharpnessDeriv1 0 = 0 by simp [sharpnessDeriv1]]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h_eq : (fun x : ℝ ↦ ‖slope sharpnessFun 0 x‖) =ᶠ[𝓝[≠] 0]
        fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hax : 0 < |x| := abs_pos.mpr hx
      simp only [slope_def_field, sharpnessFun_apply, abs_zero,
        Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), sub_zero, norm_div, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (5 / 2))]
      rw [div_eq_iff hax.ne', show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hax,
        Real.rpow_one]
    have hc : Continuous (fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
    have h_lim : Tendsto (fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact h_lim.congr' h_eq.symm
  · have h_ev : sharpnessFun =ᶠ[𝓝 p] fun x ↦ x ^ (5 / 2 : ℝ) :=
      Eventually.mono (Ioi_mem_nhds hp) fun x hx ↦ by simp [sharpnessFun_apply, abs_of_pos hx]
    have h_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (5 / 2 : ℝ))
        (1 * (5 / 2 : ℝ) * p ^ (5 / 2 - 1 : ℝ)) p :=
      (hasDerivAt_id p).rpow_const (Or.inr (by norm_num))
    refine (h_rpow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    have hpow : p ^ (5 / 2 - 1 : ℝ) = p * p ^ (1 / 2 : ℝ) := by
      rw [show (5 / 2 - 1 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one]
    rw [hpow, sharpnessDeriv1, abs_of_pos hp]; ring

private lemma hasDerivAt_sharpnessDeriv1 (p : ℝ) :
    HasDerivAt sharpnessDeriv1 (sharpnessDeriv2 p) p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have h_ev : sharpnessDeriv1 =ᶠ[𝓝 p] fun x ↦ -(5 / 2 : ℝ) * (-x) ^ (3 / 2 : ℝ) := by
      filter_upwards [Iio_mem_nhds hp] with x hx
      simp only [sharpnessDeriv1, abs_of_neg hx]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (neg_pos.mpr hx),
        Real.rpow_one]
      ring
    have h_rpow : HasDerivAt (fun x : ℝ ↦ -(5 / 2 : ℝ) * (-x) ^ (3 / 2 : ℝ))
        (-(5 / 2 : ℝ) * ((-1) * (3 / 2 : ℝ) * (-p) ^ (3 / 2 - 1 : ℝ))) p :=
      ((hasDerivAt_neg p).rpow_const (Or.inr (by norm_num))).const_mul _
    refine (h_rpow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, sharpnessDeriv2, abs_of_neg hp]; ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have h_eq : slope sharpnessDeriv1 0 =ᶠ[𝓝[≠] 0]
        fun x : ℝ ↦ (5 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      simp only [slope_def_field, sharpnessDeriv1, mul_zero, zero_mul, sub_zero]
      field_simp [hx]
    have hc : Continuous (fun x : ℝ ↦ (5 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    have h_lim : Tendsto (fun x : ℝ ↦ (5 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ))
        (𝓝[≠] 0) (𝓝 (sharpnessDeriv2 0)) := by
      simpa [sharpnessDeriv2] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact h_lim.congr' h_eq.symm
  · have h_ev : sharpnessDeriv1 =ᶠ[𝓝 p] fun x ↦ (5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hp] with x hx
      simp only [sharpnessDeriv1, abs_of_pos hx]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
      ring
    have h_rpow : HasDerivAt (fun x : ℝ ↦ (5 / 2 : ℝ) * x ^ (3 / 2 : ℝ))
        ((5 / 2 : ℝ) * (1 * (3 / 2 : ℝ) * p ^ (3 / 2 - 1 : ℝ))) p :=
      ((hasDerivAt_id p).rpow_const (Or.inr (by norm_num))).const_mul _
    refine (h_rpow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, sharpnessDeriv2, abs_of_pos hp]; ring

/-- `sharpnessFun p = |p| ^ (5 / 2)` is `C^2` on `ℝ`. -/
theorem contDiff_sharpnessFun : ContDiff ℝ 2 sharpnessFun := by
  have h1 : ContDiff ℝ 1 sharpnessDeriv1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun p ↦ (hasDerivAt_sharpnessDeriv1 p).differentiableAt, ?_⟩
    rw [show deriv sharpnessDeriv1 = sharpnessDeriv2 from
      funext fun p ↦ (hasDerivAt_sharpnessDeriv1 p).deriv]
    exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by decide, contDiff_succ_iff_deriv]
  refine ⟨fun p ↦ (hasDerivAt_sharpnessFun p).differentiableAt, by simp, ?_⟩
  rwa [show deriv sharpnessFun = sharpnessDeriv1 from
    funext fun p ↦ (hasDerivAt_sharpnessFun p).deriv]

/-- `sharpnessEquation (p, y) = y - |p| ^ (5 / 2)` is `C^2` on `ℝ × ℝ`. -/
theorem contDiff_sharpnessEquation : ContDiff ℝ 2 sharpnessEquation :=
  contDiff_snd.sub (contDiff_sharpnessFun.comp contDiff_fst)

theorem sharpnessEquation_zero : sharpnessEquation (0, 0) = 0 := by
  simp [sharpnessEquation_apply]

theorem sharpnessEquation_eq_zero_iff (p y : ℝ) :
    sharpnessEquation (p, y) = 0 ↔ y = sharpnessFun p := by
  simp [sharpnessEquation_apply, sharpnessFun_apply, sub_eq_zero]

theorem fderiv_y_sharpnessEquation (p y : ℝ) :
    fderiv ℝ (fun y' ↦ sharpnessEquation (p, y')) y = ContinuousLinearMap.id ℝ ℝ := by
  have h : HasFDerivAt (fun y' : ℝ ↦ y' - |p| ^ (5 / 2 : ℝ))
      (ContinuousLinearMap.id ℝ ℝ) y :=
    (hasFDerivAt_id (y : ℝ)).sub_const (|p| ^ (5 / 2 : ℝ))
  simpa [sharpnessEquation_apply] using h.fderiv

theorem isInvertible_fderiv_y_sharpnessEquation (p y : ℝ) :
    (fderiv ℝ (fun y' ↦ sharpnessEquation (p, y')) y).IsInvertible := by
  rw [fderiv_y_sharpnessEquation]
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

/-- `sharpnessFun` is NOT `C^3` at `0`: its second derivative `(15 / 4) |p| ^ (1 / 2)` is not
differentiable at `0`. -/
theorem not_contDiffAt_three_sharpnessFun : ¬ ContDiffAt ℝ 3 sharpnessFun 0 := by
  intro h3
  have h2 : ContDiffAt ℝ 2 (deriv sharpnessFun) 0 := h3.derivWithin (m := 2) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (deriv (deriv sharpnessFun)) 0 := h2.derivWithin (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv (deriv sharpnessFun)) 0 := h1.differentiableAt one_ne_zero
  have h_eq : deriv (deriv sharpnessFun) = sharpnessDeriv2 := by
    rw [show deriv sharpnessFun = sharpnessDeriv1 from
      funext fun p ↦ (hasDerivAt_sharpnessFun p).deriv]
    exact funext fun p ↦ (hasDerivAt_sharpnessDeriv1 p).deriv
  rw [h_eq] at hdiff
  have hsqrt : DifferentiableAt ℝ (fun p : ℝ ↦ |p| ^ (1 / 2 : ℝ)) 0 := by
    have hmul := hdiff.const_mul (4 / 15 : ℝ)
    rwa [show (fun p : ℝ ↦ (4 / 15 : ℝ) * sharpnessDeriv2 p) = fun p ↦ |p| ^ (1 / 2 : ℝ) from
      funext fun p ↦ by simp [sharpnessDeriv2]; ring] at hmul
  have h_pow : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (deriv (fun p : ℝ ↦ |p| ^ (1 / 2 : ℝ)) 0)) := by
    refine hsqrt.hasDerivAt.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, abs_of_pos ht, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      sub_zero, smul_eq_mul]
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    ring_nf
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)) _ h_pow

/-- Every local solution branch of `sharpnessEquation (p, h p) = 0` near `0` fails to be `C^3`
at `0`. -/
theorem not_contDiffAt_three_of_eventually_sharpnessEquation_eq_zero
    {h : ℝ → ℝ} (hh : ∀ᶠ p in 𝓝 0, sharpnessEquation (p, h p) = 0) :
    ¬ ContDiffAt ℝ 3 h 0 := fun h3 ↦
  not_contDiffAt_three_sharpnessFun <| h3.congr_of_eventuallyEq
    (hh.mono fun p hp ↦ ((sharpnessEquation_eq_zero_iff p (h p)).mp hp).symm)

/-- In particular, no local solution branch of `sharpnessEquation (p, h p) = 0` near `0` is
`C^∞` at `0`, demonstrating sharpness of `C^2` regularity in `lem:quantitative-IFT`. -/
theorem not_contDiffAt_infty_of_eventually_sharpnessEquation_eq_zero
    {h : ℝ → ℝ} (hh : ∀ᶠ p in 𝓝 0, sharpnessEquation (p, h p) = 0) :
    ¬ ContDiffAt ℝ ∞ h 0 := fun hinf ↦
  not_contDiffAt_three_of_eventually_sharpnessEquation_eq_zero hh (hinf.of_le (by norm_num))

/-- `sharpnessEquation` genuinely satisfies all quantitative IFT hypotheses at `(0, 0)` with
`m = 2`, yielding a `C^2` branch on `Metric.ball 0 (1 / 5)` that still fails to be `C^3` at `0`. -/
theorem sharpness_satisfies_quantitative_IFT :
    ∃ g : ℝ → ℝ,
      g 0 = 0 ∧
      (∀ p ∈ Metric.ball (0 : ℝ) (1 / 5),
        g p ∈ Metric.ball (0 : ℝ) 1 ∧ sharpnessEquation (p, g p) = 0) ∧
      ContDiffOn ℝ 2 g (Metric.ball (0 : ℝ) (1 / 5)) ∧
      ¬ ContDiffAt ℝ 3 g 0 := by
  have hM : ‖(fderiv ℝ (fun y ↦ sharpnessEquation ((0 : ℝ), y)) 0).inverse‖ ≤ 1 := by
    rw [fderiv_y_sharpnessEquation, ContinuousLinearMap.inverse_id]; simp
  have hL : ∀ p ∈ Metric.closedBall (0 : ℝ) (1 / 5), ∀ y ∈ Metric.closedBall (0 : ℝ) 1,
      ‖fderiv ℝ (fun y' ↦ sharpnessEquation (p, y')) y -
        fderiv ℝ (fun y' ↦ sharpnessEquation ((0 : ℝ), y')) 0‖ ≤
        0 * ‖(p, y) - ((0 : ℝ), (0 : ℝ))‖ := fun p _ y _ ↦ by
    rw [fderiv_y_sharpnessEquation, fderiv_y_sharpnessEquation, sub_self, norm_zero, zero_mul]
  have hN : ∀ p ∈ Metric.closedBall (0 : ℝ) (1 / 5),
      ‖fderiv ℝ (fun p' ↦ sharpnessEquation (p', 0)) p‖ ≤ 5 / 2 := by
    intro p hp
    have hp_abs : |p| ≤ 1 / 5 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    have hder : HasFDerivAt (fun p' : ℝ ↦ sharpnessEquation (p', 0))
        ((-sharpnessDeriv1 p) • ContinuousLinearMap.id ℝ ℝ) p := by
      have h0 : (fun p' : ℝ ↦ sharpnessEquation (p', 0)) = fun p' ↦ 0 - sharpnessFun p' :=
        funext fun p' ↦ by simp [sharpnessEquation_apply, sharpnessFun_apply]
      rw [h0]
      refine ((hasDerivAt_const p (0 : ℝ)).sub (hasDerivAt_sharpnessFun p)).hasFDerivAt.congr_fderiv
        ?_
      ext; simp
    rw [hder.fderiv, show ‖(-sharpnessDeriv1 p) • ContinuousLinearMap.id ℝ ℝ‖ =
      |sharpnessDeriv1 p| by simp [norm_smul, Real.norm_eq_abs], sharpnessDeriv1]
    have hsqrt : |p| ^ (1 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg p) (hp_abs.trans (by norm_num : (1 / 5 : ℝ) ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (Real.one_rpow _)
    calc |(5 / 2 : ℝ) * p * |p| ^ (1 / 2 : ℝ)|
        = (5 / 2 : ℝ) * |p| * |p| ^ (1 / 2 : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p) _)]
      _ ≤ (5 / 2 : ℝ) * (1 / 5) * 1 := by gcongr
      _ ≤ 5 / 2 := by norm_num
  obtain ⟨-, -, g, hg0, hgs, hgcd⟩ := quantitative_implicit_function (by norm_num)
    isOpen_univ contDiff_sharpnessEquation.contDiffOn (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 1) (subset_univ _) sharpnessEquation_zero
    (isInvertible_fderiv_y_sharpnessEquation 0 0) hM hL hN (by norm_num) (by norm_num)
  refine ⟨g, hg0, hgs, hgcd, not_contDiffAt_three_of_eventually_sharpnessEquation_eq_zero ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)] with p hp
  exact (hgs p hp).2

end Sharpness

end

end Papers.arxiv_2610_10813
