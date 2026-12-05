module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. T. Long, N. M. Nam, "On the Strong
   Quasiconvexity of Norms and Distance Functions", arXiv:2605.25614,
   https://arxiv.org/abs/2605.25614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25614.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The `σ`-Strong Quasiconvexity of Norm Functions

This module formalizes Section 2 (The `σ`-strong quasiconvexity of norm functions) of V. S. T. Long
and N. M. Nam, *On the Strong Quasiconvexity of Norms and Distance Functions* (`arXiv:2605.25614`),
under standard Lean axioms.

It develops the one-dimensional and Euclidean midpoint-to-segment criteria for `σ`-quasiconvexity
and `σ`-strong quasiconvexity, proves that `σ`-strong quasiconvexity of any norm on a convex subset
`C ⊆ EuclideanSpace ℝ (Fin n)` forces `C` to be bounded via recession-ray extraction and affine-line
reduction, and establishes the Ball–Carlen–Lieb `(p - 1)`-strong midpoint convexity inequality for
`x ↦ lpNorm p x ^ 2` (`1 < p ≤ 2`) to conclude that `lpNorm p` is `σ`-strongly quasiconvex on `C`
for some `σ > 0` if and only if `C` is bounded.

## Main declarations

* `Papers.arxiv_2605_25614.strong_combo_Icc_zero_one_of_midpoint`: a continuous function `f` on
  `[0, 1]` satisfying `f ((s + t) / 2) ≤ (f s + f t) / 2 - α * (t - s) ^ 2` satisfies the quadratic
  convex-combination bound `f lam ≤ (1 - lam) * f 0 + lam * f 1 - 4 * α * lam * (1 - lam)`.
* `Papers.arxiv_2605_25614.segment_combo_le_of_midpoint`,
  `Papers.arxiv_2605_25614.isSigmaQuasiconvexOn_eight_mul_of_midpoint`,
  `Papers.arxiv_2605_25614.isSigmaStronglyQuasiconvexOn_eight_mul_of_midpoint`: midpoint strong
  convexity with modulus `μ ≥ 0` (respectively `μ > 0`) implies `(8 * μ)`-quasiconvexity
  (respectively `(8 * μ)`-strong quasiconvexity) on `C`.
* `Papers.arxiv_2605_25614.not_isSigmaStronglyQuasiconvexOn_const_zero_closedBall_finTwo`:
  boundary witness showing that on the closed unit ball of `ℝ²`, the constant zero function
  satisfies the `μ = 0` midpoint inequality yet is not `σ`-strongly quasiconvex for any `σ`.
* `Papers.arxiv_2605_25614.isBounded_interval_of_isSigmaStronglyQuasiconvexOn_line`: if a line
  restriction `t ↦ N (x₀ + t • v)` (`N v = 1`) of a seminorm `N` is `σ`-strongly quasiconvex on `I`,
  then `I` is bounded.
* `Papers.arxiv_2605_25614.ray_subset_of_seq_tendsto`: a closed convex set `C` containing `x₀` and
  `x₀ + tSeq k • vSeq k` with `tSeq k > 0`, `tSeq k → ∞`, and `vSeq k → v` contains the entire ray
  `{x₀ + t • v | 0 ≤ t}`.
* `Papers.arxiv_2605_25614.isBounded_of_isSigmaStronglyQuasiconvexOn_seminorm`: if a definite
  seminorm `N` on `EuclideanSpace ℝ (Fin n)` is `σ`-strongly quasiconvex on `C`, then `C` is
  bounded.
* `Papers.arxiv_2605_25614.two_point_rpow_strong_convex`,
  `Papers.arxiv_2605_25614.lpNorm_sq_midpoint_add_le`,
  `Papers.arxiv_2605_25614.lpNorm_sq_midpoint_le`: two-point scalar inequality and
  `(p - 1)`-strong midpoint convexity of `x ↦ lpNorm p x ^ 2` for `1 < p ≤ 2`.
* `Papers.arxiv_2605_25614.exists_isSigmaStronglyQuasiconvexOn_lpNorm_of_isBounded`,
  `Papers.arxiv_2605_25614.exists_isSigmaStronglyQuasiconvexOn_lpNorm_iff_isBounded`: for
  `1 < p ≤ 2` and a nonempty convex set `C ⊆ EuclideanSpace ℝ (Fin n)`, `lpNorm p` is `σ`-strongly
  quasiconvex on `C` for some `σ > 0` if and only if `C` is bounded.

## Source correspondence

Read against `Nam_Writing.tex` (Section 2,
lines 161–484):
* Lemma 2.1 (`\label{lem:1D-midpoint-strong}`, lines 167–216):
  `strong_combo_Icc_zero_one_of_midpoint`.
* Proposition 2.2 (`\label{pro:midpoint-to-lambda}`, lines 221–284):
  `segment_combo_le_of_midpoint`, `isSigmaQuasiconvexOn_eight_mul_of_midpoint`,
  `isSigmaStronglyQuasiconvexOn_eight_mul_of_midpoint`,
  `not_isSigmaStronglyQuasiconvexOn_const_zero_closedBall_finTwo`.
* Lemma 2.3 (`\label{lem:1Dbounded}`, lines 292–378):
  `isBounded_interval_of_isSigmaStronglyQuasiconvexOn_line`.
* Lemma 2.4 (`\label{lem:ray-in-omega}`, lines 382–395): `ray_subset_of_seq_tendsto`.
* Theorem 2.5 (`\label{thm:Omega}`, lines 399–469):
  `isBounded_of_isSigmaStronglyQuasiconvexOn_seminorm`.
* Corollary 2.6 (`\label{ref:Omega}`, lines 473–483): `two_point_rpow_strong_convex`,
  `lpNorm_sq_midpoint_add_le`, `lpNorm_sq_midpoint_le`,
  `exists_isSigmaStronglyQuasiconvexOn_lpNorm_of_isBounded`,
  `exists_isSigmaStronglyQuasiconvexOn_lpNorm_iff_isBounded`.

## Formalization Notes

In Proposition 2.2 (`\label{pro:midpoint-to-lambda}`, `arXiv:2605.25614`, lines 221–232), the
hypothesis allows `μ ≥ 0` while the conclusion asserts that `f` is `σ`-strongly quasiconvex on `C`
with `σ = 8μ`. Under Definition 1.1 (`\label{defquasiconvex}`, lines 119–125), `σ`-quasiconvexity
permits `σ ≥ 0`, whereas `σ`-strong quasiconvexity requires `σ > 0`. At the boundary value `μ = 0`,
`σ = 8μ = 0`, so the proof yields `0`-quasiconvexity rather than `σ`-strong quasiconvexity; for
instance, the constant zero function on the closed Euclidean unit ball in `ℝ²` satisfies the
midpoint inequality with `μ = 0` (`not_isSigmaStronglyQuasiconvexOn_const_zero_closedBall_finTwo`)
yet is not `σ`-strongly quasiconvex for any `σ`. Both sharp statements are formalized here:
`isSigmaQuasiconvexOn_eight_mul_of_midpoint` for `0 ≤ μ` and
`isSigmaStronglyQuasiconvexOn_eight_mul_of_midpoint` for `0 < μ`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_25614

/-! ### 1. Midpoint Strong Convexity and `σ`-Strong Quasiconvexity -/

section MidpointToQuasiconvex

/-- If a continuous function `f : ℝ → ℝ` on `[0, 1]` satisfies the quadratic midpoint inequality
`f ((s + t) / 2) ≤ (f s + f t) / 2 - α * (t - s) ^ 2` for all `s, t ∈ [0, 1]`, then
`f lam ≤ (1 - lam) * f 0 + lam * f 1 - 4 * α * lam * (1 - lam)` for all `lam ∈ [0, 1]`. -/
theorem strong_combo_Icc_zero_one_of_midpoint {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) {α : ℝ}
    (hmid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f ((s + t) / 2) ≤ (f s + f t) / 2 - α * (t - s) ^ 2)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    f lam ≤ (1 - lam) * f 0 + lam * f 1 - 4 * α * lam * (1 - lam) := by
  let h : ℝ → ℝ := fun x ↦ f x - 4 * α * x ^ 2
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    hcont.sub ((continuous_const.mul (continuous_pow 2)).continuousOn)
  have hh_mid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h ((s + t) / 2) ≤ (h s + h t) / 2 := fun s hs t ht ↦ by
    have hst := hmid s hs t ht
    dsimp [h]
    linarith [show 4 * α * ((s ^ 2 + t ^ 2) / 2 - ((s + t) / 2) ^ 2) = α * (t - s) ^ 2 by ring]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcomb := apply_combo_le_of_midpoint_Icc hh_cont hh_mid h0 h1 hlam
  have hlam_eq : (1 - lam) * (0 : ℝ) + lam * 1 = lam := by ring
  rw [hlam_eq] at hcomb
  dsimp [h] at hcomb
  linarith [show 4 * α * lam - 4 * α * lam ^ 2 = 4 * α * lam * (1 - lam) by ring]

/-- Along any segment between `x₁, x₂ ∈ C` in a convex set `C ⊆ EuclideanSpace ℝ (Fin n)`, a
continuous function `f` satisfying the midpoint inequality
`f ((1 / 2 : ℝ) • (y₁ + y₂)) ≤ (f y₁ + f y₂) / 2 - μ * ‖y₁ - y₂‖ ^ 2` satisfies the segment bound
`f (lam • x₁ + (1 - lam) • x₂) ≤`
`lam * f x₁ + (1 - lam) * f x₂ - 4 * μ * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2` for all `lam ∈ [0, 1]`. -/
theorem segment_combo_le_of_midpoint {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn f C)
    {μ : ℝ}
    (hmid : ∀ x₁ ∈ C, ∀ x₂ ∈ C,
      f ((1 / 2 : ℝ) • (x₁ + x₂)) ≤ (f x₁ + f x₂) / 2 - μ * ‖x₁ - x₂‖ ^ 2)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    f (lam • x₁ + (1 - lam) • x₂) ≤
      lam * f x₁ + (1 - lam) * f x₂ - 4 * μ * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • x₁ + (1 - t) • x₂
  have hγ_mem : MapsTo γ (Set.Icc 0 1) C := fun t ht ↦
    hC_conv hx₁ hx₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := hcont.comp hγ_cont.continuousOn hγ_mem
  have hg_mid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g ((s + t) / 2) ≤ (g s + g t) / 2 - (μ * ‖x₁ - x₂‖ ^ 2) * (t - s) ^ 2 :=
    fun s hs t ht ↦ by
      have hγ_avg : γ ((s + t) / 2) = (1 / 2 : ℝ) • (γ s + γ t) := by
        dsimp [γ]
        module
      have hγ_diff : γ s - γ t = (s - t) • (x₁ - x₂) := by
        dsimp [γ]
        module
      have hnorm_sq : ‖γ s - γ t‖ ^ 2 = (t - s) ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
        rw [hγ_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hstep := hmid (γ s) (hγ_mem hs) (γ t) (hγ_mem ht)
      dsimp [g]
      rw [hγ_avg]
      linarith [hstep, show μ * ‖γ s - γ t‖ ^ 2 = (μ * ‖x₁ - x₂‖ ^ 2) * (t - s) ^ 2 by
        rw [hnorm_sq]; ring]
  have hres := strong_combo_Icc_zero_one_of_midpoint hg_cont hg_mid hlam
  have hg0 : g 0 = f x₂ := by simp [g, γ]
  have hg1 : g 1 = f x₁ := by simp [g, γ]
  rw [hg0, hg1] at hres
  dsimp [g, γ] at hres
  linarith

/-- If `C ⊆ EuclideanSpace ℝ (Fin n)` is nonempty and convex, `f : EuclideanSpace ℝ (Fin n) → ℝ` is
continuous on `C`, and `f ((1 / 2 : ℝ) • (x₁ + x₂)) ≤ (f x₁ + f x₂) / 2 - μ * ‖x₁ - x₂‖ ^ 2` holds
for all `x₁, x₂ ∈ C` with `0 ≤ μ`, then `f` is `(8 * μ)`-quasiconvex on `C`. -/
theorem isSigmaQuasiconvexOn_eight_mul_of_midpoint {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn f C) {μ : ℝ} (hμ : 0 ≤ μ)
    (hmid : ∀ x₁ ∈ C, ∀ x₂ ∈ C,
      f ((1 / 2 : ℝ) • (x₁ + x₂)) ≤ (f x₁ + f x₂) / 2 - μ * ‖x₁ - x₂‖ ^ 2) :
    IsSigmaQuasiconvexOn C (8 * μ) f := by
  rw [isSigmaQuasiconvexOn_iff]
  refine ⟨hC_ne, hC_conv, by linarith, fun x₁ hx₁ x₂ hx₂ lam hlam0 hlam1 ↦ ?_⟩
  have hseg := segment_combo_le_of_midpoint hC_conv hcont hmid hx₁ hx₂ ⟨hlam0.le, hlam1.le⟩
  have hmax : lam * f x₁ + (1 - lam) * f x₂ ≤ max (f x₁) (f x₂) := by
    have hle₁ : f x₁ ≤ max (f x₁) (f x₂) := le_max_left _ _
    have hle₂ : f x₂ ≤ max (f x₁) (f x₂) := le_max_right _ _
    nlinarith
  linarith

/-- If `C ⊆ EuclideanSpace ℝ (Fin n)` is nonempty and convex, `f : EuclideanSpace ℝ (Fin n) → ℝ` is
continuous on `C`, and `f ((1 / 2 : ℝ) • (x₁ + x₂)) ≤ (f x₁ + f x₂) / 2 - μ * ‖x₁ - x₂‖ ^ 2` holds
for all `x₁, x₂ ∈ C` with `0 < μ`, then `f` is `(8 * μ)`-strongly quasiconvex on `C`. -/
theorem isSigmaStronglyQuasiconvexOn_eight_mul_of_midpoint {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn f C) {μ : ℝ} (hμ : 0 < μ)
    (hmid : ∀ x₁ ∈ C, ∀ x₂ ∈ C,
      f ((1 / 2 : ℝ) • (x₁ + x₂)) ≤ (f x₁ + f x₂) / 2 - μ * ‖x₁ - x₂‖ ^ 2) :
    IsSigmaStronglyQuasiconvexOn C (8 * μ) f := by
  rw [isSigmaStronglyQuasiconvexOn_iff]
  exact ⟨by linarith, isSigmaQuasiconvexOn_eight_mul_of_midpoint hC_ne hC_conv hcont hμ.le hmid⟩

/-- Boundary witness at `μ = 0`: on the closed Euclidean unit ball `B = Metric.closedBall 0 1` in
`ℝ²`, `B` is nonempty, convex, and bounded, and the constant zero function is continuous on `B` and
satisfies the midpoint inequality with `μ = 0`, yet it is not `σ`-strongly quasiconvex on `B` for
any `σ : ℝ`. -/
theorem not_isSigmaStronglyQuasiconvexOn_const_zero_closedBall_finTwo :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    B.Nonempty ∧ Convex ℝ B ∧ Bornology.IsBounded B ∧ ContinuousOn f B ∧
      (∀ x₁ ∈ B, ∀ x₂ ∈ B,
        f ((1 / 2 : ℝ) • (x₁ + x₂)) ≤ (f x₁ + f x₂) / 2 - (0 : ℝ) * ‖x₁ - x₂‖ ^ 2) ∧
      ¬ ∃ σ : ℝ, IsSigmaStronglyQuasiconvexOn B σ f := by
  dsimp only
  refine ⟨Metric.nonempty_closedBall.mpr zero_le_one, convex_closedBall 0 1,
    Metric.isBounded_closedBall, continuousOn_const, fun _ _ _ _ ↦ by norm_num, ?_⟩
  rintro ⟨σ, hσ_strong⟩
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hσ_strong
  rcases hσ_strong with ⟨hσ_pos, _, _, _, hqc⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  let x₂ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 0
  have hx₁ : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x₁‖ ^ 2 = 1 := by
      simpa [x₁] using norm_vec2_sq 1 0
    nlinarith [norm_nonneg x₁]
  have hx₂ : x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x₂‖ ^ 2 = 1 := by
      simpa [x₂] using norm_vec2_sq (-1) 0
    nlinarith [norm_nonneg x₂]
  have hdiff_sq : ‖x₁ - x₂‖ ^ 2 = 4 := by
    have hsub : x₁ - x₂ = vec2 2 0 := by
      dsimp [x₁, x₂]
      rw [vec2_sub]
      norm_num
    rw [hsub, norm_vec2_sq]
    norm_num
  have hineq := hqc hx₁ hx₂ (lam := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [hdiff_sq, max_self] at hineq
  linarith

end MidpointToQuasiconvex

/-! ### 2. Boundedness of Domains of `σ`-Strongly Quasiconvex Norms -/

section BoundednessNecessity

private lemma not_bddAbove_or_not_bddBelow_of_not_isBounded {I : Set ℝ}
    (hI : ¬ Bornology.IsBounded I) : ¬ BddAbove I ∨ ¬ BddBelow I := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
  refine hI (isBounded_iff_forall_norm_le.mpr ⟨max |a| |b|, fun x hx ↦ ?_⟩)
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (ha hx) (hb hx)

private lemma contra_unbounded_above_ray {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ v : EuclideanSpace ℝ (Fin n)) (hv : N v = 1) {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (hunb : ¬ BddAbove I) {σ : ℝ} (hσ : 0 < σ)
    (hqc : ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      N (x₀ + (lam • x + (1 - lam) • y) • v) ≤
        max (N (x₀ + x • v)) (N (x₀ + y • v)) - σ / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2) :
    False := by
  rw [not_bddAbove_iff] at hunb
  let B : ℝ := (4 + 16 * N x₀) / σ + 1
  obtain ⟨R, hRI, hBR⟩ := hunb (max B 1)
  have hR_ge_one : 1 ≤ R := (le_max_right B 1).trans hBR.le
  have hR_gt_B : B < R := (le_max_left B 1).trans_lt hBR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hstep := hqc h0 hRI (lam := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hmid_arg : (1 / 2 : ℝ) • (0 : ℝ) + (1 - 1 / 2 : ℝ) • R = R / 2 := by ring
  have hnorm_R : ‖(0 : ℝ) - R‖ ^ 2 = R ^ 2 := by
    rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
  rw [hmid_arg, zero_smul, add_zero, hnorm_R] at hstep
  have hlower : R / 2 - N x₀ ≤ N (x₀ + (R / 2) • v) := by
    have htri := map_add_le_add N (-x₀) (x₀ + (R / 2) • v)
    have hcancel : -x₀ + (x₀ + (R / 2) • v) = (R / 2) • v := neg_add_cancel_left x₀ ((R / 2) • v)
    rw [hcancel, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (by positivity), hv,
      mul_one] at htri
    linarith
  have hupper : max (N x₀) (N (x₀ + R • v)) ≤ R + N x₀ := by
    refine max_le ?_ ?_
    · linarith
    · calc
        N (x₀ + R • v) ≤ N x₀ + N (R • v) := map_add_le_add N x₀ (R • v)
        _ = N x₀ + R := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg hR_pos.le, hv, mul_one]
        _ = R + N x₀ := add_comm _ _
  have hquad : σ * R ^ 2 ≤ 4 * R + 16 * N x₀ := by
    linarith
  have hR_sq : R * B < R ^ 2 := by
    nlinarith
  have hB_def : σ * B = 4 + 16 * N x₀ + σ := by
    dsimp [B]
    field_simp [hσ.ne']
  have hNx₀ : 0 ≤ N x₀ := apply_nonneg N x₀
  have h1 : σ * (R * B) < σ * R ^ 2 := mul_lt_mul_of_pos_left hR_sq hσ
  have h2 : σ * (R * B) = R * (4 + 16 * N x₀ + σ) := by
    calc
      σ * (R * B) = R * (σ * B) := by ring
      _ = R * (4 + 16 * N x₀ + σ) := by rw [hB_def]
  have h3 : 4 * R + 16 * N x₀ < R * (4 + 16 * N x₀ + σ) := by
    nlinarith
  linarith

/-- If `N` is a seminorm on `EuclideanSpace ℝ (Fin n)`, `x₀, v ∈ EuclideanSpace ℝ (Fin n)` satisfy
`N v = 1`, and the affine-line restriction `t ↦ N (x₀ + t • v)` is `σ`-strongly quasiconvex on
`I ⊆ ℝ`, then `I` is bounded. -/
theorem isBounded_interval_of_isSigmaStronglyQuasiconvexOn_line {n : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (x₀ v : EuclideanSpace ℝ (Fin n)) (hv : N v = 1)
    {I : Set ℝ} {σ : ℝ} (hφ : IsSigmaStronglyQuasiconvexOn I σ (fun t : ℝ ↦ N (x₀ + t • v))) :
    Bornology.IsBounded I := by
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hφ
  rcases hφ with ⟨hσ, ⟨t₀, ht₀⟩, _, _, hqc⟩
  by_contra hI_unb
  let I' : Set ℝ := {s : ℝ | t₀ + s ∈ I}
  have h0' : (0 : ℝ) ∈ I' := by
    simpa [I'] using ht₀
  have hI'_unb : ¬ Bornology.IsBounded I' := fun hbdd ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine hI_unb (isBounded_iff_forall_norm_le.mpr ⟨‖t₀‖ + M, fun t ht ↦ ?_⟩)
    have hs : t - t₀ ∈ I' := by
      simpa [I'] using ht
    have hs_norm : ‖t - t₀‖ ≤ M := hM (t - t₀) hs
    have htri : ‖t‖ ≤ ‖t₀‖ + ‖t - t₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le t₀ (t - t₀)
    linarith
  rcases not_bddAbove_or_not_bddBelow_of_not_isBounded hI'_unb with hunb_above | hunb_below
  · refine contra_unbounded_above_ray N (x₀ + t₀ • v) v hv h0' hunb_above hσ
      fun s₁ hs₁ s₂ hs₂ lam hlam0 hlam1 ↦ ?_
    have hcomb : t₀ + (lam • s₁ + (1 - lam) • s₂) = lam • (t₀ + s₁) + (1 - lam) • (t₀ + s₂) := by
      simp only [smul_eq_mul]
      ring
    have hvec : ∀ r : ℝ, (x₀ + t₀ • v) + r • v = x₀ + (t₀ + r) • v := fun r ↦ by
      rw [add_assoc, ← add_smul]
    have hdiff : ‖(t₀ + s₁) - (t₀ + s₂)‖ = ‖s₁ - s₂‖ := by
      congr 1
      ring
    have hstep := hqc hs₁ hs₂ hlam0 hlam1
    rw [← hcomb, hdiff] at hstep
    simpa only [hvec] using hstep
  · let Ihat : Set ℝ := {r : ℝ | -r ∈ I'}
    have h0_hat : (0 : ℝ) ∈ Ihat := by
      simpa [Ihat] using h0'
    have hunb_hat : ¬ BddAbove Ihat := by
      rw [not_bddAbove_iff]
      rw [not_bddBelow_iff] at hunb_below
      intro M
      obtain ⟨s, hs, hsM⟩ := hunb_below (-M)
      exact ⟨-s, by simpa [Ihat] using hs, by linarith⟩
    have hv_neg : N (-v) = 1 := by
      rw [map_neg_eq_map, hv]
    refine contra_unbounded_above_ray N (x₀ + t₀ • v) (-v) hv_neg h0_hat hunb_hat hσ
      fun r₁ hr₁ r₂ hr₂ lam hlam0 hlam1 ↦ ?_
    have hcomb : t₀ + -(lam • r₁ + (1 - lam) • r₂) =
        lam • (t₀ + -r₁) + (1 - lam) • (t₀ + -r₂) := by
      simp only [smul_eq_mul]
      ring
    have hvec : ∀ r : ℝ, (x₀ + t₀ • v) + r • (-v) = x₀ + (t₀ + -r) • v := fun r ↦ by
      rw [smul_neg, ← neg_smul, add_assoc, ← add_smul]
    have hdiff : ‖(t₀ + -r₁) - (t₀ + -r₂)‖ = ‖r₁ - r₂‖ := by
      rw [show (t₀ + -r₁) - (t₀ + -r₂) = -(r₁ - r₂) by ring, norm_neg]
    have hstep := hqc hr₁ hr₂ hlam0 hlam1
    rw [← hcomb, hdiff] at hstep
    simpa only [hvec] using hstep

/-- If `C ⊆ EuclideanSpace ℝ (Fin n)` is closed and convex, `x₀ ∈ C`, `tSeq k > 0` tends to `+∞`,
`vSeq k` tends to `v`, and `x₀ + tSeq k • vSeq k ∈ C` for every `k`, then the ray
`{x₀ + t • v | 0 ≤ t}` is contained in `C`. -/
theorem ray_subset_of_seq_tendsto {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ C)
    {v : EuclideanSpace ℝ (Fin n)} {vSeq : ℕ → EuclideanSpace ℝ (Fin n)} {tSeq : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < tSeq k) (hv_lim : Tendsto vSeq atTop (𝓝 v))
    (ht_lim : Tendsto tSeq atTop atTop) (hx_mem : ∀ k, x₀ + tSeq k • vSeq k ∈ C) :
    {y : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, 0 ≤ t ∧ y = x₀ + t • v} ⊆ C := by
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos'
  · simpa using hx₀
  · have hev_ge : ∀ᶠ k in atTop, t ≤ tSeq k := ht_lim.eventually_ge_atTop t
    have hev_mem : ∀ᶠ k in atTop, x₀ + t • vSeq k ∈ C := hev_ge.mono fun k hk ↦ by
      have htk_pos : 0 < tSeq k := ht_pos k
      have hdiv_nonneg : 0 ≤ t / tSeq k := div_nonneg ht_pos'.le htk_pos.le
      have hdiv_le : t / tSeq k ≤ 1 := (div_le_one htk_pos).mpr hk
      have hconv_mem := hC_conv hx₀ (hx_mem k) (sub_nonneg.mpr hdiv_le) hdiv_nonneg
        (sub_add_cancel 1 (t / tSeq k))
      have heq : (1 - t / tSeq k) • x₀ + (t / tSeq k) • (x₀ + tSeq k • vSeq k) =
          x₀ + t • vSeq k := by
        rw [smul_add, smul_smul, div_mul_cancel₀ t htk_pos.ne', ← add_assoc, ← add_smul,
          sub_add_cancel, one_smul]
      rwa [heq] at hconv_mem
    have hlim : Tendsto (fun k ↦ x₀ + t • vSeq k) atTop (𝓝 (x₀ + t • v)) :=
      tendsto_const_nhds.add (hv_lim.const_smul t)
    exact hC_closed.mem_of_tendsto hlim hev_mem

/-- If `N` is a definite seminorm on `EuclideanSpace ℝ (Fin n)` and `N` is `σ`-strongly quasiconvex
on `C`, then `C` is bounded. -/
theorem isBounded_of_isSigmaStronglyQuasiconvexOn_seminorm {n : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hN : N.IsDefinite)
    {C : Set (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
    (hf : IsSigmaStronglyQuasiconvexOn C σ N) :
    Bornology.IsBounded C := by
  by_contra hC_unb
  have hf_cl : IsSigmaStronglyQuasiconvexOn (_root_.closure C) σ N :=
    hf.closure (continuous_seminorm_euclidean N).continuousOn
  have hcl_unb : ¬ Bornology.IsBounded (_root_.closure C) := fun hbdd ↦
    hC_unb (hbdd.subset subset_closure)
  obtain ⟨x₀, hx₀⟩ : (_root_.closure C).Nonempty := by
    rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hf_cl
    exact hf_cl.2.1
  have hex_seq : ∀ k : ℕ, ∃ x ∈ _root_.closure C, (k : ℝ) + 1 ≤ ‖x - x₀‖ := fun k ↦ by
    by_contra hall
    push Not at hall
    refine hcl_unb (isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + ((k : ℝ) + 1), fun x hx ↦ ?_⟩)
    have hlt := (hall x hx).le
    have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le x₀ (x - x₀)
    linarith
  choose xSeq hxSeq_mem hxSeq_norm using hex_seq
  let sSeq : ℕ → ℝ := fun k ↦ ‖xSeq k - x₀‖
  have hs_pos : ∀ k : ℕ, 0 < sSeq k := fun k ↦
    (by positivity : (0 : ℝ) < (k : ℝ) + 1).trans_le (hxSeq_norm k)
  have hs_lim : Tendsto sSeq atTop atTop :=
    tendsto_atTop_mono hxSeq_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (sSeq k)⁻¹ • (xSeq k - x₀)
  have hu_sphere : ∀ k : ℕ, uSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [uSeq, sSeq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos k).le),
      inv_mul_cancel₀ (hs_pos k).ne']
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_sub_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sphere
  have hu_norm : ‖u‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hNu_pos : 0 < N u := hN.pos_of_ne_zero hu_ne
  let v : EuclideanSpace ℝ (Fin n) := (N u)⁻¹ • u
  have hv_norm_N : N v = 1 := by
    dsimp [v]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hNu_pos.le),
      inv_mul_cancel₀ hNu_pos.ne']
  have hv_norm_eucl_pos : 0 < ‖v‖ := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNu_pos.le), hu_norm, mul_one]
    exact inv_pos.mpr hNu_pos
  let tSeq : ℕ → ℝ := fun k ↦ sSeq (φ k) * N u
  let vSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (N u)⁻¹ • uSeq (φ k)
  have ht_pos : ∀ k : ℕ, 0 < tSeq k := fun k ↦ mul_pos (hs_pos (φ k)) hNu_pos
  have hv_lim : Tendsto vSeq atTop (𝓝 v) := hu_sub_lim.const_smul (N u)⁻¹
  have ht_lim : Tendsto tSeq atTop atTop :=
    (hs_lim.comp hφ_mono.tendsto_atTop).atTop_mul_const hNu_pos
  have hx_ray_mem : ∀ k : ℕ, x₀ + tSeq k • vSeq k ∈ _root_.closure C := fun k ↦ by
    have heq : x₀ + tSeq k • vSeq k = xSeq (φ k) := by
      dsimp [tSeq, vSeq, uSeq]
      rw [smul_smul, smul_smul]
      have hs_ne : sSeq (φ k) ≠ 0 := (hs_pos (φ k)).ne'
      have h1 : sSeq (φ k) * N u * (N u)⁻¹ * (sSeq (φ k))⁻¹ = 1 := by
        field_simp [hs_ne, hNu_pos.ne']
      rw [h1, one_smul, add_sub_cancel]
    rw [heq]
    exact hxSeq_mem (φ k)
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hf_cl
  rcases hf_cl with ⟨hσ_pos, _, hcl_conv, _, hcl_qc⟩
  have hray_sub := ray_subset_of_seq_tendsto isClosed_closure hcl_conv hx₀ ht_pos hv_lim ht_lim
    hx_ray_mem
  have hline_qc : IsSigmaStronglyQuasiconvexOn (Set.Ici (0 : ℝ)) (σ * ‖v‖ ^ 2)
      (fun t : ℝ ↦ N (x₀ + t • v)) := by
    have hσv_pos : 0 < σ * ‖v‖ ^ 2 := mul_pos hσ_pos (sq_pos_of_pos hv_norm_eucl_pos)
    rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff]
    refine ⟨hσv_pos, ⟨0, le_rfl⟩, convex_Ici 0, hσv_pos.le,
      fun s hs t ht lam hlam0 hlam1 ↦ ?_⟩
    have hxs : x₀ + s • v ∈ _root_.closure C := hray_sub ⟨s, hs, rfl⟩
    have hxt : x₀ + t • v ∈ _root_.closure C := hray_sub ⟨t, ht, rfl⟩
    have hcomb : lam • (x₀ + s • v) + (1 - lam) • (x₀ + t • v) =
        x₀ + (lam • s + (1 - lam) • t) • v := by
      simp only [smul_eq_mul]
      module
    have hdiff : (x₀ + s • v) - (x₀ + t • v) = (s - t) • v := by
      module
    have hnorm_diff : ‖(x₀ + s • v) - (x₀ + t • v)‖ ^ 2 = ‖v‖ ^ 2 * ‖s - t‖ ^ 2 := by
      rw [hdiff, norm_smul, mul_pow]
      ring
    have hstep := hcl_qc hxs hxt hlam0 hlam1
    rw [hcomb, hnorm_diff] at hstep
    linarith
  have hIci_bdd := isBounded_interval_of_isSigmaStronglyQuasiconvexOn_line N x₀ v hv_norm_N
    hline_qc
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hIci_bdd
  have hmem : max M 0 + 1 ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ max M 0 + 1
    positivity
  have hle := hM (max M 0 + 1) hmem
  rw [Real.norm_of_nonneg hmem] at hle
  linarith [le_max_left M 0]

end BoundednessNecessity

/-! ### 3. `(p - 1)`-Strong Convexity of `‖·‖_p ^ 2` and Characterization for `1 < p ≤ 2` -/

section LpCharacterization

private lemma two_le_rpow_sub_two_add {p u : ℝ} (hp2 : p ≤ 2) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 ≤ (1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) := by
  have h0 : 0 ≤ 2 - p := sub_nonneg.mpr hp2
  have h1x_pos : 0 < 1 + u := by linarith
  have h1mx_pos : 0 < 1 - u := by linarith
  have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have h1mu2_le : 1 - u ^ 2 ≤ 1 := by nlinarith
  have hprod_ge_one : 1 ≤ ((1 + u) ^ (p - 2)) * ((1 - u) ^ (p - 2)) := by
    have hmul : ((1 + u) ^ (p - 2)) * ((1 - u) ^ (p - 2)) = (1 - u ^ 2) ^ (p - 2) := by
      rw [← Real.mul_rpow h1x_pos.le h1mx_pos.le]
      congr 1
      ring
    rw [hmul]
    calc
      (1 : ℝ) = (1 - u ^ 2) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (1 - u ^ 2) ^ (p - 2) :=
        Real.rpow_le_rpow_of_exponent_ge h1mu2_pos h1mu2_le (by linarith)
  have ha_pos : 0 < (1 + u) ^ (p - 2) := Real.rpow_pos_of_pos h1x_pos _
  have hb_pos : 0 < (1 - u) ^ (p - 2) := Real.rpow_pos_of_pos h1mx_pos _
  have hsq : 0 ≤ (Real.sqrt ((1 + u) ^ (p - 2)) - Real.sqrt ((1 - u) ^ (p - 2))) ^ 2 :=
    sq_nonneg _
  have hexp :
      (Real.sqrt ((1 + u) ^ (p - 2)) - Real.sqrt ((1 - u) ^ (p - 2))) ^ 2 =
        (1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) -
          2 * Real.sqrt (((1 + u) ^ (p - 2)) * ((1 - u) ^ (p - 2))) := by
    have hmul_sqrt := Real.sqrt_mul ha_pos.le ((1 - u) ^ (p - 2))
    calc
      (Real.sqrt ((1 + u) ^ (p - 2)) - Real.sqrt ((1 - u) ^ (p - 2))) ^ 2 =
          Real.sqrt ((1 + u) ^ (p - 2)) ^ 2 + Real.sqrt ((1 - u) ^ (p - 2)) ^ 2 -
            2 * (Real.sqrt ((1 + u) ^ (p - 2)) * Real.sqrt ((1 - u) ^ (p - 2))) := by ring
      _ = (1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) -
            2 * Real.sqrt (((1 + u) ^ (p - 2)) * ((1 - u) ^ (p - 2))) := by
        rw [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le, ← hmul_sqrt]
  have hsqrt_ge_one : 1 ≤ Real.sqrt (((1 + u) ^ (p - 2)) * ((1 - u) ^ (p - 2))) := by
    simpa using Real.sqrt_le_sqrt hprod_ge_one
  linarith

private lemma rpow_sub_one_diff_ge_linear {p u : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (p - 1) * u ≤ (1 + u) ^ (p - 1) - (1 - u) ^ (p - 1) := by
  let ψ : ℝ → ℝ := fun x ↦ (1 + x) ^ (p - 1) - (1 - x) ^ (p - 1) - 2 * (p - 1) * x
  let ψ' : ℝ → ℝ := fun x ↦ (p - 1) * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2) - 2)
  have hhasDeriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := fun x hx ↦ by
    have h1x_pos : 0 < 1 + x := by linarith [hx.1]
    have h1mx_pos : 0 < 1 - x := by linarith [hx.2]
    have hexp_sub : p - 1 - 1 = p - 2 := by ring
    have hd1 : HasDerivAt (fun y ↦ (1 + y) ^ (p - 1)) ((p - 1) * (1 + x) ^ (p - 2)) x := by
      have hadd1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hr := hadd1.rpow_const (p := p - 1) (Or.inl h1x_pos.ne')
      rw [hexp_sub, one_mul] at hr
      exact hr
    have hd2 : HasDerivAt (fun y ↦ (1 - y) ^ (p - 1)) (-((p - 1) * (1 - x) ^ (p - 2))) x := by
      have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hr := hsub1.rpow_const (p := p - 1) (Or.inl h1mx_pos.ne')
      rw [hexp_sub] at hr
      convert hr using 1
      ring
    have hd3 : HasDerivAt (fun y ↦ 2 * (p - 1) * y) (2 * (p - 1)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * (p - 1))
    convert (hd1.sub hd2).sub hd3 using 1
    dsimp [ψ']
    ring
  have hcont : ContinuousOn ψ (Set.Ico 0 1) :=
    fun x hx ↦ (hhasDeriv x hx).continuousAt.continuousWithinAt
  have hderiv_within : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt ψ (ψ' x) (interior (Set.Ico (0 : ℝ) 1)) x := fun x hx ↦
    (hhasDeriv x (interior_subset hx)).hasDerivWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ ψ' x := fun x hx ↦ by
    have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
    have hsum := two_le_rpow_sub_two_add hp2 hx'.1 hx'.2
    exact mul_nonneg (by linarith) (by linarith)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv_within
    hderiv_nonneg
  have h0_le := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    simp
  rw [hψ0] at h0_le
  dsimp [ψ] at h0_le
  linarith

private lemma one_add_rpow_half_le_avg_rpow {p u : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + (p - 1) * u ^ 2) ^ (p / 2) ≤ ((1 + u) ^ p + (1 - u) ^ p) / 2 := by
  let Φ : ℝ → ℝ := fun x ↦ ((1 + x) ^ p + (1 - x) ^ p) / 2 - (1 + (p - 1) * x ^ 2) ^ (p / 2)
  let Φ' : ℝ → ℝ := fun x ↦
    (p / 2) * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1) -
      2 * (p - 1) * x * (1 + (p - 1) * x ^ 2) ^ (p / 2 - 1))
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hcont : ContinuousOn Φ (Set.Icc 0 1) := by
    have hc1 : Continuous (fun x : ℝ ↦ (1 + x) ^ p) :=
      (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le
    have hc2 : Continuous (fun x : ℝ ↦ (1 - x) ^ p) :=
      (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le
    have hc3 : Continuous (fun x : ℝ ↦ (1 + (p - 1) * x ^ 2) ^ (p / 2)) :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).rpow_const
        fun _ ↦ Or.inr (by positivity)
    exact (((hc1.add hc2).div_const 2).sub hc3).continuousOn
  have hhasDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' x) x := fun x hx ↦ by
    have h1x_pos : 0 < 1 + x := by linarith [hx.1]
    have h1mx_pos : 0 < 1 - x := by linarith [hx.2]
    have hquad_pos : 0 < 1 + (p - 1) * x ^ 2 := by
      have : 0 ≤ (p - 1) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
      linarith
    have hd1 : HasDerivAt (fun y ↦ (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
      have hadd1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hr := hadd1.rpow_const (p := p) (Or.inl h1x_pos.ne')
      rw [one_mul] at hr
      exact hr
    have hd2 : HasDerivAt (fun y ↦ (1 - y) ^ p) (-(p * (1 - x) ^ (p - 1))) x := by
      have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hr := hsub1.rpow_const (p := p) (Or.inl h1mx_pos.ne')
      convert hr using 1
      ring
    have hd_quad : HasDerivAt (fun y : ℝ ↦ 1 + (p - 1) * y ^ 2) (2 * (p - 1) * x) x := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        have hr := Real.hasDerivAt_rpow_const (x := x) (p := (2 : ℝ)) (Or.inr (by norm_num))
        have hfun : (fun y : ℝ ↦ y ^ (2 : ℝ)) = fun y : ℝ ↦ y ^ 2 := funext Real.rpow_two
        have hval : (2 : ℝ) * x ^ ((2 : ℝ) - 1) = 2 * x := by
          rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
        rwa [hfun, hval] at hr
      have hmul := hpow.const_mul (p - 1)
      have hadd := hmul.const_add 1
      convert hadd using 1
      ring
    have hd3 : HasDerivAt (fun y ↦ (1 + (p - 1) * y ^ 2) ^ (p / 2))
        ((p / 2) * (2 * (p - 1) * x) * (1 + (p - 1) * x ^ 2) ^ (p / 2 - 1)) x := by
      have hr := hd_quad.rpow_const (p := p / 2) (Or.inl hquad_pos.ne')
      convert hr using 1
      ring
    convert ((hd1.add hd2).div_const 2).sub hd3 using 1
    dsimp [Φ']
    ring
  have hderiv_within : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt Φ (Φ' x) (interior (Set.Icc (0 : ℝ) 1)) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact (hhasDeriv x hx).hasDerivWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ Φ' x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hdiff := rpow_sub_one_diff_ge_linear hp1 hp2 hx.1.le hx.2
    have hquad_ge_one : 1 ≤ 1 + (p - 1) * x ^ 2 := by
      have : 0 ≤ (p - 1) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
      linarith
    have hrpow_le_one : (1 + (p - 1) * x ^ 2) ^ (p / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hquad_ge_one (by linarith)
    have hterm_le :
        2 * (p - 1) * x * (1 + (p - 1) * x ^ 2) ^ (p / 2 - 1) ≤ 2 * (p - 1) * x := by
      have hx_pos : 0 < x := hx.1
      have hp1_pos : 0 < p - 1 := by linarith
      exact mul_le_of_le_one_right (by positivity) hrpow_le_one
    exact mul_nonneg (by positivity) (by linarith)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv_within
    hderiv_nonneg
  have h0_le := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ]
    simp
  rw [hΦ0] at h0_le
  dsimp [Φ] at h0_le
  linarith

private lemma two_point_rpow_unit {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ((1 + t) / 2) ^ 2 + (p - 1) * ((1 - t) / 2) ^ 2 ≤ ((1 + t ^ p) / 2) ^ (2 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let u : ℝ := (1 - t) / (1 + t)
  have h1t_pos : 0 < 1 + t := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) h1t_pos.le
  have hu1 : u ≤ 1 := (div_le_one h1t_pos).mpr (by linarith)
  have h1u_eq : 1 + u = 2 / (1 + t) := by
    dsimp [u]
    field_simp [h1t_pos.ne']
    ring
  have h1mu_eq : 1 - u = 2 / (1 + t) * t := by
    dsimp [u]
    field_simp [h1t_pos.ne']
    ring
  have hcore := one_add_rpow_half_le_avg_rpow hp1 hp2 hu0 hu1
  have hlhs_base : 0 ≤ 1 + (p - 1) * u ^ 2 := by
    have : 0 ≤ (p - 1) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
    linarith
  have hexp_cancel : p / 2 * (2 / p) = 1 := by
    field_simp [hp_pos.ne']
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_base _) hcore (by positivity : 0 ≤ 2 / p)
  rw [← Real.rpow_mul hlhs_base, hexp_cancel, Real.rpow_one] at hpow
  have hlhs_id : 1 + (p - 1) * u ^ 2 =
      4 / (1 + t) ^ 2 * (((1 + t) / 2) ^ 2 + (p - 1) * ((1 - t) / 2) ^ 2) := by
    dsimp [u]
    field_simp [h1t_pos.ne']
    ring
  have hfac_nonneg : 0 ≤ 2 / (1 + t) := by positivity
  have ht_rpow_nonneg : 0 ≤ (1 + t ^ p) / 2 := by
    have : 0 ≤ t ^ p := Real.rpow_nonneg ht0 _
    positivity
  have hsum_u : ((1 + u) ^ p + (1 - u) ^ p) / 2 =
      ((2 / (1 + t)) ^ p) * ((1 + t ^ p) / 2) := by
    rw [h1u_eq, h1mu_eq, Real.mul_rpow hfac_nonneg ht0]
    ring
  have hrhs_id : (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p) =
      4 / (1 + t) ^ 2 * (((1 + t ^ p) / 2) ^ (2 / p)) := by
    rw [hsum_u, Real.mul_rpow (Real.rpow_nonneg hfac_nonneg _) ht_rpow_nonneg,
      ← Real.rpow_mul hfac_nonneg, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
    congr 1
    field_simp [h1t_pos.ne']
    norm_num
  rw [hlhs_id, hrhs_id] at hpow
  exact le_of_mul_le_mul_left hpow (by positivity : 0 < 4 / (1 + t) ^ 2)

private lemma two_point_rpow_Icc_neg_one_one {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    ((1 + t) / 2) ^ 2 + (p - 1) * ((1 - t) / 2) ^ 2 ≤ ((1 + |t| ^ p) / 2) ^ (2 / p) := by
  rcases le_or_gt 0 t with ht0 | ht_neg
  · rw [abs_of_nonneg ht0]
    exact two_point_rpow_unit hp1 hp2 ht0 ht_hi
  · let s : ℝ := -t
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hpos_step := two_point_rpow_unit hp1 hp2 hs0 hs1
    have habs : |t| = s := by
      dsimp [s]
      exact abs_of_neg ht_neg
    rw [habs]
    have hcomp : ((1 + t) / 2) ^ 2 + (p - 1) * ((1 - t) / 2) ^ 2 ≤
        ((1 + s) / 2) ^ 2 + (p - 1) * ((1 - s) / 2) ^ 2 := by
      dsimp [s]
      have hdiff : (((1 + -t) / 2) ^ 2 + (p - 1) * ((1 - -t) / 2) ^ 2) -
          (((1 + t) / 2) ^ 2 + (p - 1) * ((1 - t) / 2) ^ 2) = (2 - p) * (-t) := by ring
      nlinarith
    exact hcomp.trans hpos_step

/-- Scalar Ball–Carlen–Lieb two-point inequality: for `1 < p ≤ 2` and all `a, b : ℝ`,
`((a + b) / 2) ^ 2 + (p - 1) * ((a - b) / 2) ^ 2 ≤ ((|a| ^ p + |b| ^ p) / 2) ^ (2 / p)`. -/
theorem two_point_rpow_strong_convex {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : ℝ) :
    ((a + b) / 2) ^ 2 + (p - 1) * ((a - b) / 2) ^ 2 ≤
      ((|a| ^ p + |b| ^ p) / 2) ^ (2 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have haux : ∀ x y : ℝ, |y| ≤ |x| →
      ((x + y) / 2) ^ 2 + (p - 1) * ((x - y) / 2) ^ 2 ≤
        ((|x| ^ p + |y| ^ p) / 2) ^ (2 / p) := fun x y hxy ↦ by
    rcases eq_or_ne x 0 with rfl | hx_ne
    · have hy0 : y = 0 := abs_nonpos_iff.mp (by simpa using hxy)
      subst hy0
      simp [Real.zero_rpow hp_pos.ne', Real.zero_rpow (div_pos two_pos hp_pos).ne']
    · let t : ℝ := y / x
      have ht_abs : |t| ≤ 1 := by
        dsimp [t]
        rw [abs_div]
        exact (div_le_one (abs_pos.mpr hx_ne)).mpr hxy
      have ht_bounds := abs_le.mp ht_abs
      have hunit := two_point_rpow_Icc_neg_one_one hp1 hp2 ht_bounds.1 ht_bounds.2
      have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg x)
      have hlhs : x ^ 2 * (((1 + t) / 2) ^ 2 + (p - 1) * ((1 - t) / 2) ^ 2) =
          ((x + y) / 2) ^ 2 + (p - 1) * ((x - y) / 2) ^ 2 := by
        dsimp [t]
        field_simp [hx_ne]
      have h1t_nonneg : 0 ≤ (1 + |t| ^ p) / 2 := by
        have : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg t) _
        positivity
      have hx_rpow_eq : x ^ 2 = (|x| ^ p) ^ (2 / p) := by
        rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two, sq_abs]
      have hrhs : x ^ 2 * (((1 + |t| ^ p) / 2) ^ (2 / p)) =
          ((|x| ^ p + |y| ^ p) / 2) ^ (2 / p) := by
        rw [hx_rpow_eq, ← Real.mul_rpow (Real.rpow_nonneg (abs_nonneg x) _) h1t_nonneg]
        congr 1
        dsimp [t]
        rw [abs_div, Real.div_rpow (abs_nonneg y) (abs_nonneg x)]
        have hxp_ne : |x| ^ p ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hx_ne) _).ne'
        field_simp [hxp_ne]
      rwa [hlhs, hrhs] at hmul
  rcases le_total |b| |a| with hba | hab
  · exact haux a b hba
  · have hswap := haux b a hab
    have hlhs_eq : ((b + a) / 2) ^ 2 + (p - 1) * ((b - a) / 2) ^ 2 =
        ((a + b) / 2) ^ 2 + (p - 1) * ((a - b) / 2) ^ 2 := by ring
    have hrhs_eq : (|b| ^ p + |a| ^ p) / 2 = (|a| ^ p + |b| ^ p) / 2 := by ring
    rwa [hlhs_eq, hrhs_eq] at hswap

/-- Ball–Carlen–Lieb two-point `(p - 1)`-uniform convexity inequality for `lpNorm p · ^ 2`
(`1 < p ≤ 2`) on `EuclideanSpace ℝ (Fin n)`:
`lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 + (p.toReal - 1) * lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ 2 ≤`
`(lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2`. -/
theorem lpNorm_sq_midpoint_add_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (x y : EuclideanSpace ℝ (Fin n)) :
    lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 +
        (p.toReal - 1) * lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ 2 ≤
      (lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2 := by
  have hp_ge_one : 1 ≤ p := hp1.le
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp1_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  have hp2_real : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp2
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1_real
  have hexp_pq : p.toReal / 2 * (2 / p.toReal) = 1 := by
    field_simp [hp_pos.ne']
  have hexp_qp : 2 / p.toReal * (p.toReal / 2) = 1 := by
    field_simp [hp_pos.ne']
  let q : ℝ≥0∞ := ENNReal.ofReal (2 / p.toReal)
  have hq_toReal : q.toReal = 2 / p.toReal := ENNReal.toReal_ofReal (by positivity)
  have hq_ge_one : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hp_pos).mpr hp2_real)
  have hq_pos : 0 < q.toReal := by
    rw [hq_toReal]
    positivity
  have : Fact (1 ≤ q) := ⟨hq_ge_one⟩
  let A : Fin n → ℝ := fun i ↦ ((x i + y i) / 2) ^ 2
  let B : Fin n → ℝ := fun i ↦ (p.toReal - 1) * ((x i - y i) / 2) ^ 2
  have hA_nonneg : ∀ i, 0 ≤ A i := fun i ↦ sq_nonneg _
  have hB_nonneg : ∀ i, 0 ≤ B i := fun i ↦ mul_nonneg (by linarith) (sq_nonneg _)
  let w : Fin n → PiLp q (fun _ : Fin 2 ↦ ℝ) :=
    fun i ↦ WithLp.toLp q ![A i ^ (p.toReal / 2), B i ^ (p.toReal / 2)]
  have htri_sum : ‖∑ i : Fin n, w i‖ ≤ ∑ i : Fin n, ‖w i‖ := norm_sum_le Finset.univ w
  have hw_norm : ∀ i : Fin n, ‖w i‖ ≤ (|x i| ^ p.toReal + |y i| ^ p.toReal) / 2 := fun i ↦ by
    rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two]
    have hw0 : w i 0 = A i ^ (p.toReal / 2) := rfl
    have hw1 : w i 1 = B i ^ (p.toReal / 2) := rfl
    rw [hw0, hw1, Real.norm_of_nonneg (Real.rpow_nonneg (hA_nonneg i) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (hB_nonneg i) _), hq_toReal,
      ← Real.rpow_mul (hA_nonneg i), ← Real.rpow_mul (hB_nonneg i),
      hexp_pq, Real.rpow_one, Real.rpow_one, one_div_div]
    have h1d := two_point_rpow_strong_convex hp1_real hp2_real (x i) (y i)
    have hbase : 0 ≤ (|x i| ^ p.toReal + |y i| ^ p.toReal) / 2 := by
      have : 0 ≤ |x i| ^ p.toReal := Real.rpow_nonneg (abs_nonneg _) _
      have : 0 ≤ |y i| ^ p.toReal := Real.rpow_nonneg (abs_nonneg _) _
      positivity
    have hrpow := Real.rpow_le_rpow (add_nonneg (hA_nonneg i) (hB_nonneg i)) h1d
      (by positivity : 0 ≤ p.toReal / 2)
    rwa [← Real.rpow_mul hbase, hexp_qp, Real.rpow_one] at hrpow
  have hsum_A : ∑ i : Fin n, A i ^ (p.toReal / 2) =
      lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ p.toReal := by
    rw [lpNorm_rpow_eq_sum hp_ge_one hpt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrhs_coord : |(((1 / 2 : ℝ) • (x + y)) i)| = |(x i + y i) / 2| := by
      congr 1
      simp [PiLp.smul_apply, PiLp.add_apply]
      ring
    rw [hrhs_coord]
    dsimp [A]
    rw [← sq_abs ((x i + y i) / 2), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have hsum_B : ∑ i : Fin n, B i ^ (p.toReal / 2) =
      (p.toReal - 1) ^ (p.toReal / 2) * lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ p.toReal := by
    rw [lpNorm_rpow_eq_sum hp_ge_one hpt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrhs_coord : |(((1 / 2 : ℝ) • (x - y)) i)| = |(x i - y i) / 2| := by
      congr 1
      simp [PiLp.smul_apply, PiLp.sub_apply]
      ring
    rw [hrhs_coord]
    dsimp [B]
    rw [Real.mul_rpow (by linarith) (sq_nonneg _), ← sq_abs ((x i - y i) / 2),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2
    ring
  have hlhs_norm :
      (lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 +
          (p.toReal - 1) * lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ 2) ^ (p.toReal / 2) =
        ‖∑ i : Fin n, w i‖ := by
    rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two]
    have hsum0 : (∑ i : Fin n, w i) 0 = ∑ i : Fin n, A i ^ (p.toReal / 2) := by
      simp [w]
    have hsum1 : (∑ i : Fin n, w i) 1 = ∑ i : Fin n, B i ^ (p.toReal / 2) := by
      simp [w]
    have hm_nn : 0 ≤ lpNorm p ((1 / 2 : ℝ) • (x + y)) := lpNorm_nonneg p _
    have hd_nn : 0 ≤ lpNorm p ((1 / 2 : ℝ) • (x - y)) := lpNorm_nonneg p _
    have hpm1_nn : 0 ≤ p.toReal - 1 := by linarith
    rw [hsum0, hsum1, hsum_A, hsum_B, hq_toReal, one_div_div,
      Real.norm_of_nonneg (Real.rpow_nonneg hm_nn _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpm1_nn _) (Real.rpow_nonneg hd_nn _)),
      ← Real.rpow_mul hm_nn, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two,
      Real.mul_rpow (Real.rpow_nonneg hpm1_nn _) (Real.rpow_nonneg hd_nn _),
      ← Real.rpow_mul hpm1_nn, hexp_pq, Real.rpow_one,
      ← Real.rpow_mul hd_nn, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
  have hrhs_sum : ∑ i : Fin n, (|x i| ^ p.toReal + |y i| ^ p.toReal) / 2 =
      (lpNorm p x ^ p.toReal + lpNorm p y ^ p.toReal) / 2 := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div,
      ← lpNorm_rpow_eq_sum hp_ge_one hpt]
  have hconc : (lpNorm p x ^ p.toReal + lpNorm p y ^ p.toReal) / 2 ≤
      ((lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2) ^ (p.toReal / 2) := by
    have hc := Real.concaveOn_rpow (by positivity : 0 ≤ p.toReal / 2)
      (by linarith : p.toReal / 2 ≤ 1)
    have hx2_mem : lpNorm p x ^ 2 ∈ Set.Ici (0 : ℝ) := sq_nonneg _
    have hy2_mem : lpNorm p y ^ 2 ∈ Set.Ici (0 : ℝ) := sq_nonneg _
    have hj := hc.2 hx2_mem hy2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hx_id : (lpNorm p x ^ 2) ^ (p.toReal / 2) = lpNorm p x ^ p.toReal := by
      rw [← Real.rpow_natCast (lpNorm p x) 2, ← Real.rpow_mul (lpNorm_nonneg p x)]
      congr 1
      ring
    have hy_id : (lpNorm p y ^ 2) ^ (p.toReal / 2) = lpNorm p y ^ p.toReal := by
      rw [← Real.rpow_natCast (lpNorm p y) 2, ← Real.rpow_mul (lpNorm_nonneg p y)]
      congr 1
      ring
    simp only [smul_eq_mul] at hj
    rw [hx_id, hy_id] at hj
    have h1 : (1 / 2 : ℝ) * lpNorm p x ^ p.toReal + (1 / 2 : ℝ) * lpNorm p y ^ p.toReal =
        (lpNorm p x ^ p.toReal + lpNorm p y ^ p.toReal) / 2 := by ring
    have h2 : (1 / 2 : ℝ) * lpNorm p x ^ 2 + (1 / 2 : ℝ) * lpNorm p y ^ 2 =
        (lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2 := by ring
    rwa [h1, h2] at hj
  have hchain :
      (lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 +
          (p.toReal - 1) * lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ 2) ^ (p.toReal / 2) ≤
        ((lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2) ^ (p.toReal / 2) :=
    hlhs_norm.le.trans
      (htri_sum.trans ((Finset.sum_le_sum fun i _ ↦ hw_norm i).trans (hrhs_sum.le.trans hconc)))
  have hlhs_nn : 0 ≤ lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 +
      (p.toReal - 1) * lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hrhs_nn : 0 ≤ (lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2 := by positivity
  exact (Real.rpow_le_rpow_iff hlhs_nn hrhs_nn (by positivity : 0 < p.toReal / 2)).mp hchain

/-- Euclidean-modulus midpoint strong convexity of `x ↦ lpNorm p x ^ 2` for `1 < p ≤ 2`:
`lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 ≤`
`(lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2 - ((p.toReal - 1) / 4) * ‖x - y‖ ^ 2`. -/
theorem lpNorm_sq_midpoint_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (x y : EuclideanSpace ℝ (Fin n)) :
    lpNorm p ((1 / 2 : ℝ) • (x + y)) ^ 2 ≤
      (lpNorm p x ^ 2 + lpNorm p y ^ 2) / 2 - ((p.toReal - 1) / 4) * ‖x - y‖ ^ 2 := by
  have hp1_real : 1 < p.toReal := by
    have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  have hadd := lpNorm_sq_midpoint_add_le hp1 hp2 x y
  have hsmul : lpNorm p ((1 / 2 : ℝ) • (x - y)) ^ 2 = (1 / 4 : ℝ) * lpNorm p (x - y) ^ 2 := by
    rw [lpNorm_smul (zero_lt_one.trans hp1), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hcomp : ‖x - y‖ ^ 2 ≤ lpNorm p (x - y) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_lpNorm hp1.le hp2 (x - y)) 2
  rw [hsmul] at hadd
  nlinarith

/-- Sufficiency direction of the `ℓ_p` characterization (`1 < p ≤ 2`): on every nonempty bounded
convex subset `C ⊆ EuclideanSpace ℝ (Fin n)`, there exists `σ > 0` such that `lpNorm p` is
`σ`-strongly quasiconvex on `C`. -/
theorem exists_isSigmaStronglyQuasiconvexOn_lpNorm_of_isBounded {n : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp2 : p ≤ 2) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C) :
    ∃ σ : ℝ, IsSigmaStronglyQuasiconvexOn C σ (lpNorm p) := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp1_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  obtain ⟨R, hR_pos, hR_norm⟩ := hC_bdd.exists_pos_norm_le
  let L : ℝ := ∑ i : Fin n, lpSeminorm n p hp1.le (EuclideanSpace.single i 1)
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  let M : ℝ := L * R + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ x ∈ C, lpNorm p x ≤ M := fun x hx ↦ by
    have h1 : lpNorm p x ≤ L * ‖x‖ := by
      simpa [L, lpSeminorm_apply] using seminorm_le_sum_mul_norm (lpSeminorm n p hp1.le) x
    have h2 : L * ‖x‖ ≤ L * R := mul_le_mul_of_nonneg_left (hR_norm x hx) hL_nonneg
    dsimp [M]
    linarith
  refine ⟨(p.toReal - 1) / M, ?_⟩
  have hσ_pos : 0 < (p.toReal - 1) / M := div_pos (by linarith) hM_pos
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff]
  refine ⟨hσ_pos, hC_ne, hC_conv, hσ_pos.le, fun x hx y hy lam hlam0 hlam1 ↦ ?_⟩
  have hcont_sq : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ lpNorm p z ^ 2) C := by
    have hcont_lp : Continuous (lpNorm p (n := n)) := by
      simpa [funext (lpSeminorm_apply n p hp1.le)] using
        continuous_seminorm_euclidean (lpSeminorm n p hp1.le)
    exact (hcont_lp.pow 2).continuousOn
  have hmid_sq : ∀ x₁ ∈ C, ∀ x₂ ∈ C,
      lpNorm p ((1 / 2 : ℝ) • (x₁ + x₂)) ^ 2 ≤
        (lpNorm p x₁ ^ 2 + lpNorm p x₂ ^ 2) / 2 - ((p.toReal - 1) / 4) * ‖x₁ - x₂‖ ^ 2 :=
    fun x₁ _ x₂ _ ↦ lpNorm_sq_midpoint_le hp1 hp2 x₁ x₂
  have hseg_sq := segment_combo_le_of_midpoint hC_conv hcont_sq hmid_sq hx hy ⟨hlam0.le, hlam1.le⟩
  let K : ℝ := max (lpNorm p x) (lpNorm p y)
  let z : ℝ := lpNorm p (lam • x + (1 - lam) • y)
  have hz_nn : 0 ≤ z := lpNorm_nonneg p _
  have hK_nn : 0 ≤ K := le_trans (lpNorm_nonneg p x) (le_max_left _ _)
  have hK_le_M : K ≤ M := max_le (hM_bound x hx) (hM_bound y hy)
  have hx_sq_le : lpNorm p x ^ 2 ≤ K ^ 2 :=
    pow_le_pow_left₀ (lpNorm_nonneg p x) (le_max_left _ _) 2
  have hy_sq_le : lpNorm p y ^ 2 ≤ K ^ 2 :=
    pow_le_pow_left₀ (lpNorm_nonneg p y) (le_max_right _ _) 2
  have hcombo_K : lam * lpNorm p x ^ 2 + (1 - lam) * lpNorm p y ^ 2 ≤ K ^ 2 := by
    nlinarith
  let δ : ℝ := (p.toReal - 1) * lam * (1 - lam) * ‖x - y‖ ^ 2
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    have : 0 ≤ p.toReal - 1 := by linarith
    have : 0 ≤ 1 - lam := by linarith
    positivity
  have hz_sq_le : z ^ 2 ≤ K ^ 2 - δ := by
    dsimp [z, δ]
    linarith
  have hz_le_K : z ≤ K := by
    nlinarith
  have hdiff_prod : δ ≤ (K - z) * (2 * M) := by
    have h1 : δ ≤ (K - z) * (K + z) := by nlinarith
    have h2 : (K - z) * (K + z) ≤ (K - z) * (2 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact h1.trans h2
  have hdiv : δ / (2 * M) ≤ K - z := (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr hdiff_prod
  have hmod_eq : δ / (2 * M) =
      ((p.toReal - 1) / M) / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2 := by
    dsimp [δ]
    field_simp [hM_pos.ne']
  change z ≤ K - ((p.toReal - 1) / M) / 2 * lam * (1 - lam) * ‖x - y‖ ^ 2
  linarith

/-- For `1 < p ≤ 2` and any nonempty convex subset `C ⊆ EuclideanSpace ℝ (Fin n)`, the `ℓ_p`-norm
`lpNorm p` is `σ`-strongly quasiconvex on `C` for some `σ > 0` if and only if `C` is bounded. -/
theorem exists_isSigmaStronglyQuasiconvexOn_lpNorm_iff_isBounded {n : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp2 : p ≤ 2) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    (∃ σ : ℝ, IsSigmaStronglyQuasiconvexOn C σ (lpNorm p)) ↔ Bornology.IsBounded C := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hsem : IsSigmaStronglyQuasiconvexOn C σ (lpSeminorm n p hp1.le) := by
      simpa [funext (lpSeminorm_apply n p hp1.le)] using hσ
    exact isBounded_of_isSigmaStronglyQuasiconvexOn_seminorm
      (isDefinite_lpSeminorm n p hp1.le) hsem
  · exact exists_isSigmaStronglyQuasiconvexOn_lpNorm_of_isBounded hp1 hp2 hC_ne hC_conv

end LpCharacterization

end Papers.arxiv_2605_25614

