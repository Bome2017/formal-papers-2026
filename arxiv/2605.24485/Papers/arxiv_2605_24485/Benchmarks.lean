/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.Assumptions

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Non-Convex and Quadratic Benchmark Instantiations

Intended-domain instantiations of `BasicAssumptions`, `UniqueMinAssumptions`, and
`NondegenerateAssumptions` inside `namespace Papers.arxiv_2605_24485` for Qin Li, Sixu Li,
Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex optimization*
(`arXiv:2605.24485`).

## Main declarations

* `quadObj`: quadratic benchmark objective `x ↦ ‖x‖²` on `EuclideanSpace ℝ (Fin d)`,
  instantiating `BasicAssumptions`, `UniqueMinAssumptions`, and `NondegenerateAssumptions` at `0`.
* `doubleWell`: asymmetric non-convex double-well benchmark objective
  `W(x) = (‖x - e₀‖² + 1/4) ‖x + e₀‖²` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), instantiating
  `BasicAssumptions`, `UniqueMinAssumptions`, and `NondegenerateAssumptions` at `-e₀`, together
  with non-convexity (`not_convexOn_doubleWell`) and a strict nonglobal local minimizer
  (`exists_strictLocalMin_nonglobal_doubleWell`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Assumptions `\ref{basic_ass}`, `\ref{unique_min}`, `\ref{nondegenerate_ass}` instantiated on
  non-convex and quadratic objectives without extra axioms or hidden hypotheses.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_24485

open InnerProductSpace

private abbrev innerSLReal (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  innerSL ℝ

/-- Quadratic benchmark objective `x ↦ ‖x‖²` on `EuclideanSpace ℝ (Fin d)`. -/
def quadObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ ^ 2

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : quadObj d x = ‖x‖ ^ 2 := rfl

/-- `quadObj d` satisfies `BasicAssumptions` for every dimension `d : ℕ`. -/
theorem basicAssumptions_quadObj (d : ℕ) : BasicAssumptions (quadObj d) := by
  have hfun : quadObj d = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 := funext (quadObj_def d)
  rw [hfun]
  refine BasicAssumptions.of_quadLowerBound_polyDeriv (contDiff_norm_sq ℝ) one_pos
    (b := 0) (fun x ↦ by linarith) (Cg := 2) (pg := 1) (fun x ↦ ?_)
    (Ch := ‖(2 : ℝ) • innerSLReal d‖) (ph := 0) (fun x ↦ ?_)
  · rw [fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_natCast,
      Nat.cast_ofNat, innerSL_apply_norm]
    nlinarith [norm_nonneg x]
  · rw [fderiv_norm_sq, show (2 • ⇑(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) = ⇑((2 : ℝ) • innerSLReal d) from
      funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℝ 2 _).symm, ContinuousLinearMap.fderiv]
    simp

/-- `quadObj d` satisfies `UniqueMinAssumptions` with unique global minimizer `0`. -/
theorem uniqueMinAssumptions_quadObj (d : ℕ) : UniqueMinAssumptions (quadObj d) 0 where
  basic := basicAssumptions_quadObj d
  isMin y := by
    rw [quadObj_def, quadObj_def, norm_zero, zero_pow (by norm_num)]
    exact sq_nonneg _
  unique y hy := by
    rw [quadObj_def, quadObj_def, norm_zero, zero_pow (by norm_num)] at hy
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hy (sq_nonneg _)))

/-- `quadObj d` satisfies `NondegenerateAssumptions` at `0`. -/
theorem nondegenerateAssumptions_quadObj (d : ℕ) : NondegenerateAssumptions (quadObj d) 0 where
  uniqueMin := uniqueMinAssumptions_quadObj d
  contDiffAt := by
    have hfun : quadObj d = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 := funext (quadObj_def d)
    rw [hfun]
    exact (contDiff_norm_sq ℝ).contDiffAt
  posDef_hessian := by
    have hfun : quadObj d = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 := funext (quadObj_def d)
    have hmat : hessianMatrix (quadObj d) 0 = Matrix.diagonal (fun _ : Fin d ↦ (2 : ℝ)) := by
      ext i j
      rw [hessianMatrix_apply, hfun, fderiv_norm_sq,
        show (2 • ⇑(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) = ⇑((2 : ℝ) • innerSLReal d) from
          funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℝ 2 _).symm, ContinuousLinearMap.fderiv]
      simp only [smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      change 2 * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
      split_ifs <;> simp
    rw [hmat]
    exact Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- Asymmetric non-convex double-well objective
`W(x) = (‖x - e₀‖² + 1/4) * ‖x + e₀‖²` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
def doubleWell (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x - EuclideanSpace.single 0 1‖ ^ 2 + 1 / 4) * ‖x + EuclideanSpace.single 0 1‖ ^ 2

/-- Definitional unfolding of `doubleWell`. -/
theorem doubleWell_def (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    doubleWell d x =
      (‖x - EuclideanSpace.single 0 1‖ ^ 2 + 1 / 4) *
        ‖x + EuclideanSpace.single 0 1‖ ^ 2 := rfl

private lemma norm_single_zero_one (d : ℕ) [NeZero d] :
    ‖(EuclideanSpace.single (0 : Fin d) (1 : ℝ))‖ = 1 := by
  simp [PiLp.norm_single]

private lemma hasFDerivAt_norm_sq_shift {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y + c‖ ^ 2)
      ((2 : ℝ) • innerSLReal d (x + c)) x := by
  have hs := ((hasFDerivAt_id x).add_const c).norm_sq
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, ContinuousLinearMap.comp_id] at hs
  exact hs

private lemma hasFDerivAt_doubleWell (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (doubleWell d)
      ((‖x - EuclideanSpace.single 0 1‖ ^ 2 + 1 / 4) •
          ((2 : ℝ) • innerSLReal d (x + EuclideanSpace.single 0 1)) +
        (‖x + EuclideanSpace.single 0 1‖ ^ 2) •
          ((2 : ℝ) • innerSLReal d (x - EuclideanSpace.single 0 1))) x := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - e₀‖ ^ 2 + 1 / 4)
      ((2 : ℝ) • innerSLReal d (x - e₀)) x := by
    simpa only [sub_eq_add_neg] using (hasFDerivAt_norm_sq_shift (-e₀) x).add_const (1 / 4 : ℝ)
  have hfun : doubleWell d = fun y ↦ (‖y - e₀‖ ^ 2 + 1 / 4) * ‖y + e₀‖ ^ 2 :=
    funext (doubleWell_def d)
  rw [hfun]
  exact h1.mul (hasFDerivAt_norm_sq_shift e₀ x)

private lemma hasFDerivAt_fderiv_doubleWell (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fderiv ℝ (doubleWell d))
      (((‖x - EuclideanSpace.single 0 1‖ ^ 2 + 1 / 4) • ((2 : ℝ) • innerSLReal d) +
          ((2 : ℝ) • innerSLReal d (x - EuclideanSpace.single 0 1)).smulRight
            ((2 : ℝ) • innerSLReal d (x + EuclideanSpace.single 0 1))) +
        ((‖x + EuclideanSpace.single 0 1‖ ^ 2) • ((2 : ℝ) • innerSLReal d) +
          ((2 : ℝ) • innerSLReal d (x + EuclideanSpace.single 0 1)).smulRight
            ((2 : ℝ) • innerSLReal d (x - EuclideanSpace.single 0 1)))) x := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hfd : fderiv ℝ (doubleWell d) = fun y ↦
      (‖y - e₀‖ ^ 2 + 1 / 4) • ((2 : ℝ) • innerSLReal d (y + e₀)) +
        (‖y + e₀‖ ^ 2) • ((2 : ℝ) • innerSLReal d (y - e₀)) :=
    funext fun y ↦ (hasFDerivAt_doubleWell d y).fderiv
  rw [hfd]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - e₀‖ ^ 2 + 1 / 4)
      ((2 : ℝ) • innerSLReal d (x - e₀)) x := by
    simpa only [sub_eq_add_neg] using (hasFDerivAt_norm_sq_shift (-e₀) x).add_const (1 / 4 : ℝ)
  set I2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (2 : ℝ) • innerSLReal d
  have hLadd :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSLReal d (y + e₀)) I2 x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSLReal d (y + e₀)) =
        fun y ↦ I2 y + (2 : ℝ) • innerSLReal d e₀ := funext fun y ↦ by simp [I2, map_add, smul_add]
    rw [heq]
    exact I2.hasFDerivAt.add_const _
  have hLsub :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSLReal d (y - e₀)) I2 x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSLReal d (y - e₀)) =
        fun y ↦ I2 y - (2 : ℝ) • innerSLReal d e₀ := funext fun y ↦ by simp [I2, map_sub, smul_sub]
    rw [heq]
    exact I2.hasFDerivAt.sub_const _
  exact (h1.smul hLadd).add ((hasFDerivAt_norm_sq_shift e₀ x).smul hLsub)

/-- `doubleWell d` satisfies `BasicAssumptions` for every `d ≥ 1`. -/
theorem basicAssumptions_doubleWell (d : ℕ) [NeZero d] : BasicAssumptions (doubleWell d) := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_one d
  have hcont : ContDiff ℝ 2 (doubleWell d) := by
    have hfun : doubleWell d = fun x ↦ (‖x - e₀‖ ^ 2 + 1 / 4) * ‖x + e₀‖ ^ 2 :=
      funext (doubleWell_def d)
    rw [hfun]
    exact (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const))
  have hbound : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖‖x - e₀‖ ^ 2 + 1 / 4‖ ≤ 2 * (1 + ‖x‖) ^ 2 ∧ ‖‖x + e₀‖ ^ 2‖ ≤ (1 + ‖x‖) ^ 2 ∧
        ‖(2 : ℝ) • innerSLReal d (x - e₀)‖ ≤ 2 * (1 + ‖x‖) ∧
        ‖(2 : ℝ) • innerSLReal d (x + e₀)‖ ≤ 2 * (1 + ‖x‖) := fun x ↦ by
    have hsub : ‖x - e₀‖ ≤ 1 + ‖x‖ := by simpa [he₀, add_comm] using norm_sub_le x e₀
    have hadd : ‖x + e₀‖ ≤ 1 + ‖x‖ := by simpa [he₀, add_comm] using norm_add_le x e₀
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg x])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Real.norm_of_nonneg (by positivity)]; linarith [pow_le_pow_left₀ (norm_nonneg _) hsub 2]
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hadd 2
    · rw [norm_smul, Real.norm_ofNat, innerSL_apply_norm]; linarith
    · rw [norm_smul, Real.norm_ofNat, innerSL_apply_norm]; linarith
  refine BasicAssumptions.of_quadLowerBound_polyDeriv hcont
    (a := 1 / 8) (b := 1 / 4) (by norm_num) (fun x ↦ ?_)
    (Cg := 6) (pg := 3) (fun x ↦ ?_) (Ch := 14) (ph := 2) (fun x ↦ ?_)
  · have htr : ‖x‖ ≤ ‖x + e₀‖ + 1 := by
      simpa [he₀, add_sub_cancel_right] using norm_sub_le (x + e₀) e₀
    have hnorm : ‖x‖ ^ 2 ≤ 2 * ‖x + e₀‖ ^ 2 + 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg x) htr 2, sq_nonneg (‖x + e₀‖ - 1)]
    have hlower : (1 / 4 : ℝ) * ‖x + e₀‖ ^ 2 ≤ doubleWell d x := by
      rw [doubleWell_def]; nlinarith [sq_nonneg ‖x - e₀‖, sq_nonneg ‖x + e₀‖]
    linarith
  · obtain ⟨hg1, hg2, hL1, hL2⟩ := hbound x
    rw [(hasFDerivAt_doubleWell d x).fderiv]
    calc ‖(‖x - e₀‖ ^ 2 + 1 / 4) • ((2 : ℝ) • innerSLReal d (x + e₀)) +
            (‖x + e₀‖ ^ 2) • ((2 : ℝ) • innerSLReal d (x - e₀))‖
        ≤ ‖(‖x - e₀‖ ^ 2 + 1 / 4) • ((2 : ℝ) • innerSLReal d (x + e₀))‖ +
            ‖(‖x + e₀‖ ^ 2) • ((2 : ℝ) • innerSLReal d (x - e₀))‖ := norm_add_le _ _
      _ = ‖‖x - e₀‖ ^ 2 + 1 / 4‖ * ‖(2 : ℝ) • innerSLReal d (x + e₀)‖ +
            ‖‖x + e₀‖ ^ 2‖ * ‖(2 : ℝ) • innerSLReal d (x - e₀)‖ := by simp only [norm_smul]
      _ ≤ (2 * (1 + ‖x‖) ^ 2) * (2 * (1 + ‖x‖)) + (1 + ‖x‖) ^ 2 * (2 * (1 + ‖x‖)) := by gcongr
      _ = 6 * (1 + ‖x‖) ^ 3 := by ring
  · obtain ⟨hg1, hg2, hL1, hL2⟩ := hbound x
    set I2 := (2 : ℝ) • innerSLReal d
    have hI2 : ‖I2‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ by
      rw [smul_apply, norm_smul, Real.norm_ofNat, innerSL_apply_norm]
    have hsmul_le : ∀ (r : ℝ), ‖r • I2‖ ≤ |r| * ‖I2‖ := fun r ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
        rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (I2.le_opNorm u) (abs_nonneg r)
    have hA : ‖(‖x - e₀‖ ^ 2 + 1 / 4) • I2‖ ≤ 2 * (1 + ‖x‖) ^ 2 * 2 := by
      have hle := hsmul_le (‖x - e₀‖ ^ 2 + 1 / 4)
      rw [Real.norm_of_nonneg (by positivity)] at hg1
      rw [abs_of_nonneg (by positivity)] at hle
      exact hle.trans (mul_le_mul hg1 hI2 (ContinuousLinearMap.opNorm_nonneg I2) (by positivity))
    have hB : ‖((2 : ℝ) • innerSLReal d (x - e₀)).smulRight
        ((2 : ℝ) • innerSLReal d (x + e₀))‖ ≤ (2 * (1 + ‖x‖)) * (2 * (1 + ‖x‖)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hL1 hL2 (norm_nonneg _) (by positivity)
    have hC : ‖(‖x + e₀‖ ^ 2) • I2‖ ≤ (1 + ‖x‖) ^ 2 * 2 := by
      have hle := hsmul_le (‖x + e₀‖ ^ 2)
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hg2
      rw [abs_of_nonneg (sq_nonneg _)] at hle
      exact hle.trans (mul_le_mul hg2 hI2 (ContinuousLinearMap.opNorm_nonneg I2) (by positivity))
    have hD : ‖((2 : ℝ) • innerSLReal d (x + e₀)).smulRight
        ((2 : ℝ) • innerSLReal d (x - e₀))‖ ≤ (2 * (1 + ‖x‖)) * (2 * (1 + ‖x‖)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hL2 hL1 (norm_nonneg _) (by positivity)
    have h12 := norm_add_le ((‖x - e₀‖ ^ 2 + 1 / 4) • I2)
      (((2 : ℝ) • innerSLReal d (x - e₀)).smulRight ((2 : ℝ) • innerSLReal d (x + e₀)))
    have h34 := norm_add_le ((‖x + e₀‖ ^ 2) • I2)
      (((2 : ℝ) • innerSLReal d (x + e₀)).smulRight ((2 : ℝ) • innerSLReal d (x - e₀)))
    have h1234 := norm_add_le
      ((‖x - e₀‖ ^ 2 + 1 / 4) • I2 +
        ((2 : ℝ) • innerSLReal d (x - e₀)).smulRight ((2 : ℝ) • innerSLReal d (x + e₀)))
      ((‖x + e₀‖ ^ 2) • I2 +
        ((2 : ℝ) • innerSLReal d (x + e₀)).smulRight ((2 : ℝ) • innerSLReal d (x - e₀)))
    rw [(hasFDerivAt_fderiv_doubleWell d x).fderiv]
    linarith

/-- `doubleWell d` has unique global minimizer `-EuclideanSpace.single 0 1`. -/
theorem uniqueMinAssumptions_doubleWell (d : ℕ) [NeZero d] :
    UniqueMinAssumptions (doubleWell d) (-EuclideanSpace.single 0 1) where
  basic := basicAssumptions_doubleWell d
  isMin y := by
    rw [doubleWell_def, doubleWell_def, neg_add_cancel, norm_zero, zero_pow (by norm_num), mul_zero]
    positivity
  unique y hy := by
    rw [doubleWell_def, doubleWell_def, neg_add_cancel, norm_zero, zero_pow (by norm_num),
      mul_zero] at hy
    have hpos : 0 < ‖y - EuclideanSpace.single (0 : Fin d) 1‖ ^ 2 + 1 / 4 := by positivity
    have hzero : ‖y + EuclideanSpace.single (0 : Fin d) 1‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hy hpos) (sq_nonneg _)
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))

/-- `doubleWell d` satisfies `NondegenerateAssumptions` at `-EuclideanSpace.single 0 1`. -/
theorem nondegenerateAssumptions_doubleWell (d : ℕ) [NeZero d] :
    NondegenerateAssumptions (doubleWell d) (-EuclideanSpace.single 0 1) where
  uniqueMin := uniqueMinAssumptions_doubleWell d
  contDiffAt := by
    set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    have hfun : doubleWell d = fun x ↦ (‖x - e₀‖ ^ 2 + 1 / 4) * ‖x + e₀‖ ^ 2 :=
      funext (doubleWell_def d)
    rw [hfun]
    exact ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).mul ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const))).contDiffAt
  posDef_hessian := by
    set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := norm_single_zero_one d
    have hneg : ‖-e₀ - e₀‖ ^ 2 = 4 := by
      rw [show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), he₀, mul_one]
      norm_num
    have hmat : hessianMatrix (doubleWell d) (-e₀) =
        Matrix.diagonal (fun _ : Fin d ↦ (17 / 2 : ℝ)) := by
      ext i j
      rw [hessianMatrix_apply, (hasFDerivAt_fderiv_doubleWell d (-e₀)).fderiv]
      simp only [e₀, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_add_cancel,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, map_zero,
        smul_zero, zero_apply, add_zero, smul_eq_mul, Matrix.diagonal_apply]
      change (‖-e₀ - e₀‖ ^ 2 + 1 / 4) *
          (2 * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ) = _
      rw [hneg, EuclideanSpace.inner_single_left, PiLp.single_apply]
      split_ifs
      · simp
        norm_num
      · simp
    rw [hmat]
    exact Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- `doubleWell d` is not convex on `Set.univ`. -/
theorem not_convexOn_doubleWell (d : ℕ) [NeZero d] : ¬ ConvexOn ℝ Set.univ (doubleWell d) := by
  intro hc
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_one d
  have hmid := hc.2 (Set.mem_univ (-e₀)) (Set.mem_univ e₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • (-e₀) + (1 / 2 : ℝ) • e₀ = 0 := by module
  have hW0 : doubleWell d 0 = 5 / 4 := by
    rw [doubleWell_def, zero_sub, norm_neg, zero_add, he₀]; norm_num
  have hWm : doubleWell d (-e₀) = 0 := by
    rw [doubleWell_def, neg_add_cancel, norm_zero, zero_pow (by norm_num), mul_zero]
  have hWp : doubleWell d e₀ = 1 := by
    rw [doubleWell_def, sub_self, norm_zero, zero_pow (by norm_num),
      show e₀ + e₀ = (2 : ℝ) • e₀ by module, norm_smul, Real.norm_ofNat, he₀, mul_one]
    norm_num
  rw [hpt, hW0, hWm, hWp] at hmid
  norm_num at hmid

/-- `doubleWell d` admits a strict nonglobal local minimizer at `((2 + √2) / 4) • e₀`. -/
theorem exists_strictLocalMin_nonglobal_doubleWell (d : ℕ) [NeZero d] :
    ∃ z₀ : EuclideanSpace ℝ (Fin d),
      z₀ ≠ -EuclideanSpace.single 0 1 ∧
        ∃ δ > 0, ∀ y ∈ Metric.ball z₀ δ, y ≠ z₀ → doubleWell d z₀ < doubleWell d y := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_one d
  set s₀ : ℝ := (2 + √2) / 4
  set z₀ : EuclideanSpace ℝ (Fin d) := s₀ • e₀
  refine ⟨z₀, ?_, 1 / 4, by norm_num, fun y hy hne ↦ ?_⟩
  · intro heq
    have hcoord := congrFun (congrArg WithLp.ofLp heq) 0
    simp only [z₀, e₀, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, PiLp.single_apply,
      ite_true, mul_one] at hcoord
    have hsqrt_pos : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    dsimp only [s₀] at hcoord
    linarith
  · set s : ℝ := y.ofLp 0
    set w : EuclideanSpace ℝ (Fin d) := y - s • e₀
    set σ : ℝ := s - s₀
    have hw_orth : ⟪e₀, w⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [w, s, e₀]
    have hpyth : ∀ c : ℝ, ‖y - c • e₀‖ ^ 2 = (s - c) ^ 2 + ‖w‖ ^ 2 := fun c ↦ by
      have hdecomp : y - c • e₀ = (s - c) • e₀ + w := by simp only [w]; module
      rw [hdecomp, norm_add_sq_real, inner_smul_left, hw_orth, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
    have hdist_sq : ‖y - z₀‖ ^ 2 = σ ^ 2 + ‖w‖ ^ 2 := by simpa [z₀, σ] using hpyth s₀
    have hdist_pos : 0 < σ ^ 2 + ‖w‖ ^ 2 := by
      rw [← hdist_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hσ_abs : |σ| < 1 / 4 := by
      have hcoord_le : |σ| ≤ ‖y - z₀‖ := by
        have hyz : (y - z₀).ofLp 0 = σ := by simp [σ, s, z₀, e₀]
        rw [← hyz]; exact PiLp.norm_apply_le (y - z₀) 0
      exact hcoord_le.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hWy : ((s - 1) ^ 2 + 1 / 4) * (s + 1) ^ 2 + 1 / 4 * ‖w‖ ^ 2 ≤ doubleWell d y := by
      rw [doubleWell_def]
      have hm := hpyth 1
      have hp := hpyth (-1)
      simp only [one_smul, neg_smul, sub_neg_eq_add] at hm hp
      rw [hm, hp]
      nlinarith [sq_nonneg ‖w‖, sq_nonneg (s + 1), sq_nonneg (s - 1)]
    have hWz : doubleWell d z₀ = ((s₀ - 1) ^ 2 + 1 / 4) * (s₀ + 1) ^ 2 := by
      rw [doubleWell_def]
      have h1 : ‖z₀ - e₀‖ ^ 2 = (s₀ - 1) ^ 2 := by
        rw [show z₀ - e₀ = (s₀ - 1) • e₀ by simp [z₀]; module, norm_smul, Real.norm_eq_abs, he₀,
          mul_one, sq_abs]
      have h2 : ‖z₀ + e₀‖ ^ 2 = (s₀ + 1) ^ 2 := by
        rw [show z₀ + e₀ = (s₀ + 1) • e₀ by simp [z₀]; module, norm_smul, Real.norm_eq_abs, he₀,
          mul_one, sq_abs]
      rw [h1, h2]
    set t₀ : ℝ := s₀ - 1
    have ht₀_eq : t₀ = (√2 - 2) / 4 := by simp only [t₀, s₀]; ring
    have ht₀_poly : 8 * t₀ ^ 2 + 8 * t₀ + 1 = 0 := by
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [ht₀_eq]; linear_combination (1 / 2 : ℝ) * hsq
    have hslice_eq :
        ((s - 1) ^ 2 + 1 / 4) * (s + 1) ^ 2 - ((s₀ - 1) ^ 2 + 1 / 4) * (s₀ + 1) ^ 2 =
          σ ^ 2 * (6 * t₀ ^ 2 + 12 * t₀ + 17 / 4 + (4 * t₀ + 4) * σ + σ ^ 2) := by
      have hs1 : s - 1 = t₀ + σ := by simp [t₀, σ]
      have hs2 : s + 1 = t₀ + 2 + σ := by simp [t₀, σ]; ring
      have hs₀1 : s₀ - 1 = t₀ := rfl
      have hs₀2 : s₀ + 1 = t₀ + 2 := by simp [t₀]; ring
      rw [hs1, hs2, hs₀1, hs₀2]
      linear_combination ((t₀ + 2) * σ / 2) * ht₀_poly
    have hsqrt_gt1 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt2 : √2 < 2 := by simp
    have hquad_pos : 1 < 6 * t₀ ^ 2 + 12 * t₀ + 17 / 4 + (4 * t₀ + 4) * σ + σ ^ 2 := by
      have hlead : 2 < 6 * t₀ ^ 2 + 12 * t₀ + 17 / 4 := by
        have hlin : 6 * t₀ ^ 2 + 12 * t₀ + 17 / 4 = (3 * √2 + 1) / 2 := by
          linear_combination (3 / 4 : ℝ) * ht₀_poly + (6 : ℝ) * ht₀_eq
        linarith
      have hlin_coef : |4 * t₀ + 4| < 4 := by
        have h4 : 4 * t₀ + 4 = 2 + √2 := by simp only [t₀, s₀]; ring
        rw [h4, abs_of_pos (by linarith)]; linarith
      have hprod : |(4 * t₀ + 4) * σ| < 1 := by
        rw [abs_mul]
        calc |4 * t₀ + 4| * |σ| < 4 * (1 / 4) :=
              mul_lt_mul' hlin_coef.le hσ_abs (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      linarith [(abs_lt.1 hprod).1, sq_nonneg σ]
    have hdiff : σ ^ 2 + 1 / 4 * ‖w‖ ^ 2 ≤ doubleWell d y - doubleWell d z₀ := by
      have hslice_lb : σ ^ 2 ≤
          ((s - 1) ^ 2 + 1 / 4) * (s + 1) ^ 2 - ((s₀ - 1) ^ 2 + 1 / 4) * (s₀ + 1) ^ 2 := by
        rw [hslice_eq]; exact le_mul_of_one_le_right (sq_nonneg σ) hquad_pos.le
      linarith
    have hstrict : 0 < σ ^ 2 + 1 / 4 * ‖w‖ ^ 2 := by
      rcases eq_or_ne σ 0 with hσ0 | hσ0
      · rw [hσ0, zero_pow (by norm_num), zero_add] at hdist_pos ⊢; positivity
      · have : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0; linarith [sq_nonneg ‖w‖]
    linarith

/-- **Counterexample to the unscaled prefactor in `Proposition \ref{penalized_gibbs}`,
`\eqref{penalized_eta}` (`LLTT_optimal_optimizer.tex`, lines 435–440).**
On the one-dimensional quadratic objective `quadObj 1` (which satisfies `BasicAssumptions`,
`UniqueMinAssumptions`, and `NondegenerateAssumptions`) at `T = 1, β = 1, λ = 1, t = 0, x = 0`,
`normConstPaper` differs from the true normalizing constant `normConst` by the Gaussian prefactor
`(4π)^{-1/2} ≠ 1`, so `η_{1,0,0}(0) ≠ exp(-α_1 E_{1,0,0}(0)) / normConstPaper`. -/
theorem penalized_eta_normConstPaper_counterexample :
    condTermDensity (quadObj 1) 1 1 1 0 0 0 ≠
      Real.exp (-invTemp 1 1 1 * penalizedEnergy (quadObj 1) 1 1 0 0 0) /
        normConstPaper (quadObj 1) 1 1 1 0 0 := by
  have hf := basicAssumptions_quadObj 1
  rw [condTermDensity_eq_exp_div_normConst hf zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0 0,
    normConstPaper_def]
  have hexp_ne : Real.exp (-invTemp 1 1 1 * penalizedEnergy (quadObj 1) 1 1 0 0 0) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hZ_ne : normConst (quadObj 1) 1 1 1 0 0 ≠ 0 :=
    (normConst_pos hf zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0).ne'
  have hpow_ne : (4 * Real.pi * 1 * (1 - 0)) ^ (-((1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
  intro hEq
  rw [div_eq_div_iff hZ_ne (mul_ne_zero hpow_ne hZ_ne)] at hEq
  have hfac : (4 * Real.pi * 1 * (1 - 0)) ^ (-((1 : ℕ) : ℝ) / 2) = 1 := by
    have hmul : (4 * Real.pi * 1 * (1 - 0)) ^ (-((1 : ℕ) : ℝ) / 2) *
        (Real.exp (-invTemp 1 1 1 * penalizedEnergy (quadObj 1) 1 1 0 0 0) *
          normConst (quadObj 1) 1 1 1 0 0) =
        1 * (Real.exp (-invTemp 1 1 1 * penalizedEnergy (quadObj 1) 1 1 0 0 0) *
          normConst (quadObj 1) 1 1 1 0 0) := by
      linarith [hEq]
    exact mul_right_cancel₀ (mul_ne_zero hexp_ne hZ_ne) hmul
  have hlt : (4 * Real.pi * 1 * (1 - 0)) ^ (-((1 : ℕ) : ℝ) / 2) < 1 := by
    simpa using Real.rpow_lt_rpow_of_neg zero_lt_one
      (by linarith [Real.two_le_pi] : (1 : ℝ) < 4 * Real.pi * 1 * (1 - 0))
      (by norm_num : (-((1 : ℕ) : ℝ) / 2) < 0)
  linarith

end Papers.arxiv_2605_24485

end
