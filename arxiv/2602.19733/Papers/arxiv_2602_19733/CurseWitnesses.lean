module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2602_19733.ConvergenceBounds
public import Papers.arxiv_2602_19733.OptimalTruncation
public import Papers.arxiv_2602_19733.GradientAndBilevel
public import Papers.arxiv_2602_19733.HeavyBallSpectral
public import Papers.arxiv_2602_19733.BilevelWarmStart
public import Papers.arxiv_2602_19733.LeastSquaresUnrolling

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Curse-of-Unrolling and Bilevel Unrolling Witnesses

Provides concrete two-dimensional strongly convex smooth witnesses on `EuclideanSpace ℝ (Fin 2)`
for `arXiv:2602.19733v1` (*Understanding the Curse of Unrolling*) under standard Lean axioms,
verifying Heavy-ball spectral-radius contraction alongside norm non-contraction, forward-mode and
reverse-mode curses of unrolling with interior transient peaks and strict truncation gain,
budget-reallocated truncation upper bounds, and warm-started bilevel unrolling.

## Source correspondence

- `fig:curse:intro`, `fig:curse:def`, `sec:curse`, `lem:optimal:T:strictly:convex:problem`,
  `alg:bilevel` (`main.tex:85, 301-310, 403-405, 524-551`): `curseWitnessObj`,
  `curseWitnessObj_def`, `curseWitnessMap`, `curseWitnessMap_def`, `curseWitnessInit`,
  `curseWitnessInit_def`, `curseWitnessInitDeriv`, `curseWitnessInitDeriv_def`,
  `isC1Contraction_curseWitnessMap`, `isLipschitzDeriv_curseWitnessMap`,
  `heavyBall_spectralBound_curseWitnessObj`, `curse_of_unrolling_fin2_witness`,
  `curse_fin2_extremal_and_truncation_witness`, `bilevel_warmStart_fin2_witness`.

## Formalization notes

None in this module.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix PiLp

namespace Papers.arxiv_2602_19733

section CurseOfUnrollingFin2Witness

/-- Concrete strongly convex smooth objective
`(x 0)^2 + 2 * (x 1 - 1)^2 + (1 / 2) * sin u * sin (x 0)` on `EuclideanSpace ℝ (Fin 2) × ℝ`
exhibiting both forward-mode and reverse-mode curses of unrolling. -/
noncomputable def curseWitnessObj (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : ℝ :=
  (x 0) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * Real.sin u * Real.sin (x 0)
/-- Definitional unfolding of `curseWitnessObj`. -/
theorem curseWitnessObj_def (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    curseWitnessObj x u =
      (x 0) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * Real.sin u * Real.sin (x 0) := by rfl

/-- Gradient-descent fixed-point update map for `curseWitnessObj` with step size `α = 1 / 4`. -/
noncomputable def curseWitnessMap : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  gdUpdateMap curseWitnessObj (1 / 4)
/-- Definitional unfolding of `curseWitnessMap`. -/
theorem curseWitnessMap_def : curseWitnessMap = gdUpdateMap curseWitnessObj (1 / 4) := by rfl

/-- Constant cold-start initialization `u ↦ !₂[π, 1]` for `curseWitnessMap`. -/
noncomputable def curseWitnessInit (_ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi, 1]
/-- Definitional unfolding of `curseWitnessInit`. -/
theorem curseWitnessInit_def (u : ℝ) : curseWitnessInit u = !₂[Real.pi, 1] := by rfl

/-- Zero initial derivative `u ↦ 0` associated with the constant cold start `curseWitnessInit`. -/
noncomputable def curseWitnessInitDeriv (_ : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
/-- Definitional unfolding of `curseWitnessInitDeriv`. -/
theorem curseWitnessInitDeriv_def (u : ℝ) : curseWitnessInitDeriv u = 0 := by rfl

private lemma toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E) : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by ext d; simp

private lemma norm_clm_real_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ →L[ℝ] E) : ‖T‖ = ‖T 1‖ := by
  refine le_antisymm (T.opNorm_le_bound (norm_nonneg (T 1)) fun t ↦ ?_)
    (by simpa using T.le_opNorm (1 : ℝ))
  rw [show T t = t • T 1 by simpa using T.map_smul t 1, norm_smul, mul_comm]

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma abs_fin2_zero_le (x : EuclideanSpace ℝ (Fin 2)) : |x 0| ≤ ‖x‖ := by
  have h := sq_le_sq.mp (by rw [fin2_norm_sq]; linarith [sq_nonneg (x 1)] : (x 0) ^ 2 ≤ ‖x‖ ^ 2)
  rwa [abs_of_nonneg (norm_nonneg x)] at h
private lemma fin2_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_fin2_fst (c : ℝ) : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp (by rw [fin2_norm_sq]; simp [sq_abs])
private lemma fin2_sub_fst (a b c : ℝ) :
    (!₂[a, c] : EuclideanSpace ℝ (Fin 2)) - !₂[b, c] = !₂[a - b, 0] := by
  ext i; fin_cases i <;> simp

private lemma contDiff_curseWitnessObj : ContDiff ℝ 2 (Function.uncurry curseWitnessObj) := by
  let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  rw [show Function.uncurry curseWitnessObj = fun q ↦
      (p0 q) ^ 2 + 2 * (p1 q - 1) ^ 2 + (1 / 2 : ℝ) * Real.sin q.2 * Real.sin (p0 q) from
    by ext ⟨x, u⟩; simp [curseWitnessObj_def, p0, p1]]
  exact ((p0.contDiff.pow 2).add (contDiff_const.mul ((p1.contDiff.sub contDiff_const).pow 2))).add
    ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).mul
      (Real.contDiff_sin.comp p0.contDiff))

private lemma hasGradientAt_curseWitnessObj (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    HasGradientAt (fun y ↦ curseWitnessObj y u)
      !₂[2 * x 0 + (1 / 2 : ℝ) * Real.sin u * Real.cos (x 0), 4 * (x 1 - 1)] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 := ((hasDerivAt_pow 2 (x 0)).add ((Real.hasDerivAt_sin (x 0)).const_mul
    ((1 / 2 : ℝ) * Real.sin u))).hasFDerivAt.comp x π0.hasFDerivAt
  have hd1 := ((((hasDerivAt_id' (x 1)).sub_const 1).pow 2).const_mul
    (2 : ℝ)).hasFDerivAt.comp x π1.hasFDerivAt
  exact ((hd0.add hd1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [curseWitnessObj_def, π0, π1]; ring)).congr_fderiv
    (by ext v; simp [π0, π1, fin2_inner_eq]; ring)

private lemma partialGradX_curseWitnessObj (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    partialGradX curseWitnessObj x u =
      !₂[2 * x 0 + (1 / 2 : ℝ) * Real.sin u * Real.cos (x 0), 4 * (x 1 - 1)] := by
  rw [partialGradX_def]; exact (hasGradientAt_curseWitnessObj x u).gradient

private lemma strongConvexOn_curseWitnessObj (u : ℝ) :
    StrongConvexOn Set.univ (3 / 2) (fun x ↦ curseWitnessObj x u) := by
  rw [strongConvexOn_iff_convex]
  let φ0 : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * Real.sin u * Real.sin t
  have hd0_1 : ∀ t, HasDerivAt φ0 ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * Real.sin u * Real.cos t) t :=
    fun t ↦ (((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).add
      ((Real.hasDerivAt_sin t).const_mul ((1 / 2 : ℝ) * Real.sin u))).congr_deriv (by ring)
  have hd0_2 : ∀ t, HasDerivAt (deriv φ0)
      ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.sin u * Real.sin t) t := fun t ↦ by
    rw [funext fun r ↦ (hd0_1 r).deriv]
    exact (((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).add
      ((Real.hasDerivAt_cos t).const_mul ((1 / 2 : ℝ) * Real.sin u))).congr_deriv (by ring)
  have hconv0 : ConvexOn ℝ Set.univ φ0 := convexOn_of_deriv2_nonneg' convex_univ
    (fun t _ ↦ (hd0_1 t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hd0_2 t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
      change 0 ≤ deriv (deriv φ0) t; rw [(hd0_2 t).deriv]
      have hp : |Real.sin u * Real.sin t| ≤ 1 := by
        rw [abs_mul]; simpa using mul_le_mul (Real.abs_sin_le_one u) (Real.abs_sin_le_one t)
          (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp hp).2]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h0 := hconv0.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab
  simp only [curseWitnessObj_def, fin2_norm_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, φ0]
    at h0 ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

private lemma hasLipschitzGrad_curseWitnessObj (u : ℝ) :
    TauCeti.HasLipschitzGrad 4 (fun x ↦ curseWitnessObj x u)
      (fun x ↦ partialGradX curseWitnessObj x u) := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [partialGradX_curseWitnessObj, ← toDual_eq_innerSL]
    exact (hasGradientAt_curseWitnessObj x u).hasFDerivAt
  · rw [partialGradX_curseWitnessObj, partialGradX_curseWitnessObj]
    let d0 := (2 * x 0 + 1 / 2 * Real.sin u * Real.cos (x 0)) -
      (2 * y 0 + 1 / 2 * Real.sin u * Real.cos (y 0))
    have hc0 : |d0| ≤ 4 * |x 0 - y 0| := by
      have h1 := abs_add_le (2 * (x 0 - y 0))
        ((1 / 2 * Real.sin u) * (Real.cos (x 0) - Real.cos (y 0)))
      have h2 : |(1 / 2 * Real.sin u) * (Real.cos (x 0) - Real.cos (y 0))| ≤
          1 / 2 * |x 0 - y 0| := by
        rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) (by norm_num))
          (Real.abs_cos_sub_cos_le (x 0) (y 0)) (abs_nonneg _) (by norm_num)
      rw [show d0 = 2 * (x 0 - y 0) + (1 / 2 * Real.sin u) * (Real.cos (x 0) - Real.cos (y 0)) by
        dsimp [d0]; ring]; rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
      linarith [abs_nonneg (x 0 - y 0)]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [fin2_norm_sq, mul_pow, fin2_norm_sq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc0_sq : d0 ^ 2 ≤ 16 * (x 0 - y 0) ^ 2 := by
      nlinarith [abs_le.mp hc0, abs_nonneg (x 0 - y 0), sq_abs (x 0 - y 0)]
    dsimp only [d0] at hc0_sq
    linarith [hc0_sq, show (4 * (x 1 - 1) - 4 * (y 1 - 1)) ^ 2 = 16 * (x 1 - y 1) ^ 2 by ring]

/-- Global `C^1`-contraction of `curseWitnessMap` with uniform contraction modulus `5 / 8`. -/
theorem isC1Contraction_curseWitnessMap : IsC1Contraction curseWitnessMap (fun _ ↦ 5 / 8) := by
  rw [curseWitnessMap_def, show (fun _ : ℝ ↦ (5 / 8 : ℝ)) = fun _ : ℝ ↦ 1 - (3 / 2) * (1 / 4) by
    ext; norm_num]
  exact isC1Contraction_gdUpdateMap (m := fun _ ↦ 3 / 2) (L := fun _ ↦ 4) contDiff_curseWitnessObj
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) strongConvexOn_curseWitnessObj
    hasLipschitzGrad_curseWitnessObj (by norm_num) (fun _ ↦ by norm_num)

private noncomputable def fin2DiagCLM (c0 c1 : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight !₂[c0, 0] +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight !₂[0, c1]
private lemma fin2DiagCLM_apply (c0 c1 : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    fin2DiagCLM c0 c1 v = !₂[c0 * v 0, c1 * v 1] := by
  ext i; fin_cases i <;> simp [fin2DiagCLM, mul_comm]

private lemma partialFDerivX_partialGradX_curseWitnessObj
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    partialFDerivX (partialGradX curseWitnessObj) x u =
      fin2DiagCLM (2 - (1 / 2 : ℝ) * Real.sin u * Real.sin (x 0)) 4 := by
  rw [partialFDerivX_def]
  let π0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hd0 := (((hasDerivAt_id' (x 0)).const_mul (2 : ℝ)).add
    ((Real.hasDerivAt_cos (x 0)).const_mul ((1 / 2 : ℝ) * Real.sin u))).hasFDerivAt.comp x
    π0.hasFDerivAt
  have hd1 := (((hasDerivAt_id' (x 1)).sub_const 1).const_mul (4 : ℝ)).hasFDerivAt.comp x
    π1.hasFDerivAt
  rw [(((hd0.smul_const e0).add (hd1.smul_const e1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [partialGradX_curseWitnessObj]; ext i; fin_cases i <;> simp [π0, π1, e0, e1])
    ).fderiv]
  apply ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  rw [fin2DiagCLM_apply]; fin_cases i <;> simp [π0, π1, e0, e1] <;> ring

private lemma partialFDerivU_partialGradX_curseWitnessObj
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    partialFDerivU (partialGradX curseWitnessObj) x u =
      (ContinuousLinearMap.id ℝ ℝ).smulRight !₂[(1 / 2 : ℝ) * Real.cos u * Real.cos (x 0), 0] := by
  rw [partialFDerivU_def]
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hd := (((hasDerivAt_const u (2 * x 0)).add ((Real.hasDerivAt_sin u).const_mul
    ((1 / 2 : ℝ) * Real.cos (x 0)))).congr_deriv
      (by ring : 0 + (1 / 2 : ℝ) * Real.cos (x 0) * Real.cos u =
        (1 / 2 : ℝ) * Real.cos u * Real.cos (x 0))).hasFDerivAt
  rw [(((hd.smul_const e0).add (hasFDerivAt_const ((4 * (x 1 - 1)) • e1) u)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u' ↦ by
      dsimp only; rw [partialGradX_curseWitnessObj]; ext i; fin_cases i <;> simp [e0, e1]; ring)
    ).fderiv]
  apply ContinuousLinearMap.ext fun du ↦ PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [e0]

private lemma isLipschitzDeriv_partialGradX_curseWitnessObj :
    IsLipschitzDeriv (partialGradX curseWitnessObj)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) := by
  rw [isLipschitzDeriv_iff]; intro u
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by norm_num) (norm_nonneg (x - y))) fun v ↦ ?_
    rw [sub_apply, partialFDerivX_partialGradX_curseWitnessObj,
      partialFDerivX_partialGradX_curseWitnessObj, fin2DiagCLM_apply, fin2DiagCLM_apply,
      fin2_sub_fst, show (2 - (1 / 2 : ℝ) * Real.sin u * Real.sin (x 0)) * v 0 -
          (2 - (1 / 2 : ℝ) * Real.sin u * Real.sin (y 0)) * v 0 =
        -((1 / 2 : ℝ) * Real.sin u * (Real.sin (x 0) - Real.sin (y 0)) * v 0) by ring,
      norm_fin2_fst, abs_neg, abs_mul, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have h1 := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ((Real.abs_sin_sub_sin_le (x 0) (y 0)).trans (abs_fin2_zero_le (x - y)))
      (abs_nonneg _) (by norm_num)
    simpa only [mul_one] using mul_le_mul h1 (abs_fin2_zero_le v) (abs_nonneg _)
      (mul_nonneg (by norm_num) (norm_nonneg _))
  · rw [norm_clm_real_eq, sub_apply,
      partialFDerivU_partialGradX_curseWitnessObj, partialFDerivU_partialGradX_curseWitnessObj]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    rw [fin2_sub_fst, show (1 / 2 : ℝ) * Real.cos u * Real.cos (x 0) -
          (1 / 2 : ℝ) * Real.cos u * Real.cos (y 0) =
        (1 / 2 : ℝ) * Real.cos u * (Real.cos (x 0) - Real.cos (y 0)) by ring,
      norm_fin2_fst, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ((Real.abs_cos_sub_cos_le (x 0) (y 0)).trans (abs_fin2_zero_le (x - y)))
      (abs_nonneg _) (by norm_num)
  · rw [norm_clm_real_eq, partialFDerivU_partialGradX_curseWitnessObj]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    rw [norm_fin2_fst, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) (by norm_num))
      (Real.abs_cos_le_one (x 0)) (abs_nonneg _) (by norm_num)

/-- Global Lipschitz derivative bounds `Mx = Mu = κ = 1 / 8` for `curseWitnessMap`. -/
theorem isLipschitzDeriv_curseWitnessMap :
    IsLipschitzDeriv curseWitnessMap (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) := by
  rw [curseWitnessMap_def, show (fun _ : ℝ ↦ (1 / 8 : ℝ)) = fun _ : ℝ ↦ |(1 / 4 : ℝ)| * (1 / 2) by
    ext; norm_num]
  exact isLipschitzDeriv_gdUpdateMap contDiff_curseWitnessObj
    isLipschitzDeriv_partialGradX_curseWitnessObj (1 / 4)

private lemma curseWitnessMap_at_zero (x : EuclideanSpace ℝ (Fin 2)) :
    curseWitnessMap x 0 = !₂[(1 / 2 : ℝ) * x 0, 1] := by
  rw [curseWitnessMap_def, gdUpdateMap_apply, partialGradX_curseWitnessObj, Real.sin_zero]
  ext i; fin_cases i <;> simp; ring
private lemma partialFDerivX_curseWitnessMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    partialFDerivX curseWitnessMap x 0 = fin2DiagCLM (1 / 2) 0 := by
  have hgx : HasFDerivAt (fun y ↦ partialGradX curseWitnessObj y 0)
      (partialFDerivX (partialGradX curseWitnessObj) x 0) x := by
    rw [partialFDerivX_def]
    exact (((contDiff_partialGradX contDiff_curseWitnessObj).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  rw [partialFDerivX_def, curseWitnessMap_def, (((hasFDerivAt_id x).sub
    (hgx.const_smul (1 / 4 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [gdUpdateMap_apply])).fderiv,
    partialFDerivX_partialGradX_curseWitnessObj, Real.sin_zero]
  apply ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  rw [fin2DiagCLM_apply]; fin_cases i <;> simp [fin2DiagCLM_apply]; ring
private lemma partialFDerivU_curseWitnessMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    partialFDerivU curseWitnessMap x 0 =
      (ContinuousLinearMap.id ℝ ℝ).smulRight !₂[-(1 / 8 : ℝ) * Real.cos (x 0), 0] := by
  have hgu : HasFDerivAt (fun u ↦ partialGradX curseWitnessObj x u)
      (partialFDerivU (partialGradX curseWitnessObj) x 0) 0 := by
    rw [partialFDerivU_def]
    exact (((contDiff_partialGradX contDiff_curseWitnessObj).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  rw [partialFDerivU_def, curseWitnessMap_def, (((hasFDerivAt_const x 0).sub
    (hgu.const_smul (1 / 4 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [gdUpdateMap_apply])).fderiv,
    partialFDerivU_partialGradX_curseWitnessObj, Real.cos_zero]
  apply ContinuousLinearMap.ext fun du ↦ PiLp.ext fun i ↦ ?_; fin_cases i <;> simp; ring

/-- Non-vacuous Heavy-ball Gelfand spectral-radius bound `< 1` alongside global norm
non-contraction for `curseWitnessObj` at `(α, β) = (1 / 4, 1 / 2)` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem heavyBall_spectralBound_curseWitnessObj :
    (∀ (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      gelfandRadius (partialFDerivX (hbUpdateMap curseWitnessObj (1 / 4) (1 / 2)) z u) ≤
        Optimization.heavyBallRate (1 / 4) (1 / 2) (3 / 2) 4 ∧
      gelfandRadius (partialFDerivX (hbUpdateMap curseWitnessObj (1 / 4) (1 / 2)) z u) < 1) ∧
    (∀ (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (u : ℝ),
      gelfandRadius (partialFDerivX (hbUpdateMapL2 curseWitnessObj (1 / 4) (1 / 2)) z u) ≤
        Optimization.heavyBallRate (1 / 4) (1 / 2) (3 / 2) 4 ∧
      gelfandRadius (partialFDerivX (hbUpdateMapL2 curseWitnessObj (1 / 4) (1 / 2)) z u) < 1) ∧
    ¬ IsC1ContractionMap (hbUpdateMap curseWitnessObj (1 / 4) (1 / 2)) ∧
      ¬ IsC1ContractionMap (hbUpdateMapL2 curseWitnessObj (1 / 4) (1 / 2)) :=
  heavyBall_spectralBound_lt_one contDiff_curseWitnessObj (fun _ ↦ by norm_num)
    strongConvexOn_curseWitnessObj hasLipschitzGrad_curseWitnessObj ⟨by norm_num, by norm_num⟩
    (by norm_num) (fun _ ↦ by norm_num)

private lemma curseWitness_zero_errors :
    let hA := isC1Contraction_curseWitnessMap
    itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 0 0 = Real.pi ∧
      itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 1 0 = Real.pi / 2 ∧
      itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 2 0 = Real.pi / 4 ∧
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 0 0 =
        1 / 4 ∧
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 1 0 =
        3 / 8 ∧
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 2 0 =
        5 / 16 ∧
      revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 3 0 = 1 / 4 ∧
      revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 2 0 =
        1 / 4 - Real.sqrt 2 / 16 ∧
      revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 0 0 =
        9 / 32 - Real.sqrt 2 / 16 := by
  intro hA
  have hfp : fixedPointMap curseWitnessMap (fun _ ↦ 5 / 8) hA 0 = !₂[0, 1] :=
    (eq_fixedPointMap_of_eq hA
      (by rw [curseWitnessMap_at_zero]; ext i; fin_cases i <;> simp)).symm
  have hit0 : fpiIter curseWitnessMap curseWitnessInit 0 0 = !₂[Real.pi, 1] := by
    rw [fpiIter_zero, curseWitnessInit_def]
  have hit1 : fpiIter curseWitnessMap curseWitnessInit 1 0 = !₂[Real.pi / 2, 1] := by
    rw [fpiIter_succ, hit0, curseWitnessMap_at_zero]; ext i; fin_cases i <;> simp; ring
  have hit2 : fpiIter curseWitnessMap curseWitnessInit 2 0 = !₂[Real.pi / 4, 1] := by
    rw [fpiIter_succ, hit1, curseWitnessMap_at_zero]; ext i; fin_cases i <;> simp; ring
  have hitr (k : ℕ) {c : ℝ} (hc : 0 < c)
      (hk : fpiIter curseWitnessMap curseWitnessInit k 0 = !₂[c, 1]) :
      itrErr curseWitnessMap curseWitnessInit _ hA k 0 = c := by
    rw [itrErr_def, hk, hfp, fin2_sub_fst, sub_zero, norm_fin2_fst, abs_of_pos hc]
  have hfderiv1 : fderiv ℝ (fixedPointMap curseWitnessMap _ hA) 0 1 = !₂[-(1 / 4 : ℝ), 0] := by
    set w := fderiv ℝ (fixedPointMap curseWitnessMap _ hA) 0 1
    have hfix := DFunLike.congr_fun (fderiv_fixedPointMap_fixed_eq hA 0) 1
    rw [add_apply, ContinuousLinearMap.comp_apply, fixedPointJacobianX_def,
      fixedPointJacobianU_def, hfp, partialFDerivX_curseWitnessMap_zero,
      partialFDerivU_curseWitnessMap_zero, fin2DiagCLM_apply] at hfix
    have h0 : w 0 = (1 / 2 : ℝ) * w 0 + -(1 / 8 : ℝ) * 1 := by
      simpa [w, Real.cos_zero] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfix
    have h1 : w 1 = 0 * w 1 + 0 := by
      simpa [w] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfix
    ext i; fin_cases i <;> simp <;> linarith
  have herr {T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hT : T 1 = !₂[c, 0]) :
      ‖T - fderiv ℝ (fixedPointMap curseWitnessMap _ hA) 0‖ = |c + 1 / 4| := by
    rw [norm_clm_real_eq, sub_apply, hT, hfderiv1, fin2_sub_fst, norm_fin2_fst, sub_neg_eq_add]
  have hz : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by ext i; fin_cases i <;> simp
  have hfwd0 :
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv _ hA 0 0 = 1 / 4 := by
    rw [fwdErr_def, herr (by rw [fwdJac_zero, curseWitnessInitDeriv_def, zero_apply, hz])]
    norm_num
  have hC0_1 : iterJacobianU curseWitnessMap curseWitnessInit 0 0 1 = !₂[(1 / 8 : ℝ), 0] := by
    rw [iterJacobianU_def, hit0, partialFDerivU_curseWitnessMap_zero]
    ext i; fin_cases i <;> simp
  have hC1_1 : iterJacobianU curseWitnessMap curseWitnessInit 1 0 1 = 0 := by
    rw [iterJacobianU_def, hit1, partialFDerivU_curseWitnessMap_zero]
    ext i; fin_cases i <;> simp
  have hC2_1 :
      iterJacobianU curseWitnessMap curseWitnessInit 2 0 1 = !₂[-Real.sqrt 2 / 16, 0] := by
    rw [iterJacobianU_def, hit2, partialFDerivU_curseWitnessMap_zero]
    ext i; fin_cases i <;> [ (simp [Real.cos_pi_div_four]; ring); simp ]
  have hfwdJ1 : fwdJac curseWitnessMap curseWitnessInit curseWitnessInitDeriv 1 0 1 =
      !₂[(1 / 8 : ℝ), 0] := by
    rw [fwdJac_succ, fwdJac_zero, curseWitnessInitDeriv_def,
      ContinuousLinearMap.comp_zero, zero_add, hC0_1]
  have hfwd1 :
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv _ hA 1 0 = 3 / 8 := by
    rw [fwdErr_def, herr hfwdJ1]; norm_num
  have hfwdJ2 : fwdJac curseWitnessMap curseWitnessInit curseWitnessInitDeriv 2 0 1 =
      !₂[(1 / 16 : ℝ), 0] := by
    rw [fwdJac_succ, add_apply, ContinuousLinearMap.comp_apply, hfwdJ1, hC1_1, add_zero,
      iterJacobianX_def, partialFDerivX_curseWitnessMap_zero, fin2DiagCLM_apply]
    ext i; fin_cases i <;> simp; ring
  have hfwd2 :
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv _ hA 2 0 = 5 / 16 := by
    rw [fwdErr_def, herr hfwdJ2]; norm_num
  have hrev33 : revErr curseWitnessMap curseWitnessInit _ hA 3 3 0 = 1 / 4 := by
    rw [revErr_def, herr (by rw [revJacPrm_self, zero_apply, hz])]; norm_num
  have hrevP2 : revJacPrm curseWitnessMap curseWitnessInit 3 2 0 1 = !₂[-Real.sqrt 2 / 16, 0] := by
    rw [revJacPrm_step (by omega) 0, revJacPrm_self, revJacVar_self, zero_add,
      ContinuousLinearMap.id_comp, hC2_1]
  have hsqrt2_lt : Real.sqrt 2 < 4 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
      Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 4 ^ 2 by norm_num)
  have hrev32 : revErr curseWitnessMap curseWitnessInit _ hA 3 2 0 = 1 / 4 - Real.sqrt 2 / 16 := by
    rw [revErr_def, herr hrevP2, abs_of_pos (by linarith)]; ring
  have hrevV1 : revJacVar curseWitnessMap curseWitnessInit 3 1 0 = fin2DiagCLM (1 / 4) 0 := by
    rw [revJacVar_step (by omega) 0, revJacVar_step (by omega) 0, revJacVar_self,
      ContinuousLinearMap.id_comp, iterJacobianX_def, iterJacobianX_def,
      partialFDerivX_curseWitnessMap_zero, partialFDerivX_curseWitnessMap_zero]
    apply ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [fin2DiagCLM_apply]; ring
  have hrevP1 : revJacPrm curseWitnessMap curseWitnessInit 3 1 0 1 = !₂[-Real.sqrt 2 / 16, 0] := by
    have hstep := DFunLike.congr_fun (revJacPrm_step (A := curseWitnessMap)
      (x₀ := curseWitnessInit) (K := 3) (k := 1) (by omega) 0) 1
    rwa [add_apply, ContinuousLinearMap.comp_apply, hrevP2, hC1_1, map_zero, add_zero] at hstep
  have hrevP0 : revJacPrm curseWitnessMap curseWitnessInit 3 0 0 1 =
      !₂[-Real.sqrt 2 / 16 + 1 / 32, 0] := by
    have hstep := DFunLike.congr_fun (revJacPrm_step (A := curseWitnessMap)
      (x₀ := curseWitnessInit) (K := 3) (k := 0) (by omega) 0) 1
    rw [add_apply, ContinuousLinearMap.comp_apply, hrevP1, hrevV1, hC0_1,
      fin2DiagCLM_apply] at hstep; rw [hstep]; ext i; fin_cases i <;> simp; ring
  have hrev30 : revErr curseWitnessMap curseWitnessInit _ hA 3 0 0 = 9 / 32 - Real.sqrt 2 / 16 := by
    rw [revErr_def, herr hrevP0, abs_of_pos (by linarith)]; ring
  exact ⟨hitr 0 Real.pi_pos hit0, hitr 1 (half_pos Real.pi_pos) hit1,
    hitr 2 (by linarith [Real.pi_pos]) hit2, hfwd0, hfwd1, hfwd2, hrev33, hrev32, hrev30⟩

/-- Intended-domain non-vacuity and Curse-of-Unrolling theorem on `EuclideanSpace ℝ (Fin 2) × ℝ`:
verifies `C^2` regularity, `(3 / 2)`-strong convexity, `4`-Lipschitz gradients,
`(5 / 8)`-contraction, `(1 / 8)`-derivative Lipschitz bounds, strict positivity of all truncation
parameters and strict convexity of `truncationObj` at `u = 0`, strict primal decay, forward-mode
curse of unrolling (`fwdErr 0 < fwdErr 1` and `fwdErr k → 0`), and reverse-mode curse of
unrolling with strict truncation gain (`revErr 3 2 < revErr 3 3`, `revErr 3 2 < revErr 3 0`). -/
theorem curse_of_unrolling_fin2_witness :
    ContDiff ℝ 2 (Function.uncurry curseWitnessObj) ∧
      (∀ u : ℝ, StrongConvexOn Set.univ (3 / 2) (fun x ↦ curseWitnessObj x u)) ∧
      (∀ u : ℝ, TauCeti.HasLipschitzGrad 4 (fun x ↦ curseWitnessObj x u)
        (fun x ↦ partialGradX curseWitnessObj x u)) ∧
      ∃ (hA : IsC1Contraction curseWitnessMap (fun _ ↦ 5 / 8)),
        IsLipschitzDeriv curseWitnessMap (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) ∧
        (0 < (5 / 8 : ℝ) ∧ (5 / 8 : ℝ) < 1 ∧
          0 < fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv
            (fun _ ↦ 5 / 8) hA 0 0 ∧
          0 < itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 0 0 ∧
          0 < gammaBound (fun _ : ℝ ↦ 5 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) 0 ∧
          StrictConvexOn ℝ (Set.Icc 0 10) (truncationObj (5 / 8)
            (fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv
              (fun _ ↦ 5 / 8) hA 0 0)
            (gammaBound (fun _ : ℝ ↦ 5 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) 0)
            (itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 0 0) 3 10)) ∧
        (itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 2 0 <
            itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 1 0 ∧
          itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 1 0 <
            itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 0 0) ∧
        (fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 0 0 <
            fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv
              (fun _ ↦ 5 / 8) hA 1 0 ∧
          Tendsto (fun k ↦ fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv
            (fun _ ↦ 5 / 8) hA k 0) atTop (𝓝 0)) ∧
        (revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 2 0 <
            revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 3 0 ∧
          revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 2 0 <
            revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 0 0) := by
  have hA := isC1Contraction_curseWitnessMap; have hL := isLipschitzDeriv_curseWitnessMap
  obtain ⟨hi0, hi1, hi2, hfwd0, hfwd1, _, hrev33, hrev32, hrev30⟩ := curseWitness_zero_errors
  have hsc := strictConvexOn_optimalTruncation (ω := 3) curseWitnessInit curseWitnessInitDeriv
    hA hL (by norm_num) (by norm_num) (Or.inl (by rw [hfwd0]; norm_num)) 10
  have htendsto : Tendsto
      (fun k ↦ fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv _ hA k 0)
      atTop (𝓝 0) := by
    simpa only [← fwdErr_def] using tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_fwdJac_fderiv_fixedPointMap curseWitnessInit curseWitnessInitDeriv hA hL 0)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨contDiff_curseWitnessObj, strongConvexOn_curseWitnessObj,
    hasLipschitzGrad_curseWitnessObj, hA, hL,
    ⟨by norm_num, by norm_num, by rw [hfwd0]; norm_num, by rw [hi0]; exact Real.pi_pos,
      by rw [gammaBound_def]; norm_num, hsc⟩,
    ⟨by rw [hi2, hi1]; linarith [Real.pi_pos], by rw [hi1, hi0]; linarith [Real.pi_pos]⟩,
    ⟨by rw [hfwd0, hfwd1]; norm_num, htendsto⟩,
    ⟨by rw [hrev32, hrev33]; linarith, by rw [hrev32, hrev30]; linarith⟩⟩

/-- Concrete finite-horizon curse-of-unrolling and optimal-truncation witness on `curseWitnessObj`
at `K = 3` and `u = 0`: verifies an interior forward-mode transient peak (`fwdErr 0 < fwdErr 1`
and `fwdErr 2 < fwdErr 1`), strict reverse-mode truncation gain over both zero steps and the full
sweep (`revErr 3 2 < revErr 3 3` and `revErr 3 2 < revErr 3 0`), and the budget-reallocated
truncation upper bound `revErr_realloc_le_truncationObj` for every budget ratio `ω` and
truncation index `T ≤ 3`. -/
theorem curse_fin2_extremal_and_truncation_witness :
    let hA := isC1Contraction_curseWitnessMap
    fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 0 0 <
        fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 1 0 ∧
      fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 2 0 <
        fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv (fun _ ↦ 5 / 8) hA 1 0 ∧
      revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 2 0 <
        revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 3 0 ∧
      revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 2 0 <
        revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 3 0 0 ∧
      ∀ (ω T : ℕ), T ≤ 3 →
        revErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA (3 + ω * T) (T + ω * T) 0 ≤
          truncationObj (5 / 8)
            (fwdErr curseWitnessMap curseWitnessInit curseWitnessInitDeriv
              (fun _ ↦ 5 / 8) hA 0 0)
            (gammaBound (fun _ : ℝ ↦ 5 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) 0)
            (itrErr curseWitnessMap curseWitnessInit (fun _ ↦ 5 / 8) hA 0 0)
            (ω : ℝ) 3 (T : ℝ) := by
  intro hA
  obtain ⟨_, _, _, hfwd0, hfwd1, hfwd2, hrev33, hrev32, hrev30⟩ := curseWitness_zero_errors
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by rw [hfwd0, hfwd1]; norm_num, by rw [hfwd2, hfwd1]; norm_num,
    by rw [hrev32, hrev33]; linarith, by rw [hrev32, hrev30]; linarith,
    fun ω T hT ↦ revErr_realloc_le_truncationObj curseWitnessInit hA
      isLipschitzDeriv_curseWitnessMap ω hT (curseWitnessInitDeriv_def 0)⟩

/-- Intended-domain non-vacuity witness for warm-started bilevel optimization (`bilevelStopIter`,
`bilevelRevSweep`, and `bilevelWarmStartRun`) on `EuclideanSpace ℝ (Fin 2) × ℝ` with linear outer
objective `ell x = x 0`, inner tolerance `ε = 1 / 4`, outer step size `τ_r = 1 / 2`, and
cold-start initialization `xInit = !₂[π, 1]`. -/
theorem bilevel_warmStart_fin2_witness :
    let ell : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let xInit : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi, 1]
    let τ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let u₀ : ℝ := 0
    ContDiff ℝ 1 ell ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖gradient ell x - gradient ell y‖ ≤ 1 * ‖x - y‖) ∧
      ∃ (hA : IsC1Contraction curseWitnessMap (fun _ ↦ 5 / 8)),
        IsLipschitzDeriv curseWitnessMap (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) ∧
        1 ≤ bilevelStopIter curseWitnessMap (fun _ ↦ xInit) (fun _ ↦ 5 / 8) hA
          (1 / 4) (by norm_num) u₀ ∧
        itrErr curseWitnessMap (fun _ ↦ xInit) (fun _ ↦ 5 / 8) hA
          (bilevelStopIter curseWitnessMap (fun _ ↦ xInit) (fun _ ↦ 5 / 8) hA
            (1 / 4) (by norm_num) u₀) u₀ ≤ (5 / 8) / (1 - 5 / 8) * (1 / 4) ∧
        (bilevelRevSweep curseWitnessMap xInit 3 u₀
          (gradient ell (fpiIter curseWitnessMap (fun _ ↦ xInit) 3 u₀))).2 =
          gradient (fun u' ↦ ell (fpiIter curseWitnessMap (fun _ ↦ xInit) 3 u')) u₀ ∧
        ‖(bilevelWarmStartRun ell curseWitnessMap (fun _ ↦ 5 / 8) hA
            (1 / 4) (by norm_num) τ xInit u₀ 1).2 -
          fixedPointMap curseWitnessMap (fun _ ↦ 5 / 8) hA u₀‖ ≤
          (5 / 8) / (1 - 5 / 8) * (1 / 4) := by
  intro ell xInit τ u₀
  have hell_eq : ell = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := rfl
  have hell : ContDiff ℝ 1 ell := by
    rw [hell_eq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient ell x = !₂[1, 0] := fun x ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, fin2_inner_eq]
  have hL_ell : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖gradient ell x - gradient ell y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [hgrad x, hgrad y, sub_self, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  have hA := isC1Contraction_curseWitnessMap
  have hL := isLipschitzDeriv_curseWitnessMap
  refine ⟨hell, hL_ell, hA, hL,
    one_le_bilevelStopIter curseWitnessMap (fun _ ↦ xInit) (fun _ ↦ 5 / 8) hA
      (1 / 4) (by norm_num) u₀,
    itrErr_bilevelStopIter_le curseWitnessMap (fun _ ↦ xInit) (fun _ ↦ 5 / 8) hA
      (1 / 4) (by norm_num) u₀,
    bilevelRevSweep_eq_gradient_unrolled hA.contDiff hell xInit 3 u₀, ?_⟩
  simpa using norm_bilevelWarmStartRun_snd_sub_fixedPointMap_le
    ell curseWitnessMap (fun _ ↦ 5 / 8) hA (1 / 4) (by norm_num) τ xInit u₀ 0

end CurseOfUnrollingFin2Witness

end Papers.arxiv_2602_19733
