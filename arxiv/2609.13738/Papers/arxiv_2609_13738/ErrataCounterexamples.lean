/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13738.Cutoff
public import Papers.arxiv_2609_13738.Defs
public import Papers.arxiv_2609_13738.SubcriticalG1

import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Formalized Counterexamples and Errata Witnesses (`arXiv:2609.13738` v1)

This module collects machine-checked Lean counterexamples and witnesses establishing the source
errata documented in `README.md#formalization-notes` for `arXiv:2609.13738` (v1):

## Main declarations

* `Papers.«arxiv-2609.13738».erratum_lem_e1_gamma_one`: failure of the Young absorption step
  (TeX lines 748–752) in the proof of Lemma `lem:e1` at `γ = 1` across `C³` weak solutions
  (`N = 2, M = 1, p = 0, q = 0`) on `Ω = ball 0 2 ⊃ ball 0 (3 * (4 / 3) / 4)` and `η = etaCutoff
  0 (4 / 3) 4` (`∀ C : ℝ, ∃ u ...`).
* `Papers.«arxiv-2609.13738».erratum_G1_C_zero_at_crit`: vanishing of the Riccati denominator
  `C(N, p, q) = 0` on `G_1` at `q = (N + 1) / N` (`N ≥ 2`), and membership of `q = 1` in `G_1`
  where `C_1(p, q)` divides by `1 - q = 0` (TeX lines 890–895, 916, 935).
* `Papers.«arxiv-2609.13738».erratum_G1_abs_q_sub_one`: failure of `|q - 1| ≤ 1` for `q < 0`
  (TeX line 909) alongside the direct nonpositivity of `-M * α * (q - 1) * r` for `q ≤ 1`,
  `α < 0`, `M > 0`, `r ≥ 0`.
* `Papers.«arxiv-2609.13738».erratum_cutoff_exp_neg_of_one_lt_lt_two`: negativity of the cut-off
  exponent `(q - 3)/2 + max 0 (2 - q)` from `a = max 0 (2 - q)` when `1 < q < 2` (TeX lines
  1057, 1190), realized inside both `G_2` and `G_4`.
* `Papers.«arxiv-2609.13738».erratum_directional_assum_g_not_cocompact`: continuous `g` on `ℝ²`
  satisfying the directional ray limit `(assum-g)` for every `ξ ≠ 0` while diverging along
  `z_k = (k + 1) e_0 + (k + 1)⁻¹ e_1`, falsifying both the uniform `cocompact` limit `μ` and
  TeX line 1469's bound `≤ 2 μ`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section OrthogonalFrameAndG1

private lemma hasGradientAt_two {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : HasFDerivAt F (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x) :
    HasGradientAt F !₂[a, b] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  change (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) y = ⟪!₂[a, b], y⟫_ℝ
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma proj_hasFDerivAt (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt

/-- Failure of the Young absorption step in the proof of Lemma `lem:e1` (TeX lines 748–752) at
`γ = 1`: `γ - 1 = 0` annihilates `-(γ - 1) w⁻¹ ‖∇w‖² η`, so **no** constant `C : ℝ` makes
`-(γ - 1) w⁻¹ ‖∇w‖² η - 2 γ ⟪∇w, ∇η⟫ ≤ w² η + C η⁻³ ‖∇η‖⁴` hold across `C³` positive weak
solutions `u` of `-Δu = u⁰ + 1 * ‖∇u‖⁰ = 2` on `Ω = B₂(0) ⊃ B_{3R/4}(0)` (`R = 4/3`) with cut-off
`η = etaCutoff 0 (4/3) 4` at `x = !₂[0, 1/2]`. -/
theorem erratum_lem_e1_gamma_one :
    let γ : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let R : ℝ := 4 / 3
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let η := etaCutoff x₀ R 4
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 2]
    ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      x ∈ ball x₀ (3 * R / 4) ∧
      0 < η x ∧ η x ≤ 1 ∧
      ∀ C : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖∇ u y‖ ^ 2
        ContDiffOn ℝ 3 u Ω ∧
        IsWeakSolutionEq1 2 1 0 0 Ω u ∧
        0 < w x ∧
        w x ^ 2 * η x + C * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 <
          -(γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2 * η x - 2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ := by
  intro γ x₀ R Ω η x
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hsub : ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [x₀, R, Ω]
    rw [show 3 * (4 / 3 : ℝ) / 4 = 1 by norm_num]
    exact Metric.ball_subset_ball (by norm_num)
  have hx_norm_sq : ‖x‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
  have hx_norm : ‖x‖ = 1 / 2 := by
    nlinarith [norm_nonneg x, hx_norm_sq]
  have hx_ball : x ∈ ball x₀ (3 * R / 4) := by
    rw [mem_ball, dist_eq_norm, show x₀ = 0 from rfl, sub_zero, hx_norm]
    dsimp only [R]; norm_num
  have hη_loc : η =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - (y 0 ^ 2 + y 1 ^ 2)) ^ 4 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with y hy
    have hyx : ‖y - x‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hy
    have hy_norm : ‖y‖ < 3 / 4 := by
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := by linarith [hyx, hx_norm]
        _ = 3 / 4 := by norm_num
    have hsq_le : ‖y - x₀‖ ^ 2 ≤ 1 := by
      rw [show x₀ = 0 from rfl, sub_zero]
      nlinarith [norm_nonneg y, hy_norm]
    have hnorm_eq : ‖y - x₀‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [show x₀ = 0 from rfl, sub_zero, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp only [η]
    change (max (1 - ((3 * R / 4)⁻¹) ^ 2 * ‖y - x₀‖ ^ 2) 0) ^ 4 =
      (1 - (y 0 ^ 2 + y 1 ^ 2)) ^ 4
    rw [show ((3 * R / 4 : ℝ)⁻¹) ^ 2 = 1 by dsimp only [R]; norm_num, one_mul,
      max_eq_left (sub_nonneg.2 hsq_le), hnorm_eq]
  have hηx : η x = 81 / 256 := by
    rw [hη_loc.self_of_nhds]; dsimp only [x]; simp; norm_num
  have hgrad_ηx : ∇ η x = !₂[0, -(27 / 16)] := by
    have hp0 := proj_hasFDerivAt 0 x
    have hp1 := proj_hasFDerivAt 1 x
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 / 2 := rfl
    have hg_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2))
        ((0 : ℝ) • p0 + (-1 : ℝ) • p1) x := by
      have hfd := (hasFDerivAt_const 1 x).sub ((hp0.pow 2).add (hp1.pow 2))
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [p0, p1, hx0, hx1]
    have hval : 1 - (x 0 ^ 2 + x 1 ^ 2) = 3 / 4 := by rw [hx0, hx1]; norm_num
    have hfd4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - (y 0 ^ 2 + y 1 ^ 2)) ^ 4)
        ((0 : ℝ) • p0 + (-(27 / 16) : ℝ) • p1) x := by
      refine (hg_fd.pow 4).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      change (((4 : ℕ) • (1 - (x 0 ^ 2 + x 1 ^ 2)) ^ (4 - 1)) •
        ((0 : ℝ) • p0 + (-1 : ℝ) • p1)) h = ((0 : ℝ) • p0 + (-(27 / 16) : ℝ) • p1) h
      rw [hval, nsmul_eq_mul]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    exact hη_loc.gradient_eq.trans (hasGradientAt_two hfd4).gradient
  have hnorm_ηx : ‖∇ η x‖ = 27 / 16 := by
    have hsq : ‖∇ η x‖ ^ 2 = (27 / 16 : ℝ) ^ 2 := by
      rw [hgrad_ηx, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (∇ η x)]
  have hηx_rpow : (η x) ^ (-3 : ℝ) = (256 / 81 : ℝ) ^ 3 := by
    rw [hηx, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  refine ⟨hsub, hx_ball, by linarith [hηx], by linarith [hηx], fun C ↦ ?_⟩
  let B : ℝ := max 1 (40 * |C| + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_gt : 40 * |C| + 1 ≤ B := le_max_right _ _
  let A : ℝ := 20 + 5 * B
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ A + y 0 - y 0 ^ 2 / 2 - (y 1 - 1 / 2) ^ 2 / 2 + B * y 0 * (y 1 - 1 / 2)
  refine ⟨u, ?_⟩
  intro w
  have hgrad_u : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∇ u y = !₂[1 - y 0 + B * (y 1 - 1 / 2), -(y 1 - 1 / 2) + B * y 0] := fun y ↦ by
    have hp0 := proj_hasFDerivAt 0 y
    have hp1 := proj_hasFDerivAt 1 y
    have h0sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 / 2) (y 0 • p0) y :=
      (((hp0.pow 2).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_fderiv
        (by ext h; simp [p0]; ring)
    have h1sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 - 1 / 2) ^ 2 / 2)
        ((y 1 - 1 / 2) • p1) y :=
      ((((hp1.sub_const (1 / 2)).pow 2).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_fderiv
        (by ext h; simp [p1]; ring)
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ B * z 0 * (z 1 - 1 / 2))
        ((B * (y 1 - 1 / 2)) • p0 + (B * y 0) • p1) y :=
      ((hp0.const_mul B).mul (hp1.sub_const (1 / 2))).congr_fderiv (by ext h; simp [p0, p1]; ring)
    have hu_fd : HasFDerivAt u
        ((1 - y 0 + B * (y 1 - 1 / 2)) • p0 + (-(y 1 - 1 / 2) + B * y 0) • p1) y :=
      (((((hasFDerivAt_const A y).add hp0).sub h0sq).sub h1sq).add hmul).congr_fderiv
        (by ext h; simp [p0, p1]; ring)
    exact (hasGradientAt_two hu_fd).gradient
  have hu_cd : ContDiff ℝ ⊤ u := by
    have hc0 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := p0.contDiff
    have hc1 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := p1.contDiff
    exact ((((contDiff_const.add hc0).sub ((hc0.pow 2).div_const 2)).sub
      (((hc1.sub contDiff_const).pow 2).div_const 2)).add
      ((contDiff_const.mul hc0).mul (hc1.sub contDiff_const)))
  have hu_pos : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < u y := fun y hy ↦ by
    have hyn : ‖y‖ < 2 := by simpa [Ω, mem_ball, dist_zero_right] using hy
    have h0 : |y 0| < 2 := (PiLp.norm_apply_le y 0).trans_lt hyn
    have h1 : |y 1| < 2 := (PiLp.norm_apply_le y 1).trans_lt hyn
    have hy0_lo : -(2 : ℝ) < y 0 := (abs_lt.1 h0).1
    have hy0_sq : y 0 ^ 2 < 4 := by nlinarith [abs_lt.1 h0]
    have hy1_abs : |y 1 - 1 / 2| < 5 / 2 := by
      have hsub_le := abs_sub (y 1) (1 / 2 : ℝ)
      linarith [h1, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hy1_sq : (y 1 - 1 / 2) ^ 2 < 25 / 4 := by nlinarith [abs_lt.1 hy1_abs]
    have hy01 : -(5 : ℝ) < y 0 * (y 1 - 1 / 2) := by
      have hab : |y 0 * (y 1 - 1 / 2)| < 5 := by
        rw [abs_mul]; nlinarith [abs_nonneg (y 0), abs_nonneg (y 1 - 1 / 2)]
      exact (abs_lt.1 hab).1
    have hB_prod : -(5 * B) < B * y 0 * (y 1 - 1 / 2) := by
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
      nlinarith
    dsimp only [u, A]; linarith
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb00 : (b 0) 0 = 1 := by
    rw [← EuclideanSpace.inner_basisFun_real, real_inner_self_eq_norm_sq, b.orthonormal.1 0,
      one_pow]
  have hb01 : (b 0) 1 = 0 := by
    rw [← EuclideanSpace.inner_basisFun_real]; exact b.orthonormal.2 (by decide)
  have hb10 : (b 1) 0 = 0 := by
    rw [← EuclideanSpace.inner_basisFun_real]; exact b.orthonormal.2 (by decide)
  have hb11 : (b 1) 1 = 1 := by
    rw [← EuclideanSpace.inner_basisFun_real, real_inner_self_eq_norm_sq, b.orthonormal.1 1,
      one_pow]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-p0 + B • p1).smulRight (b 0) + (-p1 + B • p0).smulRight (b 1)
  have hL : ∀ z : EuclideanSpace ℝ (Fin 2),
      L z = !₂[-z 0 + B * z 1, -z 1 + B * z 0] := fun z ↦ by
    ext i; fin_cases i
    · change (-p0 z + B * p1 z) * (b 0) 0 + (-p1 z + B * p0 z) * (b 1) 0 =
        -z 0 + B * z 1
      rw [hb00, hb10]; dsimp [p0, p1]; ring
    · change (-p0 z + B * p1 z) * (b 0) 1 + (-p1 z + B * p0 z) * (b 1) 1 =
        -z 1 + B * z 0
      rw [hb01, hb11]; dsimp [p0, p1]; ring
  have hlap : ∀ y : EuclideanSpace ℝ (Fin 2), Δ u y = -2 := fun y ↦ by
    have hu1 : ContDiff ℝ 1 (fderiv ℝ u) :=
      (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (by norm_num)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) y := (hu1.differentiable one_ne_zero) y
    have hfg_fd : HasFDerivAt (∇ u) L y := by
      have hlin : (∇ u) = (fun _ ↦ !₂[1 - B / 2, 1 / 2]) + ⇑L := by
        ext z i; rw [hgrad_u z, Pi.add_apply, hL z]; fin_cases i <;> simp <;> ring
      rw [hlin]
      exact ((hasFDerivAt_const !₂[1 - B / 2, 1 / 2] y).add L.hasFDerivAt).congr_fderiv
        (zero_add L)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
    have hsum : ∀ i : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y (b i) =
        ⟪L (b i), b i⟫_ℝ := fun i ↦ by
      have hconst : fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y (b i) =
          fderiv ℝ (fderiv ℝ u) y (b i) (b i) := by
        rw [fderiv_clm_apply hdiff (differentiableAt_const (b i))]; simp
      exact hconst.trans ((TauCeti.PDE.inner_fderiv_gradient_eq u y (b i) (b i)).symm.trans
        (by rw [hfg_fd.fderiv]))
    simp_rw [hsum, Fin.sum_univ_two]
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real, hL, hL]
    change -(b 0) 0 + B * (b 0) 1 + (-(b 1) 1 + B * (b 1) 0) = -2
    rw [hb00, hb01, hb10, hb11]
    norm_num
  have hweak : IsWeakSolutionEq1 2 1 0 0 Ω u :=
    { dim_ge_two := le_rfl
      M_pos := zero_lt_one
      contDiffOn := (hu_cd.of_le (by simp)).contDiffOn
      pos := hu_pos
      locInt := by
        have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ u y‖ ^ (0 : ℝ)) = fun _ ↦ 1 := by
          ext y; simp
        rw [h1]; exact (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _
      null_gradZero := fun h ↦ absurd h (lt_irrefl 0)
      weak_eq := fun φ ↦ by
        have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
          (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤))
          (φ.contDiff.of_le (by norm_num : (1 : ℕ∞) ≤ ∞)) φ.hasCompactSupport
        simp_rw [hlap, mul_neg, show ∀ y, (φ : _ → ℝ) y * (2 : ℝ) = 2 * (φ : _ → ℝ) y by
          intro y; ring] at h1
        rw [h1, integral_neg, neg_neg]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        · simp [Real.rpow_zero]; norm_num
        · simp [image_eq_zero_of_notMem_tsupport hy] }
  have hw_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      w y = (1 - y 0 + B * (y 1 - 1 / 2)) ^ 2 + (-(y 1 - 1 / 2) + B * y 0) ^ 2 := fun y ↦ by
    dsimp only [w]; rw [hgrad_u y, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hwx : w x = 1 := by
    rw [hw_eq]; dsimp only [x]; simp
  have hgrad_wx : ∇ w x = !₂[-2, 2 * B] := by
    have hp0 := proj_hasFDerivAt 0 x
    have hp1 := proj_hasFDerivAt 1 x
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 / 2 := rfl
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - y 0 + B * (y 1 - 1 / 2))
        ((-1 : ℝ) • p0 + B • p1) x :=
      (((hasFDerivAt_const 1 x).sub hp0).add ((hp1.sub_const (1 / 2)).const_mul B)).congr_fderiv
        (by ext h; simp [p0, p1])
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1 - 1 / 2) + B * y 0)
        (B • p0 + (-1 : ℝ) • p1) x :=
      (((hp1.sub_const (1 / 2)).neg).add (hp0.const_mul B)).congr_fderiv
        (by ext h; simp [p0, p1]; ring)
    have hw_fd : HasFDerivAt w ((-2 : ℝ) • p0 + (2 * B) • p1) x := by
      refine (((h1.pow 2).add (h2.pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ hw_eq y)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [p0, p1, hx0, hx1]; ring
    exact (hasGradientAt_two hw_fd).gradient
  have hinner : ⟪∇ w x, ∇ η x⟫_ℝ = -(27 / 8) * B := by
    rw [hgrad_wx, hgrad_ηx, PiLp.inner_apply, Fin.sum_univ_two]
    simp; ring
  refine ⟨(hu_cd.of_le (by simp)).contDiffOn, hweak, by linarith [hwx], ?_⟩
  rw [hwx, hηx_rpow, hηx, hnorm_ηx, hinner]
  have hcalc_rhs : (1 : ℝ) ^ 2 * (81 / 256) + C * (256 / 81) ^ 3 * (27 / 16) ^ 4 =
      81 / 256 + 256 * C := by ring
  have hcalc_lhs : -(γ - 1) * (1 : ℝ)⁻¹ * ‖∇ w x‖ ^ 2 * (81 / 256) - 2 * γ * (-(27 / 8) * B) =
      (27 / 4) * B := by dsimp only [γ]; ring
  rw [hcalc_rhs, hcalc_lhs]
  linarith [abs_nonneg C, le_abs_self C, hB_gt]

/-- In `G_1` (TeX lines 890–895, 916, 935), `C(N, p, q) = χ_q C₁(p, q) + C₂(N, q)` vanishes
identically at `q = (N + 1) / N ∈ G_1` (`N ≥ 2`), causing division by zero in `β = 1 + 1 / C`;
moreover `(2, 5, 1) ∈ G_1` hits the `1 - q = 0` singularity of `C₁(p, q)`. -/
theorem erratum_G1_C_zero_at_crit :
    (∀ {N : ℕ}, 2 ≤ N → ∀ {p : ℝ}, ((N : ℝ) + 3) / ((N : ℝ) - 1) ≤ p →
      inG1 N p (((N : ℝ) + 1) / (N : ℝ)) ∧
        (if ((N : ℝ) + 1) / (N : ℝ) < 1 then g1C1 p (((N : ℝ) + 1) / (N : ℝ)) else 0) +
          g1C2 N (((N : ℝ) + 1) / (N : ℝ)) = 0) ∧
    (inG1 2 5 1 ∧ (1 : ℝ) - 1 = 0) := by
  refine ⟨fun {N} hN {p} hp ↦ ?_, ?_⟩
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < N := by linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hp1 : 0 < p + 1 := by
      have : (1 : ℝ) < ((N : ℝ) + 3) / ((N : ℝ) - 1) := by rw [lt_div_iff₀ hN1_pos]; linarith
      linarith
    have hq_lt : ((N : ℝ) + 1) / (N : ℝ) < 2 * p / (p + 1) := by
      rw [div_lt_div_iff₀ hN_pos hp1]
      have h1 : (N : ℝ) + 3 ≤ p * ((N : ℝ) - 1) := (div_le_iff₀ hN1_pos).1 hp
      nlinarith
    have hq_nlt : ¬(((N : ℝ) + 1) / (N : ℝ) < 1) := by
      rw [not_lt, le_div_iff₀ hN_pos]; linarith
    refine ⟨⟨hp, hq_lt⟩, ?_⟩
    simp only [hq_nlt, ↓reduceIte, zero_add]
    change 4 * (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - ((N : ℝ) + 1) / (N : ℝ)) ^ 2 = 0
    ring
  · exact ⟨⟨by norm_num, by norm_num⟩, sub_self 1⟩

/-- For `q < 0`, TeX line 909's claim `|q - 1| ≤ 1` fails (`|q - 1| = 1 - q > 1`), whereas
`-M * α * (q - 1) * r ≤ 0` holds directly whenever `0 < M`, `α < 0`, `q ≤ 1`, and `0 ≤ r`. -/
theorem erratum_G1_abs_q_sub_one :
    (∀ {q : ℝ}, q < 0 → ¬(|q - 1| ≤ (1 : ℝ))) ∧
    (∀ {M α q r : ℝ}, 0 < M → α < 0 → q ≤ 1 → 0 ≤ r → -M * α * (q - 1) * r ≤ 0) := by
  refine ⟨fun {q} hq hle ↦ ?_, fun {M α q r} hM hα hq hr ↦ ?_⟩
  · have hle' : -(q - 1) ≤ 1 := by rwa [abs_of_neg (by linarith)] at hle
    linarith
  · have hma : 0 ≤ -M * α := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hma (sub_nonpos.2 hq)) hr

end OrthogonalFrameAndG1

section CutoffAndUniversalEstimate

/-- For `1 < q < 2` (which occurs in both `G_2` and `G_4`), the source cut-off exponent
`a = max 0 (2 - q)` leaves `(q - 3) / 2 + a = (1 - q) / 2 < 0` in TeX lines 1057 and 1190. -/
theorem erratum_cutoff_exp_neg_of_one_lt_lt_two :
    (∀ {q : ℝ}, 1 < q → q < 2 → (q - 3) / 2 + max (0 : ℝ) (2 - q) < 0) ∧
    inG2 4 (7 / 3) (3 / 2) ∧ inG4 4 0 (5 / 3) ∧
    inG2 5 2 (3 / 2) ∧ inG4 5 0 (3 / 2) := by
  refine ⟨fun {q} hq1 hq2 ↦ ?_,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  · rw [max_eq_right (sub_nonneg.2 hq2.le)]
    linarith

/-- Counterexample to the directional formulation of `(assum-g)` (TeX line 505): for `p > 1`
and `μ > 0`, the continuous function `g(x) = μ ‖x‖^q + ‖x‖^{q+1} x₀² x₁² / (1 + (x₀ x₁ - 1)²
‖x‖⁴)` (`q = 2p / (p + 1)`) satisfies `‖s • ξ‖^{-q} g(s • ξ) → μ` (`s → ∞`) along every
fixed nonzero ray `ξ ≠ 0`, yet diverges to `+∞` along `z_k = (k + 1) e₀ + (k + 1)⁻¹ e₁`,
violating both the uniform `cocompact` limit `μ` and TeX line 1469's bound `≤ 2 μ`. -/
theorem erratum_directional_assum_g_not_cocompact {p μ : ℝ} (hp : 1 < p) (hμ : 0 < μ) :
    let q : ℝ := 2 * p / (p + 1)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      μ * ‖x‖ ^ q + ‖x‖ ^ (q + 1) * (x 0 ^ 2 * x 1 ^ 2) /
        (1 + (x 0 * x 1 - 1) ^ 2 * ‖x‖ ^ 4)
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(k : ℝ) + 1, ((k : ℝ) + 1)⁻¹]
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      Tendsto (fun s : ℝ ↦ ‖s • ξ‖ ^ (-q) * g (s • ξ)) atTop (𝓝 μ)) ∧
    Tendsto (fun k : ℕ ↦ ‖z k‖ ^ (-q) * g (z k)) atTop atTop ∧
    ¬ Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-q) * g x) (cocompact _) (𝓝 μ) := by
  intro q g z
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpp1 : 0 < p + 1 := by linarith
  have hq_pos : 0 < q := div_pos (by positivity) hpp1
  have hden_pos : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 < 1 + (x 0 * x 1 - 1) ^ 2 * ‖x‖ ^ 4 := fun x ↦ by positivity
  have hg_cont : Continuous g := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    have hq1_pos : 0 < q + 1 := by linarith
    refine (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le)).add ?_
    exact ((continuous_norm.rpow_const fun _ ↦ Or.inr hq1_pos.le).mul
      ((hc0.pow 2).mul (hc1.pow 2))).div
      (continuous_const.add (((((hc0.mul hc1).sub continuous_const).pow 2).mul
        (continuous_norm.pow 4)))) (fun x ↦ (hden_pos x).ne')
  have hray : ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      Tendsto (fun s : ℝ ↦ ‖s • ξ‖ ^ (-q) * g (s • ξ)) atTop (𝓝 μ) := fun ξ hξ ↦ by
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    by_cases h0 : ξ 0 * ξ 1 = 0
    · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
      have hsn_pos : 0 < ‖s • ξ‖ := (mul_pos hs hξ_pos).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg hs.le])
      have hprod0 : (s • ξ) 0 ^ 2 * (s • ξ) 1 ^ 2 = 0 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        calc (s * ξ 0) ^ 2 * (s * ξ 1) ^ 2 = s ^ 4 * (ξ 0 * ξ 1) ^ 2 := by ring
          _ = 0 := by rw [h0]; ring
      dsimp only [g]
      rw [hprod0, mul_zero, zero_div, add_zero, mul_left_comm, ← Real.rpow_add hsn_pos,
        neg_add_cancel, Real.rpow_zero, mul_one]
    · have hc_pos : 0 < |ξ 0 * ξ 1| := abs_pos.2 h0
      let r : ℝ := ‖ξ‖
      let c : ℝ := ξ 0 * ξ 1
      have hc_ne : c ≠ 0 := h0
      have hrem : Tendsto (fun s : ℝ ↦ (4 / r ^ 3) * s ^ (-3 : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3))
      have hev : ∀ᶠ s in atTop,
          ‖s • ξ‖ ^ (-q) * g (s • ξ) ∈ Set.Icc μ (μ + (4 / r ^ 3) * s ^ (-3 : ℝ)) := by
        have hs1 : ∀ᶠ s : ℝ in atTop, max 1 (√(2 / |c|)) < s := eventually_gt_atTop _
        refine hs1.mono fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hs
        have hsqrt_lt : √(2 / |c|) < s := lt_of_le_of_lt (le_max_right _ _) hs
        have hs2c : 2 ≤ s ^ 2 * |c| := by
          have h1 : 2 / |c| < s ^ 2 := by
            rw [← Real.sqrt_sq hs_pos.le] at hsqrt_lt
            have h2 := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
          linarith [(div_lt_iff₀ hc_pos).1 h1]
        have hsn_eq : ‖s • ξ‖ = s * r := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hsn_pos : 0 < ‖s • ξ‖ := by rw [hsn_eq]; positivity
        have hexpr : ‖s • ξ‖ ^ (-q) * g (s • ξ) =
            μ + (s * r) * (s ^ 4 * c ^ 2) / (1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4) := by
          have hq_canc : ‖s • ξ‖ ^ (-q) * ‖s • ξ‖ ^ q = 1 := by
            rw [← Real.rpow_add hsn_pos, neg_add_cancel, Real.rpow_zero]
          have hq1_canc : ‖s • ξ‖ ^ (-q) * ‖s • ξ‖ ^ (q + 1) = s * r := by
            rw [← Real.rpow_add hsn_pos, show -q + (q + 1) = 1 by ring, Real.rpow_one, hsn_eq]
          dsimp only [g]
          rw [mul_add, mul_left_comm _ μ, hq_canc, mul_one, mul_div_assoc', ← mul_assoc, hq1_canc]
          congr 2 <;> simp only [PiLp.smul_apply, smul_eq_mul, c, hsn_eq] <;> ring
        have hden_ge : s ^ 2 * |c| / 2 ≤ |s ^ 2 * c - 1| := by
          have htri : s ^ 2 * |c| - 1 ≤ |s ^ 2 * c - 1| := by
            have := abs_sub_abs_le_abs_sub (s ^ 2 * c) 1
            rw [abs_mul, abs_of_nonneg (sq_nonneg s), abs_one] at this
            linarith
          linarith
        have hden_sq : (s ^ 2 * |c| / 2) ^ 2 ≤ (s ^ 2 * c - 1) ^ 2 := by
          rw [← sq_abs (s ^ 2 * c - 1)]
          exact pow_le_pow_left₀ (by positivity) hden_ge 2
        have hden_lb : (c ^ 2 * r ^ 4 / 4) * s ^ 8 ≤ 1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4 := by
          have h1 : (s ^ 2 * |c| / 2) ^ 2 * (s * r) ^ 4 ≤ (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4 :=
            mul_le_mul_of_nonneg_right hden_sq (by positivity)
          have h2 : (s ^ 2 * |c| / 2) ^ 2 * (s * r) ^ 4 = (c ^ 2 * r ^ 4 / 4) * s ^ 8 := by
            rw [mul_pow, div_pow, mul_pow, sq_abs, mul_pow]; ring
          linarith [h2 ▸ h1]
        have hfrac_le : (s * r) * (s ^ 4 * c ^ 2) / (1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4) ≤
            (4 / r ^ 3) * s ^ (-3 : ℝ) := by
          have h1 : (s * r) * (s ^ 4 * c ^ 2) / (1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4) ≤
              (s * r) * (s ^ 4 * c ^ 2) / ((c ^ 2 * r ^ 4 / 4) * s ^ 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
          refine h1.trans_eq ?_
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
            Real.rpow_natCast]
          have hcsq : c ^ 2 ≠ 0 := pow_ne_zero 2 h0
          field_simp [hs_pos.ne', hξ_pos.ne', hcsq, hc_ne]
        rw [hexpr]
        exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using tendsto_const_nhds.add hrem)
        (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hz_norm_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖z k‖ := fun k ↦ by
    have h0 : z k 0 = (k : ℝ) + 1 := by simp [z]
    have h1 := PiLp.norm_apply_le (z k) 0
    rwa [h0, Real.norm_of_nonneg (by positivity)] at h1
  have hz_eq : ∀ k : ℕ, ‖z k‖ ^ (-q) * g (z k) = μ + ‖z k‖ := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hzn_pos : 0 < ‖z k‖ := lt_of_lt_of_le hk_pos (hz_norm_ge k)
    have hprod1 : z k 0 * z k 1 = 1 := by
      simp [z, mul_inv_cancel₀ hk_pos.ne']
    have hsq1 : z k 0 ^ 2 * z k 1 ^ 2 = 1 := by
      calc z k 0 ^ 2 * z k 1 ^ 2 = (z k 0 * z k 1) ^ 2 := by ring
        _ = 1 := by rw [hprod1, one_pow]
    dsimp only [g]
    rw [hprod1, hsq1, sub_self, zero_pow two_ne_zero, zero_mul, add_zero, div_one, mul_one,
      mul_add, mul_left_comm _ μ, ← Real.rpow_add hzn_pos, neg_add_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add hzn_pos, show -q + (q + 1) = 1 by ring, Real.rpow_one]
  have hz_norm_atTop : Tendsto (fun k : ℕ ↦ ‖z k‖) atTop atTop :=
    tendsto_atTop_mono hz_norm_ge
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hz_atTop : Tendsto (fun k : ℕ ↦ ‖z k‖ ^ (-q) * g (z k)) atTop atTop := by
    simp_rw [hz_eq]
    exact tendsto_const_nhds.add_atTop hz_norm_atTop
  have hnot_cc :
      ¬ Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-q) * g x) (cocompact _) (𝓝 μ) := by
    intro hcc
    have hz_cc : Tendsto z atTop (cocompact (EuclideanSpace ℝ (Fin 2))) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact hz_norm_atTop
    have hcomp := hcc.comp hz_cc
    have hgt : ∀ᶠ k in atTop, μ + 1 < ‖z k‖ ^ (-q) * g (z k) :=
      hz_atTop.eventually_gt_atTop (μ + 1)
    have hlt : ∀ᶠ k in atTop, ‖z k‖ ^ (-q) * g (z k) < μ + 1 :=
      hcomp.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.2 (lt_add_one μ)))
    obtain ⟨k, hk1, hk2⟩ := (hgt.and hlt).exists
    linarith
  exact ⟨hg_cont, fun x ↦ by dsimp only [g]; positivity, hray, hz_atTop, hnot_cc⟩

end CutoffAndUniversalEstimate

end Papers.arxiv_2609_13738
