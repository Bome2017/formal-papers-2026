module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_31363.DroFoundations
public import Papers.arxiv_2609_31363.ParticleAscent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-Dimensional Counterexample to Cyclical Monotonicity of Particle Ascent

Formalization of Example `ex:counterexample` (Section 4) of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), proving that discrete-time Particle Ascent with `lam = 3`,
`η = 1 / 1000`, and `t = 8000` steps on a two-Gaussian loss in `EuclideanSpace ℝ (Fin 2)` violates
cyclical monotonicity.

## Main declarations and source correspondence

- `\label{ex:counterexample}`: `ceLoss`, `ceLoss_def`, `ceLoss_apply`, `ceGrad`, `ceGrad_def`,
  `ceGrad_apply`, `ceLoss_hasGradientAt`, `ceZhat₁`, `ceZhat₂`,
  `ce_discretePA_inner_lt_zero`, `ce_discretePA_not_isCyclicallyMonotoneMap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_31363

/-- Two-Gaussian loss function in dimension `m = 2`. -/
def ceLoss (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  200 * Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) +
    500 * Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2))

/-- Definitional formula for `ceLoss`. -/
theorem ceLoss_def : ceLoss = fun z : EuclideanSpace ℝ (Fin 2) ↦
    200 * Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) +
      500 * Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) := rfl

/-- Pointwise evaluation of `ceLoss`. -/
@[simp]
theorem ceLoss_apply (z : EuclideanSpace ℝ (Fin 2)) :
    ceLoss z = 200 * Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) +
      500 * Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) := rfl

/-- Exact gradient `∇_z f(θ, z)` of `ceLoss`. -/
def ceGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let e1 := Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2))
  let e2 := Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2))
  WithLp.toLp 2 ![
    200 * e1 * (-(z 0 - 6) / 32) + 500 * e2 * (-(z 0 + 6) / 32),
    200 * e1 * (-2 * (z 1 - 2)) + 500 * e2 * (-2 * (z 1 + 2))
  ]

/-- Definitional formula for `ceGrad`. -/
theorem ceGrad_def : ceGrad = fun z : EuclideanSpace ℝ (Fin 2) ↦
    let e1 := Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2))
    let e2 := Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2))
    WithLp.toLp 2 ![
      200 * e1 * (-(z 0 - 6) / 32) + 500 * e2 * (-(z 0 + 6) / 32),
      200 * e1 * (-2 * (z 1 - 2)) + 500 * e2 * (-2 * (z 1 + 2))
    ] := rfl

/-- Coordinate evaluation of `ceGrad`. -/
@[simp]
theorem ceGrad_apply (z : EuclideanSpace ℝ (Fin 2)) :
    ceGrad z = WithLp.toLp 2 ![
      200 * Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) * (-(z 0 - 6) / 32) +
        500 * Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) * (-(z 0 + 6) / 32),
      200 * Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) * (-2 * (z 1 - 2)) +
        500 * Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) * (-2 * (z 1 + 2))
    ] := rfl

private def ceCoordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun z ↦ by
      rw [one_mul, Real.norm_eq_abs, EuclideanSpace.norm_eq]
      refine Real.le_sqrt_of_sq_le ?_
      change |z.ofLp i| ^ 2 ≤ ∑ j : Fin 2, ‖z j‖ ^ 2
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖z j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma ceCoordCLM_apply (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    ceCoordCLM i z = z i := rfl

/-- `ceGrad z` is the Fréchet gradient of `ceLoss` at every `z : EuclideanSpace ℝ (Fin 2)`. -/
theorem ceLoss_hasGradientAt (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ceLoss (ceGrad z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (ceCoordCLM 0) z :=
    (ceCoordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (ceCoordCLM 1) z :=
    (ceCoordCLM 1).hasFDerivAt
  have hd1 :=
    (((((h0.sub_const 6).pow 2).const_mul (1 / 64 : ℝ)).add
      ((h1.sub_const 2).pow 2)).neg.exp).const_mul 200
  have hd2 :=
    (((((h0.add_const 6).pow 2).const_mul (1 / 64 : ℝ)).add
      ((h1.add_const 2).pow 2)).neg.exp).const_mul 500
  have hfn : ceLoss = fun w : EuclideanSpace ℝ (Fin 2) ↦
      200 * Real.exp (-((1 / 64 : ℝ) * (w 0 - 6) ^ 2 + (w 1 - 2) ^ 2)) +
        500 * Real.exp (-((1 / 64 : ℝ) * (w 0 + 6) ^ 2 + (w 1 + 2) ^ 2)) :=
    funext fun w ↦ by simp only [ceLoss_apply]; congr 2 <;> ring_nf
  rw [hfn]
  refine (hd1.add hd2).congr_fderiv ?_
  ext h
  have hexp1 : (1 / 64 : ℝ) * (z 0 - 6) ^ 2 = (z 0 - 6) ^ 2 / 64 := by ring
  have hexp2 : (1 / 64 : ℝ) * (z 0 + 6) ^ 2 = (z 0 + 6) ^ 2 / 64 := by ring
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, ceGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_apply,
    smul_eq_mul, nsmul_eq_mul, ceCoordCLM_apply]
  rw [hexp1, hexp2]
  norm_num [pow_one]
  ring

/-- Initial anchor `zhat₁ = (-1, 1)` of `\label{ex:counterexample}`. -/
def ceZhat₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]

/-- Initial anchor `zhat₂ = (1, -1)` of `\label{ex:counterexample}`. -/
def ceZhat₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

private lemma exp_neg_ge_pow4 {w : ℝ} (hw : w ≤ 4) : (1 - w / 4) ^ 4 ≤ Real.exp (-w) := by
  have h1 : 1 - w / 4 ≤ Real.exp (-w / 4) := by linarith [Real.add_one_le_exp (-w / 4)]
  have hpow := pow_le_pow_left₀ (by linarith) h1 4
  rwa [← Real.exp_nat_mul, show (4 : ℕ) * (-w / 4) = -w by push_cast; ring] at hpow

private lemma exp_neg_nine_lt : Real.exp (-9) < 1 / 7600 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h9 : (7600 : ℝ) < Real.exp 9 := by
    calc (7600 : ℝ) < (2.7 : ℝ) ^ 9 := by norm_num
      _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 9) (by norm_num)]
  exact h9

private lemma exp_neg_two_gt : (1 : ℝ) / 8 < Real.exp (-2) := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < 8 := by
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le two_ne_zero
      _ < 8 := by norm_num
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]
  exact h2

private lemma ce_z1_step_alg {x y e1 e2 : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 3)
    (hy1 : 1 ≤ y) (hy2 : y ≤ 2) (he1_ge : 1 / 8 < e1) (he1_le : e1 ≤ 1)
    (he2_pos : 0 < e2) (he2_lt : e2 < 1 / 7600) :
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    let x' := x + (1 / 1000 : ℝ) * (gx - 6 * (x + 1))
    let y' := y + (1 / 1000 : ℝ) * (gy - 6 * (y - 1))
    x' ∈ Icc (-1 : ℝ) 3 ∧ y' ∈ Icc (1 : ℝ) 2 ∧
      2 - y' ≤ (944 / 1000 : ℝ) * (2 - y) + 66 / 10000 := by
  dsimp only
  have he1_pos : 0 < e1 := by linarith
  have he2_term : -(2 / 100 : ℝ) ≤ 500 * e2 * (-(x + 6) / 32) := by nlinarith
  have hx_up : x + (1 / 1000 : ℝ) *
      (200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32) - 6 * (x + 1)) ≤ 3 := by
    nlinarith
  have hx_lo : -1 ≤ x + (1 / 1000 : ℝ) *
      (200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32) - 6 * (x + 1)) := by
    by_cases hx0 : x ≤ 0
    · nlinarith
    · nlinarith
  have hy_up : y + (1 / 1000 : ℝ) *
      (200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2)) - 6 * (y - 1)) ≤ 2 := by
    nlinarith
  have hcontract : 2 - (y + (1 / 1000 : ℝ) *
      (200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2)) - 6 * (y - 1))) ≤
      (944 / 1000 : ℝ) * (2 - y) + 66 / 10000 := by
    nlinarith
  have hy_lo : 1 ≤ y + (1 / 1000 : ℝ) *
      (200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2)) - 6 * (y - 1)) := by
    linarith
  exact ⟨⟨hx_lo, hx_up⟩, ⟨hy_lo, hy_up⟩, hcontract⟩

private lemma ce_z1_step_bounds {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 3) (hy : y ∈ Icc (1 : ℝ) 2) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    let x' := x + (1 / 1000 : ℝ) * (gx - 6 * (x + 1))
    let y' := y + (1 / 1000 : ℝ) * (gy - 6 * (y - 1))
    x' ∈ Icc (-1 : ℝ) 3 ∧ y' ∈ Icc (1 : ℝ) 2 ∧
      2 - y' ≤ (944 / 1000 : ℝ) * (2 - y) + 66 / 10000 := by
  have he1_le : Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 6), sq_nonneg (y - 2)])
  have he1_ge : (1 : ℝ) / 8 < Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) := by
    refine exp_neg_two_gt.trans_le (Real.exp_le_exp.mpr ?_)
    have hxsq : (x - 6) ^ 2 ≤ 49 := by nlinarith [hx.1, hx.2]
    have hysq : (y - 2) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    linarith
  have he2_lt : Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) < 1 / 7600 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt exp_neg_nine_lt
    have hysq : (9 : ℝ) ≤ (y + 2) ^ 2 := by nlinarith [hy.1]
    nlinarith [sq_nonneg (x + 6)]
  exact ce_z1_step_alg hx.1 hx.2 hy.1 hy.2 he1_ge he1_le (Real.exp_pos _) he2_lt

private lemma ce_z1_succ_coords (k : ℕ) :
    let x := discretePA ceGrad 3 (1 / 1000) k ceZhat₁ 0
    let y := discretePA ceGrad 3 (1 / 1000) k ceZhat₁ 1
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    discretePA ceGrad 3 (1 / 1000) (k + 1) ceZhat₁ 0 =
        x + (1 / 1000 : ℝ) * (gx - 6 * (x + 1)) ∧
      discretePA ceGrad 3 (1 / 1000) (k + 1) ceZhat₁ 1 =
        y + (1 / 1000 : ℝ) * (gy - 6 * (y - 1)) := by
  simp only [discretePA_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    ceGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ceZhat₁]
  constructor <;> ring

private lemma ce_z1_box : ∀ k : ℕ,
    discretePA ceGrad 3 (1 / 1000) k ceZhat₁ 0 ∈ Icc (-1 : ℝ) 3 ∧
      discretePA ceGrad 3 (1 / 1000) k ceZhat₁ 1 ∈ Icc (1 : ℝ) 2 := by
  intro k
  induction k with
  | zero => simp [ceZhat₁]; norm_num
  | succ k ih =>
    have hb := ce_z1_step_bounds ih.1 ih.2
    obtain ⟨hc0, hc1⟩ := ce_z1_succ_coords k
    rw [hc0, hc1]
    exact ⟨hb.1, hb.2.1⟩

private lemma ce_z1_y_lower : ∀ k : ℕ, 100 ≤ k →
    (185 / 100 : ℝ) ≤ discretePA ceGrad 3 (1 / 1000) k ceZhat₁ 1 := by
  have hrate : ∀ k : ℕ, 2 - discretePA ceGrad 3 (1 / 1000) k ceZhat₁ 1 ≤
      (944 / 1000 : ℝ) ^ k * (1 - 33 / 280) + 33 / 280 := by
    intro k
    induction k with
    | zero => simp [ceZhat₁]; norm_num
    | succ k ih =>
      have hbox := ce_z1_box k
      have hb := (ce_z1_step_bounds hbox.1 hbox.2).2.2
      rw [← (ce_z1_succ_coords k).2] at hb
      calc 2 - discretePA ceGrad 3 (1 / 1000) (k + 1) ceZhat₁ 1
          ≤ (944 / 1000 : ℝ) * ((944 / 1000 : ℝ) ^ k * (1 - 33 / 280) + 33 / 280) +
              66 / 10000 := by linarith
        _ = (944 / 1000 : ℝ) ^ (k + 1) * (1 - 33 / 280) + 33 / 280 := by
            rw [pow_succ']; ring
  intro k hk
  have hpow91 : (944 / 1000 : ℝ) ^ k ≤ (944 / 1000 : ℝ) ^ 91 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow13 : (944 / 1000 : ℝ) ^ 13 ≤ 1 / 2 := by norm_num
  have hpow_ub : (944 / 1000 : ℝ) ^ 91 ≤ 1 / 128 := by
    calc (944 / 1000 : ℝ) ^ 91 = ((944 / 1000 : ℝ) ^ 13) ^ 7 := by ring
      _ ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hpow13 7
      _ = 1 / 128 := by norm_num
  have h1 := hrate k
  have h2 : (944 / 1000 : ℝ) ^ k * (1 - 33 / 280) + 33 / 280 ≤ 15 / 100 := by
    nlinarith [hpow91.trans hpow_ub]
  linarith

private lemma ce_z1_x_step {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 3) (hy : y ∈ Icc (185 / 100 : ℝ) 2) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let x' := x + (1 / 1000 : ℝ) * (gx - 6 * (x + 1))
    (x ≤ 185 / 100 → x + 5 / 10000 ≤ x') ∧ x - 25 / 1000 ≤ x' := by
  dsimp only
  have he2_lt : Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) < 1 / 7600 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt exp_neg_nine_lt
    have hysq : (9 : ℝ) ≤ (y + 2) ^ 2 := by nlinarith [hy.1]
    nlinarith [sq_nonneg (x + 6)]
  have he2_term : -(2 / 100 : ℝ) ≤
      500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) := by
    nlinarith [hx.1, hx.2, he2_lt]
  have hlo : x - 25 / 1000 ≤ x + (1 / 1000 : ℝ) *
      (200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) +
        500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) -
        6 * (x + 1)) := by
    nlinarith [hx.2, Real.exp_pos (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)), he2_term]
  refine ⟨fun hx_le ↦ ?_, hlo⟩
  have hy_sq : (y - 2) ^ 2 ≤ 9 / 400 := by nlinarith [hy.1, hy.2]
  have he1_ge_of : ∀ w_ub : ℝ, (x - 6) ^ 2 / 64 + 9 / 400 ≤ w_ub → w_ub ≤ 4 →
      (1 - w_ub / 4) ^ 4 ≤ Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) :=
    fun w_ub hw_le hw4 ↦ (exp_neg_ge_pow4 hw4).trans (Real.exp_le_exp.mpr (by linarith))
  have hdrift : (5 / 10 : ℝ) ≤
      200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) +
        500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) -
        6 * (x + 1) := by
    rcases le_or_gt x (5 / 10) with h_a | h_a
    · have he1 := he1_ge_of (79 / 100) (by nlinarith [hx.1, h_a]) (by norm_num)
      have hlb : (41 / 100 : ℝ) ≤ Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) :=
        le_trans (by norm_num) he1
      have hm : 200 * (41 / 100 : ℝ) * (-(x - 6) / 32) ≤
          200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) := by
        nlinarith [h_a, hlb]
      linarith [h_a, he2_term, hm]
    · rcases le_or_gt x (15 / 10) with h_b | h_b
      · have he1 := he1_ge_of (50 / 100) (by nlinarith [h_a, h_b]) (by norm_num)
        have hlb : (58 / 100 : ℝ) ≤ Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) :=
          le_trans (by norm_num) he1
        have hm : 200 * (58 / 100 : ℝ) * (-(x - 6) / 32) ≤
            200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) := by
          nlinarith [h_b, hlb]
        linarith [h_b, he2_term, hm]
      · have he1 := he1_ge_of (34 / 100) (by nlinarith [h_b, hx_le]) (by norm_num)
        have hlb : (7 / 10 : ℝ) ≤ Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) :=
          le_trans (by norm_num) he1
        have hm : 200 * (7 / 10 : ℝ) * (-(x - 6) / 32) ≤
            200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) := by
          nlinarith [hx_le, hlb]
        linarith [hx_le, he2_term, hm]
  linarith

private lemma ce_z1_x_lower :
    (182 / 100 : ℝ) ≤ discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₁ 0 := by
  have hramp : ∀ m : ℕ, (182 / 100 : ℝ) ≤ discretePA ceGrad 3 (1 / 1000) (100 + m) ceZhat₁ 0 ∨
      -1 + (5 / 10000 : ℝ) * m ≤ discretePA ceGrad 3 (1 / 1000) (100 + m) ceZhat₁ 0 := by
    intro m
    induction m with
    | zero =>
      right
      have h := (ce_z1_box 100).1.1
      rw [Nat.add_zero, Nat.cast_zero, mul_zero, add_zero]
      exact h
    | succ m ih =>
      have hbox := ce_z1_box (100 + m)
      have hy : discretePA ceGrad 3 (1 / 1000) (100 + m) ceZhat₁ 1 ∈ Icc (185 / 100 : ℝ) 2 :=
        ⟨ce_z1_y_lower (100 + m) (by omega), hbox.2.2⟩
      have hst := ce_z1_x_step hbox.1 hy
      have hc := (ce_z1_succ_coords (100 + m)).1
      rw [show 100 + (m + 1) = (100 + m) + 1 by omega, hc]
      rcases le_or_gt (discretePA ceGrad 3 (1 / 1000) (100 + m) ceZhat₁ 0) (185 / 100) with
        hle | hgt
      · have hinc := hst.1 hle
        rcases ih with h_l | h_r
        · left; linarith
        · right; push_cast; linarith
      · left; linarith [hst.2]
  have h8000 : (8000 : ℕ) = 100 + 7900 := by norm_num
  rw [h8000]
  rcases hramp 7900 with h_l | h_r
  · exact h_l
  · have hge : (182 / 100 : ℝ) ≤ -1 + (5 / 10000 : ℝ) * ((7900 : ℕ) : ℝ) := by norm_num
    exact hge.trans h_r

private lemma ce_z2_step_alg {x y e1 e2 : ℝ} (hx1 : -45 / 10 ≤ x) (hx2 : x ≤ 1)
    (hy1 : -2 ≤ y) (hy2 : y ≤ -1) (he1_pos : 0 < e1) (he1_lt : e1 < 1 / 7600)
    (he2_ge : 1 / 8 < e2) (he2_le : e2 ≤ 1) :
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    let x' := x + (1 / 1000 : ℝ) * (gx - 6 * (x - 1))
    let y' := y + (1 / 1000 : ℝ) * (gy - 6 * (y + 1))
    x' ∈ Icc (-45 / 10 : ℝ) 1 ∧ y' ∈ Icc (-2 : ℝ) (-1) ∧
      y' + 2 ≤ (87 / 100 : ℝ) * (y + 2) + 63 / 10000 := by
  dsimp only
  have he1x_ub : 200 * e1 * (-(x - 6) / 32) ≤ 1 / 100 := by nlinarith
  have he2x_ub : 500 * e2 * (-(x + 6) / 32) ≤ -2 := by nlinarith
  have hx_up : x + (1 / 1000 : ℝ) *
      (200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32) - 6 * (x - 1)) ≤ 1 := by
    nlinarith
  have hx_lo : -45 / 10 ≤ x + (1 / 1000 : ℝ) *
      (200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32) - 6 * (x - 1)) := by
    nlinarith
  have hy_lo : -2 ≤ y + (1 / 1000 : ℝ) *
      (200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2)) - 6 * (y + 1)) := by
    nlinarith
  have hcontract : y + (1 / 1000 : ℝ) *
      (200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2)) - 6 * (y + 1)) + 2 ≤
      (87 / 100 : ℝ) * (y + 2) + 63 / 10000 := by
    nlinarith
  have hy_up : y + (1 / 1000 : ℝ) *
      (200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2)) - 6 * (y + 1)) ≤ -1 := by
    linarith
  exact ⟨⟨hx_lo, hx_up⟩, ⟨hy_lo, hy_up⟩, hcontract⟩

private lemma ce_z2_step_bounds {x y : ℝ} (hx : x ∈ Icc (-45 / 10 : ℝ) 1)
    (hy : y ∈ Icc (-2 : ℝ) (-1)) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    let x' := x + (1 / 1000 : ℝ) * (gx - 6 * (x - 1))
    let y' := y + (1 / 1000 : ℝ) * (gy - 6 * (y + 1))
    x' ∈ Icc (-45 / 10 : ℝ) 1 ∧ y' ∈ Icc (-2 : ℝ) (-1) ∧
      y' + 2 ≤ (87 / 100 : ℝ) * (y + 2) + 63 / 10000 := by
  have he1_lt : Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) < 1 / 7600 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt exp_neg_nine_lt
    have hysq : (9 : ℝ) ≤ (y - 2) ^ 2 := by nlinarith [hy.2]
    nlinarith [sq_nonneg (x - 6)]
  have he2_le : Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x + 6), sq_nonneg (y + 2)])
  have he2_ge : (1 : ℝ) / 8 < Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) := by
    refine exp_neg_two_gt.trans_le (Real.exp_le_exp.mpr ?_)
    have hxsq : (x + 6) ^ 2 ≤ 49 := by nlinarith [hx.1, hx.2]
    have hysq : (y + 2) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    linarith
  exact ce_z2_step_alg hx.1 hx.2 hy.1 hy.2 (Real.exp_pos _) he1_lt he2_ge he2_le

private lemma ce_z2_succ_coords (k : ℕ) :
    let x := discretePA ceGrad 3 (1 / 1000) k ceZhat₂ 0
    let y := discretePA ceGrad 3 (1 / 1000) k ceZhat₂ 1
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    discretePA ceGrad 3 (1 / 1000) (k + 1) ceZhat₂ 0 =
        x + (1 / 1000 : ℝ) * (gx - 6 * (x - 1)) ∧
      discretePA ceGrad 3 (1 / 1000) (k + 1) ceZhat₂ 1 =
        y + (1 / 1000 : ℝ) * (gy - 6 * (y + 1)) := by
  simp only [discretePA_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    ceGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ceZhat₂]
  constructor <;> ring

private lemma ce_z2_box : ∀ k : ℕ,
    discretePA ceGrad 3 (1 / 1000) k ceZhat₂ 0 ∈ Icc (-45 / 10 : ℝ) 1 ∧
      discretePA ceGrad 3 (1 / 1000) k ceZhat₂ 1 ∈ Icc (-2 : ℝ) (-1) := by
  intro k
  induction k with
  | zero => simp [ceZhat₂]; norm_num
  | succ k ih =>
    have hb := ce_z2_step_bounds ih.1 ih.2
    obtain ⟨hc0, hc1⟩ := ce_z2_succ_coords k
    rw [hc0, hc1]
    exact ⟨hb.1, hb.2.1⟩

private lemma ce_z2_y_upper : ∀ k : ℕ, 50 ≤ k →
    discretePA ceGrad 3 (1 / 1000) k ceZhat₂ 1 ≤ (-195 / 100 : ℝ) := by
  have hrate : ∀ k : ℕ, discretePA ceGrad 3 (1 / 1000) k ceZhat₂ 1 + 2 ≤
      (87 / 100 : ℝ) ^ k * (1 - 63 / 1300) + 63 / 1300 := by
    intro k
    induction k with
    | zero => simp [ceZhat₂]; norm_num
    | succ k ih =>
      have hbox := ce_z2_box k
      have hb := (ce_z2_step_bounds hbox.1 hbox.2).2.2
      rw [← (ce_z2_succ_coords k).2] at hb
      calc discretePA ceGrad 3 (1 / 1000) (k + 1) ceZhat₂ 1 + 2
          ≤ (87 / 100 : ℝ) * ((87 / 100 : ℝ) ^ k * (1 - 63 / 1300) + 63 / 1300) +
              63 / 10000 := by linarith
        _ = (87 / 100 : ℝ) ^ (k + 1) * (1 - 63 / 1300) + 63 / 1300 := by
            rw [pow_succ']; ring
  intro k hk
  have hpow50 : (87 / 100 : ℝ) ^ k ≤ (87 / 100 : ℝ) ^ 50 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hpow5 : (87 / 100 : ℝ) ^ 5 ≤ 1 / 2 := by norm_num
  have hpow_ub : (87 / 100 : ℝ) ^ 50 ≤ 1 / 1024 := by
    calc (87 / 100 : ℝ) ^ 50 = ((87 / 100 : ℝ) ^ 5) ^ 10 := by ring
      _ ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) hpow5 10
      _ = 1 / 1024 := by norm_num
  have h1 := hrate k
  have h2 : (87 / 100 : ℝ) ^ k * (1 - 63 / 1300) + 63 / 1300 ≤ 5 / 100 := by
    nlinarith [hpow50.trans hpow_ub]
  linarith

private lemma ce_z2_x_step {x y : ℝ} (hx : x ∈ Icc (-45 / 10 : ℝ) 1)
    (hy : y ∈ Icc (-2 : ℝ) (-195 / 100)) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let x' := x + (1 / 1000 : ℝ) * (gx - 6 * (x - 1))
    (-355 / 100 ≤ x → x' ≤ x - 1 / 1000) ∧ x' ≤ x + 34 / 1000 := by
  dsimp only
  have he1_lt : Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) < 1 / 7600 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt exp_neg_nine_lt
    have hysq : (9 : ℝ) ≤ (y - 2) ^ 2 := by nlinarith [hy.2]
    nlinarith [sq_nonneg (x - 6)]
  have he1_term :
      200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) ≤ 1 / 100 := by
    nlinarith [hx.1, hx.2, he1_lt]
  have hup : x + (1 / 1000 : ℝ) *
      (200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) +
        500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) -
        6 * (x - 1)) ≤ x + 34 / 1000 := by
    nlinarith [hx.1, Real.exp_pos (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)), he1_term]
  refine ⟨fun hx_ge ↦ ?_, hup⟩
  have hy_sq : (y + 2) ^ 2 ≤ 1 / 400 := by nlinarith [hy.1, hy.2]
  have he2_ge_of : ∀ w_ub : ℝ, (x + 6) ^ 2 / 64 + 1 / 400 ≤ w_ub → w_ub ≤ 4 →
      (1 - w_ub / 4) ^ 4 ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) :=
    fun w_ub hw_le hw4 ↦ (exp_neg_ge_pow4 hw4).trans (Real.exp_le_exp.mpr (by linarith))
  have hdrift : 200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) +
      500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) - 6 * (x - 1) ≤
      -1 := by
    rcases le_or_gt x (-2) with h_a | h_a
    · have he2 := he2_ge_of (26 / 100) (by nlinarith [hx_ge, h_a]) (by norm_num)
      have hlb : (76 / 100 : ℝ) ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) :=
        le_trans (by norm_num) he2
      have hm : 500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) ≤
          500 * (76 / 100 : ℝ) * (-(x + 6) / 32) := by
        nlinarith [hx_ge, hlb]
      linarith [hx_ge, he1_term, hm]
    · have he2 := he2_ge_of (77 / 100) (by nlinarith [h_a, hx.2]) (by norm_num)
      have hlb : (42 / 100 : ℝ) ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) :=
        le_trans (by norm_num) he2
      have hm : 500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) ≤
          500 * (42 / 100 : ℝ) * (-(x + 6) / 32) := by
        nlinarith [h_a, hlb]
      linarith [h_a, he1_term, hm]
  linarith

private lemma ce_z2_x_upper :
    discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂ 0 ≤ (-351 / 100 : ℝ) := by
  have hramp : ∀ m : ℕ, discretePA ceGrad 3 (1 / 1000) (50 + m) ceZhat₂ 0 ≤ -351 / 100 ∨
      discretePA ceGrad 3 (1 / 1000) (50 + m) ceZhat₂ 0 ≤ 1 - (1 / 1000 : ℝ) * m := by
    intro m
    induction m with
    | zero =>
      right
      have h := (ce_z2_box 50).1.2
      rw [Nat.add_zero, Nat.cast_zero, mul_zero, sub_zero]
      exact h
    | succ m ih =>
      have hbox := ce_z2_box (50 + m)
      have hy : discretePA ceGrad 3 (1 / 1000) (50 + m) ceZhat₂ 1 ∈ Icc (-2 : ℝ) (-195 / 100) :=
        ⟨hbox.2.1, ce_z2_y_upper (50 + m) (by omega)⟩
      have hst := ce_z2_x_step hbox.1 hy
      have hc := (ce_z2_succ_coords (50 + m)).1
      rw [show 50 + (m + 1) = (50 + m) + 1 by omega, hc]
      rcases le_or_gt (-355 / 100) (discretePA ceGrad 3 (1 / 1000) (50 + m) ceZhat₂ 0) with
        hle | hlt
      · have hdec := hst.1 hle
        rcases ih with h_l | h_r
        · left; linarith
        · right; push_cast; linarith
      · left; linarith [hst.2]
  have h8000 : (8000 : ℕ) = 50 + 7950 := by norm_num
  rw [h8000]
  rcases hramp 7950 with h_l | h_r
  · exact h_l
  · have hle : 1 - (1 / 1000 : ℝ) * ((7950 : ℕ) : ℝ) ≤ -351 / 100 := by norm_num
    exact h_r.trans hle

/-- Strict inner-product monotonicity violation: for `lam = 3`,
`η = 1 / 1000`, `t = 8000`, `ceZhat₁ = (-1, 1)`, and `ceZhat₂ = (1, -1)`,
`⟪T(zhat₁) - T(zhat₂), zhat₁ - zhat₂⟫ < 0`. -/
theorem ce_discretePA_inner_lt_zero :
    ⟪discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₁ -
        discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂,
      ceZhat₁ - ceZhat₂⟫ < 0 := by
  have hx1 := ce_z1_x_lower
  have hy1 := (ce_z1_box 8000).2.2
  have hx2 := ce_z2_x_upper
  have hy2 := (ce_z2_box 8000).2.1
  have hz10 : ceZhat₁ 0 = -1 := by simp [ceZhat₁]
  have hz11 : ceZhat₁ 1 = 1 := by simp [ceZhat₁]
  have hz20 : ceZhat₂ 0 = 1 := by simp [ceZhat₂]
  have hz21 : ceZhat₂ 1 = -1 := by simp [ceZhat₂]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  rw [hz10, hz11, hz20, hz21]
  linarith

private lemma not_isCyclicallyMonotoneMap_of_two_inner_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → E} {a b : E} (h : ⟪T a - T b, a - b⟫ < 0) :
    ¬ IsCyclicallyMonotoneMap T := by
  rw [isCyclicallyMonotoneMap_iff_inner]
  intro hcm
  have h2 := hcm 2 ![a, b] (Equiv.swap 0 1)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
  have heq : ⟪T b - T a, a⟫ + ⟪T a - T b, b⟫ = -⟪T a - T b, a - b⟫ := by
    rw [show T b - T a = -(T a - T b) by abel, inner_neg_left, inner_sub_right]
    ring
  rw [heq] at h2
  exact not_lt_of_ge (neg_nonpos.mp h2) h

/-- Counterexample in dimension two:
`discretePA ceGrad 3 (1 / 1000) 8000` is not cyclically monotone. -/
theorem ce_discretePA_not_isCyclicallyMonotoneMap :
    ¬ IsCyclicallyMonotoneMap (discretePA ceGrad 3 (1 / 1000) 8000) :=
  not_isCyclicallyMonotoneMap_of_two_inner_neg ce_discretePA_inner_lt_zero

end Papers.arxiv_2609_31363

end
