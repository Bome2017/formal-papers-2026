module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2604_01402.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Shooting ODE Initial-Value System on `[0, 1]`

This module constructs the unique global-on-`[0, 1]` solution `(shootY, shootW)` of the
parameterized second-order shooting ODE system `(eq: parameterized Y_k)` and its integrated
representation `(eq: W_k with integral)` from Appendix A of Bowen Xie and Yijin Gao,
*Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`),
in the bounded-price regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`, under standard Lean axioms.

Truncating the nonlinear drift `extF γ (min w M)` makes the first-order system globally Lipschitz
on `[0, 1] × ℝ²` so `ODE.nonautFlow` produces a unique global flow; an a priori energy bound
using `0 ≤ w * extF γ (min w M)` eliminates the truncation uniformly on compact `k`-intervals,
yielding uniqueness, integral equations, second-order derivatives on `(0, 1]`, and local
Lipschitz dependence on the shooting parameter `k`.

## Main declarations

* `shootInitY`, `shootBound`, `shootEnergyConst`: initial height `K_k` and truncation-free bound.
* `shootPair`, `shootY`, `shootW`, `shootWDeriv`: solution `(Y_k, W_k)` and RHS derivative `W_k'`.
* `hasDerivWithinAt_shootY`, `hasDerivAt_shootY`, `hasDerivWithinAt_shootW`, `hasDerivAt_shootW`:
  first-order ODE identities on `[0, 1]` and `(0, 1)`.
* `shootY_eq_integral`, `shootW_integral_eq`: integrated representation `(eq: W_k with integral)`.
* `hasDerivWithinAt_shootWDeriv`, `hasDerivAt_shootWDeriv`: second-order ODE
  `(eq: W_k second order)` on `(0, 1]` and `(0, 1)`.
* `shootPair_unique`, `dist_shootPair_le`: uniqueness and local Lipschitz dependence on `k`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Appendix A:
  `(eq: parameterized Y_k)`, `(eq: W_k with integral)`, `(eq: W_k second order)`.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_01402

section ShootingSystem

/-- Initial value `K_k = (1 / α) * ((σ^2 / 2) * k + (γ - 1) * extF γ C_L)` at `x = 0`. -/
def shootInitY (σ γ α C_L k : ℝ) : ℝ :=
  (1 / α) * ((σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L)

/-- Unfolding identity for `shootInitY`. -/
theorem shootInitY_def (σ γ α C_L k : ℝ) :
    shootInitY σ γ α C_L k = (1 / α) * ((σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L) := rfl

/-- Linear difference identity `K_{k₁} - K_{k₂} = (σ^2 / (2 * α)) * (k₁ - k₂)`. -/
theorem shootInitY_sub (σ γ α C_L k₁ k₂ : ℝ) :
    shootInitY σ γ α C_L k₁ - shootInitY σ γ α C_L k₂ = σ ^ 2 / (2 * α) * (k₁ - k₂) := by
  rw [shootInitY_def, shootInitY_def]; ring

/-- Energy Grönwall constant `C_E = 1 + (4 / σ^2) * (δ + a₀ * p₀^(1 - a₁) + α)`. -/
def shootEnergyConst (σ δ a₀ a₁ p₀ α : ℝ) : ℝ :=
  1 + (4 / σ ^ 2) * (δ + a₀ * p₀ ^ (1 - a₁) + α)

/-- Unfolding identity for `shootEnergyConst`. -/
theorem shootEnergyConst_def (σ δ a₀ a₁ p₀ α : ℝ) :
    shootEnergyConst σ δ a₀ a₁ p₀ α = 1 + (4 / σ ^ 2) * (δ + a₀ * p₀ ^ (1 - a₁) + α) := rfl

/-- A priori energy threshold eliminating the truncation `min w M` on `[0, 1]`. -/
def shootBound (σ γ δ a₀ a₁ p₀ α C_L k : ℝ) : ℝ :=
  Real.sqrt (((shootInitY σ γ α C_L k) ^ 2 + C_L ^ 2 + 1) *
    Real.exp (shootEnergyConst σ δ a₀ a₁ p₀ α)) + 1

/-- Unfolding identity for `shootBound`. -/
theorem shootBound_def (σ γ δ a₀ a₁ p₀ α C_L k : ℝ) :
    shootBound σ γ δ a₀ a₁ p₀ α C_L k =
      Real.sqrt (((shootInitY σ γ α C_L k) ^ 2 + C_L ^ 2 + 1) *
        Real.exp (shootEnergyConst σ δ a₀ a₁ p₀ α)) + 1 := rfl

/-- `shootBound` is always at least `1`. -/
theorem one_le_shootBound (σ γ δ a₀ a₁ p₀ α C_L k : ℝ) :
    1 ≤ shootBound σ γ δ a₀ a₁ p₀ α C_L k := by
  rw [shootBound_def]; linarith [Real.sqrt_nonneg (((shootInitY σ γ α C_L k) ^ 2 + C_L ^ 2 + 1) *
    Real.exp (shootEnergyConst σ δ a₀ a₁ p₀ α))]

/-- `shootBound` is strictly positive. -/
theorem shootBound_pos (σ γ δ a₀ a₁ p₀ α C_L k : ℝ) :
    0 < shootBound σ γ δ a₀ a₁ p₀ α C_L k :=
  lt_of_lt_of_le zero_lt_one (one_le_shootBound σ γ δ a₀ a₁ p₀ α C_L k)

/-- Clamped truncated first-order vector field for `(Y_k, W_k)` on `ℝ × ℝ`. -/
def shootTruncField (σ γ δ a₀ a₁ a₂ cᵥ α p₀ M : ℝ) (x : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let s : ℝ := (Set.projIcc 0 1 zero_le_one x : ℝ)
  (z.2, (2 / σ ^ 2) * ((1 - γ) * (1 - s) ^ (γ / (γ - 1)) * extF γ (min z.2 M) +
    δ * s * z.2 - extG a₀ a₁ a₂ cᵥ p₀ s + α * z.1))

/-- Explicit second-coordinate RHS `W_k'(x)` evaluated at `(x, y, w)`. -/
def shootRHS (σ γ δ a₀ a₁ a₂ cᵥ α p₀ x y w : ℝ) : ℝ :=
  (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ w +
    δ * x * w - extG a₀ a₁ a₂ cᵥ p₀ x + α * y)

/-- Unfolding identity for `shootRHS`. -/
theorem shootRHS_def (σ γ δ a₀ a₁ a₂ cᵥ α p₀ x y w : ℝ) :
    shootRHS σ γ δ a₀ a₁ a₂ cᵥ α p₀ x y w =
      (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ w +
        δ * x * w - extG a₀ a₁ a₂ cᵥ p₀ x + α * y) := rfl

private lemma shootTruncField_eq_rhs {σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (z : ℝ × ℝ) (hz : z.2 ≤ M) :
    shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x z =
      (z.2, shootRHS σ γ δ a₀ a₁ a₂ cᵥ α p₀ x z.1 z.2) := by
  dsimp only [shootTruncField]
  rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx), min_eq_left hz, shootRHS_def]

private lemma extG_eq_zero_at_zero {a₀ a₁ a₂ cᵥ p₀ : ℝ} (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) :
    extG a₀ a₁ a₂ cᵥ p₀ 0 = 0 := by
  rw [extG_of_le_one ha₁_le, Real.zero_rpow ha₂.ne', mul_zero]

private lemma continuous_projIcc01 :
    Continuous (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) :=
  continuous_subtype_val.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)

private lemma continuousOn_shootTruncField {σ γ δ a₀ a₁ a₂ cᵥ α p₀ M : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) :
    ContinuousOn (Function.uncurry (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M))
      (Icc 0 1 ×ˢ univ) := by
  have hs : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (Set.projIcc 0 1 zero_le_one p.1 : ℝ)) :=
    continuous_projIcc01.comp continuous_fst
  have h1s : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      (1 - (Set.projIcc 0 1 zero_le_one p.1 : ℝ)) ^ (γ / (γ - 1))) :=
    (continuous_const.sub hs).rpow_const fun p ↦
      Or.inr (div_pos (by linarith) (sub_pos.mpr hγ)).le
  have hF : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ extF γ (min p.2.2 M)) :=
    (continuous_extF hγ).comp ((continuous_snd.comp continuous_snd).min continuous_const)
  have hG : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      extG a₀ a₁ a₂ cᵥ p₀ (Set.projIcc 0 1 zero_le_one p.1 : ℝ)) :=
    (continuousOn_extG_of_le_one ha₁_le ha₂).comp_continuous hs fun p ↦
      (Set.projIcc 0 1 zero_le_one p.1).2.1
  have hc1 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hc2 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      (2 / σ ^ 2) * ((1 - γ) * (1 - (Set.projIcc 0 1 zero_le_one p.1 : ℝ)) ^ (γ / (γ - 1)) *
        extF γ (min p.2.2 M) +
        δ * (Set.projIcc 0 1 zero_le_one p.1 : ℝ) * p.2.2 -
        extG a₀ a₁ a₂ cᵥ p₀ (Set.projIcc 0 1 zero_le_one p.1 : ℝ) + α * p.2.1)) :=
    continuous_const.mul ((((continuous_const.mul h1s).mul hF).add
      ((continuous_const.mul hs).mul hc1)).sub hG |>.add
      (continuous_const.mul (continuous_fst.comp continuous_snd)))
  exact (hc1.prodMk hc2).continuousOn

private lemma hasDerivWithinAt_prod_fst {y w : ℝ → ℝ} {s : Set ℝ} {x v₁ v₂ : ℝ}
    (h : HasDerivWithinAt (fun t ↦ (y t, w t)) (v₁, v₂) s x) :
    HasDerivWithinAt y v₁ s x := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt x h
  refine hfst.hasDerivWithinAt.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]

private lemma hasDerivWithinAt_prod_snd {y w : ℝ → ℝ} {s : Set ℝ} {x v₁ v₂ : ℝ}
    (h : HasDerivWithinAt (fun t ↦ (y t, w t)) (v₁, v₂) s x) :
    HasDerivWithinAt w v₂ s x := by
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt x h
  refine hsnd.hasDerivWithinAt.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]

private lemma hasDerivAt_prod_fst {y w : ℝ → ℝ} {x v₁ v₂ : ℝ}
    (h : HasDerivAt (fun t ↦ (y t, w t)) (v₁, v₂) x) :
    HasDerivAt y v₁ x :=
  (hasDerivWithinAt_prod_fst h.hasDerivWithinAt).hasDerivAt Filter.univ_mem

private lemma hasDerivAt_prod_snd {y w : ℝ → ℝ} {x v₁ v₂ : ℝ}
    (h : HasDerivAt (fun t ↦ (y t, w t)) (v₁, v₂) x) :
    HasDerivAt w v₂ x :=
  (hasDerivWithinAt_prod_snd h.hasDerivWithinAt).hasDerivAt Filter.univ_mem

private lemma lipschitz_shootTruncField {σ γ δ a₀ a₁ a₂ cᵥ α p₀ M : ℝ}
    (hγ : 1 < γ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ z₁ z₂ : ℝ × ℝ,
      ‖shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x z₁ -
        shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  let L_F : ℝ := (γ / (γ - 1)) * M ^ (1 / (γ - 1))
  have hLF_nn : 0 ≤ L_F := mul_nonneg (div_nonneg (by linarith) (sub_nonneg.mpr hγ.le))
    (Real.rpow_nonneg hM _)
  have hF_lip (w₁ w₂ : ℝ) : |extF γ (min w₁ M) - extF γ (min w₂ M)| ≤ L_F * |w₁ - w₂| := by
    have hdiff : ∀ w : ℝ, HasDerivAt (extF γ) (extFDeriv γ w) w := hasDerivAt_extF hγ
    have hderiv_bd (w : ℝ) (hw : w ≤ M) : ‖extFDeriv γ w‖ ≤ L_F := by
      rw [Real.norm_eq_abs, abs_of_nonneg (extFDeriv_nonneg hγ w)]
      rcases lt_or_ge w 0 with hneg | hnn
      · rw [extFDeriv_of_neg hneg]; exact hLF_nn
      · rw [extFDeriv_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hnn hw (div_pos one_pos (sub_pos.mpr hγ)).le)
          (div_nonneg (by linarith) (sub_nonneg.mpr hγ.le))
    have h1 : |extF γ (min w₁ M) - extF γ (min w₂ M)| ≤ L_F * |min w₁ M - min w₂ M| := by
      simpa only [← Real.norm_eq_abs] using
        (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ (hdiff w).differentiableAt)
          (fun w hw ↦ by rw [deriv_extF hγ]; exact hderiv_bd w hw)
          (min_le_right w₂ M) (min_le_right w₁ M)
    have hmin : |min w₁ M - min w₂ M| ≤ |w₁ - w₂| := by
      rw [abs_le]; constructor <;>
        rcases le_total w₁ M with h1 | h1 <;> rcases le_total w₂ M with h2 | h2 <;>
        simp [h1, h2] <;>
        linarith [neg_abs_le (w₁ - w₂), le_abs_self (w₁ - w₂)]
    exact h1.trans (mul_le_mul_of_nonneg_left hmin hLF_nn)
  let K : ℝ := max 1 ((2 / σ ^ 2) * ((γ - 1) * L_F + |δ| + |α|))
  refine ⟨K, le_trans zero_le_one (le_max_left _ _), fun x hx z₁ z₂ ↦ ?_⟩
  dsimp only [shootTruncField]
  rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)]
  have h1 : |z₁.2 - z₂.2| ≤ K * ‖z₁ - z₂‖ :=
    (le_max_right |z₁.1 - z₂.1| |z₁.2 - z₂.2|).trans
      (le_mul_of_one_le_left (norm_nonneg (z₁ - z₂)) (le_max_left _ _))
  have h2 : |(2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min z₁.2 M) +
      δ * x * z₁.2 - extG a₀ a₁ a₂ cᵥ p₀ x + α * z₁.1) -
      (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min z₂.2 M) +
      δ * x * z₂.2 - extG a₀ a₁ a₂ cᵥ p₀ x + α * z₂.1)| ≤ K * ‖z₁ - z₂‖ := by
    have hdiff_eq : (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min z₁.2 M) +
        δ * x * z₁.2 - extG a₀ a₁ a₂ cᵥ p₀ x + α * z₁.1) -
        (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min z₂.2 M) +
        δ * x * z₂.2 - extG a₀ a₁ a₂ cᵥ p₀ x + α * z₂.1) =
        (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
          (extF γ (min z₁.2 M) - extF γ (min z₂.2 M)) +
          δ * x * (z₁.2 - z₂.2) + α * (z₁.1 - z₂.1)) := by ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / σ ^ 2)]
    have ht1 : |(1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
        (extF γ (min z₁.2 M) - extF γ (min z₂.2 M))| ≤ (γ - 1) * L_F * ‖z₁ - z₂‖ := by
      have h1x : (1 - x) ^ (γ / (γ - 1)) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hx.2) (by linarith [hx.1]) (by positivity)
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _),
        show |1 - γ| = γ - 1 from abs_of_neg (by linarith) |>.trans (by ring)]
      calc
        (γ - 1) * (1 - x) ^ (γ / (γ - 1)) * |extF γ (min z₁.2 M) - extF γ (min z₂.2 M)|
            ≤ (γ - 1) * 1 * (L_F * |z₁.2 - z₂.2|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1x (sub_pos.mpr hγ).le)
                (hF_lip z₁.2 z₂.2) (abs_nonneg _)
                (mul_nonneg (sub_pos.mpr hγ).le zero_le_one)
        _ = ((γ - 1) * L_F) * |z₁.2 - z₂.2| := by rw [mul_one]; dsimp only [L_F]; ring
        _ ≤ (γ - 1) * L_F * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _)
              (mul_nonneg (sub_pos.mpr hγ).le hLF_nn)
    have ht2 : |δ * x * (z₁.2 - z₂.2)| ≤ |δ| * ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
      calc
        |δ| * x * |z₁.2 - z₂.2| ≤ |δ| * 1 * ‖z₁ - z₂‖ := by
          gcongr
          · exact hx.2
          · exact le_max_right _ _
        _ = |δ| * ‖z₁ - z₂‖ := by rw [mul_one]
    have ht3 : |α * (z₁.1 - z₂.1)| ≤ |α| * ‖z₁ - z₂‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg α)
    have hsum : |(1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
        (extF γ (min z₁.2 M) - extF γ (min z₂.2 M)) +
        δ * x * (z₁.2 - z₂.2) + α * (z₁.1 - z₂.1)| ≤
        ((γ - 1) * L_F + |δ| + |α|) * ‖z₁ - z₂‖ := by
      calc
        _ ≤ |(1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
              (extF γ (min z₁.2 M) - extF γ (min z₂.2 M)) + δ * x * (z₁.2 - z₂.2)| +
            |α * (z₁.1 - z₂.1)| := abs_add_le _ _
        _ ≤ (|(1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
              (extF γ (min z₁.2 M) - extF γ (min z₂.2 M))| + |δ * x * (z₁.2 - z₂.2)|) +
            |α * (z₁.1 - z₂.1)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by linarith [ht1, ht2, ht3]
    calc
      (2 / σ ^ 2) * |(1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
          (extF γ (min z₁.2 M) - extF γ (min z₂.2 M)) +
          δ * x * (z₁.2 - z₂.2) + α * (z₁.1 - z₂.1)|
          ≤ (2 / σ ^ 2) * (((γ - 1) * L_F + |δ| + |α|) * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ K * ‖z₁ - z₂‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact max_le h1 h2

private lemma energy_bound_shootTrunc {σ γ δ a₀ a₁ a₂ cᵥ α p₀ C_L k M : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {y w : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 1)) (hw_cont : ContinuousOn w (Icc 0 1))
    (hy0 : y 0 = shootInitY σ γ α C_L k) (hw0 : w 0 = C_L)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (y t, w t))
        (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x (y x, w x)) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, |w x| < shootBound σ γ δ a₀ a₁ p₀ α C_L k := by
  let C_E : ℝ := shootEnergyConst σ δ a₀ a₁ p₀ α
  let H : ℝ → ℝ := fun x ↦ (y x) ^ 2 + (w x) ^ 2 + 1
  let G_fun : ℝ → ℝ := fun x ↦ H x * Real.exp (-C_E * x)
  have hp₀_pos : 0 < p₀ := hcᵥ.trans_le hp₀
  have hG_max : ∀ x ∈ Icc (0 : ℝ) 1, |extG a₀ a₁ a₂ cᵥ p₀ x| ≤ a₀ * p₀ ^ (1 - a₁) := fun x hx ↦ by
    rw [abs_of_nonneg (extG_nonneg_of_le_one ha₀.le ha₁_le hcᵥ.le hp₀ hx)]
    exact extG_le_of_le_one ha₀.le ha₁_le ha₂.le hcᵥ.le hp₀_pos hx
  have hGfun_cont : ContinuousOn G_fun (Icc 0 1) :=
    (((hy_cont.pow 2).add (hw_cont.pow 2)).add continuousOn_const).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hGfun_anti : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt G_fun d x ∧ d ≤ 0 := by
    intro x hx
    have hpair := hderiv x hx
    have hy' : HasDerivAt y (w x) x := by
      simpa [shootTruncField] using hasDerivAt_prod_fst hpair
    have hw' : HasDerivAt w ((2 / σ ^ 2) *
        ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min (w x) M) +
          δ * x * w x - extG a₀ a₁ a₂ cᵥ p₀ x + α * y x)) x := by
      have hsnd := hasDerivAt_prod_snd hpair
      dsimp only [shootTruncField] at hsnd
      rwa [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx))] at hsnd
    let H' : ℝ := 2 * y x * w x + 2 * w x * ((2 / σ ^ 2) *
        ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min (w x) M) +
          δ * x * w x - extG a₀ a₁ a₂ cᵥ p₀ x + α * y x))
    have hH' : HasDerivAt H H' x := by
      have hsq1 : HasDerivAt (fun t ↦ y t ^ 2) (2 * y x * w x) x :=
        ((hasDerivAt_pow 2 (y x)).comp x hy').congr_deriv (by norm_num)
      have hsq2 : HasDerivAt (fun t ↦ w t ^ 2) (2 * w x * ((2 / σ ^ 2) *
          ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) * extF γ (min (w x) M) +
            δ * x * w x - extG a₀ a₁ a₂ cᵥ p₀ x + α * y x))) x :=
        ((hasDerivAt_pow 2 (w x)).comp x hw').congr_deriv (by norm_num)
      exact (hsq1.add hsq2).add_const 1
    have hexp' : HasDerivAt (fun t : ℝ ↦ Real.exp (-C_E * t)) (-C_E * Real.exp (-C_E * x)) x :=
      (((hasDerivAt_id x).const_mul (-C_E)).exp).congr_deriv (by simp only [id_eq]; ring)
    have hG' : HasDerivAt G_fun ((H' - C_E * H x) * Real.exp (-C_E * x)) x :=
      (hH'.mul hexp').congr_deriv (by dsimp only [H]; ring)
    refine ⟨(H' - C_E * H x) * Real.exp (-C_E * x), hG',
      mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le⟩
    have hnl : w x * extF γ (min (w x) M) ≥ 0 := by
      rcases le_total 0 (w x) with hw | hw
      · exact mul_nonneg hw (extF_nonneg γ _)
      · rcases eq_or_lt_of_le hw with h0 | hlt
        · rw [h0, zero_mul]
        · rw [extF_of_neg (lt_of_le_of_lt (min_le_left _ _) hlt), mul_zero]
    have hnl_term : (4 / σ ^ 2) * (1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
        (w x * extF γ (min (w x) M)) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hnl
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg σ)) (by linarith))
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    have h1 : 2 * y x * w x ≤ (y x) ^ 2 + (w x) ^ 2 := by nlinarith [sq_nonneg (y x - w x)]
    have h2 : (4 / σ ^ 2) * δ * x * (w x) ^ 2 ≤ (4 / σ ^ 2) * δ * H x := by
      have hwx : x * (w x) ^ 2 ≤ H x := by
        have hx1 : (w x) ^ 2 ≤ H x := by dsimp only [H]; linarith [sq_nonneg (y x)]
        calc
          x * (w x) ^ 2 ≤ 1 * (w x) ^ 2 := mul_le_mul_of_nonneg_right hx.2.le (sq_nonneg _)
          _ = (w x) ^ 2 := one_mul _
          _ ≤ H x := hx1
      rw [mul_assoc ((4 / σ ^ 2) * δ) x (w x ^ 2)]
      exact mul_le_mul_of_nonneg_left hwx
        (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg σ)) hδ)
    have h3 : -(4 / σ ^ 2) * w x * extG a₀ a₁ a₂ cᵥ p₀ x ≤
        (4 / σ ^ 2) * (a₀ * p₀ ^ (1 - a₁)) * H x := by
      have hbd1 : -w x * extG a₀ a₁ a₂ cᵥ p₀ x ≤ |w x| * |extG a₀ a₁ a₂ cᵥ p₀ x| := by
        calc
          -w x * extG a₀ a₁ a₂ cᵥ p₀ x ≤ |-w x * extG a₀ a₁ a₂ cᵥ p₀ x| := le_abs_self _
          _ = |w x| * |extG a₀ a₁ a₂ cᵥ p₀ x| := by rw [abs_mul, abs_neg]
      have hwa : |w x| ≤ H x := by
        dsimp only [H]; nlinarith [sq_abs (w x), sq_nonneg (|w x| - 1), sq_nonneg (y x)]
      have hbd2 : |w x| * |extG a₀ a₁ a₂ cᵥ p₀ x| ≤ H x * (a₀ * p₀ ^ (1 - a₁)) :=
        mul_le_mul hwa (hG_max x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
          (by dsimp only [H]; positivity)
      calc
        -(4 / σ ^ 2) * w x * extG a₀ a₁ a₂ cᵥ p₀ x =
            (4 / σ ^ 2) * (-w x * extG a₀ a₁ a₂ cᵥ p₀ x) := by ring
        _ ≤ (4 / σ ^ 2) * (H x * (a₀ * p₀ ^ (1 - a₁))) :=
            mul_le_mul_of_nonneg_left (hbd1.trans hbd2)
              (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg σ))
        _ = (4 / σ ^ 2) * (a₀ * p₀ ^ (1 - a₁)) * H x := by ring
    have h4 : (4 / σ ^ 2) * α * y x * w x ≤ (4 / σ ^ 2) * α * H x := by
      have hyw : y x * w x ≤ H x := by nlinarith [sq_nonneg (y x - w x), sq_nonneg (y x + w x)]
      calc
        (4 / σ ^ 2) * α * y x * w x = (4 / σ ^ 2) * α * (y x * w x) := by ring
        _ ≤ (4 / σ ^ 2) * α * H x :=
            mul_le_mul_of_nonneg_left hyw
              (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg σ)) hα.le)
    have hH'_eq : H' = 2 * y x * w x +
        (4 / σ ^ 2) * (1 - γ) * (1 - x) ^ (γ / (γ - 1)) * (w x * extF γ (min (w x) M)) +
        (4 / σ ^ 2) * δ * x * (w x) ^ 2 + -(4 / σ ^ 2) * w x * extG a₀ a₁ a₂ cᵥ p₀ x +
        (4 / σ ^ 2) * α * y x * w x := by dsimp only [H']; ring
    have hCE_eq : C_E * H x =
        H x + (4 / σ ^ 2) * δ * H x + (4 / σ ^ 2) * (a₀ * p₀ ^ (1 - a₁)) * H x +
          (4 / σ ^ 2) * α * H x := by
      dsimp only [C_E]; rw [shootEnergyConst_def]; ring
    linarith [show (y x) ^ 2 + (w x) ^ 2 ≤ H x from by dsimp only [H]; linarith]
  have hanti : AntitoneOn G_fun (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hGfun_cont
      (fun x hx ↦ (hGfun_anti x (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx)).choose_spec.1
        |>.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        obtain ⟨d, hd, hd0⟩ := hGfun_anti x (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx)
        rwa [hd.deriv])
  intro x hx
  have hle : G_fun x ≤ G_fun 0 := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1
  dsimp only [G_fun, H] at hle
  rw [mul_zero, Real.exp_zero, mul_one, hy0, hw0] at hle
  have hH_le : (y x) ^ 2 + (w x) ^ 2 + 1 ≤
      ((shootInitY σ γ α C_L k) ^ 2 + C_L ^ 2 + 1) * Real.exp C_E := by
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (C_E * x)).le
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hCE_nn : 0 ≤ C_E := by dsimp only [C_E]; rw [shootEnergyConst_def]; positivity
    have hexp_le : Real.exp (C_E * x) ≤ Real.exp C_E :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hCE_nn hx.2)
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hw_sq : |w x| ^ 2 ≤ ((shootInitY σ γ α C_L k) ^ 2 + C_L ^ 2 + 1) * Real.exp C_E := by
    rw [sq_abs]; nlinarith [sq_nonneg (y x)]
  have hsqrt := Real.sqrt_le_sqrt hw_sq
  rw [Real.sqrt_sq (abs_nonneg _)] at hsqrt
  rw [shootBound_def]; linarith

/-- Canonical solution curve `(Y_k(x), W_k(x))` on `[0, 1]` constructed via `ODE.nonautFlow`
with truncation level `M = shootBound σ γ δ a₀ a₁ p₀ α C_L k`. -/
def shootPair (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ) : ℝ → ℝ × ℝ :=
  ODE.nonautFlow
    (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ (shootBound σ γ δ a₀ a₁ p₀ α C_L k))
    0 1 0 (shootInitY σ γ α C_L k, C_L)

/-- First component `Y_k(x)` of the shooting solution on `[0, 1]`. -/
def shootY (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x : ℝ) : ℝ :=
  (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x).1

/-- Second component `W_k(x) = Y_k'(x)` of the shooting solution on `[0, 1]`. -/
def shootW (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x : ℝ) : ℝ :=
  (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x).2

/-- Explicit first-order derivative `W_k'(x)` given by `(eq: parameterized Y_k)`. -/
def shootWDeriv (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x : ℝ) : ℝ :=
  shootRHS σ γ δ a₀ a₁ a₂ cᵥ α p₀ x
    (shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x)

/-- Unfolding identity for `shootY`. -/
theorem shootY_def (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x : ℝ) :
    shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x =
      (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x).1 := rfl

/-- Unfolding identity for `shootW`. -/
theorem shootW_def (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x : ℝ) :
    shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x =
      (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x).2 := rfl

/-- Unfolding identity for `shootWDeriv`. -/
theorem shootWDeriv_def (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x : ℝ) :
    shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x =
      shootRHS σ γ δ a₀ a₁ a₂ cᵥ α p₀ x
        (shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) := rfl

/-- Initial value `Y_k(0) = K_k`. -/
@[simp] theorem shootY_zero (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ) :
    shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 0 = shootInitY σ γ α C_L k := by
  rw [shootY_def, shootPair, ODE.nonautFlow_init _ ⟨le_rfl, zero_le_one⟩]

/-- Initial slope `W_k(0) = C_L`. -/
@[simp] theorem shootW_zero (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ) :
    shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 0 = C_L := by
  rw [shootW_def, shootPair, ODE.nonautFlow_init _ ⟨le_rfl, zero_le_one⟩]

/-- Continuity of `Y_k` on `[0, 1]`. -/
theorem continuousOn_shootY {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) (k : ℝ) :
    ContinuousOn (shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) (Icc 0 1) := by
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀)
    (M := shootBound σ γ δ a₀ a₁ p₀ α C_L k) hγ (shootBound_pos _ _ _ _ _ _ _ _ _).le
  exact continuous_fst.comp_continuousOn
    (ODE.continuousOn_nonautFlow ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip _)

/-- Continuity of `W_k` on `[0, 1]`. -/
theorem continuousOn_shootW {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) (k : ℝ) :
    ContinuousOn (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) (Icc 0 1) := by
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀)
    (M := shootBound σ γ δ a₀ a₁ p₀ α C_L k) hγ (shootBound_pos _ _ _ _ _ _ _ _ _).le
  exact continuous_snd.comp_continuousOn
    (ODE.continuousOn_nonautFlow ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip _)

/-- Strict a priori bound `|W_k(x)| < shootBound ... k` for all `x ∈ [0, 1]`. -/
theorem abs_shootW_lt_shootBound {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x| < shootBound σ γ δ a₀ a₁ p₀ α C_L k := by
  let M := shootBound σ γ δ a₀ a₁ p₀ α C_L k
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀) (M := M) hγ
    (shootBound_pos _ _ _ _ _ _ _ _ _).le
  exact energy_bound_shootTrunc hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    (continuousOn_shootY hγ ha₁_le ha₂ k)
    (continuousOn_shootW hγ ha₁_le ha₂ k) (shootY_zero _ _ _ _ _ _ _ _ _ _ _)
    (shootW_zero _ _ _ _ _ _ _ _ _ _ _) (fun t ht ↦ ODE.hasDerivAt_nonautFlow ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip _ ht) x hx

/-- Within-`[0, 1]` derivative `Y_k'(x) = W_k(x)`. -/
theorem hasDerivWithinAt_shootY {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) (Icc 0 1) x := by
  let M := shootBound σ γ δ a₀ a₁ p₀ α C_L k
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀) (M := M) hγ
    (shootBound_pos _ _ _ _ _ _ _ _ _).le
  exact hasDerivWithinAt_prod_fst (ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, zero_le_one⟩
    (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip _ hx)

/-- Interior derivative `Y_k'(x) = W_k(x)` on `(0, 1)`. -/
theorem hasDerivAt_shootY {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) x :=
  (hasDerivWithinAt_shootY hγ ha₁_le ha₂ (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Within-`[0, 1]` first-order ODE derivative `W_k'(x) = shootWDeriv ... k x`. -/
theorem hasDerivWithinAt_shootW {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      (shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) (Icc 0 1) x := by
  let M := shootBound σ γ δ a₀ a₁ p₀ α C_L k
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀) (M := M) hγ
    (shootBound_pos _ _ _ _ _ _ _ _ _).le
  have hsnd : HasDerivWithinAt (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x
        (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x)).2
      (Icc 0 1) x :=
    hasDerivWithinAt_prod_snd (ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip
      (shootInitY σ γ α C_L k, C_L) hx)
  have hlt : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x ≤ M :=
    (le_abs_self _).trans (abs_shootW_lt_shootBound hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx).le
  have heq := shootTruncField_eq_rhs (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀) (a₁ := a₁)
    (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀) hx _ hlt
  have h2 : (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M x
      (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x)).2 =
      shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x := by
    rw [heq]; rfl
  exact hsnd.congr_deriv h2

/-- Interior derivative `W_k'(x) = shootWDeriv ... k x` on `(0, 1)`. -/
theorem hasDerivAt_shootW {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      (shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) x :=
  (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Continuity of `W_k'` on `[0, 1]`. -/
theorem continuousOn_shootWDeriv {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) (k : ℝ) :
    ContinuousOn (shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) (Icc 0 1) := by
  have heq : shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k = fun x : ℝ ↦
      (2 / σ ^ 2) * ((1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
        extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) +
        δ * x * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x -
        extG a₀ a₁ a₂ cᵥ p₀ x + α * shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) := by
    ext x; rw [shootWDeriv_def, shootRHS_def]
  rw [heq]
  have h1x : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (γ / (γ - 1))) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inr (div_pos (by linarith) (sub_pos.mpr hγ)).le
  have hY := continuousOn_shootY (σ := σ) (δ := δ) (a₀ := a₀) (cᵥ := cᵥ) (α := α)
    (C_L := C_L) (p₀ := p₀) hγ ha₁_le ha₂ k
  have hW := continuousOn_shootW (σ := σ) (δ := δ) (a₀ := a₀) (cᵥ := cᵥ) (α := α)
    (C_L := C_L) (p₀ := p₀) hγ ha₁_le ha₂ k
  have hF : ContinuousOn (fun x ↦ extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x)) (Icc 0 1) :=
    (continuous_extF hγ).comp_continuousOn hW
  have hG : ContinuousOn (extG a₀ a₁ a₂ cᵥ p₀) (Icc 0 1) :=
    (continuousOn_extG_of_le_one ha₁_le ha₂).mono Icc_subset_Ici_self
  exact continuousOn_const.mul
    ((((continuousOn_const.mul h1x).mul hF).add
      ((continuousOn_const.mul continuousOn_id).mul hW)).sub hG |>.add
      (continuousOn_const.mul hY))

/-- Initial second-order condition `W_k'(0) = k`. -/
@[simp] theorem shootWDeriv_zero {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) (hα : 0 < α) (k : ℝ) :
    shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 0 = k := by
  rw [shootWDeriv_def, shootRHS_def, shootY_zero, shootW_zero, shootInitY_def,
    extG_eq_zero_at_zero ha₁_le ha₂]
  simp only [sub_zero, Real.one_rpow, mul_one, mul_zero, zero_mul]
  field_simp [hσ, hα.ne']; ring

/-- Integral identity `Y_k(x) = ∫₀ˣ W_k(s) ds + K_k`. -/
theorem shootY_eq_integral {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x =
      (∫ s in (0 : ℝ)..x, shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k s) +
        shootInitY σ γ α C_L k := by
  have hcont : ContinuousOn (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) (uIcc 0 x) :=
    (continuousOn_shootW hγ ha₁_le ha₂ k).mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((continuousOn_shootY hγ ha₁_le ha₂ k).mono (Icc_subset_Icc_right hx.2))
    (fun t ht ↦ hasDerivAt_shootY hγ ha₁_le ha₂ ⟨ht.1, ht.2.trans_le hx.2⟩)
    hcont.intervalIntegrable
  rw [shootY_zero] at hint; linarith

/-- Integrated shooting identity `(eq: W_k with integral)` on `[0, 1]`. -/
theorem shootW_integral_eq {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (σ ^ 2 / 2) * shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x +
      (γ - 1) * (1 - x) ^ (γ / (γ - 1)) * extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) -
      δ * x * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x + extG a₀ a₁ a₂ cᵥ p₀ x =
      α * (∫ s in (0 : ℝ)..x, shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k s) +
        α * shootInitY σ γ α C_L k := by
  have hy_int := shootY_eq_integral (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀) (a₁ := a₁)
    (a₂ := a₂) (cᵥ := cᵥ) (α := α) (C_L := C_L) (p₀ := p₀) (k := k) hγ ha₁_le ha₂ hx
  rw [shootWDeriv_def, shootRHS_def, hy_int]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]; ring

/-- Second-order ODE identity `(eq: W_k second order)` on `(0, 1]` via within-interval
differentiation of `shootWDeriv`. -/
theorem hasDerivWithinAt_shootWDeriv {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      ((2 / σ ^ 2) * (γ * (1 - x) ^ (1 / (γ - 1)) *
          extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) -
        (γ - 1) * (1 - x) ^ (γ / (γ - 1)) *
          extFDeriv γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) *
          shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x +
        δ * x * shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x -
        extGDeriv a₀ a₁ a₂ cᵥ p₀ x +
        (α + δ) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x))
      (Icc 0 1) x := by
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have h1 : 1 ≤ γ / (γ - 1) := (one_le_div (sub_pos.mpr hγ)).mpr (by linarith)
  have hsub : γ / (γ - 1) - 1 = 1 / (γ - 1) := by field_simp [(sub_pos.mpr hγ).ne']; ring
  have h1x_pow : HasDerivWithinAt (fun t : ℝ ↦ (1 - t) ^ (γ / (γ - 1)))
      (-(γ / (γ - 1)) * (1 - x) ^ (1 / (γ - 1))) (Icc 0 1) x := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hrp := ((Real.hasDerivAt_rpow_const (Or.inr h1)).comp x hcomp).hasDerivWithinAt
      (s := Icc 0 1)
    exact hrp.congr_deriv (by rw [hsub]; ring)
  have hW_d := hasDerivWithinAt_shootW (C_L := C_L) (k := k) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    hx_icc
  have hF_d : HasDerivWithinAt
      (fun t : ℝ ↦ extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k t))
      (extFDeriv γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) *
        shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) (Icc 0 1) x :=
    ((hasDerivAt_extF hγ _).comp_hasDerivWithinAt x hW_d).congr_deriv rfl
  have hprod1 := (h1x_pow.const_mul (1 - γ)).mul hF_d
  have hprod2 := ((hasDerivWithinAt_id x (Icc 0 1)).const_mul δ).mul hW_d
  have hG_d : HasDerivWithinAt (extG a₀ a₁ a₂ cᵥ p₀) (extGDeriv a₀ a₁ a₂ cᵥ p₀ x) (Icc 0 1) x :=
    (hasDerivAt_extG_of_le_one ha₁_le hx.1).hasDerivWithinAt
  have hY_d := (hasDerivWithinAt_shootY (σ := σ) (δ := δ) (a₀ := a₀) (cᵥ := cᵥ) (α := α)
    (C_L := C_L) (p₀ := p₀) (k := k) hγ ha₁_le ha₂ hx_icc).const_mul α
  have htot : HasDerivWithinAt (shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) _ (Icc 0 1) x :=
    ((((hprod1.add hprod2).sub hG_d).add hY_d).const_mul (2 / σ ^ 2)).congr
      (fun t _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, shootWDeriv_def, shootRHS_def])
      (by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, shootWDeriv_def, shootRHS_def])
  refine htot.congr_deriv ?_
  have hfac : (1 - γ) * (-(γ / (γ - 1))) = γ := by field_simp [(sub_pos.mpr hγ).ne']; ring
  simp only [id_eq]
  calc
    (2 / σ ^ 2) *
        ((1 - γ) * (-(γ / (γ - 1)) * (1 - x) ^ (1 / (γ - 1))) *
            extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) +
          (1 - γ) * (1 - x) ^ (γ / (γ - 1)) *
            (extFDeriv γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) *
              shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) +
          (δ * 1 * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x +
            δ * x * shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) -
          extGDeriv a₀ a₁ a₂ cᵥ p₀ x +
          α * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x)
        = (2 / σ ^ 2) * (γ * (1 - x) ^ (1 / (γ - 1)) *
            extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) -
          (γ - 1) * (1 - x) ^ (γ / (γ - 1)) *
            extFDeriv γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) *
            shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x +
          δ * x * shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x -
          extGDeriv a₀ a₁ a₂ cᵥ p₀ x +
          (α + δ) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) := by
            rw [show (1 - γ) * (-(γ / (γ - 1)) * (1 - x) ^ (1 / (γ - 1))) =
              γ * (1 - x) ^ (1 / (γ - 1)) by rw [← mul_assoc, hfac]]
            ring

/-- Interior second-order ODE identity `(eq: W_k second order)` on `(0, 1)`. -/
theorem hasDerivAt_shootWDeriv {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      ((2 / σ ^ 2) * (γ * (1 - x) ^ (1 / (γ - 1)) *
          extF γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) -
        (γ - 1) * (1 - x) ^ (γ / (γ - 1)) *
          extFDeriv γ (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) *
          shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x +
        δ * x * shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x -
        extGDeriv a₀ a₁ a₂ cᵥ p₀ x +
        (α + δ) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x)) x :=
  (hasDerivWithinAt_shootWDeriv hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    (Ioo_subset_Ioc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Uniqueness on `[0, 1]` for any continuous solution `(y, w)` to `(eq: parameterized Y_k)`. -/
theorem shootPair_unique {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {y w : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 1)) (hw_cont : ContinuousOn w (Icc 0 1))
    (hy0 : y 0 = shootInitY σ γ α C_L k) (hw0 : w 0 = C_L)
    (hy' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt y (w x) x)
    (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (shootRHS σ γ δ a₀ a₁ a₂ cᵥ α p₀ x (y x) (w x)) x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (y x, w x) = shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  let M : ℝ := max (max M₀ 0) (shootBound σ γ δ a₀ a₁ p₀ α C_L k)
  have hM_nn : 0 ≤ M := (le_max_right M₀ 0).trans (le_max_left _ _)
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀) (M := M) hγ hM_nn
  have h_eq₁ : EqOn (fun t ↦ (y t, w t))
      (ODE.nonautFlow (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M) 0 1 0
        (shootInitY σ γ α C_L k, C_L)) (Icc 0 1) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip (hy_cont.prodMk hw_cont)
      (by simp [hy0, hw0]) fun t ht ↦ ?_
    have hw_bd : w t ≤ M := by
      have hm := hM₀ t (Ioo_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at hm
      exact ((le_abs_self _).trans hm).trans ((le_max_left M₀ 0).trans (le_max_left _ _))
    rw [shootTruncField_eq_rhs (Ioo_subset_Icc_self ht) _ hw_bd]
    exact (hy' t ht).prodMk (hw' t ht)
  have h_eq₂ : EqOn (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
      (ODE.nonautFlow (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M) 0 1 0
        (shootInitY σ γ α C_L k, C_L)) (Icc 0 1) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip
      ((continuousOn_shootY hγ ha₁_le ha₂ k).prodMk (continuousOn_shootW hγ ha₁_le ha₂ k))
      (Prod.ext (shootY_zero _ _ _ _ _ _ _ _ _ _ _) (shootW_zero _ _ _ _ _ _ _ _ _ _ _))
      fun t ht ↦ ?_
    have hw_bd : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k t ≤ M :=
      ((le_abs_self _).trans
        (abs_shootW_lt_shootBound hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          (Ioo_subset_Icc_self ht)).le).trans (le_max_right _ _)
    rw [shootTruncField_eq_rhs (Ioo_subset_Icc_self ht) _ hw_bd]
    exact (hasDerivAt_shootY hγ ha₁_le ha₂ ht).prodMk
      (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα ht)
  exact (h_eq₁ hx).trans (h_eq₂ hx).symm

/-- Local Lipschitz dependence of `(Y_k(x), W_k(x))` on `k ∈ [-R, R]` uniformly over
`x ∈ [0, 1]`. -/
theorem dist_shootPair_le {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ R : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k₁ ∈ Icc (-R) R, ∀ k₂ ∈ Icc (-R) R, ∀ x ∈ Icc (0 : ℝ) 1,
      dist (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x)
        (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₂ x) ≤ L * |k₁ - k₂| := by
  let K_bd : ℝ := (1 / α) * ((σ ^ 2 / 2) * R + (γ - 1) * |extF γ C_L|)
  let M : ℝ := Real.sqrt ((K_bd ^ 2 + C_L ^ 2 + 1) *
    Real.exp (shootEnergyConst σ δ a₀ a₁ p₀ α)) + 1
  have hM_nn : 0 ≤ M := by linarith [Real.sqrt_nonneg ((K_bd ^ 2 + C_L ^ 2 + 1) *
    Real.exp (shootEnergyConst σ δ a₀ a₁ p₀ α))]
  obtain ⟨K_lip, _, hK_lip⟩ := lipschitz_shootTruncField (σ := σ) (γ := γ) (δ := δ)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (p₀ := p₀) (M := M) hγ hM_nn
  have hM_ge (k : ℝ) (hk : k ∈ Icc (-R) R) :
      shootBound σ γ δ a₀ a₁ p₀ α C_L k ≤ M := by
    have hK_le : |shootInitY σ γ α C_L k| ≤ K_bd := by
      rw [shootInitY_def, abs_mul, abs_of_pos (one_div_pos.mpr hα)]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hα).le
      calc
        |(σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L|
            ≤ |(σ ^ 2 / 2) * k| + |(γ - 1) * extF γ C_L| := abs_add_le _ _
        _ = (σ ^ 2 / 2) * |k| + (γ - 1) * |extF γ C_L| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg σ) zero_le_two),
              abs_of_pos (sub_pos.mpr hγ)]
        _ ≤ (σ ^ 2 / 2) * R + (γ - 1) * |extF γ C_L| := by
            gcongr; exact abs_le.mpr ⟨hk.1, hk.2⟩
    have hsq : (shootInitY σ γ α C_L k) ^ 2 ≤ K_bd ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (shootInitY σ γ α C_L k)]) hK_le
    rw [shootBound_def]; dsimp only [M]
    gcongr
  have hflow_eq (k : ℝ) (hk : k ∈ Icc (-R) R) :
      EqOn (shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k)
        (ODE.nonautFlow (shootTruncField σ γ δ a₀ a₁ a₂ cᵥ α p₀ M) 0 1 0
          (shootInitY σ γ α C_L k, C_L)) (Icc 0 1) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
      (continuousOn_shootTruncField hγ ha₁_le ha₂) hK_lip
      ((continuousOn_shootY hγ ha₁_le ha₂ k).prodMk (continuousOn_shootW hγ ha₁_le ha₂ k))
      (Prod.ext (shootY_zero _ _ _ _ _ _ _ _ _ _ _) (shootW_zero _ _ _ _ _ _ _ _ _ _ _))
      fun t ht ↦ ?_
    have hw_bd : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k t ≤ M :=
      ((le_abs_self _).trans (abs_shootW_lt_shootBound hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
        (Ioo_subset_Icc_self ht)).le).trans (hM_ge k hk)
    rw [shootTruncField_eq_rhs (Ioo_subset_Icc_self ht) _ hw_bd]
    exact (hasDerivAt_shootY hγ ha₁_le ha₂ ht).prodMk
      (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα ht)
  refine ⟨(σ ^ 2 / (2 * α)) * Real.exp (max K_lip 0), by positivity, fun k₁ hk₁ k₂ hk₂ x hx ↦ ?_⟩
  rw [hflow_eq k₁ hk₁ hx, hflow_eq k₂ hk₂ hx]
  have hdist := ODE.dist_nonautFlow_self_le ⟨le_rfl, zero_le_one⟩ hx
    (continuousOn_shootTruncField hγ ha₁_le ha₂)
    (fun t ht x₁ x₂ ↦ (hK_lip t ht x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left K_lip 0) (norm_nonneg _)))
    (shootInitY σ γ α C_L k₁, C_L) (shootInitY σ γ α C_L k₂, C_L)
  have hinit : dist (shootInitY σ γ α C_L k₁, C_L) (shootInitY σ γ α C_L k₂, C_L) =
      (σ ^ 2 / (2 * α)) * |k₁ - k₂| := by
    change max |shootInitY σ γ α C_L k₁ - shootInitY σ γ α C_L k₂| |C_L - C_L| = _
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), shootInitY_sub, abs_mul,
      abs_of_nonneg (by positivity)]
  have hexp : Real.exp (max K_lip 0 * |x - 0|) ≤ Real.exp (max K_lip 0) :=
    Real.exp_le_exp.mpr (by
      rw [sub_zero, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (le_max_right K_lip 0) hx.2)
  calc
    _ ≤ ((σ ^ 2 / (2 * α)) * |k₁ - k₂|) * Real.exp (max K_lip 0 * |x - 0|) := by
          rwa [hinit] at hdist
    _ ≤ ((σ ^ 2 / (2 * α)) * |k₁ - k₂|) * Real.exp (max K_lip 0) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((σ ^ 2 / (2 * α)) * Real.exp (max K_lip 0)) * |k₁ - k₂| := by ring

/-- Continuity of `k ↦ W_k(x)` for any fixed `x ∈ [0, 1]`. -/
theorem continuous_shootW_eval {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Continuous (fun k : ℝ ↦ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) := by
  refine continuous_iff_continuousAt.mpr fun k₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨L, hL_nn, hL_lip⟩ := dist_shootPair_le (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀)
    (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (C_L := C_L) (p₀ := p₀)
    (R := |k₀| + 1) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
  refine ⟨min 1 (ε / (L + 1)), lt_min one_pos (div_pos hε (by positivity)), fun {k} hk ↦ ?_⟩
  rw [Real.dist_eq] at hk ⊢
  have hk_mem : k ∈ Icc (-(|k₀| + 1)) (|k₀| + 1) := by
    have htri := abs_sub_le k k₀ 0
    simp only [sub_zero] at htri
    exact abs_le.mp (htri.trans (add_le_add (hk.le.trans (min_le_left _ _)) le_rfl) |>.trans
      (by linarith))
  have hk0_mem : k₀ ∈ Icc (-(|k₀| + 1)) (|k₀| + 1) :=
    abs_le.mp (by linarith [abs_nonneg k₀])
  have h1 := (le_max_right |shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x -
      shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₀ x|
    |shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x -
      shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₀ x|).trans
    (hL_lip k hk_mem k₀ hk0_mem x hx)
  calc
    |shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x - shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₀ x|
        ≤ L * |k - k₀| := h1
    _ ≤ (L + 1) * |k - k₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_left (hk.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end ShootingSystem

end Papers.arxiv_2604_01402
