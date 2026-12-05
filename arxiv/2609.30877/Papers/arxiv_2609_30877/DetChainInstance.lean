module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_30877.ChainFunctions
public import Papers.arxiv_2609_30877.TridiagonalChain
public import Papers.arxiv_2609_30877.OracleModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Deterministic Two-Block-Per-Link Tridiagonal Hard Instance

Constructs the deterministic tridiagonal minimax hard instance `detHardProblem` realizing
`chainF` through two-block-per-link tridiagonal dual maximization on `TridiagonalChain.lean` and
establishes its exact primal value function and partial gradients under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30877.L0_det`, `Papers.arxiv_2609_30877.lam_det`,
  `Papers.arxiv_2609_30877.T_det`, `Papers.arxiv_2609_30877.K_det`,
  `Papers.arxiv_2609_30877.alpha_det`, `Papers.arxiv_2609_30877.theta_det`,
  `Papers.arxiv_2609_30877.z0_det`, `Papers.arxiv_2609_30877.zLast_det`,
  `Papers.arxiv_2609_30877.gamma_det`, `Papers.arxiv_2609_30877.R_det`,
  `Papers.arxiv_2609_30877.c_det`: parameters for the deterministic two-block-per-link instance.
* `Papers.arxiv_2609_30877.H_det`, `Papers.arxiv_2609_30877.blockTridiagOp`,
  `Papers.arxiv_2609_30877.couplingTerm_det`, `Papers.arxiv_2609_30877.detHardProblem`:
  separable primal correction, block-tridiagonal operator, coupling, and `MinimaxProblem`.
* `Papers.arxiv_2609_30877.primalFun_detHardProblem`: exact primal value function identity.
* `Papers.arxiv_2609_30877.gradX_det`, `Papers.arxiv_2609_30877.gradY_det`,
  `Papers.arxiv_2609_30877.hasGradientAt_detHardProblem_fst`,
  `Papers.arxiv_2609_30877.gradX_detHardProblem_eq`,
  `Papers.arxiv_2609_30877.gradY_detHardProblem_eq`,
  `Papers.arxiv_2609_30877.sqrt_exp_one_lt`: explicit partial gradients and numerical bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. Deterministic Hard-Instance Parameters and Fundamental-Solution Bounds -/

section Parameters

/-- Scaled smoothness constant `L₀ = L / 370`. -/
def L0_det (L : ℝ) : ℝ := L / 370
/-- Definitional unfolding of `L0_det`. -/
theorem L0_det_def (L : ℝ) : L0_det L = L / 370 := rfl
/-- Primal coordinate rescaling `λ = 2 ε / L₀`. -/
def lam_det (L ε : ℝ) : ℝ := 2 * ε / L0_det L
/-- Definitional unfolding of `lam_det`. -/
theorem lam_det_def (L ε : ℝ) : lam_det L ε = 2 * ε / L0_det L := rfl
/-- Chain length `T = ⌊L₀ Δ / (48 ε²)⌋`. -/
def T_det (L Δ ε : ℝ) : ℕ := Nat.floor (L0_det L * Δ / (48 * ε ^ 2))
/-- Definitional unfolding of `T_det`. -/
theorem T_det_def (L Δ ε : ℝ) : T_det L Δ ε = Nat.floor (L0_det L * Δ / (48 * ε ^ 2)) := rfl
/-- Tridiagonal block length `K = ⌊√(L / μ) / 19⌋`. -/
def K_det (L μ : ℝ) : ℕ := Nat.floor (Real.sqrt (L / μ) / 19)
/-- Definitional unfolding of `K_det`. -/
theorem K_det_def (L μ : ℝ) : K_det L μ = Nat.floor (Real.sqrt (L / μ) / 19) := rfl
/-- Tridiagonal smoothness coefficient `α = L / 8`. -/
def alpha_det (L : ℝ) : ℝ := L / 8
/-- Definitional unfolding of `alpha_det`. -/
theorem alpha_det_def (L : ℝ) : alpha_det L = L / 8 := rfl
/-- Backward fundamental ratio `θ = w_rev(μ / α, K - 1) = z₀ / z_{K-1}`. -/
def theta_det (L μ : ℝ) : ℝ := wRev (μ / alpha_det L) (K_det L μ - 1)
/-- Definitional unfolding of `theta_det`. -/
theorem theta_det_def (L μ : ℝ) : theta_det L μ = wRev (μ / alpha_det L) (K_det L μ - 1) := rfl
/-- Initial fundamental-solution coordinate `z₀ = w_rev(μ / α, K - 1) / fundDenom(K, α, μ)`. -/
def z0_det (L μ : ℝ) : ℝ :=
  wRev (μ / alpha_det L) (K_det L μ - 1) / fundDenom (K_det L μ) (alpha_det L) μ
/-- Definitional unfolding of `z0_det`. -/
theorem z0_det_def (L μ : ℝ) :
    z0_det L μ =
      wRev (μ / alpha_det L) (K_det L μ - 1) / fundDenom (K_det L μ) (alpha_det L) μ := rfl
/-- Terminal fundamental-solution coordinate `z_{K-1} = 1 / fundDenom(K, α, μ)`. -/
def zLast_det (L μ : ℝ) : ℝ := 1 / fundDenom (K_det L μ) (alpha_det L) μ
/-- Definitional unfolding of `zLast_det`. -/
theorem zLast_det_def (L μ : ℝ) :
    zLast_det L μ = 1 / fundDenom (K_det L μ) (alpha_det L) μ := rfl
/-- Primal-dual coupling scale `γ = λ √(L₀ / z_{K-1})`. -/
def gamma_det (L μ ε : ℝ) : ℝ := lam_det L ε * Real.sqrt (L0_det L / zLast_det L μ)
/-- Definitional unfolding of `gamma_det`. -/
theorem gamma_det_def (L μ ε : ℝ) :
    gamma_det L μ ε = lam_det L ε * Real.sqrt (L0_det L / zLast_det L μ) := rfl
/-- Dual box half-width `R = 4.9 γ z₀`. -/
def R_det (L μ ε : ℝ) : ℝ := 4.9 * gamma_det L μ ε * z0_det L μ
/-- Definitional unfolding of `R_det`. -/
theorem R_det_def (L μ ε : ℝ) : R_det L μ ε = 4.9 * gamma_det L μ ε * z0_det L μ := rfl
/-- Explicit constant `c_det = 1 / (192 * 19 * 370) = 1 / 1349760` in the deterministic
lower bound. -/
def c_det : ℝ := 1 / (192 * 19 * 370)
/-- Definitional unfolding of `c_det`. -/
theorem c_det_def : c_det = 1 / (192 * 19 * 370) := rfl

/-- Positivity of the scaled smoothness parameter `L0_det L`. -/
theorem L0_det_pos {L : ℝ} (hL : 0 < L) : 0 < L0_det L := by rw [L0_det_def]; positivity

/-- Upper bound `μ ≤ L0_det L` when `370 ≤ L / μ`. -/
theorem mu_le_L0_det {L μ : ℝ} (hμ : 0 < μ) (hκ : 370 ≤ L / μ) : μ ≤ L0_det L := by
  rw [L0_det_def]; linarith [(le_div_iff₀ hμ).mp hκ]

/-- Positivity of the primal rescaling parameter `lam_det L ε`. -/
theorem lam_det_pos {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) : 0 < lam_det L ε := by
  rw [lam_det_def]; exact div_pos (by positivity) (L0_det_pos hL)

/-- Lower bound `2 ≤ T_det L Δ ε` in the target accuracy regime. -/
theorem two_le_T_det {L Δ ε : ℝ} (hε : 0 < ε)
    (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) : 2 ≤ T_det L Δ ε := by
  rw [T_det_def]; refine Nat.le_floor ?_
  have h1 : 96 * ε ^ 2 ≤ L0_det L * Δ := by
    rw [L0_det_def]; nlinarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 96 * 370)).mp hreg]
  exact (le_div_iff₀ (by positivity : 0 < 48 * ε ^ 2)).mpr (by push_cast; linarith)

/-- Budget identity bound `(48 ε² / L₀) T_det ≤ Δ`. -/
theorem T_det_mul_le {L Δ ε : ℝ} (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε) :
    (48 * ε ^ 2 / L0_det L) * (T_det L Δ ε : ℝ) ≤ Δ := by
  have hL0 := L0_det_pos hL
  have hle := mul_le_mul_of_nonneg_left
    (by rw [T_det_def]; exact Nat.floor_le (by positivity) :
      (T_det L Δ ε : ℝ) ≤ L0_det L * Δ / (48 * ε ^ 2))
    (by positivity : 0 ≤ 48 * ε ^ 2 / L0_det L)
  exact hle.trans_eq (by field_simp [hL0.ne', hε.ne'])

/-- Lower bound `1 ≤ K_det L μ` when `370 ≤ L / μ`. -/
theorem one_le_K_det {L μ : ℝ} (hκ : 370 ≤ L / μ) : 1 ≤ K_det L μ := by
  rw [K_det_def]; refine Nat.le_floor ?_
  have hsq : (19 : ℝ) ≤ Real.sqrt (L / μ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19)]; exact Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma K_det_le_sqrt_div {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    (K_det L μ : ℝ) ≤ Real.sqrt (L / μ) / 19 := by
  rw [K_det_def]; exact Nat.floor_le (by positivity)

private lemma K_det_sq_mul_ratio_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    (K_det L μ : ℝ) ^ 2 * (μ / alpha_det L) ≤ 8 / 361 := by
  have hK : (K_det L μ : ℝ) ^ 2 ≤ (L / μ) / 361 := by
    calc (K_det L μ : ℝ) ^ 2 ≤ (Real.sqrt (L / μ) / 19) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (K_det_le_sqrt_div hL hμ) 2
      _ = (L / μ) / 361 := by rw [div_pow, Real.sq_sqrt (div_pos hL hμ).le]; norm_num
  rw [show μ / alpha_det L = 8 / (L / μ) by rw [alpha_det_def]; field_simp [hL.ne', hμ.ne']]
  exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq
    (by field_simp [(div_pos hL hμ).ne'])

private lemma theta_det_ge_one {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) : 1 ≤ theta_det L μ := by
  rw [theta_det_def]; exact one_le_wRev (div_pos hμ (by rw [alpha_det_def]; positivity)).le _

/-- Upper bound `theta_det L μ ≤ 80 / 79` when `370 ≤ L / μ`. -/
theorem theta_det_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ) :
    theta_det L μ ≤ 80 / 79 := by
  rw [theta_det_def]; set K := K_det L μ; set r := μ / alpha_det L
  have hK1 := one_le_K_det hκ
  have hr : 0 ≤ r := (div_pos hμ (by rw [alpha_det_def]; positivity)).le
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    dsimp [K]; rw [Nat.cast_sub hK1, Nat.cast_one]
  have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hprod : ((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) + 1) / 2 * r ≤ 4 / 361 := by
    have := K_det_sq_mul_ratio_le hL hμ; rw [hcast]; nlinarith
  exact (wRev_le_inv_one_sub hr (by linarith)).trans
    ((one_div_le_one_div_of_le (a := 79 / 80) (by norm_num) (by linarith)).trans (by norm_num))

private lemma zLast_det_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ) :
    0 < zLast_det L μ := by
  rw [zLast_det_def]
  exact one_div_pos.mpr (fundDenom_pos (one_le_K_det hκ) (by rw [alpha_det_def]; positivity) hμ)

/-- Positivity of `z0_det L μ` when `370 ≤ L / μ`. -/
theorem z0_det_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ) :
    0 < z0_det L μ := by
  rw [z0_det_def]
  exact div_pos (by rw [← theta_det_def]; linarith [theta_det_ge_one hL hμ])
    (fundDenom_pos (one_le_K_det hκ) (by rw [alpha_det_def]; positivity) hμ)

private lemma fundSol_zero_eq_z0_det {L μ : ℝ} (hκ : 370 ≤ L / μ) :
    fundSol (K_det L μ) (alpha_det L) μ ⟨0, one_le_K_det hκ⟩ = z0_det L μ :=
  fundSol_zero (one_le_K_det hκ) (alpha_det L) μ

private lemma fundSol_last_eq_zLast_det {L μ : ℝ} (hκ : 370 ≤ L / μ) :
    fundSol (K_det L μ) (alpha_det L) μ ⟨K_det L μ - 1, by
      have := one_le_K_det hκ; omega⟩ = zLast_det L μ :=
  fundSol_last (one_le_K_det hκ) (alpha_det L) μ

private lemma inv_zLast_det_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ) :
    1 / zLast_det L μ ≤ (16 / 209) * Real.sqrt (μ * L) := by
  rw [zLast_det_def, one_div_one_div]
  have hle := fundDenom_le (one_le_K_det hκ) (by rw [alpha_det_def]; positivity) hμ.le
    ((K_det_sq_mul_ratio_le hL hμ).trans (by norm_num))
  have hsqrt : μ * Real.sqrt (L / μ) = Real.sqrt (μ * L) := by
    calc μ * Real.sqrt (L / μ) = Real.sqrt (μ ^ 2) * Real.sqrt (L / μ) := by
          rw [Real.sqrt_sq hμ.le]
      _ = Real.sqrt (μ ^ 2 * (L / μ)) := (Real.sqrt_mul (sq_nonneg μ) _).symm
      _ = Real.sqrt (μ * L) := by congr 1; field_simp [hμ.ne']
  calc fundDenom (K_det L μ) (alpha_det L) μ ≤ (16 / 11) * μ * (K_det L μ : ℝ) := hle
    _ ≤ (16 / 11) * μ * (Real.sqrt (L / μ) / 19) := by gcongr; exact K_det_le_sqrt_div hL hμ
    _ = (16 / 209) * Real.sqrt (μ * L) := by rw [← hsqrt]; ring

/-- Positivity of `gamma_det L μ ε` when `370 ≤ L / μ`. -/
theorem gamma_det_pos {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) : 0 < gamma_det L μ ε := by
  rw [gamma_det_def]
  exact mul_pos (lam_det_pos hL hε)
    (Real.sqrt_pos.mpr (div_pos (L0_det_pos hL) (zLast_det_pos hL hμ hκ)))

private lemma zLast_det_mul_gamma_det_sq {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hκ : 370 ≤ L / μ) : zLast_det L μ * gamma_det L μ ε ^ 2 = L0_det L * lam_det L ε ^ 2 := by
  have hz := zLast_det_pos hL hμ hκ
  rw [gamma_det_def, mul_pow, Real.sq_sqrt (div_pos (L0_det_pos hL) hz).le]; field_simp [hz.ne']

private lemma z0_det_mul_gamma_det_sq {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hκ : 370 ≤ L / μ) :
    z0_det L μ * gamma_det L μ ε ^ 2 = theta_det L μ * (L0_det L * lam_det L ε ^ 2) := by
  rw [show z0_det L μ = theta_det L μ * zLast_det L μ by
      rw [z0_det_def, theta_det_def, zLast_det_def]; ring,
    mul_assoc, zLast_det_mul_gamma_det_sq hL hμ hκ]

/-- Upper bound `gamma_det L μ ε / lam_det L ε < 1.22 * L0_det L` when `370 ≤ L / μ`. -/
theorem gamma_det_div_lam_det_lt {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) : gamma_det L μ ε / lam_det L ε < 1.22 * L0_det L := by
  have hL0 := L0_det_pos hL
  rw [gamma_det_def, mul_div_cancel_left₀ _ (lam_det_pos hL hε).ne', Real.sqrt_lt' (by positivity)]
  have hsqrt_le : Real.sqrt (μ * L) ≤ 19.24 * L0_det L := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hμL0 := mu_le_L0_det hμ hκ; rw [L0_det_def] at hμL0 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hμL0 hL.le, (by positivity : 0 < (L / 370) ^ 2)]
  have h1 : L0_det L / zLast_det L μ ≤ (16 / 209) * 19.24 * L0_det L ^ 2 := by
    have hinv := mul_le_mul_of_nonneg_left (inv_zLast_det_le hL hμ hκ) hL0.le
    rw [← div_eq_mul_one_div] at hinv
    nlinarith
  nlinarith [sq_pos_of_pos hL0]

/-- Positivity of the dual box half-width `R_det L μ ε` when `370 ≤ L / μ`. -/
theorem R_det_pos {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) : 0 < R_det L μ ε := by
  rw [R_det_def]
  exact mul_pos (mul_pos (by norm_num) (gamma_det_pos hL hμ hε hκ)) (z0_det_pos hL hμ hκ)

/-- Scaling identity `γ * R / λ² = 4.9 * θ * L₀`. -/
theorem gamma_det_mul_R_det_div_lam_sq {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) :
    gamma_det L μ ε * R_det L μ ε / lam_det L ε ^ 2 = 4.9 * theta_det L μ * L0_det L := by
  have hlam : lam_det L ε ≠ 0 := (lam_det_pos hL hε).ne'
  rw [R_det_def, show gamma_det L μ ε * (4.9 * gamma_det L μ ε * z0_det L μ) / lam_det L ε ^ 2 =
      4.9 * (z0_det L μ * gamma_det L μ ε ^ 2) / lam_det L ε ^ 2 by ring,
    z0_det_mul_gamma_det_sq hL hμ hκ]
  field_simp [hlam]

end Parameters

/-! ### 2. Block-Tridiagonal Objective and Exact Primal Realization -/

private abbrev PVec (T : ℕ) := EuclideanSpace ℝ (Fin T)
private abbrev DVec (T K : ℕ) := EuclideanSpace ℝ (Fin (2 * (T - 1) * K))
private abbrev blk (T K : ℕ) (b : Fin (2 * (T - 1))) (y : DVec T K) :
    EuclideanSpace ℝ (Fin K) :=
  blockSlice (2 * (T - 1)) K b y

section Objective

/-- Index of the `+` block for chain link `i : Fin (T - 1)` inside `Fin (2 * (T - 1))`. -/
def bPlus {T : ℕ} (i : Fin (T - 1)) : Fin (2 * (T - 1)) := ⟨2 * i.1, by omega⟩

/-- Definitional unfolding of `bPlus`. -/
theorem bPlus_def {T : ℕ} (i : Fin (T - 1)) :
    bPlus i = ⟨2 * i.1, by omega⟩ := rfl

/-- Underlying natural-number index of `bPlus i`. -/
@[simp]
theorem bPlus_val {T : ℕ} (i : Fin (T - 1)) : (bPlus i).1 = 2 * i.1 := rfl

/-- Index of the `-` block for chain link `i : Fin (T - 1)` inside `Fin (2 * (T - 1))`. -/
def bMinus {T : ℕ} (i : Fin (T - 1)) : Fin (2 * (T - 1)) := ⟨2 * i.1 + 1, by omega⟩

/-- Definitional unfolding of `bMinus`. -/
theorem bMinus_def {T : ℕ} (i : Fin (T - 1)) :
    bMinus i = ⟨2 * i.1 + 1, by omega⟩ := rfl

/-- Underlying natural-number index of `bMinus i`. -/
@[simp]
theorem bMinus_val {T : ℕ} (i : Fin (T - 1)) : (bMinus i).1 = 2 * i.1 + 1 := rfl

/-- Splits a sum over `Fin (2 * M)` into pairs of even and odd block indices. -/
theorem sum_fin_two_mul {M : ℕ} (g : Fin (2 * M) → ℝ) :
    ∑ b : Fin (2 * M), g b =
      ∑ i : Fin M, (g ⟨2 * i.1, by omega⟩ + g ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) :=
    { toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
      invFun := fun b ↦
        if h : b.1 % 2 = 0 then Sum.inl ⟨b.1 / 2, by omega⟩ else Sum.inr ⟨b.1 / 2, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | i
        · simp
        · dsimp; rw [dite_eq_right_iff.mpr fun h ↦ by omega]; congr 1; ext; dsimp; omega
      right_inv := fun b ↦ by dsimp; split_ifs with h <;> ext <;> dsimp <;> omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl

/-- Separable primal correction `H_det(u)` for the deterministic tridiagonal hard instance,
canceling the diagonal `z₀ γ²` block-maximization terms so `sup_y f(x, y) = L₀ λ² F_T(x / λ)`. -/
def H_det (L μ : ℝ) (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : ℝ :=
  if hT : 0 < T then
    -chainPhi (u ⟨0, hT⟩) -
      ∑ i : Fin (T - 1),
        (theta_det L μ *
            ((1 / 2) * chainPsi (u ⟨i.1, by omega⟩) ^ 2 +
              (1 / 2) * chainPsi (-u ⟨i.1, by omega⟩) ^ 2 +
              chainBarPhi (u ⟨i.1 + 1, by omega⟩) ^ 2) +
          chainPhi0 * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (-u ⟨i.1, by omega⟩)))
  else 0

/-- Definitional unfolding of `H_det`. -/
theorem H_det_def (L μ : ℝ) (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    H_det L μ T u =
      if hT : 0 < T then
        -chainPhi (u ⟨0, hT⟩) -
          ∑ i : Fin (T - 1),
            (theta_det L μ *
                ((1 / 2) * chainPsi (u ⟨i.1, by omega⟩) ^ 2 +
                  (1 / 2) * chainPsi (-u ⟨i.1, by omega⟩) ^ 2 +
                  chainBarPhi (u ⟨i.1 + 1, by omega⟩) ^ 2) +
              chainPhi0 * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (-u ⟨i.1, by omega⟩)))
      else 0 := rfl

/-- Explicit sum representation of `H_det` when `0 < T`. -/
theorem H_det_of_pos (L μ : ℝ) {T : ℕ} (hT : 0 < T) (u : EuclideanSpace ℝ (Fin T)) :
    H_det L μ T u =
      -chainPhi (u ⟨0, hT⟩) -
        ∑ i : Fin (T - 1),
          (theta_det L μ *
              ((1 / 2) * chainPsi (u ⟨i.1, by omega⟩) ^ 2 +
                (1 / 2) * chainPsi (-u ⟨i.1, by omega⟩) ^ 2 +
                chainBarPhi (u ⟨i.1 + 1, by omega⟩) ^ 2) +
            chainPhi0 * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (-u ⟨i.1, by omega⟩))) := by
  simp [H_det_def, hT]

/-- `H_det L μ T` is `C^n` on `EuclideanSpace ℝ (Fin T)` for every `n : ℕ∞`. -/
theorem contDiff_H_det_nat_infty (L μ : ℝ) (T : ℕ) {n : ℕ∞} : ContDiff ℝ n (H_det L μ T) := by
  by_cases hT : 0 < T
  · let proj : Fin T → (PVec T →L[ℝ] ℝ) :=
      fun j ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin T ↦ ℝ) j
    rw [show H_det L μ T = fun u : PVec T ↦ -chainPhi (proj ⟨0, hT⟩ u) - ∑ i : Fin (T - 1),
        (theta_det L μ * ((1 / 2) * chainPsi (proj ⟨i.1, by omega⟩ u) ^ 2 +
          (1 / 2) * chainPsi (-proj ⟨i.1, by omega⟩ u) ^ 2 +
          chainBarPhi (proj ⟨i.1 + 1, by omega⟩ u) ^ 2) +
        chainPhi0 * (chainPsi (proj ⟨i.1, by omega⟩ u) - chainPsi (-proj ⟨i.1, by omega⟩ u))) from
        funext fun u ↦ by simp [H_det_of_pos L μ hT, proj]]
    refine ((contDiff_chainPhi_nat_infty (n := n)).comp (proj ⟨0, hT⟩).contDiff).neg.sub
      (ContDiff.sum fun i _ ↦ ?_)
    have hpsi1 : ContDiff ℝ n fun u : PVec T ↦ chainPsi (proj ⟨i.1, by omega⟩ u) :=
      (contDiff_chainPsi_nat_infty (n := n)).comp (proj ⟨i.1, by omega⟩).contDiff
    have hpsi2 : ContDiff ℝ n fun u : PVec T ↦ chainPsi (-proj ⟨i.1, by omega⟩ u) :=
      (contDiff_chainPsi_nat_infty (n := n)).comp (proj ⟨i.1, by omega⟩).contDiff.neg
    have hbphi : ContDiff ℝ n fun u : PVec T ↦ chainBarPhi (proj ⟨i.1 + 1, by omega⟩ u) :=
      (contDiff_chainBarPhi_nat_infty (n := n)).comp (proj ⟨i.1 + 1, by omega⟩).contDiff
    exact (contDiff_const.mul (((contDiff_const.mul (hpsi1.pow 2)).add
      (contDiff_const.mul (hpsi2.pow 2))).add (hbphi.pow 2))).add
      (contDiff_const.mul (hpsi1.sub hpsi2))
  · have h0 : T = 0 := Nat.eq_zero_of_not_pos hT; subst h0
    rw [show H_det L μ 0 = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [H_det_def]]
    exact contDiff_const

/-- Block-diagonal tridiagonal operator applying `tridiagOp K α μ` to each of the `2 * (T - 1)`
dual blocks of length `K`. -/
def blockTridiagOp (T K : ℕ) (α μ : ℝ) :
    EuclideanSpace ℝ (Fin (2 * (T - 1) * K)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * (T - 1) * K)) :=
  (blockAssemble (2 * (T - 1)) K).comp
    (LinearMap.pi fun b : Fin (2 * (T - 1)) ↦
      (tridiagOp K α μ).comp (blockSlice (2 * (T - 1)) K b))

/-- Definitional unfolding of `blockTridiagOp`. -/
theorem blockTridiagOp_def (T K : ℕ) (α μ : ℝ) :
    blockTridiagOp T K α μ =
      (blockAssemble (2 * (T - 1)) K).comp
        (LinearMap.pi fun b : Fin (2 * (T - 1)) ↦
          (tridiagOp K α μ).comp (blockSlice (2 * (T - 1)) K b)) := rfl

/-- Extracting a single dual block from `blockTridiagOp T K α μ y`. -/
@[simp]
theorem blockSlice_blockTridiagOp (T K : ℕ) (α μ : ℝ) (b : Fin (2 * (T - 1)))
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    blockSlice (2 * (T - 1)) K b (blockTridiagOp T K α μ y) =
      tridiagOp K α μ (blockSlice (2 * (T - 1)) K b y) := by simp [blockTridiagOp_def]

/-- Block-sum expansion of the inner product with `blockTridiagOp`. -/
theorem inner_blockTridiagOp (T K : ℕ) (α μ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    inner ℝ y₁ (blockTridiagOp T K α μ y₂) =
      ∑ b : Fin (2 * (T - 1)),
        inner ℝ (blockSlice (2 * (T - 1)) K b y₁)
          (tridiagOp K α μ (blockSlice (2 * (T - 1)) K b y₂)) := by
  rw [inner_blockSlice_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [blockSlice_blockTridiagOp]

/-- Symmetry of `blockTridiagOp` with respect to the Euclidean inner product. -/
theorem inner_blockTridiagOp_symm (T K : ℕ) (α μ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    inner ℝ (blockTridiagOp T K α μ y₁) y₂ = inner ℝ y₁ (blockTridiagOp T K α μ y₂) := by
  rw [real_inner_comm, inner_blockTridiagOp, inner_blockTridiagOp]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_comm]; exact inner_tridiagOp_symm K α μ _ _

/-- Strong monotonicity lower bound `μ ‖y‖² ≤ ⟪y, blockTridiagOp y⟫` when `0 ≤ α`. -/
theorem norm_sq_le_inner_blockTridiagOp (T K : ℕ) {α : ℝ} (hα : 0 ≤ α) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    μ * ‖y‖ ^ 2 ≤ inner ℝ y (blockTridiagOp T K α μ y) := by
  rw [inner_blockTridiagOp, norm_sq_eq_sum_blockSlice, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦ norm_sq_le_inner_tridiagOp K hα μ _

/-- Operator norm bound `‖blockTridiagOp y‖ ≤ (μ + 4 α) ‖y‖` when `0 ≤ α` and `0 ≤ μ`. -/
theorem norm_blockTridiagOp_le (T K : ℕ) {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    ‖blockTridiagOp T K α μ y‖ ≤ (μ + 4 * α) * ‖y‖ := by
  rw [blockTridiagOp_def]
  exact norm_blockAssemble_le_of_blocks (2 * (T - 1)) K (by positivity) y _ fun b ↦
    norm_tridiagOp_le K hα hμ _

/-- Two-endpoint coupling term between primal coordinates `u` and dual blocks `y`. -/
def couplingTerm_det (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T))
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) : ℝ :=
  γ * ∑ i : Fin (T - 1),
    (chainPsi (u ⟨i.1, by omega⟩) * blockSlice (2 * (T - 1)) K (bPlus i) y ⟨0, hK⟩ -
      chainBarPhi (u ⟨i.1 + 1, by omega⟩) *
        blockSlice (2 * (T - 1)) K (bPlus i) y ⟨K - 1, by omega⟩ +
      chainPsi (-u ⟨i.1, by omega⟩) * blockSlice (2 * (T - 1)) K (bMinus i) y ⟨0, hK⟩ +
      chainBarPhi (-u ⟨i.1 + 1, by omega⟩) *
        blockSlice (2 * (T - 1)) K (bMinus i) y ⟨K - 1, by omega⟩)

/-- Deterministic tridiagonal hard minimax problem on primal space `EuclideanSpace ℝ (Fin T)`
and dual box `[-R_det, R_det]^{2 (T - 1) K}` in `EuclideanSpace ℝ (Fin (2 * (T - 1) * K))`. -/
def detHardProblem (L μ Δ ε : ℝ) :
    MinimaxProblem (T_det L Δ ε) (2 * (T_det L Δ ε - 1) * K_det L μ) where
  Y := BoxProjection.extendedBox
    (fun _ : Fin (2 * (T_det L Δ ε - 1) * K_det L μ) ↦ (-R_det L μ ε : EReal))
    (fun _ : Fin (2 * (T_det L Δ ε - 1) * K_det L μ) ↦ (R_det L μ ε : EReal))
  f x y :=
    let T := T_det L Δ ε; let K := K_det L μ; let u := (lam_det L ε)⁻¹ • x
    L0_det L * lam_det L ε ^ 2 * H_det L μ T u +
      (if hK : 1 ≤ K then couplingTerm_det T K hK (gamma_det L μ ε) u y else 0) -
      (1 / 2) * inner ℝ y (blockTridiagOp T K (alpha_det L) μ y)

/-- Dual feasible domain of `detHardProblem L μ Δ ε`. -/
@[simp]
theorem detHardProblem_Y (L μ Δ ε : ℝ) :
    (detHardProblem L μ Δ ε).Y =
      BoxProjection.extendedBox
        (fun _ : Fin (2 * (T_det L Δ ε - 1) * K_det L μ) ↦ (-R_det L μ ε : EReal))
        (fun _ : Fin (2 * (T_det L Δ ε - 1) * K_det L μ) ↦ (R_det L μ ε : EReal)) := rfl

/-- Unfolded objective formula for `(detHardProblem L μ Δ ε).f` when `370 ≤ L / μ`. -/
theorem detHardProblem_f_eq (L μ Δ ε : ℝ) (hκ : 370 ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    (detHardProblem L μ Δ ε).f x y =
      L0_det L * lam_det L ε ^ 2 * H_det L μ (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) +
        couplingTerm_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ) (gamma_det L μ ε)
          ((lam_det L ε)⁻¹ • x) y -
        (1 / 2) * inner ℝ y (blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ y) := by
  simp [detHardProblem, one_le_K_det hκ]

private def dualTarget_det (L μ Δ ε : ℝ) (x : PVec (T_det L Δ ε)) :
    DVec (T_det L Δ ε) (K_det L μ) :=
  let T := T_det L Δ ε; let K := K_det L μ; let u := (lam_det L ε)⁻¹ • x
  let γ := gamma_det L μ ε; let α := alpha_det L
  blockAssemble (2 * (T - 1)) K fun b : Fin (2 * (T - 1)) ↦
    let i : Fin (T - 1) := ⟨b.1 / 2, by omega⟩
    let s : ℝ := if b.1 % 2 = 0 then 1 else -1
    twoEndSol K α μ (γ * chainPsi (s * u ⟨i.1, by omega⟩))
      ((-s) * γ * chainBarPhi (s * u ⟨i.1 + 1, by omega⟩))

private lemma blockSlice_dualTarget_bPlus (L μ Δ ε : ℝ)
    (x : PVec (T_det L Δ ε)) (i : Fin (T_det L Δ ε - 1)) :
    blk (T_det L Δ ε) (K_det L μ) (bPlus i) (dualTarget_det L μ Δ ε x) =
      twoEndSol (K_det L μ) (alpha_det L) μ
        (gamma_det L μ ε * chainPsi (((lam_det L ε)⁻¹ • x) ⟨i.1, by omega⟩))
        (-gamma_det L μ ε * chainBarPhi (((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩)) := by
  dsimp [blk, dualTarget_det, bPlus]; rw [blockSlice_blockAssemble]
  simp [show (2 * i.1) / 2 = i.1 by omega, show (2 * i.1) % 2 = 0 by omega]

private lemma blockSlice_dualTarget_bMinus (L μ Δ ε : ℝ)
    (x : PVec (T_det L Δ ε)) (i : Fin (T_det L Δ ε - 1)) :
    blk (T_det L Δ ε) (K_det L μ) (bMinus i) (dualTarget_det L μ Δ ε x) =
      twoEndSol (K_det L μ) (alpha_det L) μ
        (gamma_det L μ ε * chainPsi (-((lam_det L ε)⁻¹ • x) ⟨i.1, by omega⟩))
        (gamma_det L μ ε * chainBarPhi (-((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩)) := by
  dsimp [blk, dualTarget_det, bMinus]; rw [blockSlice_blockAssemble]
  simp [show (2 * i.1 + 1) / 2 = i.1 by omega]

private lemma dualTarget_det_mem_Y {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) (x : PVec (T_det L Δ ε)) :
    dualTarget_det L μ Δ ε x ∈ (detHardProblem L μ Δ ε).Y := by
  dsimp [detHardProblem]; rw [BoxProjection.mem_extendedBox_iff]; intro idx
  obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hK := one_le_K_det hκ
  have hα : 0 < alpha_det L := by rw [alpha_det_def]; positivity
  have hγ := gamma_det_pos hL hμ hε hκ; have hz0_pos := z0_det_pos hL hμ hκ
  let u := (lam_det L ε)⁻¹ • x; let i : Fin (T_det L Δ ε - 1) := ⟨b.1 / 2, by omega⟩
  let s : ℝ := if b.1 % 2 = 0 then 1 else -1
  have habs_le : |dualTarget_det L μ Δ ε x (finProdFinEquiv (b, k))| ≤ R_det L μ ε := by
    dsimp [dualTarget_det]; rw [blockAssemble_apply_equiv]
    refine (abs_twoEndSol_le hK hα hμ _ _ k).trans ?_
    rw [fundSol_zero_eq_z0_det hκ, abs_mul, abs_mul, abs_mul, abs_of_pos hγ,
      abs_of_nonneg (chainPsi_nonneg _), R_det_def]
    have hs_abs : |-s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    rw [hs_abs, one_mul]
    have hsum : chainPsi (s * u ⟨i.1, by omega⟩) +
        |chainBarPhi (s * u ⟨i.1 + 1, by omega⟩)| < 4.9 := by
      linarith [chainPsi_lt_exp_one (s * u ⟨i.1, by omega⟩),
        abs_chainBarPhi_lt (s * u ⟨i.1 + 1, by omega⟩), exp_one_add_chainPhi0_lt]
    have hmul := mul_lt_mul_of_pos_right hsum (mul_pos hγ hz0_pos)
    dsimp only [u, i] at hmul; simp only [PiLp.smul_apply, smul_eq_mul] at hmul; linarith
  exact ⟨by exact_mod_cast (abs_le.mp habs_le).1, by exact_mod_cast (abs_le.mp habs_le).2⟩

private lemma f_det_complete_square {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) :
    ∀ (x : PVec (T_det L Δ ε)) (y : DVec (T_det L Δ ε) (K_det L μ)),
    (detHardProblem L μ Δ ε).f x y =
      L0_det L * lam_det L ε ^ 2 * chainF (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) -
        (1 / 2) * inner ℝ (y - dualTarget_det L μ Δ ε x)
          (blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ
            (y - dualTarget_det L μ Δ ε x)) := by
  let T := T_det L Δ ε; let K := K_det L μ
  intro x y
  let u := (lam_det L ε)⁻¹ • x; let γ := gamma_det L μ ε
  let α := alpha_det L; let L0 := L0_det L; let lam := lam_det L ε
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (two_le_T_det hε hreg)
  have hK := one_le_K_det hκ
  have hα : 0 < α := by dsimp [α]; rw [alpha_det_def]; positivity
  rw [detHardProblem_f_eq L μ Δ ε hκ, H_det_of_pos L μ hT, chainF_of_pos hT,
    inner_blockTridiagOp, sum_fin_two_mul, inner_blockTridiagOp, sum_fin_two_mul]
  dsimp only [couplingTerm_det]
  let q : DVec T K → Fin (T - 1) → ℝ := fun w i ↦
    inner ℝ (blk T K (bPlus i) w) (tridiagOp K α μ (blk T K (bPlus i) w)) +
      inner ℝ (blk T K (bMinus i) w) (tridiagOp K α μ (blk T K (bMinus i) w))
  let tH : Fin (T - 1) → ℝ := fun i ↦
    theta_det L μ * ((1 / 2) * chainPsi (u ⟨i.1, by omega⟩) ^ 2 +
        (1 / 2) * chainPsi (-u ⟨i.1, by omega⟩) ^ 2 + chainBarPhi (u ⟨i.1 + 1, by omega⟩) ^ 2) +
      chainPhi0 * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (-u ⟨i.1, by omega⟩))
  let tC : Fin (T - 1) → ℝ := fun i ↦
    chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
      chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)
  have hlink : ∀ i : Fin (T - 1),
      γ * (chainPsi (u ⟨i.1, by omega⟩) * blk T K (bPlus i) y ⟨0, hK⟩ -
          chainBarPhi (u ⟨i.1 + 1, by omega⟩) * blk T K (bPlus i) y ⟨K - 1, by omega⟩ +
          chainPsi (-u ⟨i.1, by omega⟩) * blk T K (bMinus i) y ⟨0, hK⟩ +
          chainBarPhi (-u ⟨i.1 + 1, by omega⟩) * blk T K (bMinus i) y ⟨K - 1, by omega⟩) -
        (1 / 2) * q y i =
      L0 * lam ^ 2 * (tH i + tC i) - (1 / 2) * q (y - dualTarget_det L μ Δ ε x) i := fun i ↦ by
    have hcs1 := quadObj_twoEndVec_complete_square hK hα hμ
      (γ * chainPsi (u ⟨i.1, by omega⟩)) (-γ * chainBarPhi (u ⟨i.1 + 1, by omega⟩))
      (blk T K (bPlus i) y)
    have hcs2 := quadObj_twoEndVec_complete_square hK hα hμ
      (γ * chainPsi (-u ⟨i.1, by omega⟩)) (γ * chainBarPhi (-u ⟨i.1 + 1, by omega⟩))
      (blk T K (bMinus i) y)
    rw [fundSol_zero_eq_z0_det hκ, fundSol_last_eq_zLast_det hκ] at hcs1 hcs2
    dsimp only [α, γ, u] at hcs1 hcs2
    rw [← blockSlice_dualTarget_bPlus] at hcs1
    rw [← blockSlice_dualTarget_bMinus] at hcs2
    dsimp only [blk, T, K] at hcs1 hcs2
    rw [chainBarPhi_neg] at hcs2
    dsimp only [blk, q, tH, tC, T, K, L0, lam, γ, α, u]
    simp only [map_sub] at hcs1 hcs2 ⊢
    rw [chainBarPhi_neg,
      chainPhi_eq_chainBarPhi_add (((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩),
      chainPhi_eq_chainBarPhi_add (-((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩), chainBarPhi_neg]
    linear_combination hcs1 + hcs2 +
      (chainPsi (((lam_det L ε)⁻¹ • x) ⟨i.1, by omega⟩) ^ 2 / 2 +
        chainPsi (-((lam_det L ε)⁻¹ • x) ⟨i.1, by omega⟩) ^ 2 / 2 +
        chainBarPhi (((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩) ^ 2) *
        z0_det_mul_gamma_det_sq hL hμ hκ +
      (-chainPsi (((lam_det L ε)⁻¹ • x) ⟨i.1, by omega⟩) *
          chainBarPhi (((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩) -
        chainPsi (-((lam_det L ε)⁻¹ • x) ⟨i.1, by omega⟩) *
          chainBarPhi (((lam_det L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩)) *
        zLast_det_mul_gamma_det_sq hL hμ hκ
  have hsum :
      γ * ∑ i : Fin (T - 1),
        (chainPsi (u ⟨i.1, by omega⟩) * blk T K (bPlus i) y ⟨0, hK⟩ -
          chainBarPhi (u ⟨i.1 + 1, by omega⟩) * blk T K (bPlus i) y ⟨K - 1, by omega⟩ +
          chainPsi (-u ⟨i.1, by omega⟩) * blk T K (bMinus i) y ⟨0, hK⟩ +
          chainBarPhi (-u ⟨i.1 + 1, by omega⟩) * blk T K (bMinus i) y ⟨K - 1, by omega⟩) -
      (1 / 2) * ∑ i : Fin (T - 1), q y i =
      L0 * lam ^ 2 * ∑ i : Fin (T - 1), (tH i + tC i) -
        (1 / 2) * ∑ i : Fin (T - 1), q (y - dualTarget_det L μ Δ ε x) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ hlink i, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  change L0 * lam ^ 2 * (-chainPhi (u ⟨0, hT⟩) - ∑ i : Fin (T - 1), tH i) +
      γ * ∑ i : Fin (T - 1),
        (chainPsi (u ⟨i.1, by omega⟩) * blk T K (bPlus i) y ⟨0, hK⟩ -
          chainBarPhi (u ⟨i.1 + 1, by omega⟩) * blk T K (bPlus i) y ⟨K - 1, by omega⟩ +
          chainPsi (-u ⟨i.1, by omega⟩) * blk T K (bMinus i) y ⟨0, hK⟩ +
          chainBarPhi (-u ⟨i.1 + 1, by omega⟩) * blk T K (bMinus i) y ⟨K - 1, by omega⟩) -
      (1 / 2) * ∑ i : Fin (T - 1), q y i =
    L0 * lam ^ 2 * (-chainPhi (u ⟨0, hT⟩) + ∑ i : Fin (T - 1), tC i) -
      (1 / 2) * ∑ i : Fin (T - 1), q (y - dualTarget_det L μ Δ ε x) i
  rw [add_sub_assoc, hsum]; dsimp only [tH]; simp only [Finset.sum_add_distrib]; ring

/-- Exact primal value function identity for the deterministic tridiagonal hard instance:
`Φ(x) = L₀ λ² F_T(x / λ)`. -/
theorem primalFun_detHardProblem {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370))
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε))) :
    primalFun (detHardProblem L μ Δ ε).f (detHardProblem L μ Δ ε).Y x =
      L0_det L * lam_det L ε ^ 2 * chainF (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) := by
  have hα : 0 ≤ alpha_det L := by rw [alpha_det_def]; positivity
  set yStar := dualTarget_det L μ Δ ε x
  have hub : ∀ y : DVec (T_det L Δ ε) (K_det L μ), (detHardProblem L μ Δ ε).f x y ≤
      L0_det L * lam_det L ε ^ 2 * chainF (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) := fun y ↦ by
    rw [f_det_complete_square hL hμ hε hκ hreg]
    have hq := norm_sq_le_inner_blockTridiagOp (T_det L Δ ε) (K_det L μ) hα μ (y - yStar)
    linarith [show 0 ≤ μ * ‖y - yStar‖ ^ 2 by positivity]
  have hval_star : (detHardProblem L μ Δ ε).f x yStar =
      L0_det L * lam_det L ε ^ 2 * chainF (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) := by
    rw [f_det_complete_square hL hμ hε hκ hreg]; simp [yStar]
  rw [primalFun_def]
  have hmem := Set.mem_image_of_mem ((detHardProblem L μ Δ ε).f x)
    (dualTarget_det_mem_Y hL hμ hε hκ x)
  refine le_antisymm (csSup_le ⟨(detHardProblem L μ Δ ε).f x yStar, hmem⟩ ?_)
    (hval_star ▸ le_csSup
      ⟨L0_det L * lam_det L ε ^ 2 * chainF (T_det L Δ ε) ((lam_det L ε)⁻¹ • x), ?_⟩ hmem)
  · rintro _ ⟨y, _, rfl⟩; exact hub y
  · rintro _ ⟨y, _, rfl⟩; exact hub y

end Objective

/-! ### 3. Partial Gradients and One-Dimensional Lipschitz Bounds -/

section Gradients

private lemma abs_sub_le_of_hasDerivAt {g g' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hbound : ∀ t, |g' t| ≤ C) (a b : ℝ) :
    |g a - g b| ≤ C * |a - b| := by
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hbound t)
      (Set.mem_univ b) (Set.mem_univ a))

/-- Numerical bound `√(exp 1) < 1.65`. -/
theorem sqrt_exp_one_lt : √(Real.exp 1) < 1.65 := by
  rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.exp_one_lt_d9]

private lemma hasDerivAt_deriv_chainPhi' (t : ℝ) :
    HasDerivAt (deriv chainPhi) (deriv (deriv chainPhi) t) t :=
  (hasDerivAt_deriv_chainPhi t).congr_deriv (deriv_deriv_chainPhi t).symm

private lemma hasDerivAt_deriv_chainPsi' (t : ℝ) :
    HasDerivAt (deriv chainPsi) (deriv (deriv chainPsi) t) t :=
  (hasDerivAt_deriv_chainPsi t).congr_deriv (deriv_deriv_chainPsi_eq t).symm

private lemma hasDerivAt_chainBarPhi' (t : ℝ) : HasDerivAt chainBarPhi (deriv chainPhi t) t :=
  (hasDerivAt_chainBarPhi t).congr_deriv (hasDerivAt_chainPhi t).deriv.symm

private lemma hasDerivAt_neg_comp {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d (-t)) :
    HasDerivAt (fun s ↦ f (-s)) (-d) t := by
  simpa [Function.comp_def] using hf.comp t (hasDerivAt_neg t)

/-- Global `4.46`-Lipschitz bound on `chainPsi`. -/
theorem abs_chainPsi_sub_le (a b : ℝ) : |chainPsi a - chainPsi b| ≤ 4.46 * |a - b| :=
  abs_sub_le_of_hasDerivAt (fun t ↦ (differentiable_chainPsi t).hasDerivAt)
    (fun t ↦ by rw [abs_of_nonneg (deriv_chainPsi_nonneg t)]; exact (deriv_chainPsi_lt t).le) a b

/-- Global `1.65`-Lipschitz bound on `chainBarPhi`. -/
theorem abs_chainBarPhi_sub_le (a b : ℝ) :
    |chainBarPhi a - chainBarPhi b| ≤ 1.65 * |a - b| :=
  abs_sub_le_of_hasDerivAt (fun t ↦ (hasDerivAt_chainBarPhi t).differentiableAt.hasDerivAt)
    (fun t ↦ by
      rw [deriv_chainBarPhi, abs_of_nonneg (by positivity)]
      have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      nlinarith [sqrt_exp_one_lt, Real.sqrt_nonneg (Real.exp 1)]) a b

/-- Global `32.5`-Lipschitz bound on `deriv chainPsi`. -/
theorem abs_deriv_chainPsi_sub_le (a b : ℝ) :
    |deriv chainPsi a - deriv chainPsi b| ≤ 32.5 * |a - b| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_deriv_chainPsi' abs_deriv_deriv_chainPsi_le a b

/-- Global `1`-Lipschitz bound on `deriv chainPhi`. -/
theorem abs_deriv_chainPhi_sub_le (a b : ℝ) :
    |deriv chainPhi a - deriv chainPhi b| ≤ 1 * |a - b| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_deriv_chainPhi' abs_deriv_deriv_chainPhi_le a b

/-- Coordinate-wise partial derivative of `H_det L μ T` along coordinate `k : Fin T`. -/
def hCoord_det (L μ : ℝ) (T : ℕ) (k : Fin T) (t : ℝ) : ℝ :=
  (if k.1 = 0 then -deriv chainPhi t else 0) +
    (if k.1 + 1 < T then
      -(theta_det L μ * (chainPsi t * deriv chainPsi t - chainPsi (-t) * deriv chainPsi (-t)) +
        chainPhi0 * (deriv chainPsi t + deriv chainPsi (-t)))
    else 0) +
    (if 0 < k.1 then -(2 * theta_det L μ * chainBarPhi t * deriv chainPhi t) else 0)

/-- Definitional unfolding of `hCoord_det`. -/
theorem hCoord_det_def (L μ : ℝ) (T : ℕ) (k : Fin T) (t : ℝ) :
    hCoord_det L μ T k t =
      (if k.1 = 0 then -deriv chainPhi t else 0) +
        (if k.1 + 1 < T then
          -(theta_det L μ * (chainPsi t * deriv chainPsi t - chainPsi (-t) * deriv chainPsi (-t)) +
            chainPhi0 * (deriv chainPsi t + deriv chainPsi (-t)))
        else 0) +
        (if 0 < k.1 then -(2 * theta_det L μ * chainBarPhi t * deriv chainPhi t) else 0) := rfl

private def hCoordDeriv_det (L μ : ℝ) (T : ℕ) (k : Fin T) (t : ℝ) : ℝ :=
  (if k.1 = 0 then -deriv (deriv chainPhi) t else 0) +
    (if k.1 + 1 < T then
      -(theta_det L μ *
          (deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t +
           deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t)) +
        chainPhi0 * (deriv (deriv chainPsi) t - deriv (deriv chainPsi) (-t)))
    else 0) +
    (if 0 < k.1 then
      -(2 * theta_det L μ *
          (deriv chainPhi t ^ 2 + chainBarPhi t * deriv (deriv chainPhi) t))
    else 0)

private lemma hasDerivAt_ite_zero {P : Prop} [Decidable P] {f : ℝ → ℝ} {d t : ℝ}
    (hf : P → HasDerivAt f d t) :
    HasDerivAt (fun s ↦ if P then f s else 0) (if P then d else 0) t := by
  by_cases p : P <;> simp only [p, ↓reduceIte]; exacts [hf p, hasDerivAt_const t 0]

private lemma hasDerivAt_hCoord_det (L μ : ℝ) (T : ℕ) (k : Fin T) (t : ℝ) :
    HasDerivAt (hCoord_det L μ T k) (hCoordDeriv_det L μ T k t) t := by
  have hd_phi := hasDerivAt_deriv_chainPhi' t
  have hd_psi := hasDerivAt_deriv_chainPsi' t
  have hd_psi_neg := hasDerivAt_neg_comp (hasDerivAt_deriv_chainPsi' (-t))
  have h1 : HasDerivAt (fun s ↦ chainPsi s * deriv chainPsi s)
      (deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t) t := by
    convert (differentiable_chainPsi t).hasDerivAt.mul hd_psi using 1; ring
  have h2 : HasDerivAt (fun s ↦ chainPsi (-s) * deriv chainPsi (-s))
      (-(deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t))) t := by
    convert (hasDerivAt_neg_comp (differentiable_chainPsi (-t)).hasDerivAt).mul hd_psi_neg using 1
    ring
  have h3 : HasDerivAt (fun s ↦ chainBarPhi s * deriv chainPhi s)
      (deriv chainPhi t ^ 2 + chainBarPhi t * deriv (deriv chainPhi) t) t := by
    convert (hasDerivAt_chainBarPhi' t).mul hd_phi using 1; ring
  unfold hCoord_det hCoordDeriv_det
  refine ((hasDerivAt_ite_zero fun _ ↦ hd_phi.neg).add (hasDerivAt_ite_zero fun _ ↦ ?_)).add
    (hasDerivAt_ite_zero fun _ ↦ ?_)
  · convert (((h1.sub h2).const_mul (theta_det L μ)).add
      ((hd_psi.add hd_psi_neg).const_mul chainPhi0)).neg using 1; ring
  · convert (h3.const_mul (2 * theta_det L μ)).neg using 1; ext s; dsimp; ring

private lemma abs_hCoordDeriv_det_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ)
    (T : ℕ) (k : Fin T) (t : ℝ) : |hCoordDeriv_det L μ T k t| ≤ 188.5 := by
  have hth_pos : 0 < theta_det L μ := by linarith [theta_det_ge_one hL hμ]
  have hth_le := theta_det_le hL hμ hκ
  have hphi0_le : chainPhi0 < 2.09 := by
    linarith [exp_one_add_chainPhi0_lt, (Real.exp_one_gt_d9 : (2.7182818283 : ℝ) < Real.exp 1)]
  have hdp_le : deriv chainPhi t ^ 2 ≤ 2.7225 := by
    nlinarith [deriv_chainPhi_pos t, (deriv_chainPhi_le t).trans sqrt_exp_one_lt.le]
  have hbphi_le : |chainBarPhi t * deriv (deriv chainPhi) t| ≤ 2.09 := by
    rw [abs_mul]; have h1 := (abs_chainBarPhi_lt t).le.trans hphi0_le.le
    have h2 := abs_deriv_deriv_chainPhi_le t
    nlinarith [abs_nonneg (chainBarPhi t), abs_nonneg (deriv (deriv chainPhi) t)]
  have ht1 : |if k.1 = 0 then -deriv (deriv chainPhi) t else 0| ≤ 1 := by
    split_ifs; · rw [abs_neg]; exact abs_deriv_deriv_chainPhi_le t
    · norm_num
  have ht3 : |if 0 < k.1 then -(2 * theta_det L μ *
      (deriv chainPhi t ^ 2 + chainBarPhi t * deriv (deriv chainPhi) t)) else 0| ≤ 9.8 := by
    split_ifs
    · rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * theta_det L μ)]
      have hinner : |deriv chainPhi t ^ 2 + chainBarPhi t * deriv (deriv chainPhi) t| ≤ 4.8125 :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
      nlinarith
    · norm_num
  have hpsi_block : ∀ s : ℝ,
      |deriv chainPsi s ^ 2 + chainPsi s * deriv (deriv chainPsi) s| ≤ 108.3 ∧
      chainPhi0 * |deriv (deriv chainPsi) s| ≤ 68 := fun s ↦ by
    have h1 : deriv chainPsi s ^ 2 ≤ 4.46 ^ 2 := by
      nlinarith [deriv_chainPsi_nonneg s, (deriv_chainPsi_lt s).le]
    have ha : chainPsi s ≤ 2.72 :=
      (chainPsi_lt_exp_one s).le.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hb := abs_deriv_deriv_chainPsi_le s
    have h2 : |chainPsi s * deriv (deriv chainPsi) s| ≤ 2.72 * 32.5 := by
      rw [abs_mul, abs_of_nonneg (chainPsi_nonneg s)]
      nlinarith [chainPsi_nonneg s, abs_nonneg (deriv (deriv chainPsi) s)]
    exact ⟨(abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith),
      by nlinarith [abs_nonneg (deriv (deriv chainPsi) s)]⟩
  have ht2 : |if k.1 + 1 < T then
      -(theta_det L μ *
          (deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t +
           deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t)) +
        chainPhi0 * (deriv (deriv chainPsi) t - deriv (deriv chainPsi) (-t)))
      else 0| ≤ 177.7 := by
    split_ifs
    · rw [abs_neg]
      have hside (s r : ℝ) (hr : r ≤ 1 / 2) :
          theta_det L μ * |deriv chainPsi s ^ 2 + chainPsi s * deriv (deriv chainPsi) s +
            deriv chainPsi r ^ 2 + chainPsi r * deriv (deriv chainPsi) r| +
          chainPhi0 * |deriv (deriv chainPsi) s| + chainPhi0 * |deriv (deriv chainPsi) r| ≤
          177.7 := by
        rw [deriv_chainPsi_of_le hr, chainPsi_of_le hr, deriv_deriv_chainPsi_of_le hr]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          abs_zero, mul_zero]
        rcases hpsi_block s with ⟨ha, hb⟩; nlinarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (theta_det L μ), abs_of_pos hth_pos, abs_mul chainPhi0,
        abs_of_pos chainPhi0_pos]
      have hdiff := mul_le_mul_of_nonneg_left
        (abs_sub (deriv (deriv chainPsi) t) (deriv (deriv chainPsi) (-t))) chainPhi0_pos.le
      rcases le_or_gt t (1 / 2) with ht | ht
      · have hs := hside (-t) t ht
        rw [show deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t +
            deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t) =
            deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t) +
            deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t by ring]; linarith
      · have hs := hside t (-t) (by linarith); linarith
    · norm_num
  unfold hCoordDeriv_det
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

private lemma abs_hCoord_det_sub_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ)
    (T : ℕ) (k : Fin T) (a b : ℝ) :
    |hCoord_det L μ T k a - hCoord_det L μ T k b| ≤ 188.5 * |a - b| :=
  abs_sub_le_of_hasDerivAt (hasDerivAt_hCoord_det L μ T k) (abs_hCoordDeriv_det_le hL hμ hκ T k) a b

private def hTerm_det (L μ : ℝ) (T : ℕ) (k : Fin T) (t : ℝ) : ℝ :=
  (if k.1 = 0 then -chainPhi t else 0) +
    (if k.1 + 1 < T then
      -(theta_det L μ * ((1 / 2) * chainPsi t ^ 2 + (1 / 2) * chainPsi (-t) ^ 2) +
        chainPhi0 * (chainPsi t - chainPsi (-t)))
    else 0) +
    (if 0 < k.1 then -(theta_det L μ * chainBarPhi t ^ 2) else 0)

private lemma hasDerivAt_hTerm_det (L μ : ℝ) (T : ℕ) (k : Fin T) (t : ℝ) :
    HasDerivAt (hTerm_det L μ T k) (hCoord_det L μ T k t) t := by
  have hp1 := (differentiable_chainPsi t).hasDerivAt
  have hp2 := hasDerivAt_neg_comp (differentiable_chainPsi (-t)).hasDerivAt
  unfold hTerm_det hCoord_det
  refine ((hasDerivAt_ite_zero fun _ ↦ (hasDerivAt_chainPhi t).differentiableAt.hasDerivAt.neg).add
    (hasDerivAt_ite_zero fun _ ↦ ?_)).add (hasDerivAt_ite_zero fun _ ↦ ?_)
  · convert (((((hp1.pow 2).const_mul (1 / 2)).add ((hp2.pow 2).const_mul (1 / 2))).const_mul
      (theta_det L μ)).add ((hp1.sub hp2).const_mul chainPhi0)).neg using 1; ring
  · convert (((hasDerivAt_chainBarPhi' t).pow 2).const_mul (theta_det L μ)).neg using 1; ring

/-- Reindexes a dependent sum supported on `{k : Fin T | k.1 + 1 < T}` to `Fin (T - 1)`. -/
theorem sum_fin_init_dite {T : ℕ} (g : ∀ k : Fin T, k.1 + 1 < T → ℝ) :
    (∑ k : Fin T, if h : k.1 + 1 < T then g k h else 0) =
      ∑ i : Fin (T - 1), g ⟨i.1, by omega⟩ (by dsimp; omega) := by
  rcases T with _ | T
  · simp
  · rw [Fin.sum_univ_castSucc, dite_eq_right_iff.mpr (by simp), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp; rfl

/-- Reindexes a dependent sum supported on `{k : Fin T | 0 < k.1}` to `Fin (T - 1)`. -/
theorem sum_fin_tail_dite {T : ℕ} (g : ∀ k : Fin T, 0 < k.1 → ℝ) :
    (∑ k : Fin T, if h : 0 < k.1 then g k h else 0) =
      ∑ i : Fin (T - 1), g ⟨i.1 + 1, by omega⟩ (by dsimp; omega) := by
  rcases T with _ | T
  · simp
  · rw [Fin.sum_univ_succ, dite_eq_right_iff.mpr (by simp), zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos i.1) h

/-- Shifted coordinate sum of squares is bounded by the squared Euclidean norm. -/
theorem sum_shift_sq_le_norm_sq {T : ℕ} (k : ℕ) (hk : ∀ i : Fin (T - 1), i.1 + k < T)
    (u : EuclideanSpace ℝ (Fin T)) : (∑ i : Fin (T - 1), u ⟨i.1 + k, hk i⟩ ^ 2) ≤ ‖u‖ ^ 2 := by
  let emb : Fin (T - 1) ↪ Fin T := ⟨fun i ↦ ⟨i.1 + k, hk i⟩, fun i j h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩
  change (∑ i : Fin (T - 1), u (emb i) ^ 2) ≤ ‖u‖ ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_map Finset.univ emb (fun idx ↦ u idx ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

private lemma H_det_eq_sum_hTerm_det (L μ : ℝ) {T : ℕ} (hT : 0 < T) (u : PVec T) :
    H_det L μ T u = ∑ k : Fin T, hTerm_det L μ T k (u k) := by
  rw [H_det_of_pos L μ hT]; unfold hTerm_det
  conv_rhs => simp only [Finset.sum_add_distrib]
  have h0 : (∑ k : Fin T, if k.1 = 0 then -chainPhi (u k) else 0) = -chainPhi (u ⟨0, hT⟩) := by
    rw [Finset.sum_eq_single ⟨0, hT⟩]
    · simp
    · intro k _ hk; simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0]; simp only [← dite_eq_ite]
  rw [sum_fin_init_dite, sum_fin_tail_dite, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (-chainPhi (u ⟨0, hT⟩) + ·) ?_; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit gradient vector of `H_det L μ T` on `EuclideanSpace ℝ (Fin T)`. -/
def gradH_det (L μ : ℝ) (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun k : Fin T ↦ hCoord_det L μ T k (u k)

/-- Definitional unfolding of `gradH_det`. -/
theorem gradH_det_def (L μ : ℝ) (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    gradH_det L μ T u = WithLp.toLp 2 fun k : Fin T ↦ hCoord_det L μ T k (u k) := rfl

/-- Coordinate evaluation of `gradH_det`. -/
@[simp]
theorem gradH_det_apply (L μ : ℝ) (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (k : Fin T) :
    gradH_det L μ T u k = hCoord_det L μ T k (u k) := rfl

private lemma hasGradientAt_H_det (L μ : ℝ) {T : ℕ} (hT : 0 < T) (u : PVec T) :
    HasGradientAt (H_det L μ T) (gradH_det L μ T u) u := by
  rw [show H_det L μ T =
      ∑ k : Fin T, hTerm_det L μ T k ∘ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ ℝ) k) from
      funext fun w ↦ by simp [H_det_eq_sum_hTerm_det L μ hT],
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  refine (HasFDerivAt.sum fun (k : Fin T) (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_hTerm_det L μ T k (u k)).hasFDerivAt.comp u
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ ℝ) k).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, gradH_det]

/-- `188.5`-Lipschitz bound for `gradH_det L μ T` when `370 ≤ L / μ`. -/
theorem norm_gradH_det_sub_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hκ : 370 ≤ L / μ)
    (T : ℕ) (u u' : EuclideanSpace ℝ (Fin T)) :
    ‖gradH_det L μ T u - gradH_det L μ T u'‖ ≤ 188.5 * ‖u - u'‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply, gradH_det]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_hCoord_det_sub_le hL hμ hκ T k (u k) (u' k)) 2
  rw [sq_abs, mul_pow, sq_abs] at h2; exact h2

/-- Dual gradient of the two-endpoint coupling term `couplingTerm_det`. -/
def couplingDualGrad_det (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin (2 * (T - 1) * K)) :=
  blockAssemble (2 * (T - 1)) K fun b : Fin (2 * (T - 1)) ↦
    let i : Fin (T - 1) := ⟨b.1 / 2, by omega⟩
    if b.1 % 2 = 0 then
      twoEndVec hK (γ * chainPsi (u ⟨i.1, by omega⟩)) (-γ * chainBarPhi (u ⟨i.1 + 1, by omega⟩))
    else
      twoEndVec hK (γ * chainPsi (-u ⟨i.1, by omega⟩)) (γ * chainBarPhi (-u ⟨i.1 + 1, by omega⟩))

/-- Definitional unfolding of `couplingDualGrad_det`. -/
theorem couplingDualGrad_det_def (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T)) :
    couplingDualGrad_det T K hK γ u =
      blockAssemble (2 * (T - 1)) K fun b : Fin (2 * (T - 1)) ↦
        let i : Fin (T - 1) := ⟨b.1 / 2, by omega⟩
        if b.1 % 2 = 0 then
          twoEndVec hK (γ * chainPsi (u ⟨i.1, by omega⟩)) (-γ * chainBarPhi (u ⟨i.1 + 1, by omega⟩))
        else
          twoEndVec hK (γ * chainPsi (-u ⟨i.1, by omega⟩))
            (γ * chainBarPhi (-u ⟨i.1 + 1, by omega⟩)) :=
  rfl

/-- Inner-product representation `couplingTerm_det = ⟪couplingDualGrad_det, y⟫`. -/
theorem couplingTerm_det_eq_inner (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T)) (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    couplingTerm_det T K hK γ u y = inner ℝ (couplingDualGrad_det T K hK γ u) y := by
  rw [inner_blockSlice_sum, sum_fin_two_mul, couplingTerm_det, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [couplingDualGrad_det]; rw [blockSlice_blockAssemble, blockSlice_blockAssemble]
  simp only [show (2 * i.1) / 2 = i.1 by omega, show (2 * i.1) % 2 = 0 by omega, ↓reduceIte,
    show (2 * i.1 + 1) / 2 = i.1 by omega, show ¬ (2 * i.1 + 1) % 2 = 0 by omega,
    inner_twoEndVec]
  dsimp [bPlus, bMinus]; ring

private lemma hasGradientAt_blockTridiagQuad (T K : ℕ) (α μ : ℝ) (y : DVec T K) :
    HasGradientAt (fun w : DVec T K ↦ (1 / 2) * inner ℝ w (blockTridiagOp T K α μ w))
      (blockTridiagOp T K α μ y) y := by
  let A : DVec T K →L[ℝ] DVec T K := (blockTridiagOp T K α μ).toContinuousLinearMap
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  refine (((hasFDerivAt_id y).inner ℝ (A.hasFDerivAt (x := y))).const_mul (1 / 2)).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    smul_eq_mul, innerSL_apply_apply, A]
  rw [← inner_blockTridiagOp_symm, real_inner_comm ((blockTridiagOp T K α μ) y) v]; ring

/-- Explicit partial gradient `∇_y f(x, y)` of `(detHardProblem L μ Δ ε).f`. -/
def gradY_det (L μ Δ ε : ℝ) (hκ : 370 ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ)) :=
  couplingDualGrad_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ) (gamma_det L μ ε)
      ((lam_det L ε)⁻¹ • x) -
    blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ y

/-- Definitional unfolding of `gradY_det`. -/
theorem gradY_det_def (L μ Δ ε : ℝ) (hκ : 370 ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    gradY_det L μ Δ ε hκ x y =
      couplingDualGrad_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ) (gamma_det L μ ε)
          ((lam_det L ε)⁻¹ • x) -
        blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ y := rfl

private lemma hasGradientAt_detHardProblem_snd {L μ Δ ε : ℝ} (hκ : 370 ≤ L / μ)
    (x : PVec (T_det L Δ ε)) (y : DVec (T_det L Δ ε) (K_det L μ)) :
    HasGradientAt ((detHardProblem L μ Δ ε).f x) (gradY_det L μ Δ ε hκ x y) y := by
  let g := couplingDualGrad_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ)
    (gamma_det L μ ε) ((lam_det L ε)⁻¹ • x)
  rw [show (detHardProblem L μ Δ ε).f x = fun w ↦
      L0_det L * lam_det L ε ^ 2 * H_det L μ (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) +
        inner ℝ g w -
        (1 / 2) * inner ℝ w (blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ w) from
      funext fun w ↦ by rw [detHardProblem_f_eq L μ Δ ε hκ, couplingTerm_det_eq_inner],
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have h2 := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_blockTridiagQuad (T_det L Δ ε) (K_det L μ) (alpha_det L) μ y)
  refine (((innerSL ℝ g).hasFDerivAt.const_add _).sub h2).congr_fderiv ?_
  ext v; simp [gradY_det, g]

/-- Equality `gradY (detHardProblem L μ Δ ε).f x y = gradY_det L μ Δ ε hκ x y`. -/
theorem gradY_detHardProblem_eq {L μ Δ ε : ℝ} (hκ : 370 ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    gradY (detHardProblem L μ Δ ε).f x y = gradY_det L μ Δ ε hκ x y :=
  HasGradientAt.gradY_eq (hasGradientAt_detHardProblem_snd hκ x y)

private def couplingPrimalCoord_det (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (y : DVec T K) (k : Fin T) (t : ℝ) : ℝ :=
  (if h : k.1 + 1 < T then
    γ * (chainPsi t * blk T K (bPlus ⟨k.1, by omega⟩) y ⟨0, hK⟩ +
      chainPsi (-t) * blk T K (bMinus ⟨k.1, by omega⟩) y ⟨0, hK⟩)
  else 0) +
  (if h : 0 < k.1 then
    γ * (-chainBarPhi t * blk T K (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩ +
      chainBarPhi (-t) * blk T K (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩)
  else 0)

/-- Coordinate-wise primal partial derivative of `couplingTerm_det` along `k : Fin T`. -/
def couplingPrimalGradCoord_det (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) (k : Fin T) (t : ℝ) : ℝ :=
  (if h : k.1 + 1 < T then
    γ * (deriv chainPsi t * blockSlice (2 * (T - 1)) K (bPlus ⟨k.1, by omega⟩) y ⟨0, hK⟩ -
      deriv chainPsi (-t) * blockSlice (2 * (T - 1)) K (bMinus ⟨k.1, by omega⟩) y ⟨0, hK⟩)
  else 0) +
  (if h : 0 < k.1 then
    γ * (-deriv chainPhi t *
          blockSlice (2 * (T - 1)) K (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩ -
      deriv chainPhi (-t) *
        blockSlice (2 * (T - 1)) K (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩)
  else 0)

/-- Definitional unfolding of `couplingPrimalGradCoord_det`. -/
theorem couplingPrimalGradCoord_det_def (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) (k : Fin T) (t : ℝ) :
    couplingPrimalGradCoord_det T K hK γ y k t =
      (if h : k.1 + 1 < T then
        γ * (deriv chainPsi t * blockSlice (2 * (T - 1)) K (bPlus ⟨k.1, by omega⟩) y ⟨0, hK⟩ -
          deriv chainPsi (-t) * blockSlice (2 * (T - 1)) K (bMinus ⟨k.1, by omega⟩) y ⟨0, hK⟩)
      else 0) +
      (if h : 0 < k.1 then
        γ * (-deriv chainPhi t *
              blockSlice (2 * (T - 1)) K
                (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩ -
          deriv chainPhi (-t) *
            blockSlice (2 * (T - 1)) K
              (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩)
      else 0) := rfl

private lemma hasDerivAt_dite_zero {P : Prop} [Decidable P] {f : P → ℝ → ℝ} {d : P → ℝ} {t : ℝ}
    (hf : ∀ h : P, HasDerivAt (f h) (d h) t) :
    HasDerivAt (fun s ↦ if h : P then f h s else 0) (if h : P then d h else 0) t := by
  by_cases p : P <;> simp only [p, ↓reduceDIte]; exacts [hf p, hasDerivAt_const t 0]

private lemma hasDerivAt_couplingPrimalCoord_det (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (y : DVec T K) (k : Fin T) (t : ℝ) :
    HasDerivAt (couplingPrimalCoord_det T K hK γ y k)
      (couplingPrimalGradCoord_det T K hK γ y k t) t := by
  have hp1 := (differentiable_chainPsi t).hasDerivAt
  have hp2 := hasDerivAt_neg_comp (differentiable_chainPsi (-t)).hasDerivAt
  have hb1 := hasDerivAt_chainBarPhi' t
  have hb2 := hasDerivAt_neg_comp (hasDerivAt_chainBarPhi' (-t))
  unfold couplingPrimalCoord_det couplingPrimalGradCoord_det
  refine (hasDerivAt_dite_zero fun _ ↦ ?_).add (hasDerivAt_dite_zero fun _ ↦ ?_)
  · convert (((hp1.mul_const _).add (hp2.mul_const _)).const_mul γ) using 1; ring
  · convert ((((hb1.neg).mul_const _).add (hb2.mul_const _)).const_mul γ) using 1; ring

private lemma couplingTerm_det_eq_sum_primal (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : PVec T) (y : DVec T K) :
    couplingTerm_det T K hK γ u y = ∑ k : Fin T, couplingPrimalCoord_det T K hK γ y k (u k) := by
  unfold couplingPrimalCoord_det
  rw [Finset.sum_add_distrib, sum_fin_init_dite, sum_fin_tail_dite, ← Finset.sum_add_distrib,
    couplingTerm_det, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [show (⟨i.1 + 1 - 1, by omega⟩ : Fin (T - 1)) = i from Fin.ext (Nat.add_sub_cancel _ _)]
  ring

/-- Primal gradient of `couplingTerm_det` with respect to `u : EuclideanSpace ℝ (Fin T)`. -/
def couplingPrimalGrad_det (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T))
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun k : Fin T ↦ couplingPrimalGradCoord_det T K hK γ y k (u k)

/-- Definitional unfolding of `couplingPrimalGrad_det`. -/
theorem couplingPrimalGrad_det_def (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T))
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) :
    couplingPrimalGrad_det T K hK γ u y =
      WithLp.toLp 2 fun k : Fin T ↦ couplingPrimalGradCoord_det T K hK γ y k (u k) := rfl

/-- Coordinate evaluation of `couplingPrimalGrad_det`. -/
@[simp]
theorem couplingPrimalGrad_det_apply (T K : ℕ) (hK : 1 ≤ K) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin T))
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1) * K))) (k : Fin T) :
    couplingPrimalGrad_det T K hK γ u y k = couplingPrimalGradCoord_det T K hK γ y k (u k) := rfl

/-- Explicit partial gradient `∇_x f(x, y)` of `(detHardProblem L μ Δ ε).f`. -/
def gradX_det (L μ Δ ε : ℝ) (hκ : 370 ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    EuclideanSpace ℝ (Fin (T_det L Δ ε)) :=
  (L0_det L * lam_det L ε) • gradH_det L μ (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) +
    (lam_det L ε)⁻¹ • couplingPrimalGrad_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ)
      (gamma_det L μ ε) ((lam_det L ε)⁻¹ • x) y

/-- Definitional unfolding of `gradX_det`. -/
theorem gradX_det_def (L μ Δ ε : ℝ) (hκ : 370 ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    gradX_det L μ Δ ε hκ x y =
      (L0_det L * lam_det L ε) • gradH_det L μ (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) +
        (lam_det L ε)⁻¹ • couplingPrimalGrad_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ)
          (gamma_det L μ ε) ((lam_det L ε)⁻¹ • x) y := rfl

/-- `HasGradientAt` witness for `w ↦ (detHardProblem L μ Δ ε).f w y` at `x`. -/
theorem hasGradientAt_detHardProblem_fst {L μ Δ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370))
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    HasGradientAt (fun w ↦ (detHardProblem L μ Δ ε).f w y) (gradX_det L μ Δ ε hκ x y) x := by
  have hT : 0 < T_det L Δ ε := lt_of_lt_of_le (by norm_num) (two_le_T_det hε hreg)
  have hlam : lam_det L ε ≠ 0 := (lam_det_pos hL hε).ne'
  let sc : PVec (T_det L Δ ε) →L[ℝ] PVec (T_det L Δ ε) :=
    (lam_det L ε)⁻¹ • ContinuousLinearMap.id ℝ _
  rw [show (fun w ↦ (detHardProblem L μ Δ ε).f w y) =
      ((fun u ↦ L0_det L * lam_det L ε ^ 2 * H_det L μ (T_det L Δ ε) u) ∘ sc +
        ∑ k : Fin (T_det L Δ ε),
          couplingPrimalCoord_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ)
            (gamma_det L μ ε) y k ∘
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T_det L Δ ε) ↦ ℝ) k).comp sc)) -
      fun _ ↦ (1 / 2) * inner ℝ y (blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ y) from
      funext fun w ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Function.comp_apply,
          ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          PiLp.proj_apply, sc]
        rw [detHardProblem_f_eq L μ Δ ε hκ, couplingTerm_det_eq_sum_primal],
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hH := ((Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_H_det L μ hT ((lam_det L ε)⁻¹ • x))).comp x sc.hasFDerivAt).const_mul
    (L0_det L * lam_det L ε ^ 2)
  have hC := HasFDerivAt.sum fun (k : Fin (T_det L Δ ε)) (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_couplingPrimalCoord_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ)
      (gamma_det L μ ε) y k (((lam_det L ε)⁻¹ • x) k)).hasFDerivAt.comp x
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T_det L Δ ε) ↦ ℝ) k).comp sc).hasFDerivAt
  refine ((hH.add hC).sub_const _).congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sum_apply,
    ContinuousLinearMap.toSpanSingleton_apply,
    PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, gradX_det, gradH_det, PiLp.add_apply,
    couplingPrimalGrad_det, sc]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : L0_det L * lam_det L ε ^ 2 * ((lam_det L ε)⁻¹ * v k * hCoord_det L μ (T_det L Δ ε) k
      ((lam_det L ε)⁻¹ * x k)) =
      v k * (L0_det L * lam_det L ε * hCoord_det L μ (T_det L Δ ε) k ((lam_det L ε)⁻¹ * x k)) := by
    field_simp [hlam]
  linarith

/-- Equality `gradX (detHardProblem L μ Δ ε).f x y = gradX_det L μ Δ ε hκ x y`. -/
theorem gradX_detHardProblem_eq {L μ Δ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370))
    (x : EuclideanSpace ℝ (Fin (T_det L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_det L Δ ε - 1) * K_det L μ))) :
    gradX (detHardProblem L μ Δ ε).f x y = gradX_det L μ Δ ε hκ x y :=
  HasGradientAt.gradX_eq (hasGradientAt_detHardProblem_fst hL hε hκ hreg x y)

end Gradients

end Papers.arxiv_2609_30877

end
