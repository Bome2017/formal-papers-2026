module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunghyeon Jo, "An Improved Upper Bound for
   Multicolour Ramsey Numbers", arXiv:2609.04596, https://arxiv.org/abs/2609.04596. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04596.EntropyPotential
public import Papers.arxiv_2609_04596.BookLemma

/-!
# Parameter Selection for Off-Diagonal Ramsey Induction

This module formalizes the absolute constants, parameter definitions, and parameter selection
estimates from Section 4 of Sunghyeon Jo, "An Improved Upper Bound for Multicolour
Ramsey Numbers" (`arXiv:2609.04596`).

## Main declarations

- `Papers.arxiv_2609_04596.paramA`, `Papers.arxiv_2609_04596.paramZeta`,
  `Papers.arxiv_2609_04596.paramGamma`, `Papers.arxiv_2609_04596.paramB`,
  `Papers.arxiv_2609_04596.paramCrnd`, `Papers.arxiv_2609_04596.paramK0`: concrete absolute
  constants satisfying the paper's hierarchy of inequalities.
- `Papers.arxiv_2609_04596.thetaRD`, `Papers.arxiv_2609_04596.calTRD`: the relative spine-size
  scale `θ_{r,d}` and minimum threshold `𝒯_{r,d}`.
- `Papers.arxiv_2609_04596.paramGammaTheta`, `Papers.arxiv_2609_04596.paramEta`,
  `Papers.arxiv_2609_04596.paramT`, `Papers.arxiv_2609_04596.paramSStar`,
  `Papers.arxiv_2609_04596.paramP`, `Papers.arxiv_2609_04596.paramDelta`,
  `Papers.arxiv_2609_04596.paramLam0`: the inductive book and regularization parameters.
- `Papers.arxiv_2609_04596.parameter_selection_bounds`: verification of all book-parameter
  hypotheses, density windows, `bookPi`, `bookXi`, and rounding margins.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eq:constant-choice}`: `paramA`, `paramZeta`, `paramGamma`, `constant_choice_ineq`.
- `\label{eq:theta}`, `\label{eq:T}`: `thetaRD`, `calTRD`.
- `\label{eq:Gamma-eta}`: `paramGammaTheta`, `paramEta`.
- `\label{lem:parameters}`: `parameter_selection_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_04596

/-! ### 1. Concrete Hierarchy of Absolute Constants -/

section Constants

/-- Absolute constant `A` in `λ₀ = A L^2 / θ_{r,d}`. -/
noncomputable def paramA : ℝ := 10000

/-- Absolute slack coefficient `ζ` in `δ_i = ζ p_i θ_{r,d}`. -/
noncomputable def paramZeta : ℝ := 1 / 10000

/-- Absolute saving ratio `γ` in `Γ = γ θ_{r,d}`. -/
noncomputable def paramGamma : ℝ := 1 / 1000000

/-- Auxiliary constant `C_{L,0}` bounding `L / log(2r)` up to `log(1/b)`. -/
noncomputable def paramCL0 : ℝ := Real.log (3 / paramZeta) + 8

/-- Absolute spine-scale constant `b ∈ (0, 1)`, chosen small enough relative to `C₀`,
`paramA`, `paramZeta`, and `paramGamma`. -/
noncomputable def paramB (C₀ : ℝ) : ℝ :=
  min (1 / 1024)
    ((1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1))) ^ 3)

/-- Absolute rounding margin constant `C_{rnd}`. -/
noncomputable def paramCrnd : ℝ := 1000000000000

/-- Absolute lower threshold constant `K₀` for `m ≥ K₀ 𝒯_{r,d}`. -/
noncomputable def paramK0 (C₀ : ℝ) : ℝ :=
  max (2 * paramCrnd / ((paramB C₀) ^ 2 * (Real.log 12) ^ 2))
    (max (1000000 : ℝ)
      (max (64 * Real.log (1 / (16 * paramGamma * paramB C₀)) + 10000)
        ((2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
          (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 + 1) / (paramB C₀) ^ 3)))

/-- Definitional unfolding of `paramA`. -/
lemma paramA_def : paramA = 10000 := rfl

/-- Definitional unfolding of `paramZeta`. -/
lemma paramZeta_def : paramZeta = 1 / 10000 := rfl

/-- Definitional unfolding of `paramGamma`. -/
lemma paramGamma_def : paramGamma = 1 / 1000000 := rfl

/-- Definitional unfolding of `paramCL0`. -/
lemma paramCL0_def : paramCL0 = Real.log (3 / paramZeta) + 8 := rfl

/-- Definitional unfolding of `paramB`. -/
lemma paramB_def (C₀ : ℝ) :
    paramB C₀ = min (1 / 1024)
      ((1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1))) ^ 3) := rfl

/-- Definitional unfolding of `paramCrnd`. -/
lemma paramCrnd_def : paramCrnd = 1000000000000 := rfl

/-- Definitional unfolding of `paramK0`. -/
lemma paramK0_def (C₀ : ℝ) :
    paramK0 C₀ = max (2 * paramCrnd / ((paramB C₀) ^ 2 * (Real.log 12) ^ 2))
      (max (1000000 : ℝ)
        (max (64 * Real.log (1 / (16 * paramGamma * paramB C₀)) + 10000)
          ((2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
            (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 + 1) / (paramB C₀) ^ 3))) := rfl

/-- Strict positivity of `paramA`. -/
lemma paramA_pos : 0 < paramA := by rw [paramA_def]; norm_num

/-- Strict positivity of `paramZeta`. -/
lemma paramZeta_pos : 0 < paramZeta := by rw [paramZeta_def]; norm_num

/-- Strict positivity of `paramGamma`. -/
lemma paramGamma_pos : 0 < paramGamma := by rw [paramGamma_def]; norm_num

/-- Hierarchy inequalities satisfied by the absolute constants `paramGamma`, `paramZeta`, and
`paramA`. -/
lemma constant_choice_ineq :
    130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA < 1 / 576 ∧
      paramGamma < (1 : ℝ) / 1000 := by
  rw [paramGamma_def, paramZeta_def, paramA_def]; constructor <;> norm_num

/-- Rounding-margin lower bounds guaranteed by `paramCrnd`. -/
lemma paramCrnd_rounding_margin :
    1 ≤ 6 * paramGamma ^ 2 * paramCrnd ∧
      1 ≤ (1 / 576 - (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
        paramCrnd / 2 := by
  rw [paramGamma_def, paramZeta_def, paramA_def, paramCrnd_def]; constructor <;> norm_num

/-- Lower bound `8 ≤ paramCL0`. -/
lemma paramCL0_ge8 : 8 ≤ paramCL0 := by
  rw [paramCL0_def, paramZeta_def]
  have h1 : 0 ≤ Real.log (3 / ((1 : ℝ) / 10000)) := Real.log_nonneg (by norm_num)
  linarith

/-- Strict positivity of `paramB C₀` for `0 < C₀`. -/
lemma paramB_pos {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < paramB C₀ := by
  rw [paramB_def]
  refine lt_min (by norm_num) (pow_pos (div_pos zero_lt_one ?_) 3)
  have hA := paramA_pos; have hCL := paramCL0_ge8; positivity

/-- Upper bound `paramB C₀ ≤ 1 / 1024`. -/
lemma paramB_le_one_div_1024 (C₀ : ℝ) : paramB C₀ ≤ 1 / 1024 := min_le_left _ _

/-- Strict upper bound `paramB C₀ < 1`. -/
lemma paramB_lt_one (C₀ : ℝ) : paramB C₀ < 1 :=
  (paramB_le_one_div_1024 C₀).trans_lt (by norm_num)

/-- Lower bound `1000000 ≤ paramK0 C₀`. -/
lemma paramK0_ge_mill (C₀ : ℝ) : (1000000 : ℝ) ≤ paramK0 C₀ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Lower bound `1 ≤ paramK0 C₀`. -/
lemma paramK0_ge_one (C₀ : ℝ) : 1 ≤ paramK0 C₀ :=
  (by norm_num : (1 : ℝ) ≤ 1000000).trans (paramK0_ge_mill C₀)

end Constants

/-! ### 2. Inductive Scale and Parameter Definitions -/

section ParameterDefs

/-- Relative spine-size scale
`θ_{r,d} = b / (r^(d/(d-1)) * d^(2d/(d-1)) * (log(2rd))^(2/(d-1)))`. -/
noncomputable def thetaRD (C₀ : ℝ) (r d : ℕ) : ℝ :=
  paramB C₀ / ((r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
    (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
    (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)))

/-- Definitional unfolding of `thetaRD`. -/
lemma thetaRD_def (C₀ : ℝ) (r d : ℕ) :
    thetaRD C₀ r d = paramB C₀ / ((r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1))) := rfl

/-- Minimum-coordinate threshold
`𝒯_{r,d} = r^((2d^2-1)/(d-1)^2) * d^(2d(2d-1)/(d-1)^2) * (log(2rd))^(2d^2/(d-1)^2)`. -/
noncomputable def calTRD (r d : ℕ) : ℝ :=
  (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) *
    (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
    (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `calTRD`. -/
lemma calTRD_def (r d : ℕ) :
    calTRD r d = (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) *
      (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) := rfl

/-- Inductive potential saving rate `Γ = γ θ_{r,d}`. -/
noncomputable def paramGammaTheta (C₀ : ℝ) (r d : ℕ) : ℝ := paramGamma * thetaRD C₀ r d

/-- Weighted regularization slack `η = 16 Γ / r`. -/
noncomputable def paramEta (C₀ : ℝ) (r d : ℕ) : ℝ := 16 * paramGammaTheta C₀ r d / (r : ℝ)

/-- Spine size `t = ⌊θ_{r,d} * minCoord k⌋`. -/
noncomputable def paramT (C₀ : ℝ) {r : ℕ} [NeZero r] (d : ℕ) (k : Fin r → ℕ) : ℕ :=
  Nat.floor (thetaRD C₀ r d * minCoord (fun i ↦ (k i : ℝ)))

/-- Regularization stopping size `s_* = ⌈4 Γ r * minCoord k⌉`. -/
noncomputable def paramSStar (C₀ : ℝ) {r : ℕ} [NeZero r] (d : ℕ) (k : Fin r → ℕ) : ℕ :=
  Nat.ceil (4 * paramGammaTheta C₀ r d * (r : ℝ) * minCoord (fun i ↦ (k i : ℝ)))

/-- Baseline densities `p_i = q_i - 2 η` where `q_i = k_i / ∑ j, k_j`. -/
noncomputable def paramP (C₀ : ℝ) {r : ℕ} (d : ℕ) (k : Fin r → ℕ) (i : Fin r) : ℝ :=
  (k i : ℝ) / (∑ j, (k j : ℝ)) - 2 * paramEta C₀ r d

/-- Book density slacks `δ_i = ζ p_i θ_{r,d}`. -/
noncomputable def paramDelta (C₀ : ℝ) {r : ℕ} (d : ℕ) (k : Fin r → ℕ) (i : Fin r) : ℝ :=
  paramZeta * paramP C₀ d k i * thetaRD C₀ r d

/-- Boost threshold `λ₀ = A (max_i log(1 / δ_i))^2 / θ_{r,d}`. -/
noncomputable def paramLam0 (C₀ : ℝ) {r : ℕ} (d : ℕ) (k : Fin r → ℕ) : ℝ :=
  paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d

/-- Definitional unfolding of `paramGammaTheta`. -/
lemma paramGammaTheta_def (C₀ : ℝ) (r d : ℕ) :
    paramGammaTheta C₀ r d = paramGamma * thetaRD C₀ r d := rfl

/-- Definitional unfolding of `paramEta`. -/
lemma paramEta_def (C₀ : ℝ) (r d : ℕ) :
    paramEta C₀ r d = 16 * paramGammaTheta C₀ r d / (r : ℝ) := rfl

/-- Definitional unfolding of `paramT`. -/
lemma paramT_def (C₀ : ℝ) {r : ℕ} [NeZero r] (d : ℕ) (k : Fin r → ℕ) :
    paramT C₀ d k = Nat.floor (thetaRD C₀ r d * minCoord (fun i ↦ (k i : ℝ))) := rfl

/-- Definitional unfolding of `paramSStar`. -/
lemma paramSStar_def (C₀ : ℝ) {r : ℕ} [NeZero r] (d : ℕ) (k : Fin r → ℕ) :
    paramSStar C₀ d k =
      Nat.ceil (4 * paramGammaTheta C₀ r d * (r : ℝ) * minCoord (fun i ↦ (k i : ℝ))) := rfl

/-- Definitional unfolding of `paramP`. -/
lemma paramP_def (C₀ : ℝ) {r : ℕ} (d : ℕ) (k : Fin r → ℕ) (i : Fin r) :
    paramP C₀ d k i = (k i : ℝ) / (∑ j, (k j : ℝ)) - 2 * paramEta C₀ r d := rfl

/-- Definitional unfolding of `paramDelta`. -/
lemma paramDelta_def (C₀ : ℝ) {r : ℕ} (d : ℕ) (k : Fin r → ℕ) (i : Fin r) :
    paramDelta C₀ d k i = paramZeta * paramP C₀ d k i * thetaRD C₀ r d := rfl

/-- Definitional unfolding of `paramLam0`. -/
lemma paramLam0_def (C₀ : ℝ) {r : ℕ} (d : ℕ) (k : Fin r → ℕ) :
    paramLam0 C₀ d k = paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d := rfl

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h12 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  rw [Real.exp_neg] at h12
  have h_half : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [← inv_inv (2 : ℝ), lt_inv_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h12
  calc Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ < 2 ^ 2 := by gcongr
    _ = 4 := by norm_num

/-- Lower bound `1 ≤ Real.log (2 * r)` for `r ≥ 2`. -/
lemma log_two_mul_r_ge_one {r : ℕ} (hr : 2 ≤ r) : 1 ≤ Real.log (2 * (r : ℝ)) := by
  have h4 : (4 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * r)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * (r : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) (exp_one_lt_four.le.trans h4)

private lemma log_two_r_d_ge_log12 {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    Real.log 12 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := by
  refine Real.log_le_log (by norm_num) ?_
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- Strict lower bound `1 < Real.log (2 * r * d)` for `r ≥ 2` and `d ≥ 3`. -/
lemma log_two_r_d_gt_one {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    1 < Real.log (2 * (r : ℝ) * (d : ℝ)) := by
  have h12 : (12 : ℝ) ≤ 2 * (r : ℝ) * (d : ℝ) := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
        Real.log_lt_log (Real.exp_pos 1) ((exp_one_lt_four.trans (by norm_num)).trans_le h12)

/-- Upper bound `d ≤ 2 * r` when `r ≥ 2` and `d ≤ max 3 (Real.log (2 * r))`. -/
lemma d_le_two_mul_r {r d : ℕ} (hr : 2 ≤ r)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ)))) : d ≤ 2 * r := by
  have hreal : (d : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
    rcases le_max_iff.mp hd_max with hd3 | hdlog
    · exact hd3.trans (by exact_mod_cast (by omega : 3 ≤ 2 * r))
    · have hlog : Real.log (2 * (r : ℝ)) ≤ 2 * (r : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      exact hdlog.trans (by push_cast; linarith)
  exact Nat.cast_le.mp hreal

/-- Upper bound `Real.log (2 * r * d) ≤ 2 * Real.log (2 * r)` when `r ≥ 2`, `d ≥ 3`, and
`d ≤ max 3 (Real.log (2 * r))`. -/
lemma log_two_r_d_le_two_log_two_r {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ)))) :
    Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ 2 * Real.log (2 * (r : ℝ)) := by
  have hd2r : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast d_le_two_mul_r hr hd_max
  have hprod : 2 * (r : ℝ) * (d : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := by nlinarith
  calc Real.log (2 * (r : ℝ) * (d : ℝ))
      ≤ Real.log ((2 * (r : ℝ)) ^ 2) := Real.log_le_log (by positivity) hprod
    _ = 2 * Real.log (2 * (r : ℝ)) := by rw [Real.log_pow, Nat.cast_ofNat]

/-- Strict positivity of `thetaRD C₀ r d` for `0 < C₀`, `r ≥ 2`, and `d ≥ 3`. -/
lemma thetaRD_pos {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    0 < thetaRD C₀ r d := by
  rw [thetaRD_def]
  have hlog := lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)
  exact div_pos (paramB_pos hC₀) (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos hlog _))

/-- Upper bound `thetaRD C₀ r d ≤ paramB C₀ / r` for `0 < C₀`, `r ≥ 2`, and `d ≥ 3`. -/
lemma thetaRD_le_div_r {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    thetaRD C₀ r d ≤ paramB C₀ / (r : ℝ) := by
  rw [thetaRD_def]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have h1 : (r : ℝ) ≤ (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    conv_lhs => rw [← Real.rpow_one (r : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hr1 ((one_le_div hd_sub_pos).mpr (by linarith))
  have h2 : 1 ≤ (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) := Real.one_le_rpow hd1 (by positivity)
  have h3 : 1 ≤ (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_le_rpow (log_two_r_d_gt_one hr hd).le (by positivity)
  have hden : (r : ℝ) ≤ (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
    calc (r : ℝ) = (r : ℝ) * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity)) h3 zero_le_one
          (by positivity)
  exact div_le_div_of_nonneg_left (paramB_pos hC₀).le hr_pos hden

/-- Strict upper bound `thetaRD C₀ r d < paramB C₀` for `0 < C₀`, `r ≥ 2`, and `d ≥ 3`. -/
lemma thetaRD_lt_paramB {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    thetaRD C₀ r d < paramB C₀ := by
  refine (thetaRD_le_div_r hC₀ hr hd).trans_lt ?_
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_lt_self (paramB_pos hC₀) (by linarith)

/-- Strict positivity of `calTRD r d` for `r ≥ 2` and `d ≥ 3`. -/
lemma calTRD_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) : 0 < calTRD r d := by
  rw [calTRD_def]
  have hlog : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
    lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos hlog _)

/-- Lower bound `1 ≤ calTRD r d` for `r ≥ 2` and `d ≥ 3`. -/
lemma calTRD_ge_one {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) : 1 ≤ calTRD r d := by
  rw [calTRD_def]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog1 : 1 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := (log_two_r_d_gt_one hr hd).le
  have h1 : 1 ≤ (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) :=
    Real.one_le_rpow hr1 (div_nonneg (by nlinarith) (sq_nonneg _))
  have h2 : 1 ≤ (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) :=
    Real.one_le_rpow hd1 (div_nonneg (by nlinarith) (sq_nonneg _))
  have h3 : 1 ≤ (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) :=
    Real.one_le_rpow hlog1 (by positivity)
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity)) h3 zero_le_one
        (by positivity)

end ParameterDefs

/-! ### 3. Window, Scale, and Parameter Selection Bounds -/

section ParameterLemmas

/-- Lower bound `maxCoord k * (r + 1) / 2 < ∑ j, k j` when `r ≥ 2` and `ramseyPotential k > 0`. -/
lemma sum_gt_maxCoord_mul_r_add_one_div_two {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {k : Fin r → ℕ} (hψ : 0 < ramseyPotential (fun i ↦ (k i : ℝ))) :
    maxCoord (fun i ↦ (k i : ℝ)) * ((r : ℝ) + 1) / 2 < ∑ j, (k j : ℝ) := by
  let kf : Fin r → ℝ := fun i ↦ (k i : ℝ)
  set m : ℝ := minCoord kf
  set M : ℝ := maxCoord kf
  set B : ℝ := ∑ j, kf j
  have hM_lt : M < 2 * m := by linarith [two_mul_min_sub_max_pos_of_ramseyPotential_pos hψ]
  obtain ⟨jM, hjM⟩ := exists_maxCoord_eq kf
  have hrest : ((r : ℝ) - 1) * m ≤ ∑ j ∈ Finset.univ.erase jM, kf j := by
    calc ((r : ℝ) - 1) * m
        = ∑ _j ∈ Finset.univ.erase jM, m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jM),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
            Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.univ.erase jM, kf j := Finset.sum_le_sum fun j _ ↦ minCoord_le kf j
  have hsplit : B = M + ∑ j ∈ Finset.univ.erase jM, kf j := by
    change ∑ j, kf j = maxCoord kf + _
    rw [← hjM]
    exact (Finset.add_sum_erase Finset.univ kf (Finset.mem_univ jM)).symm
  have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  nlinarith

/-- Uniform frequency window `1 / (2r) < k i / ∑ j, k j < 2 / (r + 1)` when `r ≥ 2`, `k i ≥ 1`,
and `ramseyPotential k > 0`. -/
lemma q_window_of_potential_pos {r : ℕ} [NeZero r] (hr : 2 ≤ r) {k : Fin r → ℕ}
    (hk : ∀ i, 1 ≤ k i) (hψ : 0 < ramseyPotential (fun i ↦ (k i : ℝ))) :
    ∀ i, 1 / (2 * (r : ℝ)) < (k i : ℝ) / (∑ j, (k j : ℝ)) ∧
      (k i : ℝ) / (∑ j, (k j : ℝ)) < 2 / ((r : ℝ) + 1) := by
  let kf : Fin r → ℝ := fun i ↦ (k i : ℝ)
  set m : ℝ := minCoord kf
  set M : ℝ := maxCoord kf
  set B : ℝ := ∑ j, kf j
  have hM_lt : M < 2 * m := by linarith [two_mul_min_sub_max_pos_of_ramseyPotential_pos hψ]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hB_lt : B < 2 * (r : ℝ) * m := by
    calc B = ∑ j : Fin r, kf j := rfl
      _ ≤ ∑ _j : Fin r, M := Finset.sum_le_sum fun j _ ↦ le_maxCoord kf j
      _ = (r : ℝ) * M := by simp
      _ < (r : ℝ) * (2 * m) := mul_lt_mul_of_pos_left hM_lt hr_pos
      _ = 2 * (r : ℝ) * m := by ring
  have hB_pos : 0 < B :=
    Finset.sum_pos (fun j _ ↦ Nat.cast_pos.mpr (hk j)) Finset.univ_nonempty
  have hB_gt : M * ((r : ℝ) + 1) / 2 < B := sum_gt_maxCoord_mul_r_add_one_div_two hr hψ
  intro i
  constructor
  · rw [div_lt_div_iff₀ (by positivity) hB_pos]
    have hki : m ≤ kf i := minCoord_le kf i
    calc 1 * B = B := one_mul B
      _ < 2 * (r : ℝ) * m := hB_lt
      _ ≤ 2 * (r : ℝ) * kf i := mul_le_mul_of_nonneg_left hki (by positivity)
      _ = kf i * (2 * (r : ℝ)) := by ring
  · rw [div_lt_div_iff₀ hB_pos (by positivity)]
    have hki : kf i ≤ M := le_maxCoord kf i
    calc kf i * ((r : ℝ) + 1) ≤ M * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_right hki (by positivity)
      _ < 2 * B := by linarith

private lemma bookRho_upper_bound {r : ℕ} (hr : 2 ≤ r) :
    bookRho r ≤ 4 * (r : ℝ) * Real.log (2 * (r : ℝ)) := by
  rw [bookRho_def, SimpleGraph.yangMaoBeta_def]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hrew : (r : ℝ) / (1 / (4 * (r : ℝ) * 2 ^ (r - 1) * ((r : ℝ) + 1))) =
      4 * (r : ℝ) ^ 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (r - 1) := by field_simp [hr_pos.ne']
  rw [hrew]
  have hr1 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hpow : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
  have hbound : 4 * (r : ℝ) ^ 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (r - 1) ≤
      (2 * (r : ℝ)) ^ 3 * (2 : ℝ) ^ r := by
    have h1 : 4 * (r : ℝ) ^ 2 * ((r : ℝ) + 1) ≤ (2 * (r : ℝ)) ^ 3 := by nlinarith
    exact mul_le_mul h1 hpow (by positivity) (by positivity)
  have hlog : Real.log (4 * (r : ℝ) ^ 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (r - 1)) ≤
      3 * Real.log (2 * (r : ℝ)) + (r : ℝ) * Real.log 2 := by
    calc Real.log (4 * (r : ℝ) ^ 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (r - 1))
        ≤ Real.log ((2 * (r : ℝ)) ^ 3 * (2 : ℝ) ^ r) := Real.log_le_log (by positivity) hbound
      _ = Real.log ((2 * (r : ℝ)) ^ 3) + Real.log ((2 : ℝ) ^ r) :=
          Real.log_mul (by positivity) (by positivity)
      _ = 3 * Real.log (2 * (r : ℝ)) + (r : ℝ) * Real.log 2 := by
          rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  have hlog2 : Real.log 2 ≤ Real.log (2 * (r : ℝ)) := Real.log_le_log (by norm_num)
    (by exact_mod_cast (by omega : 2 ≤ 2 * r))
  have hlog2r_nn : 0 ≤ Real.log (2 * (r : ℝ)) := zero_le_one.trans (log_two_mul_r_ge_one hr)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

private lemma thetaRD_sq_mul_calTRD_ge (C₀ : ℝ) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    (paramB C₀) ^ 2 * (Real.log 12) ^ 2 ≤ (thetaRD C₀ r d) ^ 2 * calTRD r d := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  set ell : ℝ := Real.log (2 * (r : ℝ) * (d : ℝ))
  have hell_gt1 : 1 < ell := log_two_r_d_gt_one hr hd
  have hell_pos : 0 < ell := lt_trans zero_lt_one hell_gt1
  set D : ℝ := (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) * ell ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hD_sq : D ^ 2 = (r : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (4 * (d : ℝ) / ((d : ℝ) - 1)) * ell ^ ((4 : ℝ) / ((d : ℝ) - 1)) := by
    dsimp only [D]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _), ← Real.rpow_natCast ((d : ℝ) ^ _),
      ← Real.rpow_natCast (ell ^ _), ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hd_pos.le,
      ← Real.rpow_mul hell_pos.le]
    simp only [Nat.cast_ofNat]; ring_nf
  have hprod : (thetaRD C₀ r d) ^ 2 * calTRD r d = (paramB C₀) ^ 2 * (calTRD r d / D ^ 2) := by
    rw [thetaRD_def]; change (paramB C₀ / D) ^ 2 * calTRD r d = _; ring
  have hdiv_r : (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) /
      (r : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) =
      (r : ℝ) ^ ((2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) := by
    rw [← Real.rpow_sub hr_pos]; congr 1; field_simp [hd_sub_pos.ne']; ring
  have hdiv_d : (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) /
      (d : ℝ) ^ (4 * (d : ℝ) / ((d : ℝ) - 1)) =
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1) ^ 2) := by
    rw [← Real.rpow_sub hd_pos]; congr 1; field_simp [hd_sub_pos.ne']; ring
  have hdiv_ell : ell ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) / ell ^ ((4 : ℝ) / ((d : ℝ) - 1)) =
      ell ^ (2 + 2 / ((d : ℝ) - 1) ^ 2) := by
    rw [← Real.rpow_sub hell_pos]; congr 1; field_simp [hd_sub_pos.ne']; ring
  have hT_div : calTRD r d / D ^ 2 =
      (r : ℝ) ^ ((2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1) ^ 2) * ell ^ (2 + 2 / ((d : ℝ) - 1) ^ 2) := by
    rw [calTRD_def, hD_sq]
    change ((r : ℝ) ^ _ * (d : ℝ) ^ _ * ell ^ _) /
      ((r : ℝ) ^ _ * (d : ℝ) ^ _ * ell ^ _) = _
    rw [div_eq_mul_inv, mul_inv, mul_inv, ← hdiv_r, ← hdiv_d, ← hdiv_ell]; ring
  have hr_ge : 1 ≤ (r : ℝ) ^ ((2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) :=
    Real.one_le_rpow hr1 (div_nonneg (by linarith) (sq_nonneg _))
  have hd_ge : 1 ≤ (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1) ^ 2) :=
    Real.one_le_rpow hd1 (by positivity)
  have hell_ge : (Real.log 12) ^ 2 ≤ ell ^ (2 + 2 / ((d : ℝ) - 1) ^ 2) := by
    have h1 : (Real.log 12) ^ 2 ≤ ell ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (log_two_r_d_ge_log12 hr hd) 2
    have h2 : ell ^ (2 : ℝ) ≤ ell ^ (2 + 2 / ((d : ℝ) - 1) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hell_gt1.le
        (by linarith [div_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (sq_nonneg ((d : ℝ) - 1))])
    exact h1.trans h2
  have hmain : (Real.log 12) ^ 2 ≤ calTRD r d / D ^ 2 := by
    rw [hT_div]
    calc (Real.log 12) ^ 2 = 1 * 1 * (Real.log 12) ^ 2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hr_ge hd_ge zero_le_one (by positivity))
          hell_ge (sq_nonneg _) (by positivity)
  rw [hprod]; exact mul_le_mul_of_nonneg_left hmain (sq_nonneg (paramB C₀))

private lemma thetaRD_rpow_sub_div {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    (thetaRD C₀ r d) ^ (((d : ℝ) - 1) / (d : ℝ)) =
      (paramB C₀) ^ (((d : ℝ) - 1) / (d : ℝ)) /
        ((r : ℝ) * (d : ℝ) ^ 2 * (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / (d : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
    lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)
  set τ : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hden_pos : 0 < (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by positivity
  rw [thetaRD_def, Real.div_rpow (paramB_pos hC₀).le hden_pos.le]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hlog_pos.le]
  have e1 : (d : ℝ) / ((d : ℝ) - 1) * τ = 1 := by
    dsimp only [τ]; field_simp [hd_pos.ne', hd_sub_pos.ne']
  have e2 : 2 * (d : ℝ) / ((d : ℝ) - 1) * τ = 2 := by
    dsimp only [τ]; field_simp [hd_pos.ne', hd_sub_pos.ne']
  have e3 : (2 : ℝ) / ((d : ℝ) - 1) * τ = (2 : ℝ) / (d : ℝ) := by
    dsimp only [τ]; field_simp [hd_pos.ne', hd_sub_pos.ne']
  rw [e1, e2, e3, Real.rpow_one, Real.rpow_two]

private lemma thetaRD_inv_rpow_bound {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d) :
    (r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
        (thetaRD C₀ r d) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) =
      (paramB C₀) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) *
        (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) *
        (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((4 * (d : ℝ) - 2) / ((d : ℝ) - 1) ^ 2) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
    lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)
  set D : ℝ := (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hD_pos : 0 < D := by positivity
  set s : ℝ := (2 * (d : ℝ) - 1) / ((d : ℝ) - 1)
  have hinv : (thetaRD C₀ r d) ^ (-s) = (paramB C₀) ^ (-s) * D ^ s := by
    rw [thetaRD_def, show paramB C₀ / D = paramB C₀ * D⁻¹ from div_eq_mul_inv _ _,
      Real.mul_rpow (paramB_pos hC₀).le (inv_nonneg.mpr hD_pos.le), Real.inv_rpow hD_pos.le,
      ← Real.rpow_neg hD_pos.le, neg_neg]
  have hD_s : D ^ s = (r : ℝ) ^ ((d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
      (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((4 * (d : ℝ) - 2) / ((d : ℝ) - 1) ^ 2) := by
    dsimp only [D]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hlog_pos.le]
    congr 1
    · congr 1
      · congr 1; dsimp only [s]; field_simp [hd_sub_pos.ne']
      · congr 1; dsimp only [s]; field_simp [hd_sub_pos.ne']
    · congr 1; dsimp only [s]; field_simp [hd_sub_pos.ne']; ring
  rw [hinv, hD_s]
  have hr_comb : (r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
      (r : ℝ) ^ ((d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) =
      (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) := by
    rw [← Real.rpow_add hr_pos]; congr 1; field_simp [hd_sub_pos.ne']; ring
  calc (r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * ((paramB C₀) ^ (-s) *
        ((r : ℝ) ^ ((d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
          (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((4 * (d : ℝ) - 2) / ((d : ℝ) - 1) ^ 2)))
      = (paramB C₀) ^ (-s) * ((r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
          (r : ℝ) ^ ((d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2)) *
          (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((4 * (d : ℝ) - 2) / ((d : ℝ) - 1) ^ 2) := by ring
    _ = _ := by rw [hr_comb]

private lemma paramB_rpow_log_bound {C₀ : ℝ} (hC₀ : 0 < C₀) :
    (paramB C₀) ^ ((2 : ℝ) / 3) * (paramCL0 + Real.log (1 / paramB C₀)) ≤
      (paramCL0 + 3) * (paramB C₀) ^ ((1 : ℝ) / 3) := by
  have hb_pos : 0 < paramB C₀ := paramB_pos hC₀
  have hlog : Real.log (1 / paramB C₀) ≤ 3 * (1 / paramB C₀) ^ ((1 : ℝ) / 3) := by
    have hpos : 0 < (1 / paramB C₀) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (one_div_pos.mpr hb_pos) _
    have hpow : ((1 / paramB C₀) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = 1 / paramB C₀ := by
      rw [← Real.rpow_mul (one_div_pos.mpr hb_pos).le]; norm_num
    have h1 : Real.log (1 / paramB C₀) = 3 * Real.log ((1 / paramB C₀) ^ ((1 : ℝ) / 3)) := by
      conv_lhs => rw [← hpow]
      rw [Real.log_rpow hpos]
    have h2 : Real.log ((1 / paramB C₀) ^ ((1 : ℝ) / 3)) ≤ (1 / paramB C₀) ^ ((1 : ℝ) / 3) :=
      (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    linarith
  have hmul : (paramB C₀) ^ ((2 : ℝ) / 3) * (1 / paramB C₀) ^ ((1 : ℝ) / 3) =
      (paramB C₀) ^ ((1 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
    norm_num
  have h23_le_13 : (paramB C₀) ^ ((2 : ℝ) / 3) ≤ (paramB C₀) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hb_pos (paramB_lt_one C₀).le (by norm_num)
  calc (paramB C₀) ^ ((2 : ℝ) / 3) * (paramCL0 + Real.log (1 / paramB C₀))
      ≤ (paramB C₀) ^ ((2 : ℝ) / 3) * (paramCL0 + 3 * (1 / paramB C₀) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hb_pos.le _)
    _ = (paramB C₀) ^ ((2 : ℝ) / 3) * paramCL0 +
          3 * ((paramB C₀) ^ ((2 : ℝ) / 3) * (1 / paramB C₀) ^ ((1 : ℝ) / 3)) := by ring
    _ = (paramB C₀) ^ ((2 : ℝ) / 3) * paramCL0 + 3 * (paramB C₀) ^ ((1 : ℝ) / 3) := by rw [hmul]
    _ ≤ (paramB C₀) ^ ((1 : ℝ) / 3) * paramCL0 + 3 * (paramB C₀) ^ ((1 : ℝ) / 3) := by
        gcongr; exact (by linarith [paramCL0_ge8] : 0 ≤ paramCL0)
    _ = (paramCL0 + 3) * (paramB C₀) ^ ((1 : ℝ) / 3) := by ring

private lemma paramP_window_aux {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hd : 3 ≤ d) {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hψ : 0 < ramseyPotential (fun i ↦ (k i : ℝ))) :
    (∀ i, 1 / (3 * (r : ℝ)) ≤ paramP C₀ d k i ∧ paramP C₀ d k i ≤ 2 / (r : ℝ)) ∧
    (∀ i, 0 < paramP C₀ d k i) ∧
    (∀ i, paramEta C₀ r d < (k i : ℝ) / (∑ j, (k j : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hθ_pos : 0 < thetaRD C₀ r d := thetaRD_pos hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := ((thetaRD_lt_paramB hC₀ hr hd).trans (paramB_lt_one C₀)).le
  have hq := q_window_of_potential_pos hr hk hψ
  have hη_lt_1div : paramEta C₀ r d < 1 / (12 * (r : ℝ)) := by
    rw [paramEta_def, paramGammaTheta_def]
    have h1 : paramGamma * thetaRD C₀ r d < 1 / 1000 := by
      rw [paramGamma_def]; nlinarith [hθ_le_1, hθ_pos]
    have h2 : 16 * (paramGamma * thetaRD C₀ r d) < (16 / 1000 : ℝ) := by linarith
    calc 16 * (paramGamma * thetaRD C₀ r d) / (r : ℝ)
        < (16 / 1000 : ℝ) / (r : ℝ) := div_lt_div_of_pos_right h2 hr_pos
      _ ≤ (1 / 12 : ℝ) / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr_pos.le
      _ = 1 / (12 * (r : ℝ)) := by ring
  have hp_window :
      ∀ i, 1 / (3 * (r : ℝ)) ≤ paramP C₀ d k i ∧ paramP C₀ d k i ≤ 2 / (r : ℝ) := by
    intro i; rw [paramP_def]; obtain ⟨hq1, hq2⟩ := hq i
    have hr1 : 2 / ((r : ℝ) + 1) ≤ 2 / (r : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hr_pos (by linarith)
    constructor
    · have h312 : 1 / (2 * (r : ℝ)) - 2 * (1 / (12 * (r : ℝ))) = 1 / (3 * (r : ℝ)) := by
        field_simp [hr_pos.ne']; ring
      linarith [hη_lt_1div]
    · have hη_nn : 0 ≤ paramEta C₀ r d := by
        rw [paramEta_def, paramGammaTheta_def]; have := paramGamma_pos; positivity
      linarith
  have hp_pos : ∀ i, 0 < paramP C₀ d k i := fun i ↦
    lt_of_lt_of_le (div_pos zero_lt_one (by positivity)) (hp_window i).1
  have hη_lt_q : ∀ i, paramEta C₀ r d < (k i : ℝ) / (∑ j, (k j : ℝ)) := fun i ↦ by
    have h1 : 1 / (12 * (r : ℝ)) ≤ 1 / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact (hη_lt_1div.trans_le h1).trans (hq i).1
  exact ⟨hp_window, hp_pos, hη_lt_q⟩

private lemma paramDelta_L_aux {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))))
    {k : Fin r → ℕ}
    (hp_window : ∀ i, 1 / (3 * (r : ℝ)) ≤ paramP C₀ d k i ∧ paramP C₀ d k i ≤ 2 / (r : ℝ))
    (hp_pos : ∀ i, 0 < paramP C₀ d k i) :
    (∀ i, 0 < paramDelta C₀ d k i ∧
      paramDelta C₀ d k i ≤ min (paramP C₀ d k i / 4) (1 / 4)) ∧
    (∀ i, Real.log (4 * (r : ℝ)) ≤ Real.log (1 / paramDelta C₀ d k i) ∧
      Real.log (1 / paramDelta C₀ d k i) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hθ_pos : 0 < thetaRD C₀ r d := thetaRD_pos hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := ((thetaRD_lt_paramB hC₀ hr hd).trans (paramB_lt_one C₀)).le
  have hδ_pos : ∀ i, 0 < paramDelta C₀ d k i := fun i ↦ by
    rw [paramDelta_def]; exact mul_pos (mul_pos paramZeta_pos (hp_pos i)) hθ_pos
  have hδ_le : ∀ i, paramDelta C₀ d k i ≤ min (paramP C₀ d k i / 4) (1 / 4) := fun i ↦ by
    rw [paramDelta_def]
    have hp_le1 : paramP C₀ d k i ≤ 1 :=
      (hp_window i).2.trans ((div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 2 ≤ r)))
    have h1 : paramZeta * paramP C₀ d k i * thetaRD C₀ r d ≤ paramP C₀ d k i / 4 := by
      rw [paramZeta_def]; nlinarith [hp_pos i, hθ_pos, hθ_le_1]
    exact le_min h1 (by linarith [h1, hp_le1])
  have h2r_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
  have hr_le_2r : (r : ℝ) ≤ 2 * (r : ℝ) := by linarith
  have hd_le_2r : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast d_le_two_mul_r hr hd_max
  have hlog_le_2r : Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ (2 * (r : ℝ)) ^ 2 := by
    have h1 : Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ 2 * (r : ℝ) * (d : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    nlinarith
  have hden_theta : (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) ≤
      (2 * (r : ℝ)) ^ (13 / 2 : ℝ) := by
    have e1 : (d : ℝ) / ((d : ℝ) - 1) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ hd_sub_pos (by norm_num)]; linarith
    have e2 : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ 3 := by rw [div_le_iff₀ hd_sub_pos]; linarith
    have e3 : (2 : ℝ) / ((d : ℝ) - 1) ≤ 1 := (div_le_one hd_sub_pos).mpr (by linarith)
    have hA : (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ (2 * (r : ℝ)) ^ (3 / 2 : ℝ) :=
      (Real.rpow_le_rpow hr_pos.le hr_le_2r (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le h2r_ge1 e1)
    have hB : (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) ≤ (2 * (r : ℝ)) ^ (3 : ℝ) :=
      (Real.rpow_le_rpow hd_pos.le hd_le_2r (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le h2r_ge1 e2)
    have hC : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) ≤
        ((2 * (r : ℝ)) ^ 2) ^ (1 : ℝ) :=
      (Real.rpow_le_rpow (lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)).le hlog_le_2r
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by nlinarith) e3)
    have hC_nn : 0 ≤ (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) :=
      Real.rpow_nonneg (lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)).le _
    calc (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) * (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1))
        ≤ (2 * (r : ℝ)) ^ (3 / 2 : ℝ) * (2 * (r : ℝ)) ^ (3 : ℝ) *
            ((2 * (r : ℝ)) ^ 2) ^ (1 : ℝ) :=
          mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) hC hC_nn (by positivity)
      _ = (2 * (r : ℝ)) ^ (3 / 2 : ℝ) * (2 * (r : ℝ)) ^ (3 : ℝ) * (2 * (r : ℝ)) ^ (2 : ℝ) := by
          rw [Real.rpow_one, ← Real.rpow_natCast (2 * (r : ℝ)) 2, Nat.cast_ofNat]
      _ = (2 * (r : ℝ)) ^ (13 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hL_bounds : ∀ i, Real.log (4 * (r : ℝ)) ≤ Real.log (1 / paramDelta C₀ d k i) ∧
      Real.log (1 / paramDelta C₀ d k i) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)) := by
    intro i
    have h1div_ge : 4 * (r : ℝ) ≤ 1 / paramDelta C₀ d k i := by
      rw [paramDelta_def, le_div_iff₀ (mul_pos (mul_pos paramZeta_pos (hp_pos i)) hθ_pos)]
      have h1 : paramZeta * paramP C₀ d k i * thetaRD C₀ r d ≤ (1 / 10000) * (2 / (r : ℝ)) * 1 :=
        by
        rw [paramZeta_def]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hp_window i).2 (by norm_num))
          hθ_le_1 hθ_pos.le (by positivity)
      calc 4 * (r : ℝ) * (paramZeta * paramP C₀ d k i * thetaRD C₀ r d)
          ≤ 4 * (r : ℝ) * ((1 / 10000) * (2 / (r : ℝ)) * 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 / 10000 := by field_simp [hr_pos.ne']; ring
        _ ≤ 1 := by norm_num
    have hlog_lb : Real.log (4 * (r : ℝ)) ≤ Real.log (1 / paramDelta C₀ d k i) :=
      Real.log_le_log (by positivity) h1div_ge
    have h1div_le :
        1 / paramDelta C₀ d k i ≤ (3 / (paramZeta * paramB C₀)) * (2 * (r : ℝ)) ^ 8 := by
      have hp_inv : 1 / paramP C₀ d k i ≤ 3 * (r : ℝ) :=
        (one_div_le_one_div_of_le (div_pos zero_lt_one (by positivity)) (hp_window i).1).trans
          (by rw [one_div_one_div])
      have hθ_inv : 1 / thetaRD C₀ r d ≤ (1 / paramB C₀) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ) := by
        rw [thetaRD_def, one_div_div, div_eq_mul_inv, mul_comm _ ((paramB C₀)⁻¹), ← one_div]
        exact mul_le_mul_of_nonneg_left hden_theta (one_div_pos.mpr (paramB_pos hC₀)).le
      have hr_pow8 : 3 * (r : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ) ≤ 3 * (2 * (r : ℝ)) ^ 8 := by
        have h1 : (r : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ) ≤
            (2 * (r : ℝ)) ^ (1 : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hr_le_2r (by positivity)
        have h2 : (2 * (r : ℝ)) ^ (1 : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ) =
            (2 * (r : ℝ)) ^ (15 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        have h3 : (2 * (r : ℝ)) ^ (15 / 2 : ℝ) ≤ (2 * (r : ℝ)) ^ (8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2r_ge1 (by norm_num)
        have h4 : (2 * (r : ℝ)) ^ (8 : ℝ) = (2 * (r : ℝ)) ^ 8 := by norm_cast
        have hcomb := h1.trans (h2.symm ▸ (h3.trans_eq h4))
        calc 3 * (r : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ)
            = 3 * ((r : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ)) := by ring
          _ ≤ 3 * (2 * (r : ℝ)) ^ 8 := mul_le_mul_of_nonneg_left hcomb (by norm_num)
      rw [paramDelta_def]
      have hz_pos := paramZeta_pos; have hb_pos := paramB_pos hC₀
      calc 1 / (paramZeta * paramP C₀ d k i * thetaRD C₀ r d)
          = (1 / paramZeta) * (1 / paramP C₀ d k i) * (1 / thetaRD C₀ r d) := by ring
        _ ≤ (1 / paramZeta) * (3 * (r : ℝ)) *
              ((1 / paramB C₀) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp_inv (by positivity)) hθ_inv
              (by positivity) (by positivity)
        _ = (1 / (paramZeta * paramB C₀)) * (3 * (r : ℝ) * (2 * (r : ℝ)) ^ (13 / 2 : ℝ)) := by
            ring
        _ ≤ (1 / (paramZeta * paramB C₀)) * (3 * (2 * (r : ℝ)) ^ 8) :=
            mul_le_mul_of_nonneg_left hr_pow8 (by positivity)
        _ = (3 / (paramZeta * paramB C₀)) * (2 * (r : ℝ)) ^ 8 := by ring
    have hlog_ub : Real.log (1 / paramDelta C₀ d k i) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)) := by
      have h1 : Real.log (1 / paramDelta C₀ d k i) ≤
          Real.log ((3 / (paramZeta * paramB C₀)) * (2 * (r : ℝ)) ^ 8) :=
        Real.log_le_log (one_div_pos.mpr (hδ_pos i)) h1div_le
      have hz_ne := paramZeta_pos.ne'
      have hb_ne := (paramB_pos hC₀).ne'
      have h2 : Real.log ((3 / (paramZeta * paramB C₀)) * (2 * (r : ℝ)) ^ 8) =
          Real.log (3 / paramZeta) + Real.log (1 / paramB C₀) + 8 * Real.log (2 * (r : ℝ)) := by
        rw [show (3 / (paramZeta * paramB C₀)) * (2 * (r : ℝ)) ^ 8 =
            ((3 / paramZeta) * (1 / paramB C₀)) * (2 * (r : ℝ)) ^ 8 by ring,
          Real.log_mul
            (mul_ne_zero (div_ne_zero (by norm_num) hz_ne) (div_ne_zero one_ne_zero hb_ne))
            (pow_ne_zero 8 (by positivity)),
          Real.log_mul (div_ne_zero (by norm_num) hz_ne) (div_ne_zero one_ne_zero hb_ne),
          Real.log_pow, Nat.cast_ofNat]
      have hlog2r_ge1 := log_two_mul_r_ge_one hr
      have hlog3z_nn : 0 ≤ Real.log (3 / paramZeta) := by
        rw [paramZeta_def]; exact Real.log_nonneg (by norm_num)
      have hlogb_nn : 0 ≤ Real.log (1 / paramB C₀) :=
        Real.log_nonneg ((one_le_div (paramB_pos hC₀)).mpr (paramB_lt_one C₀).le)
      have hmul1 : Real.log (3 / paramZeta) + Real.log (1 / paramB C₀) ≤
          (Real.log (3 / paramZeta) + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)) :=
        le_mul_of_one_le_right (add_nonneg hlog3z_nn hlogb_nn) hlog2r_ge1
      rw [paramCL0_def]; linarith [h1, h2, hmul1]
    exact ⟨hlog_lb, hlog_ub⟩
  exact ⟨fun i ↦ ⟨hδ_pos i, hδ_le i⟩, hL_bounds⟩

private lemma paramLam0_t_aux {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hd : 3 ≤ d) {k : Fin r → ℕ}
    (hm_ge : paramK0 C₀ * calTRD r d ≤ minCoord (fun i ↦ (k i : ℝ)))
    (hp_window : ∀ i, 1 / (3 * (r : ℝ)) ≤ paramP C₀ d k i ∧ paramP C₀ d k i ≤ 2 / (r : ℝ))
    (hδ : ∀ i, 0 < paramDelta C₀ d k i ∧
      paramDelta C₀ d k i ≤ min (paramP C₀ d k i / 4) (1 / 4))
    (hL_bounds : ∀ i, Real.log (4 * (r : ℝ)) ≤ Real.log (1 / paramDelta C₀ d k i) ∧
      Real.log (1 / paramDelta C₀ d k i) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ))) :
    (max 2 (6 * bookMaxL (paramDelta C₀ d k)) ≤ paramLam0 C₀ d k) ∧
    (paramLam0 C₀ d k * (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
      (paramT C₀ d k : ℝ)) ∧
    paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * minCoord (fun i ↦ (k i : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hθ_pos : 0 < thetaRD C₀ r d := thetaRD_pos hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := ((thetaRD_lt_paramB hC₀ hr hd).trans (paramB_lt_one C₀)).le
  set m : ℝ := minCoord (fun i ↦ (k i : ℝ))
  have hcrnd_pos : 0 < paramCrnd := by rw [paramCrnd_def]; norm_num
  have hθsq_ge_Crnd : paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := by
    have hK0_lb : 2 * paramCrnd / ((paramB C₀) ^ 2 * (Real.log 12) ^ 2) ≤ paramK0 C₀ := by
      rw [paramK0_def]; exact le_max_left _ _
    have hlog12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
    have hden_pos : 0 < (paramB C₀) ^ 2 * (Real.log 12) ^ 2 :=
      mul_pos (sq_pos_of_pos (paramB_pos hC₀)) (sq_pos_of_pos hlog12_pos)
    have hK0_nn : 0 ≤ paramK0 C₀ := (by linarith [paramK0_ge_one C₀] : 0 ≤ paramK0 C₀)
    calc paramCrnd ≤ 2 * paramCrnd := by linarith
      _ = (2 * paramCrnd / ((paramB C₀) ^ 2 * (Real.log 12) ^ 2)) *
            ((paramB C₀) ^ 2 * (Real.log 12) ^ 2) := (div_mul_cancel₀ _ hden_pos.ne').symm
      _ ≤ paramK0 C₀ * ((thetaRD C₀ r d) ^ 2 * calTRD r d) :=
          mul_le_mul hK0_lb (thetaRD_sq_mul_calTRD_ge C₀ hr hd) hden_pos.le hK0_nn
      _ = (thetaRD C₀ r d) ^ 2 * (paramK0 C₀ * calTRD r d) := by ring
      _ ≤ (thetaRD C₀ r d) ^ 2 * m := mul_le_mul_of_nonneg_left hm_ge (sq_nonneg _)
  have hm_pos : 0 < m := by
    by_contra hm_le; push Not at hm_le
    have : (thetaRD C₀ r d) ^ 2 * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm_le
    linarith
  have hθm_ge2 : 2 ≤ thetaRD C₀ r d * m := by
    have h1 : paramCrnd ≤ thetaRD C₀ r d * m := by
      calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := hθsq_ge_Crnd
        _ = thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
        _ ≤ 1 * (thetaRD C₀ r d * m) :=
            mul_le_mul_of_nonneg_right hθ_le_1 (mul_nonneg hθ_pos.le hm_pos.le)
        _ = thetaRD C₀ r d * m := one_mul _
    rw [paramCrnd_def] at h1; linarith
  have ht_ge_half : thetaRD C₀ r d * m / 2 ≤ (paramT C₀ d k : ℝ) := by
    rw [paramT_def]; have hlt := Nat.lt_floor_add_one (thetaRD C₀ r d * m); linarith
  have hL_ge_log4r : Real.log (4 * (r : ℝ)) ≤ bookMaxL (paramDelta C₀ d k) :=
    (hL_bounds ⟨0, by omega⟩).1.trans (le_bookMaxL (paramDelta C₀ d k) ⟨0, by omega⟩)
  have hL_ge1 : 1 ≤ bookMaxL (paramDelta C₀ d k) := by
    have hlog_ge1 : 1 ≤ Real.log (4 * (r : ℝ)) :=
      (log_two_mul_r_ge_one hr).trans (Real.log_le_log (by positivity) (by linarith))
    exact hlog_ge1.trans hL_ge_log4r
  have hL_le : bookMaxL (paramDelta C₀ d k) ≤
      (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)) :=
    (bookMaxL_le_iff (by omega)).mpr fun i ↦ (hL_bounds i).2
  have hlam0_ge : max 2 (6 * bookMaxL (paramDelta C₀ d k)) ≤ paramLam0 C₀ d k := by
    rw [paramLam0_def]
    have hL2 : bookMaxL (paramDelta C₀ d k) ≤ (bookMaxL (paramDelta C₀ d k)) ^ 2 := by nlinarith
    have hdiv : (bookMaxL (paramDelta C₀ d k)) ^ 2 ≤
        (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d :=
      le_div_self (sq_nonneg _) hθ_pos hθ_le_1
    have h1 : 6 * bookMaxL (paramDelta C₀ d k) ≤
        paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d := by
      rw [mul_div_assoc, paramA_def]; nlinarith
    exact max_le (by linarith [hL_ge1, h1]) h1
  have hmin_lb :
      paramZeta / (3 * (r : ℝ)) * thetaRD C₀ r d ≤ bookMinDelta (paramDelta C₀ d k) := by
    rw [le_bookMinDelta_iff (by omega)]
    intro i; rw [paramDelta_def]
    calc paramZeta / (3 * (r : ℝ)) * thetaRD C₀ r d
        = paramZeta * (1 / (3 * (r : ℝ))) * thetaRD C₀ r d := by ring
      _ ≤ paramZeta * paramP C₀ d k i * thetaRD C₀ r d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp_window i).1
            paramZeta_pos.le) hθ_pos.le
  have hmin_pos := bookMinDelta_pos (by omega : 1 ≤ r) fun i ↦ (hδ i).1
  have hmin_inv : (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
      (3 / paramZeta) ^ ((1 : ℝ) / 2) * (r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
        (thetaRD C₀ r d) ^ (-((1 : ℝ) / ((d : ℝ) - 1))) := by
    rw [neg_div, Real.rpow_neg hmin_pos.le, ← Real.inv_rpow hmin_pos.le]
    have hz_pos := paramZeta_pos
    have hinv_le : (bookMinDelta (paramDelta C₀ d k))⁻¹ ≤
        (3 / paramZeta) * (r : ℝ) * (thetaRD C₀ r d)⁻¹ := by
      have hid : (paramZeta / (3 * (r : ℝ)) * thetaRD C₀ r d)⁻¹ =
          (3 / paramZeta) * (r : ℝ) * (thetaRD C₀ r d)⁻¹ := by
        field_simp [hz_pos.ne', hr_pos.ne', hθ_pos.ne']
      rw [← hid]; exact inv_anti₀ (by positivity) hmin_lb
    have hinv_rpow : ((bookMinDelta (paramDelta C₀ d k))⁻¹) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
        ((3 / paramZeta) * (r : ℝ) * (thetaRD C₀ r d)⁻¹) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hmin_pos.le) hinv_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hθ_pos.le, ← Real.rpow_neg hθ_pos.le] at hinv_rpow
    refine hinv_rpow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hr_pos.le _)) (Real.rpow_nonneg hθ_pos.le _))
    exact Real.rpow_le_rpow_of_exponent_le (by rw [paramZeta_def]; norm_num)
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hL2_le : (bookMaxL (paramDelta C₀ d k)) ^ 2 ≤
      (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 * (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 := by
    have hlog_mono : Real.log (2 * (r : ℝ)) ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h1 : bookMaxL (paramDelta C₀ d k) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
      refine hL_le.trans (mul_le_mul_of_nonneg_left hlog_mono ?_)
      have hlogb : 0 ≤ Real.log (1 / paramB C₀) :=
        Real.log_nonneg ((one_le_div (paramB_pos hC₀)).mpr (paramB_lt_one C₀).le)
      linarith [paramCL0_ge8]
    exact (pow_le_pow_left₀ (by linarith [hL_ge1]) h1 2).trans_eq (by ring)
  have hlam0_ub : paramLam0 C₀ d k ≤ paramA * (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 * (thetaRD C₀ r d) ^ (-1 : ℝ) := by
    rw [paramLam0_def, Real.rpow_neg_one, ← div_eq_mul_inv, mul_assoc paramA _ _]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le paramA_pos.le) hθ_pos.le
  have hcomb : 2 * paramLam0 C₀ d k *
      (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) / thetaRD C₀ r d ≤
      (2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
        (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 / (paramB C₀) ^ 3) * calTRD r d := by
    have hθ_inv1 : (thetaRD C₀ r d)⁻¹ = (thetaRD C₀ r d) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    have hθ_prod : (thetaRD C₀ r d) ^ (-1 : ℝ) * (thetaRD C₀ r d) ^ (-((1 : ℝ) / ((d : ℝ) - 1))) *
        (thetaRD C₀ r d) ^ (-1 : ℝ) = (thetaRD C₀ r d) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) :=
      by
      rw [← Real.rpow_add hθ_pos, ← Real.rpow_add hθ_pos]
      congr 1; field_simp [hd_sub_pos.ne']; ring
    have hB_pow : (paramB C₀) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) ≤ 1 / (paramB C₀) ^ 3 := by
      rw [Real.rpow_neg (paramB_pos hC₀).le, one_div]
      have he : (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ≤ 3 := by rw [div_le_iff₀ hd_sub_pos]; linarith
      have h1 : (paramB C₀) ^ (3 : ℝ) ≤ (paramB C₀) ^ ((2 * (d : ℝ) - 1) / ((d : ℝ) - 1)) :=
        Real.rpow_le_rpow_of_exponent_ge (paramB_pos hC₀) (paramB_lt_one C₀).le he
      rw [← Real.rpow_natCast (paramB C₀) 3, Nat.cast_ofNat]
      exact inv_anti₀ (Real.rpow_pos_of_pos (paramB_pos hC₀) _) h1
    have hell_comb : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 *
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((4 * (d : ℝ) - 2) / ((d : ℝ) - 1) ^ 2) =
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) := by
      have hell_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
        lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)
      rw [← Real.rpow_natCast (Real.log _) 2, ← Real.rpow_add hell_pos]
      congr 1; simp only [Nat.cast_ofNat]; field_simp [hd_sub_pos.ne']; ring
    have hA_pos := paramA_pos; have hz_pos := paramZeta_pos
    have h1 : 2 * paramLam0 C₀ d k *
        (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) / thetaRD C₀ r d ≤
        2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
          (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 *
          ((r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
            (thetaRD C₀ r d) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1)))) := by
      calc 2 * paramLam0 C₀ d k *
            (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) / thetaRD C₀ r d
          = 2 * paramLam0 C₀ d k *
              (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) *
              (thetaRD C₀ r d) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, hθ_inv1]
        _ ≤ 2 * (paramA * (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 *
              (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 * (thetaRD C₀ r d) ^ (-1 : ℝ)) *
              ((3 / paramZeta) ^ ((1 : ℝ) / 2) * (r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
                (thetaRD C₀ r d) ^ (-((1 : ℝ) / ((d : ℝ) - 1)))) *
              (thetaRD C₀ r d) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hlam0_ub zero_le_two)
              hmin_inv (Real.rpow_nonneg hmin_pos.le _) (by positivity))
              (Real.rpow_nonneg hθ_pos.le _)
        _ = 2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
              (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 *
              (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 *
              ((r : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
                ((thetaRD C₀ r d) ^ (-1 : ℝ) * (thetaRD C₀ r d) ^ (-((1 : ℝ) / ((d : ℝ) - 1))) *
                  (thetaRD C₀ r d) ^ (-1 : ℝ))) := by ring
        _ = _ := by rw [hθ_prod]
    refine h1.trans ?_
    rw [thetaRD_inv_rpow_bound hC₀ hr hd]
    have h2 : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 *
        ((paramB C₀) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) *
          (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) *
          (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((4 * (d : ℝ) - 2) / ((d : ℝ) - 1) ^ 2)) =
        (paramB C₀) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) * calTRD r d := by
      rw [calTRD_def, ← hell_comb]; ring
    rw [mul_assoc, h2]
    have hT_nn := (calTRD_pos hr hd).le
    have hC_nn : 0 ≤ 2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
        (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 := by positivity
    calc 2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
          (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 *
          ((paramB C₀) ^ (-((2 * (d : ℝ) - 1) / ((d : ℝ) - 1))) * calTRD r d)
        ≤ 2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
            (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 * ((1 / (paramB C₀) ^ 3) * calTRD r d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_pow hT_nn) hC_nn
      _ = (2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
            (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 / (paramB C₀) ^ 3) * calTRD r d := by ring
  have hK0_term : (2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
      (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 + 1) / (paramB C₀) ^ 3 ≤ paramK0 C₀ := by
    rw [paramK0_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht_ge_lam0 :
      paramLam0 C₀ d k * (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
        (paramT C₀ d k : ℝ) := by
    have hnum : 2 * paramA * (3 / paramZeta) ^ ((1 : ℝ) / 2) *
        (paramCL0 + Real.log (1 / paramB C₀)) ^ 2 / (paramB C₀) ^ 3 ≤ paramK0 C₀ :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (paramB_pos hC₀).le 3))
        hK0_term
    have hstep1 : 2 * paramLam0 C₀ d k *
        (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) / thetaRD C₀ r d ≤ m :=
      hcomb.trans ((mul_le_mul_of_nonneg_right hnum (calTRD_pos hr hd).le).trans hm_ge)
    have h := mul_le_mul_of_nonneg_left hstep1 hθ_pos.le
    rw [mul_div_cancel₀ _ hθ_pos.ne'] at h
    exact (by linarith : paramLam0 C₀ d k *
      (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
        thetaRD C₀ r d * m / 2).trans ht_ge_half
  exact ⟨hlam0_ge, ht_ge_lam0, hθsq_ge_Crnd⟩

private lemma log_two_r_t_le {r : ℕ} (hr : 2 ≤ r) {m t : ℝ} (hm : (1000000 : ℝ) ≤ m)
    (ht_pos : 0 < t) (ht_le : t ≤ m) :
    Real.log (2 * (r : ℝ) * t) ≤ (1 / 32 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm_pos : 0 < m := by linarith
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hm_sqrt : Real.log m ≤ (1 / 64 : ℝ) * m := by
    have h1 : Real.log m = 2 * Real.log (m ^ ((1 : ℝ) / 2)) := by
      conv_lhs => rw [show m = (m ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) by
        rw [← Real.rpow_mul hm_pos.le]; norm_num]
      rw [Real.log_rpow (Real.rpow_pos_of_pos hm_pos _)]
    have h2 : Real.log (m ^ ((1 : ℝ) / 2)) ≤ m ^ ((1 : ℝ) / 2) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos _)).trans (by linarith)
    have h3 : (128 : ℝ) ≤ m ^ ((1 : ℝ) / 2) := by
      have h1000 := Real.rpow_le_rpow (by norm_num) hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hsq : (1000000 : ℝ) ^ ((1 : ℝ) / 2) = 1000 := by
        rw [show (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h4 : 2 * m ^ ((1 : ℝ) / 2) ≤ (1 / 64 : ℝ) * m := by
      have hsq : (m ^ ((1 : ℝ) / 2)) ^ 2 = m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      nlinarith [h3]
    linarith
  have h1m : 1 ≤ (1 / 64 : ℝ) * (r : ℝ) * m := by nlinarith
  have h1r : 1 ≤ (r : ℝ) * Real.log (2 * (r : ℝ)) := by nlinarith
  calc Real.log (2 * (r : ℝ) * t)
      ≤ Real.log (2 * (r : ℝ) * m) :=
        Real.log_le_log (mul_pos (mul_pos zero_lt_two hr_pos) ht_pos)
          (mul_le_mul_of_nonneg_left ht_le (by positivity))
    _ = Real.log (2 * (r : ℝ)) + Real.log m := Real.log_mul (by positivity) hm_pos.ne'
    _ ≤ Real.log (2 * (r : ℝ)) + (1 / 64 : ℝ) * m := by linarith
    _ ≤ (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) +
          (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
        refine add_le_add ?_ ?_
        · calc Real.log (2 * (r : ℝ)) = 1 * Real.log (2 * (r : ℝ)) := (one_mul _).symm
            _ ≤ ((1 / 64 : ℝ) * (r : ℝ) * m) * Real.log (2 * (r : ℝ)) :=
                mul_le_mul_of_nonneg_right h1m (by linarith)
            _ = _ := by ring
        · calc (1 / 64 : ℝ) * m = (1 / 64 : ℝ) * m * 1 := (mul_one _).symm
            _ ≤ (1 / 64 : ℝ) * m * ((r : ℝ) * Real.log (2 * (r : ℝ))) :=
                mul_le_mul_of_nonneg_left h1r (by linarith)
            _ = _ := by ring
    _ = (1 / 32 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by ring

private lemma paramPi_Xi_aux {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hd : 3 ≤ d) (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))))
    {k : Fin r → ℕ}
    (hm_ge : paramK0 C₀ * calTRD r d ≤ minCoord (fun i ↦ (k i : ℝ)))
    (hp_window : ∀ i, 1 / (3 * (r : ℝ)) ≤ paramP C₀ d k i ∧ paramP C₀ d k i ≤ 2 / (r : ℝ))
    (hp_pos : ∀ i, 0 < paramP C₀ d k i)
    (hL_bounds : ∀ i, Real.log (4 * (r : ℝ)) ≤ Real.log (1 / paramDelta C₀ d k i) ∧
      Real.log (1 / paramDelta C₀ d k i) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)))
    (hlam0_ge : max 2 (6 * bookMaxL (paramDelta C₀ d k)) ≤ paramLam0 C₀ d k)
    (hθsq : paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * minCoord (fun i ↦ (k i : ℝ))) :
    (∀ i, bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) ≤
      (3 * paramZeta + 6 / paramA) * thetaRD C₀ r d) ∧
    ((r : ℝ) * (paramT C₀ d k : ℝ) *
        bookXi C₀ r d (paramLam0 C₀ d k) (bookMaxL (paramDelta C₀ d k)) +
      Real.log (2 * (r : ℝ) * (paramT C₀ d k : ℝ)) ≤
        (1 / 16 : ℝ) * (r : ℝ) * minCoord (fun i ↦ (k i : ℝ)) * Real.log (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ_pos : 0 < thetaRD C₀ r d := thetaRD_pos hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := ((thetaRD_lt_paramB hC₀ hr hd).trans (paramB_lt_one C₀)).le
  set m : ℝ := minCoord (fun i ↦ (k i : ℝ))
  have hm_ge_K0 : paramK0 C₀ ≤ m := by
    nlinarith [calTRD_ge_one hr hd, paramK0_ge_one C₀, hm_ge]
  have hm_pos : 0 < m := lt_of_lt_of_le (by linarith [paramK0_ge_one C₀]) hm_ge_K0
  have ht_le_θm : (paramT C₀ d k : ℝ) ≤ thetaRD C₀ r d * m :=
    Nat.floor_le (mul_nonneg hθ_pos.le hm_pos.le)
  have hL_ge_log4r : Real.log (4 * (r : ℝ)) ≤ bookMaxL (paramDelta C₀ d k) :=
    (hL_bounds ⟨0, by omega⟩).1.trans (le_bookMaxL (paramDelta C₀ d k) ⟨0, by omega⟩)
  have hL_ge1 : 1 ≤ bookMaxL (paramDelta C₀ d k) := by
    have hlog_ge1 : 1 ≤ Real.log (4 * (r : ℝ)) :=
      (log_two_mul_r_ge_one hr).trans (Real.log_le_log (by positivity) (by linarith))
    exact hlog_ge1.trans hL_ge_log4r
  have hL_ne : bookMaxL (paramDelta C₀ d k) ≠ 0 := by linarith
  have hL_le : bookMaxL (paramDelta C₀ d k) ≤
      (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)) :=
    (bookMaxL_le_iff (by omega)).mpr fun i ↦ (hL_bounds i).2
  have hPi_bound : ∀ i, bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) ≤
      (3 * paramZeta + 6 / paramA) * thetaRD C₀ r d := by
    intro i; rw [bookPi_def]
    have hterm1 : 3 * paramDelta C₀ d k i / paramP C₀ d k i = 3 * paramZeta * thetaRD C₀ r d :=
      by rw [paramDelta_def]; field_simp [(hp_pos i).ne']
    have hlogp_le : Real.log (1 / paramP C₀ d k i) ≤ bookMaxL (paramDelta C₀ d k) := by
      have h1 : 1 / paramP C₀ d k i ≤ 3 * (r : ℝ) :=
        (one_div_le_one_div_of_le (div_pos zero_lt_one (by positivity)) (hp_window i).1).trans
          (by rw [one_div_one_div])
      exact ((Real.log_le_log (one_div_pos.mpr (hp_pos i)) h1).trans
        (Real.log_le_log (by positivity) (by linarith))).trans hL_ge_log4r
    have hlogδ_le : Real.log (1 / paramDelta C₀ d k i) ≤ bookMaxL (paramDelta C₀ d k) :=
      le_bookMaxL (paramDelta C₀ d k) i
    have hlogp_nn : 0 ≤ Real.log (1 / paramP C₀ d k i) :=
      Real.log_nonneg ((one_le_div (hp_pos i)).mpr
        ((hp_window i).2.trans ((div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 2 ≤ r)))))
    have hterm2 : 6 * Real.log (1 / paramDelta C₀ d k i) * Real.log (1 / paramP C₀ d k i) /
        paramLam0 C₀ d k ≤ (6 / paramA) * thetaRD C₀ r d := by
      rw [paramLam0_def]
      have hnum : 6 * Real.log (1 / paramDelta C₀ d k i) * Real.log (1 / paramP C₀ d k i) ≤
          6 * (bookMaxL (paramDelta C₀ d k)) ^ 2 := by
        calc 6 * Real.log (1 / paramDelta C₀ d k i) * Real.log (1 / paramP C₀ d k i)
            ≤ 6 * bookMaxL (paramDelta C₀ d k) * bookMaxL (paramDelta C₀ d k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogδ_le (by norm_num)) hlogp_le
                hlogp_nn (by positivity)
          _ = 6 * (bookMaxL (paramDelta C₀ d k)) ^ 2 := by ring
      have hden_pos : 0 < paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d :=
        div_pos (mul_pos paramA_pos (sq_pos_of_pos (by linarith [hL_ge1]))) hθ_pos
      calc 6 * Real.log (1 / paramDelta C₀ d k i) * Real.log (1 / paramP C₀ d k i) /
            (paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d)
          ≤ 6 * (bookMaxL (paramDelta C₀ d k)) ^ 2 /
              (paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = (6 / paramA) * thetaRD C₀ r d := by field_simp [paramA_pos.ne', hL_ne, hθ_pos.ne']
    linarith [hterm1, hterm2]
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hρ_term : (r : ℝ) * (paramT C₀ d k : ℝ) * (2 * bookRho r) ≤
      (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    have hrθ : (r : ℝ) * thetaRD C₀ r d ≤ paramB C₀ :=
      (mul_le_mul_of_nonneg_left (thetaRD_le_div_r hC₀ hr hd) hr_pos.le).trans_eq
        (mul_div_cancel₀ _ hr_pos.ne')
    calc (r : ℝ) * (paramT C₀ d k : ℝ) * (2 * bookRho r)
        ≤ (r : ℝ) * (thetaRD C₀ r d * m) * (2 * (4 * (r : ℝ) * Real.log (2 * (r : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_le_θm hr_pos.le)
            (mul_le_mul_of_nonneg_left (bookRho_upper_bound hr) zero_le_two)
            (mul_nonneg zero_le_two (bookRho_pos (by omega)).le) (by positivity)
      _ = 8 * ((r : ℝ) * thetaRD C₀ r d) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by ring
      _ ≤ 8 * paramB C₀ * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by gcongr
      _ ≤ 8 * (1 / 1024) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
          gcongr; exact paramB_le_one_div_1024 C₀
      _ ≤ (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
          have : (0 : ℝ) ≤ (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by positivity
          linarith
  have hL_le_lam0 : bookMaxL (paramDelta C₀ d k) ≤ paramLam0 C₀ d k := by
    rw [paramLam0_def]
    have h1 : bookMaxL (paramDelta C₀ d k) ≤ (bookMaxL (paramDelta C₀ d k)) ^ 2 := by
      nlinarith [hL_ge1]
    have h2 : (bookMaxL (paramDelta C₀ d k)) ^ 2 ≤
        paramA * (bookMaxL (paramDelta C₀ d k)) ^ 2 / thetaRD C₀ r d := by
      rw [le_div_iff₀ hθ_pos, paramA_def]
      nlinarith [sq_nonneg (bookMaxL (paramDelta C₀ d k)), hθ_le_1]
    exact h1.trans h2
  have hlam0_pos : 0 < paramLam0 C₀ d k :=
    lt_of_lt_of_le (by norm_num)
      ((le_max_left (2 : ℝ) (6 * bookMaxL (paramDelta C₀ d k))).trans hlam0_ge)
  have hC_nn := (yangMaoC_pos hC₀ (by omega : 1 ≤ r) (by omega : 1 ≤ d)).le
  have hcorr_comb :
      4 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) +
        12 * yangMaoC C₀ r d * bookMaxL (paramDelta C₀ d k) /
          (paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        16 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hL_div :
        bookMaxL (paramDelta C₀ d k) / (paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
          (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hlam0_pos _), ← Real.rpow_add hlam0_pos,
        show ((1 : ℝ) / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ)) = 1 by field_simp [hd_pos.ne']; ring,
        Real.rpow_one]
      exact hL_le_lam0
    nlinarith [mul_div_assoc' (12 * yangMaoC C₀ r d) (bookMaxL (paramDelta C₀ d k))
      ((paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ)))]
  have hlam0_rpow : (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) ≤
      paramA * (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ)) *
        (thetaRD C₀ r d) ^ (-((1 : ℝ) / (d : ℝ))) := by
    rw [paramLam0_def, div_eq_mul_inv,
      Real.mul_rpow (mul_nonneg paramA_pos.le (sq_nonneg _)) (inv_nonneg.mpr hθ_pos.le),
      Real.mul_rpow paramA_pos.le (sq_nonneg _), ← Real.rpow_natCast (bookMaxL _) 2,
      ← Real.rpow_mul (by linarith [hL_ge1]), Real.inv_rpow hθ_pos.le,
      ← Real.rpow_neg hθ_pos.le]
    have hA_le : paramA ^ ((1 : ℝ) / (d : ℝ)) ≤ paramA := by
      conv_rhs => rw [← Real.rpow_one paramA]
      exact Real.rpow_le_rpow_of_exponent_le (by rw [paramA_def]; norm_num)
        ((div_le_one hd_pos).mpr (by linarith))
    have h2d : ((2 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) = (2 : ℝ) / (d : ℝ) := by norm_num; ring
    rw [h2d]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_le (by positivity))
      (Real.rpow_nonneg hθ_pos.le _)
  have hell_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
    lt_trans zero_lt_one (log_two_r_d_gt_one hr hd)
  have hlogs : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) *
      (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ)) ≤
      2 * (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ)) := by
    have h1 : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) ≤
        (2 * Real.log (2 * (r : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) :=
      Real.rpow_le_rpow hell_pos.le (log_two_r_d_le_two_log_two_r hr hd hd_max)
        (div_nonneg (by linarith) hd_pos.le)
    have h2 : (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ)) ≤
        ((paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ))) ^ ((2 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (by linarith [hL_ge1]) hL_le (by positivity)
    have h2_pow : (2 : ℝ) ^ (((d : ℝ) - 2) / (d : ℝ)) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hd_pos).mpr (by linarith))
    have hCLb_ge1 : 1 ≤ paramCL0 + Real.log (1 / paramB C₀) := by
      have := Real.log_nonneg ((one_le_div (paramB_pos hC₀)).mpr (paramB_lt_one C₀).le)
      linarith [paramCL0_ge8]
    have hCLb_pow : (paramCL0 + Real.log (1 / paramB C₀)) ^ ((2 : ℝ) / (d : ℝ)) ≤
        paramCL0 + Real.log (1 / paramB C₀) := by
      conv_rhs => rw [← Real.rpow_one (paramCL0 + Real.log (1 / paramB C₀))]
      exact Real.rpow_le_rpow_of_exponent_le hCLb_ge1 ((div_le_one hd_pos).mpr (by linarith))
    calc (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) *
          (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ))
        ≤ (2 * Real.log (2 * (r : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) *
            ((paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ))) ^
              ((2 : ℝ) / (d : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (((d : ℝ) - 2) / (d : ℝ)) *
            (paramCL0 + Real.log (1 / paramB C₀)) ^ ((2 : ℝ) / (d : ℝ))) *
            ((Real.log (2 * (r : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) *
              (Real.log (2 * (r : ℝ))) ^ ((2 : ℝ) / (d : ℝ))) := by
          rw [Real.mul_rpow zero_le_two (by positivity),
            Real.mul_rpow (by linarith) (by positivity)]; ring
      _ ≤ (2 * (paramCL0 + Real.log (1 / paramB C₀))) * Real.log (2 * (r : ℝ)) := by
          have hsum_exp : (Real.log (2 * (r : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) *
              (Real.log (2 * (r : ℝ))) ^ ((2 : ℝ) / (d : ℝ)) = Real.log (2 * (r : ℝ)) := by
            rw [← Real.rpow_add (by linarith), show ((d : ℝ) - 2) / (d : ℝ) + (2 : ℝ) / (d : ℝ) =
              1 by field_simp [hd_pos.ne']; ring, Real.rpow_one]
          rw [hsum_exp]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2_pow hCLb_pow (by positivity) zero_le_two)
            (by linarith)
  have hcorr_term :
      (r : ℝ) * (paramT C₀ d k : ℝ) *
        (4 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) +
          12 * yangMaoC C₀ r d * bookMaxL (paramDelta C₀ d k) /
            (paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ))) ≤
        (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    have hθ_comb : thetaRD C₀ r d * (thetaRD C₀ r d) ^ (-((1 : ℝ) / (d : ℝ))) =
        (thetaRD C₀ r d) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
      calc thetaRD C₀ r d * (thetaRD C₀ r d) ^ (-((1 : ℝ) / (d : ℝ)))
          = (thetaRD C₀ r d) ^ (1 : ℝ) * (thetaRD C₀ r d) ^ (-((1 : ℝ) / (d : ℝ))) := by
            rw [Real.rpow_one]
        _ = (thetaRD C₀ r d) ^ (1 + -((1 : ℝ) / (d : ℝ))) := (Real.rpow_add hθ_pos _ _).symm
        _ = (thetaRD C₀ r d) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
            congr 1; field_simp [hd_pos.ne']; ring
    have hB_exp : (paramB C₀) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ (paramB C₀) ^ ((2 : ℝ) / 3) := by
      refine Real.rpow_le_rpow_of_exponent_ge (paramB_pos hC₀) (paramB_lt_one C₀).le ?_
      rw [div_le_div_iff₀ (by norm_num) hd_pos]; linarith
    have hell_split : Real.log (2 * (r : ℝ) * (d : ℝ)) /
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / (d : ℝ)) =
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (((d : ℝ) - 2) / (d : ℝ)) := by
      set L0 := Real.log (2 * (r : ℝ) * (d : ℝ))
      calc L0 / L0 ^ ((2 : ℝ) / (d : ℝ))
          = L0 ^ (1 : ℝ) * L0 ^ (-((2 : ℝ) / (d : ℝ))) := by
            rw [div_eq_mul_inv, Real.rpow_one, Real.rpow_neg hell_pos.le]
        _ = L0 ^ (1 + -((2 : ℝ) / (d : ℝ))) := (Real.rpow_add hell_pos _ _).symm
        _ = L0 ^ (((d : ℝ) - 2) / (d : ℝ)) := by congr 1; field_simp [hd_pos.ne']; ring
    have hB_small : 32 * C₀ * paramA * (paramCL0 + 3) * (paramB C₀) ^ ((1 : ℝ) / 3) ≤ 1 / 64 := by
      have hden_pos : 0 < 64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1) := by
        have := paramA_pos; have := paramCL0_ge8; positivity
      have hb13 : (paramB C₀) ^ ((1 : ℝ) / 3) ≤
          1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1)) := by
        have hb_sub : paramB C₀ ≤
            (1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1))) ^ 3 := min_le_right _ _
        have h1 := Real.rpow_le_rpow (paramB_pos hC₀).le hb_sub (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h3 : ((1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1))) ^ 3) ^
            ((1 : ℝ) / 3) = 1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1)) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
        exact h1.trans_eq h3
      have hc_nn : 0 ≤ 32 * C₀ * paramA * (paramCL0 + 3) := by
        have := paramA_pos; have := paramCL0_ge8; positivity
      have hc_pos1 : 0 < 32 * C₀ * paramA * (paramCL0 + 3) + 1 := by linarith
      calc 32 * C₀ * paramA * (paramCL0 + 3) * (paramB C₀) ^ ((1 : ℝ) / 3)
          ≤ (32 * C₀ * paramA * (paramCL0 + 3) + 1) *
              (1 / (64 * (32 * C₀ * paramA * (paramCL0 + 3) + 1))) :=
            mul_le_mul (by linarith) hb13 (Real.rpow_nonneg (paramB_pos hC₀).le _) hc_pos1.le
        _ = 1 / 64 := by field_simp [hc_pos1.ne']
    have hA := paramA_pos
    have hr2_nn : 0 ≤ 16 * C₀ * paramA * (r : ℝ) * m := by positivity
    have hmul_rm : 0 ≤ (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by positivity
    have hb_neg : 0 ≤ (paramB C₀) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (paramB_pos hC₀).le _
    calc (r : ℝ) * (paramT C₀ d k : ℝ) *
          (4 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) +
            12 * yangMaoC C₀ r d * bookMaxL (paramDelta C₀ d k) /
              (paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ)))
        ≤ (r : ℝ) * (thetaRD C₀ r d * m) *
            (16 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_le_θm hr_pos.le) hcorr_comb (by positivity)
            (by positivity)
      _ ≤ (r : ℝ) * (thetaRD C₀ r d * m) *
            (16 * yangMaoC C₀ r d *
              (paramA * (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ)) *
                (thetaRD C₀ r d) ^ (-((1 : ℝ) / (d : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam0_rpow (by positivity))
            (by positivity)
      _ = 16 * C₀ * paramA * (r : ℝ) ^ 2 * (d : ℝ) ^ 2 *
            Real.log (2 * (r : ℝ) * (d : ℝ)) *
            (thetaRD C₀ r d * (thetaRD C₀ r d) ^ (-((1 : ℝ) / (d : ℝ)))) *
            (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ)) * m := by rw [yangMaoC_def]; ring
      _ = 16 * C₀ * paramA * (r : ℝ) * m * (paramB C₀) ^ (((d : ℝ) - 1) / (d : ℝ)) *
            ((Real.log (2 * (r : ℝ) * (d : ℝ)) /
              (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / (d : ℝ))) *
              (bookMaxL (paramDelta C₀ d k)) ^ ((2 : ℝ) / (d : ℝ))) := by
          rw [hθ_comb, thetaRD_rpow_sub_div hC₀ hr hd]
          field_simp [hr_pos.ne', hd_pos.ne', (Real.rpow_pos_of_pos hell_pos _).ne']
      _ ≤ 16 * C₀ * paramA * (r : ℝ) * m * (paramB C₀) ^ ((2 : ℝ) / 3) *
            (2 * (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ))) := by
          rw [hell_split]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hB_exp hr2_nn) hlogs
            (by positivity) (mul_nonneg hr2_nn hb_neg)
      _ = 32 * C₀ * paramA *
            ((paramB C₀) ^ ((2 : ℝ) / 3) * (paramCL0 + Real.log (1 / paramB C₀))) *
            ((r : ℝ) * m * Real.log (2 * (r : ℝ))) := by ring
      _ ≤ 32 * C₀ * paramA * ((paramCL0 + 3) * (paramB C₀) ^ ((1 : ℝ) / 3)) *
            ((r : ℝ) * m * Real.log (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (paramB_rpow_log_bound hC₀) (by positivity)) hmul_rm
      _ = (32 * C₀ * paramA * (paramCL0 + 3) * (paramB C₀) ^ ((1 : ℝ) / 3)) *
            ((r : ℝ) * m * Real.log (2 * (r : ℝ))) := by ring
      _ ≤ (1 / 64 : ℝ) * ((r : ℝ) * m * Real.log (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hB_small hmul_rm
      _ = (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by ring
  have hlog_rt : Real.log (2 * (r : ℝ) * (paramT C₀ d k : ℝ)) ≤
      (1 / 32 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    have hm_mil : (1000000 : ℝ) ≤ m := (paramK0_ge_mill C₀).trans hm_ge_K0
    have hθm_ge2 : 2 ≤ thetaRD C₀ r d * m := by
      have h1 : paramCrnd ≤ thetaRD C₀ r d * m := by
        calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := hθsq
          _ = thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
          _ ≤ 1 * (thetaRD C₀ r d * m) := mul_le_mul_of_nonneg_right hθ_le_1 (by positivity)
          _ = thetaRD C₀ r d * m := one_mul _
      rw [paramCrnd_def] at h1; linarith
    have ht_ge1 : 1 ≤ paramT C₀ d k := by
      rw [paramT_def]; exact Nat.le_floor (by norm_num; linarith)
    exact log_two_r_t_le hr hm_mil (Nat.cast_pos.mpr ht_ge1)
      (ht_le_θm.trans (mul_le_of_le_one_left hm_pos.le hθ_le_1))
  have hXi_bound : (r : ℝ) * (paramT C₀ d k : ℝ) *
      bookXi C₀ r d (paramLam0 C₀ d k) (bookMaxL (paramDelta C₀ d k)) +
      Real.log (2 * (r : ℝ) * (paramT C₀ d k : ℝ)) ≤
      (1 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    rw [bookXi_def]
    calc (r : ℝ) * (paramT C₀ d k : ℝ) * (2 * bookRho r +
            4 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) +
            12 * yangMaoC C₀ r d * bookMaxL (paramDelta C₀ d k) /
              (paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ))) +
          Real.log (2 * (r : ℝ) * (paramT C₀ d k : ℝ))
        = (r : ℝ) * (paramT C₀ d k : ℝ) * (2 * bookRho r) +
          (r : ℝ) * (paramT C₀ d k : ℝ) *
            (4 * yangMaoC C₀ r d * (paramLam0 C₀ d k) ^ ((1 : ℝ) / (d : ℝ)) +
              12 * yangMaoC C₀ r d * bookMaxL (paramDelta C₀ d k) /
                (paramLam0 C₀ d k) ^ (((d : ℝ) - 1) / (d : ℝ))) +
          Real.log (2 * (r : ℝ) * (paramT C₀ d k : ℝ)) := by ring
      _ ≤ (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) +
          (1 / 64 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) +
          (1 / 32 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) :=
          add_le_add (add_le_add hρ_term hcorr_term) hlog_rt
      _ = (1 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by ring
  exact ⟨hPi_bound, hXi_bound⟩

/-- **Parameter selection lemma**: for any positive constant `C₀ > 0`, under `r ≥ 2`,
`3 ≤ d ≤ max 3 (log(2r))`, `∀ i, 1 ≤ k i`, `ψ(k) > 0`, and
`m = min_i k_i ≥ paramK0 C₀ * calTRD r d`, all book-parameter hypotheses hold along with the uniform
density, `bookPi`, `bookXi`, and rounding-margin bounds. -/
theorem parameter_selection_bounds {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))))
    {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hψ : 0 < @ramseyPotential r ⟨by omega⟩ (fun i ↦ (k i : ℝ)))
    (hm_ge : paramK0 C₀ * calTRD r d ≤ @minCoord r ⟨by omega⟩ (fun i ↦ (k i : ℝ))) :
    (∀ i, 1 / (3 * (r : ℝ)) ≤ paramP C₀ d k i ∧ paramP C₀ d k i ≤ 2 / (r : ℝ)) ∧
    (∀ i, 0 < paramP C₀ d k i) ∧
    (∀ i, paramEta C₀ r d < (k i : ℝ) / (∑ j, (k j : ℝ))) ∧
    (1 ≤ @paramSStar C₀ r ⟨by omega⟩ d k) ∧
    (∀ i, 0 < paramDelta C₀ d k i ∧
      paramDelta C₀ d k i ≤ min (paramP C₀ d k i / 4) (1 / 4)) ∧
    (max 2 (6 * bookMaxL (paramDelta C₀ d k)) ≤ paramLam0 C₀ d k) ∧
    (paramLam0 C₀ d k * (bookMinDelta (paramDelta C₀ d k)) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
      (@paramT C₀ r ⟨by omega⟩ d k : ℝ)) ∧
    (∀ i, Real.log (4 * (r : ℝ)) ≤ Real.log (1 / paramDelta C₀ d k i) ∧
      Real.log (1 / paramDelta C₀ d k i) ≤
        (paramCL0 + Real.log (1 / paramB C₀)) * Real.log (2 * (r : ℝ))) ∧
    (∀ i, bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) ≤
      (3 * paramZeta + 6 / paramA) * thetaRD C₀ r d) ∧
    ((r : ℝ) * (@paramT C₀ r ⟨by omega⟩ d k : ℝ) *
        bookXi C₀ r d (paramLam0 C₀ d k) (bookMaxL (paramDelta C₀ d k)) +
      Real.log (2 * (r : ℝ) * (@paramT C₀ r ⟨by omega⟩ d k : ℝ)) ≤
        (1 / 16 : ℝ) * (r : ℝ) * @minCoord r ⟨by omega⟩ (fun i ↦ (k i : ℝ)) *
          Real.log (2 * (r : ℝ))) ∧
    paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * @minCoord r ⟨by omega⟩ (fun i ↦ (k i : ℝ)) := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨hp_win, hp_pos, hη_lt_q⟩ := paramP_window_aux hC₀ (d := d) hr hd hk hψ
  obtain ⟨hδ, hL_bounds⟩ := paramDelta_L_aux hC₀ hr hd hd_max hp_win hp_pos
  obtain ⟨hlam0_ge, ht_ge_lam0, hθsq⟩ := paramLam0_t_aux hC₀ hr hd hm_ge hp_win hδ hL_bounds
  obtain ⟨hPi_ub, hXi_ub⟩ :=
    paramPi_Xi_aux hC₀ hr hd hd_max hm_ge hp_win hp_pos hL_bounds hlam0_ge hθsq
  have hθ_pos := thetaRD_pos hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := ((thetaRD_lt_paramB hC₀ hr hd).trans (paramB_lt_one C₀)).le
  have hΓrm_ge_1 :
      1 ≤ paramGammaTheta C₀ r d * (r : ℝ) * minCoord (fun i ↦ (k i : ℝ)) := by
    have hm_pos : 0 < minCoord (fun i ↦ (k i : ℝ)) :=
      lt_minCoord_iff.mpr fun i ↦ Nat.cast_pos.mpr (hk i)
    have h1 : paramCrnd ≤ thetaRD C₀ r d * minCoord (fun i ↦ (k i : ℝ)) := by
      calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * minCoord (fun i ↦ (k i : ℝ)) := hθsq
        _ = thetaRD C₀ r d * (thetaRD C₀ r d * minCoord (fun i ↦ (k i : ℝ))) := by ring
        _ ≤ 1 * (thetaRD C₀ r d * minCoord (fun i ↦ (k i : ℝ))) :=
            mul_le_mul_of_nonneg_right hθ_le_1 (mul_nonneg hθ_pos.le hm_pos.le)
        _ = thetaRD C₀ r d * minCoord (fun i ↦ (k i : ℝ)) := one_mul _
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [paramCrnd_def] at h1
    rw [paramGammaTheta_def, paramGamma_def]
    nlinarith
  have hsStar_ge1 : 1 ≤ paramSStar C₀ d k := by
    rw [paramSStar_def, Nat.one_le_ceil_iff]; linarith
  exact ⟨hp_win, hp_pos, hη_lt_q, hsStar_ge1, hδ, hlam0_ge, ht_ge_lam0, hL_bounds,
    hPi_ub, hXi_ub, hθsq⟩

end ParameterLemmas

end Papers.arxiv_2609_04596
