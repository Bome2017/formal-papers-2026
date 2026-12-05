module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.RadialIdentities
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conformal `so(1,2)` Algebra and Equidistant Calogero--Coulomb Hamiltonian

Conformal `so(1,2)` generators `K_1, K_2, K_3`, Casimir `K^2`, radial decompositions, equidistant
Hamiltonian `\Theta_E`, dilation operator `U(\beta) = e^{i\beta K_3}`, and rotated ladder
operators `\bar K_\pm` (`dynCoul-archiv-final.tex`, Sections 3 lines 405--591 and 4.2 lines
886--978).

## Main declarations

- `confGen1`, `confGen2`, `confGen3`, `confGen`, `confCasimir`: `so(1,2)` generators & Casimir.
- `confCasimir_eq_radSq_momSq_add_euler_shift`, `momSqOp_eq_radMomSq_add_radInvSq_confCasimir`.
- `equidistHam`, `dilationOp`, `hasDerivAt_dilationOp_apply`, `betaAngle`.
- `rotConfGen1`, `rotConfGen2`, `rotConfGen3`, `rotConfPlus`, `rotConfMinus`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2603_21325

public section

/-! ### Conformal `so(1,2)` Generators and Commutation Relations -/

/-- First conformal generator `K_1 = (r / 2)(π^2 + 1)` (`\eqref{K123}`,
`dynCoul-archiv-final.tex:416`). -/
noncomputable def confGen1 (N : ℕ) (g : ℝ) : Op N := (1 / 2 : ℂ) • (radOp N * (momSqOp N g + 1))
theorem confGen1_def (N : ℕ) (g : ℝ) :
    confGen1 N g = (1 / 2 : ℂ) • (radOp N * (momSqOp N g + 1)) := by rw [confGen1]

/-- Second conformal generator `K_2 = (r / 2)(π^2 - 1)` (`\eqref{K123}`,
`dynCoul-archiv-final.tex:419`). -/
noncomputable def confGen2 (N : ℕ) (g : ℝ) : Op N := (1 / 2 : ℂ) • (radOp N * (momSqOp N g - 1))
theorem confGen2_def (N : ℕ) (g : ℝ) :
    confGen2 N g = (1 / 2 : ℂ) • (radOp N * (momSqOp N g - 1)) := by rw [confGen2]

/-- Third conformal generator `K_3 = -i(r ∂_r + (N-1)/2)` (`\eqref{K123}`,
`dynCoul-archiv-final.tex:421`). -/
noncomputable def confGen3 (N : ℕ) : Op N := (-Complex.I) • (eulerOp N + (((N : ℂ) - 1) / 2) • 1)
theorem confGen3_def (N : ℕ) :
    confGen3 N = (-Complex.I) • (eulerOp N + (((N : ℂ) - 1) / 2) • 1) := by rw [confGen3]

/-- Indexed tuple `(K_1, K_2, K_3)` of conformal `so(1,2)` generators. -/
noncomputable def confGen (N : ℕ) (g : ℝ) : Fin 3 → Op N :=
  ![confGen1 N g, confGen2 N g, confGen3 N]
theorem confGen_def (N : ℕ) (g : ℝ) :
    confGen N g = ![confGen1 N g, confGen2 N g, confGen3 N] := by rw [confGen]
@[simp] theorem confGen_zero (N : ℕ) (g : ℝ) : confGen N g 0 = confGen1 N g := by
  rw [confGen_def]; rfl
@[simp] theorem confGen_one (N : ℕ) (g : ℝ) : confGen N g 1 = confGen2 N g := by
  rw [confGen_def]; rfl
@[simp] theorem confGen_two (N : ℕ) (g : ℝ) : confGen N g 2 = confGen3 N := by
  rw [confGen_def]; rfl

/-- Minkowski metric diagonal `η = diag(1, -1, -1)` for `so(1,2)`
(`dynCoul-archiv-final.tex:431`). -/
def minkowskiEta : Fin 3 → ℂ := ![1, -1, -1]
theorem minkowskiEta_def : minkowskiEta = ![1, -1, -1] := by rw [minkowskiEta]
@[simp] theorem minkowskiEta_zero : minkowskiEta 0 = 1 := by rw [minkowskiEta_def]; rfl
@[simp] theorem minkowskiEta_one : minkowskiEta 1 = -1 := by rw [minkowskiEta_def]; rfl
@[simp] theorem minkowskiEta_two : minkowskiEta 2 = -1 := by rw [minkowskiEta_def]; rfl

/-- Three-dimensional Levi--Civita symbol `ε_{αβγ}` with `ε_{012} = 1`. -/
def leviCivita3 (α β γ : Fin 3) : ℂ :=
  if (α, β, γ) = (0, 1, 2) ∨ (α, β, γ) = (1, 2, 0) ∨ (α, β, γ) = (2, 0, 1) then 1
  else if (α, β, γ) = (0, 2, 1) ∨ (α, β, γ) = (2, 1, 0) ∨ (α, β, γ) = (1, 0, 2) then -1
  else 0
theorem leviCivita3_def (α β γ : Fin 3) :
    leviCivita3 α β γ =
      if (α, β, γ) = (0, 1, 2) ∨ (α, β, γ) = (1, 2, 0) ∨ (α, β, γ) = (2, 0, 1) then 1
      else if (α, β, γ) = (0, 2, 1) ∨ (α, β, γ) = (2, 1, 0) ∨ (α, β, γ) = (1, 0, 2) then -1
      else 0 := by rw [leviCivita3]

/-- Conformal `so(1,2)` Casimir `K^2 = K_1^2 - K_2^2 - K_3^2` (`\eqref{Ksq}`,
`dynCoul-archiv-final.tex:435`). -/
noncomputable def confCasimir (N : ℕ) (g : ℝ) : Op N :=
  confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - confGen3 N * confGen3 N
theorem confCasimir_def (N : ℕ) (g : ℝ) : confCasimir N g =
    confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - confGen3 N * confGen3 N := by
  rw [confCasimir]

theorem confCasimir_eq_sum (N : ℕ) (g : ℝ) :
    confCasimir N g = ∑ α : Fin 3, minkowskiEta α • (confGen N g α * confGen N g α) := by
  rw [confCasimir_def, Fin.sum_univ_three]; simp [sub_eq_add_neg, add_assoc]

/-- `K_3 = r p_r` (`\eqref{Krad}`, `dynCoul-archiv-final.tex:455`). -/
theorem confGen3_eq_radOp_mul_radMomOp (N : ℕ) : confGen3 N = radOp N * radMomOp N := by
  rw [confGen3_def, radOp_mul_radMomOp]

theorem confGen1_sub_confGen2 (N : ℕ) (g : ℝ) : confGen1 N g - confGen2 N g = radOp N := by
  rw [confGen1_def, confGen2_def, ← smul_sub, ← mul_sub,
    show (momSqOp N g + 1) - (momSqOp N g - 1) = (2 : ℂ) • 1 by rw [two_smul ℂ]; abel,
    mul_smul_comm, mul_one, smul_smul]; norm_num

theorem confGen1_add_confGen2 (N : ℕ) (g : ℝ) :
    confGen1 N g + confGen2 N g = radOp N * momSqOp N g := by
  rw [confGen1_def, confGen2_def, ← smul_add, ← mul_add,
    show (momSqOp N g + 1) + (momSqOp N g - 1) = (2 : ℂ) • momSqOp N g by rw [two_smul ℂ]; abel,
    mul_smul_comm, smul_smul]; norm_num

theorem commOp_confGen1_radOp (N : ℕ) (g : ℝ) :
    commOp (confGen1 N g) (radOp N) = (-Complex.I) • confGen3 N := by
  rw [confGen1_def, commOp_smul_left, commOp_mul_left, commOp_self, zero_mul, add_zero,
    commOp_add_left, commOp_one_left, add_zero, commOp_momSqOp_radOp, mul_smul_comm, smul_smul,
    show (1 / 2 : ℂ) * (-2 * Complex.I) = -Complex.I by ring, confGen3_eq_radOp_mul_radMomOp]

theorem commOp_confGen2_radOp (N : ℕ) (g : ℝ) :
    commOp (confGen2 N g) (radOp N) = (-Complex.I) • confGen3 N := by
  rw [confGen2_def, commOp_smul_left, commOp_mul_left, commOp_self, zero_mul, add_zero,
    commOp_sub_left, commOp_one_left, sub_zero, commOp_momSqOp_radOp, mul_smul_comm, smul_smul,
    show (1 / 2 : ℂ) * (-2 * Complex.I) = -Complex.I by ring, confGen3_eq_radOp_mul_radMomOp]

private theorem commOp_confGen3_radOp (N : ℕ) :
    commOp (confGen3 N) (radOp N) = (-Complex.I) • radOp N := by
  rw [confGen3_def, commOp_smul_left, commOp_add_left, commOp_smul_left, commOp_one_left,
    smul_zero, add_zero, commOp_eulerOp_radOp]

private theorem commOp_confGen3_rad_momSqOp (N : ℕ) (g : ℝ) :
    commOp (confGen3 N) (radOp N * momSqOp N g) = Complex.I • (radOp N * momSqOp N g) := by
  have hm : commOp (confGen3 N) (momSqOp N g) = (2 * Complex.I) • momSqOp N g := by
    rw [confGen3_def, commOp_smul_left, commOp_add_left, commOp_smul_left, commOp_one_left,
      smul_zero, add_zero, commOp_eulerOp_momSqOp, smul_smul]; congr 1; ring
  rw [commOp_mul_right, commOp_confGen3_radOp, hm, smul_mul_assoc, mul_smul_comm, ← add_smul]
  congr 1; ring

/-- Conformal commutator `[K_1, K_2] = i K_3` (`\eqref{comK}`, `dynCoul-archiv-final.tex:426`). -/
theorem commOp_confGen1_confGen2 (N : ℕ) (g : ℝ) :
    commOp (confGen1 N g) (confGen2 N g) = Complex.I • confGen3 N := by
  have hr := congrArg Neg.neg (commOp_confGen1_radOp N g)
  rwa [← confGen1_sub_confGen2 N g, commOp_sub_right, commOp_self, zero_sub, neg_neg,
    ← neg_smul, neg_neg] at hr

private theorem commOp_confGen3_confGen2 (N : ℕ) (g : ℝ) :
    commOp (confGen3 N) (confGen2 N g) = Complex.I • confGen1 N g := by
  rw [confGen2_def, commOp_smul_right, mul_sub, mul_one, commOp_sub_right,
    commOp_confGen3_rad_momSqOp, commOp_confGen3_radOp, neg_smul, sub_neg_eq_add, ← smul_add,
    confGen1_def, mul_add, mul_one, smul_comm]

/-- Conformal commutator `[K_2, K_3] = -i K_1` (`\eqref{comK}`, `dynCoul-archiv-final.tex:426`). -/
theorem commOp_confGen2_confGen3 (N : ℕ) (g : ℝ) :
    commOp (confGen2 N g) (confGen3 N) = (-Complex.I) • confGen1 N g := by
  rw [commOp_antisymm, commOp_confGen3_confGen2, neg_smul]

/-- Conformal commutator `[K_3, K_1] = i K_2` (`\eqref{comK}`, `dynCoul-archiv-final.tex:426`). -/
theorem commOp_confGen3_confGen1 (N : ℕ) (g : ℝ) :
    commOp (confGen3 N) (confGen1 N g) = Complex.I • confGen2 N g := by
  rw [confGen1_def, commOp_smul_right, mul_add, mul_one, commOp_add_right,
    commOp_confGen3_rad_momSqOp, commOp_confGen3_radOp, neg_smul, ← sub_eq_add_neg,
    ← smul_sub, confGen2_def, mul_sub, mul_one, smul_comm]

/-- Unified `so(1,2)` Lie bracket `[K_α, K_β] = -i ∑_γ ε_{αβγ} η_{γγ} K_γ`
(`\eqref{comK}`, `dynCoul-archiv-final.tex:426`). -/
theorem commOp_confGen (N : ℕ) (g : ℝ) (α β : Fin 3) :
    commOp (confGen N g α) (confGen N g β) =
      (-Complex.I) • ∑ γ : Fin 3, (leviCivita3 α β γ * minkowskiEta γ) • confGen N g γ := by
  have h21 : commOp (confGen2 N g) (confGen1 N g) = (-Complex.I) • confGen3 N := by
    rw [commOp_antisymm, commOp_confGen1_confGen2, neg_smul]
  have h13 : commOp (confGen1 N g) (confGen3 N) = (-Complex.I) • confGen2 N g := by
    rw [commOp_antisymm, commOp_confGen3_confGen1, neg_smul]
  fin_cases α <;> fin_cases β <;> simp [leviCivita3_def, commOp_confGen1_confGen2,
    commOp_confGen2_confGen3, commOp_confGen3_confGen1, commOp_confGen3_confGen2, h21, h13]

private theorem commOp_sq_sub_sq_zero {N : ℕ} (A B C : Op N) (c : ℂ)
    (h1 : commOp A C = c • B) (h2 : commOp B C = c • A) : commOp (A * A - B * B) C = 0 := by
  rw [commOp_sub_left, commOp_mul_left, commOp_mul_left, h1, h2, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_add, add_comm (B * A), sub_self]

private theorem commOp_sq_add_sq_zero {N : ℕ} (A B C : Op N) (c : ℂ)
    (h1 : commOp A C = (-c) • B) (h2 : commOp B C = c • A) : commOp (A * A + B * B) C = 0 := by
  rw [commOp_add_left, commOp_mul_left, commOp_mul_left, h1, h2, neg_smul, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← neg_add, ← smul_add,
    ← smul_add, add_comm (B * A), neg_add_cancel]

theorem commOp_confCasimir_confGen1 (N : ℕ) (g : ℝ) :
    commOp (confCasimir N g) (confGen1 N g) = 0 := by
  rw [confCasimir_def, sub_sub, commOp_sub_left, commOp_mul_left, commOp_self, zero_mul,
    mul_zero, add_zero, zero_sub, commOp_sq_add_sq_zero _ _ _ Complex.I
      (by rw [commOp_antisymm, commOp_confGen1_confGen2, neg_smul])
      (commOp_confGen3_confGen1 N g), neg_zero]

theorem commOp_confCasimir_confGen2 (N : ℕ) (g : ℝ) :
    commOp (confCasimir N g) (confGen2 N g) = 0 := by
  rw [confCasimir_def, sub_right_comm, commOp_sub_left, commOp_mul_left, commOp_self, zero_mul,
    mul_zero, add_zero, sub_zero]
  exact commOp_sq_sub_sq_zero _ _ _ Complex.I
    (commOp_confGen1_confGen2 N g) (commOp_confGen3_confGen2 N g)

theorem commOp_confCasimir_confGen3 (N : ℕ) (g : ℝ) :
    commOp (confCasimir N g) (confGen3 N) = 0 := by
  rw [confCasimir_def, commOp_sub_left, commOp_mul_left, commOp_self, zero_mul, mul_zero,
    add_zero, sub_zero]
  exact commOp_sq_sub_sq_zero _ _ _ (-Complex.I)
    (by rw [commOp_antisymm, commOp_confGen3_confGen1, neg_smul]) (commOp_confGen2_confGen3 N g)

theorem commOp_confCasimir_confGen (N : ℕ) (g : ℝ) (α : Fin 3) :
    commOp (confCasimir N g) (confGen N g α) = 0 := by
  fin_cases α <;>
    simp [commOp_confCasimir_confGen1, commOp_confCasimir_confGen2, commOp_confCasimir_confGen3]

/-! ### Radial Decomposition and Casimir Identities -/

/-- `K^2 = (K_1 - K_2)(K_1 + K_2) - i K_3 - K_3^2` (`\eqref{Ksq-pr}`,
`dynCoul-archiv-final.tex:469`). -/
theorem confCasimir_eq_mul_diff (N : ℕ) (g : ℝ) :
    confCasimir N g =
      (confGen1 N g - confGen2 N g) * (confGen1 N g + confGen2 N g) -
        Complex.I • confGen3 N - confGen3 N * confGen3 N := by
  have hcomm := commOp_confGen1_confGen2 N g; rw [commOp_def] at hcomm
  rw [confCasimir_def, sub_mul, mul_add, mul_add, ← hcomm]; abel

private theorem radOp_sq_mul_radMomOp_sq (N : ℕ) :
    radOp N * radOp N * (radMomOp N * radMomOp N) =
      Complex.I • confGen3 N + confGen3 N * confGen3 N := by
  have hcomm := commOp_radOp_radMomOp N; rw [commOp_def] at hcomm
  have hpr : radMomOp N * radOp N = radOp N * radMomOp N - Complex.I • 1 := by rw [← hcomm]; abel
  rw [show radOp N * radOp N * (radMomOp N * radMomOp N) =
      radOp N * (radMomOp N * radOp N + Complex.I • 1) * radMomOp N by
    rw [hpr, sub_add_cancel]; simp only [mul_assoc]]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [← mul_assoc (radOp N), mul_assoc (radOp N * radMomOp N), ← confGen3_eq_radOp_mul_radMomOp,
    add_comm]

/-- `K^2 = r^2 (π^2 - p_r^2)` (`\eqref{Ksq-pr}`, `dynCoul-archiv-final.tex:469`). -/
theorem confCasimir_eq_radSq_sub_radMomSq (N : ℕ) (g : ℝ) :
    confCasimir N g = radOp N * radOp N * (momSqOp N g - radMomOp N * radMomOp N) := by
  rw [confCasimir_eq_mul_diff, confGen1_sub_confGen2, confGen1_add_confGen2, ← mul_assoc,
    mul_sub, radOp_sq_mul_radMomOp_sq]; abel

/-- `K^2 = r^2 π^2 + (r ∂_r)(r ∂_r + N - 2) + (N - 1)(N - 3)/4` (direct algebraic form
bridging `K^2` to `H_Ω + (N - 1)(N - 3)/4` without `r^{-2}`). -/
theorem confCasimir_eq_radSq_momSq_add_euler_shift (N : ℕ) (g : ℝ) :
    confCasimir N g =
      radOp N * radOp N * momSqOp N g + eulerOp N * (eulerOp N + ((N : ℂ) - 2) • 1) +
        (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) • 1 := by
  rw [confCasimir_eq_mul_diff, confGen1_sub_confGen2, confGen1_add_confGen2, ← mul_assoc,
    confGen3_def]
  let c : ℂ := ((N : ℂ) - 1) / 2
  rw [show Complex.I • ((-Complex.I) • (eulerOp N + c • 1)) = eulerOp N + c • 1 by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul],
    show ((-Complex.I) • (eulerOp N + c • 1)) * ((-Complex.I) • (eulerOp N + c • 1)) =
      -((eulerOp N + c • 1) * (eulerOp N + c • 1)) by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul],
    sub_neg_eq_add, sub_eq_add_neg, add_assoc]
  have hexp : -(eulerOp N + c • 1) + (eulerOp N + c • 1) * (eulerOp N + c • 1) =
      eulerOp N * (eulerOp N + ((N : ℂ) - 2) • 1) +
        (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) • 1 := by
    simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul]
    rw [show ((N : ℂ) - 2) = c + c - 1 by dsimp [c]; ring,
      show (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) = c * c - c by dsimp [c]; ring,
      sub_smul, add_smul, sub_smul, one_smul]; abel
  rw [hexp, add_assoc]

/-- `π^2 = p_r^2 + r^{-2} K^2` (`\eqref{pisq}`, `dynCoul-archiv-final.tex:494`). -/
theorem momSqOp_eq_radMomSq_add_radInvSq_confCasimir (N : ℕ) (g : ℝ) :
    momSqOp N g = radMomOp N * radMomOp N + radInvOp N * radInvOp N * confCasimir N g := by
  have h := congrArg (fun X : Op N ↦ radInvOp N * radInvOp N * X)
    (confCasimir_eq_radSq_sub_radMomSq N g)
  have hinv : radInvOp N * radInvOp N * (radOp N * radOp N) = 1 := by
    rw [mul_assoc (radInvOp N), ← mul_assoc (radInvOp N) (radOp N), radInvOp_mul_radOp,
      one_mul, radInvOp_mul_radOp]
  rw [← mul_assoc, hinv, one_mul] at h; exact sub_eq_iff_eq_add'.mp h.symm

/-- `K_1 = (r / 2)(p_r^2 + 1) + K^2 / (2r)` (`\eqref{Krad}`, `dynCoul-archiv-final.tex:451`). -/
theorem confGen1_eq_radMomSq_add_confCasimir (N : ℕ) (g : ℝ) :
    confGen1 N g =
      (1 / 2 : ℂ) • (radOp N * (radMomOp N * radMomOp N + 1)) +
        (1 / 2 : ℂ) • (radInvOp N * confCasimir N g) := by
  rw [confGen1_def, momSqOp_eq_radMomSq_add_radInvSq_confCasimir, add_assoc,
    add_comm (radInvOp N * radInvOp N * confCasimir N g) 1, ← add_assoc, mul_add, smul_add]
  simp only [← mul_assoc, radOp_mul_radInvOp, one_mul]

/-- `K_2 = (r / 2)(p_r^2 - 1) + K^2 / (2r)` (`\eqref{Krad}`, `dynCoul-archiv-final.tex:453`). -/
theorem confGen2_eq_radMomSq_add_confCasimir (N : ℕ) (g : ℝ) :
    confGen2 N g =
      (1 / 2 : ℂ) • (radOp N * (radMomOp N * radMomOp N - 1)) +
        (1 / 2 : ℂ) • (radInvOp N * confCasimir N g) := by
  rw [confGen2_def, momSqOp_eq_radMomSq_add_radInvSq_confCasimir, add_sub_right_comm, mul_add,
    smul_add]
  simp only [← mul_assoc, radOp_mul_radInvOp, one_mul]

/-- `H_γ = p_r^2 / 2 + K^2 / (2 r^2) - γ / r` (`\eqref{HKsq}`, `dynCoul-archiv-final.tex:579`). -/
theorem coulombHam_eq_radMomSq_add_confCasimir (N : ℕ) (g γ : ℝ) :
    coulombHam N g γ =
      (1 / 2 : ℂ) • (radMomOp N * radMomOp N) +
        (1 / 2 : ℂ) • (radInvOp N * radInvOp N * confCasimir N g) - (γ : ℂ) • radInvOp N := by
  rw [coulombHam_def, momSqOp_eq_radMomSq_add_radInvSq_confCasimir, smul_add]

/-! ### Equidistant Hamiltonian `\Theta_E` and Concrete Dilation Unitary `U(\beta)` -/

private theorem smul_add_add_smul_sub {N : ℕ} (a b : ℂ) (X Y : Op N) :
    a • (X + Y) + b • (X - Y) = (a + b) • X + (a - b) • Y := by
  rw [smul_add, smul_sub, add_smul, sub_smul]; abel

/-- Equidistant Calogero--Coulomb Hamiltonian `\Theta_E = r π^2 / 2 - E r` (`\eqref{Theta}`,
`dynCoul-archiv-final.tex:539`). -/
noncomputable def equidistHam (N : ℕ) (g E : ℝ) : Op N :=
  (1 / 2 : ℂ) • (radOp N * momSqOp N g) - (E : ℂ) • radOp N
theorem equidistHam_def (N : ℕ) (g E : ℝ) :
    equidistHam N g E = (1 / 2 : ℂ) • (radOp N * momSqOp N g) - (E : ℂ) • radOp N := by
  rw [equidistHam]

/-- `\Theta_E = \frac{1 - 2E}{2} K_1 + \frac{1 + 2E}{2} K_2` (`dynCoul-archiv-final.tex:550`). -/
theorem equidistHam_eq_comb (N : ℕ) (g E : ℝ) :
    equidistHam N g E =
      ((1 - 2 * (E : ℂ)) / 2) • confGen1 N g + ((1 + 2 * (E : ℂ)) / 2) • confGen2 N g := by
  rw [equidistHam_def, confGen1_def, confGen2_def, mul_add, mul_sub, mul_one, smul_smul, smul_smul,
    smul_add_add_smul_sub,
    show ((1 - 2 * (E : ℂ)) / 2 * (1 / 2) + (1 + 2 * (E : ℂ)) / 2 * (1 / 2)) = 1 / 2 by ring,
    show ((1 - 2 * (E : ℂ)) / 2 * (1 / 2) - (1 + 2 * (E : ℂ)) / 2 * (1 / 2)) = -(E : ℂ) by ring,
    neg_smul, ← sub_eq_add_neg]

/-- `\Theta_{-1/2} = K_1` (`\eqref{ThetaK1}`, `dynCoul-archiv-final.tex:568`). -/
theorem equidistHam_neg_half (N : ℕ) (g : ℝ) : equidistHam N g (-1 / 2) = confGen1 N g := by
  rw [equidistHam_eq_comb]; push_cast; norm_num

theorem radOp_mul_coulombHam_sub (N : ℕ) (g γ E : ℝ) :
    radOp N * (coulombHam N g γ - (E : ℂ) • 1) = equidistHam N g E - (γ : ℂ) • 1 := by
  rw [coulombHam_def, equidistHam_def, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, mul_one, radOp_mul_radInvOp]; abel

theorem coulombHam_eigen_iff_equidistHam_eigen {N : ℕ} (g γ E : ℝ) (ψ : RegFun N) :
    coulombHam N g γ ψ = (E : ℂ) • ψ ↔ equidistHam N g E ψ = (γ : ℂ) • ψ := by
  have hL := radOp_mul_coulombHam_sub N g γ E
  have hR : radInvOp N * (equidistHam N g E - (γ : ℂ) • 1) = coulombHam N g γ - (E : ℂ) • 1 := by
    rw [← hL, ← mul_assoc, radInvOp_mul_radOp, one_mul]
  have go {A B C : Op N} (hBA : B * A = C) (hA : A ψ = 0) : C ψ = 0 := by
    rw [← hBA, mul_apply_eq_comp, hA, map_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp <| by simpa using go hL (by simp [h]),
    fun h ↦ sub_eq_zero.mp <| by simpa using go hR (by simp [h])⟩

/-- `\Theta_E = \frac{1}{2} r p_r^2 + \frac{K^2}{2r} - E r` (`\eqref{TKsq}`,
`dynCoul-archiv-final.tex:582`). -/
theorem equidistHam_eq_rad_radMomSq_add_confCasimir (N : ℕ) (g E : ℝ) :
    equidistHam N g E =
      (1 / 2 : ℂ) • (radOp N * (radMomOp N * radMomOp N)) +
        (1 / 2 : ℂ) • (radInvOp N * confCasimir N g) - (E : ℂ) • radOp N := by
  rw [equidistHam_def, momSqOp_eq_radMomSq_add_radInvSq_confCasimir, mul_add, smul_add]
  simp only [← mul_assoc, radOp_mul_radInvOp, one_mul]

/-- Concrete dilation operator `U(\beta) = e^{i\beta K_3}` acting on `RegFun N` by
`(U(\beta) f)(x) = e^{\frac{N-1}{2}\beta} f(e^{\beta} x)`. -/
noncomputable def dilationOp (N : ℕ) (β : ℝ) : Op N :=
  (Real.exp (((N - 1 : ℝ) / 2) * β) : ℂ) •
    (SmoothMap.compCLM ℂ (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp β • x)
      (Real.exp β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).contDiff.contDiffOn
      (fun _ hx ↦ mem_regDomain_smul hx (Real.exp_ne_zero β))).toLinearMap

@[simp] theorem dilationOp_apply (N : ℕ) (β : ℝ) (f : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (dilationOp N β f).extend x =
      (Real.exp (((N - 1 : ℝ) / 2) * β) : ℂ) * f.extend (Real.exp β • x) := by
  by_cases hx : x ∈ regDomain N
  · have hx' : Real.exp β • x ∈ regDomain N := mem_regDomain_smul hx (Real.exp_ne_zero β)
    rw [dilationOp, LinearMap.smul_apply, RegFun.extend_smul,
      RegFun.extend_apply_of_mem _ hx, RegFun.extend_apply_of_mem _ hx']
    exact congrArg ((Real.exp (((N - 1 : ℝ) / 2) * β) : ℂ) * ·)
      (SmoothMap.compCLM_apply ℂ _ _ _ f ⟨x, hx⟩)
  · have hx' : Real.exp β • x ∉ regDomain N := fun hmem ↦ hx <| by
      simpa [smul_smul, ← Real.exp_add] using mem_regDomain_smul hmem (Real.exp_ne_zero (-β))
    rw [RegFun.extend_apply_of_notMem _ hx, RegFun.extend_apply_of_notMem _ hx', mul_zero]

@[simp] theorem dilationOp_zero (N : ℕ) : dilationOp N 0 = 1 := by
  apply op_ext; intro f x _; simp [one_apply_eq_self]

theorem dilationOp_add (N : ℕ) (α β : ℝ) :
    dilationOp N (α + β) = dilationOp N α * dilationOp N β := by
  apply op_ext; intro f x _
  rw [mul_apply_eq_comp, dilationOp_apply, dilationOp_apply, dilationOp_apply, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add, mul_add, smul_smul, mul_comm (Real.exp β),
    ← Real.exp_add]

@[simp] theorem dilationOp_neg_mul (N : ℕ) (β : ℝ) : dilationOp N (-β) * dilationOp N β = 1 := by
  rw [← dilationOp_add, neg_add_cancel, dilationOp_zero]

@[simp] theorem dilationOp_mul_neg (N : ℕ) (β : ℝ) : dilationOp N β * dilationOp N (-β) = 1 := by
  rw [← dilationOp_add, add_neg_cancel, dilationOp_zero]

private theorem dilationOp_conj_add {N : ℕ} (β : ℝ) (A B : Op N) :
    dilationOp N (-β) * (A + B) * dilationOp N β =
      dilationOp N (-β) * A * dilationOp N β + dilationOp N (-β) * B * dilationOp N β := by
  rw [mul_add, add_mul]
private theorem dilationOp_conj_sub {N : ℕ} (β : ℝ) (A B : Op N) :
    dilationOp N (-β) * (A - B) * dilationOp N β =
      dilationOp N (-β) * A * dilationOp N β - dilationOp N (-β) * B * dilationOp N β := by
  rw [mul_sub, sub_mul]
private theorem dilationOp_conj_smul {N : ℕ} (β : ℝ) (c : ℂ) (A : Op N) :
    dilationOp N (-β) * (c • A) * dilationOp N β =
      c • (dilationOp N (-β) * A * dilationOp N β) := by rw [mul_smul_comm, smul_mul_assoc]
private theorem dilationOp_conj_mul {N : ℕ} (β : ℝ) (A B : Op N) :
    dilationOp N (-β) * (A * B) * dilationOp N β =
      (dilationOp N (-β) * A * dilationOp N β) * (dilationOp N (-β) * B * dilationOp N β) := by
  rw [show dilationOp N (-β) * (A * B) * dilationOp N β =
      dilationOp N (-β) * A * (dilationOp N β * dilationOp N (-β)) * B * dilationOp N β by
    rw [dilationOp_mul_neg, mul_one]; simp only [mul_assoc]]
  simp only [mul_assoc]
private theorem dilationOp_conj_commOp {N : ℕ} (β : ℝ) (A B : Op N) :
    commOp (dilationOp N (-β) * A * dilationOp N β) (dilationOp N (-β) * B * dilationOp N β) =
      dilationOp N (-β) * commOp A B * dilationOp N β := by
  rw [commOp_def, ← dilationOp_conj_mul, ← dilationOp_conj_mul, ← dilationOp_conj_sub, ← commOp_def]
private theorem dilationOp_sandwich_mul (N : ℕ) (β : ℝ) (a b c : ℂ) :
    (Real.exp (((N - 1 : ℝ) / 2) * -β) : ℂ) *
        ((a * b) * ((Real.exp (((N - 1 : ℝ) / 2) * β) : ℂ) * c)) = a * (b * c) := by
  rw [show (Real.exp (((N - 1 : ℝ) / 2) * -β) : ℂ) *
        ((a * b) * ((Real.exp (((N - 1 : ℝ) / 2) * β) : ℂ) * c)) =
      ((Real.exp (((N - 1 : ℝ) / 2) * -β) * Real.exp (((N - 1 : ℝ) / 2) * β) : ℝ) : ℂ) *
        (a * (b * c)) by rw [Complex.ofReal_mul]; ring,
    ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
private theorem exp_smul_neg_smul {N : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Real.exp β • (Real.exp (-β) • x) = x := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem dilationOp_conj_radPowOp (N : ℕ) (β α : ℝ) :
    dilationOp N (-β) * radPowOp N α * dilationOp N β =
      (Real.exp (-(α * β)) : ℂ) • radPowOp N α := by
  apply op_ext; intro f x hx
  have hrpow : ‖Real.exp (-β) • x‖ ^ α = Real.exp (-(α * β)) * ‖x‖ ^ α := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos (-β)).le,
      Real.mul_rpow (Real.exp_pos (-β)).le (norm_nonneg x), ← Real.exp_mul,
      show -β * α = -(α * β) by ring]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, dilationOp_apply,
    radPowOp_apply_of_mem α _ (mem_regDomain_smul hx (Real.exp_ne_zero (-β))), dilationOp_apply,
    LinearMap.smul_apply, RegFun.extend_smul, radPowOp_apply_of_mem α f hx, hrpow,
    exp_smul_neg_smul, Complex.ofReal_mul, dilationOp_sandwich_mul]

theorem dilationOp_conj_radOp (N : ℕ) (β : ℝ) :
    dilationOp N (-β) * radOp N * dilationOp N β = (Real.exp (-β) : ℂ) • radOp N := by
  rw [radOp_eq_radPowOp_one, dilationOp_conj_radPowOp, one_mul]

theorem dilationOp_conj_radInvOp (N : ℕ) (β : ℝ) :
    dilationOp N (-β) * radInvOp N * dilationOp N β = (Real.exp β : ℂ) • radInvOp N := by
  rw [radInvOp_eq_radPowOp_neg_one, dilationOp_conj_radPowOp]; simp

theorem dilationOp_conj_coordOp (N : ℕ) (β : ℝ) (i : Fin N) :
    dilationOp N (-β) * coordOp i * dilationOp N β = (Real.exp (-β) : ℂ) • coordOp i := by
  apply op_ext; intro f x _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, dilationOp_apply, coordOp_apply, dilationOp_apply,
    LinearMap.smul_apply, RegFun.extend_smul, coordOp_apply, exp_smul_neg_smul, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, dilationOp_sandwich_mul]

theorem dilationOp_conj_invDiffOp (N : ℕ) (β : ℝ) (i j : Fin N) :
    dilationOp N (-β) * invDiffOp i j * dilationOp N β = (Real.exp β : ℂ) • invDiffOp i j := by
  by_cases hij : i = j
  · subst hij; simp
  · apply op_ext; intro f x hx
    have hinv : ((Real.exp (-β) * x i - Real.exp (-β) * x j : ℝ) : ℂ)⁻¹ =
        (Real.exp β : ℂ) * ((x i - x j : ℝ) : ℂ)⁻¹ := by
      rw [← mul_sub, Complex.ofReal_mul, mul_inv, ← Complex.ofReal_inv, Real.exp_neg, inv_inv]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, dilationOp_apply,
      invDiffOp_apply_of_mem hij _ (mem_regDomain_smul hx (Real.exp_ne_zero (-β))),
      dilationOp_apply, LinearMap.smul_apply, RegFun.extend_smul, invDiffOp_apply_of_mem hij f hx,
      exp_smul_neg_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hinv,
      dilationOp_sandwich_mul]

theorem permOp_mul_dilationOp (N : ℕ) (σ : Equiv.Perm (Fin N)) (β : ℝ) :
    permOp σ * dilationOp N β = dilationOp N β * permOp σ := by
  apply op_ext; intro f x _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, dilationOp_apply, dilationOp_apply,
    permOp_apply, map_smul]

theorem dilationOp_conj_swapOp (N : ℕ) (β : ℝ) (i j : Fin N) :
    dilationOp N (-β) * swapOp i j * dilationOp N β = swapOp i j := by
  rw [swapOp_def, mul_assoc, permOp_mul_dilationOp, ← mul_assoc, dilationOp_neg_mul, one_mul]

theorem pderivOp_mul_dilationOp (N : ℕ) (β : ℝ) (i : Fin N) :
    pderivOp i * dilationOp N β = (Real.exp β : ℂ) • (dilationOp N β * pderivOp i) := by
  apply op_ext; intro f x hx
  let S := Real.exp β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  let c : ℂ := (Real.exp (((N - 1 : ℝ) / 2) * β) : ℂ)
  have hx' : S x ∈ regDomain N := mem_regDomain_smul hx (Real.exp_ne_zero β)
  rw [mul_apply_eq_comp, LinearMap.smul_apply, RegFun.extend_smul, mul_apply_eq_comp,
    dilationOp_apply, pderivOp_eq_of_eqOn i hx (fun y _ ↦ dilationOp_apply N β f y)
      (((f.hasFDerivAt hx').comp x S.hasFDerivAt).const_smul c),
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change c * (fderiv ℝ f.extend (S x)) (Real.exp β • basisVec i) =
    (Real.exp β : ℂ) * (c * (pderivOp i f).extend (S x))
  rw [(fderiv ℝ f.extend (S x)).map_smul, Complex.real_smul, pderivOp_apply_of_mem i f hx']; ring

theorem dilationOp_conj_pderivOp (N : ℕ) (β : ℝ) (i : Fin N) :
    dilationOp N (-β) * pderivOp i * dilationOp N β = (Real.exp β : ℂ) • pderivOp i := by
  rw [mul_assoc, pderivOp_mul_dilationOp, mul_smul_comm, ← mul_assoc, dilationOp_neg_mul, one_mul]

theorem dilationOp_conj_dunklOp (N : ℕ) (β g : ℝ) (i : Fin N) :
    dilationOp N (-β) * dunklOp g i * dilationOp N β = (Real.exp β : ℂ) • dunklOp g i := by
  rw [dunklOp_def, dilationOp_conj_sub, dilationOp_conj_pderivOp, dilationOp_conj_smul,
    Finset.mul_sum, Finset.sum_mul, show (∑ j ∈ Finset.univ.erase i,
      dilationOp N (-β) * (invDiffOp i j * swapOp i j) * dilationOp N β) =
      (Real.exp β : ℂ) • ∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j from by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dilationOp_conj_mul, dilationOp_conj_invDiffOp, dilationOp_conj_swapOp, smul_mul_assoc],
    smul_comm (g : ℂ) (Real.exp β : ℂ), ← smul_sub]

theorem dilationOp_conj_dunklMomOp (N : ℕ) (β g : ℝ) (i : Fin N) :
    dilationOp N (-β) * dunklMomOp g i * dilationOp N β = (Real.exp β : ℂ) • dunklMomOp g i := by
  rw [dunklMomOp_def, dilationOp_conj_smul, dilationOp_conj_dunklOp, smul_comm]

theorem dilationOp_conj_momSqOp (N : ℕ) (β g : ℝ) :
    dilationOp N (-β) * momSqOp N g * dilationOp N β = (Real.exp (2 * β) : ℂ) • momSqOp N g := by
  rw [momSqOp_def, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dilationOp_conj_mul, dilationOp_conj_dunklMomOp, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Complex.ofReal_mul, ← Real.exp_add, two_mul]

theorem dilationOp_conj_eulerOp (N : ℕ) (β : ℝ) :
    dilationOp N (-β) * eulerOp N * dilationOp N β = eulerOp N := by
  rw [eulerOp_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dilationOp_conj_mul, dilationOp_conj_coordOp, dilationOp_conj_pderivOp, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, one_smul]

theorem dilationOp_conj_confGen3 (N : ℕ) (β : ℝ) :
    dilationOp N (-β) * confGen3 N * dilationOp N β = confGen3 N := by
  rw [confGen3_def, dilationOp_conj_smul, dilationOp_conj_add, dilationOp_conj_eulerOp,
    dilationOp_conj_smul, mul_one, dilationOp_neg_mul]

theorem confGen3_mul_dilationOp (N : ℕ) (β : ℝ) :
    confGen3 N * dilationOp N β = dilationOp N β * confGen3 N := by
  rw [← one_mul (confGen3 N * dilationOp N β), ← dilationOp_mul_neg N β, mul_assoc,
    ← mul_assoc (dilationOp N (-β)), dilationOp_conj_confGen3]

private theorem regFun_sum_extend {N : ℕ} (s : Finset (Fin N)) (F : Fin N → RegFun N)
    (y : EuclideanSpace ℝ (Fin N)) : (∑ i ∈ s, F i).extend y = ∑ i ∈ s, (F i).extend y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem hasDerivAt_dilationOp_apply (N : ℕ) (β : ℝ) (f : RegFun N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    HasDerivAt (fun t ↦ (dilationOp N t f).extend x)
      (((Complex.I • confGen3 N * dilationOp N β) f).extend x) β := by
  let c : ℝ → ℂ := fun t ↦ (Real.exp (((N - 1 : ℝ) / 2) * t) : ℂ)
  have hc : HasDerivAt c (c β * (((N : ℂ) - 1) / 2)) β := by
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt β
      ((Real.hasDerivAt_exp (((N - 1 : ℝ) / 2) * β)).comp β
        (by simpa using (hasDerivAt_id β).const_mul ((N - 1 : ℝ) / 2)))
    change HasDerivAt c (Complex.ofRealCLM _) β at hcomp
    rwa [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] at hcomp
  let y : EuclideanSpace ℝ (Fin N) := Real.exp β • x
  have hy : y ∈ regDomain N := mem_regDomain_smul hx (Real.exp_ne_zero β)
  have heuler : fderiv ℝ f.extend y y = (eulerOp N f).extend y := by
    nth_rw 2 [show y = ∑ i : Fin N, y i • basisVec i by ext j; simp [basisVec_apply]]
    rw [map_sum, eulerOp_def, LinearMap.sum_apply, regFun_sum_extend]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(fderiv ℝ f.extend y).map_smul, Complex.real_smul, mul_apply_eq_comp, coordOp_apply,
      pderivOp_apply_of_mem i f hy]
  have hrhs : ((Complex.I • confGen3 N * dilationOp N β) f).extend x =
      (c β * (((N : ℂ) - 1) / 2)) * f.extend y + c β * fderiv ℝ f.extend y y := by
    rw [smul_mul_assoc, LinearMap.smul_apply, RegFun.extend_smul, confGen3_mul_dilationOp,
      mul_apply_eq_comp, dilationOp_apply, confGen3_def, LinearMap.smul_apply, RegFun.extend_smul,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, RegFun.extend_add,
      RegFun.extend_smul, heuler]
    change Complex.I * (c β * (-Complex.I * ((eulerOp N f).extend y +
      (((N : ℂ) - 1) / 2) * f.extend y))) = _
    rw [show Complex.I * (c β * (-Complex.I * ((eulerOp N f).extend y +
          (((N : ℂ) - 1) / 2) * f.extend y))) =
        (Complex.I * -Complex.I) * (c β * ((eulerOp N f).extend y +
          (((N : ℂ) - 1) / 2) * f.extend y)) by ring,
      mul_neg, Complex.I_mul_I, neg_neg, one_mul]; ring
  have hfun : (fun t ↦ (dilationOp N t f).extend x) = fun t ↦ c t * f.extend (Real.exp t • x) :=
    funext fun t ↦ dilationOp_apply N t f x
  rw [hfun, hrhs]
  exact hc.mul ((f.hasFDerivAt hy).comp_hasDerivAt β ((Real.hasDerivAt_exp β).smul_const x))

private theorem dilationOp_conj_rad_momSqOp (N : ℕ) (β g : ℝ) :
    dilationOp N (-β) * (radOp N * momSqOp N g) * dilationOp N β =
      (Real.exp β : ℂ) • (radOp N * momSqOp N g) := by
  rw [dilationOp_conj_mul, dilationOp_conj_radOp, dilationOp_conj_momSqOp, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, show -β + 2 * β = β by ring]

private theorem ofReal_cosh_pm_sinh (β : ℝ) :
    (Real.cosh β : ℂ) * (1 / 2) + (Real.sinh β : ℂ) * (1 / 2) = (1 / 2 : ℂ) * Real.exp β ∧
      (Real.cosh β : ℂ) * (1 / 2) - (Real.sinh β : ℂ) * (1 / 2) = (1 / 2 : ℂ) * Real.exp (-β) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
  constructor <;> ring

theorem dilationOp_conj_confGen1 (N : ℕ) (β g : ℝ) :
    dilationOp N (-β) * confGen1 N g * dilationOp N β =
      (Real.cosh β : ℂ) • confGen1 N g + (Real.sinh β : ℂ) • confGen2 N g := by
  rw [confGen1_def, confGen2_def, mul_add, mul_sub, mul_one, dilationOp_conj_smul,
    dilationOp_conj_add, dilationOp_conj_rad_momSqOp, dilationOp_conj_radOp, smul_smul, smul_smul,
    smul_add_add_smul_sub, smul_add, smul_smul, smul_smul, (ofReal_cosh_pm_sinh β).1,
    (ofReal_cosh_pm_sinh β).2]

theorem dilationOp_conj_confGen2 (N : ℕ) (β g : ℝ) :
    dilationOp N (-β) * confGen2 N g * dilationOp N β =
      (Real.sinh β : ℂ) • confGen1 N g + (Real.cosh β : ℂ) • confGen2 N g := by
  rw [confGen1_def, confGen2_def, mul_add, mul_sub, mul_one, dilationOp_conj_smul,
    dilationOp_conj_sub, dilationOp_conj_rad_momSqOp, dilationOp_conj_radOp, smul_smul, smul_smul,
    smul_add_add_smul_sub, add_comm ((Real.sinh β : ℂ) * _), smul_sub, smul_smul, smul_smul,
    (ofReal_cosh_pm_sinh β).1,
    show ((Real.sinh β : ℂ) * (1 / 2) - (Real.cosh β : ℂ) * (1 / 2)) =
      -((1 / 2 : ℂ) * (Real.exp (-β) : ℂ)) by rw [← neg_sub, (ofReal_cosh_pm_sinh β).2],
    neg_smul, ← sub_eq_add_neg]

theorem dilationOp_conj_confCasimir (N : ℕ) (β g : ℝ) :
    dilationOp N (-β) * confCasimir N g * dilationOp N β = confCasimir N g := by
  rw [confCasimir_eq_radSq_momSq_add_euler_shift, dilationOp_conj_add, dilationOp_conj_add,
    show dilationOp N (-β) * (radOp N * radOp N * momSqOp N g) * dilationOp N β =
        radOp N * radOp N * momSqOp N g by
      rw [mul_assoc (radOp N), dilationOp_conj_mul, dilationOp_conj_radOp,
        dilationOp_conj_rad_momSqOp, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul, ← mul_assoc],
    dilationOp_conj_mul, dilationOp_conj_eulerOp, dilationOp_conj_add, dilationOp_conj_eulerOp,
    dilationOp_conj_smul, mul_one, dilationOp_neg_mul, dilationOp_conj_smul, mul_one,
    dilationOp_neg_mul]

/-- Hyperbolic rotation angle `\beta` satisfying `\tanh\beta = (1+2E)/(1-2E)`
(`\eqref{ThetaK}`, `dynCoul-archiv-final.tex:560`). -/
noncomputable def betaAngle (E : ℝ) : ℝ := Real.artanh ((1 + 2 * E) / (1 - 2 * E))
theorem betaAngle_def (E : ℝ) :
    betaAngle E = Real.artanh ((1 + 2 * E) / (1 - 2 * E)) := by rw [betaAngle]

theorem betaAngle_neg_half : betaAngle (-1 / 2) = 0 := by
  rw [betaAngle_def]; norm_num [Real.artanh_zero]

private theorem ratio_mem_Ioo {E : ℝ} (hE : E < 0) :
    (1 + 2 * E) / (1 - 2 * E) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 1 - 2 * E := by linarith
  exact ⟨by rw [lt_div_iff₀ hden]; linarith, by rw [div_lt_one hden]; linarith⟩
private theorem sqrt_one_sub_ratio_sq {E : ℝ} (hE : E < 0) :
    Real.sqrt (1 - ((1 + 2 * E) / (1 - 2 * E)) ^ 2) = 2 * Real.sqrt (-2 * E) / (1 - 2 * E) := by
  have hden : 0 < 1 - 2 * E := by linarith
  rw [show 1 - ((1 + 2 * E) / (1 - 2 * E)) ^ 2 = (2 * Real.sqrt (-2 * E) / (1 - 2 * E)) ^ 2 by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith),
        one_sub_div (pow_ne_zero 2 hden.ne')]; congr 1; ring,
    Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hden.le)]

theorem tanh_betaAngle {E : ℝ} (hE : E < 0) :
    Real.tanh (betaAngle E) = (1 + 2 * E) / (1 - 2 * E) := by
  rw [betaAngle_def, Real.tanh_artanh (ratio_mem_Ioo hE)]
theorem cosh_betaAngle {E : ℝ} (hE : E < 0) :
    Real.cosh (betaAngle E) = (1 - 2 * E) / (2 * Real.sqrt (-2 * E)) := by
  have hsqrt_pos : 0 < Real.sqrt (-2 * E) := Real.sqrt_pos.mpr (by linarith)
  rw [betaAngle_def, Real.cosh_artanh (ratio_mem_Ioo hE), sqrt_one_sub_ratio_sq hE]; field_simp
theorem sinh_betaAngle {E : ℝ} (hE : E < 0) :
    Real.sinh (betaAngle E) = (1 + 2 * E) / (2 * Real.sqrt (-2 * E)) := by
  have hden : 0 < 1 - 2 * E := by linarith
  have hsqrt_pos : 0 < Real.sqrt (-2 * E) := Real.sqrt_pos.mpr (by linarith)
  rw [betaAngle_def, Real.sinh_artanh (ratio_mem_Ioo hE), sqrt_one_sub_ratio_sq hE]; field_simp

/-- `\Theta_E = \sqrt{-2E} e^{-i\beta K_3} K_1 e^{i\beta K_3}` (`\eqref{ThetaK}`,
`dynCoul-archiv-final.tex:556`). -/
theorem equidistHam_eq_dilationOp_conj (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    (Real.sqrt (-2 * E) : ℂ) •
        (dilationOp N (-betaAngle E) * confGen1 N g * dilationOp N (betaAngle E)) =
      equidistHam N g E := by
  have hne : Real.sqrt (-2 * E) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmul (a : ℝ) : Real.sqrt (-2 * E) * (a / (2 * Real.sqrt (-2 * E))) = a / 2 := by
    rw [show Real.sqrt (-2 * E) * (a / (2 * Real.sqrt (-2 * E))) =
      Real.sqrt (-2 * E) / Real.sqrt (-2 * E) * (a / 2) by ring, div_self hne, one_mul]
  rw [dilationOp_conj_confGen1, smul_add, smul_smul, smul_smul, cosh_betaAngle hE,
    sinh_betaAngle hE, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hmul, hmul, equidistHam_eq_comb]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_ofNat]

/-! ### Rotated Conformal Generators and Ladder Operators -/

/-- Rotated conformal generator `\bar K_1 = U(-\beta) K_1 U(\beta)` (`\eqref{bKA}`,
`dynCoul-archiv-final.tex:888`). -/
noncomputable def rotConfGen1 (N : ℕ) (g E : ℝ) : Op N :=
  dilationOp N (-betaAngle E) * confGen1 N g * dilationOp N (betaAngle E)
theorem rotConfGen1_def (N : ℕ) (g E : ℝ) : rotConfGen1 N g E =
    dilationOp N (-betaAngle E) * confGen1 N g * dilationOp N (betaAngle E) := by rw [rotConfGen1]
/-- Rotated conformal generator `\bar K_2 = U(-\beta) K_2 U(\beta)` (`\eqref{bKA}`,
`dynCoul-archiv-final.tex:888`). -/
noncomputable def rotConfGen2 (N : ℕ) (g E : ℝ) : Op N :=
  dilationOp N (-betaAngle E) * confGen2 N g * dilationOp N (betaAngle E)
theorem rotConfGen2_def (N : ℕ) (g E : ℝ) : rotConfGen2 N g E =
    dilationOp N (-betaAngle E) * confGen2 N g * dilationOp N (betaAngle E) := by rw [rotConfGen2]
/-- Rotated third conformal generator `\bar K_3 = K_3` (`\eqref{bKA}`,
`dynCoul-archiv-final.tex:894`). -/
noncomputable def rotConfGen3 (N : ℕ) : Op N := confGen3 N
theorem rotConfGen3_def (N : ℕ) : rotConfGen3 N = confGen3 N := by rw [rotConfGen3]
/-- Rotated raising ladder operator `\bar K_+ = \bar K_2 + i K_3` (`\eqref{Kpm'}`,
`dynCoul-archiv-final.tex:951`). -/
noncomputable def rotConfPlus (N : ℕ) (g E : ℝ) : Op N :=
  rotConfGen2 N g E + Complex.I • rotConfGen3 N
theorem rotConfPlus_def (N : ℕ) (g E : ℝ) :
    rotConfPlus N g E = rotConfGen2 N g E + Complex.I • rotConfGen3 N := by rw [rotConfPlus]
/-- Rotated lowering ladder operator `\bar K_- = \bar K_2 - i K_3` (`\eqref{Kpm'}`,
`dynCoul-archiv-final.tex:951`). -/
noncomputable def rotConfMinus (N : ℕ) (g E : ℝ) : Op N :=
  rotConfGen2 N g E - Complex.I • rotConfGen3 N
theorem rotConfMinus_def (N : ℕ) (g E : ℝ) :
    rotConfMinus N g E = rotConfGen2 N g E - Complex.I • rotConfGen3 N := by rw [rotConfMinus]

/-- `\Theta_E = \sqrt{-2E} \bar K_1` (`\eqref{ThetaK'}`, `dynCoul-archiv-final.tex:928`). -/
theorem equidistHam_eq_sqrt_mul_rotConfGen1 (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    equidistHam N g E = (Real.sqrt (-2 * E) : ℂ) • rotConfGen1 N g E := by
  rw [rotConfGen1_def, equidistHam_eq_dilationOp_conj N g hE]

/-- `\bar K_1 = \frac{r}{\sqrt{-2E}} (\frac{\pi^2}{2} - E)` (`\eqref{bK}`,
`dynCoul-archiv-final.tex:919`). -/
theorem rotConfGen1_eq (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    rotConfGen1 N g E =
      ((Real.sqrt (-2 * E))⁻¹ : ℂ) • (radOp N * ((1 / 2 : ℂ) • momSqOp N g - (E : ℂ) • 1)) := by
  have h1 : rotConfGen1 N g E = ((Real.sqrt (-2 * E))⁻¹ : ℂ) • equidistHam N g E := by
    rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'), one_smul]
  rw [h1, equidistHam_def, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, smul_sub, smul_smul,
    smul_smul]

/-- `\bar K_2 = \frac{r}{\sqrt{-2E}} (\frac{\pi^2}{2} + E)` (`\eqref{bK}`,
`dynCoul-archiv-final.tex:919`). -/
theorem rotConfGen2_eq (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    rotConfGen2 N g E =
      ((Real.sqrt (-2 * E))⁻¹ : ℂ) • (radOp N * ((1 / 2 : ℂ) • momSqOp N g + (E : ℂ) • 1)) := by
  have h1c := congrArg ((↑) : ℝ → ℂ) <| show
      Real.sinh (betaAngle E) * (1 / 2) + Real.cosh (betaAngle E) * (1 / 2) =
        (Real.sqrt (-2 * E))⁻¹ * (1 / 2) by
    rw [sinh_betaAngle hE, cosh_betaAngle hE, inv_eq_one_div]; ring
  have h2c := congrArg ((↑) : ℝ → ℂ) <| show
      Real.sinh (betaAngle E) * (1 / 2) - Real.cosh (betaAngle E) * (1 / 2) =
        (Real.sqrt (-2 * E))⁻¹ * E by
    rw [sinh_betaAngle hE, cosh_betaAngle hE, inv_eq_one_div]; ring
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_ofNat] at h1c h2c
  rw [rotConfGen2_def, dilationOp_conj_confGen2, confGen1_def, confGen2_def, mul_add, mul_sub,
    mul_one, smul_smul, smul_smul, smul_add_add_smul_sub, mul_add, mul_smul_comm, mul_smul_comm,
    mul_one, smul_add, smul_smul, smul_smul, h1c, h2c]

theorem rotConfCasimir_eq (N : ℕ) (g E : ℝ) :
    rotConfGen1 N g E * rotConfGen1 N g E - rotConfGen2 N g E * rotConfGen2 N g E -
        rotConfGen3 N * rotConfGen3 N = confCasimir N g := by
  rw [rotConfGen1_def, rotConfGen2_def, rotConfGen3_def, ← dilationOp_conj_confGen3 N (betaAngle E),
    ← dilationOp_conj_mul, ← dilationOp_conj_mul, ← dilationOp_conj_mul, ← dilationOp_conj_sub,
    ← dilationOp_conj_sub, ← confCasimir_def, dilationOp_conj_confCasimir]

theorem commOp_rotConfGen1_rotConfGen2 (N : ℕ) (g E : ℝ) :
    commOp (rotConfGen1 N g E) (rotConfGen2 N g E) = Complex.I • rotConfGen3 N := by
  rw [rotConfGen1_def, rotConfGen2_def, rotConfGen3_def, dilationOp_conj_commOp,
    commOp_confGen1_confGen2, dilationOp_conj_smul, dilationOp_conj_confGen3]

theorem commOp_rotConfGen2_rotConfGen3 (N : ℕ) (g E : ℝ) :
    commOp (rotConfGen2 N g E) (rotConfGen3 N) = (-Complex.I) • rotConfGen1 N g E := by
  rw [rotConfGen2_def, rotConfGen3_def, rotConfGen1_def,
    ← dilationOp_conj_confGen3 N (betaAngle E), dilationOp_conj_commOp, commOp_confGen2_confGen3,
    dilationOp_conj_smul]

theorem commOp_rotConfGen3_rotConfGen1 (N : ℕ) (g E : ℝ) :
    commOp (rotConfGen3 N) (rotConfGen1 N g E) = Complex.I • rotConfGen2 N g E := by
  rw [rotConfGen3_def, rotConfGen1_def, rotConfGen2_def,
    ← dilationOp_conj_confGen3 N (betaAngle E), dilationOp_conj_commOp, commOp_confGen3_confGen1,
    dilationOp_conj_smul]

/-- `[\bar K_1, \bar K_+] = \bar K_+` (`\eqref{Kpm'}`, `dynCoul-archiv-final.tex:954`). -/
theorem commOp_rotConfGen1_rotConfPlus (N : ℕ) (g E : ℝ) :
    commOp (rotConfGen1 N g E) (rotConfPlus N g E) = rotConfPlus N g E := by
  rw [rotConfPlus_def, commOp_add_right, commOp_rotConfGen1_rotConfGen2, commOp_smul_right,
    commOp_antisymm (rotConfGen1 N g E) (rotConfGen3 N), commOp_rotConfGen3_rotConfGen1,
    smul_neg, smul_smul, Complex.I_mul_I, neg_smul, neg_neg, one_smul, add_comm]

/-- `[\bar K_1, \bar K_-] = -\bar K_-` (`\eqref{Kpm'}`, `dynCoul-archiv-final.tex:954`). -/
theorem commOp_rotConfGen1_rotConfMinus (N : ℕ) (g E : ℝ) :
    commOp (rotConfGen1 N g E) (rotConfMinus N g E) = -rotConfMinus N g E := by
  rw [rotConfMinus_def, commOp_sub_right, commOp_rotConfGen1_rotConfGen2, commOp_smul_right,
    commOp_antisymm (rotConfGen1 N g E) (rotConfGen3 N), commOp_rotConfGen3_rotConfGen1,
    smul_neg, smul_smul, Complex.I_mul_I, neg_smul, neg_neg, one_smul, neg_sub]

/-- `[\bar K_+, \bar K_-] = -2 \bar K_1` (`\eqref{Kpm'}`, `dynCoul-archiv-final.tex:957`). -/
theorem commOp_rotConfPlus_rotConfMinus (N : ℕ) (g E : ℝ) :
    commOp (rotConfPlus N g E) (rotConfMinus N g E) = (-2 : ℂ) • rotConfGen1 N g E := by
  have h1 : commOp (rotConfGen2 N g E) (Complex.I • rotConfGen3 N) = rotConfGen1 N g E := by
    rw [commOp_smul_right, commOp_rotConfGen2_rotConfGen3, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
  rw [rotConfPlus_def, rotConfMinus_def, commOp_add_left, commOp_sub_right, commOp_sub_right,
    commOp_self, zero_sub, commOp_self, sub_zero, commOp_antisymm (Complex.I • rotConfGen3 N),
    h1, ← neg_add, ← two_smul ℂ, ← neg_smul]

/-- `[\Theta_E, \bar K_+] = \sqrt{-2E} \bar K_+` (`\eqref{comThetaKpm}`,
`dynCoul-archiv-final.tex:974`). -/
theorem commOp_equidistHam_rotConfPlus (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    commOp (equidistHam N g E) (rotConfPlus N g E) =
      (Real.sqrt (-2 * E) : ℂ) • rotConfPlus N g E := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, commOp_smul_left, commOp_rotConfGen1_rotConfPlus]

/-- `[\Theta_E, \bar K_-] = -\sqrt{-2E} \bar K_-` (`\eqref{comThetaKpm}`,
`dynCoul-archiv-final.tex:974`). -/
theorem commOp_equidistHam_rotConfMinus (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    commOp (equidistHam N g E) (rotConfMinus N g E) =
      -((Real.sqrt (-2 * E) : ℂ) • rotConfMinus N g E) := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, commOp_smul_left,
    commOp_rotConfGen1_rotConfMinus, smul_neg]

end

end Papers.arxiv_2603_21325
