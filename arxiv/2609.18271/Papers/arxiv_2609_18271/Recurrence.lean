module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Apéry Recurrence and Two-Index Family

Formalization of the classical recurrence and two-index construction from Sections 1 and 2 of
Henrik Bachmann, *A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`).

## Main declarations

- `recCoeffA`, `recCoeffP`, `IsAperyRecurrence`, `seqA`, `seqC`: the second-order Apéry
  recurrence and its canonical rational solutions $A_n$ and $C_n$.
- `altCubicSum`, `weightH`, `alphaSucc`, `betaSucc`, `rhoCoeff`, `transCoeff`: the truncated
  alternating sum $E_m$, weight $h_m$, and auxiliary recurrence/transformation coefficients.
- `classicalPair`, `classicalDiag`: the two-index sequence $U_m^{(k)} \in \mathbb{Q}^2$ and
  its diagonal $D_n = U_n^{(n)}$.
- `classicalPair_recurrence`: each row $m \mapsto U_m^{(k)}$ satisfies the second-order
  recurrence with coefficients $\alpha_{m+1}^{(k)}$ and $\beta_{m+1}^{(k)}$.
- `classicalDiag_recurrence`, `classicalDiag_eq`: the diagonal satisfies the rescaled
  Apéry recurrence and equals $\frac{(n!)^7}{2^n} (\frac{21}{4} C_n, A_n)$.

## Source correspondence

- `eq:panzer`, `eq:initials`: `recCoeffA`, `recCoeffP`, `IsAperyRecurrence`, `seqA`, `seqC`,
  `eq_of_isAperyRecurrence_of_init`, `seqA_zero`..`seqA_five`, `seqC_zero`..`seqC_five`.
- `eq:E-h`, `eq:alpha`, `eq:beta`, `eq:rho`, `eq:T`: `altCubicSum`, `weightH`, `alphaSucc`,
  `betaSucc`, `rhoCoeff`, `transCoeff`.
- `def:classical-family`, `eq:BM-transform`: `classicalPair`.
- `lem:BM`, `eq:m-recurrence`, `eq:R-factor`, `eq:Delta-factor`, `eq:elim-system`:
  `elimR`, `elimR_eq`, `elimDelta`, `elimDelta_eq`, `elimDelta_ne_zero`,
  `classicalPair_recurrence`.
- `eq:diag-A`, `eq:diag-B`, `eq:D-recurrence`, `prop:diagonal`, `eq:diagonal-identity`:
  `classicalDiag`, `classicalDiag_step_A`, `classicalPair_step_B`,
  `classicalDiag_recurrence`, `classicalDiag_zero`, `classicalDiag_one`, `classicalDiag_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### The Apéry recurrence and sequences `A` and `C` -/

/-- Backward coefficient $4 n^2 (16 n^2 - 1)$ in the Apéry recurrence. -/
def recCoeffA (n : ℕ) : ℚ :=
  (4 : ℚ) * (n : ℚ) ^ 2 * (16 * (n : ℚ) ^ 2 - 1)

/-- Definitional equation for `recCoeffA`. -/
theorem recCoeffA_def (n : ℕ) :
    recCoeffA n = (4 : ℚ) * (n : ℚ) ^ 2 * (16 * (n : ℚ) ^ 2 - 1) := by rfl

/-- Middle polynomial coefficient $65 n^4 + 130 n^3 + 105 n^2 + 40 n + 6$ in the Apéry
recurrence. -/
def recCoeffP (n : ℕ) : ℚ :=
  65 * (n : ℚ) ^ 4 + 130 * (n : ℚ) ^ 3 + 105 * (n : ℚ) ^ 2 + 40 * (n : ℚ) + 6

/-- Definitional equation for `recCoeffP`. -/
theorem recCoeffP_def (n : ℕ) :
    recCoeffP n =
      65 * (n : ℚ) ^ 4 + 130 * (n : ℚ) ^ 3 + 105 * (n : ℚ) ^ 2 + 40 * (n : ℚ) + 6 := by rfl

/-- Predicate expressing that `u : ℕ → ℚ` satisfies the second-order Apéry recurrence for all
`n ≥ 1`. -/
def IsAperyRecurrence (u : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    recCoeffA n * u (n - 1) - recCoeffP n * u n + ((n : ℚ) + 1) ^ 4 * u (n + 1) = 0

/-- Definitional characterization of `IsAperyRecurrence`. -/
theorem isAperyRecurrence_iff {u : ℕ → ℚ} :
    IsAperyRecurrence u ↔
      ∀ n : ℕ, 1 ≤ n →
        recCoeffA n * u (n - 1) - recCoeffP n * u n + ((n : ℚ) + 1) ^ 4 * u (n + 1) = 0 := by
  rfl

/-- Accessing the recurrence relation at `n ≥ 1` from `IsAperyRecurrence u`. -/
theorem IsAperyRecurrence.apply {u : ℕ → ℚ} (hu : IsAperyRecurrence u) (n : ℕ)
    (hn : 1 ≤ n) :
    recCoeffA n * u (n - 1) - recCoeffP n * u n + ((n : ℚ) + 1) ^ 4 * u (n + 1) = 0 := by
  exact hu n hn

/-- Forward step formula solving for `u (n + 2)` from `IsAperyRecurrence u`. -/
theorem IsAperyRecurrence.step {u : ℕ → ℚ} (hu : IsAperyRecurrence u) (n : ℕ) :
    u (n + 2) =
      (recCoeffP (n + 1) * u (n + 1) - recCoeffA (n + 1) * u n) / ((n : ℚ) + 2) ^ 4 := by
  have h := hu (n + 1) (by omega)
  have hne : ((n : ℚ) + 2) ^ 4 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel] at h
  have hpow : ((n + 1 : ℕ) : ℚ) + 1 = (n : ℚ) + 2 := by push_cast; ring
  rw [hpow] at h
  field_simp
  linear_combination h

/-- Two solutions of the Apéry recurrence agreeing at `0` and `1` agree everywhere. -/
theorem eq_of_isAperyRecurrence_of_init {u v : ℕ → ℚ}
    (hu : IsAperyRecurrence u) (hv : IsAperyRecurrence v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ n : ℕ, u n = v n
  | 0 => h0
  | 1 => h1
  | n + 2 => by
    rw [hu.step n, hv.step n,
      eq_of_isAperyRecurrence_of_init hu hv h0 h1 (n + 1),
      eq_of_isAperyRecurrence_of_init hu hv h0 h1 n]

private lemma isAperyRecurrence_of_step {u : ℕ → ℚ}
    (hstep : ∀ n : ℕ, u (n + 2) =
      (recCoeffP (n + 1) * u (n + 1) - recCoeffA (n + 1) * u n) / ((n : ℚ) + 2) ^ 4) :
    IsAperyRecurrence u := by
  intro n hn
  cases n with
  | zero => contradiction
  | succ m =>
    have hne : ((m : ℚ) + 2) ^ 4 ≠ 0 := by positivity
    have hpow : ((m + 1 : ℕ) : ℚ) + 1 = (m : ℚ) + 2 := by push_cast; ring
    have hm := hstep m
    simp only [Nat.add_sub_cancel]
    rw [hpow, hm]
    field_simp
    ring

private lemma isAperyRecurrence_const_mul {u : ℕ → ℚ} (c : ℚ) (hu : IsAperyRecurrence u) :
    IsAperyRecurrence (fun n ↦ c * u n) := by
  intro n hn
  have h := hu n hn
  linear_combination c * h

/-- Solution sequence $A_n$ of the Apéry recurrence with $(A_0, A_1) = (1, 6)$. -/
def seqA : ℕ → ℚ
  | 0 => 1
  | 1 => 6
  | n + 2 =>
    (recCoeffP (n + 1) * seqA (n + 1) - recCoeffA (n + 1) * seqA n) / ((n : ℚ) + 2) ^ 4

/-- Solution sequence $C_n$ of the Apéry recurrence with $(C_0, C_1) = (0, 1)$. -/
def seqC : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (recCoeffP (n + 1) * seqC (n + 1) - recCoeffA (n + 1) * seqC n) / ((n : ℚ) + 2) ^ 4

/-- `seqA` satisfies the Apéry recurrence. -/
theorem isAperyRecurrence_seqA : IsAperyRecurrence seqA := by
  exact isAperyRecurrence_of_step (fun _ ↦ rfl)

/-- `seqC` satisfies the Apéry recurrence. -/
theorem isAperyRecurrence_seqC : IsAperyRecurrence seqC := by
  exact isAperyRecurrence_of_step (fun _ ↦ rfl)

/-- Initial value $A_0 = 1$. -/
theorem seqA_zero : seqA 0 = 1 := by rfl

/-- Initial value $A_1 = 6$. -/
theorem seqA_one : seqA 1 = 6 := by rfl

/-- Explicit value $A_2 = 126$. -/
theorem seqA_two : seqA 2 = 126 := by
  rw [seqA, seqA_one, seqA_zero]
  norm_num [recCoeffP, recCoeffA]

/-- Explicit value $A_3 = 3948$. -/
theorem seqA_three : seqA 3 = 3948 := by
  rw [seqA, seqA_two, seqA_one]
  norm_num [recCoeffP, recCoeffA]

/-- Explicit value $A_4 = 149310$. -/
theorem seqA_four : seqA 4 = 149310 := by
  rw [seqA, seqA_three, seqA_two]
  norm_num [recCoeffP, recCoeffA]

/-- Explicit value $A_5 = 6300756$. -/
theorem seqA_five : seqA 5 = 6300756 := by
  rw [seqA, seqA_four, seqA_three]
  norm_num [recCoeffP, recCoeffA]

/-- Initial value $C_0 = 0$. -/
theorem seqC_zero : seqC 0 = 0 := by rfl

/-- Initial value $C_1 = 1$. -/
theorem seqC_one : seqC 1 = 1 := by rfl

/-- Explicit value $C_2 = 173 / 8$. -/
theorem seqC_two : seqC 2 = 173 / 8 := by
  rw [seqC, seqC_one, seqC_zero]
  norm_num [recCoeffP, recCoeffA]

/-- Explicit value $C_3 = 73219 / 108$. -/
theorem seqC_three : seqC 3 = 73219 / 108 := by
  rw [seqC, seqC_two, seqC_one]
  norm_num [recCoeffP, recCoeffA]

/-- Explicit value $C_4 = 4922855 / 192$. -/
theorem seqC_four : seqC 4 = 4922855 / 192 := by
  rw [seqC, seqC_three, seqC_two]
  norm_num [recCoeffP, recCoeffA]

/-- Explicit value $C_5 = 38951317163 / 36000$. -/
theorem seqC_five : seqC 5 = 38951317163 / 36000 := by
  rw [seqC, seqC_four, seqC_three]
  norm_num [recCoeffP, recCoeffA]

/-! ### Two-index classical family and row recurrence -/

/-- Truncated alternating cubic sum $E_m = \sum_{n=1}^m (-1)^{n-1} / n^3$, with $E_0 = 0$. -/
def altCubicSum (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, (-1 : ℚ) ^ k / ((k : ℚ) + 1) ^ 3

/-- Definitional equation for `altCubicSum`. -/
theorem altCubicSum_def (m : ℕ) :
    altCubicSum m = ∑ k ∈ Finset.range m, (-1 : ℚ) ^ k / ((k : ℚ) + 1) ^ 3 := by rfl

/-- Weight factor $h_m = (m!)^2 (2m)! / 8^m$. -/
def weightH (m : ℕ) : ℚ :=
  ((m.factorial : ℚ) ^ 2 * ((2 * m).factorial : ℚ)) / (8 : ℚ) ^ m

/-- Definitional equation for `weightH`. -/
theorem weightH_def (m : ℕ) :
    weightH m = ((m.factorial : ℚ) ^ 2 * ((2 * m).factorial : ℚ)) / (8 : ℚ) ^ m := by rfl

/-- Recurrence coefficient $\alpha_{m+1}^{(k)}$. -/
def alphaSucc (m k : ℕ) : ℚ :=
  (2 * (k : ℚ) + 1) * (2 * (m : ℚ) + 1) * (3 * (m : ℚ) ^ 2 + 3 * (m : ℚ) + 1) / 4

/-- Definitional equation for `alphaSucc`. -/
theorem alphaSucc_def (m k : ℕ) :
    alphaSucc m k =
      (2 * (k : ℚ) + 1) * (2 * (m : ℚ) + 1) * (3 * (m : ℚ) ^ 2 + 3 * (m : ℚ) + 1) / 4 := by rfl

/-- Recurrence coefficient $\beta_{m+1}^{(k)}$. -/
def betaSucc (m k : ℕ) : ℚ :=
  (m : ℚ) ^ 6 * (4 * (m : ℚ) ^ 2 - (2 * (k : ℚ) + 1) ^ 2) / 16

/-- Definitional equation for `betaSucc`. -/
theorem betaSucc_def (m k : ℕ) :
    betaSucc m k = (m : ℚ) ^ 6 * (4 * (m : ℚ) ^ 2 - (2 * (k : ℚ) + 1) ^ 2) / 16 := by rfl

/-- Transformation shift coefficient $\rho_m^{(k)}$. -/
def rhoCoeff (m k : ℕ) : ℚ :=
  ((m : ℚ) - 2 * (k : ℚ) - 2) * (2 * (m : ℚ) + 2 * (k : ℚ) + 1) *
    ((m : ℚ) ^ 2 - 2 * ((k : ℚ) + 1) * (m : ℚ) + 4 * ((k : ℚ) + 1) ^ 2) / 4

/-- Definitional equation for `rhoCoeff`. -/
theorem rhoCoeff_def (m k : ℕ) :
    rhoCoeff m k =
      ((m : ℚ) - 2 * (k : ℚ) - 2) * (2 * (m : ℚ) + 2 * (k : ℚ) + 1) *
        ((m : ℚ) ^ 2 - 2 * ((k : ℚ) + 1) * (m : ℚ) + 4 * ((k : ℚ) + 1) ^ 2) / 4 := by rfl

/-- Transformation scaling factor $T_m^{(k)} = 2 / (2 m - 2 k - 1)$. -/
def transCoeff (m k : ℕ) : ℚ :=
  2 / (2 * (m : ℚ) - 2 * (k : ℚ) - 1)

/-- Definitional equation for `transCoeff`. -/
theorem transCoeff_def (m k : ℕ) :
    transCoeff m k = 2 / (2 * (m : ℚ) - 2 * (k : ℚ) - 1) := by rfl

/-- Two-index sequence $U_m^{(k)} \in \mathbb{Q}^2$ starting from $U_m^{(0)} = h_m (E_m, 1)$. -/
def classicalPair : ℕ → ℕ → ℚ × ℚ
  | m, 0 => (weightH m * altCubicSum m, weightH m)
  | m, k + 1 =>
    let t := transCoeff m k
    let r := rhoCoeff (m + 1) k
    let u1 := classicalPair (m + 1) k
    let u0 := classicalPair m k
    (t * (u1.1 + r * u0.1), t * (u1.2 + r * u0.2))

/-- Base row equation $U_m^{(0)} = h_m (E_m, 1)$. -/
theorem classicalPair_zero (m : ℕ) :
    classicalPair m 0 = (weightH m * altCubicSum m, weightH m) := by rfl

/-- Recursive step equation for `classicalPair`. -/
theorem classicalPair_succ (m k : ℕ) :
    classicalPair m (k + 1) =
      (transCoeff m k * ((classicalPair (m + 1) k).1 + rhoCoeff (m + 1) k * (classicalPair m k).1),
       transCoeff m k *
         ((classicalPair (m + 1) k).2 + rhoCoeff (m + 1) k * (classicalPair m k).2)) := by rfl

/-- Diagonal sequence $D_n = U_n^{(n)} \in \mathbb{Q}^2$. -/
def classicalDiag (n : ℕ) : ℚ × ℚ :=
  classicalPair n n

/-- Definitional equation for `classicalDiag`. -/
theorem classicalDiag_def (n : ℕ) : classicalDiag n = classicalPair n n := by rfl

/-- Elimination sum $R_m^{(k)} = \alpha_{m+1}^{(k)} + \rho_{m+1}^{(k)}$. -/
def elimR (m k : ℕ) : ℚ :=
  alphaSucc m k + rhoCoeff (m + 1) k

/-- Elimination determinant $\Delta_m^{(k)} = \rho_m^{(k)} R_m^{(k)} - \beta_{m+1}^{(k)}$. -/
def elimDelta (m k : ℕ) : ℚ :=
  rhoCoeff m k * elimR m k - betaSucc m k

private lemma transDenom_ne_zero (m k : ℕ) : 2 * (m : ℚ) - 2 * (k : ℚ) - 1 ≠ 0 := by
  intro h
  have hz : (2 * (m : ℤ) - 2 * (k : ℤ) - 1 : ℚ) = 0 := by push_cast; exact h
  have hzi : (2 * (m : ℤ) - 2 * (k : ℤ) - 1 : ℤ) = 0 := by exact_mod_cast hz
  omega

/-- Every scaling factor $T_m^{(k)}$ is nonzero. -/
theorem transCoeff_ne_zero (m k : ℕ) : transCoeff m k ≠ 0 :=
  div_ne_zero (by norm_num) (transDenom_ne_zero m k)

/-- Every weight $h_m$ is strictly positive. -/
theorem weightH_pos (m : ℕ) : 0 < weightH m := by
  have hm : 0 < m.factorial := Nat.factorial_pos m
  have h2m : 0 < (2 * m).factorial := Nat.factorial_pos (2 * m)
  unfold weightH
  positivity

/-- Every weight $h_m$ is nonzero. -/
theorem weightH_ne_zero (m : ℕ) : weightH m ≠ 0 :=
  (weightH_pos m).ne'

private lemma weightH_succ (m : ℕ) :
    weightH (m + 1) = (((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) + 1) / 4) * weightH m := by
  unfold weightH
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [Nat.factorial_succ, h2m, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

/-- Factored form of $R_m^{(k)}$. -/
theorem elimR_eq (m k : ℕ) :
    elimR m k =
      ((m : ℚ) + 2 * (k : ℚ) + 2) * (2 * (m : ℚ) - 2 * (k : ℚ) - 1) *
        ((m : ℚ) ^ 2 + 2 * ((k : ℚ) + 1) * (m : ℚ) + 4 * ((k : ℚ) + 1) ^ 2) / 4 := by
  unfold elimR alphaSucc rhoCoeff
  push_cast
  ring

/-- Factored form of $\Delta_m^{(k)}$. -/
theorem elimDelta_eq (m k : ℕ) :
    elimDelta m k =
      -4 * ((k : ℚ) + 1) ^ 6 * (4 * (m : ℚ) ^ 2 - (2 * (k : ℚ) + 1) ^ 2) := by
  unfold elimDelta
  rw [elimR_eq]
  unfold rhoCoeff betaSucc
  ring

/-- Every elimination determinant $\Delta_m^{(k)}$ is nonzero. -/
theorem elimDelta_ne_zero (m k : ℕ) : elimDelta m k ≠ 0 := by
  rw [elimDelta_eq]
  have hne : (4 * (m : ℤ) ^ 2) ≠ (2 * (k : ℤ) + 1) ^ 2 := by
    have heven : Even (4 * (m : ℤ) ^ 2) := ⟨2 * (m : ℤ) ^ 2, by ring⟩
    have hodd : Odd ((2 * (k : ℤ) + 1) ^ 2) := ⟨2 * (k : ℤ) ^ 2 + 2 * (k : ℤ), by ring⟩
    rcases heven with ⟨a, ha⟩
    rcases hodd with ⟨b, hb⟩
    omega
  have hneQ : 4 * (m : ℚ) ^ 2 - (2 * (k : ℚ) + 1) ^ 2 ≠ 0 := by
    intro h
    have hz : ((4 * (m : ℤ) ^ 2 - (2 * (k : ℤ) + 1) ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      exact h
    have hzi : 4 * (m : ℤ) ^ 2 - (2 * (k : ℤ) + 1) ^ 2 = 0 := by exact_mod_cast hz
    exact hne (sub_eq_zero.mp hzi)
  have hk : ((k : ℚ) + 1) ^ 6 ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (by norm_num) hk) hneQ

private lemma classicalPair_rec_zero_fst (m : ℕ) (hm : 1 ≤ m) :
    (classicalPair (m + 1) 0).1 =
      alphaSucc m 0 * (classicalPair m 0).1 + betaSucc m 0 * (classicalPair (m - 1) 0).1 := by
  cases m with
  | zero => contradiction
  | succ j =>
    simp only [Nat.add_sub_cancel, classicalPair]
    have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℚ) + 2 ≠ 0 := by positivity
    have hE1 : altCubicSum (j + 1) =
        altCubicSum j + (-1 : ℚ) ^ j / ((j : ℚ) + 1) ^ 3 := by
      simp [altCubicSum, Finset.sum_range_succ]
    have hE2 : altCubicSum (j + 2) =
        altCubicSum (j + 1) + (-1 : ℚ) ^ (j + 1) / ((j : ℚ) + 2) ^ 3 := by
      simp [altCubicSum, Finset.sum_range_succ]
      ring
    have hE0 : altCubicSum j = altCubicSum (j + 1) - (-1 : ℚ) ^ j / ((j : ℚ) + 1) ^ 3 := by
      linear_combination -hE1
    rw [hE2, hE0, weightH_succ (j + 1), weightH_succ j]
    unfold alphaSucc betaSucc
    push_cast
    rw [pow_succ]
    field_simp
    ring

private lemma classicalPair_rec_zero_snd (m : ℕ) (hm : 1 ≤ m) :
    (classicalPair (m + 1) 0).2 =
      alphaSucc m 0 * (classicalPair m 0).2 + betaSucc m 0 * (classicalPair (m - 1) 0).2 := by
  cases m with
  | zero => contradiction
  | succ j =>
    simp only [Nat.add_sub_cancel, classicalPair]
    rw [weightH_succ (j + 1), weightH_succ j]
    unfold alphaSucc betaSucc
    push_cast
    ring

private lemma bm_step_scalar {k : ℕ} {u v : ℕ → ℚ}
    (hu : ∀ m : ℕ, 1 ≤ m → u (m + 1) = alphaSucc m k * u m + betaSucc m k * u (m - 1))
    (hv : ∀ m : ℕ, v m = transCoeff m k * (u (m + 1) + rhoCoeff (m + 1) k * u m))
    (m : ℕ) (hm : 1 ≤ m) :
    v (m + 1) = alphaSucc m (k + 1) * v m + betaSucc m (k + 1) * v (m - 1) := by
  cases m with
  | zero => contradiction
  | succ j =>
    simp only [Nat.add_sub_cancel]
    have hu1 := hu (j + 1) (by omega)
    have hu2 := hu (j + 2) (by omega)
    simp only [Nat.add_sub_cancel] at hu1
    have hsub : j + 2 - 1 = j + 1 := by omega
    rw [hsub] at hu2
    have ht0 : transCoeff j k ≠ 0 := transCoeff_ne_zero j k
    have ht1 : transCoeff (j + 1) k ≠ 0 := transCoeff_ne_zero (j + 1) k
    have ht2 : transCoeff (j + 2) k ≠ 0 := transCoeff_ne_zero (j + 2) k
    have hX0 : u (j + 1) + rhoCoeff (j + 1) k * u j = v j / transCoeff j k := by
      rw [hv j]; field_simp
    have hX1 : u (j + 2) + rhoCoeff (j + 2) k * u (j + 1) =
        v (j + 1) / transCoeff (j + 1) k := by
      rw [hv (j + 1)]; field_simp
    have hX2 : u (j + 3) + rhoCoeff (j + 3) k * u (j + 2) =
        v (j + 2) / transCoeff (j + 2) k := by
      rw [hv (j + 2)]; field_simp
    have hE1 : elimR (j + 1) k * u (j + 1) + betaSucc (j + 1) k * u j =
        v (j + 1) / transCoeff (j + 1) k := by
      unfold elimR
      rw [← hX1, hu1]
      ring
    have hU : elimDelta (j + 1) k * u (j + 1) =
        rhoCoeff (j + 1) k * (v (j + 1) / transCoeff (j + 1) k) -
          betaSucc (j + 1) k * (v j / transCoeff j k) := by
      unfold elimDelta
      rw [← hE1, ← hX0]
      ring
    have hElim : v (j + 2) / transCoeff (j + 2) k =
        elimR (j + 2) k * (v (j + 1) / transCoeff (j + 1) k) -
          elimDelta (j + 2) k * u (j + 1) := by
      unfold elimDelta elimR
      rw [← hX2, ← hX1, hu2]
      ring
    have hcomb : elimDelta (j + 1) k * (v (j + 2) / transCoeff (j + 2) k) =
        (elimDelta (j + 1) k * elimR (j + 2) k -
            elimDelta (j + 2) k * rhoCoeff (j + 1) k) *
          (v (j + 1) / transCoeff (j + 1) k) +
          (elimDelta (j + 2) k * betaSucc (j + 1) k) * (v j / transCoeff j k) := by
      linear_combination elimDelta (j + 1) k * hElim - elimDelta (j + 2) k * hU
    have hd1 : elimDelta (j + 1) k ≠ 0 := elimDelta_ne_zero (j + 1) k
    have hc1 :
        transCoeff (j + 2) k *
            (elimDelta (j + 1) k * elimR (j + 2) k - elimDelta (j + 2) k * rhoCoeff (j + 1) k) /
          (elimDelta (j + 1) k * transCoeff (j + 1) k) =
          alphaSucc (j + 1) (k + 1) := by
      have hden_eq : elimDelta (j + 1) k * transCoeff (j + 1) k ≠ 0 := mul_ne_zero hd1 ht1
      have hd2 : 2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1 ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using transDenom_ne_zero (j + 2) k
      have hd1_t : 2 * ((j : ℚ) + 1) - 2 * (k : ℚ) - 1 ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using transDenom_ne_zero (j + 1) k
      have hpoly :
          2 * (elimDelta (j + 1) k * elimR (j + 2) k - elimDelta (j + 2) k * rhoCoeff (j + 1) k) *
              (2 * ((j : ℚ) + 1) - 2 * (k : ℚ) - 1) =
            (2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1) * (elimDelta (j + 1) k * 2) *
              alphaSucc (j + 1) (k + 1) := by
        rw [elimR_eq, elimDelta_eq, elimDelta_eq]
        unfold rhoCoeff alphaSucc
        push_cast
        ring
      rw [div_eq_iff hden_eq]
      unfold transCoeff
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hd2]
      calc
        2 * (elimDelta (j + 1) k * elimR (j + 2) k - elimDelta (j + 2) k * rhoCoeff (j + 1) k) =
            (2 * (elimDelta (j + 1) k * elimR (j + 2) k -
                elimDelta (j + 2) k * rhoCoeff (j + 1) k) *
              (2 * ((j : ℚ) + 1) - 2 * (k : ℚ) - 1)) / (2 * ((j : ℚ) + 1) - 2 * (k : ℚ) - 1) := by
          rw [mul_div_cancel_right₀ _ hd1_t]
        _ = ((2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1) * (elimDelta (j + 1) k * 2) *
              alphaSucc (j + 1) (k + 1)) / (2 * ((j : ℚ) + 1) - 2 * (k : ℚ) - 1) := by
          rw [hpoly]
        _ = alphaSucc (j + 1) (k + 1) * (elimDelta (j + 1) k *
              (2 / (2 * ((j : ℚ) + 1) - 2 * (k : ℚ) - 1))) *
              (2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1) := by
          ring
    have hc2 :
        transCoeff (j + 2) k * (elimDelta (j + 2) k * betaSucc (j + 1) k) /
          (elimDelta (j + 1) k * transCoeff j k) =
          betaSucc (j + 1) (k + 1) := by
      have hden_eq : elimDelta (j + 1) k * transCoeff j k ≠ 0 := mul_ne_zero hd1 ht0
      have hdenj : 2 * (j : ℚ) - 2 * (k : ℚ) - 1 ≠ 0 := transDenom_ne_zero j k
      have hd2 : 2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1 ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using transDenom_ne_zero (j + 2) k
      have hpoly :
          2 * (elimDelta (j + 2) k * betaSucc (j + 1) k) * (2 * (j : ℚ) - 2 * (k : ℚ) - 1) =
            (2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1) * (elimDelta (j + 1) k * 2) *
              betaSucc (j + 1) (k + 1) := by
        rw [elimDelta_eq, elimDelta_eq]
        unfold betaSucc
        push_cast
        ring
      rw [div_eq_iff hden_eq]
      unfold transCoeff
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hd2]
      calc
        2 * (elimDelta (j + 2) k * betaSucc (j + 1) k) =
            (2 * (elimDelta (j + 2) k * betaSucc (j + 1) k) *
              (2 * (j : ℚ) - 2 * (k : ℚ) - 1)) / (2 * (j : ℚ) - 2 * (k : ℚ) - 1) := by
          rw [mul_div_cancel_right₀ _ hdenj]
        _ = ((2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1) * (elimDelta (j + 1) k * 2) *
              betaSucc (j + 1) (k + 1)) / (2 * (j : ℚ) - 2 * (k : ℚ) - 1) := by
          rw [hpoly]
        _ = betaSucc (j + 1) (k + 1) * (elimDelta (j + 1) k *
              (2 / (2 * (j : ℚ) - 2 * (k : ℚ) - 1))) *
              (2 * ((j : ℚ) + 2) - 2 * (k : ℚ) - 1) := by
          ring
    have hv2 : v (j + 2) =
        (transCoeff (j + 2) k *
            (elimDelta (j + 1) k * elimR (j + 2) k - elimDelta (j + 2) k * rhoCoeff (j + 1) k) /
          (elimDelta (j + 1) k * transCoeff (j + 1) k)) * v (j + 1) +
        (transCoeff (j + 2) k * (elimDelta (j + 2) k * betaSucc (j + 1) k) /
          (elimDelta (j + 1) k * transCoeff j k)) * v j := by
      field_simp at hcomb
      field_simp
      linear_combination hcomb
    rw [hc1, hc2] at hv2
    exact hv2

/-- For every fixed `k ≥ 0`, both coordinates of $U_m^{(k)}$ satisfy the second-order
recurrence with coefficients $\alpha_{m+1}^{(k)}$ and $\beta_{m+1}^{(k)}$ for `m ≥ 1`. -/
theorem classicalPair_recurrence (k m : ℕ) (hm : 1 ≤ m) :
    (classicalPair (m + 1) k).1 =
      alphaSucc m k * (classicalPair m k).1 + betaSucc m k * (classicalPair (m - 1) k).1 ∧
    (classicalPair (m + 1) k).2 =
      alphaSucc m k * (classicalPair m k).2 + betaSucc m k * (classicalPair (m - 1) k).2 := by
  induction k generalizing m with
  | zero => exact ⟨classicalPair_rec_zero_fst m hm, classicalPair_rec_zero_snd m hm⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · exact bm_step_scalar (k := k) (u := fun n ↦ (classicalPair n k).1)
        (v := fun n ↦ (classicalPair n (k + 1)).1) (fun n hn ↦ (ih n hn).1) (fun _ ↦ rfl) m hm
    · exact bm_step_scalar (k := k) (u := fun n ↦ (classicalPair n k).2)
        (v := fun n ↦ (classicalPair n (k + 1)).2) (fun n hn ↦ (ih n hn).2) (fun _ ↦ rfl) m hm

/-! ### Diagonal sequence and identification with `seqA` and `seqC` -/

private lemma diag_step_A_scalar (m : ℕ) {u v : ℕ → ℚ}
    (hu : u (m + 2) = alphaSucc (m + 1) m * u (m + 1) + betaSucc (m + 1) m * u m)
    (hv : v (m + 1) = transCoeff (m + 1) m * (u (m + 2) + rhoCoeff (m + 2) m * u (m + 1))) :
    v (m + 1) =
      (21 * ((m : ℚ) + 1) ^ 3 / 2) * u (m + 1) +
        (((m : ℚ) + 1) ^ 6 * (4 * ((m : ℚ) + 1) - 1) / 8) * u m := by
  have ht : transCoeff (m + 1) m = 2 := by
    unfold transCoeff
    push_cast
    ring_nf
  have hr : elimR (m + 1) m = 21 * ((m : ℚ) + 1) ^ 3 / 4 := by
    rw [elimR_eq]
    push_cast
    ring
  have hb : betaSucc (m + 1) m = ((m : ℚ) + 1) ^ 6 * (4 * ((m : ℚ) + 1) - 1) / 16 := by
    unfold betaSucc
    push_cast
    ring
  have heq : v (m + 1) =
      transCoeff (m + 1) m * (elimR (m + 1) m * u (m + 1) + betaSucc (m + 1) m * u m) := by
    unfold elimR
    linear_combination hv + transCoeff (m + 1) m * hu
  rw [heq, ht, hr, hb]
  ring

private lemma diag_step_B_scalar (m : ℕ) {u v : ℕ → ℚ}
    (hu : u (m + 3) = alphaSucc (m + 2) m * u (m + 2) + betaSucc (m + 2) m * u (m + 1))
    (hv1 : v (m + 1) = transCoeff (m + 1) m * (u (m + 2) + rhoCoeff (m + 2) m * u (m + 1)))
    (hv2 : v (m + 2) = transCoeff (m + 2) m * (u (m + 3) + rhoCoeff (m + 3) m * u (m + 2))) :
    v (m + 2) =
      ((3 * ((m : ℚ) + 1) + 1) * (7 * ((m : ℚ) + 1) ^ 2 + 4 * ((m : ℚ) + 1) + 1) / 4) *
          v (m + 1) +
        8 * ((m : ℚ) + 1) ^ 6 * (4 * ((m : ℚ) + 1) + 1) * u (m + 1) := by
  have ht1 : transCoeff (m + 1) m = 2 := by
    unfold transCoeff
    push_cast
    ring_nf
  have ht2 : transCoeff (m + 2) m = 2 / 3 := by
    unfold transCoeff
    push_cast
    ring_nf
  have hr : elimR (m + 2) m =
      3 / 4 * (3 * ((m : ℚ) + 1) + 1) *
        (7 * ((m : ℚ) + 1) ^ 2 + 4 * ((m : ℚ) + 1) + 1) := by
    rw [elimR_eq]
    push_cast
    ring
  have hd : elimDelta (m + 2) m = -12 * ((m : ℚ) + 1) ^ 6 * (4 * ((m : ℚ) + 1) + 1) := by
    rw [elimDelta_eq]
    push_cast
    ring
  have hElim : v (m + 2) / transCoeff (m + 2) m =
      elimR (m + 2) m * (v (m + 1) / transCoeff (m + 1) m) -
        elimDelta (m + 2) m * u (m + 1) := by
    have h1 := transCoeff_ne_zero (m + 1) m
    have h2 := transCoeff_ne_zero (m + 2) m
    unfold elimDelta elimR
    rw [hv2, hv1, hu]
    field_simp
    ring
  rw [ht1, ht2, hr, hd] at hElim
  linear_combination (2 / 3) * hElim

/-- First diagonal step relation expressing $D_n$ in terms of $U_n^{(n-1)}$ and $D_{n-1}$ for
`n ≥ 1`. -/
theorem classicalDiag_step_A (n : ℕ) (hn : 1 ≤ n) :
    (classicalDiag n).1 =
      (21 * (n : ℚ) ^ 3 / 2) * (classicalPair n (n - 1)).1 +
        ((n : ℚ) ^ 6 * (4 * (n : ℚ) - 1) / 8) * (classicalDiag (n - 1)).1 ∧
    (classicalDiag n).2 =
      (21 * (n : ℚ) ^ 3 / 2) * (classicalPair n (n - 1)).2 +
        ((n : ℚ) ^ 6 * (4 * (n : ℚ) - 1) / 8) * (classicalDiag (n - 1)).2 := by
  cases n with
  | zero => contradiction
  | succ m =>
    simp only [Nat.add_sub_cancel, classicalDiag, Nat.cast_add, Nat.cast_one]
    have hrec := classicalPair_recurrence m (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    exact ⟨diag_step_A_scalar m (u := fun n ↦ (classicalPair n m).1)
        (v := fun n ↦ (classicalPair n (m + 1)).1) hrec.1 rfl,
      diag_step_A_scalar m (u := fun n ↦ (classicalPair n m).2)
        (v := fun n ↦ (classicalPair n (m + 1)).2) hrec.2 rfl⟩

/-- Second diagonal step relation expressing $U_{n+1}^{(n)}$ in terms of $D_n$ and
$U_n^{(n-1)}$ for `n ≥ 1`. -/
theorem classicalPair_step_B (n : ℕ) (hn : 1 ≤ n) :
    (classicalPair (n + 1) n).1 =
      ((3 * (n : ℚ) + 1) * (7 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 1) / 4) * (classicalDiag n).1 +
        8 * (n : ℚ) ^ 6 * (4 * (n : ℚ) + 1) * (classicalPair n (n - 1)).1 ∧
    (classicalPair (n + 1) n).2 =
      ((3 * (n : ℚ) + 1) * (7 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 1) / 4) * (classicalDiag n).2 +
        8 * (n : ℚ) ^ 6 * (4 * (n : ℚ) + 1) * (classicalPair n (n - 1)).2 := by
  cases n with
  | zero => contradiction
  | succ m =>
    simp only [Nat.add_sub_cancel, classicalDiag, Nat.cast_add, Nat.cast_one]
    have hrec := classicalPair_recurrence m (m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hrec
    exact ⟨diag_step_B_scalar m (u := fun n ↦ (classicalPair n m).1)
        (v := fun n ↦ (classicalPair n (m + 1)).1) hrec.1 rfl rfl,
      diag_step_B_scalar m (u := fun n ↦ (classicalPair n m).2)
        (v := fun n ↦ (classicalPair n (m + 1)).2) hrec.2 rfl rfl⟩

private lemma diag_recurrence_scalar (n : ℕ) (d2 d1 d0 u1 u0 : ℚ)
    (hA1 : d1 = (21 * (n : ℚ) ^ 3 / 2) * u0 + ((n : ℚ) ^ 6 * (4 * (n : ℚ) - 1) / 8) * d0)
    (hB : u1 = ((3 * (n : ℚ) + 1) * (7 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 1) / 4) * d1 +
      8 * (n : ℚ) ^ 6 * (4 * (n : ℚ) + 1) * u0)
    (hA2 : d2 = (21 * ((n : ℚ) + 1) ^ 3 / 2) * u1 +
      (((n : ℚ) + 1) ^ 6 * (4 * ((n : ℚ) + 1) - 1) / 8) * d1) :
    (2 / ((n : ℚ) + 1) ^ 3) * d2 - recCoeffP n * d1 +
      2 * (n : ℚ) ^ 9 * (16 * (n : ℚ) ^ 2 - 1) * d0 = 0 := by
  have hne : ((n : ℚ) + 1) ^ 3 ≠ 0 := by positivity
  unfold recCoeffP
  field_simp
  linear_combination
    2 * hA2 + 21 * ((n : ℚ) + 1) ^ 3 * hB -
      16 * (n : ℚ) ^ 3 * (4 * (n : ℚ) + 1) * ((n : ℚ) + 1) ^ 3 * hA1

/-- Coordinatewise recurrence satisfied by the diagonal sequence $D_n = U_n^{(n)}$ for
`n ≥ 1`. -/
theorem classicalDiag_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (2 / ((n : ℚ) + 1) ^ 3) * (classicalDiag (n + 1)).1 -
        recCoeffP n * (classicalDiag n).1 +
        2 * (n : ℚ) ^ 9 * (16 * (n : ℚ) ^ 2 - 1) * (classicalDiag (n - 1)).1 = 0 ∧
    (2 / ((n : ℚ) + 1) ^ 3) * (classicalDiag (n + 1)).2 -
        recCoeffP n * (classicalDiag n).2 +
        2 * (n : ℚ) ^ 9 * (16 * (n : ℚ) ^ 2 - 1) * (classicalDiag (n - 1)).2 = 0 := by
  have hA1 := classicalDiag_step_A n hn
  have hB := classicalPair_step_B n hn
  have hA2 := classicalDiag_step_A (n + 1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hA2
  exact ⟨diag_recurrence_scalar n _ _ _ _ _ hA1.1 hB.1 hA2.1,
    diag_recurrence_scalar n _ _ _ _ _ hA1.2 hB.2 hA2.2⟩

/-- Initial value $D_0 = (0, 1)$. -/
theorem classicalDiag_zero : classicalDiag 0 = (0, 1) := by
  norm_num [classicalDiag, classicalPair, weightH, altCubicSum]

/-- Initial value $D_1 = (21 / 8, 3)$. -/
theorem classicalDiag_one : classicalDiag 1 = (21 / 8, 3) := by
  simp only [classicalDiag, classicalPair, transCoeff, rhoCoeff, weightH, altCubicSum,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]

private lemma isAperyRecurrence_rescaled_diag {f : ℕ → ℚ}
    (hf : ∀ n : ℕ, 1 ≤ n →
      (2 / ((n : ℚ) + 1) ^ 3) * f (n + 1) - recCoeffP n * f n +
        2 * (n : ℚ) ^ 9 * (16 * (n : ℚ) ^ 2 - 1) * f (n - 1) = 0) :
    IsAperyRecurrence (fun n ↦ ((2 : ℚ) ^ n / (n.factorial : ℚ) ^ 7) * f n) := by
  intro n hn
  cases n with
  | zero => contradiction
  | succ m =>
    have hm1 : 0 < m.factorial := Nat.factorial_pos m
    have hpow0 : ((m + 1 : ℕ).factorial : ℚ) ≠ 0 := by positivity
    have hrec := hf (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec ⊢
    rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.factorial_succ (m + 1),
      Nat.factorial_succ m]
    unfold recCoeffA
    push_cast
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hmain :
        (4 * ((m : ℚ) + 1) ^ 2 * (16 * ((m : ℚ) + 1) ^ 2 - 1) *
            ((2 : ℚ) ^ m / (m.factorial : ℚ) ^ 7) * f m -
          recCoeffP (m + 1) *
            ((2 : ℚ) ^ (m + 1) / (((m : ℚ) + 1) * (m.factorial : ℚ)) ^ 7) * f (m + 1) +
          (((m : ℚ) + 1) + 1) ^ 4 *
            ((2 : ℚ) ^ ((m + 1) + 1) /
              (((m : ℚ) + 1 + 1) * (((m : ℚ) + 1) * (m.factorial : ℚ))) ^ 7) * f (m + 2)) =
        ((2 : ℚ) ^ (m + 1) / (((m : ℚ) + 1) * (m.factorial : ℚ)) ^ 7) *
          ((2 / (((m : ℚ) + 1) + 1) ^ 3) * f (m + 2) - recCoeffP (m + 1) * f (m + 1) +
            2 * ((m : ℚ) + 1) ^ 9 * (16 * ((m : ℚ) + 1) ^ 2 - 1) * f m) := by
      have hm1q : (m : ℚ) + 1 ≠ 0 := by positivity
      have hmfac : (m.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    have hrec' :
        (2 / (((m : ℚ) + 1) + 1) ^ 3) * f (m + 2) - recCoeffP (m + 1) * f (m + 1) +
          2 * ((m : ℚ) + 1) ^ 9 * (16 * ((m : ℚ) + 1) ^ 2 - 1) * f m = 0 := by
      push_cast at hrec
      exact hrec
    linear_combination hmain +
      ((2 : ℚ) ^ (m + 1) / (((m : ℚ) + 1) * (m.factorial : ℚ)) ^ 7) * hrec'

/-- Explicit identification of the diagonal $D_n = \frac{(n!)^7}{2^n} (\frac{21}{4} C_n, A_n)$
for all `n ≥ 0`. -/
theorem classicalDiag_eq (n : ℕ) :
    (classicalDiag n).1 =
      ((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) * ((21 / 4 : ℚ) * seqC n) ∧
    (classicalDiag n).2 = ((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) * seqA n := by
  let d1 : ℕ → ℚ := fun k ↦ ((2 : ℚ) ^ k / (k.factorial : ℚ) ^ 7) * (classicalDiag k).1
  let d2 : ℕ → ℚ := fun k ↦ ((2 : ℚ) ^ k / (k.factorial : ℚ) ^ 7) * (classicalDiag k).2
  have hd1_rec : IsAperyRecurrence d1 :=
    isAperyRecurrence_rescaled_diag (fun k hk ↦ (classicalDiag_recurrence k hk).1)
  have hd2_rec : IsAperyRecurrence d2 :=
    isAperyRecurrence_rescaled_diag (fun k hk ↦ (classicalDiag_recurrence k hk).2)
  have hc_rec : IsAperyRecurrence (fun k ↦ (21 / 4 : ℚ) * seqC k) :=
    isAperyRecurrence_const_mul (21 / 4 : ℚ) isAperyRecurrence_seqC
  have hd1_0 : d1 0 = (21 / 4 : ℚ) * seqC 0 := by
    simp [d1, classicalDiag_zero, seqC_zero]
  have hd1_1 : d1 1 = (21 / 4 : ℚ) * seqC 1 := by
    simp [d1, classicalDiag_one, seqC_one]
    norm_num
  have hd2_0 : d2 0 = seqA 0 := by
    simp [d2, classicalDiag_zero, seqA_zero]
  have hd2_1 : d2 1 = seqA 1 := by
    simp [d2, classicalDiag_one, seqA_one]
    norm_num
  have h1 := eq_of_isAperyRecurrence_of_init hd1_rec hc_rec hd1_0 hd1_1 n
  have h2 := eq_of_isAperyRecurrence_of_init hd2_rec isAperyRecurrence_seqA hd2_0 hd2_1 n
  have hnfac : 0 < n.factorial := Nat.factorial_pos n
  have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  have hnefac : (n.factorial : ℚ) ^ 7 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have : (classicalDiag n).1 = ((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) * d1 n := by
      simp only [d1]
      field_simp
    rw [this, h1]
  · have : (classicalDiag n).2 = ((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) * d2 n := by
      simp only [d2]
      field_simp
    rw [this, h2]

end Papers.arxiv_2609_18271
