module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tshifhiwa Murovhi, Mensah Folly-Gbetoula,
   Anani Kwassi, "Group reduction, formulas solutions and asymptotic behavior of a class of
   fourth order difference equations", arXiv:2607.08155v1, https://arxiv.org/abs/2607.08155v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08155.SymmetryReduction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Order Reduction and Closed-Form Solutions

This module formalizes the invariant order reduction, general closed-form solution, and unified
trigonometric-logarithmic representation in Section 2 of Murovhi, Folly-Gbetoula, and Kwassi
(`arXiv:2607.08155v1`): the group invariant $V_n = x_{n+1} / (x_n x_{n+2})$, the second-order
linear recurrence $V_{n+2} = a_n V_n + b_n$, the six-step recurrence
$x_{n+6} = \frac{V_n V_{n+1}}{V_{n+3} V_{n+4}} x_n$, the general closed-form solution in terms of
$(a_n)$ and $(b_n)$, and Remark 2.1.

## Main declarations

- `Papers.arxiv_2607_08155.groupInvariant`: group invariant $V_n = x_{n+1}/(x_n x_{n+2})$.
- `Papers.arxiv_2607_08155.prolongedGenerator_groupInvariant_eq_zero`: invariance
  $\mathbf{X}^{[3]}(V_n) = 0$.
- `Papers.arxiv_2607_08155.groupInvariant_step` & `Papers.arxiv_2607_08155.sol_step_six`:
  order reduction $V_{n+2} = a_n V_n + b_n$ and $x_{n+6} = (V_n V_{n+1}/(V_{n+3} V_{n+4})) x_n$.
- `Papers.arxiv_2607_08155.groupInvariant_closedForm` &
  `Papers.arxiv_2607_08155.sol_general_closedForm`: closed-form general solutions.
- `Papers.arxiv_2607_08155.remarkCycleSeq` &
  `Papers.arxiv_2607_08155.sol_unified_trig_log`: unified trigonometric-logarithmic formula.

## Source correspondence

- Equations (20)–(25) (`Folly_N_21.tex:153-174`): `groupInvariant`,
  `prolongedGenerator_groupInvariant_eq_zero`, `groupInvariant_step`, `sol_step_six`,
  `groupInvariant_closedForm`, `sol_sixStep_prod`, `parityRem`, `sol_sixStep_parity`,
  `sol_general_closedForm`.
- Remark 2.1, Equations (26)–(29) (`Folly_N_21.tex:175-190`): `remarkCycleSeq`,
  `sol_unified_trig_log`, `sol_unified_trig_log_sixStep`.
-/

public section

namespace Papers.arxiv_2607_08155

open Finset Real

/-! ### Section 2.2: Group Invariant, Reduction of Order, and Closed-Form Solutions -/

/-- Group invariant $V_n = \frac{x_{n+1}}{x_n x_{n+2}}$ associated with the canonical coordinate
(Equation (20) of `Folly_N_21.tex`). -/
@[nolint defsWithUnderscore]
noncomputable def groupInvariant (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x (n + 1) / (x n * x (n + 2))

@[simp]
theorem groupInvariant_apply (x : ℕ → ℝ) (n : ℕ) :
    groupInvariant x n = x (n + 1) / (x n * x (n + 2)) := by
  simp [groupInvariant]

/-- Verification that the prolonged generator $\mathbf{X}^{[3]}$ with $Q(n, x) = \alpha_n x$
and $\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$ annihilates the invariant
$(y_0, y_1, y_2, y_3) \mapsto \frac{y_1}{y_0 y_2}$ (`Folly_N_21.tex:149`). -/
theorem prolongedGenerator_groupInvariant_eq_zero (α : ℕ → ℝ)
    (hα : ∀ n, α n - α (n + 1) + α (n + 2) = 0)
    (n : ℕ) (y : Fin 4 → ℝ) (hy0 : y 0 ≠ 0) (hy2 : y 2 ≠ 0) :
    prolongedGenerator (fun m x ↦ α m * x) (fun _ z ↦ z 1 / (z 0 * z 2)) n y = 0 := by
  have hd0 : deriv (fun t : ℝ ↦ (Function.update y 0 t) 1 /
      ((Function.update y 0 t) 0 * (Function.update y 0 t) 2)) (y 0) =
      -y 1 / (y 0 ^ 2 * y 2) := by
    have hfn : (fun t : ℝ ↦ (Function.update y 0 t) 1 /
        ((Function.update y 0 t) 0 * (Function.update y 0 t) 2)) =
        (fun t : ℝ ↦ y 1 / (t * y 2)) := by
      ext t; simp
    have hden : HasDerivAt (fun t : ℝ ↦ t * y 2) (y 2) (y 0) := by
      simpa using (hasDerivAt_id (y 0)).mul_const (y 2)
    have hdiv : HasDerivAt (fun t : ℝ ↦ y 1 / (t * y 2)) (-y 1 / (y 0 ^ 2 * y 2)) (y 0) := by
      convert (hasDerivAt_const (y 0) (y 1)).div hden (mul_ne_zero hy0 hy2) using 1
      field_simp [hy0, hy2]; ring
    rw [hfn, hdiv.deriv]
  have hd1 : deriv (fun t : ℝ ↦ (Function.update y 1 t) 1 /
      ((Function.update y 1 t) 0 * (Function.update y 1 t) 2)) (y 1) =
      1 / (y 0 * y 2) := by
    have hfn : (fun t : ℝ ↦ (Function.update y 1 t) 1 /
        ((Function.update y 1 t) 0 * (Function.update y 1 t) 2)) =
        (fun t : ℝ ↦ t / (y 0 * y 2)) := by
      ext t; simp
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / (y 0 * y 2)) (1 / (y 0 * y 2)) (y 1) := by
      simpa using (hasDerivAt_id (y 1)).div_const (y 0 * y 2)
    rw [hfn, hdiv.deriv]
  have hd2 : deriv (fun t : ℝ ↦ (Function.update y 2 t) 1 /
      ((Function.update y 2 t) 0 * (Function.update y 2 t) 2)) (y 2) =
      -y 1 / (y 0 * y 2 ^ 2) := by
    have hfn : (fun t : ℝ ↦ (Function.update y 2 t) 1 /
        ((Function.update y 2 t) 0 * (Function.update y 2 t) 2)) =
        (fun t : ℝ ↦ y 1 / (y 0 * t)) := by
      ext t; simp
    have hden : HasDerivAt (fun t : ℝ ↦ y 0 * t) (y 0) (y 2) := by
      simpa using (hasDerivAt_id (y 2)).const_mul (y 0)
    have hdiv : HasDerivAt (fun t : ℝ ↦ y 1 / (y 0 * t)) (-y 1 / (y 0 * y 2 ^ 2)) (y 2) := by
      convert (hasDerivAt_const (y 2) (y 1)).div hden (mul_ne_zero hy0 hy2) using 1
      field_simp [hy0, hy2]; ring
    rw [hfn, hdiv.deriv]
  have hd3 : deriv (fun t : ℝ ↦ (Function.update y 3 t) 1 /
      ((Function.update y 3 t) 0 * (Function.update y 3 t) 2)) (y 3) = 0 := by
    have hfn : (fun t : ℝ ↦ (Function.update y 3 t) 1 /
        ((Function.update y 3 t) 0 * (Function.update y 3 t) 2)) =
        (fun _ : ℝ ↦ y 1 / (y 0 * y 2)) := by
      ext t; simp
    rw [hfn, deriv_const]
  simp only [prolongedGenerator_apply, Fin.sum_univ_four, forwardShift_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  rw [hd0, hd1, hd2, hd3]
  have hrec := hα n
  have hcomb : α (n + 2) = α (n + 1) - α n := by linarith
  rw [hcomb]
  field_simp [hy0, hy2]; ring

/-- Every term $x_n$ of a well-defined solution with nonzero initial conditions $x_0, x_1, x_2, x_3$
remains nonzero for all $n \in \mathbb{N}$. -/
theorem sol_ne_zero {a b x : ℕ → ℝ} (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    x n ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n <;> assumption
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨hden, heq⟩ := (isEqSolution_iff a b x).mp hsol m
      rw [heq]
      exact div_ne_zero (mul_ne_zero (ih m (by omega)) (ih (m + 3) (by omega))) hden

/-- Order reduction to the second-order linear inhomogeneous recurrence
$V_{n+2} = a_n V_n + b_n$ (Equation (21), first identity, `Folly_N_21.tex:158`). -/
theorem groupInvariant_step {a b x : ℕ → ℝ} (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    groupInvariant x (n + 2) = a n * groupInvariant x n + b n := by
  have hne : ∀ m, x m ≠ 0 := sol_ne_zero hsol hx0 hx1 hx2 hx3
  obtain ⟨hden, hx4⟩ := (isEqSolution_iff a b x).mp hsol n
  simp only [groupInvariant]
  rw [hx4]
  have hxn : x n ≠ 0 := hne n
  have hxn2 : x (n + 2) ≠ 0 := hne (n + 2)
  have hxn3 : x (n + 3) ≠ 0 := hne (n + 3)
  field_simp [hxn, hxn2, hxn3, hden]

/-- Six-step recurrence $x_{n+6} = \frac{V_n V_{n+1}}{V_{n+3} V_{n+4}} x_n$
(Equation (21), second identity, `Folly_N_21.tex:158`). -/
theorem sol_step_six {a b x : ℕ → ℝ} (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    x (n + 6) =
      ((groupInvariant x n * groupInvariant x (n + 1)) /
        (groupInvariant x (n + 3) * groupInvariant x (n + 4))) * x n := by
  have hne : ∀ m, x m ≠ 0 := sol_ne_zero hsol hx0 hx1 hx2 hx3
  simp only [groupInvariant]
  have h0 : x n ≠ 0 := hne n
  have h1 : x (n + 1) ≠ 0 := hne (n + 1)
  have h2 : x (n + 2) ≠ 0 := hne (n + 2)
  have h3 : x (n + 3) ≠ 0 := hne (n + 3)
  have h4 : x (n + 4) ≠ 0 := hne (n + 4)
  have h5 : x (n + 5) ≠ 0 := hne (n + 5)
  have h6 : x (n + 6) ≠ 0 := hne (n + 6)
  field_simp [h0, h1, h2, h3, h4, h5, h6]

/-- Closed-form iteration of $V_{n+2} = a_n V_n + b_n$ along even and odd subsequences
(Equation (22) of `Folly_N_21.tex`). -/
theorem groupInvariant_closedForm {a b x : ℕ → ℝ} (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n j : ℕ) :
    groupInvariant x (2 * n + j) =
      groupInvariant x j * (∏ k₁ ∈ range n, a (2 * k₁ + j)) +
        ∑ l ∈ range n, (b (2 * l + j) * ∏ k₂ ∈ Ico (l + 1) n, a (2 * k₂ + j)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hidx : 2 * (m + 1) + j = (2 * m + j) + 2 := by omega
    rw [hidx, groupInvariant_step hsol hx0 hx1 hx2 hx3 (2 * m + j), ih]
    rw [prod_range_succ, sum_range_succ]
    have hsum : a (2 * m + j) *
        ∑ l ∈ range m, (b (2 * l + j) * ∏ k₂ ∈ Ico (l + 1) m, a (2 * k₂ + j)) =
        ∑ l ∈ range m, (b (2 * l + j) * ∏ k₂ ∈ Ico (l + 1) (m + 1), a (2 * k₂ + j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl ↦ ?_
      rw [mem_range] at hl
      have hico : ∏ k₂ ∈ Ico (l + 1) (m + 1), a (2 * k₂ + j) =
          (∏ k₂ ∈ Ico (l + 1) m, a (2 * k₂ + j)) * a (2 * m + j) :=
        prod_Ico_succ_top (by omega) (fun k₂ ↦ a (2 * k₂ + j))
      rw [hico]; ring
    simp only [Ico_self, prod_empty, mul_one]
    linear_combination hsum

/-- Product formula for $x_{6n+i}$ in terms of the group invariants $V_m$
(Equation (23) of `Folly_N_21.tex`). -/
theorem sol_sixStep_prod {a b x : ℕ → ℝ} (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n i : ℕ) :
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((groupInvariant x (6 * k₁ + i) * groupInvariant x (6 * k₁ + i + 1)) /
       (groupInvariant x (6 * k₁ + i + 3) * groupInvariant x (6 * k₁ + i + 4))) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hidx : 6 * (m + 1) + i = (6 * m + i) + 6 := by omega
    rw [hidx, sol_step_six hsol hx0 hx1 hx2 hx3 (6 * m + i), ih, prod_range_succ]
    ring

/-- Parity remainder $\tau(n) = n \bmod 2$ in the decomposition $n = 2\lfloor n/2 \rfloor + \tau(n)$
(`Folly_N_21.tex:165`). -/
@[nolint defsWithUnderscore]
def parityRem (n : ℕ) : ℕ := n % 2

@[simp]
theorem parityRem_apply (n : ℕ) : parityRem n = n % 2 := by
  simp [parityRem]

theorem parityRem_spec (n : ℕ) : 2 * (n / 2) + parityRem n = n :=
  Nat.div_add_mod n 2

/-- Parity-split product formula for $x_{6n+i}$ (Equation (24) of `Folly_N_21.tex`). -/
theorem sol_sixStep_parity {a b x : ℕ → ℝ} (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n i : ℕ) :
    let V := groupInvariant x
    let p := i / 2
    let q := (i + 1) / 2
    let r0 := parityRem i
    let r1 := parityRem (i + 1)
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((V (2 * (3 * k₁ + p) + r0) * V (2 * (3 * k₁ + q) + r1)) /
       (V (2 * (3 * k₁ + 1 + q) + r1) * V (2 * (3 * k₁ + 2 + p) + r0))) := by
  intro V p q r0 r1
  rw [sol_sixStep_prod hsol hx0 hx1 hx2 hx3 n i]
  congr 1
  refine prod_congr rfl fun k₁ _ ↦ ?_
  have hrem0 : 2 * (i / 2) + parityRem i = i := parityRem_spec i
  have hrem1 : 2 * ((i + 1) / 2) + parityRem (i + 1) = i + 1 := parityRem_spec (i + 1)
  have hi0 : 2 * (3 * k₁ + p) + r0 = 6 * k₁ + i := by dsimp [p, r0]; omega
  have hi1 : 2 * (3 * k₁ + q) + r1 = 6 * k₁ + i + 1 := by dsimp [q, r1]; omega
  have hi3 : 2 * (3 * k₁ + 1 + q) + r1 = 6 * k₁ + i + 3 := by dsimp [q, r1]; omega
  have hi4 : 2 * (3 * k₁ + 2 + p) + r0 = 6 * k₁ + i + 4 := by dsimp [p, r0]; omega
  simp only [V, hi0, hi1, hi3, hi4]

/-- General closed-form solution of $x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}}$
in terms of arbitrary coefficient sequences $(a_n)$ and $(b_n)$ (Equation (25) of
`Folly_N_21.tex`). -/
theorem sol_general_closedForm (a b x : ℕ → ℝ)
    (hsol : IsEqSolution a b x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    let V := groupInvariant x
    let p := i / 2
    let q := (i + 1) / 2
    let r0 := parityRem i
    let r1 := parityRem (i + 1)
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((V r0 * (∏ k₀ ∈ range (3 * k₁ + p), a (2 * k₀ + r0)) +
          ∑ l ∈ range (3 * k₁ + p),
            (b (2 * l + r0) * ∏ k₂ ∈ Ico (l + 1) (3 * k₁ + p), a (2 * k₂ + r0))) /
       (V r1 * (∏ k₀ ∈ range (3 * k₁ + q + 1), a (2 * k₀ + r1)) +
          ∑ l ∈ range (3 * k₁ + q + 1),
            (b (2 * l + r1) * ∏ k₂ ∈ Ico (l + 1) (3 * k₁ + q + 1), a (2 * k₂ + r1)))) *
      ((V r1 * (∏ k₀ ∈ range (3 * k₁ + q), a (2 * k₀ + r1)) +
          ∑ l ∈ range (3 * k₁ + q),
            (b (2 * l + r1) * ∏ k₂ ∈ Ico (l + 1) (3 * k₁ + q), a (2 * k₂ + r1))) /
       (V r0 * (∏ k₀ ∈ range (3 * k₁ + p + 2), a (2 * k₀ + r0)) +
          ∑ l ∈ range (3 * k₁ + p + 2),
            (b (2 * l + r0) * ∏ k₂ ∈ Ico (l + 1) (3 * k₁ + p + 2), a (2 * k₂ + r0)))) := by
  intro V p q r0 r1
  rw [sol_sixStep_parity hsol hx0 hx1 hx2 hx3 n i]
  congr 1
  refine prod_congr rfl fun k₁ _ ↦ ?_
  have h1 : 3 * k₁ + 1 + q = 3 * k₁ + q + 1 := by omega
  have h2 : 3 * k₁ + 2 + p = 3 * k₁ + p + 2 := by omega
  dsimp [V]
  rw [h1, h2]
  rw [groupInvariant_closedForm hsol hx0 hx1 hx2 hx3 (3 * k₁ + p) r0,
    groupInvariant_closedForm hsol hx0 hx1 hx2 hx3 (3 * k₁ + q) r1,
    groupInvariant_closedForm hsol hx0 hx1 hx2 hx3 (3 * k₁ + q + 1) r1,
    groupInvariant_closedForm hsol hx0 hx1 hx2 hx3 (3 * k₁ + p + 2) r0]
  field_simp

/-! ### Remark 2.1: Unified Trigonometric-Logarithmic Representation -/

/-- Six-periodic initial-value multiplier sequence $(H_n)_{n \ge 0}$ defined by
$H_0 = x_0, H_1 = x_1, H_2 = x_1/x_0, H_3 = 1/x_0, H_4 = 1/x_1, H_5 = x_0/x_1$ and
$H_{6n+j} = H_j$ (Equation (28) of `Folly_N_21.tex`). -/
@[nolint defsWithUnderscore]
noncomputable def remarkCycleSeq (x₀ x₁ : ℝ) (n : ℕ) : ℝ :=
  match n % 6 with
  | 0 => x₀
  | 1 => x₁
  | 2 => x₁ / x₀
  | 3 => 1 / x₀
  | 4 => 1 / x₁
  | _ => x₀ / x₁

theorem remarkCycleSeq_apply (x₀ x₁ : ℝ) (n : ℕ) :
    remarkCycleSeq x₀ x₁ n =
      match n % 6 with
      | 0 => x₀
      | 1 => x₁
      | 2 => x₁ / x₀
      | 3 => 1 / x₀
      | 4 => 1 / x₁
      | _ => x₀ / x₁ := by
  rfl

theorem remarkCycleSeq_periodic (x₀ x₁ : ℝ) (n j : ℕ) :
    remarkCycleSeq x₀ x₁ (6 * n + j) = remarkCycleSeq x₀ x₁ j := by
  simp only [remarkCycleSeq, Nat.mul_add_mod_self_left]

private lemma remarkCycleSeq_step {x₀ x₁ : ℝ} (hx0 : x₀ ≠ 0) (hx1 : x₁ ≠ 0) (m : ℕ) :
    remarkCycleSeq x₀ x₁ (m + 1) / remarkCycleSeq x₀ x₁ m = remarkCycleSeq x₀ x₁ (m + 2) := by
  have hr : m % 6 < 6 := Nat.mod_lt m (by decide)
  have hr1 : (m + 1) % 6 = (m % 6 + 1) % 6 := by omega
  have hr2 : (m + 2) % 6 = (m % 6 + 2) % 6 := by omega
  simp only [remarkCycleSeq, hr1, hr2]
  interval_cases h : m % 6 <;> simp [div_eq_mul_inv] <;> field_simp [hx0, hx1]

private lemma sin_three_term_vanish (d : ℤ) :
    Real.sin ((d : ℝ) * Real.pi / 3) - Real.sin (((d + 1 : ℤ) : ℝ) * Real.pi / 3) +
      Real.sin (((d + 2 : ℤ) : ℝ) * Real.pi / 3) = 0 := by
  have h1 : ((d + 1 : ℤ) : ℝ) * Real.pi / 3 = (d : ℝ) * Real.pi / 3 + Real.pi / 3 := by
    push_cast; ring
  have h2 : ((d + 2 : ℤ) : ℝ) * Real.pi / 3 = (d : ℝ) * Real.pi / 3 + 2 * (Real.pi / 3) := by
    push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_add]
  have hc2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [two_mul, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [two_mul, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [hc2, hs2, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

/-- Unified trigonometric-logarithmic formula for positive-invariant solutions
(Remark 2.1, Equation (29) of `Folly_N_21.tex`). -/
theorem sol_unified_trig_log (x : ℕ → ℝ) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (hVpos : ∀ k : ℕ, 0 < groupInvariant x k) (n : ℕ) :
    x n = remarkCycleSeq (x 0) (x 1) n *
      Real.exp (-(2 / Real.sqrt 3) *
        ∑ k ∈ range n, Real.sin (((n - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
          Real.log (groupInvariant x k)) := by
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  induction n using Nat.twoStepInduction with
  | zero => simp [remarkCycleSeq]
  | one =>
    simp [remarkCycleSeq, mul_one]
  | more m ih0 ih1 =>
    have hVm := hVpos m
    have hV_def : groupInvariant x m = x (m + 1) / (x m * x (m + 2)) := rfl
    have hx_step : x (m + 2) = (x (m + 1) / x m) / groupInvariant x m := by
      have hxm : x m ≠ 0 := by
        intro h0
        simp [groupInvariant, h0] at hVm
      have hxm1 : x (m + 1) ≠ 0 := by
        intro h0
        simp [groupInvariant, h0] at hVm
      have hxm2 : x (m + 2) ≠ 0 := by
        intro h0
        simp [groupInvariant, h0] at hVm
      rw [hV_def]
      field_simp [hxm, hxm1, hxm2]
    rw [hx_step, ih1, ih0]
    let E : ℕ → ℝ := fun r ↦ -(2 / Real.sqrt 3) *
      ∑ k ∈ range r, Real.sin (((r - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
        Real.log (groupInvariant x k)
    have hE_rec : E (m + 1) - E m - Real.log (groupInvariant x m) = E (m + 2) := by
      dsimp only [E]
      have hs_m1 : ∑ k ∈ range (m + 1),
          Real.sin ((((m + 1 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
            Real.log (groupInvariant x k) =
          ∑ k ∈ range m,
            Real.sin ((((m + 1 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
              Real.log (groupInvariant x k) := by
        rw [sum_range_succ]
        simp
      have hs_m2 : ∑ k ∈ range (m + 2),
          Real.sin ((((m + 2 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
            Real.log (groupInvariant x k) =
          (∑ k ∈ range m,
            Real.sin ((((m + 2 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
              Real.log (groupInvariant x k)) +
          (Real.sqrt 3 / 2) * Real.log (groupInvariant x m) := by
        rw [sum_range_succ, sum_range_succ]
        have hlast : (((m + 2 : ℕ) - ((m + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * Real.pi / 3 = 0 := by
          push_cast; ring
        have hpen : (((m + 2 : ℕ) - m - 1 : ℤ) : ℝ) * Real.pi / 3 = Real.pi / 3 := by
          push_cast; ring
        rw [hlast, hpen, Real.sin_zero, Real.sin_pi_div_three]
        ring
      rw [hs_m1, hs_m2]
      have hcomb :
          (∑ k ∈ range m, Real.sin ((((m + 2 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
              Real.log (groupInvariant x k)) -
          (∑ k ∈ range m, Real.sin ((((m + 1 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
              Real.log (groupInvariant x k)) +
          (∑ k ∈ range m, Real.sin (((m - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
              Real.log (groupInvariant x k)) = 0 := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        refine sum_eq_zero fun k _ ↦ ?_
        have hd1 : (((m + 1 : ℕ) - k - 1 : ℤ)) = ((m - k - 1 : ℤ)) + 1 := by omega
        have hd2 : (((m + 2 : ℕ) - k - 1 : ℤ)) = ((m - k - 1 : ℤ)) + 2 := by omega
        rw [hd1, hd2]
        have hvan := sin_three_term_vanish (m - k - 1 : ℤ)
        linear_combination hvan * Real.log (groupInvariant x k)
      have hfactor : -(2 / Real.sqrt 3) * ((Real.sqrt 3 / 2) * Real.log (groupInvariant x m)) =
          -Real.log (groupInvariant x m) := by
        field_simp [hsq3]
      calc
        -(2 / Real.sqrt 3) *
              (∑ k ∈ range m,
                Real.sin ((((m + 1 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
                  Real.log (groupInvariant x k)) -
            -(2 / Real.sqrt 3) *
              (∑ k ∈ range m,
                Real.sin (((m - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
                  Real.log (groupInvariant x k)) -
          Real.log (groupInvariant x m)
          = -(2 / Real.sqrt 3) *
              (∑ k ∈ range m,
                Real.sin ((((m + 2 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
                  Real.log (groupInvariant x k)) +
            -(2 / Real.sqrt 3) * ((Real.sqrt 3 / 2) * Real.log (groupInvariant x m)) := by
              rw [hfactor]
              linear_combination (2 / Real.sqrt 3) * hcomb
        _ = -(2 / Real.sqrt 3) *
              ((∑ k ∈ range m,
                Real.sin ((((m + 2 : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
                  Real.log (groupInvariant x k)) +
              (Real.sqrt 3 / 2) * Real.log (groupInvariant x m)) := by
              ring
    have hH0 : remarkCycleSeq (x 0) (x 1) m ≠ 0 := by
      have hr : m % 6 < 6 := Nat.mod_lt m (by decide)
      simp only [remarkCycleSeq]
      interval_cases m % 6 <;> simp [hx0, hx1]
    have hH_step := remarkCycleSeq_step hx0 hx1 m
    have hlog : Real.exp (Real.log (groupInvariant x m)) = groupInvariant x m :=
      Real.exp_log hVm
    calc
      (remarkCycleSeq (x 0) (x 1) (m + 1) * Real.exp (E (m + 1))) /
          (remarkCycleSeq (x 0) (x 1) m * Real.exp (E m)) / groupInvariant x m
        = (remarkCycleSeq (x 0) (x 1) (m + 1) / remarkCycleSeq (x 0) (x 1) m) *
            (Real.exp (E (m + 1)) /
              (Real.exp (E m) * Real.exp (Real.log (groupInvariant x m)))) := by
          rw [hlog]; ring
      _ = remarkCycleSeq (x 0) (x 1) (m + 2) *
            Real.exp (E (m + 1) - E m - Real.log (groupInvariant x m)) := by
          rw [hH_step, ← Real.exp_add, ← Real.exp_sub, sub_sub]
      _ = remarkCycleSeq (x 0) (x 1) (m + 2) * Real.exp (E (m + 2)) := by
          rw [hE_rec]

/-- Six-step form of Remark 2.1 (Equations (26)–(27) of `Folly_N_21.tex`). -/
theorem sol_unified_trig_log_sixStep (x : ℕ → ℝ) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (hVpos : ∀ k : ℕ, 0 < groupInvariant x k) (n j : ℕ) :
    x (6 * n + j) = remarkCycleSeq (x 0) (x 1) j *
      Real.exp (-(2 / Real.sqrt 3) *
        ∑ k ∈ range (6 * n + j), Real.sin ((((6 * n + j : ℕ) - k - 1 : ℤ) : ℝ) * Real.pi / 3) *
          Real.log (groupInvariant x k)) := by
  rw [sol_unified_trig_log x hx0 hx1 hVpos (6 * n + j), remarkCycleSeq_periodic]

end Papers.arxiv_2607_08155
