module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.HyperbolicityAndZeros

import TauCeti
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Iterated Polynomial Sequences, Closed Formulae, Interlacing, and Log-Derivative Decomposition

This module formalizes Part II, Sections 7–8 and the logarithmic derivative decomposition of
Section 9 (`\label{prop:closed-form-iterates}`, Proposition 8.1, Proposition 8.2, and
`\label{lem:log-derivative-decomposition}`) from Luc Ramsès Talla Waffo's preprint
*Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
(`arXiv:2604.13117v1`).

## Main declarations

* **Normalization constants & iterated polynomial sequences (`article4.tex`, lines 1198–1239)**:
  - `aNorm`, `aNorm_def`, `aNorm_ne_zero`, `bNorm`, `bNorm_def`, `bNorm_ne_zero`.
  - `xiTilde`, `xiTilde_one`, `xiTilde_succ`, `natDegree_xiTilde`, `xiTilde_ne_zero`,
    `allRootsInIoo_xiTilde`.
  - `lambdaTilde`, `lambdaTilde_one`, `lambdaTilde_succ`, `natDegree_lambdaTilde`,
    `lambdaTilde_ne_zero`, `allRootsInIoo_lambdaTilde`.
  - `iterXi`, `iterXi_one`, `iterXi_succ`, `natDegree_iterXi`, `iterXi_ne_zero`,
    `allRootsInIoo_iterXi`, `iterLambda`, `iterLambda_one`, `iterLambda_succ`,
    `natDegree_iterLambda`, `iterLambda_ne_zero`, `allRootsInIoo_iterLambda`.
* **Section 7**:
  - `xiTilde_two`, `lambdaTilde_two`, `closed_form_iterXi`, `closed_form_iterLambda`.
* **Section 8, Propositions 8.1 & 8.2 (`article4.tex`, lines 1437–1592)**:
  - `StrictlyInterlacesBetween`, `strictlyInterlacesBetween_def`,
    `strictlyInterlaces_iterXi_one_two_iff`, `strictlyInterlaces_iterLambda_one_two_iff`.
  - `StrictlyInterlacesSeq`, `strictlyInterlacesSeq_def`, `strictlyInterlaces_iterXi_succ`,
    `strictlyInterlaces_iterLambda_succ`.
* **Section 9**:
  - `alphaXi`, `alphaXi_def`, `betaXi`, `betaXi_def`, `alphaLambda`, `alphaLambda_def`,
    `betaLambda`, `betaLambda_def`, `ratioXi`, `ratioXi_def`, `ratioLambda`, `ratioLambda_def`,
    `eval_iterXi_eq_mul_ratio`, `eval_iterLambda_eq_mul_ratio`, `logDeriv_iterXi_eq`,
    `logDeriv_iterLambda_eq`.

## Source correspondence

* Part II preamble (`article4.tex`, lines 1198–1239): `aNorm`, `bNorm`, `xiTilde`, `lambdaTilde`,
  `iterXi`, `iterLambda`, and degree/nonvanishing/zero-interval lemmas.
* Section 7 (`article4.tex`, lines 1243–1433): `xiTilde_two`, `lambdaTilde_two`,
  `closed_form_iterXi`, `closed_form_iterLambda`.
* Section 8, Proposition 8.1 (`article4.tex`, lines 1437–1535): `StrictlyInterlacesBetween`,
  `strictlyInterlaces_iterXi_one_two_iff`, `strictlyInterlaces_iterLambda_one_two_iff`.
* Section 8, Proposition 8.2 (`article4.tex`, lines 1537–1592): `StrictlyInterlacesSeq`,
  `strictlyInterlaces_iterXi_succ`, `strictlyInterlaces_iterLambda_succ`.
* Section 9, Lemma `\label{lem:log-derivative-decomposition}` (`article4.tex`, lines 1596–1736):
  `eval_iterXi_eq_mul_ratio`, `eval_iterLambda_eq_mul_ratio`, `logDeriv_iterXi_eq`,
  `logDeriv_iterLambda_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Polynomial Set
open scoped Topology

namespace Papers.arxiv_2604_13117

/-! ### Normalization sequences and iterated polynomial families -/

section Sequences

/-- Normalization constant $a_n = -\frac{1}{8n(2n+1)}$ for $n \ge 1$. -/
noncomputable def aNorm (n : ℕ) : ℝ := -(1 / (8 * (n : ℝ) * (2 * (n : ℝ) + 1)))

theorem aNorm_def (n : ℕ) : aNorm n = -(1 / (8 * (n : ℝ) * (2 * (n : ℝ) + 1))) := rfl

theorem aNorm_ne_zero {n : ℕ} (hn : 1 ≤ n) : aNorm n ≠ 0 := by
  rw [aNorm_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn0) h2n1))

theorem aNorm_one : aNorm 1 = -(1 / 24) := by rw [aNorm_def]; norm_num

/-- Normalization constant $b_n = -\frac{2^{2n+1}-1}{(2^{2n+3}-1)(2n+1)(2n+2)}$ for $n \ge 1$. -/
noncomputable def bNorm (n : ℕ) : ℝ :=
  -((2 ^ (2 * n + 1) - 1 : ℝ) /
    ((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)))

theorem bNorm_def (n : ℕ) :
    bNorm n = -((2 ^ (2 * n + 1) - 1 : ℝ) /
      ((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) := rfl

private lemma two_pow_sub_one_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℝ) < 2 ^ k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

theorem bNorm_ne_zero (n : ℕ) : bNorm n ≠ 0 := by
  rw [bNorm_def]
  have h1 := (two_pow_sub_one_pos (2 * n + 1) (by omega)).ne'
  have h2 := (two_pow_sub_one_pos (2 * n + 3) (by omega)).ne'
  have h3 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  exact neg_ne_zero.mpr (div_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3.ne') h4.ne'))

theorem bNorm_one : bNorm 1 = -(7 / 372) := by rw [bNorm_def]; norm_num

/-- Normalized auxiliary polynomial family $(\widetilde{\Xi}_n)_{n \ge 1}$. -/
noncomputable def xiTilde : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C (1 / 4)
  | n + 2 => C (aNorm (n + 1)) * dXi ℝ (xiTilde (n + 1))

@[simp, grind =] theorem xiTilde_one : xiTilde 1 = C (1 / 4) := rfl

@[simp, grind =]
theorem xiTilde_succ {n : ℕ} (hn : 1 ≤ n) :
    xiTilde (n + 1) = C (aNorm n) * dXi ℝ (xiTilde n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl

/-- Normalized auxiliary polynomial family $(\widetilde{\Lambda}_n)_{n \ge 1}$. -/
noncomputable def lambdaTilde : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C (1 / 7)
  | n + 2 => C (bNorm (n + 1)) * dLambda ℝ (lambdaTilde (n + 1))

@[simp, grind =] theorem lambdaTilde_one : lambdaTilde 1 = C (1 / 7) := rfl

@[simp, grind =]
theorem lambdaTilde_succ {n : ℕ} (hn : 1 ≤ n) :
    lambdaTilde (n + 1) = C (bNorm n) * dLambda ℝ (lambdaTilde n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl

/-- General $\mathcal{D}_{\Xi}$-iterated polynomial sequence $(P_n^\Xi)_{n \ge 1}$. -/
noncomputable def iterXi (A : ℕ → ℝ) (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C c * X - C d
  | n + 2 => C (A (n + 1)) * dXi ℝ (iterXi A c d (n + 1))

@[simp, grind =] theorem iterXi_one (A : ℕ → ℝ) (c d : ℝ) : iterXi A c d 1 = C c * X - C d := rfl

@[simp, grind =]
theorem iterXi_succ (A : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iterXi A c d (n + 1) = C (A n) * dXi ℝ (iterXi A c d n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl

/-- General $\mathcal{D}_{\Lambda}$-iterated polynomial sequence $(P_n^\Lambda)_{n \ge 1}$. -/
noncomputable def iterLambda (B : ℕ → ℝ) (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C c * X - C d
  | n + 2 => C (B (n + 1)) * dLambda ℝ (iterLambda B c d (n + 1))

@[simp, grind =]
theorem iterLambda_one (B : ℕ → ℝ) (c d : ℝ) : iterLambda B c d 1 = C c * X - C d := rfl

@[simp, grind =]
theorem iterLambda_succ (B : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iterLambda B c d (n + 1) = C (B n) * dLambda ℝ (iterLambda B c d n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl

private lemma iterOp_ne_zero_and_deg (D : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hD_ne : ∀ p : ℝ[X], p ≠ 0 → D p ≠ 0)
    (hD_deg : ∀ p : ℝ[X], p ≠ 0 → (D p).natDegree = p.natDegree + 1)
    (P : ℕ → ℝ[X]) (A : ℕ → ℝ) (d₀ : ℕ) (hP1 : P 1 ≠ 0) (hP1_deg : (P 1).natDegree = d₀)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) (hPs : ∀ k, 1 ≤ k → P (k + 1) = C (A k) * D (P k))
    {n : ℕ} (hn : 1 ≤ n) : P n ≠ 0 ∧ (P n).natDegree = d₀ + (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k with
  | zero => exact ⟨hP1, by simpa using hP1_deg⟩
  | succ k ih =>
    rw [hPs (k + 1) (Nat.succ_pos k), Nat.add_sub_cancel]
    refine ⟨mul_ne_zero (C_ne_zero.mpr (hA (k + 1) (Nat.succ_pos k))) (hD_ne _ ih.1), ?_⟩
    rw [natDegree_C_mul (hA (k + 1) (Nat.succ_pos k)), hD_deg _ ih.1, ih.2, Nat.add_sub_cancel]
    omega

private lemma xiTilde_spec {n : ℕ} (hn : 1 ≤ n) :
    xiTilde n ≠ 0 ∧ (xiTilde n).natDegree = n - 1 := by
  simpa using iterOp_ne_zero_and_deg (dXi ℝ) (fun _ ↦ dXi_ne_zero) (fun _ ↦ natDegree_dXi)
    xiTilde aNorm 0 (by rw [xiTilde_one]; exact C_ne_zero.mpr (by norm_num)) (by simp)
    (fun _ ↦ aNorm_ne_zero) (fun _ ↦ xiTilde_succ) hn

theorem xiTilde_ne_zero {n : ℕ} (hn : 1 ≤ n) : xiTilde n ≠ 0 := (xiTilde_spec hn).1

theorem natDegree_xiTilde {n : ℕ} (hn : 1 ≤ n) :
    (xiTilde n).natDegree = n - 1 := (xiTilde_spec hn).2

private lemma lambdaTilde_spec {n : ℕ} (hn : 1 ≤ n) :
    lambdaTilde n ≠ 0 ∧ (lambdaTilde n).natDegree = n - 1 := by
  simpa using iterOp_ne_zero_and_deg (dLambda ℝ) (fun _ ↦ dLambda_ne_zero)
    (fun _ ↦ natDegree_dLambda) lambdaTilde bNorm 0
    (by rw [lambdaTilde_one]; exact C_ne_zero.mpr (by norm_num)) (by simp)
    (fun k _ ↦ bNorm_ne_zero k) (fun _ ↦ lambdaTilde_succ) hn

theorem lambdaTilde_ne_zero {n : ℕ} (hn : 1 ≤ n) : lambdaTilde n ≠ 0 := (lambdaTilde_spec hn).1

theorem natDegree_lambdaTilde {n : ℕ} (hn : 1 ≤ n) :
    (lambdaTilde n).natDegree = n - 1 := (lambdaTilde_spec hn).2

private lemma iterLinear_spec (D : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hD_ne : ∀ p : ℝ[X], p ≠ 0 → D p ≠ 0)
    (hD_deg : ∀ p : ℝ[X], p ≠ 0 → (D p).natDegree = p.natDegree + 1)
    (P : ℕ → ℝ[X]) (A : ℕ → ℝ) (c d : ℝ) (hc : c ≠ 0) (hA : ∀ k, 1 ≤ k → A k ≠ 0)
    (hP1 : P 1 = C c * X - C d) (hPs : ∀ k, 1 ≤ k → P (k + 1) = C (A k) * D (P k))
    {n : ℕ} (hn : 1 ≤ n) : P n ≠ 0 ∧ (P n).natDegree = n := by
  have h1 : C c * X - C d ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0; simp [hc] at hc1
  have hd1 : (C c * X - C d).natDegree = 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le c X).trans (by simp)) (by simp))) (by simp [hc])
  have h := iterOp_ne_zero_and_deg D hD_ne hD_deg P A 1 (hP1 ▸ h1) (hP1 ▸ hd1) hA hPs hn
  exact ⟨h.1, by omega⟩

theorem iterXi_ne_zero {A : ℕ → ℝ} {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) {n : ℕ} (hn : 1 ≤ n) : iterXi A c d n ≠ 0 :=
  (iterLinear_spec (dXi ℝ) (fun _ ↦ dXi_ne_zero) (fun _ ↦ natDegree_dXi) (iterXi A c d) A c d
    hc hA (iterXi_one A c d) (fun _ ↦ iterXi_succ A c d) hn).1

theorem natDegree_iterXi {A : ℕ → ℝ} {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) {n : ℕ} (hn : 1 ≤ n) : (iterXi A c d n).natDegree = n :=
  (iterLinear_spec (dXi ℝ) (fun _ ↦ dXi_ne_zero) (fun _ ↦ natDegree_dXi) (iterXi A c d) A c d
    hc hA (iterXi_one A c d) (fun _ ↦ iterXi_succ A c d) hn).2

theorem iterLambda_ne_zero {B : ℕ → ℝ} {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) {n : ℕ} (hn : 1 ≤ n) : iterLambda B c d n ≠ 0 :=
  (iterLinear_spec (dLambda ℝ) (fun _ ↦ dLambda_ne_zero) (fun _ ↦ natDegree_dLambda)
    (iterLambda B c d) B c d hc hB (iterLambda_one B c d) (fun _ ↦ iterLambda_succ B c d) hn).1

theorem natDegree_iterLambda {B : ℕ → ℝ} {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) {n : ℕ} (hn : 1 ≤ n) : (iterLambda B c d n).natDegree = n :=
  (iterLinear_spec (dLambda ℝ) (fun _ ↦ dLambda_ne_zero) (fun _ ↦ natDegree_dLambda)
    (iterLambda B c d) B c d hc hB (iterLambda_one B c d) (fun _ ↦ iterLambda_succ B c d) hn).2

private lemma allRootsInIoo_X_sub_C_local {r a b : ℝ} (hr : r ∈ Set.Ioo a b) :
    AllRootsInIoo (X - C r) a b :=
  ⟨Splits.X_sub_C r, X_sub_C_ne_zero r, fun x hx ↦ by
    rw [roots_X_sub_C, Multiset.mem_singleton] at hx; exact hx ▸ hr⟩

private lemma allRootsInIoo_C_mul {α : ℝ} (hα : α ≠ 0) {f : ℝ[X]} {a b : ℝ}
    (hf : AllRootsInIoo f a b) : AllRootsInIoo (C α * f) a b :=
  ⟨Splits.mul (Splits.C α) hf.splits, mul_ne_zero (C_ne_zero.mpr hα) hf.ne_zero, fun r hr ↦ by
    rw [roots_C_mul f hα] at hr; exact hf.mem_Ioo hr⟩

theorem allRootsInIoo_xiTilde {n : ℕ} (hn : 1 ≤ n) : AllRootsInIoo (xiTilde n) 0 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k with
  | zero =>
    rw [xiTilde_one]
    exact ⟨Splits.C _, C_ne_zero.mpr (by norm_num), fun r hr ↦ by simp at hr⟩
  | succ k ih =>
    rw [xiTilde_succ (Nat.succ_pos k)]
    exact allRootsInIoo_C_mul (aNorm_ne_zero (Nat.succ_pos k)) (allRootsInIoo_dXi le_rfl ih)

theorem allRootsInIoo_lambdaTilde {n : ℕ} (hn : 1 ≤ n) : AllRootsInIoo (lambdaTilde n) 0 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k with
  | zero =>
    rw [lambdaTilde_one]
    exact ⟨Splits.C _, C_ne_zero.mpr (by norm_num), fun r hr ↦ by simp at hr⟩
  | succ k ih =>
    rw [lambdaTilde_succ (Nat.succ_pos k)]
    exact allRootsInIoo_C_mul (bNorm_ne_zero (k + 1)) (allRootsInIoo_dLambda le_rfl ih)

theorem allRootsInIoo_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) (hdc : d / c ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    AllRootsInIoo (iterXi A c d n) 0 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k with
  | zero =>
    rw [iterXi_one, show C c * X - C d = C c * (X - C (d / c)) by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hc]]
    exact allRootsInIoo_C_mul hc (allRootsInIoo_X_sub_C_local hdc)
  | succ k ih =>
    rw [iterXi_succ A c d (Nat.succ_pos k)]
    exact allRootsInIoo_C_mul (hA (k + 1) (Nat.succ_pos k)) (allRootsInIoo_dXi le_rfl ih)

theorem allRootsInIoo_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) (hdc : d / c ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    AllRootsInIoo (iterLambda B c d n) 0 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k with
  | zero =>
    rw [iterLambda_one, show C c * X - C d = C c * (X - C (d / c)) by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hc]]
    exact allRootsInIoo_C_mul hc (allRootsInIoo_X_sub_C_local hdc)
  | succ k ih =>
    rw [iterLambda_succ B c d (Nat.succ_pos k)]
    exact allRootsInIoo_C_mul (hB (k + 1) (Nat.succ_pos k)) (allRootsInIoo_dLambda le_rfl ih)

end Sequences

/-! ### Section 7: Closed formulae for the iterated polynomials -/

section ClosedFormulae

private lemma linearMap_C_mul (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (r : ℝ) (p : ℝ[X]) :
    D (C r * p) = C r * D p := by rw [← smul_eq_C_mul, D.map_smul, smul_eq_C_mul]

theorem xiTilde_two : xiTilde 2 = C (-(1 / 16 : ℝ)) * (X - C (5 / 6)) := by
  rw [xiTilde_succ (by omega), xiTilde_one, aNorm_one, ← mul_one (C (1 / 4 : ℝ)),
    linearMap_C_mul, dXi_one]
  ext k; rcases k with _ | _ | m <;> simp [coeff_X] <;> norm_num

theorem lambdaTilde_two : lambdaTilde 2 = C (-(1 / 31 : ℝ)) * (X - C (2 / 3)) := by
  rw [lambdaTilde_succ (by omega), lambdaTilde_one, bNorm_one, ← mul_one (C (1 / 7 : ℝ)),
    linearMap_C_mul, dLambda_one]
  ext k; rcases k with _ | _ | m <;> simp [coeff_X] <;> norm_num

private lemma iterOp_eq_prod (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (P : ℕ → ℝ[X]) (A : ℕ → ℝ) (p₀ : ℝ[X])
    (hP1 : P 1 = p₀) (hPs : ∀ m, 1 ≤ m → P (m + 1) = C (A m) * D (P m)) (k : ℕ) :
    P (k + 1) = C (∏ j ∈ Finset.Ico 1 (k + 1), A j) * (D ^ k) p₀ := by
  induction k with
  | zero => simp [hP1]
  | succ k ih =>
    rw [hPs (k + 1) (Nat.succ_pos k), ih, linearMap_C_mul, ← mul_assoc, ← C_mul,
      mul_comm (A (k + 1)), ← Finset.prod_Ico_succ_top (Nat.succ_pos k) A, pow_succ',
      mul_apply_eq_comp]

private lemma iterOp_two_eq_prod (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (T : ℕ → ℝ[X]) (a : ℕ → ℝ)
    (hTs : ∀ m, 1 ≤ m → T (m + 1) = C (a m) * D (T m)) (k : ℕ) :
    T (k + 2) = C (∏ j ∈ Finset.Ico 2 (k + 2), a j) * (D ^ k) (T 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hTs (k + 2) (by omega), ih, linearMap_C_mul, ← mul_assoc, ← C_mul,
      mul_comm (a (k + 2)), ← Finset.prod_Ico_succ_top (by omega : 2 ≤ k + 2) a, pow_succ',
      mul_apply_eq_comp]

private lemma prod_Ico_two_succ (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    f 1 * ∏ k ∈ Finset.Ico 2 (n + 1), f k = (∏ k ∈ Finset.Ico 1 n, f k) * f n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; clear hn
  induction m with
  | zero =>
    have h23 : Finset.Ico 2 3 = {2} := by decide
    simp [h23]
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ m + 3), ← mul_assoc, ih,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 2)]

private lemma closed_form_iterOp (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (P T : ℕ → ℝ[X]) (A a : ℕ → ℝ)
    (hPs : ∀ m, 1 ≤ m → P (m + 1) = C (A m) * D (P m))
    (hTs : ∀ m, 1 ≤ m → T (m + 1) = C (a m) * D (T m)) (ha : ∀ m, 1 ≤ m → a m ≠ 0)
    (c d r₁ r₂ x₀ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hP1 : P 1 = C c * X - C d) (hT1 : T 1 = C r₁) (hT2 : T 2 = C r₂ * (X - C x₀))
    {n : ℕ} (hn : 2 ≤ n) :
    P n = C (-(r₁⁻¹) * ∏ k ∈ Finset.Ico 1 n, (A k / a k)) *
      (C ((-(r₂⁻¹) / r₁⁻¹) * (a 1 / a n) * c) * T (n + 1) + C (d - x₀ * c) * T n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have ha_prod : ∏ k ∈ Finset.Ico 1 (m + 2), a k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ ha k (Finset.mem_Ico.mp hk).1
  have ha2_prod : ∏ k ∈ Finset.Ico 2 (m + 3), a k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ ha k (by have := (Finset.mem_Ico.mp hk).1; omega)
  have h1_eq : ((D ^ (m + 1)) (1 : ℝ[X])) =
      C (r₁⁻¹ / ∏ k ∈ Finset.Ico 1 (m + 2), a k) * T (m + 2) := by
    have hT := iterOp_eq_prod D T a (C r₁) hT1 hTs (m + 1)
    rw [show m + 1 + 1 = m + 2 from rfl, ← mul_one (C r₁),
      linearMap_C_mul (D ^ (m + 1)) r₁ 1, ← mul_assoc, ← C_mul] at hT
    calc ((D ^ (m + 1)) (1 : ℝ[X]))
        = C (r₁⁻¹ / ∏ k ∈ Finset.Ico 1 (m + 2), a k) *
            (C ((∏ j ∈ Finset.Ico 1 (m + 2), a j) * r₁) * (D ^ (m + 1)) 1) := by
          rw [← mul_assoc, ← C_mul,
            show (r₁⁻¹ / ∏ k ∈ Finset.Ico 1 (m + 2), a k) *
              ((∏ j ∈ Finset.Ico 1 (m + 2), a j) * r₁) = 1 by field_simp [ha_prod, hr₁],
            C_1, one_mul]
      _ = C (r₁⁻¹ / ∏ k ∈ Finset.Ico 1 (m + 2), a k) * T (m + 2) := by rw [← hT]
  have hlin_eq : ((D ^ (m + 1)) (X - C x₀)) =
      C (r₂⁻¹ / ∏ k ∈ Finset.Ico 2 (m + 3), a k) * T (m + 3) := by
    have hT := iterOp_two_eq_prod D T a hTs (m + 1)
    rw [show m + 1 + 2 = m + 3 from rfl, hT2, linearMap_C_mul (D ^ (m + 1)) r₂ (X - C x₀),
      ← mul_assoc, ← C_mul] at hT
    calc ((D ^ (m + 1)) (X - C x₀))
        = C (r₂⁻¹ / ∏ k ∈ Finset.Ico 2 (m + 3), a k) *
            (C ((∏ j ∈ Finset.Ico 2 (m + 3), a j) * r₂) * (D ^ (m + 1)) (X - C x₀)) := by
          rw [← mul_assoc, ← C_mul,
            show (r₂⁻¹ / ∏ k ∈ Finset.Ico 2 (m + 3), a k) *
              ((∏ j ∈ Finset.Ico 2 (m + 3), a j) * r₂) = 1 by field_simp [ha2_prod, hr₂],
            C_1, one_mul]
      _ = C (r₂⁻¹ / ∏ k ∈ Finset.Ico 2 (m + 3), a k) * T (m + 3) := by rw [← hT]
  have hdecomp : (C c * X - C d : ℝ[X]) = C c * (X - C x₀) - C (d - x₀ * c) * (1 : ℝ[X]) := by
    ext k; rcases k with _ | _ | j <;> simp [coeff_X]; ring
  rw [iterOp_eq_prod D P A (C c * X - C d) hP1 hPs (m + 1), hdecomp, map_sub,
    linearMap_C_mul, linearMap_C_mul, hlin_eq, h1_eq, mul_sub, ← mul_assoc, ← C_mul,
    ← mul_assoc, ← C_mul, ← mul_assoc (C (∏ j ∈ Finset.Ico 1 (m + 2), A j)), ← C_mul,
    ← mul_assoc, ← C_mul]
  have hrel := prod_Ico_two_succ a hn
  have hrel' : a 1 * ∏ k ∈ Finset.Ico 2 (m + 3), a k =
      (∏ k ∈ Finset.Ico 1 (m + 2), a k) * a (m + 2) := hrel
  have hc1 : (∏ j ∈ Finset.Ico 1 (m + 2), A j) * c * (r₂⁻¹ / ∏ k ∈ Finset.Ico 2 (m + 3), a k) =
      (-(r₁⁻¹) * ∏ k ∈ Finset.Ico 1 (m + 2), (A k / a k)) *
        ((-(r₂⁻¹) / r₁⁻¹) * (a 1 / a (m + 2)) * c) := by
    rw [Finset.prod_div_distrib]
    field_simp [ha_prod, ha2_prod, ha 1 le_rfl, ha (m + 2) (by omega), hr₁, hr₂]
    calc ((∏ j ∈ Finset.Ico 1 (m + 2), A j) * c * ∏ x ∈ Finset.Ico 1 (m + 2), a x) * a (m + 2)
        = (∏ j ∈ Finset.Ico 1 (m + 2), A j) * c *
            ((∏ x ∈ Finset.Ico 1 (m + 2), a x) * a (m + 2)) := by ring
      _ = (∏ j ∈ Finset.Ico 1 (m + 2), A j) * c *
            (a 1 * ∏ k ∈ Finset.Ico 2 (m + 3), a k) := by rw [← hrel']
      _ = ((∏ j ∈ Finset.Ico 1 (m + 2), A j) * c * ∏ x ∈ Finset.Ico 2 (m + 3), a x) * a 1 := by ring
  have hc2 : (∏ j ∈ Finset.Ico 1 (m + 2), A j) * (d - x₀ * c) *
      (r₁⁻¹ / ∏ k ∈ Finset.Ico 1 (m + 2), a k) =
      -((-(r₁⁻¹) * ∏ k ∈ Finset.Ico 1 (m + 2), (A k / a k)) * (d - x₀ * c)) := by
    rw [Finset.prod_div_distrib]; ring
  set K : ℝ := -(r₁⁻¹) * ∏ k ∈ Finset.Ico 1 (m + 2), (A k / a k)
  change C ((∏ j ∈ Finset.Ico 1 (m + 2), A j) * c * (r₂⁻¹ / ∏ k ∈ Finset.Ico 2 (m + 3), a k)) *
      T (m + 3) -
      C ((∏ j ∈ Finset.Ico 1 (m + 2), A j) * (d - x₀ * c) *
        (r₁⁻¹ / ∏ k ∈ Finset.Ico 1 (m + 2), a k)) * T (m + 2) =
    C K * (C ((-(r₂⁻¹) / r₁⁻¹) * (a 1 / a (m + 2)) * c) * T (m + 3) + C (d - x₀ * c) * T (m + 2))
  rw [hc1, hc2, map_neg, neg_mul, sub_neg_eq_add, C.map_mul K, C.map_mul K,
    mul_assoc (C K), mul_assoc (C K), ← mul_add]

/-- **Closed formula for $P_n^\Xi$**. -/
theorem closed_form_iterXi (A : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    iterXi A c d n =
      C (-4 * ∏ k ∈ Finset.Ico 1 n, (A k / aNorm k)) *
        (C (4 * (n : ℝ) * (2 * (n : ℝ) + 1) / 3 * c) * xiTilde (n + 1) +
          C (d - 5 / 6 * c) * xiTilde n) := by
  have h := closed_form_iterOp (dXi ℝ) (iterXi A c d) xiTilde A aNorm
    (fun _ hm ↦ iterXi_succ A c d hm) (fun _ hm ↦ xiTilde_succ hm) (fun _ hm ↦ aNorm_ne_zero hm)
    c d (1 / 4) (-(1 / 16)) (5 / 6) (by norm_num) (by norm_num)
    (iterXi_one A c d) xiTilde_one xiTilde_two hn
  have hc_eq : (-((-(1 / 16 : ℝ))⁻¹) / (1 / 4 : ℝ)⁻¹) * (aNorm 1 / aNorm n) * c =
      4 * (n : ℝ) * (2 * (n : ℝ) + 1) / 3 * c := by
    rw [aNorm_one, aNorm_def]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
  rwa [show -((1 / 4 : ℝ)⁻¹) = -4 by norm_num, hc_eq] at h

/-- **Closed formula for $P_n^\Lambda$**. -/
theorem closed_form_iterLambda (B : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    iterLambda B c d n =
      C (-7 * ∏ k ∈ Finset.Ico 1 n, (B k / bNorm k)) *
        (C (((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) /
          (12 * (2 ^ (2 * n + 1) - 1 : ℝ)) * c) * lambdaTilde (n + 1) +
          C (d - 2 / 3 * c) * lambdaTilde n) := by
  have h := closed_form_iterOp (dLambda ℝ) (iterLambda B c d) lambdaTilde B bNorm
    (fun _ hm ↦ iterLambda_succ B c d hm) (fun _ hm ↦ lambdaTilde_succ hm)
    (fun m _ ↦ bNorm_ne_zero m) c d (1 / 7) (-(1 / 31)) (2 / 3) (by norm_num) (by norm_num)
    (iterLambda_one B c d) lambdaTilde_one lambdaTilde_two hn
  have hc_eq : (-((-(1 / 31 : ℝ))⁻¹) / (1 / 7 : ℝ)⁻¹) * (bNorm 1 / bNorm n) * c =
      ((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) /
        (12 * (2 ^ (2 * n + 1) - 1 : ℝ)) * c := by
    rw [bNorm_one, bNorm_def]
    field_simp [(two_pow_sub_one_pos (2 * n + 1) (by omega)).ne',
      (two_pow_sub_one_pos (2 * n + 3) (by omega)).ne']
    ring
  rwa [show -((1 / 7 : ℝ)⁻¹) = -7 by norm_num, hc_eq] at h

end ClosedFormulae

/-! ### Section 8: Interlacing of zeros (Propositions 8.1 and 8.2) -/

section Interlacing

/-- Strict interlacing of a linear polynomial `p` and a quadratic polynomial `q`. -/
def StrictlyInterlacesBetween (p q : ℝ[X]) : Prop :=
  ∃ r r₁ r₂ : ℝ, r₁ < r ∧ r < r₂ ∧
    (∀ x : ℝ, p.IsRoot x ↔ x = r) ∧ (∀ x : ℝ, q.IsRoot x ↔ x = r₁ ∨ x = r₂)

theorem strictlyInterlacesBetween_def (p q : ℝ[X]) :
    StrictlyInterlacesBetween p q ↔
      ∃ r r₁ r₂ : ℝ, r₁ < r ∧ r < r₂ ∧
        (∀ x : ℝ, p.IsRoot x ↔ x = r) ∧ (∀ x : ℝ, q.IsRoot x ↔ x = r₁ ∨ x = r₂) :=
  Iff.rfl

private lemma quadratic_roots_of_disc_nonneg {q : ℝ[X]} {a b c₀ : ℝ} (ha : a ≠ 0)
    (hq : ∀ x : ℝ, q.eval x = a * x ^ 2 + b * x + c₀) (hΔ : 0 ≤ b ^ 2 - 4 * a * c₀) :
    let Δ := Real.sqrt (b ^ 2 - 4 * a * c₀)
    let u₁ := (-b - Δ) / (2 * a)
    let u₂ := (-b + Δ) / (2 * a)
    (∀ x : ℝ, q.eval x = a * (x - u₁) * (x - u₂)) ∧
      (∀ x : ℝ, q.IsRoot x ↔ x = u₁ ∨ x = u₂) := by
  intro Δ u₁ u₂
  have hfac : ∀ x : ℝ, q.eval x = a * (x - u₁) * (x - u₂) := fun x ↦ by
    rw [hq x]; dsimp only [u₁, u₂]; field_simp [ha]; nlinarith [Real.sq_sqrt hΔ]
  exact ⟨hfac, fun x ↦ by rw [IsRoot.def, hfac x]; simp [ha, sub_eq_zero, mul_assoc]⟩

private lemma strictlyInterlaces_linear_quadratic_iff {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    {q : ℝ[X]} {a b c₀ : ℝ} (ha : a ≠ 0)
    (hq : ∀ x : ℝ, q.eval x = a * x ^ 2 + b * x + c₀) :
    StrictlyInterlacesBetween (C c * X - C d) q ↔ a * q.eval (d / c) < 0 := by
  have hlin : ∀ x : ℝ, (C c * X - C d : ℝ[X]).IsRoot x ↔ x = d / c := fun x ↦ by
    rw [IsRoot.def]; simp only [eval_sub, eval_mul, eval_C, eval_X]
    exact ⟨fun h ↦ by have hcx : c * x = d := sub_eq_zero.mp h; field_simp [hc]; linarith,
      by rintro rfl; field_simp [hc]; ring⟩
  rw [strictlyInterlacesBetween_def]
  constructor
  · rintro ⟨r, r₁, r₂, hr₁, hr₂, hp, hroots⟩
    obtain rfl : r = d / c := (hlin r).mp ((hp r).mpr rfl)
    have hroot1 : q.eval r₁ = 0 := (hroots r₁).mpr (Or.inl rfl)
    rw [hq r₁] at hroot1
    have hΔ : 0 ≤ b ^ 2 - 4 * a * c₀ := by
      rw [show b ^ 2 - 4 * a * c₀ = (2 * a * r₁ + b) ^ 2 by linear_combination -4 * a * hroot1]
      exact sq_nonneg _
    obtain ⟨hfac, huroots⟩ := quadratic_roots_of_disc_nonneg ha hq hΔ
    set Δ := Real.sqrt (b ^ 2 - 4 * a * c₀)
    set u₁ := (-b - Δ) / (2 * a)
    set u₂ := (-b + Δ) / (2 * a)
    have h1 := (huroots r₁).mp ((hroots r₁).mpr (Or.inl rfl))
    have h2 := (huroots r₂).mp ((hroots r₂).mpr (Or.inr rfl))
    have hne : r₁ ≠ r₂ := ne_of_lt (hr₁.trans hr₂)
    have hprod_eq : (d / c - u₁) * (d / c - u₂) = (d / c - r₁) * (d / c - r₂) := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact False.elim (hne rfl)
      · rfl
      · ring
      · exact False.elim (hne rfl)
    rw [hfac (d / c),
      show a * (a * (d / c - u₁) * (d / c - u₂)) = a ^ 2 * ((d / c - u₁) * (d / c - u₂)) by ring,
      hprod_eq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁) (sub_neg.mpr hr₂))
  · intro haq
    have hΔ : 0 < b ^ 2 - 4 * a * c₀ := by
      have hsq : b ^ 2 - 4 * a * c₀ = (2 * a * (d / c) + b) ^ 2 - 4 * (a * q.eval (d / c)) := by
        rw [hq (d / c)]; ring
      nlinarith [sq_nonneg (2 * a * (d / c) + b)]
    obtain ⟨hfac, huroots⟩ := quadratic_roots_of_disc_nonneg ha hq hΔ.le
    set Δ := Real.sqrt (b ^ 2 - 4 * a * c₀)
    set u₁ := (-b - Δ) / (2 * a)
    set u₂ := (-b + Δ) / (2 * a)
    have hneg : (d / c - u₁) * (d / c - u₂) < 0 := by
      have hmul : a ^ 2 * ((d / c - u₁) * (d / c - u₂)) < 0 := by
        rw [show a ^ 2 * ((d / c - u₁) * (d / c - u₂)) =
          a * (a * (d / c - u₁) * (d / c - u₂)) by ring, ← hfac (d / c)]
        exact haq
      exact (mul_neg_iff.mp hmul).resolve_right (fun ⟨h, _⟩ ↦ not_lt_of_ge (sq_nonneg a) h) |>.2
    rcases mul_neg_iff.mp hneg with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · exact ⟨d / c, u₁, u₂, sub_pos.mp hu1, sub_neg.mp hu2, hlin, huroots⟩
    · exact ⟨d / c, u₂, u₁, sub_pos.mp hu2, sub_neg.mp hu1, hlin, fun x ↦ (huroots x).trans or_comm⟩

/-- **Proposition 8.1 (part 1)** (`article4.tex`, lines 1437–1535): $3/7 < d/c < 1$. -/
theorem strictlyInterlaces_iterXi_one_two_iff (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : A 1 ≠ 0) :
    StrictlyInterlacesBetween (iterXi A c d 1) (iterXi A c d 2) ↔
      (3 / 7 : ℝ) < d / c ∧ d / c < 1 := by
  rw [iterXi_one, iterXi_succ A c d le_rfl, iterXi_one]
  have hq : ∀ x : ℝ, (C (A 1) * dXi ℝ (C c * X - C d)).eval x =
      (20 * A 1 * c) * x ^ 2 + (-(25 * c + 6 * d) * A 1) * x + ((6 * c + 5 * d) * A 1) := by
    intro x; rw [eval_mul, eval_C, eval_dXi]
    have hd1 : derivative (C c * X - C d : ℝ[X]) = C c := by simp
    have hd2 : derivative (derivative (C c * X - C d : ℝ[X])) = 0 := by simp
    rw [hd2, hd1]; simp only [eval_zero, mul_zero, zero_add, eval_C, eval_sub, eval_mul, eval_X]
    ring
  have ha : 20 * A 1 * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hA) hc
  rw [strictlyInterlaces_linear_quadratic_iff d hc ha hq]
  have hval : (20 * A 1 * c) * (C (A 1) * dXi ℝ (C c * X - C d)).eval (d / c) =
      40 * A 1 ^ 2 * c ^ 2 * (7 * (d / c) - 3) * (d / c - 1) := by
    rw [hq (d / c)]; field_simp [hc]; ring
  have hpos : 0 < 40 * A 1 ^ 2 * c ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA)) (sq_pos_of_ne_zero hc)
  rw [hval, mul_assoc]
  refine ⟨fun hneg ↦ ?_, fun ⟨h37, h1⟩ ↦
    mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by linarith) (by linarith))⟩
  have hfac := (mul_neg_iff.mp hneg).resolve_right (fun ⟨h, _⟩ ↦ not_lt_of_ge hpos.le h) |>.2
  rcases mul_neg_iff.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Proposition 8.1 (part 2)** (`article4.tex`, lines 1437–1535): $1/3 < d/c < 1$. -/
theorem strictlyInterlaces_iterLambda_one_two_iff (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : B 1 ≠ 0) :
    StrictlyInterlacesBetween (iterLambda B c d 1) (iterLambda B c d 2) ↔
      (1 / 3 : ℝ) < d / c ∧ d / c < 1 := by
  rw [iterLambda_one, iterLambda_succ B c d le_rfl, iterLambda_one]
  have hq : ∀ x : ℝ, (C (B 1) * dLambda ℝ (C c * X - C d)).eval x =
      (30 * B 1 * c) * x ^ 2 + (-(32 * c + 12 * d) * B 1) * x + ((6 * c + 8 * d) * B 1) := by
    intro x; rw [eval_mul, eval_C, eval_dLambda]
    have hd1 : derivative (C c * X - C d : ℝ[X]) = C c := by simp
    have hd2 : derivative (derivative (C c * X - C d : ℝ[X])) = 0 := by simp
    rw [hd2, hd1]; simp only [eval_zero, mul_zero, zero_add, eval_C, eval_sub, eval_mul, eval_X]
    ring
  have ha : 30 * B 1 * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hB) hc
  rw [strictlyInterlaces_linear_quadratic_iff d hc ha hq]
  have hval : (30 * B 1 * c) * (C (B 1) * dLambda ℝ (C c * X - C d)).eval (d / c) =
      180 * B 1 ^ 2 * c ^ 2 * (3 * (d / c) - 1) * (d / c - 1) := by
    rw [hq (d / c)]; field_simp [hc]; ring
  have hpos : 0 < 180 * B 1 ^ 2 * c ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB)) (sq_pos_of_ne_zero hc)
  rw [hval, mul_assoc]
  refine ⟨fun hneg ↦ ?_, fun ⟨h13, h1⟩ ↦
    mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by linarith) (by linarith))⟩
  have hfac := (mul_neg_iff.mp hneg).resolve_right (fun ⟨h, _⟩ ↦ not_lt_of_ge hpos.le h) |>.2
  rcases mul_neg_iff.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- General strict interlacing for two real polynomials `p` (of degree `m`) and `q` (of degree
`m + 1`) having strictly increasing simple real zeros `lam 0 < ... < lam (m - 1)` and
`mu 0 < ... < mu m` with `mu j < lam j < mu (j + 1)` (`article4.tex`, lines 1537–1544). -/
def StrictlyInterlacesSeq (p q : ℝ[X]) : Prop :=
  ∃ (m : ℕ) (lam : Fin m → ℝ) (mu : Fin (m + 1) → ℝ),
    StrictMono lam ∧ StrictMono mu ∧
    p.roots = (List.ofFn lam : Multiset ℝ) ∧
    q.roots = (List.ofFn mu : Multiset ℝ) ∧
    ∀ j : Fin m,
      mu ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < lam j ∧
        lam j < mu ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

theorem strictlyInterlacesSeq_def (p q : ℝ[X]) :
    StrictlyInterlacesSeq p q ↔
      ∃ (m : ℕ) (lam : Fin m → ℝ) (mu : Fin (m + 1) → ℝ),
        StrictMono lam ∧ StrictMono mu ∧
        p.roots = (List.ofFn lam : Multiset ℝ) ∧
        q.roots = (List.ofFn mu : Multiset ℝ) ∧
        ∀ j : Fin m,
          mu ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < lam j ∧
            lam j < mu ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ :=
  Iff.rfl

private lemma multiset_sum_im_neg {s : Multiset ℂ} (hne : s ≠ 0) (h : ∀ w ∈ s, w.im < 0) :
    s.sum.im < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_im]
    have ha := h a (Multiset.mem_cons_self a s)
    rcases eq_or_ne s 0 with rfl | hs
    · simp [ha]
    · exact add_neg ha (ih hs fun w hw ↦ h w (Multiset.mem_cons_of_mem hw))

private lemma eval_map_ofReal_eq (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = (@Polynomial.eval ℝ _ x p : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma eval_derivative_div_prod_X_sub_C_complex (s : Multiset ℂ) {ξ : ℂ}
    (hξ : ∀ r ∈ s, ξ - r ≠ 0) :
    ((s.map (X - C ·)).prod).derivative.eval ξ / ((s.map (X - C ·)).prod).eval ξ =
      (s.map fun r ↦ (ξ - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ξ - a ≠ 0 := hξ a (Multiset.mem_cons_self a s)
    have hs : ∀ r ∈ s, ξ - r ≠ 0 := fun r hr ↦ hξ r (Multiset.mem_cons_of_mem hr)
    have hprod_ne : ((s.map (X - C ·)).prod).eval ξ ≠ 0 := by
      rw [eval_multiset_prod]
      refine Multiset.prod_ne_zero ?_
      rw [Multiset.mem_map]
      rintro ⟨p, hp, hpeval⟩
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
      exact hs r hr (by simpa [sub_eq_zero] using hpeval)
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_X_sub_C, one_mul,
      eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons, Multiset.sum_cons,
      ← ih hs]
    field_simp [ha, hprod_ne]

private lemma im_deriv_div_neg_of_closedHalfPlane {H : ℂ[X]} (hdeg : 0 < H.natDegree)
    (hH : ∀ z : ℂ, 0 ≤ z.im → H.eval z ≠ 0) (x : ℝ) :
    (H.derivative.eval (x : ℂ) / H.eval (x : ℂ)).im < 0 := by
  have hH0 : H ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; exact lt_irrefl 0 hdeg
  have hHx : H.eval (x : ℂ) ≠ 0 := hH (x : ℂ) (by simp)
  have hsplit : H.Splits := IsAlgClosed.splits H
  have hxroots : ∀ w ∈ H.roots, (x : ℂ) - w ≠ 0 := fun w hw hzw ↦ by
    rw [sub_eq_zero.mp hzw] at hHx
    exact hHx (isRoot_of_mem_roots hw)
  have hdiv : H.derivative.eval (x : ℂ) / H.eval (x : ℂ) =
      (H.roots.map fun w ↦ ((x : ℂ) - w)⁻¹).sum := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [derivative_C_mul, eval_mul, eval_mul, eval_C,
      mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hH0)]
    exact eval_derivative_div_prod_X_sub_C_complex H.roots hxroots
  rw [hdiv]
  have hne : (H.roots.map fun w ↦ ((x : ℂ) - w)⁻¹) ≠ 0 := by
    intro h0; have hc := congrArg Multiset.card h0
    rw [Multiset.card_map, ← hsplit.natDegree_eq_card_roots, Multiset.card_zero] at hc
    omega
  refine multiset_sum_im_neg hne fun u hu ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hu
  have hw_im : w.im < 0 := by
    by_contra hle
    exact hH w (not_lt.mp hle) ((mem_roots hH0).mp hw)
  have hxw : (x : ℂ) - w ≠ 0 := hxroots w hw
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (by simp [hw_im]) (Complex.normSq_pos.mpr hxw)

private lemma closedHalfPlane_complexBOp (n : ℕ) (hn : 1 ≤ n) {H : ℂ[X]} (hdeg : 0 < H.natDegree)
    (hH : ∀ z : ℂ, 0 ≤ z.im → H.eval z ≠ 0) :
    ∀ z : ℂ, 0 ≤ z.im → (complexBOp n H).eval z ≠ 0 := by
  have hst : H.IsHalfPlaneStable := isHalfPlaneStable_iff_forall.mpr fun z hz ↦ hH z hz.le
  intro z hz
  rcases eq_or_lt_of_le hz with hzim | hzim
  · rw [← Complex.re_add_im z, ← hzim, Complex.ofReal_zero, zero_mul, add_zero]
    set x : ℝ := z.re
    by_cases hx0 : x = 0
    · rw [hx0, Complex.ofReal_zero, eval_complexBOp]
      simpa using hH 0 le_rfl
    · by_cases hx1 : x = 1
      · rw [hx1, Complex.ofReal_one, eval_complexBOp]
        simpa [hn] using mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) (hH 1 le_rfl)
      · intro hzero
        rw [eval_complexBOp] at hzero
        have hHx : H.eval (x : ℂ) ≠ 0 := hH (x : ℂ) (by simp)
        have hden : ((2 * x * (x - 1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (mul_ne_zero (mul_ne_zero two_ne_zero hx0) (sub_ne_zero.mpr hx1))
        have hratio : H.derivative.eval (x : ℂ) / H.eval (x : ℂ) =
            -((((n : ℝ) + 1) * x - 1 : ℝ) : ℂ) / (((2 * x * (x - 1) : ℝ) : ℂ)) := by
          rw [div_eq_div_iff hHx hden]
          push_cast; linear_combination hzero
        have him := im_deriv_div_neg_of_closedHalfPlane hdeg hH x
        rw [hratio, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_im] at him
        exact lt_irrefl 0 him
  · exact (isHalfPlaneStable_complexBOp n hst).eval_ne_zero hzim

private lemma closedHalfPlane_complexAOp (n : ℕ) (hn : 1 ≤ n) {H : ℂ[X]} (hdeg : 0 < H.natDegree)
    (hH : ∀ z : ℂ, 0 ≤ z.im → H.eval z ≠ 0) :
    ∀ z : ℂ, 0 ≤ z.im → (complexAOp n H).eval z ≠ 0 := by
  have hst : H.IsHalfPlaneStable := isHalfPlaneStable_iff_forall.mpr fun z hz ↦ hH z hz.le
  intro z hz
  rcases eq_or_lt_of_le hz with hzim | hzim
  · rw [← Complex.re_add_im z, ← hzim, Complex.ofReal_zero, zero_mul, add_zero]
    set x : ℝ := z.re
    by_cases hx1 : x = 1
    · rw [hx1, Complex.ofReal_one, eval_complexAOp]
      simpa using mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) (hH 1 le_rfl)
    · intro hzero
      rw [eval_complexAOp] at hzero
      have hHx : H.eval (x : ℂ) ≠ 0 := hH (x : ℂ) (by simp)
      have hden : ((2 * (x - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx1))
      have hratio : H.derivative.eval (x : ℂ) / H.eval (x : ℂ) =
          -((n : ℝ) : ℂ) / (((2 * (x - 1) : ℝ) : ℂ)) := by
        rw [div_eq_div_iff hHx hden]
        push_cast; linear_combination hzero
      have him := im_deriv_div_neg_of_closedHalfPlane hdeg hH x
      rw [hratio, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_im] at him
      exact lt_irrefl 0 him
  · exact (isHalfPlaneStable_complexAOp n hst hdeg).eval_ne_zero hzim

private lemma natDegree_complexBOp_pos (n : ℕ) {H : ℂ[X]} (hH0 : H ≠ 0) :
    0 < (complexBOp n H).natDegree := by
  rw [complexBOp_eq_bOp]
  have hsplit : bOp ℂ n H =
      C 2 * (X ^ 2 * derivative H) - C 2 * (X * derivative H) +
        C ((n : ℂ) + 1) * (X * H) - H := by
    rw [bOp_def]; simp only [map_add, map_natCast, map_one, map_ofNat, nsmul_eq_mul]
    push_cast; ring
  have hdeg_le : (bOp ℂ n H).natDegree ≤ H.natDegree + 1 := by
    rw [hsplit]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)) (Nat.le_succ _))
    · rcases Nat.eq_zero_or_pos H.natDegree with h0 | _
      · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, mul_zero]; simp
      · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
          (by have := natDegree_derivative_le H; simp; omega))
    · rcases Nat.eq_zero_or_pos H.natDegree with h0 | _
      · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, mul_zero]; simp
      · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
          (by have := natDegree_derivative_le H; simp; omega))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by simp; omega))
  have hcoeff : (bOp ℂ n H).coeff (H.natDegree + 1) =
      (2 * (H.natDegree : ℂ) + n + 1) * H.leadingCoeff := by
    rw [hsplit]
    simp only [coeff_sub, coeff_add, coeff_C_mul]
    have hlt : H.natDegree < H.natDegree + 1 := Nat.lt_succ_self _
    have h3 : (X * H).coeff (H.natDegree + 1) = H.leadingCoeff := by
      rw [coeff_X_mul, leadingCoeff]
    have h4 : H.coeff (H.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt hlt
    rw [h3, h4, sub_zero]
    rcases eq_or_ne H.natDegree 0 with h0 | hp
    · have hHc : H = C (H.coeff 0) := eq_C_of_natDegree_eq_zero h0
      have hdH : derivative H = 0 := by rw [hHc, derivative_C]
      rw [hdH]; simp [h0]
    · have h1 : (X ^ 2 * derivative H).coeff (H.natDegree + 1) =
          (H.natDegree : ℂ) * H.leadingCoeff := by
        rw [coeff_X_pow_mul', ite_eq_left (by omega),
          show H.natDegree + 1 - 2 = H.natDegree - 1 by omega,
          coeff_derivative, show H.natDegree - 1 + 1 = H.natDegree by omega, leadingCoeff,
          Nat.cast_sub (Nat.pos_of_ne_zero hp), Nat.cast_one]
        ring
      have h2 : (X * derivative H).coeff (H.natDegree + 1) = 0 := by
        rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
      rw [h1, h2]; ring
  have hne : (bOp ℂ n H).coeff (H.natDegree + 1) ≠ 0 := by
    rw [hcoeff]
    have h1 : (2 * (H.natDegree : ℂ) + n + 1) ≠ 0 := by
      exact_mod_cast (by omega : 2 * H.natDegree + n + 1 ≠ 0)
    exact mul_ne_zero h1 (leadingCoeff_ne_zero.mpr hH0)
  have hdeg : (bOp ℂ n H).natDegree = H.natDegree + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hne
  omega

private lemma closedHalfPlane_dXi_dLambda_step (k : ℕ) (hk : 1 ≤ k)
    (D : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hmap : ∀ p : ℝ[X],
      (D p).map (algebraMap ℝ ℂ) = complexAOp k (complexBOp k (p.map (algebraMap ℝ ℂ))))
    (f g : ℝ[X]) (α : ℝ) (hα : 0 < α)
    (hfg_deg : f.natDegree < g.natDegree)
    (hclosed : ∀ z : ℂ, 0 ≤ z.im →
      (g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hDf : (D f).IsPosLeadRealRooted) (hDg : (C α * D g).IsPosLeadRealRooted) :
    ∀ z : ℂ, 0 ≤ z.im →
      ((C α * D g).map (algebraMap ℝ ℂ) + C Complex.I * (D f).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  let H : ℂ[X] := g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)
  have hH_deg : H.natDegree = g.natDegree := by
    have hf_degC : (C Complex.I * f.map (algebraMap ℝ ℂ)).natDegree <
        (g.map (algebraMap ℝ ℂ)).natDegree := by
      rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact (natDegree_C_mul_le _ _).trans_lt
        (by rwa [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective])
    rw [natDegree_add_eq_left_of_natDegree_lt hf_degC,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hH_pos : 0 < H.natDegree := by rw [hH_deg]; omega
  have hH0 : H ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hH_pos; exact lt_irrefl 0 hH_pos
  have hDc_closed : ∀ z : ℂ, 0 ≤ z.im → (complexAOp k (complexBOp k H)).eval z ≠ 0 :=
    closedHalfPlane_complexAOp k hk (natDegree_complexBOp_pos k hH0)
      (closedHalfPlane_complexBOp k hk hH_pos hclosed)
  have hD_closed : ∀ z : ℂ, 0 ≤ z.im →
      ((D g).map (algebraMap ℝ ℂ) + C Complex.I * (D f).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    have heq : (D g).map (algebraMap ℝ ℂ) + C Complex.I * (D f).map (algebraMap ℝ ℂ) =
        complexAOp k (complexBOp k H) := by
      rw [hmap g, hmap f]
      simp only [H, complexBOp_add, complexBOp_C_mul, complexAOp_add, complexAOp_C_mul]
    rw [heq]; exact hDc_closed
  have hDg0 : D g ≠ 0 := fun h0 ↦ by have hpos := hDg.leadingCoeff_pos; simp [h0] at hpos
  have hD_pos : (D g).IsPosLeadRealRooted := by
    refine ⟨Splits.of_dvd hDg.splits (mul_ne_zero (C_ne_zero.mpr hα.ne') hDg0)
      ⟨C α, mul_comm _ _⟩, ?_⟩
    have hlc := hDg.leadingCoeff_pos
    rw [leadingCoeff_mul, leadingCoeff_C] at hlc
    exact (mul_pos_iff.mp hlc).resolve_right (fun ⟨h, _⟩ ↦ not_lt_of_ge hα.le h) |>.2
  have hbr : (D f).BrandenInterlaces (C α * D g) := by
    have h1 := (inProperPosition_iff_brandenInterlaces hDf hD_pos).mp
      ((inProperPosition_iff _ _).mpr fun z hz ↦ hD_closed z hz.le)
    simpa using h1.mul_C_right hα
  intro z hz
  rcases eq_or_lt_of_le hz with hzim | hzim
  · rw [← Complex.re_add_im z, ← hzim, Complex.ofReal_zero, zero_mul, add_zero]
    intro h0
    rw [eval_add, eval_mul, eval_C, eval_map_ofReal_eq, eval_map_ofReal_eq] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, Complex.I_im, one_mul, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    rw [eval_mul, eval_C] at hre
    have hDg0' : (D g).eval z.re = 0 := (mul_eq_zero.mp hre).resolve_left hα.ne'
    have hDf0 : (D f).eval z.re = 0 := him
    have h2 := hD_closed (z.re : ℂ) (by simp)
    rw [eval_add, eval_mul, eval_C, eval_map_ofReal_eq, eval_map_ofReal_eq, hDg0', hDf0] at h2
    simp at h2
  · exact (inProperPosition_iff _ _).mp
      ((inProperPosition_iff_brandenInterlaces hDf hDg).mpr hbr) z hzim

private lemma sortedRootsDesc_perm_local (p : ℝ[X]) :
    (p.sortedRootsDesc : Multiset ℝ) = p.roots :=
  coe_sortedRootsDesc p

private lemma sortedRootsDesc_pairwise_ge_local (p : ℝ[X]) :
    p.sortedRootsDesc.Pairwise (· ≥ ·) := by
  rw [sortedRootsDesc_def]
  refine Quotient.inductionOn p.roots fun l ↦ ?_
  change ((l : Multiset ℝ).sort (· ≥ ·)).Pairwise (· ≥ ·)
  rw [Multiset.coe_sort]
  exact (List.pairwise_mergeSort
    (fun a b c hab hbc ↦ decide_eq_true ((decide_eq_true_iff.mp hbc).trans
      (decide_eq_true_iff.mp hab)))
    (fun a b ↦ Bool.or_eq_true_iff.mpr (Or.imp decide_eq_true decide_eq_true (le_total b a)))
    l).imp fun h ↦ decide_eq_true_iff.mp h

private lemma sortedRootsDesc_rev_of_nodup {p : ℝ[X]} (hsplit : p.Splits) {m : ℕ}
    (hm : p.natDegree = m) (hnd : p.roots.Nodup) :
    let lam : Fin m → ℝ := fun j ↦
      p.sortedRootsDesc[m - 1 - j.1]'(by
        rw [length_sortedRootsDesc_of_splits hsplit, hm]; omega)
    StrictMono lam ∧ p.roots = (List.ofFn lam : Multiset ℝ) := by
  intro lam
  have hlen : p.sortedRootsDesc.length = m :=
    (length_sortedRootsDesc_of_splits hsplit).trans hm
  have hnd_list : p.sortedRootsDesc.Nodup :=
    Multiset.coe_nodup.mp ((sortedRootsDesc_perm_local p).symm ▸ hnd)
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · have hge := (List.pairwise_iff_getElem.mp (sortedRootsDesc_pairwise_ge_local p))
      (m - 1 - j.1) (m - 1 - i.1) (by omega) (by omega) (by omega)
    have hne : lam i ≠ lam j := fun heq ↦ by
      have hinj : (⟨m - 1 - i.1, by omega⟩ : Fin p.sortedRootsDesc.length) =
          ⟨m - 1 - j.1, by omega⟩ := (List.nodup_iff_injective_getElem.mp hnd_list) heq
      have hval := congrArg Fin.val hinj
      dsimp at hval; omega
    exact lt_of_le_of_ne hge hne
  · have hrev : (List.ofFn lam).reverse = p.sortedRootsDesc :=
      List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ by
        simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, lam]
        congr 1; omega
    rw [← coe_sortedRootsDesc p, ← hrev, Multiset.coe_eq_coe]
    exact List.reverse_perm _

private lemma isCoprime_of_splits_of_no_common_root {f g : ℝ[X]} (hf0 : f ≠ 0)
    (hf : f.Splits) (hno : ∀ x : ℝ, ¬ (f.eval x = 0 ∧ g.eval x = 0)) : IsCoprime f g := by
  have hcop_lin : ∀ r ∈ f.roots, IsCoprime (X - C r) g := fun r hr ↦
    (irreducible_X_sub_C r).coprime_iff_not_dvd.mpr fun hdvd ↦
      hno r ⟨isRoot_of_mem_roots hr, dvd_iff_isRoot.mp hdvd⟩
  have hcop_prod : ∀ s : Multiset ℝ, (∀ r ∈ s, IsCoprime (X - C r) g) →
      IsCoprime (s.map fun r ↦ X - C r).prod g := fun s ↦
    Multiset.induction_on s (fun _ ↦ by simpa using isCoprime_one_left)
      fun a s ih hs ↦ by
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact (hs a (Multiset.mem_cons_self a s)).mul_left
          (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
  rw [hf.eq_prod_roots]
  obtain ⟨u, hu⟩ := isUnit_C.mpr (Ne.isUnit (leadingCoeff_ne_zero.mpr hf0))
  rw [← hu]
  have hu_cop : IsCoprime (u : ℝ[X]) g := ⟨↑u⁻¹, 0, by simp⟩
  exact hu_cop.mul_left (hcop_prod f.roots hcop_lin)

private lemma strictlyInterlacesSeq_of_closedHalfPlane {f g : ℝ[X]} {m : ℕ}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hf_deg : f.natDegree = m) (hg_deg : g.natDegree = m + 1)
    (hclosed : ∀ z : ℂ, 0 ≤ z.im →
      (g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    StrictlyInterlacesSeq f g := by
  have hbr : f.BrandenInterlaces g :=
    (inProperPosition_iff_brandenInterlaces hf hg).mp
      ((inProperPosition_iff f g).mpr fun z hz ↦ hclosed z hz.le)
  have hint : f.HasInterlacingRoots g := hbr.hasInterlacingRoots hf.ne_zero hg.ne_zero
  have hno_common : ∀ x : ℝ, ¬ (f.eval x = 0 ∧ g.eval x = 0) := fun x ⟨hfx, hgx⟩ ↦ by
    apply hclosed (x : ℂ) (by simp)
    rw [eval_add, eval_mul, eval_C, eval_map_ofReal_eq, eval_map_ofReal_eq, hfx, hgx]
    simp
  have hcop : IsCoprime f g :=
    isCoprime_of_splits_of_no_common_root hf.ne_zero hf.splits hno_common
  have hnd_f : f.roots.Nodup := hint.nodup_left_of_isCoprime hf.ne_zero hg.ne_zero hcop
  have hnd_g : g.roots.Nodup := hint.nodup_right_of_isCoprime hf.ne_zero hg.ne_zero hcop
  obtain ⟨hlam_mono, hlam_roots⟩ := sortedRootsDesc_rev_of_nodup hf.splits hf_deg hnd_f
  obtain ⟨hmu_mono, hmu_roots⟩ := sortedRootsDesc_rev_of_nodup hg.splits hg_deg hnd_g
  have hlen_f : f.sortedRootsDesc.length = m :=
    (length_sortedRootsDesc_of_splits hf.splits).trans hf_deg
  have hlen_g : g.sortedRootsDesc.length = m + 1 :=
    (length_sortedRootsDesc_of_splits hg.splits).trans hg_deg
  obtain ⟨_, h1, h2⟩ := (hasInterlacingRoots_iff f g).mp hint
  refine ⟨m, _, _, hlam_mono, hmu_mono, hlam_roots, hmu_roots, fun j ↦ ?_⟩
  have hi_f : m - 1 - j.1 < f.sortedRootsDesc.length := by omega
  have hi_g : m - 1 - j.1 < g.sortedRootsDesc.length := by omega
  have hi_g1 : m - 1 - j.1 + 1 < g.sortedRootsDesc.length := by omega
  have hle_right := h1 (m - 1 - j.1) hi_f hi_g
  have hle_left := h2 (m - 1 - j.1) hi_f hi_g1
  have hmem_f : f.sortedRootsDesc[m - 1 - j.1] ∈ f.roots :=
    mem_sortedRootsDesc.mp (List.getElem_mem _)
  have hmem_g1 : g.sortedRootsDesc[m - 1 - j.1 + 1] ∈ g.roots :=
    mem_sortedRootsDesc.mp (List.getElem_mem _)
  have hmem_g2 : g.sortedRootsDesc[m - 1 - j.1] ∈ g.roots :=
    mem_sortedRootsDesc.mp (List.getElem_mem _)
  have hne1 : g.sortedRootsDesc[m - 1 - j.1 + 1] ≠ f.sortedRootsDesc[m - 1 - j.1] := fun heq ↦
    hno_common _ ⟨(mem_roots hf.ne_zero).mp hmem_f, heq ▸ (mem_roots hg.ne_zero).mp hmem_g1⟩
  have hne2 : f.sortedRootsDesc[m - 1 - j.1] ≠ g.sortedRootsDesc[m - 1 - j.1] := fun heq ↦
    hno_common _ ⟨(mem_roots hf.ne_zero).mp hmem_f, heq.symm ▸ (mem_roots hg.ne_zero).mp hmem_g2⟩
  dsimp only
  have hidx1 : g.sortedRootsDesc[m + 1 - 1 - j.1]'(by omega) =
      g.sortedRootsDesc[m - 1 - j.1 + 1]'(by omega) := by congr 1; omega
  have hidx2 : g.sortedRootsDesc[m + 1 - 1 - (j.1 + 1)]'(by omega) =
      g.sortedRootsDesc[m - 1 - j.1]'(by omega) := by congr 1; omega
  rw [hidx1, hidx2]
  exact ⟨lt_of_le_of_ne hle_left hne1, lt_of_le_of_ne hle_right hne2⟩

private lemma isPosLeadRealRooted_C_mul_pos {α : ℝ} (hα : 0 < α) {p : ℝ[X]}
    (hp : p.IsPosLeadRealRooted) : (C α * p).IsPosLeadRealRooted := by
  refine ⟨Splits.mul (Splits.C α) hp.splits, ?_⟩
  rw [leadingCoeff_mul, leadingCoeff_C]
  exact mul_pos hα hp.leadingCoeff_pos

private lemma strictlyInterlacesSeq_C_mul_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (p q : ℝ[X]) :
    StrictlyInterlacesSeq (C α * p) (C β * q) ↔ StrictlyInterlacesSeq p q := by
  simp only [strictlyInterlacesSeq_def, roots_C_mul p hα, roots_C_mul q hβ]

private noncomputable def signedIterOp (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (A : ℕ → ℝ) (ε₀ : ℝ)
    (p₁ : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C ε₀ * p₁
  | m + 2 => C |A (m + 1)| * D (signedIterOp D A ε₀ p₁ (m + 1))

private lemma signedIterOp_one (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (A : ℕ → ℝ) (ε₀ : ℝ) (p₁ : ℝ[X]) :
    signedIterOp D A ε₀ p₁ 1 = C ε₀ * p₁ := rfl

private lemma signedIterOp_succ (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (A : ℕ → ℝ) (ε₀ : ℝ) (p₁ : ℝ[X])
    {n : ℕ} (hn : 1 ≤ n) :
    signedIterOp D A ε₀ p₁ (n + 1) = C |A n| * D (signedIterOp D A ε₀ p₁ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rfl

private lemma strictlyInterlaces_iter_succ_aux (k : ℕ) (hk : 1 ≤ k)
    (D : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hmap : ∀ p : ℝ[X],
      (D p).map (algebraMap ℝ ℂ) = complexAOp k (complexBOp k (p.map (algebraMap ℝ ℂ))))
    (hD_pos : ∀ {p : ℝ[X]}, p.IsPosLeadRealRooted → (D p).IsPosLeadRealRooted)
    (hD_deg : ∀ {p : ℝ[X]}, p ≠ 0 → (D p).natDegree = p.natDegree + 1)
    (P : ℕ → ℝ[X]) (A : ℕ → ℝ) (c d : ℝ) (hc : c ≠ 0) (hA : ∀ n, 1 ≤ n → A n ≠ 0)
    (hP1 : P 1 = C c * X - C d) (hPs : ∀ n, 1 ≤ n → P (n + 1) = C (A n) * D (P n))
    (h12 : StrictlyInterlacesBetween (P 1) (P 2)) :
    ∀ n : ℕ, 1 ≤ n → StrictlyInterlacesSeq (P n) (P (n + 1)) := by
  let ε₀ : ℝ := if 0 < c then 1 else -1
  have hε₀_ne : ε₀ ≠ 0 := by dsimp [ε₀]; split_ifs <;> norm_num
  have hε₀c : 0 < ε₀ * c := by
    dsimp [ε₀]; split_ifs with hcpos
    · simpa using hcpos
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp hcpos) hc)
  let Q : ℕ → ℝ[X] := signedIterOp D A ε₀ (P 1)
  have hPQ : ∀ n, 1 ≤ n → ∃ σ : ℝ, σ ≠ 0 ∧ P n = C σ * Q n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
    induction m with
    | zero =>
      refine ⟨ε₀, hε₀_ne, ?_⟩
      dsimp only [Q]
      rw [signedIterOp_one, ← mul_assoc, ← C_mul]
      have hsq : ε₀ * ε₀ = 1 := by dsimp [ε₀]; split_ifs <;> norm_num
      rw [hsq, C_1, one_mul]
    | succ m ih =>
      obtain ⟨σ, hσ, hPm⟩ := ih
      have hAm : A (m + 1) ≠ 0 := hA (m + 1) (Nat.succ_pos m)
      have habs : |A (m + 1)| ≠ 0 := abs_ne_zero.mpr hAm
      refine ⟨σ * A (m + 1) / |A (m + 1)|,
        div_ne_zero (mul_ne_zero hσ hAm) habs, ?_⟩
      simp only [Q] at hPm ⊢
      rw [hPs (m + 1) (Nat.succ_pos m), hPm, linearMap_C_mul,
        signedIterOp_succ D A ε₀ (P 1) (Nat.succ_pos m),
        ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2; field_simp [habs]
  have hQ_spec : ∀ n, 1 ≤ n → (Q n).IsPosLeadRealRooted ∧ (Q n).natDegree = n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
    induction m with
    | zero =>
      dsimp only [Q]
      rw [signedIterOp_one]
      have hQ1_eq : C ε₀ * P 1 = C (ε₀ * c) * (X - C (ε₀ * d / (ε₀ * c))) := by
        rw [hP1]; simp only [mul_sub, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hε₀c.ne']
      have hdeg1 : (C ε₀ * P 1).natDegree = 1 := by
        rw [hQ1_eq, natDegree_C_mul hε₀c.ne', natDegree_X_sub_C]
      refine ⟨⟨?_, ?_⟩, hdeg1⟩
      · rw [hQ1_eq]
        exact Splits.mul (Splits.C _) (Splits.X_sub_C _)
      · rw [hQ1_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
        exact hε₀c
    | succ m ih =>
      simp only [Q] at ih ⊢
      rw [signedIterOp_succ D A ε₀ (P 1) (Nat.succ_pos m)]
      have habs : 0 < |A (m + 1)| := abs_pos.mpr (hA (m + 1) (Nat.succ_pos m))
      refine ⟨isPosLeadRealRooted_C_mul_pos habs (hD_pos ih.1), ?_⟩
      rw [natDegree_C_mul habs.ne', hD_deg ih.1.ne_zero, ih.2]
  obtain ⟨r, r₁, r₂, hr₁, hr₂, hp1, hp2⟩ := h12
  obtain ⟨σ₁, hσ₁, hP1_eq⟩ := hPQ 1 le_rfl
  obtain ⟨σ₂, hσ₂, hP2_eq⟩ := hPQ 2 (by omega)
  have hQ1_root : ∀ x : ℝ, (Q 1).eval x = 0 ↔ x = r := fun x ↦ by
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval x) hP1_eq
    simp only [eval_mul, eval_C] at hev
    have hp1' : (P 1).eval x = 0 ↔ x = r := by simpa [IsRoot.def] using hp1 x
    rw [hev] at hp1'
    exact ⟨fun h ↦ hp1'.mp (mul_eq_zero_of_right σ₁ h),
      fun h ↦ (mul_eq_zero.mp (hp1'.mpr h)).resolve_left hσ₁⟩
  have hQ2_root : ∀ x : ℝ, (Q 2).eval x = 0 ↔ x = r₁ ∨ x = r₂ := fun x ↦ by
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval x) hP2_eq
    simp only [eval_mul, eval_C] at hev
    have hp2' : (P 2).eval x = 0 ↔ x = r₁ ∨ x = r₂ := by simpa [IsRoot.def] using hp2 x
    rw [hev] at hp2'
    exact ⟨fun h ↦ hp2'.mp (mul_eq_zero_of_right σ₂ h),
      fun h ↦ (mul_eq_zero.mp (hp2'.mpr h)).resolve_left hσ₂⟩
  have hQ12_closed : ∀ z : ℂ, 0 ≤ z.im →
      ((Q 2).map (algebraMap ℝ ℂ) + C Complex.I * (Q 1).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    have hQ1_pos := (hQ_spec 1 le_rfl).1
    have hQ2_pos := (hQ_spec 2 (by omega)).1
    have hint12 : (Q 1).HasInterlacingRoots (Q 2) := by
      have hsr1 : (Q 1).sortedRootsDesc = [r] := by
        have hlen1 : (Q 1).sortedRootsDesc.length = 1 :=
          (length_sortedRootsDesc_of_splits hQ1_pos.splits).trans (hQ_spec 1 le_rfl).2
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
        have ha_mem : a ∈ (Q 1).roots :=
          mem_sortedRootsDesc.mp (ha ▸ List.mem_singleton_self a)
        obtain rfl : a = r := (hQ1_root a).mp ((mem_roots hQ1_pos.ne_zero).mp ha_mem)
        exact ha
      have hsr2 : (Q 2).sortedRootsDesc = [r₂, r₁] := by
        have hnd2 : ([r₂, r₁] : List ℝ).Nodup :=
          List.nodup_cons.mpr ⟨by simp [ne_of_gt (hr₁.trans hr₂)], List.nodup_singleton _⟩
        have hsub : (([r₂, r₁] : List ℝ) : Multiset ℝ) ≤ (Q 2).roots := by
          rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd2)]
          intro x hx
          simp only [Multiset.mem_coe, List.mem_cons, List.mem_nil_iff, or_false] at hx
          exact (mem_roots hQ2_pos.ne_zero).mpr ((hQ2_root x).mpr hx.symm)
        have hcard : (Q 2).roots.card ≤ (([r₂, r₁] : List ℝ) : Multiset ℝ).card := by
          have := card_roots' (Q 2); rw [(hQ_spec 2 (by omega)).2] at this; simpa using this
        have hmult : (([r₂, r₁] : List ℝ) : Multiset ℝ) = (Q 2).roots :=
          Multiset.eq_of_le_of_card_le hsub hcard
        rw [sortedRootsDesc_def, ← hmult, Multiset.coe_sort]
        exact List.mergeSort_of_pairwise (by simp [(hr₁.trans hr₂).le])
      rw [hasInterlacingRoots_iff, hsr1, hsr2]
      refine ⟨Or.inr rfl, fun i hi _ ↦ ?_, fun i hi _ ↦ ?_⟩
      · obtain rfl : i = 0 := by simp at hi; omega
        simp [hr₂.le]
      · obtain rfl : i = 0 := by simp at hi; omega
        simp [hr₁.le]
    have hprop12 : InProperPosition (Q 1) (Q 2) :=
      (inProperPosition_iff_brandenInterlaces hQ1_pos hQ2_pos).mpr
        (brandenInterlaces_of_hasInterlacingRoots hQ1_pos hQ2_pos hint12)
    intro z hz
    rcases eq_or_lt_of_le hz with hzim | hzim
    · rw [← Complex.re_add_im z, ← hzim, Complex.ofReal_zero, zero_mul, add_zero]
      intro h0
      rw [eval_add, eval_mul, eval_C, eval_map_ofReal_eq, eval_map_ofReal_eq] at h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, zero_mul, Complex.I_im, one_mul, sub_zero, add_zero, Complex.zero_re,
        Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
      have h2 := (hQ2_root z.re).mp hre
      have h3 := (hQ1_root z.re).mp him
      rcases h2 with rfl | rfl <;> linarith
    · exact (inProperPosition_iff _ _).mp hprop12 z hzim
  have hQ_closed : ∀ n, 1 ≤ n → ∀ z : ℂ, 0 ≤ z.im →
      ((Q (n + 1)).map (algebraMap ℝ ℂ) + C Complex.I * (Q n).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
    induction m with
    | zero => exact hQ12_closed
    | succ m ih =>
      have habs1 : 0 < |A (m + 1)| := abs_pos.mpr (hA (m + 1) (Nat.succ_pos m))
      have habs2 : 0 < |A (m + 2)| := abs_pos.mpr (hA (m + 2) (by omega))
      have hratio_pos : 0 < |A (m + 2)| / |A (m + 1)| := div_pos habs2 habs1
      have hstep := closedHalfPlane_dXi_dLambda_step k hk D hmap (Q (m + 1)) (Q (m + 2))
        (|A (m + 2)| / |A (m + 1)|) hratio_pos
        (by rw [(hQ_spec (m + 1) (Nat.succ_pos m)).2, (hQ_spec (m + 2) (by omega)).2]; omega)
        ih (hD_pos (hQ_spec (m + 1) (Nat.succ_pos m)).1)
        (isPosLeadRealRooted_C_mul_pos hratio_pos (hD_pos (hQ_spec (m + 2) (by omega)).1))
      have h1 : D (Q (m + 1)) = C (|A (m + 1)|⁻¹) * Q (m + 2) := by
        simp only [Q]
        rw [signedIterOp_succ D A ε₀ (P 1) (Nat.succ_pos m), ← mul_assoc, ← C_mul,
          inv_mul_cancel₀ habs1.ne', C_1, one_mul]
      have h2 : C (|A (m + 2)| / |A (m + 1)|) * D (Q (m + 2)) =
          C (|A (m + 1)|⁻¹) * Q (m + 3) := by
        simp only [Q]
        calc C (|A (m + 2)| / |A (m + 1)|) * D (signedIterOp D A ε₀ (P 1) (m + 2))
            = C ((|A (m + 2)| / |A (m + 1)|) * |A (m + 2)|⁻¹) *
                (C |A (m + 2)| * D (signedIterOp D A ε₀ (P 1) (m + 2))) := by
              rw [← mul_assoc, ← C_mul]; congr 2; field_simp [habs2.ne']
          _ = C |A (m + 1)|⁻¹ * signedIterOp D A ε₀ (P 1) (m + 3) := by
              rw [show (|A (m + 2)| / |A (m + 1)|) * |A (m + 2)|⁻¹ = |A (m + 1)|⁻¹ by
                field_simp [habs2.ne'], ← signedIterOp_succ D A ε₀ (P 1) (by omega : 1 ≤ m + 2)]
      intro z hz h0
      apply hstep z hz
      rw [h1, h2]
      have hfac : (C (|A (m + 1)|⁻¹) * Q (m + 3)).map (algebraMap ℝ ℂ) +
          C Complex.I * (C (|A (m + 1)|⁻¹) * Q (m + 2)).map (algebraMap ℝ ℂ) =
          C ((|A (m + 1)|⁻¹ : ℝ) : ℂ) *
            ((Q (m + 3)).map (algebraMap ℝ ℂ) +
              C Complex.I * (Q (m + 2)).map (algebraMap ℝ ℂ)) := by
        simp only [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap]; ring
      rw [hfac, eval_mul, eval_C, h0, mul_zero]
  intro n hn
  obtain ⟨σ₁, hσ₁, hPn⟩ := hPQ n hn
  obtain ⟨σ₂, hσ₂, hPn1⟩ := hPQ (n + 1) (by omega)
  rw [hPn, hPn1, strictlyInterlacesSeq_C_mul_iff hσ₁ hσ₂]
  exact strictlyInterlacesSeq_of_closedHalfPlane (hQ_spec n hn).1 (hQ_spec (n + 1) (by omega)).1
    (hQ_spec n hn).2 (hQ_spec (n + 1) (by omega)).2 (hQ_closed n hn)

/-- **Proposition 8.2 (part 1)** (`article4.tex`, lines 1537–1592): if $c \neq 0$,
$A_n \neq 0$ for all $n \ge 1$, and $3/7 < d/c < 1$, then for every $n \ge 1$ the zeros of
$P_n^\Xi$ and $P_{n+1}^\Xi$ strictly interlace. -/
theorem strictlyInterlaces_iterXi_succ (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ n, 1 ≤ n → A n ≠ 0) (hdc : (3 / 7 : ℝ) < d / c ∧ d / c < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictlyInterlacesSeq (iterXi A c d n) (iterXi A c d (n + 1)) :=
  strictlyInterlaces_iter_succ_aux 1 le_rfl (dXi ℝ)
    (fun p ↦ by rw [dXi_eq_aOp_comp_bOp, LinearMap.comp_apply,
      ← complexAOp_map_real, ← complexBOp_map_real])
    isPosLeadRealRooted_dXi natDegree_dXi
    (iterXi A c d) A c d hc hA (iterXi_one A c d) (fun _ hm ↦ iterXi_succ A c d hm)
    ((strictlyInterlaces_iterXi_one_two_iff A d hc (hA 1 le_rfl)).mpr hdc) n hn

/-- **Proposition 8.2 (part 2)** (`article4.tex`, lines 1537–1592): if $c \neq 0$,
$B_n \neq 0$ for all $n \ge 1$, and $1/3 < d/c < 1$, then for every $n \ge 1$ the zeros of
$P_n^\Lambda$ and $P_{n+1}^\Lambda$ strictly interlace. -/
theorem strictlyInterlaces_iterLambda_succ (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ n, 1 ≤ n → B n ≠ 0) (hdc : (1 / 3 : ℝ) < d / c ∧ d / c < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictlyInterlacesSeq (iterLambda B c d n) (iterLambda B c d (n + 1)) :=
  strictlyInterlaces_iter_succ_aux 2 (by omega) (dLambda ℝ)
    (fun p ↦ by rw [dLambda_eq_aOp_comp_bOp, LinearMap.comp_apply,
      ← complexAOp_map_real, ← complexBOp_map_real])
    isPosLeadRealRooted_dLambda natDegree_dLambda
    (iterLambda B c d) B c d hc hB (iterLambda_one B c d) (fun _ hm ↦ iterLambda_succ B c d hm)
    ((strictlyInterlaces_iterLambda_one_two_iff B d hc (hB 1 le_rfl)).mpr hdc) n hn

end Interlacing

/-! ### Section 9: Logarithmic derivative decomposition -/

section LogDerivativeDecomposition

/-- Coefficient $\alpha_n^\Xi = \frac{4n(2n+1)}{3} c$ for $n \ge 2$. -/
noncomputable def alphaXi (n : ℕ) (c : ℝ) : ℝ :=
  4 * (n : ℝ) * (2 * (n : ℝ) + 1) / 3 * c

theorem alphaXi_def (n : ℕ) (c : ℝ) :
    alphaXi n c = 4 * (n : ℝ) * (2 * (n : ℝ) + 1) / 3 * c := rfl

/-- Coefficient $\beta^\Xi = d - \frac{5}{6} c$. -/
noncomputable def betaXi (c d : ℝ) : ℝ := d - 5 / 6 * c

theorem betaXi_def (c d : ℝ) : betaXi c d = d - 5 / 6 * c := rfl

/-- Coefficient $\alpha_n^\Lambda = \frac{(2^{2n+3}-1)(2n+1)(2n+2)}{12(2^{2n+1}-1)} c$. -/
noncomputable def alphaLambda (n : ℕ) (c : ℝ) : ℝ :=
  ((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) /
    (12 * (2 ^ (2 * n + 1) - 1 : ℝ)) * c

theorem alphaLambda_def (n : ℕ) (c : ℝ) :
    alphaLambda n c =
      ((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) /
        (12 * (2 ^ (2 * n + 1) - 1 : ℝ)) * c := rfl

/-- Coefficient $\beta^\Lambda = d - \frac{2}{3} c$. -/
noncomputable def betaLambda (c d : ℝ) : ℝ := d - 2 / 3 * c

theorem betaLambda_def (c d : ℝ) : betaLambda c d = d - 2 / 3 * c := rfl

/-- Auxiliary ratio $R_n^\Xi(z) = \widetilde{\Xi}_{n+1}(z) / \widetilde{\Xi}_n(z)$. -/
noncomputable def ratioXi (n : ℕ) (z : ℂ) : ℂ :=
  ((xiTilde (n + 1)).map (algebraMap ℝ ℂ)).eval z /
    ((xiTilde n).map (algebraMap ℝ ℂ)).eval z

theorem ratioXi_def (n : ℕ) (z : ℂ) :
    ratioXi n z =
      ((xiTilde (n + 1)).map (algebraMap ℝ ℂ)).eval z /
        ((xiTilde n).map (algebraMap ℝ ℂ)).eval z := rfl

/-- Auxiliary ratio $R_n^\Lambda(z) = \widetilde{\Lambda}_{n+1}(z) / \widetilde{\Lambda}_n(z)$. -/
noncomputable def ratioLambda (n : ℕ) (z : ℂ) : ℂ :=
  ((lambdaTilde (n + 1)).map (algebraMap ℝ ℂ)).eval z /
    ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z

theorem ratioLambda_def (n : ℕ) (z : ℂ) :
    ratioLambda n z =
      ((lambdaTilde (n + 1)).map (algebraMap ℝ ℂ)).eval z /
        ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z := rfl

/-- Ratio factorization for $P_n^\Xi(z)$. -/
theorem eval_iterXi_eq_mul_ratio (A : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hXi : ((xiTilde n).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ((iterXi A c d n).map (algebraMap ℝ ℂ)).eval z =
      ((-4 * ∏ k ∈ Finset.Ico 1 n, (A k / aNorm k) : ℝ) : ℂ) *
        ((xiTilde n).map (algebraMap ℝ ℂ)).eval z *
        ((alphaXi n c : ℂ) * ratioXi n z + (betaXi c d : ℂ)) := by
  have hcf := congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval z)
    (closed_form_iterXi A c d hn)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
    eval_mul, eval_add, eval_C, Complex.coe_algebraMap] at hcf
  rw [hcf, ratioXi_def, alphaXi_def, betaXi_def]
  push_cast
  field_simp [hXi]

/-- Ratio factorization for $P_n^\Lambda(z)$. -/
theorem eval_iterLambda_eq_mul_ratio (B : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hLam : ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ((iterLambda B c d n).map (algebraMap ℝ ℂ)).eval z =
      ((-7 * ∏ k ∈ Finset.Ico 1 n, (B k / bNorm k) : ℝ) : ℂ) *
        ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z *
        ((alphaLambda n c : ℂ) * ratioLambda n z + (betaLambda c d : ℂ)) := by
  have hcf := congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval z)
    (closed_form_iterLambda B c d hn)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
    eval_mul, eval_add, eval_C, Complex.coe_algebraMap] at hcf
  rw [hcf, ratioLambda_def, alphaLambda_def, betaLambda_def]
  push_cast
  field_simp [hLam]

private lemma logDeriv_poly_ratio_aux (P_poly f_poly g_poly : ℂ[X]) (C₀ α β : ℂ) (n : ℕ)
    {z : ℂ} (hf0 : f_poly.eval z ≠ 0) (hP0 : P_poly.eval z ≠ 0)
    (hPeval : ∀ w : ℂ, f_poly.eval w ≠ 0 →
      P_poly.eval w = C₀ * f_poly.eval w * (α * (g_poly.eval w / f_poly.eval w) + β)) :
    (1 / (n : ℂ)) * (deriv (fun w : ℂ ↦ P_poly.eval w) z / P_poly.eval z) =
      (1 / (n : ℂ)) * (deriv (fun w : ℂ ↦ f_poly.eval w) z / f_poly.eval z) +
      (1 / (n : ℂ)) * ((α * deriv (fun w ↦ g_poly.eval w / f_poly.eval w) z) /
        (α * (g_poly.eval z / f_poly.eval z) + β)) := by
  let f : ℂ → ℂ := fun w ↦ f_poly.eval w
  let g : ℂ → ℂ := fun w ↦ g_poly.eval w
  let P : ℂ → ℂ := fun w ↦ P_poly.eval w
  have hev : ∀ᶠ w in 𝓝 z, P w = C₀ * f w * (α * (g w / f w) + β) := by
    filter_upwards [f_poly.continuous.continuousAt.eventually_ne hf0] with w hw; exact hPeval w hw
  have hq : HasDerivAt (fun w ↦ α * (g w / f w) + β)
      (α * deriv (fun w ↦ g w / f w) z) z :=
    (((g_poly.differentiableAt (x := z)).div
      (f_poly.differentiableAt (x := z)) hf0).hasDerivAt.const_mul α).add_const β
  have hprod_deriv : HasDerivAt (fun w ↦ C₀ * f w * (α * (g w / f w) + β))
      ((C₀ * deriv f z) * (α * (g z / f z) + β) +
        (C₀ * f z) * (α * deriv (fun w ↦ g w / f w) z)) z :=
    ((f_poly.differentiableAt (x := z)).hasDerivAt.const_mul C₀).mul hq
  have hPz : P z = C₀ * f z * (α * (g z / f z) + β) := hPeval z hf0
  have hC0 : C₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hPz; exact hP0 hPz
  have hden0 : α * (g z / f z) + β ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hPz; exact hP0 hPz
  have hdiv : deriv P z / P z =
      deriv f z / f z + (α * deriv (fun w ↦ g w / f w) z) / (α * (g z / f z) + β) := by
    rw [Filter.EventuallyEq.deriv_eq hev, hprod_deriv.deriv, hPz]
    have hfz : f z ≠ 0 := hf0
    generalize g z / f z = r at hden0 ⊢
    generalize deriv (fun w ↦ g w / f w) z = dr
    generalize deriv f z = df
    generalize f z = fz at hfz ⊢
    field_simp [hC0, hfz, hden0]
  change (1 / (n : ℂ)) * (deriv P z / P z) =
    (1 / (n : ℂ)) * (deriv f z / f z) +
      (1 / (n : ℂ)) * ((α * deriv (fun w ↦ g w / f w) z) / (α * (g z / f z) + β))
  rw [hdiv, mul_add]

/-- Normalized logarithmic derivative decomposition for $P_n^\Xi$. -/
theorem logDeriv_iterXi_eq (A : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hXi : ((xiTilde n).map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hP : ((iterXi A c d n).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    (1 / (n : ℂ)) *
        (deriv (fun w : ℂ ↦ ((iterXi A c d n).map (algebraMap ℝ ℂ)).eval w) z /
          ((iterXi A c d n).map (algebraMap ℝ ℂ)).eval z) =
      (1 / (n : ℂ)) *
        (deriv (fun w : ℂ ↦ ((xiTilde n).map (algebraMap ℝ ℂ)).eval w) z /
          ((xiTilde n).map (algebraMap ℝ ℂ)).eval z) +
      (1 / (n : ℂ)) *
        (((alphaXi n c : ℂ) * deriv (ratioXi n) z) /
          ((alphaXi n c : ℂ) * ratioXi n z + (betaXi c d : ℂ))) :=
  logDeriv_poly_ratio_aux ((iterXi A c d n).map (algebraMap ℝ ℂ))
    ((xiTilde n).map (algebraMap ℝ ℂ)) ((xiTilde (n + 1)).map (algebraMap ℝ ℂ))
    ((-4 * ∏ k ∈ Finset.Ico 1 n, (A k / aNorm k) : ℝ) : ℂ) (alphaXi n c : ℂ) (betaXi c d : ℂ)
    n hXi hP (fun w hw ↦ by simpa [ratioXi_def] using eval_iterXi_eq_mul_ratio A c d hn hw)

/-- Normalized logarithmic derivative decomposition for $P_n^\Lambda$. -/
theorem logDeriv_iterLambda_eq (B : ℕ → ℝ) (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hLam : ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hP : ((iterLambda B c d n).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    (1 / (n : ℂ)) *
        (deriv (fun w : ℂ ↦ ((iterLambda B c d n).map (algebraMap ℝ ℂ)).eval w) z /
          ((iterLambda B c d n).map (algebraMap ℝ ℂ)).eval z) =
      (1 / (n : ℂ)) *
        (deriv (fun w : ℂ ↦ ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval w) z /
          ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z) +
      (1 / (n : ℂ)) *
        (((alphaLambda n c : ℂ) * deriv (ratioLambda n) z) /
          ((alphaLambda n c : ℂ) * ratioLambda n z + (betaLambda c d : ℂ))) :=
  logDeriv_poly_ratio_aux ((iterLambda B c d n).map (algebraMap ℝ ℂ))
    ((lambdaTilde n).map (algebraMap ℝ ℂ)) ((lambdaTilde (n + 1)).map (algebraMap ℝ ℂ))
    ((-7 * ∏ k ∈ Finset.Ico 1 n, (B k / bNorm k) : ℝ) : ℂ)
    (alphaLambda n c : ℂ) (betaLambda c d : ℂ)
    n hLam hP (fun w hw ↦ by simpa [ratioLambda_def] using eval_iterLambda_eq_mul_ratio B c d hn hw)

end LogDerivativeDecomposition

end Papers.arxiv_2604_13117
