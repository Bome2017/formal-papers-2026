module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Papers.arxiv_2607_06578.ZerosAndInterlacing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator Composition and Permutation Symmetry in Section 4

Formalizes the first part of Section 4 (`\label{sec4}`, lines 630–657) of Durán, Pérez, and
Varona: the two-step composition formula (`\eqref{Omegacdab}`), commutation criteria for
`gkpStepOp`, invariance of `gkpSeq` under permutations when `ψ` is constant, and the converse
symmetry characterizations showing that invariance under permutations of `φ` (when `φ` is
non-constant), permutations of `ψ`, or simultaneous permutations of `(φ, ψ)` forces `ψ` to be
constant under Definition 1.2 (`ψ_i ≠ i - 1`).

## Main declarations

* `Papers.«arxiv-2607.06578».gkpStepOp_comp_gkpStepOp`: composition formula `\eqref{Omegacdab}`.
* `Papers.«arxiv-2607.06578».eqref_Omegacdab_counterexample`: counterexample to the missing
  square `(1 - x^2)` in the source's `\eqref{Omegacdab}`.
* `Papers.«arxiv-2607.06578».gkpStepOp_comm_left_iff`,
  `Papers.«arxiv-2607.06578».gkpStepOp_comm_right_iff`,
  `Papers.«arxiv-2607.06578».gkpStepOp_comm_iff`: commutation characterizations.
* `Papers.«arxiv-2607.06578».gkpSeq_eq_of_eq_on`: congruence of `gkpSeq` on `Icc 1 m`.
* `Papers.«arxiv-2607.06578».gkpSeq_swap_succ_eq_iff`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_swap`,
  `Papers.«arxiv-2607.06578».gkpSeq_swap_psi_eq_iff`,
  `Papers.«arxiv-2607.06578».gkpSeq_swap_both_eq_iff`: adjacent transposition identities.
* `Papers.«arxiv-2607.06578».gkpSeq_const_psi_of_perm_phi`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_of_perm_psi`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_of_perm_both`: converse symmetry characterizations
  under Definition 1.2 (`ψ_i ≠ i - 1`).

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 4 (`\label{sec4}`, lines 630–657): `\eqref{Omegacdab}` and permutation symmetry
    characterizations.

## Formalization notes

* In `arXiv:2607.06578v1`, `\eqref{Omegacdab}` (`GKP-pol-para-arxiv.tex:634`) prints
  `(1 - x^2) p''(x)` instead of `(1 - x^2)^2 p''(x)`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section OperatorCompositionAndSymmetry

/-- Composition formula for two normalized GKP step operators (`\eqref{Omegacdab}`):
`Ω(c, d) (Ω(a, b) p) = -2 X (1 - X^2) p' + (1 - X^2)^2 p'' + b (1 - X^2) p +
  (a + c + (b + d) X) (1 - X^2) p' + (c + d X) (a + b X) p`. -/
theorem gkpStepOp_comp_gkpStepOp (a b c d : ℝ) (p : ℝ[X]) :
    gkpStepOp c d (gkpStepOp a b p) =
      -C 2 * X * (1 - X ^ 2) * p.derivative + (1 - X ^ 2) ^ 2 * p.derivative.derivative +
        C b * (1 - X ^ 2) * p + (C (a + c) + C (b + d) * X) * (1 - X ^ 2) * p.derivative +
        (C c + C d * X) * (C a + C b * X) * p := by
  have hC2 : C (2 : ℝ) = (2 : ℝ[X]) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
  simp only [gkpStepOp_def, derivative_mul, derivative_sub, derivative_one,
    derivative_X_pow, derivative_C, derivative_X, map_add]
  push_cast; rw [hC2]; ring

/-- Counterexample refuting the missing exponent `2` on `(1 - X^2)` in `\eqref{Omegacdab}`
(`GKP-pol-para-arxiv.tex:634`): at `a = b = c = d = 0` and `p = X^2`, `Ω(0, 0) (Ω(0, 0) X^2)`
differs from the printed expression with `(1 - X^2) p''` (taking values `66 ≠ 42` at `x = 2`). -/
theorem eqref_Omegacdab_counterexample :
    let p : ℝ[X] := X ^ 2
    gkpStepOp 0 0 (gkpStepOp 0 0 p) ≠
      -C 2 * X * (1 - X ^ 2) * p.derivative + (1 - X ^ 2) * p.derivative.derivative +
        C (0 : ℝ) * (1 - X ^ 2) * p +
        (C (0 + 0 : ℝ) + C (0 + 0 : ℝ) * X) * (1 - X ^ 2) * p.derivative +
        (C (0 : ℝ) + C (0 : ℝ) * X) * (C (0 : ℝ) + C (0 : ℝ) * X) * p := by
  intro p h
  have hev := congrArg (fun f : ℝ[X] ↦ f.eval 2) h
  rw [gkpStepOp_comp_gkpStepOp] at hev
  have hd1 : p.derivative = (2 : ℝ[X]) * X := by simp [p]; ring
  have hd2 : p.derivative.derivative = (2 : ℝ[X]) := by simp [p]; norm_num
  dsimp only [p] at hev
  rw [hd2, hd1] at hev
  simp at hev
  norm_num at hev

private lemma gkpStepOp_comm_left_sub (a b c d : ℝ) (p : ℝ[X]) :
    gkpStepOp c d (gkpStepOp a b p) - gkpStepOp a d (gkpStepOp c b p) =
      -C ((a - c) * (b - d)) * X * p := by
  rw [gkpStepOp_comp_gkpStepOp, gkpStepOp_comp_gkpStepOp]
  have hC2 : C (2 : ℝ) = (2 : ℝ[X]) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
  simp only [map_add, map_mul, map_sub]; rw [hC2]; ring

private lemma gkpStepOp_comm_right_sub (a b c d : ℝ) (p : ℝ[X]) :
    gkpStepOp c d (gkpStepOp a b p) - gkpStepOp c b (gkpStepOp a d p) =
      C (b - d) * ((1 - X ^ 2) + C (c - a) * X) * p := by
  rw [gkpStepOp_comp_gkpStepOp, gkpStepOp_comp_gkpStepOp]
  have hC2 : C (2 : ℝ) = (2 : ℝ[X]) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
  simp only [map_add, map_sub]; rw [hC2]; ring

private lemma one_sub_X_sq_add_C_mul_X_ne_zero (r : ℝ) : (1 - X ^ 2 : ℝ[X]) + C r * X ≠ 0 := by
  intro h
  have hc : ((1 - X ^ 2 : ℝ[X]) + C r * X).coeff 2 = 0 := by rw [h]; simp
  simp only [coeff_add, coeff_sub, coeff_one, coeff_X_pow, coeff_C_mul, coeff_X] at hc
  norm_num at hc

/-- Swapping the first parameters `a` and `c` in `gkpStepOp c d (gkpStepOp a b p)` leaves the
result unchanged for a nonzero polynomial `p` if and only if `(a - c) * (b - d) = 0`. -/
theorem gkpStepOp_comm_left_iff (a b c d : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    gkpStepOp c d (gkpStepOp a b p) = gkpStepOp a d (gkpStepOp c b p) ↔
      (a - c) * (b - d) = 0 := by
  rw [← sub_eq_zero, gkpStepOp_comm_left_sub]
  simp only [mul_eq_zero, neg_eq_zero, C_eq_zero, X_ne_zero, hp, or_false]

/-- Swapping the second parameters `b` and `d` in `gkpStepOp c d (gkpStepOp a b p)` leaves the
result unchanged for a nonzero polynomial `p` if and only if `b = d`. -/
theorem gkpStepOp_comm_right_iff (a b c d : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    gkpStepOp c d (gkpStepOp a b p) = gkpStepOp c b (gkpStepOp a d p) ↔ b = d := by
  rw [← sub_eq_zero, gkpStepOp_comm_right_sub]
  simp only [mul_eq_zero, C_eq_zero, sub_eq_zero, one_sub_X_sq_add_C_mul_X_ne_zero, hp, or_false]

/-- Full commutation `gkpStepOp c d (gkpStepOp a b p) = gkpStepOp a b (gkpStepOp c d p)` for
nonzero `p` holds if and only if `(a - c) * (b - d) = 0 ∧ b = d` (equivalently `b = d`). -/
theorem gkpStepOp_comm_iff (a b c d : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    gkpStepOp c d (gkpStepOp a b p) = gkpStepOp a b (gkpStepOp c d p) ↔
      (a - c) * (b - d) = 0 ∧ b = d := by
  have hsub : gkpStepOp c d (gkpStepOp a b p) - gkpStepOp a b (gkpStepOp c d p) =
      C (b - d) * (1 - X ^ 2) * p := by
    rw [gkpStepOp_comp_gkpStepOp, gkpStepOp_comp_gkpStepOp]
    have hC2 : C (2 : ℝ) = (2 : ℝ[X]) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
    simp only [map_add, map_sub]; rw [hC2]; ring
  have h1x2 : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h
    have hc : (1 - X ^ 2 : ℝ[X]).coeff 2 = 0 := by rw [h]; simp
    simp only [coeff_sub, coeff_one, coeff_X_pow] at hc; norm_num at hc
  rw [← sub_eq_zero, hsub]
  simp only [mul_eq_zero, C_eq_zero, sub_eq_zero, h1x2, hp, or_false]
  exact ⟨fun h ↦ ⟨by simp [h], h⟩, fun h ↦ h.2⟩

/-- Congruence of `gkpSeq` when `φ` and `ψ` agree on `Icc 1 m`. -/
lemma gkpSeq_eq_of_eq_on {φ₁ φ₂ ψ₁ ψ₂ : ℕ → ℝ} {m : ℕ}
    (hφ : ∀ k ∈ Icc 1 m, φ₁ k = φ₂ k) (hψ : ∀ k ∈ Icc 1 m, ψ₁ k = ψ₂ k) :
    gkpSeq φ₁ ψ₁ m = gkpSeq φ₂ ψ₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : ∀ k ∈ Icc 1 m, φ₁ k = φ₂ k := fun k hk ↦ hφ k (Icc_subset_Icc_right (by omega) hk)
    have hm' : ∀ k ∈ Icc 1 m, ψ₁ k = ψ₂ k := fun k hk ↦ hψ k (Icc_subset_Icc_right (by omega) hk)
    simp only [gkpSeq_succ, ih hm hm', hφ (m + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩),
      hψ (m + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)]

/-- For `j ≥ 1`, if `gkpSeq φ ψ (j - 1) ≠ 0`, then swapping `φ j` and `φ (j + 1)` preserves
`gkpSeq φ ψ (j + 1)` if and only if `(φ j - φ (j + 1)) * (ψ j - ψ (j + 1)) = 0`. -/
theorem gkpSeq_swap_succ_eq_iff (φ ψ : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hp : gkpSeq φ ψ (j - 1) ≠ 0) :
    gkpSeq (fun k ↦ φ (Equiv.swap j (j + 1) k)) ψ (j + 1) = gkpSeq φ ψ (j + 1) ↔
      (φ j - φ (j + 1)) * (ψ j - ψ (j + 1)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one] at hp ⊢
  have hm_eq : gkpSeq (fun k ↦ φ (Equiv.swap (m + 1) (m + 2) k)) ψ m = gkpSeq φ ψ m :=
    gkpSeq_eq_of_eq_on (fun k hk ↦ by
      have hk_b := mem_Icc.mp hk
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]) (fun _ _ ↦ rfl)
  rw [show m + 1 + 1 = (m + 1) + 1 by omega, gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp,
    gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp, hm_eq]
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, Nat.add_sub_cancel] at hp ⊢
  rw [show m + 1 + 1 = m + 2 by omega,
    gkpStepOp_comm_left_iff (φ (m + 2)) (ψ (m + 1)) (φ (m + 1)) (ψ (m + 2)) hp]
  rw [← neg_sub (φ (m + 1)) (φ (m + 2)), neg_mul, neg_eq_zero]

/-- When `ψ` is constant (`ψ = fun _ ↦ u`), `gkpSeq φ (fun _ ↦ u) n` is invariant under every
adjacent transposition `Equiv.swap j (j + 1)` (`j ≥ 1`) of `φ` for all `n ≠ j`. -/
theorem gkpSeq_const_psi_swap (φ : ℕ → ℝ) (u : ℝ) {j : ℕ} (hj : 1 ≤ j) {n : ℕ} (hn : n ≠ j) :
    gkpSeq (fun k ↦ φ (Equiv.swap j (j + 1) k)) (fun _ ↦ u) n = gkpSeq φ (fun _ ↦ u) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one] at hn ⊢
  have hlt : gkpSeq (fun i ↦ φ (Equiv.swap (m + 1) (m + 2) i)) (fun _ ↦ u) m =
      gkpSeq φ (fun _ ↦ u) m :=
    gkpSeq_eq_of_eq_on (fun k hk ↦ by
      have hk_b := mem_Icc.mp hk
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]) (fun _ _ ↦ rfl)
  have hstep : gkpSeq (fun i ↦ φ (Equiv.swap (m + 1) (m + 2) i)) (fun _ ↦ u) (m + 2) =
      gkpSeq φ (fun _ ↦ u) (m + 2) := by
    rw [show m + 2 = (m + 1) + 1 by omega, gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp,
      gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp, hlt]
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
    rw [← sub_eq_zero, gkpStepOp_comm_left_sub, sub_self, mul_zero, map_zero, neg_zero, zero_mul,
      zero_mul]
  rcases lt_trichotomy n (m + 1) with h1 | rfl | h3
  · exact gkpSeq_eq_of_eq_on (fun k hk ↦ by
      have hk_b := mem_Icc.mp hk
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]) (fun _ _ ↦ rfl)
  · exact absurd rfl hn
  · obtain ⟨d, rfl⟩ : ∃ d, n = m + 2 + d := ⟨n - (m + 2), by omega⟩
    clear hn h3
    induction d with
    | zero => exact hstep
    | succ d ih =>
      rw [← add_assoc, gkpSeq_succ, gkpSeq_succ,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ih]

/-- For `j ≥ 1`, if `gkpSeq φ ψ (j - 1) ≠ 0`, then swapping `ψ j` and `ψ (j + 1)` preserves
`gkpSeq φ ψ (j + 1)` if and only if `ψ j = ψ (j + 1)`. -/
theorem gkpSeq_swap_psi_eq_iff (φ ψ : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hp : gkpSeq φ ψ (j - 1) ≠ 0) :
    gkpSeq φ (fun k ↦ ψ (Equiv.swap j (j + 1) k)) (j + 1) = gkpSeq φ ψ (j + 1) ↔
      ψ j = ψ (j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one] at hp ⊢
  have hm_eq : gkpSeq φ (fun k ↦ ψ (Equiv.swap (m + 1) (m + 2) k)) m = gkpSeq φ ψ m :=
    gkpSeq_eq_of_eq_on (fun _ _ ↦ rfl) (fun k hk ↦ by
      have hk_b := mem_Icc.mp hk
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
  rw [show m + 1 + 1 = (m + 1) + 1 by omega, gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp,
    gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp, hm_eq]
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, Nat.add_sub_cancel] at hp ⊢
  rw [show m + 1 + 1 = m + 2 by omega,
    gkpStepOp_comm_right_iff (φ (m + 1)) (ψ (m + 2)) (φ (m + 2)) (ψ (m + 1)) hp]
  exact eq_comm

/-- For `j ≥ 1`, if `gkpSeq φ ψ (j - 1) ≠ 0`, then jointly swapping `(φ j, ψ j)` and
`(φ (j + 1), ψ (j + 1))` preserves `gkpSeq φ ψ (j + 1)` if and only if `ψ j = ψ (j + 1)`. -/
theorem gkpSeq_swap_both_eq_iff (φ ψ : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hp : gkpSeq φ ψ (j - 1) ≠ 0) :
    gkpSeq (fun k ↦ φ (Equiv.swap j (j + 1) k))
        (fun k ↦ ψ (Equiv.swap j (j + 1) k)) (j + 1) =
      gkpSeq φ ψ (j + 1) ↔ ψ j = ψ (j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one] at hp ⊢
  have hm_eq : gkpSeq (fun k ↦ φ (Equiv.swap (m + 1) (m + 2) k))
      (fun k ↦ ψ (Equiv.swap (m + 1) (m + 2) k)) m = gkpSeq φ ψ m :=
    gkpSeq_eq_of_eq_on
      (fun k hk ↦ by
        have := (mem_Icc.mp hk).2; rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
      (fun k hk ↦ by
        have := (mem_Icc.mp hk).2; rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
  rw [show m + 1 + 1 = (m + 1) + 1 by omega, gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp,
    gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp, hm_eq]
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, Nat.add_sub_cancel] at hp ⊢
  rw [show m + 1 + 1 = m + 2 by omega,
    gkpStepOp_comm_iff (φ (m + 2)) (ψ (m + 2)) (φ (m + 1)) (ψ (m + 1)) hp]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨by simp [h], h.symm⟩⟩

private lemma gkpSeq_ne_zero_of_def12 (φ ψ : ℕ → ℝ)
    (hψ : ∀ i ≥ 1, ψ i ≠ (i : ℝ) - 1) (m : ℕ) :
    gkpSeq φ ψ m ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [gkpSeq_zero]
  · intro hz
    have hdeg := natDegree_gkpSeq (φ := φ) (ψ := ψ) (n := m) fun k hk ↦
      hψ k (mem_Icc.mp hk).1
    rw [hz, natDegree_zero] at hdeg
    exact hm hdeg.symm

private lemma gkpStepOp_linear_sub (a b : ℝ) (p q : ℝ[X]) :
    gkpStepOp a b p - gkpStepOp a b q = gkpStepOp a b (p - q) := by
  simp only [gkpStepOp_def, derivative_sub]; ring

/-- Converse symmetry characterization (Section 4): if `φ` is not constant on `{i ≥ 1}`, `ψ`
satisfies Definition 1.2 (`ψ i ≠ i - 1` for all `i ≥ 1`), and `gkpSeq φ ψ n` is invariant under
permutations of `Icc 1 n` acting on `φ` for all `n`, then `ψ` is constant on `{i ≥ 1}`. -/
theorem gkpSeq_const_psi_of_perm_phi {φ ψ : ℕ → ℝ} (hφ : ¬ ∀ i ≥ 1, φ i = φ 1)
    (hψ : ∀ i ≥ 1, ψ i ≠ (i : ℝ) - 1)
    (hinv : ∀ (n : ℕ) (σ : Equiv.Perm ℕ), (∀ k, k ∉ Icc 1 n → σ k = k) →
      gkpSeq (fun k ↦ φ (σ k)) ψ n = gkpSeq φ ψ n) :
    ∀ i ≥ 1, ψ i = ψ 1 := by
  classical
  have hex : ∃ i, 2 ≤ i ∧ φ i ≠ φ 1 := by
    by_contra hnone
    push Not at hnone
    exact hφ fun i hi ↦ by
      rcases eq_or_lt_of_le hi with rfl | hgt
      · rfl
      · exact hnone i hgt
  let a := Nat.find hex
  have ha_spec : 2 ≤ a ∧ φ a ≠ φ 1 := Nat.find_spec hex
  have ha2 : 2 ≤ a := ha_spec.1
  have hane : φ a ≠ φ 1 := ha_spec.2
  have ha_min : ∀ i, 1 ≤ i → i < a → φ i = φ 1 := fun i hi1 hia ↦ by
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rfl
    · by_contra hne
      exact Nat.find_min hex hia ⟨hi2, hne⟩
  have hge_step : ∀ j ≥ a - 1, ψ j = ψ (j + 1) := fun j hj ↦ by
    have hj1 : 1 ≤ j := by omega
    set n := j + 1
    let τ₁ := Equiv.swap 1 j; let a' := τ₁ a; let τ₂ := Equiv.swap a' (j + 1)
    let σ := τ₂.trans τ₁; let σ' := (Equiv.swap j (j + 1)).trans σ
    have ha'_ne_j : a' ≠ j := fun h ↦ (by omega : a ≠ 1) (τ₁.injective (by simp [a', τ₁, h]))
    have hσ_j : σ j = 1 := by
      simp only [σ, Equiv.trans_apply, τ₂, Equiv.swap_apply_of_ne_of_ne ha'_ne_j.symm
        (by omega : j ≠ j + 1), τ₁, Equiv.swap_apply_right]
    have hσ_j1 : σ (j + 1) = a := by simp [σ, τ₂, a', τ₁]
    have ha'_mem : a' ∈ Icc 1 n := by
      rw [mem_Icc]; dsimp only [a', τ₁]; rw [Equiv.swap_apply_def]; split_ifs <;> omega
    have hσ_fix : ∀ k, k ∉ Icc 1 n → σ k = k := fun k hk ↦ by
      have hk_ne : ∀ x ∈ Icc 1 n, k ≠ x := fun x hx h ↦ hk (h ▸ hx)
      have hτ₂ : τ₂ k = k := Equiv.swap_apply_of_ne_of_ne (hk_ne _ ha'_mem)
        (hk_ne _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      have hτ₁ : τ₁ k = k := Equiv.swap_apply_of_ne_of_ne
        (hk_ne _ (mem_Icc.mpr ⟨by omega, by omega⟩))
        (hk_ne _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      change τ₁ (τ₂ k) = k; rw [hτ₂, hτ₁]
    have hσ'_fix : ∀ k, k ∉ Icc 1 n → σ' k = k := fun k hk ↦ by
      have hk_ne : ∀ x ∈ Icc 1 n, k ≠ x := fun x hx h ↦ hk (h ▸ hx)
      have hsw : Equiv.swap j (j + 1) k = k := Equiv.swap_apply_of_ne_of_ne
        (hk_ne _ (mem_Icc.mpr ⟨by omega, by omega⟩))
        (hk_ne _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      change σ (Equiv.swap j (j + 1) k) = k; rw [hsw, hσ_fix k hk]
    have hj1_eq : gkpSeq (fun k ↦ φ (σ' k)) ψ (j + 1) = gkpSeq (fun k ↦ φ (σ k)) ψ (j + 1) :=
      (hinv n σ' hσ'_fix).trans (hinv n σ hσ_fix).symm
    have hne_jm1 : gkpSeq (fun k ↦ φ (σ k)) ψ (j - 1) ≠ 0 :=
      gkpSeq_ne_zero_of_def12 (fun k ↦ φ (σ k)) ψ hψ (j - 1)
    have hiff := (gkpSeq_swap_succ_eq_iff (fun k ↦ φ (σ k)) ψ hj1 hne_jm1).mp hj1_eq
    rw [hσ_j, hσ_j1, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hiff
    exact hiff.resolve_left hane.symm
  have hge_const : ∀ j ≥ a - 1, ψ j = ψ a := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    clear hj
    induction m with
    | zero =>
      rw [zero_add]
      calc ψ (a - 1) = ψ ((a - 1) + 1) := hge_step (a - 1) le_rfl
        _ = ψ a := by rw [Nat.sub_add_cancel (by omega)]
    | succ m ih =>
      rw [show m + 1 + (a - 1) = m + (a - 1) + 1 by omega]
      exact (hge_step (m + (a - 1)) (by omega)).symm.trans ih
  have hlt_const : ∀ d : ℕ, ∀ k : ℕ, 1 ≤ k → k < a - 1 → a - 1 - k ≤ d → ψ k = ψ a := by
    intro d
    induction d with
    | zero => intro k _ hka hle; omega
    | succ d ih =>
      intro k hk1 hka hle
      by_cases hle' : a - 1 - k ≤ d
      · exact ih k hk1 hka hle'
      · have hψ_ge_k : ∀ s : ℕ, k + 1 ≤ s → ψ s = ψ a := fun s hs ↦ by
          rcases lt_or_ge s (a - 1) with hlt | hge
          · exact ih s (by omega) hlt (by omega)
          · exact hge_const s hge
        have hψ_succ : ψ (k + 1) = ψ a := hψ_ge_k (k + 1) le_rfl
        by_contra hne_a
        have hne_succ : ψ k ≠ ψ (k + 1) := fun h ↦ hne_a (h.trans hψ_succ)
        let σ₁ := Equiv.swap k a
        let σ₂ := Equiv.swap (k + 1) a
        have hσ₁_fix : ∀ x, x ∉ Icc 1 a → σ₁ x = x := fun x hx ↦ by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        have hσ₂_fix : ∀ x, x ∉ Icc 1 a → σ₂ x = x := fun x hx ↦ by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        have ha_eq : gkpSeq (fun x ↦ φ (σ₁ x)) ψ a = gkpSeq (fun x ↦ φ (σ₂ x)) ψ a :=
          (hinv a σ₁ hσ₁_fix).trans (hinv a σ₂ hσ₂_fix).symm
        let Δ : ℕ → ℝ[X] := fun r ↦ gkpSeq (fun x ↦ φ (σ₁ x)) ψ r - gkpSeq (fun x ↦ φ (σ₂ x)) ψ r
        have hkm1_eq : gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1) =
            gkpSeq (fun x ↦ φ (σ₂ x)) ψ (k - 1) := by
          refine gkpSeq_eq_of_eq_on (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
          have hxb := mem_Icc.mp hx
          have hx1 : σ₁ x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
          have hx2 : σ₂ x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
          rw [hx1, hx2]
        have hΔk1 : Δ (k + 1) =
            -C ((φ a - φ 1) * (ψ k - ψ (k + 1))) * X * gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1) := by
          dsimp only [Δ]
          have hk_step1 : gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k + 1) =
              gkpStepOp (φ 1) (ψ (k + 1))
                (gkpStepOp (φ a) (ψ k) (gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1))) := by
            have hk_eq' : k = (k - 1) + 1 := by omega
            have h1 := gkpSeq_succ_eq_gkpStepOp (fun x ↦ φ (σ₁ x)) ψ k
            have h2 := gkpSeq_succ_eq_gkpStepOp (fun x ↦ φ (σ₁ x)) ψ (k - 1)
            rw [← hk_eq'] at h2
            rw [h1, h2]
            have hφ1 : φ (σ₁ (k + 1)) = φ 1 := by
              rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
              exact ha_min (k + 1) (by omega) (by omega)
            have hφa : φ (σ₁ k) = φ a := by simp [σ₁]
            rw [hφ1, hφa]
          have hk_step2 : gkpSeq (fun x ↦ φ (σ₂ x)) ψ (k + 1) =
              gkpStepOp (φ a) (ψ (k + 1))
                (gkpStepOp (φ 1) (ψ k) (gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1))) := by
            have hk_eq' : k = (k - 1) + 1 := by omega
            have h1 := gkpSeq_succ_eq_gkpStepOp (fun x ↦ φ (σ₂ x)) ψ k
            have h2 := gkpSeq_succ_eq_gkpStepOp (fun x ↦ φ (σ₂ x)) ψ (k - 1)
            rw [← hk_eq'] at h2
            rw [h1, h2, hkm1_eq]
            have hφa : φ (σ₂ (k + 1)) = φ a := by simp [σ₂]
            have hφ1 : φ (σ₂ k) = φ 1 := by
              rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
              exact ha_min k hk1 (by omega)
            rw [hφa, hφ1]
          rw [hk_step1, hk_step2]
          exact gkpStepOp_comm_left_sub (φ a) (ψ k) (φ 1) (ψ (k + 1)) _
        have hkm1_ne : gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1) ≠ 0 :=
          gkpSeq_ne_zero_of_def12 (fun x ↦ φ (σ₁ x)) ψ hψ (k - 1)
        have hkm1_deg : (gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1)).natDegree = k - 1 := by
          rcases eq_or_ne (k - 1) 0 with hk0 | hk0
          · rw [hk0, gkpSeq_zero, natDegree_one]
          · exact natDegree_gkpSeq (fun i hi ↦ hψ i (mem_Icc.mp hi).1)
        have hΔ_base : Δ (k + 1) ≠ 0 ∧ (Δ (k + 1)).natDegree = k := by
          have hc_ne : -((φ a - φ 1) * (ψ k - ψ (k + 1))) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hane) (sub_ne_zero.mpr hne_succ))
          have hΔk1' : Δ (k + 1) =
              (C (-((φ a - φ 1) * (ψ k - ψ (k + 1)))) * X) *
                gkpSeq (fun x ↦ φ (σ₁ x)) ψ (k - 1) := by
            rw [hΔk1]
            simp only [map_neg, neg_mul]
          rw [hΔk1']
          have hne_CX : C (-((φ a - φ 1) * (ψ k - ψ (k + 1)))) * X ≠ 0 :=
            mul_ne_zero (C_ne_zero.mpr hc_ne) X_ne_zero
          refine ⟨mul_ne_zero hne_CX hkm1_ne, ?_⟩
          rw [natDegree_mul hne_CX hkm1_ne, natDegree_C_mul_X _ hc_ne, hkm1_deg]
          omega
        have hΔ_prop : ∀ r : ℕ, k + 1 ≤ r → r ≤ a → Δ r ≠ 0 ∧ (Δ r).natDegree = r - 1 := by
          intro r hr1 hra
          induction r, hr1 using Nat.le_induction with
          | base => simpa [Nat.add_sub_cancel] using hΔ_base
          | succ r hr_ge ih_r =>
            obtain ⟨ih_ne, ih_deg⟩ := ih_r (by omega)
            have hr1_mem : r + 1 ≤ a := hra
            have hφ_eq1 : φ (σ₁ (r + 1)) = φ 1 := by
              by_cases hra' : r + 1 = a
              · rw [hra', show σ₁ a = k by simp [σ₁]]; exact ha_min k hk1 (by omega)
              · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
                exact ha_min (r + 1) (by omega) (by omega)
            have hφ_eq2 : φ (σ₂ (r + 1)) = φ 1 := by
              by_cases hra' : r + 1 = a
              · rw [hra', show σ₂ a = k + 1 by simp [σ₂]]
                exact ha_min (k + 1) (by omega) (by omega)
              · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
                exact ha_min (r + 1) (by omega) (by omega)
            have hΔ_step : Δ (r + 1) = gkpStepOp (φ 1) (ψ (r + 1)) (Δ r) := by
              dsimp only [Δ]
              rw [gkpSeq_succ_eq_gkpStepOp, gkpSeq_succ_eq_gkpStepOp, hφ_eq1, hφ_eq2,
                gkpStepOp_linear_sub]
            have hψ_ne : ψ (r + 1) ≠ ((Δ r).natDegree : ℝ) := by
              have hr_ge1 : 1 ≤ r := by omega
              have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 :=
                eq_sub_of_add_eq (by exact_mod_cast Nat.sub_add_cancel hr_ge1)
              rw [ih_deg, hcast, (hψ_ge_k (r + 1) (by omega)).trans (hψ_ge_k r hr_ge).symm]
              exact hψ r hr_ge1
            have hdeg_step : (Δ (r + 1)).natDegree = (Δ r).natDegree + 1 := by
              rw [hΔ_step]
              exact natDegree_gkpStepOp_of_ne ih_ne hψ_ne
            have hne_step : Δ (r + 1) ≠ 0 := by
              intro hz
              have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff ((Δ r).natDegree + 1)) hz
              rw [hΔ_step, coeff_gkpStepOp_succ, coeff_zero, mul_eq_zero, sub_eq_zero] at hcoeff
              exact hcoeff.elim hψ_ne (leadingCoeff_ne_zero.mpr ih_ne)
            exact ⟨hne_step, by rw [hdeg_step, ih_deg]; omega⟩
        have hΔa_ne : Δ a ≠ 0 := (hΔ_prop a (by omega) le_rfl).1
        exact hΔa_ne (sub_eq_zero.mpr ha_eq)
  intro i hi
  have hia : ψ i = ψ a := by
    rcases lt_or_ge i (a - 1) with hlt | hge
    · exact hlt_const (a - 1) i hi hlt (by omega)
    · exact hge_const i hge
  have h1a : ψ 1 = ψ a := by
    rcases lt_or_ge 1 (a - 1) with hlt | hge
    · exact hlt_const (a - 1) 1 le_rfl hlt (by omega)
    · exact hge_const 1 hge
  exact hia.trans h1a.symm

/-- Converse symmetry characterization under permutations of `ψ` (Section 4): if `ψ` satisfies
Definition 1.2 (`ψ i ≠ i - 1` for all `i ≥ 1`) and `gkpSeq φ ψ n` is invariant under
permutations of `Icc 1 n` acting on `ψ` for all `n`, then `ψ` is constant on `{i ≥ 1}`. -/
theorem gkpSeq_const_psi_of_perm_psi {φ ψ : ℕ → ℝ} (hψ : ∀ i ≥ 1, ψ i ≠ (i : ℝ) - 1)
    (hinv : ∀ (n : ℕ) (σ : Equiv.Perm ℕ), (∀ k, k ∉ Icc 1 n → σ k = k) →
      gkpSeq φ (fun k ↦ ψ (σ k)) n = gkpSeq φ ψ n) :
    ∀ i ≥ 1, ψ i = ψ 1 := by
  have hstep : ∀ j ≥ 1, ψ j = ψ (j + 1) := fun j hj ↦ by
    let σ := Equiv.swap j (j + 1)
    have hσ_fix : ∀ k, k ∉ Icc 1 (j + 1) → σ k = k := fun k hk ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hk
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have hne := gkpSeq_ne_zero_of_def12 φ ψ hψ (j - 1)
    exact (gkpSeq_swap_psi_eq_iff φ ψ hj hne).mp (hinv (j + 1) σ hσ_fix)
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction m with
  | zero => rfl
  | succ m ih => exact (hstep (m + 1) (by omega)).symm.trans (ih (by omega))

/-- Converse symmetry characterization under simultaneous permutations of `(φ, ψ)` (Section 4):
if `ψ` satisfies Definition 1.2 (`ψ i ≠ i - 1` for all `i ≥ 1`) and `gkpSeq φ ψ n` is invariant
under simultaneous permutations of `Icc 1 n` acting on `(φ, ψ)` for all `n`, then `ψ` is constant
on `{i ≥ 1}`. -/
theorem gkpSeq_const_psi_of_perm_both {φ ψ : ℕ → ℝ} (hψ : ∀ i ≥ 1, ψ i ≠ (i : ℝ) - 1)
    (hinv : ∀ (n : ℕ) (σ : Equiv.Perm ℕ), (∀ k, k ∉ Icc 1 n → σ k = k) →
      gkpSeq (fun k ↦ φ (σ k)) (fun k ↦ ψ (σ k)) n = gkpSeq φ ψ n) :
    ∀ i ≥ 1, ψ i = ψ 1 := by
  have hstep : ∀ j ≥ 1, ψ j = ψ (j + 1) := fun j hj ↦ by
    let σ := Equiv.swap j (j + 1)
    have hσ_fix : ∀ k, k ∉ Icc 1 (j + 1) → σ k = k := fun k hk ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hk
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have hne := gkpSeq_ne_zero_of_def12 φ ψ hψ (j - 1)
    exact (gkpSeq_swap_both_eq_iff φ ψ hj hne).mp (hinv (j + 1) σ hσ_fix)
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction m with
  | zero => rfl
  | succ m ih => exact (hstep (m + 1) (by omega)).symm.trans (ih (by omega))

end OperatorCompositionAndSymmetry

end Papers.arxiv_2607_06578
