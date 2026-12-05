module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Lewko, "A Fourier-Free
   Density-Increment Proof of Roth's Theorem", arXiv:2605.19310,
   https://arxiv.org/abs/2605.19310v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_19310.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trilinear Energy Bounds (arXiv:2605.19310)

This module proves the fourth-power correlation-energy bounds on the trilinear 3-AP counting
operator `trilinearOp` (`lem:lambda-energy`), the trilinear discrepancy inequality
(`lem:trilinear-discrepancy`), and the correlation energy lower bound `corrEnergy_balancedFn_ge`
for three-term progression-free subsets of `{0, ..., N - 1}` (`lem:energy`).

## Main declarations

* `abs_trilinearOp_pow_four_le_left`, `abs_trilinearOp_pow_four_le_mid`,
  `abs_trilinearOp_pow_four_le_right`, `abs_trilinearOp_pow_four_le_min_corrEnergy`:
  fourth-power bounds on `|trilinearOp g₁ g₂ g₃|` in terms of `corrEnergy`.
* `abs_trilinearOp_cube_sub_pow_four_le`: discrepancy bound for
  `|trilinearOp u u u - trilinearOp v v v| ^ 4`.
* `corrEnergy_balancedFn_ge`: lower bound on `corrEnergy (balancedFn N m A)` for
  `ThreeAPFree` sets `A ⊆ Finset.range N`.

## Source correspondence

* Section 4 (`lem:lambda-energy`, `lem:trilinear-discrepancy`, `lem:energy`),
  `main_3.tex:145-242` of `arXiv:2605.19310`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_19310

open Finset
open scoped BigOperators

section TrilinearEnergyBounds

private theorem abs_shifted_trilinear_pow_four_le {m : ℕ} [Fact m.Prime]
    (F h₁ h₂ : ZMod m → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hh₁ : ∀ x, |h₁ x| ≤ B) (hh₂ : ∀ x, |h₂ x| ≤ B)
    {a b : ZMod m} (ha : a ≠ 0) (hb : b ≠ 0) :
    |∑ y : ZMod m, ∑ r : ZMod m, F y * h₁ (y + a * r) * h₂ (y + b * r)| ^ 4 ≤
      B ^ 8 * (m : ℝ) ^ 5 * corrEnergy F := by
  let lam : ZMod m := b * a⁻¹
  have hlam : lam ≠ 0 := mul_ne_zero hb (inv_ne_zero ha)
  let T : ℝ := ∑ y : ZMod m, ∑ r : ZMod m, F y * h₁ (y + a * r) * h₂ (y + b * r)
  let S : ZMod m → ℝ := fun u ↦ ∑ y : ZMod m, F y * h₂ ((1 - lam) * y + lam * u)
  have hT_reind :
      T = ∑ y : ZMod m, ∑ u : ZMod m, F y * h₁ u * h₂ ((1 - lam) * y + lam * u) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft y)) _ _ fun r ↦ ?_
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addLeft]
    have harg : y + b * r = (1 - lam) * y + lam * (y + a * r) := by
      dsimp only [lam]
      calc y + b * r = y + (b * a⁻¹) * (a * r) := by
            rw [mul_assoc, inv_mul_cancel_left₀ ha]
        _ = (1 - b * a⁻¹) * y + (b * a⁻¹) * (y + a * r) := by ring
    rw [harg]
  have hT_eq : T = ∑ u : ZMod m, h₁ u * S u := by
    rw [hT_reind, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m)) h₁ S
  rw [← hT_eq] at hcs1
  have hh₁_sq : ∑ u : ZMod m, h₁ u ^ 2 ≤ (m : ℝ) * B ^ 2 := by
    calc ∑ u : ZMod m, h₁ u ^ 2
        ≤ ∑ _u : ZMod m, B ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [← sq_abs (h₁ u)]
          exact sq_le_sq' (by linarith [hh₁ u, abs_nonneg (h₁ u)]) (hh₁ u)
      _ = (m : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hS_nn : 0 ≤ ∑ u : ZMod m, S u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT_sq : T ^ 2 ≤ (m : ℝ) * B ^ 2 * ∑ u : ZMod m, S u ^ 2 :=
    hcs1.trans (mul_le_mul_of_nonneg_right hh₁_sq hS_nn)
  let K : ZMod m → ℝ := fun t ↦ corrFn h₂ ((1 - lam) * t)
  have hS_expand : ∑ u : ZMod m, S u ^ 2 = ∑ t : ZMod m, corrFn F t * K t := by
    calc ∑ u : ZMod m, S u ^ 2
        = ∑ u : ZMod m, ∑ y : ZMod m, ∑ y' : ZMod m,
            F y * F y' * (h₂ ((1 - lam) * y + lam * u) * h₂ ((1 - lam) * y' + lam * u)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
      _ = ∑ y : ZMod m, ∑ u : ZMod m, ∑ y' : ZMod m,
            F y * F y' * (h₂ ((1 - lam) * y + lam * u) * h₂ ((1 - lam) * y' + lam * u)) :=
          Finset.sum_comm
      _ = ∑ y : ZMod m, ∑ y' : ZMod m, ∑ u : ZMod m,
            F y * F y' * (h₂ ((1 - lam) * y + lam * u) * h₂ ((1 - lam) * y' + lam * u)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ y : ZMod m, ∑ t : ZMod m, ∑ z : ZMod m,
            F y * F (y + t) * (h₂ z * h₂ (z + (1 - lam) * t)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun t ↦ ?_).symm
          let e_z : ZMod m ≃ ZMod m :=
            (Equiv.mulLeft₀ lam hlam).trans (Equiv.addLeft ((1 - lam) * y))
          refine (Fintype.sum_equiv e_z _ _ fun u ↦ ?_).symm
          simp only [e_z, Equiv.coe_addLeft, Equiv.trans_apply, Equiv.mulLeft₀_apply]
          have harg : (1 - lam) * (y + t) + lam * u =
              ((1 - lam) * y + lam * u) + (1 - lam) * t := by ring
          rw [harg]
      _ = ∑ t : ZMod m, ∑ y : ZMod m, ∑ z : ZMod m,
            F y * F (y + t) * (h₂ z * h₂ (z + (1 - lam) * t)) := Finset.sum_comm
      _ = ∑ t : ZMod m, corrFn F t * K t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [corrFn_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [K]
          rw [corrFn_apply, Finset.mul_sum]
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m)) (corrFn F) K
  rw [← hS_expand] at hcs2
  have hK_le : ∀ t : ZMod m, |K t| ≤ (m : ℝ) * B ^ 2 := by
    intro t
    have h1 : |K t| ≤ corrFn h₂ 0 := abs_corrFn_le_corrFn_zero h₂ ((1 - lam) * t)
    have h2 : corrFn h₂ 0 ≤ (m : ℝ) * B ^ 2 := by
      rw [corrFn_zero]
      calc ∑ x : ZMod m, h₂ x ^ 2
          ≤ ∑ _x : ZMod m, B ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [← sq_abs (h₂ x)]
            exact sq_le_sq' (by linarith [hh₂ x, abs_nonneg (h₂ x)]) (hh₂ x)
        _ = (m : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact h1.trans h2
  have hK_sq : ∑ t : ZMod m, K t ^ 2 ≤ (m : ℝ) ^ 3 * B ^ 4 := by
    calc ∑ t : ZMod m, K t ^ 2
        ≤ ∑ _t : ZMod m, ((m : ℝ) * B ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [← sq_abs (K t)]
          exact sq_le_sq' (by linarith [hK_le t, abs_nonneg (K t)]) (hK_le t)
      _ = (m : ℝ) ^ 3 * B ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have hS_sq_le : (∑ u : ZMod m, S u ^ 2) ^ 2 ≤ corrEnergy F * ((m : ℝ) ^ 3 * B ^ 4) := by
    rw [← corrEnergy_apply] at hcs2
    exact hcs2.trans (mul_le_mul_of_nonneg_left hK_sq (corrEnergy_nonneg F))
  change |T| ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy F
  calc |T| ^ 4 = (|T| ^ 2) ^ 2 := by ring
    _ = (T ^ 2) ^ 2 := by rw [sq_abs]
    _ ≤ ((m : ℝ) * B ^ 2 * ∑ u : ZMod m, S u ^ 2) ^ 2 :=
        sq_le_sq' (by linarith [sq_nonneg T]) hT_sq
    _ = (m : ℝ) ^ 2 * B ^ 4 * (∑ u : ZMod m, S u ^ 2) ^ 2 := by ring
    _ ≤ (m : ℝ) ^ 2 * B ^ 4 * (corrEnergy F * ((m : ℝ) ^ 3 * B ^ 4)) := by gcongr
    _ = B ^ 8 * (m : ℝ) ^ 5 * corrEnergy F := by ring

private theorem two_ne_zero_zmod {m : ℕ} [Fact m.Prime] (hm : 2 < m) : (2 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h)
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem trilinearOp_zmod_two (g₁ g₂ g₃ : ZMod 2 → ℝ) :
    trilinearOp g₁ g₂ g₃ = (g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1) * (g₂ 0 + g₂ 1) := by
  rw [trilinearOp_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h_pt : ∀ x r : ZMod 2, g₁ x * g₂ (x + r) * g₃ (x + 2 * r) =
      (g₁ x * g₃ x) * g₂ (x + r) := fun x r ↦ by
    rw [h2, zero_mul, add_zero]
    ring
  simp_rw [h_pt, ← Finset.mul_sum]
  have h_in : ∀ x : ZMod 2, ∑ r : ZMod 2, g₂ (x + r) = g₂ 0 + g₂ 1 := by
    intro x
    calc ∑ r : ZMod 2, g₂ (x + r)
        = ∑ z : ZMod 2, g₂ z := Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      _ = g₂ 0 + g₂ 1 := sum_zmod_two g₂
  simp_rw [h_in, ← Finset.sum_mul]
  rw [sum_zmod_two (fun x ↦ g₁ x * g₃ x)]

private theorem corrEnergy_zmod_two (g : ZMod 2 → ℝ) :
    corrEnergy g = (g 0 ^ 2 + g 1 ^ 2) ^ 2 + (2 * g 0 * g 1) ^ 2 := by
  rw [corrEnergy_apply, sum_zmod_two]
  simp only [corrFn_apply, sum_zmod_two]
  have h00 : (0 : ZMod 2) + 0 = 0 := by decide
  have h10 : (1 : ZMod 2) + 0 = 1 := by decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h00, h10, h01, h11]
  ring

private theorem abs_add_pow_four_le_two_mul_corrEnergy (g : ZMod 2 → ℝ) :
    (|g 0| + |g 1|) ^ 4 ≤ 2 * corrEnergy g := by
  rw [corrEnergy_zmod_two]
  have h0 : |g 0| ^ 2 = g 0 ^ 2 := sq_abs (g 0)
  have h1 : |g 1| ^ 2 = g 1 ^ 2 := sq_abs (g 1)
  have hid : (|g 0| + |g 1|) ^ 4 + ((|g 0| - |g 1|) ^ 2) ^ 2 =
      2 * ((|g 0| ^ 2 + |g 1| ^ 2) ^ 2 + 4 * |g 0| ^ 2 * |g 1| ^ 2) := by ring
  have hrhs : 2 * ((|g 0| ^ 2 + |g 1| ^ 2) ^ 2 + 4 * |g 0| ^ 2 * |g 1| ^ 2) =
      2 * ((g 0 ^ 2 + g 1 ^ 2) ^ 2 + (2 * g 0 * g 1) ^ 2) := by
    rw [h0, h1]
    ring
  linarith [sq_nonneg ((|g 0| - |g 1|) ^ 2)]

private theorem abs_trilinearOp_zmod_two_of_le (g₁ g₂ g₃ : ZMod 2 → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (h_bd : |trilinearOp g₁ g₂ g₃| ≤ 2 * B ^ 2 * (|g₁ 0| + |g₁ 1|)) :
    |trilinearOp g₁ g₂ g₃| ^ 4 ≤ B ^ 8 * (2 : ℝ) ^ 5 * corrEnergy g₁ := by
  have hpow : |trilinearOp g₁ g₂ g₃| ^ 4 ≤ (2 * B ^ 2 * (|g₁ 0| + |g₁ 1|)) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) h_bd 4
  have hce := abs_add_pow_four_le_two_mul_corrEnergy g₁
  have hB8 : 0 ≤ B ^ 8 := pow_nonneg hB 8
  calc |trilinearOp g₁ g₂ g₃| ^ 4
      ≤ 16 * B ^ 8 * (|g₁ 0| + |g₁ 1|) ^ 4 := by
        calc |trilinearOp g₁ g₂ g₃| ^ 4
            ≤ (2 * B ^ 2 * (|g₁ 0| + |g₁ 1|)) ^ 4 := hpow
          _ = 16 * B ^ 8 * (|g₁ 0| + |g₁ 1|) ^ 4 := by ring
    _ ≤ 16 * B ^ 8 * (2 * corrEnergy g₁) := by gcongr
    _ = B ^ 8 * (2 : ℝ) ^ 5 * corrEnergy g₁ := by ring

/-- Fourth-power energy bound on `trilinearOp` in the first slot (`lem:lambda-energy`). -/
theorem abs_trilinearOp_pow_four_le_left {m : ℕ} [Fact m.Prime]
    {g₁ g₂ g₃ : ZMod m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg₂ : ∀ x, |g₂ x| ≤ B) (hg₃ : ∀ x, |g₃ x| ≤ B) :
    |trilinearOp g₁ g₂ g₃| ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy g₁ := by
  have hm_prime : m.Prime := Fact.out
  rcases eq_or_lt_of_le hm_prime.two_le with hm2 | hm_gt
  · subst hm2
    have hbd : |trilinearOp g₁ g₂ g₃| ≤ 2 * B ^ 2 * (|g₁ 0| + |g₁ 1|) := by
      rw [trilinearOp_zmod_two, abs_mul]
      have h1 : |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1| ≤ (|g₁ 0| + |g₁ 1|) * B := by
        calc |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1|
            ≤ |g₁ 0 * g₃ 0| + |g₁ 1 * g₃ 1| := abs_add_le _ _
          _ = |g₁ 0| * |g₃ 0| + |g₁ 1| * |g₃ 1| := by rw [abs_mul, abs_mul]
          _ ≤ |g₁ 0| * B + |g₁ 1| * B := by gcongr; exacts [hg₃ 0, hg₃ 1]
          _ = (|g₁ 0| + |g₁ 1|) * B := by ring
      have h2 : |g₂ 0 + g₂ 1| ≤ 2 * B := by
        calc |g₂ 0 + g₂ 1| ≤ |g₂ 0| + |g₂ 1| := abs_add_le _ _
          _ ≤ B + B := add_le_add (hg₂ 0) (hg₂ 1)
          _ = 2 * B := by ring
      calc |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1| * |g₂ 0 + g₂ 1|
          ≤ ((|g₁ 0| + |g₁ 1|) * B) * (2 * B) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 * B ^ 2 * (|g₁ 0| + |g₁ 1|) := by ring
    exact_mod_cast abs_trilinearOp_zmod_two_of_le g₁ g₂ g₃ hB hbd
  · rw [trilinearOp_apply]
    have h_eq :
        ∑ x : ZMod m, ∑ r : ZMod m, g₁ x * g₂ (x + r) * g₃ (x + 2 * r) =
          ∑ y : ZMod m, ∑ r : ZMod m, g₁ y * g₂ (y + 1 * r) * g₃ (y + 2 * r) := by
      simp_rw [one_mul]
    rw [h_eq]
    exact abs_shifted_trilinear_pow_four_le g₁ g₂ g₃ hB hg₂ hg₃
      one_ne_zero (two_ne_zero_zmod hm_gt)

/-- Fourth-power energy bound on `trilinearOp` in the second slot (`lem:lambda-energy`). -/
theorem abs_trilinearOp_pow_four_le_mid {m : ℕ} [Fact m.Prime]
    {g₁ g₂ g₃ : ZMod m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg₁ : ∀ x, |g₁ x| ≤ B) (hg₃ : ∀ x, |g₃ x| ≤ B) :
    |trilinearOp g₁ g₂ g₃| ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy g₂ := by
  have hm_prime : m.Prime := Fact.out
  rcases eq_or_lt_of_le hm_prime.two_le with hm2 | _
  · subst hm2
    have hbd : |trilinearOp g₁ g₂ g₃| ≤ 2 * B ^ 2 * (|g₂ 0| + |g₂ 1|) := by
      rw [trilinearOp_zmod_two, abs_mul]
      have h1 : |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1| ≤ 2 * B ^ 2 := by
        calc |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1|
            ≤ |g₁ 0 * g₃ 0| + |g₁ 1 * g₃ 1| := abs_add_le _ _
          _ = |g₁ 0| * |g₃ 0| + |g₁ 1| * |g₃ 1| := by rw [abs_mul, abs_mul]
          _ ≤ B * B + B * B := by gcongr; exacts [hg₁ 0, hg₃ 0, hg₁ 1, hg₃ 1]
          _ = 2 * B ^ 2 := by ring
      have h2 : |g₂ 0 + g₂ 1| ≤ |g₂ 0| + |g₂ 1| := abs_add_le _ _
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hpow : |trilinearOp g₁ g₂ g₃| ^ 4 ≤ (2 * B ^ 2 * (|g₂ 0| + |g₂ 1|)) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hbd 4
    have hce := abs_add_pow_four_le_two_mul_corrEnergy g₂
    have hB8 : 0 ≤ B ^ 8 := pow_nonneg hB 8
    calc |trilinearOp g₁ g₂ g₃| ^ 4
        ≤ 16 * B ^ 8 * (|g₂ 0| + |g₂ 1|) ^ 4 := by
          calc |trilinearOp g₁ g₂ g₃| ^ 4
              ≤ (2 * B ^ 2 * (|g₂ 0| + |g₂ 1|)) ^ 4 := hpow
            _ = 16 * B ^ 8 * (|g₂ 0| + |g₂ 1|) ^ 4 := by ring
      _ ≤ 16 * B ^ 8 * (2 * corrEnergy g₂) := by gcongr
      _ = B ^ 8 * ((2 : ℕ) : ℝ) ^ 5 * corrEnergy g₂ := by norm_num; ring
  · have h_eq : trilinearOp g₁ g₂ g₃ =
        ∑ y : ZMod m, ∑ r : ZMod m, g₂ y * g₁ (y + (-1) * r) * g₃ (y + 1 * r) := by
      rw [trilinearOp_apply, Finset.sum_comm]
      calc ∑ r : ZMod m, ∑ x : ZMod m, g₁ x * g₂ (x + r) * g₃ (x + 2 * r)
          = ∑ r : ZMod m, ∑ y : ZMod m, g₂ y * g₁ (y + (-1) * r) * g₃ (y + 1 * r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun x ↦ ?_
            simp only [Equiv.coe_addRight]
            have h1 : x + r + (-1 : ZMod m) * r = x := by ring
            have h2 : x + r + (1 : ZMod m) * r = x + 2 * r := by ring
            rw [h1, h2]
            ring
        _ = ∑ y : ZMod m, ∑ r : ZMod m, g₂ y * g₁ (y + (-1) * r) * g₃ (y + 1 * r) :=
            Finset.sum_comm
    rw [h_eq]
    exact abs_shifted_trilinear_pow_four_le g₂ g₁ g₃ hB hg₁ hg₃
      (neg_ne_zero.mpr one_ne_zero) one_ne_zero

/-- Fourth-power energy bound on `trilinearOp` in the third slot (`lem:lambda-energy`). -/
theorem abs_trilinearOp_pow_four_le_right {m : ℕ} [Fact m.Prime]
    {g₁ g₂ g₃ : ZMod m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg₁ : ∀ x, |g₁ x| ≤ B) (hg₂ : ∀ x, |g₂ x| ≤ B) :
    |trilinearOp g₁ g₂ g₃| ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy g₃ := by
  have hm_prime : m.Prime := Fact.out
  rcases eq_or_lt_of_le hm_prime.two_le with hm2 | hm_gt
  · subst hm2
    have hbd : |trilinearOp g₁ g₂ g₃| ≤ 2 * B ^ 2 * (|g₃ 0| + |g₃ 1|) := by
      rw [trilinearOp_zmod_two, abs_mul]
      have h1 : |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1| ≤ (|g₃ 0| + |g₃ 1|) * B := by
        calc |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1|
            ≤ |g₁ 0 * g₃ 0| + |g₁ 1 * g₃ 1| := abs_add_le _ _
          _ = |g₁ 0| * |g₃ 0| + |g₁ 1| * |g₃ 1| := by rw [abs_mul, abs_mul]
          _ ≤ B * |g₃ 0| + B * |g₃ 1| := by gcongr; exacts [hg₁ 0, hg₁ 1]
          _ = (|g₃ 0| + |g₃ 1|) * B := by ring
      have h2 : |g₂ 0 + g₂ 1| ≤ 2 * B := by
        calc |g₂ 0 + g₂ 1| ≤ |g₂ 0| + |g₂ 1| := abs_add_le _ _
          _ ≤ B + B := add_le_add (hg₂ 0) (hg₂ 1)
          _ = 2 * B := by ring
      calc |g₁ 0 * g₃ 0 + g₁ 1 * g₃ 1| * |g₂ 0 + g₂ 1|
          ≤ ((|g₃ 0| + |g₃ 1|) * B) * (2 * B) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 * B ^ 2 * (|g₃ 0| + |g₃ 1|) := by ring
    have hpow : |trilinearOp g₁ g₂ g₃| ^ 4 ≤ (2 * B ^ 2 * (|g₃ 0| + |g₃ 1|)) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hbd 4
    have hce := abs_add_pow_four_le_two_mul_corrEnergy g₃
    have hB8 : 0 ≤ B ^ 8 := pow_nonneg hB 8
    calc |trilinearOp g₁ g₂ g₃| ^ 4
        ≤ 16 * B ^ 8 * (|g₃ 0| + |g₃ 1|) ^ 4 := by
          calc |trilinearOp g₁ g₂ g₃| ^ 4
              ≤ (2 * B ^ 2 * (|g₃ 0| + |g₃ 1|)) ^ 4 := hpow
            _ = 16 * B ^ 8 * (|g₃ 0| + |g₃ 1|) ^ 4 := by ring
      _ ≤ 16 * B ^ 8 * (2 * corrEnergy g₃) := by gcongr
      _ = B ^ 8 * ((2 : ℕ) : ℝ) ^ 5 * corrEnergy g₃ := by norm_num; ring
  · have h_eq : trilinearOp g₁ g₂ g₃ =
        ∑ y : ZMod m, ∑ r : ZMod m, g₃ y * g₁ (y + (-2) * r) * g₂ (y + (-1) * r) := by
      rw [trilinearOp_apply, Finset.sum_comm]
      calc ∑ r : ZMod m, ∑ x : ZMod m, g₁ x * g₂ (x + r) * g₃ (x + 2 * r)
          = ∑ r : ZMod m, ∑ y : ZMod m, g₃ y * g₁ (y + (-2) * r) * g₂ (y + (-1) * r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            refine Fintype.sum_equiv (Equiv.addRight (2 * r)) _ _ fun x ↦ ?_
            simp only [Equiv.coe_addRight]
            have h1 : x + 2 * r + (-2 : ZMod m) * r = x := by ring
            have h2 : x + 2 * r + (-1 : ZMod m) * r = x + r := by ring
            rw [h1, h2]
            ring
        _ = ∑ y : ZMod m, ∑ r : ZMod m, g₃ y * g₁ (y + (-2) * r) * g₂ (y + (-1) * r) :=
            Finset.sum_comm
    rw [h_eq]
    exact abs_shifted_trilinear_pow_four_le g₃ g₁ g₂ hB hg₁ hg₂
      (neg_ne_zero.mpr (two_ne_zero_zmod hm_gt)) (neg_ne_zero.mpr one_ne_zero)

/-- Combined fourth-power energy bound on `trilinearOp` (`lem:lambda-energy`). -/
theorem abs_trilinearOp_pow_four_le_min_corrEnergy {m : ℕ} [Fact m.Prime]
    {g₁ g₂ g₃ : ZMod m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg₁ : ∀ x, |g₁ x| ≤ B) (hg₂ : ∀ x, |g₂ x| ≤ B) (hg₃ : ∀ x, |g₃ x| ≤ B) :
    |trilinearOp g₁ g₂ g₃| ^ 4 ≤
      B ^ 8 * (m : ℝ) ^ 5 * min (corrEnergy g₁) (min (corrEnergy g₂) (corrEnergy g₃)) := by
  have h1 := abs_trilinearOp_pow_four_le_left (g₁ := g₁) hB hg₂ hg₃
  have h2 := abs_trilinearOp_pow_four_le_mid (g₂ := g₂) hB hg₁ hg₃
  have h3 := abs_trilinearOp_pow_four_le_right (g₃ := g₃) hB hg₁ hg₂
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  exact le_min h1 (le_min h2 h3)

/-- Trilinear discrepancy bound (`lem:trilinear-discrepancy`):
`|Λ(u, u, u) - Λ(v, v, v)| ^ 4 ≤ 81 * B ^ 8 * m ^ 5 * corrEnergy (u - v)`. -/
theorem abs_trilinearOp_cube_sub_pow_four_le {m : ℕ} [Fact m.Prime]
    {u v : ZMod m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ x, |u x| ≤ B) (hv : ∀ x, |v x| ≤ B) :
    |trilinearOp u u u - trilinearOp v v v| ^ 4 ≤
      81 * B ^ 8 * (m : ℝ) ^ 5 * corrEnergy (u - v) := by
  let a : ℝ := |trilinearOp (u - v) u u|
  let b : ℝ := |trilinearOp v (u - v) u|
  let c : ℝ := |trilinearOp v v (u - v)|
  have htri : |trilinearOp u u u - trilinearOp v v v| ≤ a + b + c := by
    rw [trilinearOp_cube_sub_eq u v]
    calc |trilinearOp (u - v) u u + trilinearOp v (u - v) u + trilinearOp v v (u - v)|
        ≤ |trilinearOp (u - v) u u + trilinearOp v (u - v) u| +
            |trilinearOp v v (u - v)| := abs_add_le _ _
      _ ≤ (a + b) + c := by
          gcongr
          exact abs_add_le _ _
  have hpow : |trilinearOp u u u - trilinearOp v v v| ^ 4 ≤ (a + b + c) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) htri 4
  have habc_sq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have habc_4 : (a + b + c) ^ 4 ≤ 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
    calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
      _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) habc_sq 2
      _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
  have hsq_4 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
  have ha4 : a ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy (u - v) :=
    abs_trilinearOp_pow_four_le_left hB hu hu
  have hb4 : b ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy (u - v) :=
    abs_trilinearOp_pow_four_le_mid hB hv hu
  have hc4 : c ^ 4 ≤ B ^ 8 * (m : ℝ) ^ 5 * corrEnergy (u - v) :=
    abs_trilinearOp_pow_four_le_right hB hv hv
  linarith

/-- Lack of 3-term arithmetic progressions in `A ⊆ [N]` implies large correlation energy
for `balancedFn N m A` (`lem:energy`). -/
theorem corrEnergy_balancedFn_ge {N m : ℕ} [NeZero m] (hm : m.Prime)
    (h4N : 4 * N < m) (hm8N : m < 8 * N) {A : Finset ℕ} (hAN : A ⊆ Finset.range N)
    (hAne : A.Nonempty) (hfree : ThreeAPFree (A : Set ℕ))
    (hN_ge : 8 * (((A.card : ℝ) / (N : ℝ)) ^ (-3 : ℤ)) ≤ (N : ℝ)) :
    (1 / (81 * 2 ^ 36 : ℝ)) * ((A.card : ℝ) / (N : ℝ)) ^ 12 * (m : ℝ) ^ 3 ≤
      corrEnergy (balancedFn N m A) := by
  have hm_fact : Fact m.Prime := ⟨hm⟩
  obtain ⟨a₀, ha₀⟩ := hAne
  have hN_pos : 0 < N := by
    have := Finset.mem_range.mp (hAN ha₀)
    omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNr_ne : (N : ℝ) ≠ 0 := hNr_pos.ne'
  let α : ℝ := (A.card : ℝ) / (N : ℝ)
  have hα_pos : 0 < α := by
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩)
    exact div_pos hcard_pos hNr_pos
  have hα_le : α ≤ 1 := by
    rw [div_le_one hNr_pos]
    exact_mod_cast (Finset.card_le_card hAN).trans_eq (Finset.card_range N)
  let u : ZMod m → ℝ := zmodInd A m
  let v : ZMod m → ℝ := fun x ↦ α * zmodInd (Finset.range N) m x
  have huv : u - v = balancedFn N m A := by
    ext x
    exact (balancedFn_apply N m A x).symm
  have hu_bd : ∀ x, |u x| ≤ 1 := fun x ↦ abs_zmodInd_le_one A m x
  have hv_bd : ∀ x, |v x| ≤ 1 := by
    intro x
    dsimp only [v]
    rw [abs_mul, abs_of_pos hα_pos]
    calc α * |zmodInd (Finset.range N) m x| ≤ 1 * 1 :=
          mul_le_mul hα_le (abs_zmodInd_le_one (Finset.range N) m x) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hu_eval : trilinearOp u u u = (A.card : ℝ) :=
    trilinearOp_ind_eq_card_of_threeAPFree (by omega : 2 * N < m) hAN hfree
  have hv_eval : α ^ 3 * ((N : ℝ) ^ 2 / 4) ≤ trilinearOp v v v := by
    have hsmul := trilinearOp_smul_cube α (zmodInd (Finset.range N) m)
    change trilinearOp v v v = α ^ 3 *
        trilinearOp (zmodInd (Finset.range N) m)
          (zmodInd (Finset.range N) m) (zmodInd (Finset.range N) m) at hsmul
    rw [hsmul]
    exact mul_le_mul_of_nonneg_left (trilinearOp_range_ge (by omega : N ≤ m))
      (pow_nonneg hα_pos.le 3)
  have hα3_pos : 0 < α ^ 3 := pow_pos hα_pos 3
  have h8_le : 8 ≤ α ^ 3 * (N : ℝ) := by
    have hzpow : α ^ (-3 : ℤ) = (α ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hN_ge' : 8 * (α ^ 3)⁻¹ ≤ (N : ℝ) := hzpow ▸ hN_ge
    calc 8 = 8 * (α ^ 3)⁻¹ * α ^ 3 := by field_simp [hα3_pos.ne']
      _ ≤ (N : ℝ) * α ^ 3 := mul_le_mul_of_nonneg_right hN_ge' hα3_pos.le
      _ = α ^ 3 * (N : ℝ) := mul_comm _ _
  have h_card_le : (A.card : ℝ) ≤ α ^ 3 * (N : ℝ) ^ 2 / 8 := by
    have hcard_eq : (A.card : ℝ) = α * (N : ℝ) := by
      dsimp only [α]
      field_simp [hNr_ne]
    calc (A.card : ℝ) = α * (N : ℝ) := hcard_eq
      _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hα_le hNr_pos.le
      _ = (N : ℝ) := one_mul _
      _ = (N : ℝ) * 8 / 8 := by ring
      _ ≤ (N : ℝ) * (α ^ 3 * (N : ℝ)) / 8 := by gcongr
      _ = α ^ 3 * (N : ℝ) ^ 2 / 8 := by ring
  have h_diff_ge : α ^ 3 * (N : ℝ) ^ 2 / 8 ≤ |trilinearOp u u u - trilinearOp v v v| := by
    have h_sub : α ^ 3 * (N : ℝ) ^ 2 / 8 ≤ trilinearOp v v v - trilinearOp u u u := by
      linarith [hu_eval, hv_eval, h_card_le]
    rw [abs_sub_comm]
    exact h_sub.trans (le_abs_self _)
  have h_diff_pow4 :
      α ^ 12 * (N : ℝ) ^ 8 / 2 ^ 12 ≤ |trilinearOp u u u - trilinearOp v v v| ^ 4 := by
    have h_nn : 0 ≤ α ^ 3 * (N : ℝ) ^ 2 / 8 := by positivity
    calc α ^ 12 * (N : ℝ) ^ 8 / 2 ^ 12
        = (α ^ 3 * (N : ℝ) ^ 2 / 8) ^ 4 := by ring
      _ ≤ |trilinearOp u u u - trilinearOp v v v| ^ 4 := pow_le_pow_left₀ h_nn h_diff_ge 4
  have h_disc := abs_trilinearOp_cube_sub_pow_four_le (m := m) zero_le_one hu_bd hv_bd
  rw [one_pow, mul_one, huv] at h_disc
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  have hm_lt : (m : ℝ) < 8 * (N : ℝ) := by exact_mod_cast hm8N
  have hm_pow8 : (m : ℝ) ^ 8 ≤ 2 ^ 24 * (N : ℝ) ^ 8 := by
    calc (m : ℝ) ^ 8 ≤ (8 * (N : ℝ)) ^ 8 := pow_le_pow_left₀ hm_pos.le hm_lt.le 8
      _ = 2 ^ 24 * (N : ℝ) ^ 8 := by ring
  have h_comb : α ^ 12 * (m : ℝ) ^ 8 / 2 ^ 36 ≤
      81 * (m : ℝ) ^ 5 * corrEnergy (balancedFn N m A) := by
    calc α ^ 12 * (m : ℝ) ^ 8 / 2 ^ 36
        ≤ α ^ 12 * (2 ^ 24 * (N : ℝ) ^ 8) / 2 ^ 36 := by gcongr
      _ = α ^ 12 * (N : ℝ) ^ 8 / 2 ^ 12 := by ring
      _ ≤ |trilinearOp u u u - trilinearOp v v v| ^ 4 := h_diff_pow4
      _ ≤ 81 * (m : ℝ) ^ 5 * corrEnergy (balancedFn N m A) := h_disc
  have hm5_pos : (0 : ℝ) < 81 * (m : ℝ) ^ 5 := by positivity
  calc (1 / (81 * 2 ^ 36 : ℝ)) * α ^ 12 * (m : ℝ) ^ 3
      = (α ^ 12 * (m : ℝ) ^ 8 / 2 ^ 36) / (81 * (m : ℝ) ^ 5) := by
        field_simp [hm_pos.ne']
    _ ≤ (81 * (m : ℝ) ^ 5 * corrEnergy (balancedFn N m A)) / (81 * (m : ℝ) ^ 5) :=
        div_le_div_of_nonneg_right h_comb hm5_pos.le
    _ = corrEnergy (balancedFn N m A) := by
        field_simp [hm_pos.ne']

end TrilinearEnergyBounds

end Papers.arxiv_2605_19310
