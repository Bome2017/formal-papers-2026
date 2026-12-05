module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.CgBitBoundDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Perturbation Propagation, Circuit Induction, and Exact CG Intermediate Bounds

This module establishes the geometric-sum circuit error recurrence, single-operation rounding
propagation with range guards for `+`, `-`, `*`, FMA, and `/`, left-to-right summation / inner
product / matrix-vector propagation, constant inequalities, and exact intermediate magnitude bounds
before the first accurate CG iterate for `arXiv:2609.08066` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.08066».circuitErr`, `Papers.«arxiv-2609.08066».circuitErr_nonneg`,
  `Papers.«arxiv-2609.08066».circuitErr_mono`,
  `Papers.«arxiv-2609.08066».circuitErr_eq_mul_sum`, `Papers.«arxiv-2609.08066».circuitErr_le`,
  `Papers.«arxiv-2609.08066».circuitErr_le_of_le`.
- `Papers.«arxiv-2609.08066».abs_fl_add_circuit_step`,
  `Papers.«arxiv-2609.08066».abs_fl_sub_circuit_step`,
  `Papers.«arxiv-2609.08066».abs_fl_mul_circuit_step`,
  `Papers.«arxiv-2609.08066».abs_fl_fma_circuit_step`,
  `Papers.«arxiv-2609.08066».abs_fl_div_circuit_step`,
  `Papers.«arxiv-2609.08066».flSumOp_circuit_err`,
  `Papers.«arxiv-2609.08066».flDotOp_circuit_err`,
  `Papers.«arxiv-2609.08066».flMulVecOp_circuit_err`.
- `Papers.«arxiv-2609.08066».one_le_n_of_ne_zero`,
  `Papers.«arxiv-2609.08066».sum_abs_mul_le_norm_toLp`,
  `Papers.«arxiv-2609.08066».sum_abs_mul_self_eq_norm_sq`,
  `Papers.«arxiv-2609.08066».norm_toLp_sub_le_sqrt_mul`,
  `Papers.«arxiv-2609.08066».cgParamD_pos_and_le_one`,
  `Papers.«arxiv-2609.08066».two_le_cgParamU`,
  `Papers.«arxiv-2609.08066».cgParamC_coeffs`,
  `Papers.«arxiv-2609.08066».exactHscgIter_zero_mulVec_bounds`,
  `Papers.«arxiv-2609.08066».exactHscgIter_step_bounds`,
  `Papers.«arxiv-2609.08066».cgOpCount_eq_init_add_mul`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`), Section 5.2
  (`\label{eq:operation-count}`, `\label{eq:circuit-step}`, `\label{eq:circuit-induction}`):
  `circuitErr`, `abs_fl_add_circuit_step`–`abs_fl_div_circuit_step`,
  `exactHscgIter_zero_mulVec_bounds`, `exactHscgIter_step_bounds`, `cgOpCount_eq_init_add_mul`.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Geometric-sum circuit error recurrence -/

section CircuitInduction

/-- Recursive forward error envelope `E_0 = 0`, `E_{t + 1} = C * (E_t + ρ)`. -/
def circuitErr (C ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => C * (circuitErr C ρ t + ρ)

/-- Definitional expansion of `circuitErr`. -/
theorem circuitErr_def (C ρ : ℝ) :
    (circuitErr C ρ 0 = 0) ∧
    (∀ t : ℕ, circuitErr C ρ (t + 1) = C * (circuitErr C ρ t + ρ)) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem circuitErr_zero (C ρ : ℝ) : circuitErr C ρ 0 = 0 := by rfl

@[simp, grind =] theorem circuitErr_succ (C ρ : ℝ) (t : ℕ) :
    circuitErr C ρ (t + 1) = C * (circuitErr C ρ t + ρ) := by rfl

/-- Nonnegativity of `circuitErr C ρ t` when `0 ≤ C` and `0 ≤ ρ`. -/
theorem circuitErr_nonneg {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    ∀ t : ℕ, 0 ≤ circuitErr C ρ t
  | 0 => le_rfl
  | t + 1 => by
    rw [circuitErr_succ]
    exact mul_nonneg hC (add_nonneg (circuitErr_nonneg hC hρ t) hρ)

/-- Monotonicity of `circuitErr C ρ t` in `t` when `1 ≤ C` and `0 ≤ ρ`. -/
theorem circuitErr_mono {C ρ : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ) {s t : ℕ} (hst : s ≤ t) :
    circuitErr C ρ s ≤ circuitErr C ρ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, circuitErr_succ]
    have hnn := circuitErr_nonneg (by linarith : 0 ≤ C) hρ (s + k)
    calc circuitErr C ρ s
        ≤ circuitErr C ρ (s + k) := ih
      _ ≤ circuitErr C ρ (s + k) + ρ := le_add_of_nonneg_right hρ
      _ = 1 * (circuitErr C ρ (s + k) + ρ) := (one_mul _).symm
      _ ≤ C * (circuitErr C ρ (s + k) + ρ) :=
          mul_le_mul_of_nonneg_right hC (add_nonneg hnn hρ)

/-- Exact closed form `circuitErr C ρ t = ρ * ∑ s ∈ Finset.Icc 1 t, C ^ s`. -/
theorem circuitErr_eq_mul_sum (C ρ : ℝ) :
    ∀ t : ℕ, circuitErr C ρ t = ρ * ∑ s ∈ Finset.Icc 1 t, C ^ s
  | 0 => by simp
  | t + 1 => by
    rw [circuitErr_succ, circuitErr_eq_mul_sum C ρ t]
    have hIcc : ∑ s ∈ Finset.Icc 1 (t + 1), C ^ s =
        C + ∑ s ∈ Finset.Icc 2 (t + 1), C ^ s := by
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (t + 1)) := by
        simp [Finset.disjoint_singleton_left]
      have hunion : Finset.Icc 1 (t + 1) = {1} ∪ Finset.Icc 2 (t + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, pow_one]
    have hshift : ∑ s ∈ Finset.Icc 2 (t + 1), C ^ s =
        C * ∑ s ∈ Finset.Icc 1 t, C ^ s := by
      have hbij : ∑ s ∈ Finset.Icc 1 t, C ^ (s + 1) =
          ∑ s ∈ Finset.Icc 2 (t + 1), C ^ s := by
        refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
        · intro _ _ _ _ h; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s _; rfl
      rw [← hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ']
    rw [hIcc, hshift]
    ring

/-- Geometric sum ceiling `∑ s ∈ Finset.Icc 1 t, C ^ s ≤ 2 * C ^ t` when `2 ≤ C`. -/
theorem sum_Icc_pow_le_two_mul_pow {C : ℝ} (hC : 2 ≤ C) :
    ∀ t : ℕ, ∑ s ∈ Finset.Icc 1 t, C ^ s ≤ 2 * C ^ t
  | 0 => by simp
  | t + 1 => by
    have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have ih := sum_Icc_pow_le_two_mul_pow hC t
    have hpow_nn : 0 ≤ C ^ t := pow_nonneg (by linarith) t
    have hstep : 2 * C ^ t ≤ C ^ (t + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hC hpow_nn
    linarith

/-- Geometric ceiling `circuitErr C ρ t ≤ 2 * ρ * C ^ t` when `2 ≤ C` and `0 ≤ ρ`. -/
theorem circuitErr_le {C ρ : ℝ} (hC : 2 ≤ C) (hρ : 0 ≤ ρ) (t : ℕ) :
    circuitErr C ρ t ≤ 2 * ρ * C ^ t := by
  rw [circuitErr_eq_mul_sum]
  calc ρ * ∑ s ∈ Finset.Icc 1 t, C ^ s
      ≤ ρ * (2 * C ^ t) := mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul_pow hC t) hρ
    _ = 2 * ρ * C ^ t := by ring

/-- Uniform step-budget bound `circuitErr C ρ t ≤ 2 * ρ * C ^ N` for `t ≤ N`. -/
theorem circuitErr_le_of_le {C ρ : ℝ} (hC : 2 ≤ C) (hρ : 0 ≤ ρ) {t N : ℕ} (ht : t ≤ N) :
    circuitErr C ρ t ≤ 2 * ρ * C ^ N := by
  calc circuitErr C ρ t ≤ circuitErr C ρ N := circuitErr_mono (by linarith) hρ ht
    _ ≤ 2 * ρ * C ^ N := circuitErr_le hC hρ N

end CircuitInduction

/-! ### Generic scalar and vector error propagation -/

section ScalarAndVectorPropagation

private lemma abs_add_le_succ_bound {x xHat B E : ℝ} (hx : |x| ≤ B) (hxE : |xHat - x| ≤ E)
    (hE : E ≤ 1) : |xHat| ≤ B + 1 := by
  have h1 := abs_add_le (xHat - x) x
  rw [show (xHat - x) + x = xHat by ring] at h1
  linarith

/-- Single-step addition perturbation and range guard (`\label{eq:circuit-step}`). -/
theorem abs_fl_add_circuit_step {fl : ℝ → ℝ} {u ω B C ρ H a b aHat bHat E : ℝ}
    (hu : 0 ≤ u) (hC : 2 ≤ C) (hHB : 2 * (B + 1) ≤ H) (hρ : u * (2 * (B + 1)) + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (haE : |aHat - a| ≤ E) (hbE : |bHat - b| ≤ E)
    (hE : E ≤ 1) :
    |aHat + bHat| ≤ H ∧ |fl (aHat + bHat) - (a + b)| ≤ C * (E + ρ) := by
  have haHat := abs_add_le_succ_bound ha haE hE
  have hbHat := abs_add_le_succ_bound hb hbE hE
  have hsum_le : |aHat + bHat| ≤ 2 * (B + 1) := by
    have h1 := abs_add_le aHat bHat; linarith
  have hrange : |aHat + bHat| ≤ H := hsum_le.trans hHB
  have herr := abs_fl_add_sub_le (a := a) (b := b) (hfl _ hrange)
  have hmul : u * |aHat + bHat| ≤ u * (2 * (B + 1)) := mul_le_mul_of_nonneg_left hsum_le hu
  have hE_nn : 0 ≤ E := (abs_nonneg (aHat - a)).trans haE
  have h2 : 2 * E ≤ C * E := mul_le_mul_of_nonneg_right hC hE_nn
  refine ⟨hrange, herr.trans ?_⟩
  linarith [show C * (E + ρ) = C * E + C * ρ by ring]

/-- Single-step subtraction perturbation and range guard (`\label{eq:circuit-step}`). -/
theorem abs_fl_sub_circuit_step {fl : ℝ → ℝ} {u ω B C ρ H a b aHat bHat E : ℝ}
    (hu : 0 ≤ u) (hC : 2 ≤ C) (hHB : 2 * (B + 1) ≤ H) (hρ : u * (2 * (B + 1)) + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (haE : |aHat - a| ≤ E) (hbE : |bHat - b| ≤ E)
    (hE : E ≤ 1) :
    |aHat - bHat| ≤ H ∧ |fl (aHat - bHat) - (a - b)| ≤ C * (E + ρ) := by
  have haHat := abs_add_le_succ_bound ha haE hE
  have hbHat := abs_add_le_succ_bound hb hbE hE
  have hdiff_le : |aHat - bHat| ≤ 2 * (B + 1) := by
    have h1 := abs_sub aHat bHat; linarith
  have hrange : |aHat - bHat| ≤ H := hdiff_le.trans hHB
  have herr := abs_fl_sub_sub_le (a := a) (b := b) (hfl _ hrange)
  have hmul : u * |aHat - bHat| ≤ u * (2 * (B + 1)) := mul_le_mul_of_nonneg_left hdiff_le hu
  have hE_nn : 0 ≤ E := (abs_nonneg (aHat - a)).trans haE
  have h2 : 2 * E ≤ C * E := mul_le_mul_of_nonneg_right hC hE_nn
  refine ⟨hrange, herr.trans ?_⟩
  linarith [show C * (E + ρ) = C * E + C * ρ by ring]

/-- Single-step multiplication perturbation and range guard (`\label{eq:circuit-step}`). -/
theorem abs_fl_mul_circuit_step {fl : ℝ → ℝ} {u ω B C ρ H a b aHat bHat E : ℝ}
    (hu : 0 ≤ u) (hB : 0 ≤ B) (hC : 2 * B + 1 ≤ C) (hHB : (B + 1) ^ 2 ≤ H)
    (hρ : u * (B + 1) ^ 2 + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (haE : |aHat - a| ≤ E) (hbE : |bHat - b| ≤ E)
    (hE : E ≤ 1) :
    |aHat * bHat| ≤ H ∧ |fl (aHat * bHat) - a * b| ≤ C * (E + ρ) := by
  have haHat := abs_add_le_succ_bound ha haE hE
  have hbHat := abs_add_le_succ_bound hb hbE hE
  have hprod_le : |aHat * bHat| ≤ (B + 1) ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul haHat hbHat (abs_nonneg _) (by linarith)
  have hrange : |aHat * bHat| ≤ H := hprod_le.trans hHB
  have herr := abs_fl_mul_sub_le (a := a) (b := b) (hfl _ hrange)
  have hE_nn : 0 ≤ E := (abs_nonneg (aHat - a)).trans haE
  have hE2 : E * E ≤ E := (mul_le_mul_of_nonneg_left hE hE_nn).trans_eq (mul_one E)
  have h1 : |a| * |bHat - b| ≤ B * E := mul_le_mul ha hbE (abs_nonneg _) hB
  have h2 : |b| * |aHat - a| ≤ B * E := mul_le_mul hb haE (abs_nonneg _) hB
  have h3 : |aHat - a| * |bHat - b| ≤ E * E := mul_le_mul haE hbE (abs_nonneg _) hE_nn
  have hCE : (2 * B + 1) * E ≤ C * E := mul_le_mul_of_nonneg_right hC hE_nn
  have hmul_u : u * |aHat * bHat| ≤ u * (B + 1) ^ 2 := mul_le_mul_of_nonneg_left hprod_le hu
  refine ⟨hrange, herr.trans ?_⟩
  linarith [show C * (E + ρ) = C * E + C * ρ by ring]

/-- Single-step fused multiply-add perturbation and range guard (`\label{eq:circuit-step}`). -/
theorem abs_fl_fma_circuit_step {fl : ℝ → ℝ} {u ω B C ρ H a b c aHat bHat cHat E : ℝ}
    (hu : 0 ≤ u) (hB : 0 ≤ B) (hC : 2 * B + 2 ≤ C) (hHB : (B + 1) ^ 2 + (B + 1) ≤ H)
    (hρ : u * ((B + 1) ^ 2 + (B + 1)) + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (haE : |aHat - a| ≤ E) (hbE : |bHat - b| ≤ E) (hcE : |cHat - c| ≤ E) (hE : E ≤ 1) :
    |aHat * bHat + cHat| ≤ H ∧
    |fl (aHat * bHat + cHat) - (a * b + c)| ≤ C * (E + ρ) := by
  have haHat := abs_add_le_succ_bound ha haE hE
  have hbHat := abs_add_le_succ_bound hb hbE hE
  have hcHat := abs_add_le_succ_bound hc hcE hE
  have hfma_le : |aHat * bHat + cHat| ≤ (B + 1) ^ 2 + (B + 1) := by
    have h1 := abs_add_le (aHat * bHat) cHat
    have h2 : |aHat * bHat| ≤ (B + 1) ^ 2 := by
      rw [abs_mul, pow_two]; exact mul_le_mul haHat hbHat (abs_nonneg _) (by linarith)
    linarith
  have hrange : |aHat * bHat + cHat| ≤ H := hfma_le.trans hHB
  have hround := hfl _ hrange
  have hsplit : fl (aHat * bHat + cHat) - (a * b + c) =
      (fl (aHat * bHat + cHat) - (aHat * bHat + cHat)) +
        (a * (bHat - b) + b * (aHat - a) + (aHat - a) * (bHat - b) + (cHat - c)) := by ring
  have htri := abs_add_le (fl (aHat * bHat + cHat) - (aHat * bHat + cHat))
    (a * (bHat - b) + b * (aHat - a) + (aHat - a) * (bHat - b) + (cHat - c))
  have htri2 := abs_add_le (a * (bHat - b) + b * (aHat - a) + (aHat - a) * (bHat - b)) (cHat - c)
  have htri3 := abs_add_le (a * (bHat - b) + b * (aHat - a)) ((aHat - a) * (bHat - b))
  have htri4 := abs_add_le (a * (bHat - b)) (b * (aHat - a))
  simp only [abs_mul] at htri3 htri4
  have hE_nn : 0 ≤ E := (abs_nonneg (aHat - a)).trans haE
  have h1 : |a| * |bHat - b| ≤ B * E := mul_le_mul ha hbE (abs_nonneg _) hB
  have h2 : |b| * |aHat - a| ≤ B * E := mul_le_mul hb haE (abs_nonneg _) hB
  have h3 : |aHat - a| * |bHat - b| ≤ E * E := mul_le_mul haE hbE (abs_nonneg _) hE_nn
  have h4 : E * E ≤ E := (mul_le_mul_of_nonneg_left hE hE_nn).trans_eq (mul_one E)
  have h5 : (2 * B + 2) * E ≤ C * E := mul_le_mul_of_nonneg_right hC hE_nn
  have h6 : u * |aHat * bHat + cHat| ≤ u * ((B + 1) ^ 2 + (B + 1)) :=
    mul_le_mul_of_nonneg_left hfma_le hu
  refine ⟨hrange, ?_⟩
  rw [hsplit]
  linarith [show C * (E + ρ) = C * E + C * ρ by ring]

/-- Single-step division perturbation, divisor lower bound `d / 2 ≤ bHat`, and range guard
(`\label{eq:circuit-step}`). -/
theorem abs_fl_div_circuit_step {fl : ℝ → ℝ} {u ω U d H a b aHat bHat E : ℝ}
    (hu : 0 ≤ u) (hω : 0 ≤ ω) (hU : 1 ≤ U) (hd : 0 < d) (hd1 : d ≤ 1)
    (hH : 2 * (U + 1) / d ≤ H)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    (ha : |a| ≤ U) (hb : d ≤ b) (haE : |aHat - a| ≤ E) (hbE : |bHat - b| ≤ E)
    (hE : E ≤ min 1 (d / 2)) :
    0 < d / 2 ∧ d / 2 ≤ bHat ∧ |aHat / bHat| ≤ H ∧
    |fl (aHat / bHat) - a / b| ≤ (8 * U ^ 2 / d ^ 2) * (E + (u + ω)) := by
  have hE1 : E ≤ 1 := hE.trans (min_le_left _ _)
  have hEd : E ≤ d / 2 := hE.trans (min_le_right _ _)
  have hbHat_lo : d / 2 ≤ bHat := by have h1 := (abs_le.mp hbE).1; linarith
  have hd2_pos : 0 < d / 2 := by positivity
  have hbHat_pos : 0 < bHat := lt_of_lt_of_le hd2_pos hbHat_lo
  have hb_pos : 0 < b := lt_of_lt_of_le hd hb
  have haHat : |aHat| ≤ U + 1 := abs_add_le_succ_bound ha haE hE1
  have hdiv_le : |aHat / bHat| ≤ 2 * (U + 1) / d := by
    rw [abs_div, abs_of_pos hbHat_pos]
    calc |aHat| / bHat ≤ (U + 1) / (d / 2) := div_le_div₀ (by linarith) haHat hd2_pos hbHat_lo
      _ = 2 * (U + 1) / d := by ring
  have hrange : |aHat / bHat| ≤ H := hdiv_le.trans hH
  have herr := abs_fl_div_sub_le (a := a) hb_pos.ne' hbHat_pos.ne' (hfl _ hrange)
  have hE_nn : 0 ≤ E := (abs_nonneg (aHat - a)).trans haE
  have hterm1 : |aHat - a| / |bHat| ≤ (2 / d) * E := by
    rw [abs_of_pos hbHat_pos]
    calc |aHat - a| / bHat ≤ E / (d / 2) := div_le_div₀ hE_nn haE hd2_pos hbHat_lo
      _ = (2 / d) * E := by ring
  have hterm2 : |a| * |bHat - b| / (|b| * |bHat|) ≤ (2 * U / d ^ 2) * E := by
    rw [abs_of_pos hb_pos, abs_of_pos hbHat_pos]
    have hden_lo : d * (d / 2) ≤ b * bHat :=
      mul_le_mul hb hbHat_lo hd2_pos.le (by positivity)
    calc |a| * |bHat - b| / (b * bHat)
        ≤ (U * E) / (d * (d / 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul ha hbE (abs_nonneg _) (by linarith))
            (by positivity) hden_lo
      _ = (2 * U / d ^ 2) * E := by ring
  have hU2 : U ≤ U ^ 2 := by nlinarith
  have hd2_pos' : 0 < d ^ 2 := sq_pos_of_pos hd
  have hcoeffE : 2 / d + 2 * U / d ^ 2 ≤ 8 * U ^ 2 / d ^ 2 := by
    have hnum : 2 * d + 2 * U ≤ 8 * U ^ 2 := by nlinarith
    calc 2 / d + 2 * U / d ^ 2 = (2 * d + 2 * U) / d ^ 2 := by field_simp [hd.ne']
      _ ≤ 8 * U ^ 2 / d ^ 2 := div_le_div_of_nonneg_right hnum hd2_pos'.le
  have hcoeffU : 2 * (U + 1) / d ≤ 8 * U ^ 2 / d ^ 2 := by
    have hnum : 2 * (U + 1) * d ≤ 8 * U ^ 2 := by nlinarith
    calc 2 * (U + 1) / d = (2 * (U + 1) * d) / d ^ 2 := by field_simp [hd.ne']
      _ ≤ 8 * U ^ 2 / d ^ 2 := div_le_div_of_nonneg_right hnum hd2_pos'.le
  have hcoeff1 : 1 ≤ 8 * U ^ 2 / d ^ 2 := by rw [one_le_div hd2_pos']; nlinarith
  have hCE := mul_le_mul_of_nonneg_right hcoeffE hE_nn
  have hCu : u * |aHat / bHat| ≤ (8 * U ^ 2 / d ^ 2) * u :=
    calc u * |aHat / bHat| ≤ u * (2 * (U + 1) / d) := mul_le_mul_of_nonneg_left hdiv_le hu
      _ ≤ u * (8 * U ^ 2 / d ^ 2) := mul_le_mul_of_nonneg_left hcoeffU hu
      _ = (8 * U ^ 2 / d ^ 2) * u := by ring
  have hCω : ω ≤ (8 * U ^ 2 / d ^ 2) * ω := le_mul_of_one_le_left hω hcoeff1
  refine ⟨hd2_pos, hbHat_lo, hrange, ?_⟩
  linarith [show (8 * U ^ 2 / d ^ 2) * (E + (u + ω)) =
    (8 * U ^ 2 / d ^ 2) * E + (8 * U ^ 2 / d ^ 2) * u + (8 * U ^ 2 / d ^ 2) * ω by ring]

/-- Left-to-right `flSumOp` circuit error bound whenever the full `ℓ¹` sum of exact terms is at
most `B`. -/
theorem flSumOp_circuit_err {fl : ℝ → ℝ} {u ω B C ρ H : ℝ}
    (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hC : 2 ≤ C) (hHB : 2 * (B + 1) ≤ H)
    (hρ_step : u * (2 * (B + 1)) + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (pHat pExact : Fin m → ℝ) (s : ℕ),
      circuitErr C ρ (s + (m - 1)) ≤ 1 →
      (∑ k : Fin m, |pExact k|) ≤ B →
      (∀ k : Fin m, |pHat k - pExact k| ≤ circuitErr C ρ s) →
      |flSumOp fl pHat - ∑ k : Fin m, pExact k| ≤ circuitErr C ρ (s + (m - 1))
  | 0, hm, _, _, _, _, _, _ => by omega
  | 1, _, pHat, pExact, s, _, _, hp => by simpa [flSumOp_one] using hp 0
  | m + 2, _, pHat, pExact, s, hE, hsum, hp => by
    have hE_prev : circuitErr C ρ (s + m) ≤ 1 :=
      (circuitErr_mono (by linarith) hρ (by omega : s + m ≤ s + (m + 2 - 1))).trans hE
    have hsum_init : (∑ k : Fin (m + 1), |Fin.init pExact k|) ≤ B := by
      have hsplit := Fin.sum_univ_castSucc (n := m + 1) (fun k ↦ |pExact k|)
      have hlast_nn : 0 ≤ |pExact (Fin.last (m + 1))| := abs_nonneg _
      have heq : (∑ k : Fin (m + 1), |Fin.init pExact k|) =
          ∑ k : Fin (m + 1), |pExact (Fin.castSucc k)| := rfl
      linarith
    have ih := flSumOp_circuit_err hu hρ hC hHB hρ_step hfl (m := m + 1) (by omega)
      (Fin.init pHat) (Fin.init pExact) s hE_prev hsum_init (fun k ↦ hp (Fin.castSucc k))
    have hp_last : |pHat (Fin.last (m + 1)) - pExact (Fin.last (m + 1))| ≤
        circuitErr C ρ (s + m) :=
      (hp (Fin.last (m + 1))).trans (circuitErr_mono (by linarith) hρ (by omega))
    have hexact_init : |∑ k : Fin (m + 1), Fin.init pExact k| ≤ B :=
      (Finset.abs_sum_le_sum_abs _ _).trans hsum_init
    have hexact_last : |pExact (Fin.last (m + 1))| ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (pExact j)) (Finset.mem_univ _)).trans hsum
    have hstep := (abs_fl_add_circuit_step hu hC hHB hρ_step hfl hexact_init hexact_last
      (by simpa using ih) hp_last hE_prev).2
    have hsum_eq : ∑ k : Fin (m + 2), pExact k =
        (∑ k : Fin (m + 1), Fin.init pExact k) + pExact (Fin.last (m + 1)) := by
      rw [Fin.sum_univ_castSucc (n := m + 1) pExact]; rfl
    have hidx : s + (m + 2 - 1) = (s + m) + 1 := by omega
    rw [flSumOp_succ_succ, hsum_eq, hidx, circuitErr_succ]
    exact hstep

/-- Left-to-right `flDotOp` circuit error bound. -/
theorem flDotOp_circuit_err {fl : ℝ → ℝ} {u ω B C ρ H : ℝ}
    (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hC2 : 2 ≤ C) (hCmul : 2 * B + 1 ≤ C)
    (hH_add : 2 * (B + 1) ≤ H) (hH_mul : (B + 1) ^ 2 ≤ H)
    (hρ_add : u * (2 * (B + 1)) + ω ≤ C * ρ) (hρ_mul : u * (B + 1) ^ 2 + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    {n : ℕ} (hn : 1 ≤ n) (aHat aExact bHat bExact : Fin n → ℝ) (s : ℕ)
    (hE : circuitErr C ρ (s + n) ≤ 1)
    (hsum : (∑ k : Fin n, |aExact k * bExact k|) ≤ B)
    (ha : ∀ k : Fin n, |aExact k| ≤ B) (hb : ∀ k : Fin n, |bExact k| ≤ B)
    (haHat : ∀ k : Fin n, |aHat k - aExact k| ≤ circuitErr C ρ s)
    (hbHat : ∀ k : Fin n, |bHat k - bExact k| ≤ circuitErr C ρ s) :
    |flDotOp fl aHat bHat - aExact ⬝ᵥ bExact| ≤ circuitErr C ρ (s + n) := by
  have hEs : circuitErr C ρ s ≤ 1 :=
    (circuitErr_mono (by linarith) hρ (Nat.le_add_right s n)).trans hE
  have hprod : ∀ k : Fin n, |fl (aHat k * bHat k) - aExact k * bExact k| ≤
      circuitErr C ρ (s + 1) := fun k ↦ by
    rw [circuitErr_succ]
    exact (abs_fl_mul_circuit_step hu hB hCmul hH_mul hρ_mul hfl (ha k) (hb k)
      (haHat k) (hbHat k) hEs).2
  have hidx : (s + 1) + (n - 1) = s + n := by omega
  rw [flDotOp_def, dotProduct, ← hidx]
  exact flSumOp_circuit_err hu hρ hC2 hH_add hρ_add hfl hn
    (fun k ↦ fl (aHat k * bHat k)) (fun k ↦ aExact k * bExact k) (s + 1)
    (by simpa [hidx] using hE) hsum hprod

/-- Left-to-right `flMulVecOp` circuit error bound. -/
theorem flMulVecOp_circuit_err {fl : ℝ → ℝ} {u ω B C ρ H : ℝ}
    (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hC2 : 2 ≤ C) (hCmul : 2 * B + 1 ≤ C)
    (hH_add : 2 * (B + 1) ≤ H) (hH_mul : (B + 1) ^ 2 ≤ H)
    (hρ_add : u * (2 * (B + 1)) + ω ≤ C * ρ) (hρ_mul : u * (B + 1) ^ 2 + ω ≤ C * ρ)
    (hfl : ∀ z : ℝ, |z| ≤ H → |fl z - z| ≤ u * |z| + ω)
    {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (xHat xExact : Fin n → ℝ) (s : ℕ)
    (hE : circuitErr C ρ (s + n) ≤ 1)
    (hsum : ∀ r : Fin m, (∑ c : Fin n, |A r c * xExact c|) ≤ B)
    (hA : ∀ r : Fin m, ∀ c : Fin n, |A r c| ≤ B) (hx : ∀ c : Fin n, |xExact c| ≤ B)
    (hAHat : ∀ r : Fin m, ∀ c : Fin n, |A r c - A r c| ≤ circuitErr C ρ s)
    (hxHat : ∀ c : Fin n, |xHat c - xExact c| ≤ circuitErr C ρ s) (r : Fin m) :
    |flMulVecOp fl A xHat r - (A *ᵥ xExact) r| ≤ circuitErr C ρ (s + n) := by
  simpa [flMulVecOp_apply, Matrix.mulVec] using
    flDotOp_circuit_err hu hρ hB hC2 hCmul hH_add hH_mul hρ_add hρ_mul hfl hn
      (A r) (A r) xHat xExact s hE (hsum r) (hA r) hx (hAHat r) hxHat

end ScalarAndVectorPropagation

/-! ### Constant inequalities and Euclidean norm helpers -/

section CgAndSelectorConstants

/-- Any nonzero vector `b : Fin n → ℝ` forces `1 ≤ n`. -/
theorem one_le_n_of_ne_zero {n : ℕ} {b : Fin n → ℝ} (hb : b ≠ 0) : 1 ≤ n := by
  by_contra hlt
  have hn0 : n = 0 := by omega
  subst hn0
  exact hb (Subsingleton.elim b 0)

/-- Cauchy–Schwarz bound `∑ k, |x k * y k| ≤ ‖toLp 2 x‖ * ‖toLp 2 y‖`. -/
theorem sum_abs_mul_le_norm_toLp {n : ℕ} (x y : Fin n → ℝ) :
    (∑ k : Fin n, |x k * y k|) ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ *
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ |x k|)
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ |y k|)
  have hx : ‖xE‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp [xE]
  have hy : ‖yE‖ = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp [yE]
  have hinner : ∑ k : Fin n, |x k * y k| = ⟪xE, yE⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [xE, yE, abs_mul, mul_comm]
  rw [hinner, ← hx, ← hy]
  exact real_inner_le_norm xE yE

/-- Identity `∑ k, |x k * x k| = ‖toLp 2 x‖ ^ 2`. -/
theorem sum_abs_mul_self_eq_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    (∑ k : Fin n, |x k * x k|) =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [norm_toLp_sq_eq_dotProduct_self, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [abs_mul, ← sq, sq_abs, pow_two]

/-- Euclidean bound from a componentwise bound `∀ k, |v k| ≤ δ`. -/
theorem norm_toLp_sub_le_sqrt_mul {n : ℕ} {v : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ k : Fin n, |v k| ≤ δ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤ Real.sqrt n * δ := by
  have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (Real.sqrt n * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ k : Fin n, ‖v k‖ ^ 2
        ≤ ∑ _k : Fin n, δ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
      _ = (n : ℝ) * δ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Positivity and unit upper bound `0 < cgParamD A ε ≤ 1`. -/
theorem cgParamD_pos_and_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    0 < cgParamD A ε ∧ cgParamD A ε ≤ 1 := by
  have hn : Nonempty (Fin n) := ⟨⟨0, one_le_n_of_ne_zero hb⟩⟩
  have hκ : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hε0_pos := cgDyadicTol_pos ε
  have hε0_le := cgDyadicTol_le_one hε_pos hε_le
  rw [cgParamD_def]
  refine ⟨by positivity, ?_⟩
  have hden : (1 : ℝ) ≤ 200 * Matrix.l2CondNumber A := by linarith
  calc cgDyadicTol ε ^ 2 / (200 * Matrix.l2CondNumber A)
      ≤ 1 ^ 2 / 1 := div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hden
    _ = 1 := by norm_num

/-- Lower bound `2 ≤ cgParamU A b x0 ε`. -/
theorem two_le_cgParamU {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (x0 : Fin n → ℝ) (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    2 ≤ cgParamU A b x0 ε := by
  have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
  have hκ : 0 ≤ Matrix.l2CondNumber A := Matrix.l2CondNumber_nonneg A
  have hχ : 0 ≤ cgChi A b x0 := le_trans zero_le_one (one_le_cgChi A b x0)
  have hP : 0 ≤ cgParamP A b x0 := by rw [cgParamP_def]; positivity
  have hG : 0 ≤ cgParamG A := by rw [cgParamG_def]; exact hκ
  rw [cgParamU_def]
  have h1 : 0 ≤ (cgParamD A ε)⁻¹ := inv_nonneg.mpr hd_pos.le
  have h2 : 0 ≤ Matrix.l2CondNumber A * cgChi A b x0 ^ 2 := by positivity
  have h3 : 0 ≤ 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) := by positivity
  have h4 : 0 ≤ cgParamP A b x0 ^ 2 := sq_nonneg _
  have h5 : 0 ≤ (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by positivity
  linarith

/-- Circuit-step coefficient inequalities for the main CG parameter tuple `(U, d, C, H)`. -/
theorem cgParamC_coeffs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (x0 : Fin n → ℝ) (hb : b ≠ 0) {ε u ω : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu : 0 ≤ u) (hω : 0 ≤ ω) :
    let U := cgParamU A b x0 ε
    let d := cgParamD A ε
    let C := cgParamC A b x0 ε
    let H := cgRangeBound A b x0 ε
    2 ≤ C ∧ 2 * U + 1 ≤ C ∧ 2 * (U + 1) ≤ H ∧ (U + 1) ^ 2 ≤ H ∧
    2 * (U + 1) / d ≤ H ∧ u * (2 * (U + 1)) + ω ≤ C * (u + ω) ∧
    u * (U + 1) ^ 2 + ω ≤ C * (u + ω) := by
  dsimp only
  set U := cgParamU A b x0 ε
  set d := cgParamD A ε
  set C := cgParamC A b x0 ε
  set H := cgRangeBound A b x0 ε
  obtain ⟨hd_pos, hd_le⟩ := cgParamD_pos_and_le_one hA hb hε_pos hε_le
  have hU : 2 ≤ U := two_le_cgParamU hA x0 hb hε_pos hε_le
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
  have hd2_le : d ^ 2 ≤ 1 := by nlinarith
  have h8U2 : 8 * U ^ 2 ≤ C := by
    rw [show C = cgParamC A b x0 ε from rfl, cgParamC_def, le_div_iff₀ hd2_pos]
    exact mul_le_of_le_one_right (by positivity) hd2_le
  have h2U1_le_C : 2 * U + 1 ≤ C := (by nlinarith : 2 * U + 1 ≤ 8 * U ^ 2).trans h8U2
  have h2_le_C : 2 ≤ C := by linarith
  have h2U1_le_H : 2 * (U + 1) ≤ H := by
    rw [show H = cgRangeBound A b x0 ε from rfl, cgRangeBound_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hU1sq_le_H : (U + 1) ^ 2 ≤ H := by
    rw [show H = cgRangeBound A b x0 ε from rfl, cgRangeBound_def]
    have : (U + 1) ^ 2 ≤ (U + 1) ^ 2 + (U + 1) := by linarith
    exact (this.trans (le_max_right _ _)).trans (le_max_left _ _)
  have hdiv_le_H : 2 * (U + 1) / d ≤ H := by
    rw [show H = cgRangeBound A b x0 ε from rfl, cgRangeBound_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hU1sq_le_C : (U + 1) ^ 2 ≤ C := (by nlinarith : (U + 1) ^ 2 ≤ 8 * U ^ 2).trans h8U2
  have h2U_le_C : 2 * (U + 1) ≤ C := by
    have : 2 * (U + 1) ≤ (U + 1) ^ 2 := by nlinarith
    exact this.trans hU1sq_le_C
  have h1_le_C : 1 ≤ C := by linarith
  have hρ_add : u * (2 * (U + 1)) + ω ≤ C * (u + ω) := by
    have h1 := mul_le_mul_of_nonneg_left h2U_le_C hu
    have h2 := le_mul_of_one_le_left hω h1_le_C
    linarith [show C * (u + ω) = C * u + C * ω by ring]
  have hρ_mul : u * (U + 1) ^ 2 + ω ≤ C * (u + ω) := by
    have h1 := mul_le_mul_of_nonneg_left hU1sq_le_C hu
    have h2 := le_mul_of_one_le_left hω h1_le_C
    linarith [show C * (u + ω) = C * u + C * ω by ring]
  exact ⟨h2_le_C, h2U1_le_C, h2U1_le_H, hU1sq_le_H, hdiv_le_H, hρ_add, hρ_mul⟩

end CgAndSelectorConstants

/-! ### Exact CG intermediate magnitude bounds before the first accurate iterate -/

section ExactIntermediateBounds

/-- Initial matrix-vector product and data bounds by `cgParamU`. -/
theorem exactHscgIter_zero_mulVec_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1) (x0 : Fin n → ℝ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let U := cgParamU A b x0 ε
    (∀ r : Fin n, (∑ c : Fin n, |A r c * x0 c|) ≤ U) ∧
    (∀ r c : Fin n, |A r c| ≤ U) ∧
    (∀ k : Fin n, |x0 k| ≤ U) ∧
    (∀ k : Fin n, |b k| ≤ U) ∧
    (∀ k : Fin n, |(A *ᵥ x0) k| ≤ U) := by
  dsimp only
  set U := cgParamU A b x0 ε
  have hU2 : 2 ≤ U := two_le_cgParamU hA x0 hb hε_pos hε_le
  have hx0_norm : ‖(WithLp.toLp 2 x0 : EuclideanSpace ℝ (Fin n))‖ ≤
      2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) := by
    simpa using norm_exactHscgIter_x_le hA hb hA_lo hb_hi x0 0
  have hx_U : 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) ≤ U := by
    have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
    have hκ : 0 ≤ Matrix.l2CondNumber A := Matrix.l2CondNumber_nonneg A
    have hχ : 0 ≤ cgChi A b x0 := le_trans zero_le_one (one_le_cgChi A b x0)
    have hP : 0 ≤ cgParamP A b x0 := by rw [cgParamP_def]; positivity
    have hG : 0 ≤ cgParamG A := by rw [cgParamG_def]; exact hκ
    rw [show U = cgParamU A b x0 ε from rfl, cgParamU_def]
    have : 0 ≤ 2 + (cgParamD A ε)⁻¹ + Matrix.l2CondNumber A * cgChi A b x0 ^ 2 := by positivity
    have : 0 ≤ cgParamP A b x0 ^ 2 +
        (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by positivity
    linarith
  have hsum : ∀ r : Fin n, (∑ c : Fin n, |A r c * x0 c|) ≤ U := fun r ↦
    calc ∑ c : Fin n, |A r c * x0 c|
        ≤ ‖(WithLp.toLp 2 (A r) : EuclideanSpace ℝ (Fin n))‖ *
            ‖(WithLp.toLp 2 x0 : EuclideanSpace ℝ (Fin n))‖ := sum_abs_mul_le_norm_toLp _ _
      _ ≤ 1 * (2 * Matrix.l2CondNumber A * (1 + cgChi A b x0)) :=
          mul_le_mul ((norm_row_le_opNorm A r).trans hA_hi) hx0_norm (norm_nonneg _) zero_le_one
      _ ≤ U := by linarith
  have hA_U : ∀ r c : Fin n, |A r c| ≤ U := fun r c ↦
    ((abs_entry_le_opNorm A r c).trans hA_hi).trans (by linarith)
  have hx0_U : ∀ k : Fin n, |x0 k| ≤ U := fun k ↦
    (abs_apply_le_norm_toLp x0 k).trans (hx0_norm.trans hx_U)
  have hb_U : ∀ k : Fin n, |b k| ≤ U := fun k ↦
    ((abs_apply_le_norm_toLp b k).trans hb_hi).trans (by linarith)
  have hAx0_U : ∀ k : Fin n, |(A *ᵥ x0) k| ≤ U := fun k ↦
    calc |(A *ᵥ x0) k| = |∑ c : Fin n, A k c * x0 c| := rfl
      _ ≤ ∑ c : Fin n, |A k c * x0 c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ U := hsum k
  exact ⟨hsum, hA_U, hx0_U, hb_U, hAx0_U⟩

/-- Uniform `cgParamU` bounds on all exact CG intermediate quantities before the first accurate
iterate. -/
theorem exactHscgIter_step_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b x0 : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {i : ℕ}
    (hbad : ∀ m ≤ i,
      (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖) :
    let U := cgParamU A b x0 ε
    let xi := (exactHscgIter A b x0 i).1
    let ri := (exactHscgIter A b x0 i).2.1
    let pi := (exactHscgIter A b x0 i).2.2
    let qi := A *ᵥ pi
    let ai := exactHscgAlpha A ri pi
    let bi := exactHscgBeta A ri pi
    let rNext := (exactHscgIter A b x0 (i + 1)).2.1
    (∀ r : Fin n, (∑ c : Fin n, |A r c * pi c|) ≤ U) ∧
    (∑ k : Fin n, |ri k * ri k|) ≤ U ∧
    (∑ k : Fin n, |qi k * pi k|) ≤ U ∧
    (∀ k : Fin n, |xi k| ≤ U) ∧ (∀ k : Fin n, |ri k| ≤ U) ∧
    (∀ k : Fin n, |pi k| ≤ U) ∧ (∀ k : Fin n, |qi k| ≤ U) ∧
    (∀ k : Fin n, |rNext k| ≤ U) ∧ |ri ⬝ᵥ ri| ≤ U ∧ |qi ⬝ᵥ pi| ≤ U ∧
    |ai| ≤ U ∧ |bi| ≤ U ∧ (∀ k : Fin n, |ai * pi k| ≤ U) ∧
    (∀ k : Fin n, |ai * qi k| ≤ U) ∧ (∀ k : Fin n, |bi * pi k| ≤ U) := by
  dsimp only
  set U := cgParamU A b x0 ε
  set xi := (exactHscgIter A b x0 i).1
  set ri := (exactHscgIter A b x0 i).2.1
  set pi := (exactHscgIter A b x0 i).2.2
  set qi := A *ᵥ pi
  set ai := exactHscgAlpha A ri pi
  set bi := exactHscgBeta A ri pi
  set rNext := (exactHscgIter A b x0 (i + 1)).2.1
  have hn : Nonempty (Fin n) := ⟨⟨0, one_le_n_of_ne_zero hb⟩⟩
  have hκ : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hχ : 1 ≤ cgChi A b x0 := one_le_cgChi A b x0
  have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
  have hP_ge : 1 ≤ cgParamP A b x0 := by
    rw [cgParamP_def]; exact one_le_mul_of_one_le_of_one_le hκ hχ
  have hP_nn : 0 ≤ cgParamP A b x0 := by linarith
  have hG_eq : cgParamG A = Matrix.l2CondNumber A := cgParamG_def A
  have hU_parts : cgParamP A b x0 ≤ U ∧ cgParamP A b x0 ^ 2 ≤ U ∧
      Matrix.l2CondNumber A * cgChi A b x0 ^ 2 ≤ U ∧
      2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) ≤ U ∧
      2 * Matrix.l2CondNumber A ≤ U ∧ cgParamG A ≤ U ∧
      2 * Matrix.l2CondNumber A * cgParamP A b x0 ≤ U ∧ cgParamG A * cgParamP A b x0 ≤ U := by
    have hP_sq : cgParamP A b x0 ≤ cgParamP A b x0 ^ 2 := by nlinarith
    have h2κP : 2 * Matrix.l2CondNumber A * cgParamP A b x0 ≤
        (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by
      rw [hG_eq]; nlinarith
    have hGP : cgParamG A * cgParamP A b x0 ≤
        (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by
      rw [hG_eq]; nlinarith
    have h2κ_le : 2 * Matrix.l2CondNumber A ≤ 2 * Matrix.l2CondNumber A * cgParamP A b x0 :=
      le_mul_of_one_le_right (by linarith) hP_ge
    have hG_le : cgParamG A ≤ cgParamG A * cgParamP A b x0 := by
      rw [hG_eq]; exact le_mul_of_one_le_right (by linarith) hP_ge
    have : 0 ≤ 2 + (cgParamD A ε)⁻¹ := by linarith [inv_nonneg.mpr hd_pos.le]
    have : 0 ≤ Matrix.l2CondNumber A * cgChi A b x0 ^ 2 := by positivity
    have : 0 ≤ 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) := by positivity
    have : 0 ≤ cgParamP A b x0 ^ 2 := sq_nonneg _
    have : 0 ≤ (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by
      rw [hG_eq]; positivity
    rw [show U = cgParamU A b x0 ε from rfl, cgParamU_def]
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hne : ∀ m < i, (exactHscgIter A b x0 m).2.1 ≠ 0 := by
    intro m hm h0
    have hq := cgParamQ_lt_norm_exactHscgIter_res hb_lo hε_pos hε_le (hbad m hm.le)
    rw [h0] at hq
    simp [cgParamQ_def] at hq
    linarith [cgDyadicTol_pos ε]
  have hx_norm := norm_exactHscgIter_x_le hA hb hA_lo hb_hi x0 i
  have hr_norm := norm_exactHscgIter_res_le_cgParamR hA hb hb_hi x0 i
  have hrNext_norm := norm_exactHscgIter_res_le_cgParamR hA hb hb_hi x0 (i + 1)
  have hp_norm := (norm_exactHscgIter_p_bounds hA hb hb_hi x0 hne).2.2
  have hR_le_P : cgParamR A b x0 ≤ cgParamP A b x0 := by
    rw [cgParamR_def, cgParamP_def]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
      (by positivity)
  have hstep_bds := exactHscgIter_step_and_divisor_bounds hA hb hA_lo hb_lo hb_hi hε_pos hε_le hbad
  dsimp only at hstep_bds
  obtain ⟨ha_pos, ha_le, hb_nn, hb_le, -, -⟩ := hstep_bds
  have hqi_norm : ‖(WithLp.toLp 2 qi : EuclideanSpace ℝ (Fin n))‖ ≤ cgParamP A b x0 := by
    have hm := A.l2_opNorm_mulVec (WithLp.toLp 2 pi)
    have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ pi) = WithLp.toLp 2 qi := rfl
    rw [heq] at hm
    calc ‖(WithLp.toLp 2 qi : EuclideanSpace ℝ (Fin n))‖
        ≤ ‖A‖ * ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ := hm
      _ ≤ 1 * cgParamP A b x0 := mul_le_mul hA_hi hp_norm (norm_nonneg _) zero_le_one
      _ = cgParamP A b x0 := one_mul _
  have hsum_Api : ∀ r : Fin n, (∑ c : Fin n, |A r c * pi c|) ≤ U := fun r ↦
    calc ∑ c : Fin n, |A r c * pi c|
        ≤ ‖(WithLp.toLp 2 (A r) : EuclideanSpace ℝ (Fin n))‖ *
            ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ := sum_abs_mul_le_norm_toLp _ _
      _ ≤ 1 * cgParamP A b x0 :=
          mul_le_mul ((norm_row_le_opNorm A r).trans hA_hi) hp_norm (norm_nonneg _) zero_le_one
      _ ≤ U := by linarith [hU_parts.1]
  have hsum_rr : (∑ k : Fin n, |ri k * ri k|) ≤ U := by
    rw [sum_abs_mul_self_eq_norm_sq]
    calc ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖ ^ 2
        ≤ cgParamR A b x0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_norm 2
      _ = Matrix.l2CondNumber A * cgChi A b x0 ^ 2 := by
          rw [cgParamR_def, mul_pow, Real.sq_sqrt (by linarith)]
      _ ≤ U := hU_parts.2.2.1
  have hsum_qp : (∑ k : Fin n, |qi k * pi k|) ≤ U := by
    calc ∑ k : Fin n, |qi k * pi k|
        ≤ ‖(WithLp.toLp 2 qi : EuclideanSpace ℝ (Fin n))‖ *
            ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ := sum_abs_mul_le_norm_toLp _ _
      _ ≤ cgParamP A b x0 * cgParamP A b x0 :=
          mul_le_mul hqi_norm hp_norm (norm_nonneg _) hP_nn
      _ = cgParamP A b x0 ^ 2 := (pow_two _).symm
      _ ≤ U := hU_parts.2.1
  refine ⟨hsum_Api, hsum_rr, hsum_qp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k ↦ (abs_apply_le_norm_toLp xi k).trans (hx_norm.trans hU_parts.2.2.2.1)
  · exact fun k ↦ (abs_apply_le_norm_toLp ri k).trans ((hr_norm.trans hR_le_P).trans hU_parts.1)
  · exact fun k ↦ (abs_apply_le_norm_toLp pi k).trans (hp_norm.trans hU_parts.1)
  · exact fun k ↦ (abs_apply_le_norm_toLp qi k).trans (hqi_norm.trans hU_parts.1)
  · exact fun k ↦ (abs_apply_le_norm_toLp rNext k).trans
      ((hrNext_norm.trans hR_le_P).trans hU_parts.1)
  · rw [dotProduct]; exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_rr
  · rw [dotProduct]; exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_qp
  · rw [abs_of_pos ha_pos]; exact ha_le.trans hU_parts.2.2.2.2.1
  · rw [abs_of_nonneg hb_nn]; exact hb_le.trans hU_parts.2.2.2.2.2.1
  · intro k; rw [abs_mul, abs_of_pos ha_pos]
    exact (mul_le_mul ha_le ((abs_apply_le_norm_toLp pi k).trans hp_norm)
      (abs_nonneg _) (by linarith)).trans hU_parts.2.2.2.2.2.2.1
  · intro k; rw [abs_mul, abs_of_pos ha_pos]
    exact (mul_le_mul ha_le ((abs_apply_le_norm_toLp qi k).trans hqi_norm)
      (abs_nonneg _) (by linarith)).trans hU_parts.2.2.2.2.2.2.1
  · intro k; rw [abs_mul, abs_of_nonneg hb_nn]
    exact (mul_le_mul hb_le ((abs_apply_le_norm_toLp pi k).trans hp_norm)
      (abs_nonneg _) (by rw [hG_eq]; linarith)).trans hU_parts.2.2.2.2.2.2.2

/-- Operation count identity `2 n^2 + n (2 n^2 + 11 n - 1) = cgOpCount n`
(`\label{eq:operation-count}`). -/
theorem cgOpCount_eq_init_add_mul (n : ℕ) :
    2 * n ^ 2 + n * (2 * n ^ 2 + 11 * n - 1) = cgOpCount n := by
  rw [cgOpCount_def]
  cases n with
  | zero => simp
  | succ m =>
    have hsub1 : 1 ≤ 2 * (m + 1) ^ 2 + 11 * (m + 1) := by nlinarith
    have hsub2 : m + 1 ≤ 2 * (m + 1) ^ 3 + 13 * (m + 1) ^ 2 := by nlinarith
    zify [hsub1, hsub2]
    ring

end ExactIntermediateBounds

end Papers.arxiv_2609_08066
