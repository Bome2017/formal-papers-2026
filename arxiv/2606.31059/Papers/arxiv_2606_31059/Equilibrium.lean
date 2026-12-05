module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxin Lu, Jiwei Jia, Young Ju Lee,
   "Beyond binary scission: a generalized three-species cascade breakage model for wormlike
   micellar solutions", arXiv:2606.31059 (v1), https://arxiv.org/abs/2606.31059v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_31059.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quiescent Equilibrium State and Benchmark Non-Vacuity

This module formalizes the quiescent thermodynamic equilibrium densities and conformation
tensors of the three-species cascade breakage model in Rongxin Lu, Jiwei Jia, and Young Ju Lee,
*Beyond binary scission: a generalized three-species cascade breakage model for wormlike micellar
solutions* (`arXiv:2606.31059v1`, Section 2.1, lines 257–276, and Section 3, line 281).

## Main declarations

- `eqTensorA`, `CascadeCoefficients.eqDensityB`, `CascadeCoefficients.eqDensityC`,
  `CascadeCoefficients.eqTensorB`, `CascadeCoefficients.eqTensorC`: closed-form equilibrium
  number densities `n_B^0, n_C^0` and conformation tensors `A_eq, B_eq, C_eq`.
- `CascadeCoefficients.eqDensityC_radicand_pos`: automatic positivity of
  `q c_{4,eq} + c_{1,eq} n_B^0 - α c_{4,eq}` from mass conservation `p α + β = p q` and `β > 0`.
- `CascadeCoefficients.IsQuiescentEquilibrium`, `cascade_linear_unique`,
  `CascadeCoefficients.quiescent_equilibrium_unique`,
  `CascadeCoefficients.quiescent_equilibrium_extraStress_zero`: existence, uniqueness, and
  stress-free characterization of the quiescent equilibrium steady state.
- `benchmarkCoefficients`, `benchmarkCoefficients_equilibrium_nonvacuous`: concrete benchmark
  witness (`p = 2, q = 3, α = 2, β = 2`) verifying joint non-vacuity.

## Source correspondence

- `PR-manuscript.tex` (Section 2.1, lines 257–276; Section 3,
  line 281)
-/

namespace Papers.arxiv_2606_31059

open Matrix

public section

/-- Equilibrium conformation tensor `A_eq = I` (`PR-manuscript.tex`, line 275). -/
def eqTensorA : Matrix (Fin 3) (Fin 3) ℝ := 1

lemma eqTensorA_def : eqTensorA = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold eqTensorA; rfl

namespace CascadeCoefficients

/-- Equilibrium dimensionless number density `n_B^0 = (q! c_{4,eq} / c_{2,eq})^{1/q}` of species
`B` normalized by `n_A^0 = 1` (`PR-manuscript.tex`, line 260). -/
noncomputable def eqDensityB (P : CascadeCoefficients) : ℝ :=
  ((Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq) ^ ((P.q : ℝ)⁻¹)

lemma eqDensityB_def (P : CascadeCoefficients) :
    P.eqDensityB = ((Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq) ^ ((P.q : ℝ)⁻¹) := by
  unfold eqDensityB; rfl

lemma eqDensityB_pos (P : CascadeCoefficients) : 0 < P.eqDensityB := by
  have hfac : (0 : ℝ) < (Nat.factorial P.q : ℝ) := by exact_mod_cast Nat.factorial_pos P.q
  have hc4 := P.hc4_pos
  have hc2 := P.hc2_pos
  exact Real.rpow_pos_of_pos (by positivity) _

lemma eqDensityB_pow_q (P : CascadeCoefficients) :
    P.eqDensityB ^ P.q = (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
  have hfac : (0 : ℝ) < (Nat.factorial P.q : ℝ) := by exact_mod_cast Nat.factorial_pos P.q
  have hbase : 0 ≤ (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
    have := P.hc4_pos; have := P.hc2_pos; positivity
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hq; omega : P.q ≠ 0)
  rw [eqDensityB_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase, inv_mul_cancel₀ hq_ne,
    Real.rpow_one]

/-- Mass conservation `p α + β = p q` (`β > 0`) guarantees
`q c_{4,eq} + c_{1,eq} n_B^0 - α c_{4,eq} > 0` unconditionally for all `CascadeCoefficients`. -/
lemma eqDensityC_radicand_pos (P : CascadeCoefficients) :
    0 < (P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq := by
  have hqα : 0 < (P.q : ℝ) - P.α := sub_pos.mpr P.alpha_lt_q
  have hc4 := P.hc4_pos
  have hc1 := P.hc1_pos
  have hnB := P.eqDensityB_pos
  have hid : (P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq =
      ((P.q : ℝ) - P.α) * P.c4Eq + P.c1Eq * P.eqDensityB := by ring
  rw [hid]
  positivity

/-- Equilibrium dimensionless number density
`n_C^0 = (p! (q c_{4,eq} + c_{1,eq} n_B^0 - α c_{4,eq}) / c_{3,eq})^{1/p}` of species `C`
(`PR-manuscript.tex`, line 263). -/
noncomputable def eqDensityC (P : CascadeCoefficients) : ℝ :=
  ((Nat.factorial P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
    P.c3Eq) ^ ((P.p : ℝ)⁻¹)

lemma eqDensityC_def (P : CascadeCoefficients) :
    P.eqDensityC =
      ((Nat.factorial P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
        P.c3Eq) ^ ((P.p : ℝ)⁻¹) := by
  unfold eqDensityC; rfl

lemma eqDensityC_pos (P : CascadeCoefficients) : 0 < P.eqDensityC := by
  have hfac : (0 : ℝ) < (Nat.factorial P.p : ℝ) := by exact_mod_cast Nat.factorial_pos P.p
  have hnum := P.eqDensityC_radicand_pos
  have hc3 := P.hc3_pos
  exact Real.rpow_pos_of_pos (by positivity) _

lemma eqDensityC_pow_p (P : CascadeCoefficients) :
    P.eqDensityC ^ P.p =
      (Nat.factorial P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
        P.c3Eq := by
  have hfac : (0 : ℝ) < (Nat.factorial P.p : ℝ) := by exact_mod_cast Nat.factorial_pos P.p
  have hnum := le_of_lt P.eqDensityC_radicand_pos
  have hbase : 0 ≤ (Nat.factorial P.p : ℝ) *
      ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq := by
    have := P.hc3_pos; positivity
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hp; omega : P.p ≠ 0)
  rw [eqDensityC_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase, inv_mul_cancel₀ hp_ne,
    Real.rpow_one]

/-- Equilibrium conformation tensor `B_eq = (n_B^0 / q) I` (`PR-manuscript.tex`, line 275). -/
noncomputable def eqTensorB (P : CascadeCoefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  (P.eqDensityB / (P.q : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma eqTensorB_def (P : CascadeCoefficients) :
    P.eqTensorB = (P.eqDensityB / (P.q : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold eqTensorB; rfl

/-- Equilibrium conformation tensor `C_eq = (n_C^0 / (p q)) I` (`PR-manuscript.tex`, line 275). -/
noncomputable def eqTensorC (P : CascadeCoefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma eqTensorC_def (P : CascadeCoefficients) :
    P.eqTensorC = (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold eqTensorC; rfl

/-- Stationary homogeneous quiescent state condition (`v = 0`, `γ̇ = 0`, `∇ = 0` in Eqs. (4)–(5)
with normalized gel concentration `n_A = 1`). -/
def IsQuiescentEquilibrium (P : CascadeCoefficients) (nA nB nC : ℝ)
    (A B C : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  nA = 1 ∧ 0 < nB ∧ 0 < nC ∧
  P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) - P.c4Eq * nA = 0 ∧
  -P.c1Eq * nB - P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) +
    P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) + P.α * P.c4Eq * nA = 0 ∧
  (P.p : ℝ) * P.c1Eq * nB - P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) +
    P.β * P.c4Eq * nA = 0 ∧
  A - nA • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
    (P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) • B - P.c4Eq • A ∧
  B - (nB / (P.q : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
    (-(P.q : ℝ) * P.epsB * P.c1Eq) • B -
    ((P.q : ℝ) * P.epsB * P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) • B +
    ((P.q : ℝ) * P.epsB * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) • C +
    (P.α * P.epsB * P.c4Eq) • A ∧
  C - (nC / ((P.p : ℝ) * (P.q : ℝ))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
    ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq) • B -
    ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) • C +
    (P.β * P.epsC * P.c4Eq) • A

lemma IsQuiescentEquilibrium_def (P : CascadeCoefficients) (nA nB nC : ℝ)
    (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    P.IsQuiescentEquilibrium nA nB nC A B C ↔
      nA = 1 ∧ 0 < nB ∧ 0 < nC ∧
      P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) - P.c4Eq * nA = 0 ∧
      -P.c1Eq * nB - P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) +
        P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) + P.α * P.c4Eq * nA = 0 ∧
      (P.p : ℝ) * P.c1Eq * nB - P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) +
        P.β * P.c4Eq * nA = 0 ∧
      A - nA • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        (P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) • B - P.c4Eq • A ∧
      B - (nB / (P.q : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        (-(P.q : ℝ) * P.epsB * P.c1Eq) • B -
        ((P.q : ℝ) * P.epsB * P.c2Eq * nB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) • B +
        ((P.q : ℝ) * P.epsB * P.c3Eq * nC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) • C +
        (P.α * P.epsB * P.c4Eq) • A ∧
      C - (nC / ((P.p : ℝ) * (P.q : ℝ))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq) • B -
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * nC ^ (P.p - 1) /
          (Nat.factorial (P.p - 1) : ℝ)) • C +
        (P.β * P.epsC * P.c4Eq) • A := by
  unfold IsQuiescentEquilibrium; rfl

end CascadeCoefficients

private lemma inv_rpow_eq_iff_pow_eq {x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hy : 0 < y) :
    y = x ^ ((n : ℝ)⁻¹) ↔ y ^ n = x := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · intro h
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hn_ne, Real.rpow_one]
  · intro h
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy), mul_inv_cancel₀ hn_ne,
      Real.rpow_one]

/-- Strictly diagonally-dominant M-matrix elimination for the linearized 3-species reaction
coupling system (`n_A = 1` equilibrium scaling): forces the unique homogeneous solution `(0, 0, 0)`
and yields strict positivity of components when right-hand sides are positive. -/
theorem cascade_linear_unique {q p nB nC rA rB rC epsB epsC α β a b c : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hnB : 0 < nB) (hnC : 0 < nC)
    (hrA : 0 < rA) (hrC : 0 < rC)
    (hepsB : 0 < epsB) (hepsC : 0 < epsC) (hα : 0 < α) (hβ : 0 < β)
    (hmass : p * α + β = p * q)
    (hrC_def : rC * nC = p * (q * rA + rB * nB - α * rA))
    (hb_rel : (1 + rA) * b = (q * rA / nB) * a)
    (hc_rel : (1 + p * q * epsC * rC) * c = (p * q * epsC * rB) * a + (β * epsC * rA) * b)
    (ha_rel : (1 + q * epsB * rB + q * epsB * (q * rA / nB)) * a =
      (q * epsB * rC) * c + (α * epsB * rA) * b) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hnB_ne : nB ≠ 0 := ne_of_gt hnB
  have hnC_ne : nC ≠ 0 := ne_of_gt hnC
  have hdetA : 0 < 1 + rA := by positivity
  have hdetC : 0 < 1 + p * q * epsC * rC := by positivity
  have hdetA_ne : 1 + rA ≠ 0 := ne_of_gt hdetA
  have hdetC_ne : 1 + p * q * epsC * rC ≠ 0 := ne_of_gt hdetC
  have hb_eq : b = ((q * rA / nB) / (1 + rA)) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hdetA_ne]
    linarith
  have hc_eq : c =
      (((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) /
        (1 + p * q * epsC * rC)) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hdetC_ne]
    have hmul :
        ((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) * a =
          (p * q * epsC * rB) * a + (β * epsC * rA) * b := by
      rw [hb_eq]; ring
    linarith
  have hkAB_lt : (q * rA / nB) / (1 + rA) < q / nB := by
    rw [div_lt_iff₀ hdetA]
    have hpos : 0 < q / nB := by positivity
    have hq_mul : q * rA / nB = (q / nB) * rA := by ring
    rw [hq_mul]
    nlinarith
  have hkAC_lt :
      ((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) /
        (1 + p * q * epsC * rC) < nC / (p * nB) := by
    rw [div_lt_iff₀ hdetC]
    have hnum_lt :
        (p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA)) <
          (p * q * epsC * rB) + (β * epsC * rA) * (q / nB) :=
      add_lt_add_right (mul_lt_mul_of_pos_left hkAB_lt (by positivity)) (p * q * epsC * rB)
    have hnum_id :
        ((p * q * epsC * rB) + (β * epsC * rA) * (q / nB)) * (p * nB) =
          (p * q * epsC * rC) * nC := by
      field_simp
      linear_combination rA * hmass - hrC_def
    have hden_pos : 0 < p * nB := by positivity
    have hstep1 :
        ((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) * (p * nB) <
          (p * q * epsC * rC) * nC := by nlinarith
    have hstep2 : (p * q * epsC * rC) * nC < nC * (1 + p * q * epsC * rC) := by nlinarith
    have hstep3 :
        ((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) * (p * nB) <
          (nC / (p * nB) * (1 + p * q * epsC * rC)) * (p * nB) := by
      have hdiv_cancel :
          (nC / (p * nB) * (1 + p * q * epsC * rC)) * (p * nB) =
            nC * (1 + p * q * epsC * rC) := by field_simp
      linarith
    exact lt_of_mul_lt_mul_right hstep3 (le_of_lt hden_pos)
  have hcontr :
      (q * epsB * rC) *
          (((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) /
            (1 + p * q * epsC * rC)) +
        (α * epsB * rA) * ((q * rA / nB) / (1 + rA)) <
      1 + q * epsB * rB + q * epsB * (q * rA / nB) := by
    have h1 :
        (q * epsB * rC) *
            (((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) /
              (1 + p * q * epsC * rC)) +
          (α * epsB * rA) * ((q * rA / nB) / (1 + rA)) <
        (q * epsB * rC) * (nC / (p * nB)) + (α * epsB * rA) * (q / nB) :=
      add_lt_add (mul_lt_mul_of_pos_left hkAC_lt (by positivity))
        (mul_lt_mul_of_pos_left hkAB_lt (by positivity))
    have h2 :
        (q * epsB * rC) * (nC / (p * nB)) + (α * epsB * rA) * (q / nB) =
          q * epsB * rB + q * epsB * (q * rA / nB) := by
      field_simp
      linear_combination hrC_def
    linarith
  rw [hb_eq, hc_eq] at ha_rel
  have ha0 : a = 0 := by
    by_contra hne
    have hpos_sq : 0 < a ^ 2 := sq_pos_of_ne_zero hne
    have hlhs_eq :
        (1 + q * epsB * rB + q * epsB * (q * rA / nB)) * a ^ 2 =
          ((q * epsB * rC) *
              (((p * q * epsC * rB) + (β * epsC * rA) * ((q * rA / nB) / (1 + rA))) /
                (1 + p * q * epsC * rC)) +
            (α * epsB * rA) * ((q * rA / nB) / (1 + rA))) * a ^ 2 := by
      linear_combination a * ha_rel
    nlinarith
  exact ⟨ha0, by rw [hb_eq, ha0, mul_zero], by rw [hc_eq, ha0, mul_zero]⟩

namespace CascadeCoefficients

/-- **Existence and uniqueness of the quiescent equilibrium state** (`PR-manuscript.tex`,
Section 2.1, lines 257–276): `(1, n_B^0, n_C^0, A_eq, B_eq, C_eq)` is the unique positive
stationary solution of the dimensionless quiescent constitutive equations. -/
theorem quiescent_equilibrium_unique (P : CascadeCoefficients)
    (nA nB nC : ℝ) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    P.IsQuiescentEquilibrium nA nB nC A B C ↔
      nA = 1 ∧ nB = P.eqDensityB ∧ nC = P.eqDensityC ∧
      A = eqTensorA ∧ B = P.eqTensorB ∧ C = P.eqTensorC := by
  have hnum := P.eqDensityC_radicand_pos
  have hq0 : P.q ≠ 0 := by have := P.hq; omega
  have hp0 : P.p ≠ 0 := by have := P.hp; omega
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by omega : 0 < P.q)
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by omega : 0 < P.p)
  have hq_fac : (Nat.factorial P.q : ℝ) = (P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hq0).symm
  have hp_fac : (Nat.factorial P.p : ℝ) = (P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp0).symm
  have hq_fac_pos : (0 : ℝ) < (Nat.factorial P.q : ℝ) := by exact_mod_cast Nat.factorial_pos P.q
  have hp_fac_pos : (0 : ℝ) < (Nat.factorial P.p : ℝ) := by exact_mod_cast Nat.factorial_pos P.p
  have hq1_fac_pos : (0 : ℝ) < (Nat.factorial (P.q - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (P.q - 1)
  have hp1_fac_pos : (0 : ℝ) < (Nat.factorial (P.p - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (P.p - 1)
  have hc1 := P.hc1_pos
  have hc2 := P.hc2_pos
  have hc3 := P.hc3_pos
  have hc4 := P.hc4_pos
  have hepsB := P.epsB_pos
  have hepsC := P.hepsC_pos
  have hmass := P.hmass
  constructor
  · rintro ⟨hnA, hnB, hnC, h1, h2, h3, hA, hB, hC⟩
    subst hnA
    have hnB_pow : nB ^ P.q = (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
      have hnumB : P.c2Eq * nB ^ P.q = (Nat.factorial P.q : ℝ) * P.c4Eq := by
        have h1' : P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) = P.c4Eq := by linarith
        rw [div_eq_iff (ne_of_gt hq_fac_pos)] at h1'
        linarith
      rw [eq_div_iff (ne_of_gt hc2)]
      linarith
    have hnB_eq : nB = P.eqDensityB := by
      rw [eqDensityB_def, inv_rpow_eq_iff_pow_eq P.hq (by positivity) hnB]
      exact hnB_pow
    subst hnB_eq
    have hnC_pow : nC ^ P.p =
        (Nat.factorial P.p : ℝ) *
          ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq := by
      have hsub1 : P.c2Eq * P.eqDensityB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) =
          (P.q : ℝ) * P.c4Eq := by
        rw [hnB_pow, hq_fac]
        field_simp
      rw [hsub1] at h2
      have hnumC : P.c3Eq * nC ^ P.p =
          (Nat.factorial P.p : ℝ) *
            ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
        have h2' : P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) =
            (P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq := by linarith
        rw [div_eq_iff (ne_of_gt hp_fac_pos)] at h2'
        linarith
      rw [eq_div_iff (ne_of_gt hc3)]
      linarith
    have hnC_eq : nC = P.eqDensityC := by
      rw [eqDensityC_def, inv_rpow_eq_iff_pow_eq P.hp (by positivity) hnC]
      exact hnC_pow
    subst hnC_eq
    have hq_pred : P.q - 1 + 1 = P.q := Nat.sub_add_cancel P.hq
    have hp_pred : P.p - 1 + 1 = P.p := Nat.sub_add_cancel P.hp
    have hnB_pred : P.eqDensityB ^ (P.q - 1) * P.eqDensityB =
        (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
      rw [← pow_succ, hq_pred, hnB_pow]
    have hnC_pred : P.eqDensityC ^ (P.p - 1) * P.eqDensityC =
        (Nat.factorial P.p : ℝ) *
          ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq := by
      rw [← pow_succ, hp_pred, hnC_pow]
    have hcoeffA : P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) =
        (P.q : ℝ) * P.c4Eq / P.eqDensityB := by
      have hnB_ne : P.eqDensityB ≠ 0 := ne_of_gt hnB
      rw [eq_div_iff hnB_ne]
      calc P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) * P.eqDensityB
          = P.c2Eq * (P.eqDensityB ^ (P.q - 1) * P.eqDensityB) /
              (Nat.factorial (P.q - 1) : ℝ) := by ring
        _ = P.c2Eq * ((Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq) /
              (Nat.factorial (P.q - 1) : ℝ) := by rw [hnB_pred]
        _ = (P.q : ℝ) * P.c4Eq := by rw [hq_fac]; field_simp
    have hcoeffC : P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) =
        (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
          P.eqDensityC := by
      have hnC_ne : P.eqDensityC ≠ 0 := ne_of_gt hnC
      rw [eq_div_iff hnC_ne]
      calc P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) * P.eqDensityC
          = P.c3Eq * (P.eqDensityC ^ (P.p - 1) * P.eqDensityC) /
              (Nat.factorial (P.p - 1) : ℝ) := by ring
        _ = P.c3Eq * ((Nat.factorial P.p : ℝ) *
              ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq) /
              (Nat.factorial (P.p - 1) : ℝ) := by rw [hnC_pred]
        _ = (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
              rw [hp_fac]; field_simp
    have hEntry : ∀ i j : Fin 3,
        B i j = P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0) ∧
        A i j = (if i = j then 1 else 0) ∧
        C i j = P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then 1 else 0) := by
      intro i j
      have hAij := congr_fun (congr_fun hA i) j
      have hBij := congr_fun (congr_fun hB i) j
      have hCij := congr_fun (congr_fun hC i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, one_mul] at hAij hBij hCij
      rw [hcoeffA] at hAij
      have hBij_coeff :
          (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) /
            (Nat.factorial (P.q - 1) : ℝ) =
          (P.q : ℝ) * P.epsB * ((P.q : ℝ) * P.c4Eq / P.eqDensityB) := by
        rw [← hcoeffA]; ring
      have hBij_coeffC :
          (P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
            (Nat.factorial (P.p - 1) : ℝ) =
          (P.q : ℝ) * P.epsB *
            ((P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
              P.eqDensityC) := by
        rw [← hcoeffC]; ring
      have hCij_coeff :
          (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
            (Nat.factorial (P.p - 1) : ℝ) =
          (P.p : ℝ) * (P.q : ℝ) * P.epsC *
            ((P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
              P.eqDensityC) := by
        rw [← hcoeffC]; ring
      rw [hBij_coeff, hBij_coeffC] at hBij
      rw [hCij_coeff] at hCij
      have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hp_ne : (P.p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hnB_ne : P.eqDensityB ≠ 0 := ne_of_gt hnB
      have hnC_ne : P.eqDensityC ≠ 0 := ne_of_gt hnC
      have hrC_pos :
          0 < (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
            P.eqDensityC := by positivity
      have hrC_def :
          ((P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
              P.eqDensityC) * P.eqDensityC =
            (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
        field_simp
      have huniq := cascade_linear_unique hq_pos hp_pos hnB hnC hc4 hrC_pos hepsB hepsC
        P.hα P.hβ hmass hrC_def
        (a := B i j - (P.eqDensityB / (P.q : ℝ)) * (if i = j then 1 else 0))
        (b := A i j - (if i = j then 1 else 0))
        (c := C i j - (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) * (if i = j then 1 else 0))
        (by
          have hid : ((P.q : ℝ) * P.c4Eq / P.eqDensityB) *
              ((P.eqDensityB / (P.q : ℝ)) * (if i = j then 1 else 0)) =
              P.c4Eq * (if i = j then 1 else 0) := by field_simp
          linarith)
        (by
          have hC_bal :
              (P.p : ℝ) * (P.q : ℝ) * P.epsC *
                ((P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
                  P.eqDensityC) *
                (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then 1 else 0)) =
              (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq *
                (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) +
                P.β * P.epsC * P.c4Eq * (if i = j then 1 else 0) := by
            field_simp
            linear_combination P.c4Eq * (if i = j then (1 : ℝ) else 0) * (-hmass)
          linarith)
        (by
          have hB_bal :
              (-(P.q : ℝ) * P.epsB * P.c1Eq) *
                  (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) -
                (P.q : ℝ) * P.epsB * ((P.q : ℝ) * P.c4Eq / P.eqDensityB) *
                  (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) +
                (P.q : ℝ) * P.epsB *
                  ((P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
                    P.eqDensityC) *
                  (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then 1 else 0)) +
                P.α * P.epsB * P.c4Eq * (if i = j then 1 else 0) = 0 := by
            field_simp; ring
          linarith)
      exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2.1, sub_eq_zero.mp huniq.2.2⟩
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · ext i j; exact (hEntry i j).2.1
    · ext i j; exact (hEntry i j).1
    · ext i j; exact (hEntry i j).2.2
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hnB_pos := P.eqDensityB_pos
    have hnC_pos := P.eqDensityC_pos
    have hnB_pow := P.eqDensityB_pow_q
    have hnC_pow := P.eqDensityC_pow_p
    have hq_pred : P.q - 1 + 1 = P.q := Nat.sub_add_cancel P.hq
    have hp_pred : P.p - 1 + 1 = P.p := Nat.sub_add_cancel P.hp
    have hnB_pred : P.eqDensityB ^ (P.q - 1) * P.eqDensityB =
        (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
      rw [← pow_succ, hq_pred, hnB_pow]
    have hnC_pred : P.eqDensityC ^ (P.p - 1) * P.eqDensityC =
        (Nat.factorial P.p : ℝ) *
          ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq := by
      rw [← pow_succ, hp_pred, hnC_pow]
    refine ⟨rfl, hnB_pos, hnC_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnB_pow]; field_simp; ring
    · rw [hnB_pow, hnC_pow, hq_fac, hp_fac]; field_simp; ring
    · rw [hnC_pow, hp_fac]; field_simp; linear_combination P.c4Eq * hmass
    · ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_mul,
        eqTensorA, eqTensorB]
      have hnB_ne : P.eqDensityB ≠ 0 := ne_of_gt hnB_pos
      have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
      calc (if i = j then (1 : ℝ) else 0) - (if i = j then 1 else 0) = 0 := sub_self _
        _ = (P.c2Eq * (P.eqDensityB ^ (P.q - 1) * P.eqDensityB) /
              ((P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ)) - P.c4Eq) *
              (if i = j then 1 else 0) := by
            rw [hnB_pred, hq_fac]; field_simp; ring
        _ = P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
              (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) -
              P.c4Eq * (if i = j then 1 else 0) := by ring
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, eqTensorA, eqTensorB, eqTensorC]
      have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hp_ne : (P.p : ℝ) ≠ 0 := ne_of_gt hp_pos
      calc P.eqDensityB / (P.q : ℝ) * (if i = j then (1 : ℝ) else 0) -
            P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0) = 0 := sub_self _
        _ = P.epsB * (-P.c1Eq * P.eqDensityB -
              P.c2Eq * (P.eqDensityB ^ (P.q - 1) * P.eqDensityB) /
                (Nat.factorial (P.q - 1) : ℝ) +
              P.c3Eq * (P.eqDensityC ^ (P.p - 1) * P.eqDensityC) /
                ((P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ)) +
              P.α * P.c4Eq) * (if i = j then 1 else 0) := by
            rw [hnB_pred, hnC_pred, hq_fac, hp_fac]; field_simp; ring
        _ = -(P.q : ℝ) * P.epsB * P.c1Eq * (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) -
            (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) /
              (Nat.factorial (P.q - 1) : ℝ) *
              (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) +
            (P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
              (Nat.factorial (P.p - 1) : ℝ) *
              (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then 1 else 0)) +
            P.α * P.epsB * P.c4Eq * (if i = j then 1 else 0) := by field_simp
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, eqTensorA, eqTensorB, eqTensorC]
      have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hp_ne : (P.p : ℝ) ≠ 0 := ne_of_gt hp_pos
      calc P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then (1 : ℝ) else 0) -
            P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then 1 else 0) = 0 := sub_self _
        _ = P.epsC * ((P.p : ℝ) * P.c1Eq * P.eqDensityB -
              P.c3Eq * (P.eqDensityC ^ (P.p - 1) * P.eqDensityC) /
                (Nat.factorial (P.p - 1) : ℝ) +
              P.β * P.c4Eq) * (if i = j then 1 else 0) := by
            rw [hnC_pred, hp_fac]
            field_simp
            linear_combination P.epsC * P.c4Eq * (if i = j then (1 : ℝ) else 0) * (-hmass)
        _ = (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq *
              (P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) -
            (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
              (Nat.factorial (P.p - 1) : ℝ) *
              (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * (if i = j then 1 else 0)) +
            P.β * P.epsC * P.c4Eq * (if i = j then 1 else 0) := by field_simp

/-- At the quiescent equilibrium state, the dimensionless polymer extra stress `τ_eq` vanishes
identically (`PR-manuscript.tex`, line 275). -/
theorem quiescent_equilibrium_extraStress_zero (P : CascadeCoefficients) :
    P.extraStress 1 P.eqDensityB P.eqDensityC eqTensorA P.eqTensorB P.eqTensorC = 0 := by
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hq; omega : P.q ≠ 0)
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hp; omega : P.p ≠ 0)
  ext i j
  simp only [extraStress_def, micellarStress_def, eqTensorA, eqTensorB, eqTensorC,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.zero_apply]
  field_simp
  ring

end CascadeCoefficients

/-! ### Non-Vacuity Witness on Paper Benchmark Parameters (Section 3, line 281) -/

/-- Jointly inhabited benchmark coefficient set `(p = 2, q = 3, α = 2, β = 2)` used throughout
Sections 3 and 4 of `PR-manuscript.tex` (line 281). -/
noncomputable def benchmarkCoefficients : CascadeCoefficients where
  p := 2
  q := 3
  α := 2
  β := 2
  epsB := 1 / 100
  epsC := 1 / 1000
  c1Eq := 1
  c2Eq := 6
  c3Eq := 2
  c4Eq := 1
  xi1 := 1 / 10
  xi4 := 1 / 10
  betaS := 1 / 100000
  hp := by decide
  hq := by decide
  hα := by norm_num
  hβ := by norm_num
  hmass := by norm_num
  hepsC_pos := by norm_num
  heps_lt := by norm_num
  hepsB_lt := by norm_num
  hc1_pos := by norm_num
  hc2_pos := by norm_num
  hc3_pos := by norm_num
  hc4_pos := by norm_num
  hxi1_nonneg := by norm_num
  hxi4_nonneg := by norm_num
  hbetaS_nonneg := by norm_num

/-- On `benchmarkCoefficients` (`p = 2, q = 3, α = 2, β = 2, c_{1,eq} = c_{4,eq} = 1,
c_{2,eq} = 6, c_{3,eq} = 2`), the equilibrium densities evaluate explicitly to `n_B^0 = 1` and
`n_C^0 = 2^(1/2)`, and the quiescent equilibrium hypothesis is jointly satisfied. -/
theorem benchmarkCoefficients_equilibrium_nonvacuous :
    benchmarkCoefficients.eqDensityB = 1 ∧
    benchmarkCoefficients.eqDensityC = (2 : ℝ) ^ ((2 : ℝ)⁻¹) ∧
    benchmarkCoefficients.IsQuiescentEquilibrium 1 benchmarkCoefficients.eqDensityB
      benchmarkCoefficients.eqDensityC eqTensorA benchmarkCoefficients.eqTensorB
      benchmarkCoefficients.eqTensorC := by
  have hnB : benchmarkCoefficients.eqDensityB = 1 := by
    simp only [CascadeCoefficients.eqDensityB_def, benchmarkCoefficients, Nat.factorial]
    norm_num
  have hnC : benchmarkCoefficients.eqDensityC = (2 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    rw [CascadeCoefficients.eqDensityC_def, hnB]
    simp only [benchmarkCoefficients, Nat.factorial]
    norm_num
  refine ⟨hnB, hnC, ?_⟩
  exact (CascadeCoefficients.quiescent_equilibrium_unique benchmarkCoefficients 1
    benchmarkCoefficients.eqDensityB benchmarkCoefficients.eqDensityC
    eqTensorA benchmarkCoefficients.eqTensorB benchmarkCoefficients.eqTensorC).mpr
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end Papers.arxiv_2606_31059
