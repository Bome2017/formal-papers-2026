module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.TwoLocal
public import Papers.arxiv_2608_17548.ThreeLocalEquations

import Mathlib.Tactic

/-!
# Necessary 3-Local Polynomial Conditions and Nonexistence of $k$-Local Conserved Quantities

This module formalizes Sections V and VI and Appendices A and B of Shunsuke Sengoku and Haruki
Watanabe, *Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1
chains* (`arXiv:2608.17548v1`) under standard Lean axioms.

## Main declarations

- `polyC1`..`polyC10` and `polyC1_def`..`polyC10_def`: the ten necessary polynomial constraints
  $(C\text{-}1)$--$(C\text{-}10)$ on `U1Couplings`.
- `polyC1_eq_combination`..`polyC10_eq_combination`: exact algebraic derivations of
  $(C\text{-}1)$--$(C\text{-}10)$ as linear combinations of `eqE` and `eqEdag`.
- `polyC1_eq_zero_of_witness`..`polyC10_eq_zero_of_witness`, `polyC_eq_zero_of_witness`:
  vanishing of $(C\text{-}1)$--$(C\text{-}10)$ for any $3$-local witness with nonzero doubling
  projection and commutator length at most $2$.
- `no_threeLocal_cond_caseA`, `no_threeLocal_cond_caseB`, `no_threeLocal_cond_caseC`,
  `no_threeLocal_cond_of_pattern`: incompatibility of $(C\text{-}1)$--$(C\text{-}10)$ with
  $e_0, e_{+1} \neq 0$ across Cases (a), (b), (c) and all six vanishing patterns (i)--(vi).
- `no_threeLocal_of_commutator_le`, `no_kLocalConserved_u1Hamiltonian`,
  `no_kLocalConserved_frustrationFreeHamiltonian`: absence of $3$-local quantities with
  $\mathrm{len}([Q, H]) \le 2$ and absence of $k$-local conserved quantities ($3 \le k \le N/2$)
  for all six vanishing patterns and the frustration-free spin-$1$ chain ($\Delta > 0$,
  $\Delta \neq 1$).

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`):
  - Section V (`\label{sec:Ceq}`, lines 660-698) and Appendix B (`\label{app:Cfull}`,
    lines 1206-1247): `polyC1`..`polyC10`
  - Appendix A (`lines 1153-1204`): `polyC1_eq_combination`..`polyC10_eq_combination`,
    `polyC_eq_zero_of_witness`
  - Section VI (`\label{sec:3local}`, lines 700-841): `no_threeLocal_cond_caseA`,
    `no_threeLocal_cond_caseB`, `no_threeLocal_cond_caseC`, `no_threeLocal_cond_of_pattern`,
    `no_threeLocal_of_commutator_le`
  - Theorem 1 (`\label{thm:main}`, lines 262-264): `no_kLocalConserved_u1Hamiltonian`,
    `no_kLocalConserved_frustrationFreeHamiltonian`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

section NecessaryPolynomials

/-- Necessary polynomial constraint $(C\text{-}1)$ on `U1Couplings`. -/
noncomputable def polyC1 (J : U1Couplings) : ℂ :=
  (3 / 2 : ℂ) * (J.f0 : ℂ) * ((J.ep1 - J.fp1) * (J.em1 - J.fm1)) +
    (J.e0 : ℂ) * (-(1 / 6 : ℂ) * (J.ep1 * J.em1) - (1 / 2 : ℂ) * J.ep1 * J.fm1 -
      (1 / 2 : ℂ) * J.fp1 * J.em1 - (1 / 6 : ℂ) * (J.fp1 * J.fm1) +
      (1 / 3 : ℂ) * (J.fp2 * J.fm2))

/-- Necessary polynomial constraint $(C\text{-}2)$ on `U1Couplings`. -/
noncomputable def polyC2 (J : U1Couplings) : ℂ :=
  (J.ep1 - J.fp1) *
      (J.fp2 * ((J.e0 : ℂ) + 3 * (J.f0 : ℂ) + 6 * (J.h : ℂ)) -
        (J.ep1 ^ 2 + 6 * J.ep1 * J.fp1 + J.fp1 ^ 2)) -
    J.fp2 ^ 2 * (J.em1 - J.fm1)

/-- Necessary polynomial constraint $(C\text{-}3)$ on `U1Couplings`. -/
noncomputable def polyC3 (J : U1Couplings) : ℂ :=
  3 * (J.f0 : ℂ) * (J.fm2 * (J.ep1 - J.fp1) ^ 2 + J.fp2 * (J.em1 - J.fm1) ^ 2) +
    (J.fp2 * J.fm2) *
      (-(4 / 3 : ℂ) * (J.e0 : ℂ) ^ 2 + (1 / 3 : ℂ) * (J.ep1 * J.em1) + J.ep1 * J.fm1 +
        J.fp1 * J.em1 + (1 / 3 : ℂ) * (J.fp1 * J.fm1) - (1 / 3 : ℂ) * (J.fp2 * J.fm2))

/-- Necessary polynomial constraint $(C\text{-}4)$ on `U1Couplings`. -/
noncomputable def polyC4 (J : U1Couplings) : ℂ :=
  J.fp2 ^ 2 *
      (J.ep1 * J.em1 + 3 * J.ep1 * J.fm1 - 3 * J.fp1 * J.em1 - J.fp1 * J.fm1) +
    J.fp2 * (J.ep1 + J.fp1) * (J.ep1 - J.fp1) *
      ((J.e0 : ℂ) - 21 * (J.f0 : ℂ) - 6 * (J.h : ℂ)) +
    (J.ep1 + J.fp1) * (J.ep1 - J.fp1) ^ 3

/-- Necessary polynomial constraint $(C\text{-}5)$ on `U1Couplings`. -/
noncomputable def polyC5 (J : U1Couplings) : ℂ :=
  ((J.ep1 + J.fp1) * (J.em1 + J.fm1) - J.fp2 * J.fm2) *
    (J.fp2 * (J.em1 - J.fm1) ^ 2 - J.fm2 * (J.ep1 - J.fp1) ^ 2)

/-- Necessary polynomial constraint $(C\text{-}6)$ on `U1Couplings`. -/
noncomputable def polyC6 (J : U1Couplings) : ℂ :=
  (10 * (J.e0 : ℂ) - 42 * (J.f0 : ℂ) - 12 * (J.h : ℂ)) *
      (J.fp1 * J.em1 - J.ep1 * J.fm1) * (J.fp2 * J.fm2) +
    (J.fp2 * (J.em1 ^ 2 - J.fm1 ^ 2) - J.fm2 * (J.ep1 ^ 2 - J.fp1 ^ 2)) *
      (J.fp2 * J.fm2 - (J.ep1 - J.fp1) * (J.em1 - J.fm1))

/-- Necessary polynomial constraint $(C\text{-}7)$ on `U1Couplings`. -/
noncomputable def polyC7 (J : U1Couplings) : ℂ :=
  (J.ep1 - J.fp1) *
      ((9 / 2 : ℂ) * (J.f0 : ℂ) *
          (J.fm2 * (J.ep1 - J.fp1) ^ 2 - J.fp2 * (J.em1 - J.fm1) ^ 2) -
        (J.fp2 * J.fm2) *
          ((1 / 2 : ℂ) * (J.fp2 * J.fm2) +
            (J.e0 : ℂ) * ((J.e0 : ℂ) - 3 * (J.f0 : ℂ) - 6 * (J.h : ℂ)))) +
    (J.em1 - J.fm1) * (J.fp2 * J.fm2) *
      (-3 * (J.e0 : ℂ) * J.fp2 +
        (1 / 2 : ℂ) * (J.ep1 ^ 2 + 6 * J.ep1 * J.fp1 + J.fp1 ^ 2))

/-- Necessary polynomial constraint $(C\text{-}8)$ on `U1Couplings`. -/
noncomputable def polyC8 (J : U1Couplings) : ℂ :=
  (J.ep1 - J.fp1) *
      ((3 / 2 : ℂ) * (J.f0 : ℂ) *
          (J.fm2 * (J.ep1 - J.fp1) ^ 2 - J.fp2 * (J.em1 - J.fm1) ^ 2) +
        (J.fp2 * J.fm2) *
          ((1 / 6 : ℂ) * (J.fp2 * J.fm2) - (1 / 6 : ℂ) * (J.ep1 * J.em1) -
            (1 / 6 : ℂ) * (J.fp1 * J.fm1) + (3 / 2 : ℂ) * J.ep1 * J.fm1 +
            (3 / 2 : ℂ) * J.em1 * J.fp1 + (J.e0 : ℂ) ^ 2 / 3 -
            18 * (J.f0 : ℂ) ^ 2 - 3 * (J.e0 : ℂ) * (J.f0 : ℂ) +
            18 * (J.f0 : ℂ) * (J.h : ℂ))) +
    (J.em1 - J.fm1) * (J.fp2 * J.fm2) *
      (3 * (J.f0 : ℂ) * J.fp2 - (4 / 3 : ℂ) * J.ep1 * J.fp1)

/-- Necessary polynomial constraint $(C\text{-}9)$ on `U1Couplings`. -/
noncomputable def polyC9 (J : U1Couplings) : ℂ :=
  (J.ep1 + J.fp1) *
    (((J.e0 : ℂ) + (9 / 2 : ℂ) * (J.f0 : ℂ)) * J.fm2 * (J.ep1 - J.fp1) ^ 2 -
      (9 / 2 : ℂ) * (J.f0 : ℂ) * J.fp2 * (J.em1 - J.fm1) ^ 2 +
      (J.fp2 * J.fm2) *
        (-(J.fp2 * J.fm2) / 2 + 2 * (J.e0 : ℂ) ^ 2 +
          ((J.ep1 - J.fp1) * (J.em1 - J.fm1)) / 2))

/-- Necessary polynomial constraint $(C\text{-}10)$ on `U1Couplings`. -/
noncomputable def polyC10 (J : U1Couplings) : ℂ :=
  (J.ep1 + J.fp1) *
      ((3 / 2 : ℂ) * (J.f0 : ℂ) *
          (3 * J.fm2 * (J.ep1 - J.fp1) ^ 2 - J.fp2 * (J.em1 - J.fm1) ^ 2) +
        (J.fp2 * J.fm2) *
          ((1 / 6 : ℂ) * (J.fp2 * J.fm2) + (J.e0 : ℂ) ^ 2 / 3 +
            6 * (J.e0 : ℂ) * (J.f0 : ℂ) - 27 * (J.f0 : ℂ) ^ 2)) +
    (1 / 6 : ℂ) * (J.ep1 - J.fp1) * (J.fp2 * J.fm2) *
      (J.fp1 * J.fm1 - J.ep1 * J.em1 + 9 * J.ep1 * J.fm1 - 9 * J.em1 * J.fp1)

theorem polyC1_def (J : U1Couplings) :
    polyC1 J =
      (3 / 2 : ℂ) * (J.f0 : ℂ) * ((J.ep1 - J.fp1) * (J.em1 - J.fm1)) +
        (J.e0 : ℂ) * (-(1 / 6 : ℂ) * (J.ep1 * J.em1) - (1 / 2 : ℂ) * J.ep1 * J.fm1 -
          (1 / 2 : ℂ) * J.fp1 * J.em1 - (1 / 6 : ℂ) * (J.fp1 * J.fm1) +
          (1 / 3 : ℂ) * (J.fp2 * J.fm2)) := by rfl

theorem polyC2_def (J : U1Couplings) :
    polyC2 J =
      (J.ep1 - J.fp1) *
          (J.fp2 * ((J.e0 : ℂ) + 3 * (J.f0 : ℂ) + 6 * (J.h : ℂ)) -
            (J.ep1 ^ 2 + 6 * J.ep1 * J.fp1 + J.fp1 ^ 2)) -
        J.fp2 ^ 2 * (J.em1 - J.fm1) := by rfl

theorem polyC3_def (J : U1Couplings) :
    polyC3 J =
      3 * (J.f0 : ℂ) * (J.fm2 * (J.ep1 - J.fp1) ^ 2 + J.fp2 * (J.em1 - J.fm1) ^ 2) +
        (J.fp2 * J.fm2) *
          (-(4 / 3 : ℂ) * (J.e0 : ℂ) ^ 2 + (1 / 3 : ℂ) * (J.ep1 * J.em1) + J.ep1 * J.fm1 +
            J.fp1 * J.em1 + (1 / 3 : ℂ) * (J.fp1 * J.fm1) - (1 / 3 : ℂ) * (J.fp2 * J.fm2)) := by
  rfl

theorem polyC4_def (J : U1Couplings) :
    polyC4 J =
      J.fp2 ^ 2 *
          (J.ep1 * J.em1 + 3 * J.ep1 * J.fm1 - 3 * J.fp1 * J.em1 - J.fp1 * J.fm1) +
        J.fp2 * (J.ep1 + J.fp1) * (J.ep1 - J.fp1) *
          ((J.e0 : ℂ) - 21 * (J.f0 : ℂ) - 6 * (J.h : ℂ)) +
        (J.ep1 + J.fp1) * (J.ep1 - J.fp1) ^ 3 := by rfl

theorem polyC5_def (J : U1Couplings) :
    polyC5 J =
      ((J.ep1 + J.fp1) * (J.em1 + J.fm1) - J.fp2 * J.fm2) *
        (J.fp2 * (J.em1 - J.fm1) ^ 2 - J.fm2 * (J.ep1 - J.fp1) ^ 2) := by rfl

theorem polyC6_def (J : U1Couplings) :
    polyC6 J =
      (10 * (J.e0 : ℂ) - 42 * (J.f0 : ℂ) - 12 * (J.h : ℂ)) *
          (J.fp1 * J.em1 - J.ep1 * J.fm1) * (J.fp2 * J.fm2) +
        (J.fp2 * (J.em1 ^ 2 - J.fm1 ^ 2) - J.fm2 * (J.ep1 ^ 2 - J.fp1 ^ 2)) *
          (J.fp2 * J.fm2 - (J.ep1 - J.fp1) * (J.em1 - J.fm1)) := by rfl

theorem polyC7_def (J : U1Couplings) :
    polyC7 J =
      (J.ep1 - J.fp1) *
          ((9 / 2 : ℂ) * (J.f0 : ℂ) *
              (J.fm2 * (J.ep1 - J.fp1) ^ 2 - J.fp2 * (J.em1 - J.fm1) ^ 2) -
            (J.fp2 * J.fm2) *
              ((1 / 2 : ℂ) * (J.fp2 * J.fm2) +
                (J.e0 : ℂ) * ((J.e0 : ℂ) - 3 * (J.f0 : ℂ) - 6 * (J.h : ℂ)))) +
        (J.em1 - J.fm1) * (J.fp2 * J.fm2) *
          (-3 * (J.e0 : ℂ) * J.fp2 +
            (1 / 2 : ℂ) * (J.ep1 ^ 2 + 6 * J.ep1 * J.fp1 + J.fp1 ^ 2)) := by rfl

theorem polyC8_def (J : U1Couplings) :
    polyC8 J =
      (J.ep1 - J.fp1) *
          ((3 / 2 : ℂ) * (J.f0 : ℂ) *
              (J.fm2 * (J.ep1 - J.fp1) ^ 2 - J.fp2 * (J.em1 - J.fm1) ^ 2) +
            (J.fp2 * J.fm2) *
              ((1 / 6 : ℂ) * (J.fp2 * J.fm2) - (1 / 6 : ℂ) * (J.ep1 * J.em1) -
                (1 / 6 : ℂ) * (J.fp1 * J.fm1) + (3 / 2 : ℂ) * J.ep1 * J.fm1 +
                (3 / 2 : ℂ) * J.em1 * J.fp1 + (J.e0 : ℂ) ^ 2 / 3 -
                18 * (J.f0 : ℂ) ^ 2 - 3 * (J.e0 : ℂ) * (J.f0 : ℂ) +
                18 * (J.f0 : ℂ) * (J.h : ℂ))) +
        (J.em1 - J.fm1) * (J.fp2 * J.fm2) *
          (3 * (J.f0 : ℂ) * J.fp2 - (4 / 3 : ℂ) * J.ep1 * J.fp1) := by rfl

theorem polyC9_def (J : U1Couplings) :
    polyC9 J =
      (J.ep1 + J.fp1) *
        (((J.e0 : ℂ) + (9 / 2 : ℂ) * (J.f0 : ℂ)) * J.fm2 * (J.ep1 - J.fp1) ^ 2 -
          (9 / 2 : ℂ) * (J.f0 : ℂ) * J.fp2 * (J.em1 - J.fm1) ^ 2 +
          (J.fp2 * J.fm2) *
            (-(J.fp2 * J.fm2) / 2 + 2 * (J.e0 : ℂ) ^ 2 +
              ((J.ep1 - J.fp1) * (J.em1 - J.fm1)) / 2)) := by rfl

theorem polyC10_def (J : U1Couplings) :
    polyC10 J =
      (J.ep1 + J.fp1) *
          ((3 / 2 : ℂ) * (J.f0 : ℂ) *
              (3 * J.fm2 * (J.ep1 - J.fp1) ^ 2 - J.fp2 * (J.em1 - J.fm1) ^ 2) +
            (J.fp2 * J.fm2) *
              ((1 / 6 : ℂ) * (J.fp2 * J.fm2) + (J.e0 : ℂ) ^ 2 / 3 +
                6 * (J.e0 : ℂ) * (J.f0 : ℂ) - 27 * (J.f0 : ℂ) ^ 2)) +
        (1 / 6 : ℂ) * (J.ep1 - J.fp1) * (J.fp2 * J.fm2) *
          (J.fp1 * J.fm1 - J.ep1 * J.em1 + 9 * J.ep1 * J.fm1 - 9 * J.em1 * J.fp1) := by rfl

/-- Algebraic derivation of `(C-1)` from `eqE` (`E_7`). -/
theorem polyC1_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC1 J = (1 / 2 : ℂ) * eqE 6 J q₁ q₂ q₃ := by
  simp only [polyC1_def, eqE_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def]
  ring

/-- Algebraic derivation of `(C-2)` from `eqE` (`E_1 - E_8`). -/
theorem polyC2_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC2 J = eqE 0 J q₁ q₂ q₃ - eqE 7 J q₁ q₂ q₃ := by
  simp only [polyC2_def, eqE_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def]
  ring

/-- Algebraic derivation of `(C-3)` from `eqE` and `eqEdag`. -/
theorem polyC3_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC3 J = -(1 / 2 : ℂ) * (J.fm2 * eqE 8 J q₁ q₂ q₃ + J.fp2 * eqEdag 8 J q₁ q₂ q₃) := by
  simp only [polyC3_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_em1, conjCouplings_fm1, conjCouplings_fm2]
  ring

/-- Algebraic derivation of `(C-4)` from `eqE`. -/
theorem polyC4_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC4 J = 2 * J.fp2 * eqE 1 J q₁ q₂ q₃ -
      (J.ep1 - J.fp1) * (eqE 0 J q₁ q₂ q₃ + eqE 7 J q₁ q₂ q₃) := by
  simp only [polyC4_def, eqE_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def]
  ring

/-- Algebraic derivation of `(C-5)` from `eqE` and `eqEdag`. -/
theorem polyC5_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC5 J =
      J.fm2 * (J.em1 + J.fm1) * (eqE 0 J q₁ q₂ q₃ + eqE 7 J q₁ q₂ q₃) -
        J.fp2 * (J.ep1 + J.fp1) * (eqEdag 0 J q₁ q₂ q₃ + eqEdag 7 J q₁ q₂ q₃) +
        J.fp2 * J.fm2 * (eqE 4 J q₁ q₂ q₃ - eqE 10 J q₁ q₂ q₃) := by
  simp only [polyC5_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_h, conjCouplings_em1, conjCouplings_fm1]
  ring

/-- Algebraic derivation of `(C-6)` from `eqE` and `eqEdag`. -/
theorem polyC6_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC6 J =
      J.fm2 * (J.fm1 - J.em1) * (eqE 0 J q₁ q₂ q₃ + eqE 7 J q₁ q₂ q₃) -
        J.fp2 * (J.fp1 - J.ep1) * (eqEdag 0 J q₁ q₂ q₃ + eqEdag 7 J q₁ q₂ q₃) -
        J.fp2 * J.fm2 * (eqE 4 J q₁ q₂ q₃ + eqE 10 J q₁ q₂ q₃) := by
  simp only [polyC6_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_h, conjCouplings_em1, conjCouplings_fm1]
  ring

/-- Algebraic derivation of `(C-7)` from `eqE` and `eqEdag`. -/
theorem polyC7_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC7 J =
      J.fp2 * J.fm2 * (eqE 3 J q₁ q₂ q₃ + eqE 5 J q₁ q₂ q₃) -
        (3 / 4 : ℂ) * (J.ep1 - J.fp1) *
          (J.fm2 * eqE 8 J q₁ q₂ q₃ - J.fp2 * eqEdag 8 J q₁ q₂ q₃) := by
  simp only [polyC7_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_em1, conjCouplings_fm1, conjCouplings_fm2]
  ring

/-- Algebraic derivation of `(C-8)` from `eqE` and `eqEdag`. -/
theorem polyC8_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC8 J =
      J.fp2 * J.fm2 * (eqE 2 J q₁ q₂ q₃ - eqE 9 J q₁ q₂ q₃) -
        (1 / 4 : ℂ) * (J.ep1 - J.fp1) *
          (J.fm2 * eqE 8 J q₁ q₂ q₃ - J.fp2 * eqEdag 8 J q₁ q₂ q₃) := by
  simp only [polyC8_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_em1, conjCouplings_fm1, conjCouplings_fm2]
  ring

/-- Algebraic derivation of `(C-9)` from `eqE` and `eqEdag`. -/
theorem polyC9_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC9 J =
      -(J.e0 : ℂ) * J.fm2 * (eqE 0 J q₁ q₂ q₃ + eqE 7 J q₁ q₂ q₃) +
        J.fp2 * J.fm2 * (eqE 3 J q₁ q₂ q₃ - eqE 5 J q₁ q₂ q₃) -
        (3 / 4 : ℂ) * (J.ep1 + J.fp1) *
          (J.fm2 * eqE 8 J q₁ q₂ q₃ - J.fp2 * eqEdag 8 J q₁ q₂ q₃) := by
  simp only [polyC9_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_em1, conjCouplings_fm1, conjCouplings_fm2]
  ring

/-- Algebraic derivation of `(C-10)` from `eqE` and `eqEdag`. -/
theorem polyC10_eq_combination (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    polyC10 J =
      -3 * (J.f0 : ℂ) * J.fm2 * (eqE 0 J q₁ q₂ q₃ + eqE 7 J q₁ q₂ q₃) +
        J.fp2 * J.fm2 * (eqE 2 J q₁ q₂ q₃ + eqE 9 J q₁ q₂ q₃) -
        (1 / 4 : ℂ) * (J.ep1 + J.fp1) *
          (J.fm2 * eqE 8 J q₁ q₂ q₃ - J.fp2 * eqEdag 8 J q₁ q₂ q₃) := by
  simp only [polyC10_def, eqE_def, eqEdag_def, coeffC1_def, coeffC2_def, coeffC3_def, polyR_def,
    conjCouplings_e0, conjCouplings_ep1, conjCouplings_f0, conjCouplings_fp1, conjCouplings_fp2,
    conjCouplings_em1, conjCouplings_fm1, conjCouplings_fm2]
  ring

/-- All ten necessary constraints `(C-1)`--`(C-10)` vanish when a `3`-local operator `Q` has a
nonzero `3`-local doubling projection and commutator length at most `2`. -/
theorem polyC_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) :
    polyC1 J = 0 ∧ polyC2 J = 0 ∧ polyC3 J = 0 ∧ polyC4 J = 0 ∧ polyC5 J = 0 ∧
      polyC6 J = 0 ∧ polyC7 J = 0 ∧ polyC8 J = 0 ∧ polyC9 J = 0 ∧ polyC10 J = 0 := by
  obtain ⟨Q', hQ'_herm, hQ'_trans, hQ'_len, hQ'_proj, hQ'_comm⟩ :=
    threeLocal_canonical_witness hN J hQ_len hc hQ_proj hQ_comm
  have hE : ∀ i : Fin 11,
      eqE i J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1) = 0 :=
    eqE_eq_zero_of_witness hN J hep1 hQ'_herm hQ'_trans hQ'_len hQ'_proj hQ'_comm
  have hEdag : ∀ i : Fin 11,
      eqEdag i J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1) = 0 :=
    eqEdag_eq_zero_of_witness hN J hep1 hQ'_herm hQ'_trans hQ'_len hQ'_proj hQ'_comm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [polyC1_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE]; ring
  · rw [polyC2_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE]; ring
  · rw [polyC3_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hEdag]; ring
  · rw [polyC4_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hE]; ring
  · rw [polyC5_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hEdag, hEdag, hE, hE]; ring
  · rw [polyC6_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hEdag, hEdag, hE, hE]; ring
  · rw [polyC7_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hE, hEdag]; ring
  · rw [polyC8_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hE, hEdag]; ring
  · rw [polyC9_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hE, hE, hE, hEdag]; ring
  · rw [polyC10_eq_combination J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1),
      hE, hE, hE, hE, hE, hEdag]; ring

/-- Vanishing of `(C-1)` for a `3`-local witness. -/
theorem polyC1_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC1 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).1

/-- Vanishing of `(C-2)` for a `3`-local witness. -/
theorem polyC2_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC2 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.1

/-- Vanishing of `(C-3)` for a `3`-local witness. -/
theorem polyC3_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC3 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.1

/-- Vanishing of `(C-4)` for a `3`-local witness. -/
theorem polyC4_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC4 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.1

/-- Vanishing of `(C-5)` for a `3`-local witness. -/
theorem polyC5_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC5 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.2.1

/-- Vanishing of `(C-6)` for a `3`-local witness. -/
theorem polyC6_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC6 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.2.2.1

/-- Vanishing of `(C-7)` for a `3`-local witness. -/
theorem polyC7_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC7 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.2.2.2.1

/-- Vanishing of `(C-8)` for a `3`-local witness. -/
theorem polyC8_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC8 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.2.2.2.2.1

/-- Vanishing of `(C-9)` for a `3`-local witness. -/
theorem polyC9_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC9 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.2.2.2.2.2.1

/-- Vanishing of `(C-10)` for a `3`-local witness. -/
theorem polyC10_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3) {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) : polyC10 J = 0 :=
  (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hQ_proj hQ_comm).2.2.2.2.2.2.2.2.2

end NecessaryPolynomials

section IncompatibilityCases

/-- Case (a) (`f_{+2} = 0`, covering patterns (i), (iv), and (vi)): `(C-1)`, `(C-2)`, and
`(C-4)` are incompatible with `e_0 ≠ 0` and `e_{+1} ≠ 0`. -/
theorem no_threeLocal_cond_caseA {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0)
    (hfp2 : J.fp2 = 0) (hC1 : polyC1 J = 0) (hC2 : polyC2 J = 0) (hC4 : polyC4 J = 0) : False := by
  have hfm2 : J.fm2 = 0 := by simp [hfp2]
  rw [polyC1_def, hfp2, hfm2] at hC1
  rw [polyC2_def, hfp2] at hC2
  rw [polyC4_def, hfp2] at hC4
  let A : ℂ := J.ep1 - J.fp1
  let B : ℂ := J.ep1 + J.fp1
  by_cases hA : A = 0
  · have hfp1 : J.fp1 = J.ep1 := (sub_eq_zero.mp hA).symm
    have hfm1 : J.fm1 = J.em1 := by simp [hfp1]
    have hem1 : J.em1 ≠ 0 := by simp [hep1]
    rw [hfp1, hfm1] at hC1
    have hprod : (J.e0 : ℂ) * J.ep1 * J.em1 = 0 := by linear_combination -(3 / 4 : ℂ) * hC1
    exact mul_ne_zero (mul_ne_zero he0 hep1) hem1 hprod
  · have hc4' : B * A ^ 3 = 0 := by
      dsimp only [A, B]; linear_combination hC4
    have hB : B = 0 := (mul_eq_zero.mp hc4').resolve_right (pow_ne_zero 3 hA)
    have hfp1 : J.fp1 = -J.ep1 := by dsimp only [B] at hB; linear_combination hB
    have hquad : J.ep1 ^ 2 + 6 * J.ep1 * J.fp1 + J.fp1 ^ 2 = -4 * J.ep1 ^ 2 := by
      rw [hfp1]; ring
    have hc2' : A * (-4 * J.ep1 ^ 2) = 0 := by
      dsimp only [A]; rw [← hquad]; linear_combination -hC2
    have hprod : A * J.ep1 ^ 2 = 0 := by linear_combination -hc2' / 4
    exact mul_ne_zero hA (pow_ne_zero 2 hep1) hprod

/-- Case (b) (`f_{+1} = 0` and `f_{+2} ≠ 0`, covering patterns (ii) and (v)): `(C-1)`, `(C-2)`,
and `(C-4)` are incompatible with `e_0 ≠ 0` and `e_{+1} ≠ 0`. -/
theorem no_threeLocal_cond_caseB {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0)
    (hfp1 : J.fp1 = 0) (hfp2 : J.fp2 ≠ 0) (hC1 : polyC1 J = 0) (hC2 : polyC2 J = 0)
    (hC4 : polyC4 J = 0) : False := by
  have hfm1 : J.fm1 = 0 := by simp [hfp1]
  have hfm2 : J.fm2 ≠ 0 := by simp [hfp2]
  rw [polyC1_def, hfp1, hfm1] at hC1
  rw [polyC2_def, hfp1, hfm1] at hC2
  rw [polyC4_def, hfp1, hfm1] at hC4
  have hcomb : 2 * J.ep1 ^ 2 * J.fp2 * ((J.e0 : ℂ) - 9 * (J.f0 : ℂ)) = 0 := by
    linear_combination J.ep1 * hC2 + hC4
  have heq : (J.e0 : ℂ) = 9 * (J.f0 : ℂ) := by
    have hnz : 2 * J.ep1 ^ 2 * J.fp2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hep1)) hfp2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hnz)
  rw [heq] at hC1
  have hc1' : (9 * (J.f0 : ℂ)) * J.fp2 * J.fm2 = 0 := by linear_combination 3 * hC1
  rw [← heq] at hc1'
  exact mul_ne_zero (mul_ne_zero he0 hfp2) hfm2 hc1'

/-- Case (c) (`f_0 = 0` and `f_{+1}, f_{+2} ≠ 0`, covering pattern (iii)): `(C-1)`, `(C-3)`,
`(C-8)`, and `(C-10)` are incompatible with `e_0 ≠ 0` and `e_{+1} ≠ 0`. -/
theorem no_threeLocal_cond_caseC {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0)
    (hf0 : J.f0 = 0) (_hfp1 : J.fp1 ≠ 0) (hfp2 : J.fp2 ≠ 0) (hC1 : polyC1 J = 0)
    (hC3 : polyC3 J = 0) (hC8 : polyC8 J = 0) (hC10 : polyC10 J = 0) : False := by
  have he0R : J.e0 ≠ 0 := fun h ↦ he0 (by simp [h])
  have hfm2 : J.fm2 ≠ 0 := by simp [hfp2]
  have hfp2_sq_nz : J.fp2 * J.fm2 ≠ 0 := mul_ne_zero hfp2 hfm2
  let A : ℂ := J.ep1 - J.fp1
  let B : ℂ := J.ep1 + J.fp1
  have hstarA : star A = J.em1 - J.fm1 := by
    dsimp only [A]; rw [star_sub, ← U1Couplings.em1_def, ← U1Couplings.fm1_def]
  have hstarB : star B = J.em1 + J.fm1 := by
    dsimp only [B]; rw [star_add, ← U1Couplings.em1_def, ← U1Couplings.fm1_def]
  have hep1_eq : J.ep1 = (A + B) / 2 := by dsimp only [A, B]; ring
  have hfp1_eq : J.fp1 = (B - A) / 2 := by dsimp only [A, B]; ring
  have hem1_eq : J.em1 = (star A + star B) / 2 := by rw [hstarA, hstarB]; ring
  have hfm1_eq : J.fm1 = (star B - star A) / 2 := by rw [hstarA, hstarB]; ring
  rw [polyC1_def, hf0, Complex.ofReal_zero, hep1_eq, hfp1_eq, hem1_eq, hfm1_eq] at hC1
  have hC1_id : (J.e0 : ℂ) * (2 * (J.fp2 * J.fm2) - (2 * (B * star B) - A * star A)) = 0 := by
    linear_combination 6 * hC1
  have h_c1_rel : 2 * (J.fp2 * J.fm2) = 2 * (B * star B) - A * star A :=
    sub_eq_zero.mp ((mul_eq_zero.mp hC1_id).resolve_left he0)
  rw [polyC3_def, hf0, Complex.ofReal_zero, hep1_eq, hfp1_eq, hem1_eq, hfm1_eq] at hC3
  have hC3_id : (J.fp2 * J.fm2) *
      (-4 * (J.e0 : ℂ) ^ 2 + (2 * (B * star B) - A * star A) - J.fp2 * J.fm2) = 0 := by
    linear_combination 3 * hC3
  have h_c3_rel : -4 * (J.e0 : ℂ) ^ 2 + (2 * (B * star B) - A * star A) - J.fp2 * J.fm2 = 0 :=
    (mul_eq_zero.mp hC3_id).resolve_left hfp2_sq_nz
  have hfp2_sq : J.fp2 * J.fm2 = 4 * (J.e0 : ℂ) ^ 2 := by
    linear_combination h_c3_rel + h_c1_rel
  have hBB_sq : 2 * (B * star B) - A * star A = 8 * (J.e0 : ℂ) ^ 2 := by
    linear_combination -h_c1_rel + 2 * hfp2_sq
  let w : ℂ := A * star B
  let wr : ℝ := w.re
  let wi : ℝ := w.im
  have hw_eq : A * star B = (wr : ℂ) + (wi : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hstarw_eq : star A * B = (wr : ℂ) - (wi : ℂ) * Complex.I := by
    have hconj : star A * B = star w := by dsimp only [w]; rw [star_mul, star_star, mul_comm]
    rw [hconj, show w = (wr : ℂ) + (wi : ℂ) * Complex.I from hw_eq]
    simp [Complex.conj_ofReal]; ring
  rw [polyC10_def, hf0, Complex.ofReal_zero, hep1_eq, hfp1_eq, hem1_eq, hfm1_eq] at hC10
  have hC10_alg : (J.fp2 * J.fm2) *
      (6 * (J.e0 : ℂ) ^ 2 * B + A * (4 * (A * star B) - 5 * (star A * B))) = 0 := by
    linear_combination 6 * hC10 - B * (J.fp2 * J.fm2) * hfp2_sq
  have hC10_eq : 6 * (J.e0 : ℂ) ^ 2 * B + A * (-(wr : ℂ) + 9 * (wi : ℂ) * Complex.I) = 0 := by
    have h0 := (mul_eq_zero.mp hC10_alg).resolve_left hfp2_sq_nz
    rw [hw_eq, hstarw_eq] at h0
    linear_combination h0
  have hAnz : A ≠ 0 := by
    intro hA0
    rw [hA0, zero_mul, add_zero] at hC10_eq
    have hB0 : B = 0 := (mul_eq_zero.mp hC10_eq).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 he0))
    have hep1_0 : J.ep1 = 0 := by rw [hep1_eq, hA0, hB0]; ring
    exact hep1 hep1_0
  have hA_mul_star : A * star A = (Complex.normSq A : ℂ) := Complex.mul_conj A
  have hB_mul_star : B * star B = (Complex.normSq B : ℂ) := Complex.mul_conj B
  have hC10_split : (((6 * J.e0 ^ 2 - Complex.normSq A) * wr : ℝ) : ℂ) +
      (((9 * Complex.normSq A - 6 * J.e0 ^ 2) * wi : ℝ) : ℂ) * Complex.I = 0 := by
    have hmul : 6 * (J.e0 : ℂ) ^ 2 * ((wr : ℂ) - (wi : ℂ) * Complex.I) +
        (Complex.normSq A : ℂ) * (-(wr : ℂ) + 9 * (wi : ℂ) * Complex.I) = 0 := by
      rw [← hA_mul_star, ← hstarw_eq]
      linear_combination star A * hC10_eq
    push_cast
    linear_combination hmul
  have hwr_eq : (6 * J.e0 ^ 2 - Complex.normSq A) * wr = 0 := by
    have hre := congrArg Complex.re hC10_split
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, Complex.zero_re] at hre
    linarith
  rw [polyC8_def, hf0, Complex.ofReal_zero, hep1_eq, hfp1_eq, hem1_eq, hfm1_eq] at hC8
  have hC8_alg : (J.fp2 * J.fm2) *
      (A * (22 * (J.e0 : ℂ) ^ 2 - A * star A) - 2 * star A * B ^ 2) = 0 := by
    linear_combination 6 * hC8 - A * (J.fp2 * J.fm2) * hfp2_sq -
      2 * A * (J.fp2 * J.fm2) * hBB_sq
  have hC8_eq : A * (22 * (J.e0 : ℂ) ^ 2 - (Complex.normSq A : ℂ)) = 2 * star A * B ^ 2 := by
    have h0 := (mul_eq_zero.mp hC8_alg).resolve_left hfp2_sq_nz
    rw [hA_mul_star] at h0
    exact sub_eq_zero.mp h0
  have hC8_w : ((Complex.normSq A * (22 * J.e0 ^ 2 - Complex.normSq A) : ℝ) : ℂ) =
      ((2 * (wr ^ 2 - wi ^ 2) : ℝ) : ℂ) + ((-4 * wr * wi : ℝ) : ℂ) * Complex.I := by
    have h1 : (Complex.normSq A : ℂ) * (22 * (J.e0 : ℂ) ^ 2 - (Complex.normSq A : ℂ)) =
        2 * (star A * B) ^ 2 := by
      have h0 := congrArg (star A * ·) hC8_eq
      rw [← mul_assoc, mul_comm (star A) A, hA_mul_star] at h0
      rw [h0]; ring
    rw [hstarw_eq] at h1
    push_cast
    linear_combination h1 + 2 * (wi : ℂ) ^ 2 * Complex.I_sq
  have hw_im : wr * wi = 0 := by
    have him := congrArg Complex.im hC8_w
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
    linarith
  have hw_re : Complex.normSq A * (22 * J.e0 ^ 2 - Complex.normSq A) = 2 * (wr ^ 2 - wi ^ 2) := by
    have hre := congrArg Complex.re hC8_w
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero] at hre
    linarith
  have hw_norm : wr ^ 2 + wi ^ 2 = Complex.normSq A * Complex.normSq B := by
    have h1 : Complex.normSq w = wr ^ 2 + wi ^ 2 := by
      dsimp only [wr, wi]; rw [Complex.normSq_apply]; ring
    have h2 : Complex.normSq (star B) = Complex.normSq B := by
      rw [Complex.star_def, Complex.normSq_conj]
    have h3 : Complex.normSq w = Complex.normSq A * Complex.normSq B := by
      dsimp only [w]; rw [Complex.normSq_mul, h2]
    linarith
  have hBB_real : 2 * Complex.normSq B - Complex.normSq A = 8 * J.e0 ^ 2 := by
    rw [hA_mul_star, hB_mul_star] at hBB_sq
    exact_mod_cast hBB_sq
  have hnormA_pos : 0 < Complex.normSq A := Complex.normSq_pos.mpr hAnz
  have he0_sq_pos : 0 < J.e0 ^ 2 := sq_pos_iff.mpr he0R
  by_cases hwr : wr = 0
  · by_cases hwi : wi = 0
    · rw [hwr, hwi] at hw_norm
      have hAB0 : Complex.normSq A * Complex.normSq B = 0 := by linarith
      have hB0 : Complex.normSq B = 0 := (mul_eq_zero.mp hAB0).resolve_left hnormA_pos.ne'
      rw [hB0] at hBB_real
      linarith
    · rw [hwr] at hw_re hw_norm
      have hmul : Complex.normSq A * (22 * J.e0 ^ 2 - Complex.normSq A) =
          Complex.normSq A * (-2 * Complex.normSq B) := by
        linear_combination hw_re - 2 * hw_norm
      have hcancel := mul_left_cancel₀ hnormA_pos.ne' hmul
      linarith
  · have hwi : wi = 0 := (mul_eq_zero.mp hw_im).resolve_left hwr
    have hA_6 : Complex.normSq A = 6 * J.e0 ^ 2 := by
      linarith [(mul_eq_zero.mp hwr_eq).resolve_right hwr]
    rw [hwi] at hw_re hw_norm
    have hmul : Complex.normSq A * (22 * J.e0 ^ 2 - Complex.normSq A) =
        Complex.normSq A * (2 * Complex.normSq B) := by
      linear_combination hw_re + 2 * hw_norm
    have hcancel := mul_left_cancel₀ hnormA_pos.ne' hmul
    linarith

/-- Incompatibility of `(C-1)`--`(C-10)` across all six vanishing patterns `(i)`--`(vi)` when
`e_0 ≠ 0` and `e_{+1} ≠ 0`. -/
theorem no_threeLocal_cond_of_pattern {p : VanishingPattern} {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) (hp : p.Holds J) :
    ¬ (polyC1 J = 0 ∧ polyC2 J = 0 ∧ polyC3 J = 0 ∧ polyC4 J = 0 ∧ polyC5 J = 0 ∧
      polyC6 J = 0 ∧ polyC7 J = 0 ∧ polyC8 J = 0 ∧ polyC9 J = 0 ∧ polyC10 J = 0) := by
  rintro ⟨h1, h2, h3, h4, _, _, _, h8, _, h10⟩
  cases p
  · rw [VanishingPattern.holds_p1] at hp
    exact no_threeLocal_cond_caseA he0 hep1 hp.2.1 h1 h2 h4
  · rw [VanishingPattern.holds_p2] at hp
    exact no_threeLocal_cond_caseB he0 hep1 hp.1 hp.2.2 h1 h2 h4
  · rw [VanishingPattern.holds_p3] at hp
    exact no_threeLocal_cond_caseC he0 hep1 hp.1 hp.2.1 hp.2.2 h1 h3 h8 h10
  · rw [VanishingPattern.holds_p4] at hp
    exact no_threeLocal_cond_caseA he0 hep1 hp.1 h1 h2 h4
  · rw [VanishingPattern.holds_p5] at hp
    exact no_threeLocal_cond_caseB he0 hep1 hp.1 hp.2.2 h1 h2 h4
  · rw [VanishingPattern.holds_p6] at hp
    exact no_threeLocal_cond_caseA he0 hep1 hp.1 h1 h2 h4

/-- Absence of `3`-local operators `Q` with `spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2` for `6 ≤ N`,
`e_0 ≠ 0`, `e_{+1} ≠ 0`, and any vanishing pattern `(i)`--`(vi)`. -/
theorem no_threeLocal_of_commutator_le {N : ℕ} [NeZero N] (hN : 6 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (hQ : spin1Len N Q = 3) :
    ¬ spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2 := by
  intro hQH
  obtain ⟨c, hc, hproj⟩ := threeLocal_doubling_of_commutator_le hN he0 hep1 hp hQ hQH
  have hQ_len : opLen spin1Basis Q ≤ 3 := le_of_eq (by simpa [spin1Len_def] using hQ)
  exact no_threeLocal_cond_of_pattern he0 hep1 hp
    (polyC_eq_zero_of_witness hN J hep1 hQ_len hc hproj hQH)

/-- Main result (`Theorem 1`, first part): for `3 ≤ k` and `2 * k ≤ N`, `u1Hamiltonian N J`
admits no `k`-local conserved quantity whenever `e_0 ≠ 0`, `e_{+1} ≠ 0`, and `p.Holds J`. -/
theorem no_kLocalConserved_u1Hamiltonian {N k : ℕ} [NeZero N] (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N)
    {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern}
    (hp : p.Holds J) (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ¬ IsKLocalConserved N (u1Hamiltonian N J) k Q :=
  no_kLocalConserved_of_no_three_local hk3 hkN he0 hep1 hp
    (no_threeLocal_of_commutator_le (by omega) he0 hep1 hp) Q

/-- Main result (`Theorem 1`, frustration-free spin-$1$ chain): for `3 ≤ k`, `2 * k ≤ N`,
`0 < Δ`, and `Δ ≠ 1`, `frustrationFreeHamiltonian N Δ` admits no `k`-local conserved quantity. -/
theorem no_kLocalConserved_frustrationFreeHamiltonian {N k : ℕ} [NeZero N] (hk3 : 3 ≤ k)
    (hkN : 2 * k ≤ N) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≠ 1)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ¬ IsKLocalConserved N (frustrationFreeHamiltonian N Δ) k Q := by
  intro hQ
  obtain ⟨he0R, hep1, hp1⟩ := vanishingPattern_p1_frustrationFreeCouplings hΔ0 hΔ1
  have he0 : ((frustrationFreeCouplings Δ).e0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he0R
  rw [isKLocalConserved_iff, frustrationFreeHamiltonian_eq_u1Hamiltonian N (ne_of_gt hΔ0)] at hQ
  have hcomm : ⁅Q, u1Hamiltonian N (frustrationFreeCouplings Δ)⁆ = 0 := by
    have h0 := hQ.2
    simp only [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul] at h0
    simpa [Ring.lie_def] using h0
  exact no_kLocalConserved_u1Hamiltonian hk3 hkN he0 hep1 hp1 Q
    ((isKLocalConserved_iff ..).mpr ⟨hQ.1, hcomm⟩)

end IncompatibilityCases

end Papers.arxiv_2608_17548

end
