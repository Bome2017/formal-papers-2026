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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2606_31059.Equilibrium

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Amplitude Oscillatory Shear and Three-Mode Maxwell Dynamic Moduli

This module formalizes Section 3.1 (`Linear viscoelasticity`, Eqs. (7)–(9)) of Rongxin Lu,
Jiwei Jia, and Young Ju Lee, *Beyond binary scission: a generalized three-species cascade
breakage model for wormlike micellar solutions* (`arXiv:2606.31059v1`, lines 283–384).

## Main declarations

- `IsSaosNormalSystem`, `saos_normal_components_exact`, `saos_normal_components_unique_iff`,
  `saos_eq_density_relations`: existence and uniqueness of
  `(A_{rr}^0, B_{rr}^0, C_{rr}^0) = (1, n_B^0 / q, n_C^0 / (p q))` solving Eqs. (7d–h).
- `IsSaosShearSystem`, `maxwellModeComplex`, `one_add_I_mul_maxwellModeComplex`,
  `saosApproxA`, `saosApproxB`, `saosApproxC`, `saosApprox_uncoupled_maxwell_identities`,
  `saosApprox_coupled_residual_bound`: coupled complex SAOS perturbation system Eqs. (7a–c),
  separated-timescale Maxwell approximation Eqs. (8a–c), and `O(ε_B), O(ε_C)` residual bounds.
- `storageModulus`, `lossModulus`, `three_mode_maxwell_moduli`: derivation of the dimensional
  three-mode Maxwell storage modulus `G'(ω')` and loss modulus `G''(ω')` in Eqs. (9a–b).
- `storage_and_loss_moduli_pos`, `storageModulus_lt_plateau`, `storageModulus_strictMonoOn_freq`,
  `storageModulus_tendsto_plateau`, `three_species_highFreq_moduli_exceed_two_species`,
  `lossModulus_solvent_highFreq_tendsto`, `storageModulus_param_sensitivity`,
  `primary_crossover_freq_characterization`, `primary_crossover_freq_anti_lamEff`: analytical
  properties and parameter-shift laws of the three relaxation regimes.

## Source correspondence

- `PR-manuscript.tex` (`\label{saos_linear}`, Eqs. (7)–(9),
  lines 283–384)
-/

namespace Papers.arxiv_2606_31059

open Filter Topology

public section

/-- Leading-order normal-stress balance equations for `(A_{rr}^0, B_{rr}^0, C_{rr}^0)` in the
SAOS expansion (`PR-manuscript.tex`, Eqs. (7d–f), lines 316–330). -/
def IsSaosNormalSystem (P : CascadeCoefficients) (Arr0 Brr0 Crr0 : ℝ) : Prop :=
  (1 + P.c4Eq) * Arr0 -
      (P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) * Brr0 = 1 ∧
  (1 + (P.q : ℝ) * P.epsB * P.c1Eq +
      (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) *
      Brr0 =
    P.eqDensityB / (P.q : ℝ) +
      ((P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) *
        Crr0 +
      P.α * P.epsB * P.c4Eq * Arr0 ∧
  (1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
      (Nat.factorial (P.p - 1) : ℝ)) * Crr0 =
    (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq * Brr0 +
      P.β * P.epsC * P.c4Eq * Arr0 +
      P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))

/-- **Equilibrium density relations in the SAOS linear system** (`PR-manuscript.tex`, Eqs. (7g–h),
lines 331–334). -/
theorem saos_eq_density_relations (P : CascadeCoefficients) :
    P.c2Eq * P.eqDensityB ^ P.q / (Nat.factorial P.q : ℝ) - P.c4Eq = 0 ∧
    -P.c1Eq * P.eqDensityB + (P.α - (P.q : ℝ)) * P.c4Eq +
      P.c3Eq * P.eqDensityC ^ P.p / (Nat.factorial P.p : ℝ) = 0 := by
  have hq_pos : (0 : ℝ) < (Nat.factorial P.q : ℝ) := by exact_mod_cast Nat.factorial_pos P.q
  have hp_pos : (0 : ℝ) < (Nat.factorial P.p : ℝ) := by exact_mod_cast Nat.factorial_pos P.p
  have hc2_ne : P.c2Eq ≠ 0 := ne_of_gt P.hc2_pos
  have hc3_ne : P.c3Eq ≠ 0 := ne_of_gt P.hc3_pos
  constructor
  · rw [P.eqDensityB_pow_q]; field_simp; ring
  · rw [P.eqDensityC_pow_p]; field_simp; ring

/-- **Exact normal-stress solution of the SAOS linear system** (`PR-manuscript.tex`, line 336):
for any `ε_B, ε_C`, `(A_{rr}^0, B_{rr}^0, C_{rr}^0) = (1, n_B^0 / q, n_C^0 / (p q))`
solves Eqs. (7d–f) identically. -/
theorem saos_normal_components_exact (P : CascadeCoefficients) :
    IsSaosNormalSystem P 1 (P.eqDensityB / (P.q : ℝ))
      (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) := by
  have hq0 : P.q ≠ 0 := by have := P.hq; omega
  have hp0 : P.p ≠ 0 := by have := P.hp; omega
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hc2_ne : P.c2Eq ≠ 0 := ne_of_gt P.hc2_pos
  have hc3_ne : P.c3Eq ≠ 0 := ne_of_gt P.hc3_pos
  have hq1_ne : (Nat.factorial (P.q - 1) : ℝ) ≠ 0 :=
    by exact_mod_cast Nat.factorial_ne_zero (P.q - 1)
  have hp1_ne : (Nat.factorial (P.p - 1) : ℝ) ≠ 0 :=
    by exact_mod_cast Nat.factorial_ne_zero (P.p - 1)
  have hq_fac : (Nat.factorial P.q : ℝ) = (P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hq0).symm
  have hp_fac : (Nat.factorial P.p : ℝ) = (P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp0).symm
  have hq_pred : P.q - 1 + 1 = P.q := Nat.sub_add_cancel P.hq
  have hp_pred : P.p - 1 + 1 = P.p := Nat.sub_add_cancel P.hp
  have hnB_pred : P.eqDensityB ^ (P.q - 1) * P.eqDensityB =
      (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
    rw [← pow_succ, hq_pred, P.eqDensityB_pow_q]
  have hnC_pred : P.eqDensityC ^ (P.p - 1) * P.eqDensityC =
      (Nat.factorial P.p : ℝ) *
        ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq := by
    rw [← pow_succ, hp_pred, P.eqDensityC_pow_p]
  have htermB :
      P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
        (P.eqDensityB / (P.q : ℝ)) = P.c4Eq := by
    calc P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
          (P.eqDensityB / (P.q : ℝ))
        = P.c2Eq * (P.eqDensityB ^ (P.q - 1) * P.eqDensityB) /
            ((P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ)) := by ring
      _ = P.c2Eq * ((Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq) /
            (Nat.factorial P.q : ℝ) := by rw [hnB_pred, hq_fac]
      _ = P.c4Eq := by field_simp
  have htermC :
      (P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) *
        (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) =
      P.epsB * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
    calc (P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) *
          (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)))
        = (P.q : ℝ) * P.epsB * P.c3Eq * (P.eqDensityC ^ (P.p - 1) * P.eqDensityC) /
            ((P.q : ℝ) * ((P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ))) := by ring
      _ = (P.q : ℝ) * P.epsB * P.c3Eq *
            ((Nat.factorial P.p : ℝ) *
              ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq) /
            ((P.q : ℝ) * (Nat.factorial P.p : ℝ)) := by rw [hnC_pred, hp_fac]
      _ = P.epsB * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by field_simp
  have htermC2 :
      (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
        (Nat.factorial (P.p - 1) : ℝ) * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) =
      (P.p : ℝ) * P.epsC * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
    calc (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
          (Nat.factorial (P.p - 1) : ℝ) * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)))
        = (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * (P.eqDensityC ^ (P.p - 1) * P.eqDensityC) /
            ((P.q : ℝ) * ((P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ))) := by ring
      _ = (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq *
            ((Nat.factorial P.p : ℝ) *
              ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq) /
            ((P.q : ℝ) * (Nat.factorial P.p : ℝ)) := by rw [hnC_pred, hp_fac]
      _ = (P.p : ℝ) * P.epsC *
            ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by field_simp
  have hmass := P.hmass
  refine ⟨?_, ?_, ?_⟩
  · calc (1 + P.c4Eq) * 1 -
          P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
            (P.eqDensityB / (P.q : ℝ))
        = (1 + P.c4Eq) - P.c4Eq := by rw [mul_one, htermB]
      _ = 1 := by ring
  · rw [htermC]
    calc (1 + (P.q : ℝ) * P.epsB * P.c1Eq +
          (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) /
            (Nat.factorial (P.q - 1) : ℝ)) * (P.eqDensityB / (P.q : ℝ))
        = P.eqDensityB / (P.q : ℝ) + P.epsB * P.c1Eq * P.eqDensityB +
            (P.q : ℝ) * P.epsB *
              (P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
                (P.eqDensityB / (P.q : ℝ))) := by field_simp
      _ = P.eqDensityB / (P.q : ℝ) + P.epsB * P.c1Eq * P.eqDensityB +
            (P.q : ℝ) * P.epsB * P.c4Eq := by rw [htermB]
      _ = P.eqDensityB / (P.q : ℝ) +
            P.epsB * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) +
            P.α * P.epsB * P.c4Eq * 1 := by ring
  · calc (1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
            (Nat.factorial (P.p - 1) : ℝ)) * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)))
        = P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) +
            (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
              (Nat.factorial (P.p - 1) : ℝ) * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) := by
          ring
      _ = P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) +
            (P.p : ℝ) * P.epsC *
              ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by rw [htermC2]
      _ = (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq * (P.eqDensityB / (P.q : ℝ)) +
            ((P.p : ℝ) * (P.q : ℝ) - (P.p : ℝ) * P.α) * P.epsC * P.c4Eq +
            P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) := by field_simp; ring
      _ = (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq * (P.eqDensityB / (P.q : ℝ)) +
            P.β * P.epsC * P.c4Eq * 1 +
            P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) := by
          have : (P.p : ℝ) * (P.q : ℝ) - (P.p : ℝ) * P.α = P.β := by linarith
          rw [this]; ring

/-- **Uniqueness of the SAOS normal-stress solution** (`PR-manuscript.tex`, Eqs. (7d–f)):
`(1, n_B^0 / q, n_C^0 / (p q))` is the unique solution of `IsSaosNormalSystem`
for all `ε_B, ε_C`. -/
theorem saos_normal_components_unique_iff (P : CascadeCoefficients) (Arr0 Brr0 Crr0 : ℝ) :
    IsSaosNormalSystem P Arr0 Brr0 Crr0 ↔
      Arr0 = 1 ∧ Brr0 = P.eqDensityB / (P.q : ℝ) ∧
      Crr0 = P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) := by
  constructor
  · intro h
    have hex := saos_normal_components_exact P
    rcases h with ⟨hA, hB, hC⟩
    rcases hex with ⟨hA0, hB0, hC0⟩
    have hq0 : P.q ≠ 0 := by have := P.hq; omega
    have hp0 : P.p ≠ 0 := by have := P.hp; omega
    have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by omega : 0 < P.q)
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by omega : 0 < P.p)
    have hnB_pos := P.eqDensityB_pos
    have hnC_pos := P.eqDensityC_pos
    have hc2_ne : P.c2Eq ≠ 0 := ne_of_gt P.hc2_pos
    have hc3_ne : P.c3Eq ≠ 0 := ne_of_gt P.hc3_pos
    have hq_fac : (Nat.factorial P.q : ℝ) = (P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hq0).symm
    have hp_fac : (Nat.factorial P.p : ℝ) = (P.p : ℝ) * (Nat.factorial (P.p - 1) : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hp0).symm
    have hq1_ne : (Nat.factorial (P.q - 1) : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.factorial_ne_zero (P.q - 1)
    have hp1_ne : (Nat.factorial (P.p - 1) : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.factorial_ne_zero (P.p - 1)
    have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hp_ne : (P.p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have hnB_ne : P.eqDensityB ≠ 0 := ne_of_gt hnB_pos
    have hnC_ne : P.eqDensityC ≠ 0 := ne_of_gt hnC_pos
    have hcoeffB : P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) =
        (P.q : ℝ) * P.c4Eq / P.eqDensityB := by
      have hpred : P.eqDensityB ^ (P.q - 1) * P.eqDensityB =
          (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
        rw [← pow_succ, Nat.sub_add_cancel P.hq, P.eqDensityB_pow_q]
      rw [eq_div_iff hnB_ne]
      calc P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) * P.eqDensityB
          = P.c2Eq * (P.eqDensityB ^ (P.q - 1) * P.eqDensityB) /
              (Nat.factorial (P.q - 1) : ℝ) := by ring
        _ = (P.q : ℝ) * P.c4Eq := by rw [hpred, hq_fac]; field_simp
    have hcoeffC : P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) =
        (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
          P.eqDensityC := by
      have hpred : P.eqDensityC ^ (P.p - 1) * P.eqDensityC =
          (Nat.factorial P.p : ℝ) *
            ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) / P.c3Eq := by
        rw [← pow_succ, Nat.sub_add_cancel P.hp, P.eqDensityC_pow_p]
      rw [eq_div_iff hnC_ne]
      calc P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ) * P.eqDensityC
          = P.c3Eq * (P.eqDensityC ^ (P.p - 1) * P.eqDensityC) /
              (Nat.factorial (P.p - 1) : ℝ) := by ring
        _ = (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
              rw [hpred, hp_fac]; field_simp
    have hrad := P.eqDensityC_radicand_pos
    set rC := (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) /
      P.eqDensityC
    have hrC_pos : 0 < rC := by positivity
    have hrC_def : rC * P.eqDensityC =
        (P.p : ℝ) * ((P.q : ℝ) * P.c4Eq + P.c1Eq * P.eqDensityB - P.α * P.c4Eq) := by
      dsimp [rC]; field_simp
    have hB_diff :
        (1 + (P.q : ℝ) * P.epsB * P.c1Eq +
          (P.q : ℝ) * P.epsB * ((P.q : ℝ) * P.c4Eq / P.eqDensityB)) *
            (Brr0 - P.eqDensityB / (P.q : ℝ)) =
        ((P.q : ℝ) * P.epsB * rC) * (Crr0 - P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) +
          (P.α * P.epsB * P.c4Eq) * (Arr0 - 1) := by
      have h1' : (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) /
          (Nat.factorial (P.q - 1) : ℝ) =
          (P.q : ℝ) * P.epsB * ((P.q : ℝ) * P.c4Eq / P.eqDensityB) := by
        rw [← hcoeffB]; ring
      have h2' : (P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
          (Nat.factorial (P.p - 1) : ℝ) = (P.q : ℝ) * P.epsB * rC := by
        rw [← hcoeffC]; ring
      rw [h1', h2'] at hB hB0
      linarith
    have hC_diff :
        (1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * rC) *
          (Crr0 - P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) =
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq) * (Brr0 - P.eqDensityB / (P.q : ℝ)) +
          (P.β * P.epsC * P.c4Eq) * (Arr0 - 1) := by
      have h1' : (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
          (Nat.factorial (P.p - 1) : ℝ) =
          (P.p : ℝ) * (P.q : ℝ) * P.epsC * rC := by
        rw [← hcoeffC]; ring
      rw [h1'] at hC hC0
      linarith
    have hA_diff : (1 + P.c4Eq) * (Arr0 - 1) =
        ((P.q : ℝ) * P.c4Eq / P.eqDensityB) * (Brr0 - P.eqDensityB / (P.q : ℝ)) := by
      rw [hcoeffB] at hA hA0
      linarith
    have huniq := cascade_linear_unique hq_pos hp_pos hnB_pos hnC_pos P.hc4_pos hrC_pos
      P.epsB_pos P.epsC_pos P.hα P.hβ P.hmass hrC_def hA_diff hC_diff hB_diff
    exact ⟨sub_eq_zero.mp huniq.2.1, sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact saos_normal_components_exact P

/-- Coupled complex linear SAOS system for the `O(γ^0)` shear stress amplitudes
`(A_{rθ}^1, B_{rθ}^1, C_{rθ}^1)` (`PR-manuscript.tex`, Eqs. (7a–c), lines 286–315). -/
def IsSaosShearSystem (P : CascadeCoefficients) (ω γ0 : ℝ) (Arθ1 Brθ1 Crθ1 : ℂ) : Prop :=
  (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) * Arθ1 -
      ((P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) : ℝ) : ℂ) * Brθ1 =
    Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) ∧
  (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
      ((1 + (P.q : ℝ) * P.epsB * P.c1Eq +
        (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) /
          (Nat.factorial (P.q - 1) : ℝ) : ℝ) : ℂ)) * Brθ1 -
      (((P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
        (Nat.factorial (P.p - 1) : ℝ) : ℝ) : ℂ) * Crθ1 -
      ((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * Arθ1 =
    Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
      ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) ∧
  (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
      ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
        (Nat.factorial (P.p - 1) : ℝ) : ℝ) : ℂ)) * Crθ1 -
      (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * Brθ1 -
      ((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * Arθ1 =
    Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
      ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ)

/-- Single Maxwell mode complex transfer function `x^2 / (1 + x^2) + i x / (1 + x^2)`
(`PR-manuscript.tex`, Eqs. (8a–c), lines 338–343). -/
noncomputable def maxwellModeComplex (x : ℝ) : ℂ :=
  ((x ^ 2 / (1 + x ^ 2) : ℝ) : ℂ) + Complex.I * ((x / (1 + x ^ 2) : ℝ) : ℂ)

lemma maxwellModeComplex_def (x : ℝ) :
    maxwellModeComplex x =
      ((x ^ 2 / (1 + x ^ 2) : ℝ) : ℂ) + Complex.I * ((x / (1 + x ^ 2) : ℝ) : ℂ) := by
  unfold maxwellModeComplex; rfl

@[simp]
lemma maxwellModeComplex_re (x : ℝ) : (maxwellModeComplex x).re = x ^ 2 / (1 + x ^ 2) := by
  simp only [maxwellModeComplex_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

@[simp]
lemma maxwellModeComplex_im (x : ℝ) : (maxwellModeComplex x).im = x / (1 + x ^ 2) := by
  simp only [maxwellModeComplex_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

lemma norm_maxwellModeComplex_le_one (x : ℝ) : ‖maxwellModeComplex x‖ ≤ 1 := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hsq : ‖maxwellModeComplex x‖ ^ 2 = x ^ 2 / (1 + x ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, maxwellModeComplex_re,
      maxwellModeComplex_im]
    field_simp
    ring
  have hle : ‖maxwellModeComplex x‖ ^ 2 ≤ 1 := by
    rw [hsq, div_le_one hden]
    linarith
  nlinarith [norm_nonneg (maxwellModeComplex x)]

/-- Algebraic identity `(1 + i x) · maxwellModeComplex x = i x` for `x : ℝ`. -/
theorem one_add_I_mul_maxwellModeComplex (x : ℝ) :
    (1 + Complex.I * (x : ℂ)) * maxwellModeComplex x = Complex.I * (x : ℂ) := by
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [maxwellModeComplex_def, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, one_mul,
      sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    field_simp
    ring
  · simp only [maxwellModeComplex_def, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, one_mul,
      sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    field_simp

/-- Leading-order SAOS shear amplitude `A_{rθ}^1` in the separated-timescale limit
(`PR-manuscript.tex`, Eq. (8a), line 339). -/
noncomputable def saosApproxA (P : CascadeCoefficients) (ω γ0 : ℝ) : ℂ :=
  (γ0 : ℂ) * maxwellModeComplex ((P.muA / (1 + P.c4Eq)) * ω)

/-- Leading-order SAOS shear amplitude `B_{rθ}^1` in the separated-timescale limit
(`PR-manuscript.tex`, Eq. (8b), line 341). -/
noncomputable def saosApproxB (P : CascadeCoefficients) (ω γ0 : ℝ) : ℂ :=
  (γ0 : ℂ) * ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) * maxwellModeComplex (P.epsB * P.muA * ω)

/-- Leading-order SAOS shear amplitude `C_{rθ}^1` in the separated-timescale limit
(`PR-manuscript.tex`, Eq. (8c), line 342). -/
noncomputable def saosApproxC (P : CascadeCoefficients) (ω γ0 : ℝ) : ℂ :=
  (γ0 : ℂ) * ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) *
    maxwellModeComplex (P.epsC * P.muA * ω)

/-- Exact cancellation of the primary convective-relaxation terms in the decoupled three-mode
Maxwell approximation (`PR-manuscript.tex`, Eqs. (8a–c)): each mode satisfies its uncoupled
Maxwell equation identically. -/
theorem saosApprox_uncoupled_maxwell_identities (P : CascadeCoefficients) (ω γ0 : ℝ) :
    (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) * saosApproxA P ω γ0 =
      Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) ∧
    (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) * saosApproxB P ω γ0 =
      Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
        ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) ∧
    (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) * saosApproxC P ω γ0 =
      Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
        ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) := by
  have h1c : 0 < 1 + P.c4Eq := by have := P.hc4_pos; positivity
  have h1c_ne : (1 + P.c4Eq : ℝ) ≠ 0 := ne_of_gt h1c
  have h1c_c : (1 + (P.c4Eq : ℂ)) ≠ 0 := by
    exact_mod_cast Complex.ofReal_ne_zero.mpr h1c_ne
  refine ⟨?_, ?_, ?_⟩
  · have hidA :
        (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) =
        ((1 + P.c4Eq : ℝ) : ℂ) *
          (1 + Complex.I * (((P.muA / (1 + P.c4Eq)) * ω : ℝ) : ℂ)) := by
      push_cast; field_simp; ring
    calc (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) * saosApproxA P ω γ0
        = ((1 + P.c4Eq : ℝ) : ℂ) * (γ0 : ℂ) *
            ((1 + Complex.I * (((P.muA / (1 + P.c4Eq)) * ω : ℝ) : ℂ)) *
              maxwellModeComplex ((P.muA / (1 + P.c4Eq)) * ω)) := by
          dsimp [saosApproxA]; rw [hidA]; ring
      _ = ((1 + P.c4Eq : ℝ) : ℂ) * (γ0 : ℂ) *
            (Complex.I * (((P.muA / (1 + P.c4Eq)) * ω : ℝ) : ℂ)) := by
          rw [one_add_I_mul_maxwellModeComplex]
      _ = Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) := by push_cast; field_simp
  · have hidB :
        (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) =
        1 + Complex.I * ((P.epsB * P.muA * ω : ℝ) : ℂ) := by push_cast; ring
    calc (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) * saosApproxB P ω γ0
        = (γ0 : ℂ) * ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) *
            ((1 + Complex.I * ((P.epsB * P.muA * ω : ℝ) : ℂ)) *
              maxwellModeComplex (P.epsB * P.muA * ω)) := by
          dsimp [saosApproxB]; rw [hidB]; ring
      _ = (γ0 : ℂ) * ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) *
            (Complex.I * ((P.epsB * P.muA * ω : ℝ) : ℂ)) := by
          rw [one_add_I_mul_maxwellModeComplex]
      _ = Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
            ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) := by push_cast; ring
  · have hidC :
        (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) =
        1 + Complex.I * ((P.epsC * P.muA * ω : ℝ) : ℂ) := by push_cast; ring
    calc (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) * saosApproxC P ω γ0
        = (γ0 : ℂ) * ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) *
            ((1 + Complex.I * ((P.epsC * P.muA * ω : ℝ) : ℂ)) *
              maxwellModeComplex (P.epsC * P.muA * ω)) := by
          dsimp [saosApproxC]; rw [hidC]; ring
      _ = (γ0 : ℂ) * ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) *
            (Complex.I * ((P.epsC * P.muA * ω : ℝ) : ℂ)) := by
          rw [one_add_I_mul_maxwellModeComplex]
      _ = Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
            ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) := by push_cast; ring

/-- **Asymptotic residual bounds for the decoupled three-mode Maxwell approximation**
(`PR-manuscript.tex`, Eqs. (7a–c) vs Eqs. (8a–c), line 336): substituting
`(saosApproxA, saosApproxB, saosApproxC)` into the full coupled SAOS system Eqs. (7a–c) yields
coupled reaction-coupling residuals of order `O(ε_B)` in the A and B equations and `O(ε_C)` in the
C equation. -/
theorem saosApprox_coupled_residual_bound (P : CascadeCoefficients) (ω γ0 : ℝ) :
    let kAB := P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)
    let kBC := P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
    let A1 := saosApproxA P ω γ0
    let B1 := saosApproxB P ω γ0
    let C1 := saosApproxC P ω γ0
    let resA := (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) * A1 -
      (kAB : ℂ) * B1 - Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ)
    let resB := (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
        ((1 + (P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ)) * B1 -
      (((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * C1 - ((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * A1 -
      Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
        ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ)
    let resC := (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
        ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ)) * C1 -
      (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * B1 -
      ((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * A1 -
      Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
        ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ)
    ‖resA‖ ≤ P.c4Eq * P.muA * |ω| * |γ0| * P.epsB ∧
    ‖resB‖ ≤ P.epsB * |γ0| *
      ((P.q : ℝ) * P.c1Eq * (P.eqDensityB / (P.q : ℝ)) +
        (P.q : ℝ) * kAB * (P.eqDensityB / (P.q : ℝ)) +
        (P.q : ℝ) * kBC * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) + P.α * P.c4Eq) ∧
    ‖resC‖ ≤ P.epsC * |γ0| *
      ((P.p : ℝ) * (P.q : ℝ) * kBC * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) +
        (P.p : ℝ) * (P.q : ℝ) * P.c1Eq * (P.eqDensityB / (P.q : ℝ)) + P.β * P.c4Eq) := by
  rcases saosApprox_uncoupled_maxwell_identities P ω γ0 with ⟨hA, hB, hC⟩
  have hq0 : P.q ≠ 0 := by have := P.hq; omega
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by omega : 0 < P.q)
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hnB_pos := P.eqDensityB_pos
  have hnC_pos := P.eqDensityC_pos
  have hq_fac : (Nat.factorial P.q : ℝ) = (P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hq0).symm
  have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hnB_ne : P.eqDensityB ≠ 0 := ne_of_gt hnB_pos
  have hc2_ne : P.c2Eq ≠ 0 := ne_of_gt P.hc2_pos
  have hq1_ne : (Nat.factorial (P.q - 1) : ℝ) ≠ 0 :=
    by exact_mod_cast Nat.factorial_ne_zero (P.q - 1)
  have hAB_id :
      (P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) *
        (P.eqDensityB / (P.q : ℝ)) = P.c4Eq := by
    have hpred : P.eqDensityB ^ (P.q - 1) * P.eqDensityB =
        (Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq := by
      rw [← pow_succ, Nat.sub_add_cancel P.hq, P.eqDensityB_pow_q]
    calc P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
          (P.eqDensityB / (P.q : ℝ))
        = P.c2Eq * (P.eqDensityB ^ (P.q - 1) * P.eqDensityB) /
            ((P.q : ℝ) * (Nat.factorial (P.q - 1) : ℝ)) := by ring
      _ = P.c2Eq * ((Nat.factorial P.q : ℝ) * P.c4Eq / P.c2Eq) /
            (Nat.factorial P.q : ℝ) := by rw [hpred, hq_fac]
      _ = P.c4Eq := by field_simp
  have hA1_norm : ‖saosApproxA P ω γ0‖ ≤ |γ0| := by
    dsimp [saosApproxA]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_maxwellModeComplex_le_one _)
  have hB1_norm : ‖saosApproxB P ω γ0‖ ≤ |γ0| * (P.eqDensityB / (P.q : ℝ)) := by
    dsimp [saosApproxB]
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hnB_pos hq_pos)]
    exact mul_le_of_le_one_right (by positivity) (norm_maxwellModeComplex_le_one _)
  have hC1_norm : ‖saosApproxC P ω γ0‖ ≤ |γ0| * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) := by
    dsimp [saosApproxC]
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hnC_pos (mul_pos hp_pos hq_pos))]
    exact mul_le_of_le_one_right (by positivity) (norm_maxwellModeComplex_le_one _)
  have hmax_lin : ∀ x : ℝ, ‖maxwellModeComplex x‖ ≤ |x| := by
    intro x
    have hden : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hsq : ‖maxwellModeComplex x‖ ^ 2 = x ^ 2 / (1 + x ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, maxwellModeComplex_re,
        maxwellModeComplex_im]
      have hd : (1 + x ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    have hle : ‖maxwellModeComplex x‖ ^ 2 ≤ |x| ^ 2 := by
      rw [hsq, sq_abs]
      exact div_le_self (sq_nonneg x) hden
    nlinarith [norm_nonneg (maxwellModeComplex x), abs_nonneg x]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hresA :
        (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) * saosApproxA P ω γ0 -
          ((P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) : ℝ) : ℂ) *
            saosApproxB P ω γ0 -
          Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) =
        -((P.c4Eq : ℂ) * (γ0 : ℂ) * maxwellModeComplex (P.epsB * P.muA * ω)) := by
      have h1 : (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) *
          saosApproxA P ω γ0 - Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) = 0 :=
        sub_eq_zero.mpr hA
      calc (Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) * saosApproxA P ω γ0 -
            ((P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) : ℝ) : ℂ) *
              saosApproxB P ω γ0 -
            Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ)
          = ((Complex.I * (P.muA : ℂ) * (ω : ℂ) + ((1 + P.c4Eq : ℝ) : ℂ)) *
              saosApproxA P ω γ0 - Complex.I * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ)) -
            ((P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) : ℝ) : ℂ) *
              saosApproxB P ω γ0 := by ring
        _ = -((P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) : ℝ) : ℂ) *
              saosApproxB P ω γ0 := by rw [h1, zero_sub]; ring
        _ = -((((P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) *
              (P.eqDensityB / (P.q : ℝ)) : ℝ) : ℂ) * (γ0 : ℂ) *
              maxwellModeComplex (P.epsB * P.muA * ω)) := by
            dsimp [saosApproxB]; push_cast; ring
        _ = -((P.c4Eq : ℂ) * (γ0 : ℂ) * maxwellModeComplex (P.epsB * P.muA * ω)) := by
            rw [hAB_id]
    rw [hresA, norm_neg, Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos P.hc4_pos]
    have hc4_nn : 0 ≤ P.c4Eq * |γ0| := mul_nonneg (le_of_lt P.hc4_pos) (abs_nonneg _)
    calc P.c4Eq * |γ0| * ‖maxwellModeComplex (P.epsB * P.muA * ω)‖
        ≤ P.c4Eq * |γ0| * |P.epsB * P.muA * ω| :=
          mul_le_mul_of_nonneg_left (hmax_lin _) hc4_nn
      _ = P.c4Eq * P.muA * |ω| * |γ0| * P.epsB := by
          rw [abs_mul, abs_mul, abs_of_pos P.epsB_pos, abs_of_pos P.muA_pos]; ring
  · set kAB := P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)
    set kBC := P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
    have hkAB_nn : 0 ≤ kAB := by
      have := P.hc2_pos; have := hnB_pos; positivity
    have hkBC_nn : 0 ≤ kBC := by
      have := P.hc3_pos; have := hnC_pos; positivity
    have hresB :
        (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
            ((1 + (P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ)) *
            saosApproxB P ω γ0 -
          (((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 -
          ((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 -
          Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
            ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) =
        (((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) *
            saosApproxB P ω γ0 -
          (((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 -
          ((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 := by
      have hsub :
          (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
              ((1 + (P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ)) *
              saosApproxB P ω γ0 -
            Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
              ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ) =
          (((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) *
            saosApproxB P ω γ0 := by
        calc (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
                ((1 + (P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ)) *
                saosApproxB P ω γ0 -
              Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
                ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ)
            = ((Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) * saosApproxB P ω γ0 -
                Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
                  ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ)) +
              (((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) *
                saosApproxB P ω γ0 := by push_cast; ring
          _ = (((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) *
                saosApproxB P ω γ0 := by rw [sub_eq_zero.mpr hB, zero_add]
      calc (Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
              ((1 + (P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ)) *
              saosApproxB P ω γ0 -
            (((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 -
            ((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 -
            Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
              ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ)
          = ((Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
              ((1 + (P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ)) *
              saosApproxB P ω γ0 -
            Complex.I * (P.epsB : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
              ((P.eqDensityB / (P.q : ℝ) : ℝ) : ℂ)) -
            (((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 -
            ((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 := by ring
        _ = _ := by rw [hsub]
    rw [hresB]
    have htri1 := norm_sub_le
      ((((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) *
          saosApproxB P ω γ0 -
        (((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0)
      (((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0)
    have htri2 := norm_sub_le
      ((((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) * saosApproxB P ω γ0)
      ((((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0)
    have hc1 := P.hc1_pos; have hepsB := P.epsB_pos
    have hc4 := P.hc4_pos; have hα := P.hα
    have hn1 : ‖(((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB : ℝ) : ℂ) *
        saosApproxB P ω γ0‖ ≤
        ((P.q : ℝ) * P.epsB * P.c1Eq + (P.q : ℝ) * P.epsB * kAB) *
          (|γ0| * (P.eqDensityB / (P.q : ℝ))) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have hn2 : ‖(((P.q : ℝ) * P.epsB * kBC : ℝ) : ℂ) * saosApproxC P ω γ0‖ ≤
        ((P.q : ℝ) * P.epsB * kBC) * (|γ0| * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)))) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have hn3 : ‖((P.α * P.epsB * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0‖ ≤
        (P.α * P.epsB * P.c4Eq) * |γ0| := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    linarith
  · set kBC := P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
    have hkBC_nn : 0 ≤ kBC := by
      have := P.hc3_pos; have := hnC_pos; positivity
    have hresC :
        (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
            ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ)) * saosApproxC P ω γ0 -
          (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0 -
          ((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 -
          Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
            ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) =
        (((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 -
          (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0 -
          ((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 := by
      have hsub :
          (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
              ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ)) * saosApproxC P ω γ0 -
            Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
              ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ) =
          (((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 := by
        calc (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
                ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ)) * saosApproxC P ω γ0 -
              Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
                ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ)
            = ((Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) + 1) * saosApproxC P ω γ0 -
                Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
                  ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ)) +
              (((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 := by
              push_cast; ring
          _ = (((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 := by
              rw [sub_eq_zero.mpr hC, zero_add]
      calc (Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
              ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ)) * saosApproxC P ω γ0 -
            (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0 -
            ((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 -
            Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
              ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ)
          = ((Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) +
              ((1 + (P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ)) * saosApproxC P ω γ0 -
            Complex.I * (P.epsC : ℂ) * (P.muA : ℂ) * (ω : ℂ) * (γ0 : ℂ) *
              ((P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) : ℝ) : ℂ)) -
            (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0 -
            ((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0 := by ring
        _ = _ := by rw [hsub]
    rw [hresC]
    have htri1 := norm_sub_le
      ((((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0 -
        (((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0)
      (((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0)
    have htri2 := norm_sub_le
      ((((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0)
      ((((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0)
    have hc1 := P.hc1_pos; have hepsC := P.hepsC_pos
    have hc4 := P.hc4_pos; have hβ := P.hβ
    have hn1 : ‖(((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC : ℝ) : ℂ) * saosApproxC P ω γ0‖ ≤
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * kBC) *
          (|γ0| * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)))) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have hn2 : ‖(((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq : ℝ) : ℂ) * saosApproxB P ω γ0‖ ≤
        ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq) * (|γ0| * (P.eqDensityB / (P.q : ℝ))) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have hn3 : ‖((P.β * P.epsC * P.c4Eq : ℝ) : ℂ) * saosApproxA P ω γ0‖ ≤
        (P.β * P.epsC * P.c4Eq) * |γ0| := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    linarith

/-! ### Dimensional Storage and Loss Moduli (Section 3.1, Eqs. (9a–b)) -/

/-- Dimensional three-mode Maxwell storage modulus `G'(ω')` (`PR-manuscript.tex`, Eq. (9a),
line 348). -/
noncomputable def storageModulus (G0 nB0 nC0 lamEff lamB lamC ω' : ℝ) : ℝ :=
  G0 * ((lamEff * ω') ^ 2 / (1 + (lamEff * ω') ^ 2) +
    nB0 * ((lamB * ω') ^ 2 / (1 + (lamB * ω') ^ 2)) +
    nC0 * ((lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2)))

lemma storageModulus_def (G0 nB0 nC0 lamEff lamB lamC ω' : ℝ) :
    storageModulus G0 nB0 nC0 lamEff lamB lamC ω' =
      G0 * ((lamEff * ω') ^ 2 / (1 + (lamEff * ω') ^ 2) +
        nB0 * ((lamB * ω') ^ 2 / (1 + (lamB * ω') ^ 2)) +
        nC0 * ((lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2))) := by
  unfold storageModulus; rfl

/-- Dimensional three-mode Maxwell loss modulus `G''(ω')` (`PR-manuscript.tex`, Eq. (9b),
line 350). -/
noncomputable def lossModulus (G0 nB0 nC0 lamEff lamB lamC ηs ω' : ℝ) : ℝ :=
  G0 * ((lamEff * ω') / (1 + (lamEff * ω') ^ 2) +
    nB0 * ((lamB * ω') / (1 + (lamB * ω') ^ 2)) +
    nC0 * ((lamC * ω') / (1 + (lamC * ω') ^ 2))) + ηs * ω'

lemma lossModulus_def (G0 nB0 nC0 lamEff lamB lamC ηs ω' : ℝ) :
    lossModulus G0 nB0 nC0 lamEff lamB lamC ηs ω' =
      G0 * ((lamEff * ω') / (1 + (lamEff * ω') ^ 2) +
        nB0 * ((lamB * ω') / (1 + (lamB * ω') ^ 2)) +
        nC0 * ((lamC * ω') / (1 + (lamC * ω') ^ 2))) + ηs * ω' := by
  unfold lossModulus; rfl

/-- **Three-mode Maxwell dynamic moduli theorem** (`PR-manuscript.tex`, Eqs. (9a–b),
lines 345–353): superposing the three species' SAOS stress contributions
`G_0 (A_{rθ}^1 + q B_{rθ}^1 + p q C_{rθ}^1) / γ^0 + i η_s ω'` with `λ_eff = λ_A / (1 + c_{4,eq})`,
`λ_B = ε_B λ_A`, `λ_C = ε_C λ_A`, and `ω = λ_eff ω'` yields `G'(ω') + i G''(ω')`. -/
theorem three_mode_maxwell_moduli (P : CascadeCoefficients) {G0 lamA ηs ω' γ0 : ℝ}
    (hlamA : 0 < lamA) (hγ0 : γ0 ≠ 0) :
    let lamEff := lamA / (1 + P.c4Eq)
    let lamB := P.epsB * lamA
    let lamC := P.epsC * lamA
    let ω := lamEff * ω'
    let complexModulus :=
      (G0 : ℂ) * (saosApproxA P ω γ0 + ((P.q : ℝ) : ℂ) * saosApproxB P ω γ0 +
        ((P.p : ℝ) * (P.q : ℝ) : ℂ) * saosApproxC P ω γ0) / (γ0 : ℂ) +
      Complex.I * (ηs : ℂ) * (ω' : ℂ)
    complexModulus.re = storageModulus G0 P.eqDensityB P.eqDensityC lamEff lamB lamC ω' ∧
    complexModulus.im = lossModulus G0 P.eqDensityB P.eqDensityC lamEff lamB lamC ηs ω' := by
  dsimp only
  have h1c_ne : (1 + P.c4Eq : ℝ) ≠ 0 := by have := P.hc4_pos; positivity
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hq; omega : P.q ≠ 0)
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hp; omega : P.p ≠ 0)
  have hlamA_ne : lamA ≠ 0 := ne_of_gt hlamA
  have hxA : P.muA / (1 + P.c4Eq) * (lamA / (1 + P.c4Eq) * ω') =
      lamA / (1 + P.c4Eq) * ω' := by
    rw [CascadeCoefficients.muA_def]; field_simp
  have hxB : P.epsB * P.muA * (lamA / (1 + P.c4Eq) * ω') = P.epsB * lamA * ω' := by
    rw [CascadeCoefficients.muA_def]; field_simp
  have hxC : P.epsC * P.muA * (lamA / (1 + P.c4Eq) * ω') = P.epsC * lamA * ω' := by
    rw [CascadeCoefficients.muA_def]; field_simp
  have hsimp :
      (G0 : ℂ) * (saosApproxA P (lamA / (1 + P.c4Eq) * ω') γ0 +
        ((P.q : ℝ) : ℂ) * saosApproxB P (lamA / (1 + P.c4Eq) * ω') γ0 +
        ((P.p : ℝ) * (P.q : ℝ) : ℂ) * saosApproxC P (lamA / (1 + P.c4Eq) * ω') γ0) / (γ0 : ℂ) +
        Complex.I * (ηs : ℂ) * (ω' : ℂ) =
      (G0 : ℂ) * (maxwellModeComplex (lamA / (1 + P.c4Eq) * ω') +
        (P.eqDensityB : ℂ) * maxwellModeComplex (P.epsB * lamA * ω') +
        (P.eqDensityC : ℂ) * maxwellModeComplex (P.epsC * lamA * ω')) +
        Complex.I * (ηs : ℂ) * (ω' : ℂ) := by
    dsimp [saosApproxA, saosApproxB, saosApproxC]
    rw [hxA, hxB, hxC]
    have hγ0_c : (γ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ0
    have hq_c : (P.q : ℂ) ≠ 0 := by exact_mod_cast Complex.ofReal_ne_zero.mpr hq_ne
    have hp_c : (P.p : ℂ) ≠ 0 := by exact_mod_cast Complex.ofReal_ne_zero.mpr hp_ne
    push_cast
    field_simp
  rw [hsimp]
  constructor
  · simp [storageModulus_def]
  · simp [lossModulus_def]

/-- Strict positivity of storage and loss moduli for `ω' > 0` (`PR-manuscript.tex`, Eq. (9)). -/
theorem storage_and_loss_moduli_pos {G0 nB0 nC0 lamEff lamB lamC ηs ω' : ℝ}
    (hG0 : 0 < G0) (hnB0 : 0 ≤ nB0) (hnC0 : 0 ≤ nC0)
    (hlamEff : 0 < lamEff) (hlamB : 0 ≤ lamB) (hlamC : 0 ≤ lamC)
    (hηs : 0 ≤ ηs) (hω' : 0 < ω') :
    0 < storageModulus G0 nB0 nC0 lamEff lamB lamC ω' ∧
    0 < lossModulus G0 nB0 nC0 lamEff lamB lamC ηs ω' := by
  have h1 : 0 < (lamEff * ω') ^ 2 / (1 + (lamEff * ω') ^ 2) := by positivity
  have h2 : 0 ≤ nB0 * ((lamB * ω') ^ 2 / (1 + (lamB * ω') ^ 2)) := by positivity
  have h3 : 0 ≤ nC0 * ((lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2)) := by positivity
  have h4 : 0 < (lamEff * ω') / (1 + (lamEff * ω') ^ 2) := by positivity
  have h5 : 0 ≤ nB0 * ((lamB * ω') / (1 + (lamB * ω') ^ 2)) := by positivity
  have h6 : 0 ≤ nC0 * ((lamC * ω') / (1 + (lamC * ω') ^ 2)) := by positivity
  refine ⟨?_, ?_⟩
  · rw [storageModulus_def]; nlinarith
  · rw [lossModulus_def]; nlinarith

/-- High-frequency rubbery plateau bound `G'(ω') < G_0 (1 + n_B^0 + n_C^0)` (`PR-manuscript.tex`,
line 361). -/
theorem storageModulus_lt_plateau {G0 nB0 nC0 lamEff lamB lamC ω' : ℝ}
    (hG0 : 0 < G0) (hnB0 : 0 ≤ nB0) (hnC0 : 0 ≤ nC0) :
    storageModulus G0 nB0 nC0 lamEff lamB lamC ω' < G0 * (1 + nB0 + nC0) := by
  have h1 : (lamEff * ω') ^ 2 / (1 + (lamEff * ω') ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [sq_nonneg (lamEff * ω')]
  have h2 : (lamB * ω') ^ 2 / (1 + (lamB * ω') ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [sq_nonneg (lamB * ω')]
  have h3 : (lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [sq_nonneg (lamC * ω')]
  have h2' : nB0 * ((lamB * ω') ^ 2 / (1 + (lamB * ω') ^ 2)) ≤ nB0 := by
    simpa using mul_le_mul_of_nonneg_left h2 hnB0
  have h3' : nC0 * ((lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2)) ≤ nC0 := by
    simpa using mul_le_mul_of_nonneg_left h3 hnC0
  rw [storageModulus_def]
  nlinarith

private lemma maxwell_elastic_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / (1 + a ^ 2) ≤ b ^ 2 / (1 + b ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg b]

private lemma maxwell_elastic_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 2 / (1 + a ^ 2) < b ^ 2 / (1 + b ^ 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- Strict monotonicity of the storage modulus `G'(ω')` on `ω' ≥ 0` (`PR-manuscript.tex`,
Section 3.1, Fig. 2). -/
theorem storageModulus_strictMonoOn_freq {G0 nB0 nC0 lamEff lamB lamC : ℝ}
    (hG0 : 0 < G0) (hnB0 : 0 ≤ nB0) (hnC0 : 0 ≤ nC0)
    (hlamEff : 0 < lamEff) (hlamB : 0 ≤ lamB) (hlamC : 0 ≤ lamC) :
    StrictMonoOn (storageModulus G0 nB0 nC0 lamEff lamB lamC) (Set.Ici 0) := by
  intro ω1 hω1 ω2 hω2 hlt
  have h1 : (lamEff * ω1) ^ 2 / (1 + (lamEff * ω1) ^ 2) <
      (lamEff * ω2) ^ 2 / (1 + (lamEff * ω2) ^ 2) :=
    maxwell_elastic_strictMono (mul_nonneg hlamEff.le hω1) (mul_lt_mul_of_pos_left hlt hlamEff)
  have h2 : (lamB * ω1) ^ 2 / (1 + (lamB * ω1) ^ 2) ≤
      (lamB * ω2) ^ 2 / (1 + (lamB * ω2) ^ 2) :=
    maxwell_elastic_mono (mul_nonneg hlamB hω1) (mul_le_mul_of_nonneg_left hlt.le hlamB)
  have h3 : (lamC * ω1) ^ 2 / (1 + (lamC * ω1) ^ 2) ≤
      (lamC * ω2) ^ 2 / (1 + (lamC * ω2) ^ 2) :=
    maxwell_elastic_mono (mul_nonneg hlamC hω1) (mul_le_mul_of_nonneg_left hlt.le hlamC)
  rw [storageModulus_def, storageModulus_def]
  nlinarith [mul_le_mul_of_nonneg_left h2 hnB0, mul_le_mul_of_nonneg_left h3 hnC0]

private lemma tendsto_maxwell_elastic_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ω' : ℝ ↦ (c * ω') ^ 2 / (1 + (c * ω') ^ 2)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun ω' : ℝ ↦ (c * ω') ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num) |>.comp (tendsto_id.const_mul_atTop hc)
  have hinv : Tendsto (fun ω' : ℝ ↦ (1 + (c * ω') ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hsq)
  have heq : (fun ω' : ℝ ↦ (c * ω') ^ 2 / (1 + (c * ω') ^ 2)) =
      fun ω' ↦ 1 - (1 + (c * ω') ^ 2)⁻¹ := by
    ext ω'
    have hden : 1 + (c * ω') ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub hinv

/-- High-frequency plateau convergence `G'(ω') → G_0 (1 + n_B^0 + n_C^0)` as `ω' → ∞`
(`PR-manuscript.tex`, line 361). -/
theorem storageModulus_tendsto_plateau {G0 nB0 nC0 lamEff lamB lamC : ℝ}
    (hlamEff : 0 < lamEff) (hlamB : 0 < lamB) (hlamC : 0 < lamC) :
    Tendsto (storageModulus G0 nB0 nC0 lamEff lamB lamC) atTop (𝓝 (G0 * (1 + nB0 + nC0))) := by
  have hfn : storageModulus G0 nB0 nC0 lamEff lamB lamC = fun ω' ↦
      G0 * ((lamEff * ω') ^ 2 / (1 + (lamEff * ω') ^ 2) +
        nB0 * ((lamB * ω') ^ 2 / (1 + (lamB * ω') ^ 2)) +
        nC0 * ((lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2))) :=
    funext fun ω' ↦ storageModulus_def G0 nB0 nC0 lamEff lamB lamC ω'
  rw [hfn]
  have hA := tendsto_maxwell_elastic_atTop hlamEff
  have hB := (tendsto_maxwell_elastic_atTop hlamB).const_mul nB0
  have hC := (tendsto_maxwell_elastic_atTop hlamC).const_mul nC0
  simpa [mul_one] using ((hA.add hB).add hC).const_mul G0

/-- **Three-species high-frequency moduli enhancement over the two-species model**
(`PR-manuscript.tex`, line 362, Fig. 2): adding the short-chain species `C` (`n_C^0 > 0, λ_C > 0`)
strictly increases both `G'(ω')` and `G''(ω')` at every `ω' > 0`. -/
theorem three_species_highFreq_moduli_exceed_two_species
    {G0 nB0 nC0 lamEff lamB lamC ηs ω' : ℝ}
    (hG0 : 0 < G0) (hnC0 : 0 < nC0) (hlamC : 0 < lamC) (hω' : 0 < ω') :
    storageModulus G0 nB0 0 lamEff lamB lamC ω' <
      storageModulus G0 nB0 nC0 lamEff lamB lamC ω' ∧
    lossModulus G0 nB0 0 lamEff lamB lamC ηs ω' <
      lossModulus G0 nB0 nC0 lamEff lamB lamC ηs ω' := by
  have h1 : 0 < G0 * (nC0 * ((lamC * ω') ^ 2 / (1 + (lamC * ω') ^ 2))) := by positivity
  have h2 : 0 < G0 * (nC0 * ((lamC * ω') / (1 + (lamC * ω') ^ 2))) := by positivity
  rw [storageModulus_def, storageModulus_def, lossModulus_def, lossModulus_def]
  constructor <;> linarith

/-- High-frequency viscous upturn `G''(ω') → ∞` when `η_s > 0` (`PR-manuscript.tex`,
line 362, Fig. 2). -/
theorem lossModulus_solvent_highFreq_tendsto {G0 nB0 nC0 lamEff lamB lamC ηs : ℝ}
    (hG0 : 0 ≤ G0) (hnB0 : 0 ≤ nB0) (hnC0 : 0 ≤ nC0)
    (hlamEff : 0 ≤ lamEff) (hlamB : 0 ≤ lamB) (hlamC : 0 ≤ lamC) (hηs : 0 < ηs) :
    Tendsto (lossModulus G0 nB0 nC0 lamEff lamB lamC ηs) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hηs)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ω' hω'
  have h1 : 0 ≤ lamEff * ω' / (1 + (lamEff * ω') ^ 2) := by positivity
  have h2 : 0 ≤ nB0 * (lamB * ω' / (1 + (lamB * ω') ^ 2)) := by positivity
  have h3 : 0 ≤ nC0 * (lamC * ω' / (1 + (lamC * ω') ^ 2)) := by positivity
  rw [lossModulus_def]
  dsimp only [id_eq]
  nlinarith

/-- Parametric sensitivity of `G'(ω')` (`PR-manuscript.tex`, lines 363–384, Fig. 3b–c):
increasing the intermediate density `n_B^0` or relaxation time `λ_B` (or short-chain `n_C^0, λ_C`)
monotonically increases the storage modulus at every frequency `ω' ≥ 0`. -/
theorem storageModulus_param_sensitivity {G0 nB1 nB2 nC1 nC2 lamEff lamB1 lamB2 lamC1 lamC2 ω' : ℝ}
    (hG0 : 0 < G0) (hnB1 : 0 ≤ nB1) (hnB : nB1 ≤ nB2)
    (hnC1 : 0 ≤ nC1) (hnC : nC1 ≤ nC2)
    (hlamB1 : 0 ≤ lamB1) (hlamB : lamB1 ≤ lamB2)
    (hlamC1 : 0 ≤ lamC1) (hlamC : lamC1 ≤ lamC2)
    (hω' : 0 ≤ ω') :
    storageModulus G0 nB1 nC1 lamEff lamB1 lamC1 ω' ≤
      storageModulus G0 nB2 nC2 lamEff lamB2 lamC2 ω' := by
  have hmB := maxwell_elastic_mono (mul_nonneg hlamB1 hω') (mul_le_mul_of_nonneg_right hlamB hω')
  have hmC := maxwell_elastic_mono (mul_nonneg hlamC1 hω') (mul_le_mul_of_nonneg_right hlamC hω')
  have hposB : 0 ≤ (lamB1 * ω') ^ 2 / (1 + (lamB1 * ω') ^ 2) := by positivity
  have hposC : 0 ≤ (lamC1 * ω') ^ 2 / (1 + (lamC1 * ω') ^ 2) := by positivity
  have htermB :
      nB1 * ((lamB1 * ω') ^ 2 / (1 + (lamB1 * ω') ^ 2)) ≤
      nB2 * ((lamB2 * ω') ^ 2 / (1 + (lamB2 * ω') ^ 2)) :=
    mul_le_mul hnB hmB hposB (le_trans hnB1 hnB)
  have htermC :
      nC1 * ((lamC1 * ω') ^ 2 / (1 + (lamC1 * ω') ^ 2)) ≤
      nC2 * ((lamC2 * ω') ^ 2 / (1 + (lamC2 * ω') ^ 2)) :=
    mul_le_mul hnC hmC hposC (le_trans hnC1 hnC)
  rw [storageModulus_def, storageModulus_def]
  nlinarith

/-- Terminal Maxwell crossover frequency `ω'_c = 1 / λ_eff` where `G'(ω'_c) = G''(ω'_c)` in the
single-mode terminal limit (`n_B^0 = n_C^0 = 0`, `η_s = 0`), shifting strictly upward as `λ_eff`
decreases (`PR-manuscript.tex`, line 363, Fig. 3a). -/
theorem primary_crossover_freq_characterization {G0 lamEff ω' : ℝ}
    (hG0 : 0 < G0) (hlamEff : 0 < lamEff) (hω' : 0 < ω') :
    storageModulus G0 0 0 lamEff 0 0 ω' = lossModulus G0 0 0 lamEff 0 0 0 ω' ↔
      ω' = lamEff⁻¹ := by
  have hlam_ne : lamEff ≠ 0 := ne_of_gt hlamEff
  have hden : 1 + (lamEff * ω') ^ 2 ≠ 0 := by positivity
  simp only [storageModulus_def, lossModulus_def, zero_mul, add_zero]
  rw [mul_left_cancel_iff_of_pos hG0, div_eq_div_iff hden hden]
  constructor
  · intro h
    have hmul : (lamEff * ω' - 1) * ((lamEff * ω') * (1 + (lamEff * ω') ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have hprod : lamEff * ω' = 1 := sub_eq_zero.mp h1
      exact mul_left_cancel₀ hlam_ne (by rw [mul_inv_cancel₀ hlam_ne]; exact hprod)
    · exact absurd h2 (by positivity)
  · intro h
    rw [h, mul_inv_cancel₀ hlam_ne]
    norm_num

/-- Decreasing `λ_eff` strictly increases the terminal crossover frequency `ω'_c = λ_eff⁻¹`
(`PR-manuscript.tex`, line 363, Fig. 3a). -/
theorem primary_crossover_freq_anti_lamEff {lamEff1 lamEff2 : ℝ}
    (h1 : 0 < lamEff1) (hlt : lamEff1 < lamEff2) :
    lamEff2⁻¹ < lamEff1⁻¹ :=
  inv_strictAnti₀ h1 hlt

end

end Papers.arxiv_2606_31059
