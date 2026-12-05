/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.LYDM
public import Papers.arxiv_2610_15787.MobiusInvariance
public import Papers.arxiv_2610_15787.VectorSlicing
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Arbitrary-Dimension Vector Frank--Loss Disproof (`d ≥ 3`)

This module completes the proof of Theorem `thm:FL-vector-all-d` from Section 5 of
`arXiv:2610.15787` (`Frank_Loss_conjectures17.tex`):
1. Exact gauge seminorm, curl norm, and Rayleigh quotients `R_d^v` and `Q_d^v` of the odd-
   dimensional Loss--Yau--Dunne--Min potential `lydmPotD m` (`d = 2m + 1`, `m ≥ 1`).
2. Exact stereographic-slice evaluation of `trialAzimD d` and `trialAzimExtDeriv d` for all
   `d ≥ 3` in terms of `G_d d = 2^d / Nat.choose (2 * d) d` (with Beta and Gamma closed forms
   `beta_G_d` and `G_d_eq_gamma`) and `b_d d = 2 * (d - 1) / (3 * d - 2)`.
3. Strict sub-optimality ratio `Theta_d d = Z_d d ^ (1 / d) < 1` (`eq:Theta-d`) and energy-level
   ratio `ThetaQ_d d = √(Z_d d) = Theta_d d ^ (d / 2) < 1` for all `d ≥ 3` (`d = 3` explicitly,
   `d ≥ 4` via Wallis's central-binomial bound and exponential monotonicity).
4. Main theorem `thm_FL_vector_all_d`: universal upper bound
   `S_d^v ≤ Q_d^v(A_{T,d}) = 2^{d/2} |S^d|^{1/2} b_d / √G_d` for all `d ≥ 3` (even and odd),
   together with the odd-dimensional (`d = 2m + 1`) strict disproof
   `S_d^v ≤ Q_d^v(A_{T,d}) < Q_d^v(c F^* A_{LYDM,d} + G)` for every `c ≠ 0`, `F`, and `G = ∇φ`.

## Source correspondence

* `Frank_Loss_conjectures17.tex` (Section 5, lines 1151--1391):
  `thm:FL-vector-all-d`, `eq:Gd-bd`, `eq:vector-trial-Ld-d`, `eq:vector-trial-energy-d`,
  `eq:Theta-d`, `eq:vector-disproof-d`, `eq:WZ-slice`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Exact constants `G_d`, `b_d`, `Z_d`, `Theta_d`, `ThetaQ_d` and Beta identities -/

section ConstantsAndBeta

/-- Central-binomial Beta constant `G_d = 2^d / C(2d, d)`. -/
def G_d (d : ℕ) : ℝ := (2 : ℝ) ^ d / ((2 * d).choose d : ℝ)

/-- Definitional unfolding of `G_d`. -/
theorem G_d_def (d : ℕ) : G_d d = (2 : ℝ) ^ d / ((2 * d).choose d : ℝ) := by
  rw [G_d]

/-- Azimuthal curl Beta fraction `b_d = 2 (d - 1) / (3 d - 2)`. -/
def b_d (d : ℕ) : ℝ := 2 * ((d : ℝ) - 1) / (3 * (d : ℝ) - 2)

/-- Definitional unfolding of `b_d`. -/
theorem b_d_def (d : ℕ) : b_d d = 2 * ((d : ℝ) - 1) / (3 * (d : ℝ) - 2) := by
  rw [b_d]

/-- Quotient ratio power `Z_d = 4 C(2d, d) (d - 1)^2 / ((3d - 2)^2 (2(d - 1))^{d/2})`. -/
def Z_d (d : ℕ) : ℝ :=
  4 * ((2 * d).choose d : ℝ) * ((d : ℝ) - 1) ^ 2 /
    ((3 * (d : ℝ) - 2) ^ 2 * (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2))

/-- Definitional unfolding of `Z_d`. -/
theorem Z_d_def (d : ℕ) :
    Z_d d = 4 * ((2 * d).choose d : ℝ) * ((d : ℝ) - 1) ^ 2 /
      ((3 * (d : ℝ) - 2) ^ 2 * (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2)) := by
  rw [Z_d]

/-- Sub-optimality ratio `Θ_d = Z_d^{1/d} = R_d^v(A_{T,d}) / (√(2(d - 1)) |S^d|^{1/d})`
(`eq:Theta-d`). -/
def Theta_d (d : ℕ) : ℝ := Z_d d ^ (1 / (d : ℝ))

/-- Definitional unfolding of `Theta_d`. -/
theorem Theta_d_def (d : ℕ) : Theta_d d = Z_d d ^ (1 / (d : ℝ)) := by
  rw [Theta_d]

/-- Energy-level ratio `Θ_d^{d/2} = √(Z_d) = Q_d^v(A_{T,d}) / Q_d^v(A_{LYDM,d})`. -/
def ThetaQ_d (d : ℕ) : ℝ := Real.sqrt (Z_d d)

/-- Definitional unfolding of `ThetaQ_d`. -/
theorem ThetaQ_d_def (d : ℕ) : ThetaQ_d d = Real.sqrt (Z_d d) := by
  rw [ThetaQ_d]

theorem G_d_pos (d : ℕ) : 0 < G_d d := by
  rw [G_d_def]
  have hch : 0 < (2 * d).choose d := Nat.choose_pos (by omega)
  exact div_pos (by positivity) (Nat.cast_pos.2 hch)

theorem b_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < b_d d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [b_d_def]
  exact div_pos (by linarith) (by linarith)

theorem Z_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Z_d d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hch : 0 < (2 * d).choose d := Nat.choose_pos (by omega)
  rw [Z_d_def]
  have h1 : 0 < 4 * ((2 * d).choose d : ℝ) * ((d : ℝ) - 1) ^ 2 := by positivity
  have h2 : 0 < (3 * (d : ℝ) - 2) ^ 2 * (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
    refine mul_pos (by nlinarith) (Real.rpow_pos_of_pos (by linarith) _)
  exact div_pos h1 h2

theorem Theta_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Theta_d d := by
  rw [Theta_d_def]
  exact Real.rpow_pos_of_pos (Z_d_pos hd) _

theorem Theta_d_rpow_eq_ThetaQ_d {d : ℕ} (hd : 2 ≤ d) :
    Theta_d d ^ ((d : ℝ) / 2) = ThetaQ_d d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [Theta_d_def, ThetaQ_d_def, ← Real.rpow_mul (Z_d_pos hd).le,
    show (1 / (d : ℝ)) * ((d : ℝ) / 2) = 1 / 2 by field_simp [hd_pos.ne'],
    Real.sqrt_eq_rpow]

private lemma beta_eq_gamma_mul_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have heq : (Real.Gamma a : ℂ) * (Real.Gamma b : ℂ) / (Real.Gamma (a + b) : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, Complex.ofReal_re]

/-- Exact Beta formula `((d - 1) / 2) * B(d/2 + 1, (d - 1) / 2) = G_d d` (`eq:Gd-bd`). -/
theorem beta_G_d {d : ℕ} (hd : 3 ≤ d) :
    (((d : ℝ) - 1) / 2) *
      ProbabilityTheory.beta ((d : ℝ) / 2 + 1) (((d : ℝ) - 1) / 2) = G_d d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (0 : ℝ) < (d : ℝ) / 2 + 1 := by linarith
  have hb : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by linarith
  have hab : (d : ℝ) / 2 + 1 + ((d : ℝ) - 1) / 2 = (d : ℝ) + 1 / 2 := by ring
  rw [beta_eq_gamma_mul_gamma_div ha hb, hab]
  have hG_add1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one hd2_pos.ne'
  have hG_add2 : Real.Gamma (((d : ℝ) + 1) / 2) =
      (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
    rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring]
    exact Real.Gamma_add_one hb.ne'
  have hdup1 := Real.Gamma_mul_Gamma_add_half_of_pos hd2_pos
  rw [show 2 * ((d : ℝ) / 2) = (d : ℝ) by ring,
    show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring,
    show 1 - (d : ℝ) = -((d : ℝ) - 1) by ring] at hdup1
  have hdup2 := Real.Gamma_mul_Gamma_add_half_of_pos hd_pos
  rw [show (1 : ℝ) - 2 * (d : ℝ) = -(2 * (d : ℝ) - 1) by ring] at hdup2
  have hGd_ne : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hG2d_ne : Real.Gamma (2 * (d : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGh_ne : Real.Gamma ((d : ℝ) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2_ratio : (2 : ℝ) ^ (-((d : ℝ) - 1)) / (2 : ℝ) ^ (-(2 * (d : ℝ) - 1)) =
      (2 : ℝ) ^ d := by
    rw [← Real.rpow_sub two_pos, ← Real.rpow_natCast]
    congr 1; ring
  have hgam_d : Real.Gamma ((d : ℝ) + 1) = (Nat.factorial d : ℝ) :=
    Real.Gamma_nat_eq_factorial d
  have hgam_2d : Real.Gamma (2 * (d : ℝ) + 1) = (Nat.factorial (2 * d) : ℝ) := by
    rw [show 2 * (d : ℝ) + 1 = ((2 * d : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (2 * d)
  have hGd_p1 : Real.Gamma ((d : ℝ) + 1) = (d : ℝ) * Real.Gamma (d : ℝ) :=
    Real.Gamma_add_one hd_pos.ne'
  have hG2d_p1 : Real.Gamma (2 * (d : ℝ) + 1) = (2 * (d : ℝ)) * Real.Gamma (2 * (d : ℝ)) :=
    Real.Gamma_add_one (by linarith)
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ 2 * d)
  rw [show 2 * d - d = d by omega, mul_assoc] at hchoose
  have hchooseR : ((2 * d).choose d : ℝ) * ((Nat.factorial d : ℝ) * (Nat.factorial d : ℝ)) =
      (Nat.factorial (2 * d) : ℝ) := by
    exact_mod_cast hchoose
  have hch_pos : ((2 * d).choose d : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Nat.choose_pos (by omega))).ne'
  have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.factorial_pos d)).ne'
  have hcomb : (d : ℝ) / 2 * (Real.Gamma (d : ℝ) ^ 2 / Real.Gamma (2 * (d : ℝ))) =
      1 / ((2 * d).choose d : ℝ) := by
    have h1 : Real.Gamma (d : ℝ) = (Nat.factorial d : ℝ) / (d : ℝ) := by
      rw [eq_div_iff hd_pos.ne', mul_comm, ← hGd_p1, hgam_d]
    have h2 : Real.Gamma (2 * (d : ℝ)) = (Nat.factorial (2 * d) : ℝ) / (2 * (d : ℝ)) := by
      rw [eq_div_iff (by linarith : 2 * (d : ℝ) ≠ 0), mul_comm, ← hG2d_p1, hgam_2d]
    rw [h1, h2, ← hchooseR]
    field_simp [hd_pos.ne', hch_pos, hfac_ne]
  have hnum : (((d : ℝ) - 1) / 2) *
      (Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (((d : ℝ) - 1) / 2)) =
      (d : ℝ) / 2 * (Real.Gamma (d : ℝ) * (2 : ℝ) ^ (-((d : ℝ) - 1)) * Real.sqrt Real.pi) := by
    rw [hG_add1]
    calc
      (((d : ℝ) - 1) / 2) * (((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) *
          Real.Gamma (((d : ℝ) - 1) / 2))
        = ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2) *
            ((((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2))) := by ring
      _ = ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
          rw [hG_add2]
      _ = _ := by rw [hdup1]
  have hden : Real.Gamma ((d : ℝ) + 1 / 2) =
      Real.Gamma (2 * (d : ℝ)) * (2 : ℝ) ^ (-(2 * (d : ℝ) - 1)) * Real.sqrt Real.pi /
        Real.Gamma (d : ℝ) := by
    rw [eq_div_iff hGd_ne, mul_comm, hdup2]
  rw [mul_div_assoc', hnum, hden, G_d_def]
  calc
    (d : ℝ) / 2 * (Real.Gamma (d : ℝ) * (2 : ℝ) ^ (-((d : ℝ) - 1)) * Real.sqrt Real.pi) /
        (Real.Gamma (2 * (d : ℝ)) * (2 : ℝ) ^ (-(2 * (d : ℝ) - 1)) * Real.sqrt Real.pi /
          Real.Gamma (d : ℝ))
      = ((d : ℝ) / 2 * (Real.Gamma (d : ℝ) ^ 2 / Real.Gamma (2 * (d : ℝ)))) *
          ((2 : ℝ) ^ (-((d : ℝ) - 1)) / (2 : ℝ) ^ (-(2 * (d : ℝ) - 1))) *
          (Real.sqrt Real.pi / Real.sqrt Real.pi) := by
        field_simp [hGd_ne, hG2d_ne, hpi_ne]
    _ = (1 / ((2 * d).choose d : ℝ)) * (2 : ℝ) ^ d * 1 := by
        rw [hcomb, h2_ratio, div_self hpi_ne]
    _ = (2 : ℝ) ^ d / ((2 * d).choose d : ℝ) := by ring

/-- Exact Gamma formula `Γ(1 + d/2) Γ((d + 1)/2) / Γ(d + 1/2) = G_d d` (`eq:Gd-bd`). -/
theorem G_d_eq_gamma {d : ℕ} (hd : 3 ≤ d) :
    Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) /
      Real.Gamma ((d : ℝ) + 1 / 2) = G_d d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (0 : ℝ) < (d : ℝ) / 2 + 1 := by linarith
  have hb : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hab : (d : ℝ) / 2 + 1 + ((d : ℝ) - 1) / 2 = (d : ℝ) + 1 / 2 := by ring
  have hadd : Real.Gamma (((d : ℝ) + 1) / 2) =
      (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
    rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring]
    exact Real.Gamma_add_one hb.ne'
  have h1 : (1 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 := by ring
  calc
    Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) /
        Real.Gamma ((d : ℝ) + 1 / 2)
      = (((d : ℝ) - 1) / 2) *
          (Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (((d : ℝ) - 1) / 2) /
            Real.Gamma ((d : ℝ) / 2 + 1 + ((d : ℝ) - 1) / 2)) := by
        rw [h1, hadd, hab]; ring
    _ = (((d : ℝ) - 1) / 2) *
          ProbabilityTheory.beta ((d : ℝ) / 2 + 1) (((d : ℝ) - 1) / 2) := by
        rw [beta_eq_gamma_mul_gamma_div ha hb]
    _ = G_d d := beta_G_d hd

end ConstantsAndBeta

/-! ### 2. `LYDM` exact Rayleigh quotients and `trialAzimD` evaluation (`d ≥ 3`) -/

section QuotientsAndTrialEvaluation

/-- Relationship `R_d^v(A, B) = Q_d^v(A, B)^{2/d}` (`eq:WZ-slice`). -/
theorem R_d_v_eq_Q_d_v_rpow {d : ℕ} (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    R_d_v d A B = Q_d_v d A B ^ (2 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hnn : 0 ≤ R_d_v d A B := by
    rw [R_d_v_def, curlNormD_def, gaugeSeminormD_def]
    exact div_nonneg (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _)
  rw [Q_d_v_def, ← Real.rpow_mul hnn]
  have hexp : ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
  rw [hexp, Real.rpow_one]

/-- Exact gauge seminorm, curl norm, and Rayleigh quotients of `lydmPotD m` (`d = 2m + 1`). -/
theorem lydm_exact_quotients {m : ℕ} (hm : 1 ≤ m) :
    let d := 2 * m + 1
    MemCurlSpaceD d (lydmPotD m) ∧
      gaugeSeminormD d (lydmPotD m) =
        ((d : ℝ) / 2) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) ∧
      curlNormD d (lydmCurl m) =
        ((d : ℝ) / 2) * Real.sqrt (2 * ((d : ℝ) - 1)) *
          TauCeti.roundSphereVolume d ^ (2 / (d : ℝ)) ∧
      R_d_v d (lydmPotD m) (lydmCurl m) =
        Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) ∧
      Q_d_v d (lydmPotD m) (lydmCurl m) =
        (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4) *
          Real.sqrt (TauCeti.roundSphereVolume d) := by
  intro d
  have hd3 : 3 ≤ d := by dsimp [d]; omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have hA_mem : MemLp (lydmPotD m) (ENNReal.ofReal d) volume := memLp_lydmPotD m
  have hB_mem : MemLp (lydmCurl m) (ENNReal.ofReal ((d : ℝ) / 2)) volume := memLp_lydmCurl m
  have hB_ext : HasWeakExtDeriv (lydmPotD m) (lydmCurl m) := hasWeakExtDeriv_lydmPotD m
  have hmem_space : MemCurlSpaceD d (lydmPotD m) := by
    rw [memCurlSpaceD_def]
    exact ⟨hA_mem, lydmCurl m, hB_ext, hB_mem⟩
  have hS_pos : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hgauge_lp : gaugeSeminormD d (lydmPotD m) = lpNorm (d : ℝ) (lydmPotD m) := by
    rw [gaugeSeminormD_def]
    exact lem_gauge hd2 (by exact_mod_cast (by omega : 1 < d)) hA_mem (hasWeakDivZero_lydmPotD m)
  have hlpA : lpNorm (d : ℝ) (lydmPotD m) =
      ((d : ℝ) / 2) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) := by
    have hrpow := lpNorm_lydmPotD_rpow m
    change lpNorm (d : ℝ) (lydmPotD m) ^ (d : ℝ) =
        (d : ℝ) ^ d * 2 ^ (-(d : ℝ)) * TauCeti.roundSphereVolume d at hrpow
    have hpow := congrArg (fun t ↦ t ^ (1 / (d : ℝ))) hrpow
    rw [← Real.rpow_mul (lpNorm_nonneg _ _), mul_one_div_cancel hd_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hS_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (d : ℝ) d, ← Real.rpow_mul hd_pos.le,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one,
      ← Real.rpow_mul zero_le_two,
      show -(d : ℝ) * (1 / (d : ℝ)) = (-1 : ℝ) by field_simp [hd_pos.ne'],
      Real.rpow_neg_one, ← div_eq_mul_inv] at hpow
    exact hpow
  have hgauge : gaugeSeminormD d (lydmPotD m) =
      ((d : ℝ) / 2) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) :=
    hgauge_lp.trans hlpA
  have hcurl : curlNormD d (lydmCurl m) =
      ((d : ℝ) / 2) * Real.sqrt (2 * ((d : ℝ) - 1)) *
        TauCeti.roundSphereVolume d ^ (2 / (d : ℝ)) := by
    have hrpow := lpNorm_lydmCurl_rpow m
    change lpNorm ((d : ℝ) / 2) (lydmCurl m) ^ ((d : ℝ) / 2) =
        (2 * (d : ℝ) * Real.sqrt (2 * ((d : ℝ) - 1))) ^ ((d : ℝ) / 2) *
          2 ^ (-(d : ℝ)) * TauCeti.roundSphereVolume d at hrpow
    have hpow := congrArg (fun t ↦ t ^ (2 / (d : ℝ))) hrpow
    have hfac_pos : 0 < 2 * (d : ℝ) * Real.sqrt (2 * ((d : ℝ) - 1)) :=
      mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
    rw [← Real.rpow_mul (lpNorm_nonneg _ _),
      show ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 by field_simp [hd_pos.ne'], Real.rpow_one,
      Real.mul_rpow (by positivity) hS_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hfac_pos.le _) (by positivity),
      ← Real.rpow_mul hfac_pos.le,
      show ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 by field_simp [hd_pos.ne'], Real.rpow_one,
      ← Real.rpow_mul zero_le_two,
      show -(d : ℝ) * (2 / (d : ℝ)) = (-2 : ℝ) by field_simp [hd_pos.ne'],
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast] at hpow
    rw [curlNormD_def, hpow]; ring
  have hR : R_d_v d (lydmPotD m) (lydmCurl m) =
      Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) := by
    rw [R_d_v_def, hcurl, hgauge]
    have hs1 : TauCeti.roundSphereVolume d ^ (2 / (d : ℝ)) =
        TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) *
          TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) := by
      rw [← Real.rpow_add hS_pos]; congr 1; ring
    have hSp : TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hS_pos _).ne'
    rw [hs1]; field_simp [hd_pos.ne', hSp]
  have hQ : Q_d_v d (lydmPotD m) (lydmCurl m) =
      (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4) * Real.sqrt (TauCeti.roundSphereVolume d) := by
    rw [Q_d_v_def, hR, Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hS_pos.le _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hS_pos.le,
      show (1 / 2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) / 4 by ring,
      show (1 / (d : ℝ)) * ((d : ℝ) / 2) = 1 / 2 by field_simp [hd_pos.ne'],
      Real.sqrt_eq_rpow]
  exact ⟨hmem_space, hgauge, hcurl, hR, hQ⟩

private lemma norm_trialAzimD_rpow {d : ℕ} (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖trialAzimD d x‖ ^ (d : ℝ) =
      ((d : ℝ) / 2) ^ (d : ℝ) *
        ((1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
          (max (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
            (1 + ‖x‖ ^ 2) ^ 2) 0) ^ ((d : ℝ) / 2)) := by
  have hd2 : 2 ≤ d := by omega
  have hrho_nn : 0 ≤ x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by positivity
  have hs_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have ht_nn : 0 ≤ 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 := by
    positivity
  rw [max_eq_left ht_nn, norm_trialAzimD hd2, rhoSq_of_two_le hd2]
  have h2pow : (2 : ℝ) ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hspow : (1 + ‖x‖ ^ 2) ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  have hpow2 : (1 + ‖x‖ ^ 2) ^ ((2 : ℕ) * (d : ℝ)) =
      (1 + ‖x‖ ^ 2) ^ (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (d : ℝ) := by
    rw [← Real.rpow_add hs_pos]; congr 1; push_cast; ring
  have hpow2' : ((1 + ‖x‖ ^ 2) ^ 2) ^ ((d : ℝ) / 2) = (1 + ‖x‖ ^ 2) ^ (d : ℝ) := by
    rw [← Real.rpow_natCast (1 + ‖x‖ ^ 2) 2, ← Real.rpow_mul hs_pos.le]
    congr 1; push_cast; ring
  have hLHS : ((d : ℝ) * Real.sqrt (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
      (1 + ‖x‖ ^ 2) ^ 2) ^ (d : ℝ) =
      (d : ℝ) ^ (d : ℝ) * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ ((d : ℝ) / 2) /
        ((1 + ‖x‖ ^ 2) ^ (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (d : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (Nat.cast_nonneg d) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hrho_nn,
      ← Real.rpow_natCast (1 + ‖x‖ ^ 2) 2,
      ← Real.rpow_mul hs_pos.le, hpow2]
    congr 1; congr 1; congr 1; ring
  have hRHS : ((d : ℝ) / 2) ^ (d : ℝ) * ((1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
      (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
        (1 + ‖x‖ ^ 2) ^ 2) ^ ((d : ℝ) / 2)) =
      (d : ℝ) ^ (d : ℝ) * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ ((d : ℝ) / 2) /
        ((1 + ‖x‖ ^ 2) ^ (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (d : ℝ)) := by
    rw [Real.div_rpow (Nat.cast_nonneg d) zero_le_two,
      Real.rpow_neg hs_pos.le,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow zero_le_four hrho_nn,
      show (4 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ (d : ℝ) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul zero_le_two]
        congr 1; ring,
      hpow2']
    field_simp [h2pow, hspow]
  exact hLHS.trans hRHS.symm

private lemma continuous_trialAzimD {d : ℕ} : Continuous (trialAzimD d) := by
  have heq : trialAzimD d = fun x ↦ ((d : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • azimBasisVec d x :=
    funext (trialAzimD_def d)
  rw [heq]
  refine (continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
    fun x ↦ pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').smul ?_
  have haz : azimBasisVec d = fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
      if (i : ℕ) = 0 then (if h : 1 < d then -(x ⟨1, h⟩) else (0 : ℝ))
      else if (i : ℕ) = 1 then (if h : 0 < d then x ⟨0, h⟩ else (0 : ℝ))
      else (0 : ℝ) := funext fun x ↦ by ext i; simp [azimBasisVec_apply]
  rw [haz]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  dsimp only
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, ↓reduceIte]
    by_cases h1d : 1 < d
    · simp only [h1d, ↓reduceDIte]
      exact (EuclideanSpace.proj (⟨1, h1d⟩ : Fin d)).continuous.neg
    · simp only [h1d, ↓reduceDIte]
      exact continuous_const
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (i : ℕ) = 1
    · simp only [h1, ↓reduceIte]
      by_cases h0d : 0 < d
      · simp only [h0d, ↓reduceDIte]
        exact (EuclideanSpace.proj (⟨0, h0d⟩ : Fin d)).continuous
      · simp only [h0d, ↓reduceDIte]
        exact continuous_const
    · simp only [h1, ↓reduceIte]
      exact continuous_const

/-- Membership `trialAzimD d ∈ L^d(ℝ^d)` for all `d ≥ 3`. -/
theorem memLp_trialAzimD {d : ℕ} (hd : 3 ≤ d) :
    MemLp (trialAzimD d) (ENNReal.ofReal d) volume := by
  have hd_pos : (0 : ℝ) < d := by positivity
  let h : ℝ → ℝ := fun t ↦ (max t 0) ^ ((d : ℝ) / 2)
  have hm : Measurable h :=
    ((measurable_id.max measurable_const).pow_const _ : Measurable h)
  have hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C :=
    ⟨1, fun t ht ↦ by
      have hnn : 0 ≤ max t 0 := le_max_right t 0
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_one hnn (max_le ht.2 zero_le_one) (by positivity)⟩
  have hint_slice := (integrable_stereographic_slice_d hd hm hb).const_mul (((d : ℝ) / 2) ^ (d : ℝ))
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖trialAzimD d x‖ ^ (ENNReal.ofReal d).toReal) volume := by
    simp_rw [ENNReal.toReal_ofReal hd_pos.le, norm_trialAzimD_rpow hd]
    exact hint_slice
  exact (integrable_norm_rpow_iff continuous_trialAzimD.aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hd_pos).ne' ENNReal.ofReal_ne_top).mp hint

/-- Exact `L^d` norm identity `‖A_{T,d}‖_{L^d}^d = (d / 4)^d |S^d| G_d` (`eq:vector-trial-Ld-d`). -/
theorem lpNorm_trialAzimD_rpow {d : ℕ} (hd : 3 ≤ d) :
    lpNorm (d : ℝ) (trialAzimD d) ^ (d : ℝ) =
      ((d : ℝ) / 4) ^ (d : ℝ) * TauCeti.roundSphereVolume d * G_d d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let h : ℝ → ℝ := fun t ↦ (max t 0) ^ ((d : ℝ) / 2)
  have hm : Measurable h :=
    ((measurable_id.max measurable_const).pow_const _ : Measurable h)
  have hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C :=
    ⟨1, fun t ht ↦ by
      have hnn : 0 ≤ max t 0 := le_max_right t 0
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_one hnn (max_le ht.2 zero_le_one) (by positivity)⟩
  rw [lpNorm_rpow_eq_integral hd_pos continuous_trialAzimD.aestronglyMeasurable]
  simp_rw [norm_trialAzimD_rpow hd]
  rw [integral_const_mul, integral_stereographic_slice_d hd hm hb]
  have hint_t : ∫ t in Ioo (0 : ℝ) 1, h t * (1 - t) ^ (((d : ℝ) - 3) / 2) =
      ProbabilityTheory.beta ((d : ℝ) / 2 + 1) (((d : ℝ) - 1) / 2) := by
    have hcongr : EqOn (fun t : ℝ ↦ h t * (1 - t) ^ (((d : ℝ) - 3) / 2))
        (fun t : ℝ ↦ t ^ (((d : ℝ) / 2 + 1) - 1) * (1 - t) ^ ((((d : ℝ) - 1) / 2) - 1))
        (Ioo (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only [h]
      rw [max_eq_left ht.1.le]
      congr 2 <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)
  rw [hint_t]
  have h2pow : ((d : ℝ) / 2) ^ (d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) = ((d : ℝ) / 4) ^ (d : ℝ) := by
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) zero_le_two, div_div]
    norm_num
  calc
    ((d : ℝ) / 2) ^ (d : ℝ) *
        ((((d : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(d : ℝ)) * TauCeti.roundSphereVolume d *
          ProbabilityTheory.beta ((d : ℝ) / 2 + 1) (((d : ℝ) - 1) / 2))
      = (((d : ℝ) / 2) ^ (d : ℝ) * (2 : ℝ) ^ (-(d : ℝ))) * TauCeti.roundSphereVolume d *
          ((((d : ℝ) - 1) / 2) *
            ProbabilityTheory.beta ((d : ℝ) / 2 + 1) (((d : ℝ) - 1) / 2)) := by ring
    _ = _ := by rw [h2pow, beta_G_d hd]

/-- Exact gauge seminorm identity `|||A_{T,d}|||_d = ||A_{T,d}||_{L^d}` for `d ≥ 3`. -/
theorem gaugeSeminormD_trialAzimD {d : ℕ} (hd : 3 ≤ d) :
    gaugeSeminormD d (trialAzimD d) = lpNorm (d : ℝ) (trialAzimD d) := by
  rw [gaugeSeminormD_def]
  exact lem_gauge (by omega : 2 ≤ d) (by exact_mod_cast (by omega : 1 < d))
    (memLp_trialAzimD hd) (hasWeakDivZero_trialAzimD hd)

private lemma continuous_trialAzimExtDeriv_local {d : ℕ} (hd : 3 ≤ d) :
    Continuous (trialAzimExtDeriv d) := by
  have hd2 : 2 ≤ d := by omega
  have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have hpow : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) :=
    hcont_s.rpow_const fun x ↦ Or.inl (by positivity : 0 < 1 + ‖x‖ ^ 2).ne'
  have hrho : Continuous (rhoSq d) := by
    rw [show rhoSq d = fun x ↦ x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 from
      funext fun x ↦ rhoSq_of_two_le hd2 x]
    exact ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.pow 2).add
      ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous.pow 2)
  have heq : trialAzimExtDeriv d = fun x ↦ WithLp.toLp 2 fun p : AntisymPair d ↦
      let s := 1 + ‖x‖ ^ 2
      if (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 1 then
        2 * (d : ℝ) * s ^ (-3 : ℝ) * (s - 2 * rhoSq d x)
      else if (p.1.1 : ℕ) = 0 then
        -4 * (d : ℝ) * x ⟨1, by have := p.2; omega⟩ * x p.1.2 * s ^ (-3 : ℝ)
      else if (p.1.1 : ℕ) = 1 then
        4 * (d : ℝ) * x ⟨0, by have := p.2; omega⟩ * x p.1.2 * s ^ (-3 : ℝ)
      else 0 := by
    ext x p; simp
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : AntisymPair d ↦ ℝ)).comp (continuous_pi fun p ↦ ?_)
  split_ifs
  · exact (continuous_const.mul hpow).mul (hcont_s.sub (continuous_const.mul hrho))
  · exact ((continuous_const.mul (EuclideanSpace.proj ⟨1, by have := p.2; omega⟩).continuous).mul
      (EuclideanSpace.proj p.1.2).continuous).mul hpow
  · exact ((continuous_const.mul (EuclideanSpace.proj ⟨0, by have := p.2; omega⟩).continuous).mul
      (EuclideanSpace.proj p.1.2).continuous).mul hpow
  · exact continuous_const

private lemma norm_trialAzimExtDeriv_rpow {d : ℕ} (hd : 3 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖trialAzimExtDeriv d x‖ ^ ((d : ℝ) / 2) =
      (2 * (d : ℝ)) ^ ((d : ℝ) / 2) *
        ((1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
          (max (1 - 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
            (1 + ‖x‖ ^ 2) ^ 2) 0) ^ ((d : ℝ) / 4)) := by
  have hd2 : 2 ≤ d := by omega
  have hs_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hrho_le : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← rhoSq_of_two_le hd2]
    rw [rhoSq_of_two_le hd2, EuclideanSpace.norm_sq_eq]
    have hdisj : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    calc
      x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2
        = ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)), ‖x i‖ ^ 2 := by
          rw [Finset.sum_pair hdisj]; simp [Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, ‖x i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ ↦ sq_nonneg _
  have ht_le : 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hs_pos 2)]
    have hsq : 4 * ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (1 - ‖x‖ ^ 2)]
    linarith
  have h1mt_nn : 0 ≤ 1 - 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
      (1 + ‖x‖ ^ 2) ^ 2 := sub_nonneg.2 ht_le
  rw [max_eq_left h1mt_nn]
  have hnsq : ‖trialAzimExtDeriv d x‖ ^ 2 =
      (2 * (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        Real.sqrt (1 - 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
          (1 + ‖x‖ ^ 2) ^ 2)) ^ 2 := by
    rw [norm_sq_trialAzimExtDeriv hd2, rhoSq_of_two_le hd2]
    have hsne : (1 + ‖x‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
    have hs4 : ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) ^ 2 = (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) 2, ← Real.rpow_mul hs_pos.le]
      norm_num
    have hs6 : (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖x‖ ^ 2) ^ 2 = (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast (1 + ‖x‖ ^ 2) 2, ← Real.rpow_add hs_pos]; norm_num
    rw [mul_pow (2 * (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)), Real.sq_sqrt h1mt_nn,
      mul_pow (2 * (d : ℝ)), hs4]
    calc
      (2 * (d : ℝ)) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
          ((1 + ‖x‖ ^ 2) ^ 2 - 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2))
        = (2 * (d : ℝ)) ^ 2 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖x‖ ^ 2) ^ 2) *
            (1 - 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2) := by
          field_simp [hsne]
      _ = _ := by rw [hs6]
  have hnorm : ‖trialAzimExtDeriv d x‖ =
      2 * (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        Real.sqrt (1 - 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) /
          (1 + ‖x‖ ^ 2) ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hnsq
  rw [hnorm, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
    ← Real.rpow_mul hs_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1mt_nn, mul_assoc]
  congr 1
  exact congrArg₂ (· * ·) (by congr 1; ring) (by congr 1; ring)

/-- Membership `trialAzimExtDeriv d ∈ L^{d/2}(ℝ^d)` for all `d ≥ 3`. -/
theorem memLp_trialAzimExtDeriv {d : ℕ} (hd : 3 ≤ d) :
    MemLp (trialAzimExtDeriv d) (ENNReal.ofReal ((d : ℝ) / 2)) volume := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  let h : ℝ → ℝ := fun t ↦ (max (1 - t) 0) ^ ((d : ℝ) / 4)
  have hm : Measurable h :=
    (((measurable_const.sub measurable_id).max measurable_const).pow_const _ : Measurable h)
  have hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C :=
    ⟨1, fun t ht ↦ by
      have hnn : 0 ≤ max (1 - t) 0 := le_max_right _ 0
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_one hnn (max_le (by linarith [ht.1]) zero_le_one) (by positivity)⟩
  have hint_slice := (integrable_stereographic_slice_d hd hm hb).const_mul
    ((2 * (d : ℝ)) ^ ((d : ℝ) / 2))
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖trialAzimExtDeriv d x‖ ^ (ENNReal.ofReal ((d : ℝ) / 2)).toReal) volume := by
    simp_rw [ENNReal.toReal_ofReal hd_pos.le, norm_trialAzimExtDeriv_rpow hd]
    exact hint_slice
  exact (integrable_norm_rpow_iff (continuous_trialAzimExtDeriv_local hd).aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hd_pos).ne' ENNReal.ofReal_ne_top).mp hint

/-- Exact `L^{d/2}` norm identity
`‖∇ ∧ A_{T,d}‖_{L^{d/2}}^{d/2} = (d / 2)^{d/2} |S^d| b_d` (`eq:vector-trial-energy-d`). -/
theorem lpNorm_trialAzimExtDeriv_rpow {d : ℕ} (hd : 3 ≤ d) :
    lpNorm ((d : ℝ) / 2) (trialAzimExtDeriv d) ^ ((d : ℝ) / 2) =
      ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * TauCeti.roundSphereVolume d * b_d d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let h : ℝ → ℝ := fun t ↦ (max (1 - t) 0) ^ ((d : ℝ) / 4)
  have hm : Measurable h :=
    (((measurable_const.sub measurable_id).max measurable_const).pow_const _ : Measurable h)
  have hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C :=
    ⟨1, fun t ht ↦ by
      have hnn : 0 ≤ max (1 - t) 0 := le_max_right _ 0
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_one hnn (max_le (by linarith [ht.1]) zero_le_one) (by positivity)⟩
  rw [lpNorm_rpow_eq_integral hd_pos
    (continuous_trialAzimExtDeriv_local hd).aestronglyMeasurable]
  simp_rw [norm_trialAzimExtDeriv_rpow hd]
  rw [integral_const_mul, integral_stereographic_slice_d hd hm hb]
  have hint_t : ∫ t in Ioo (0 : ℝ) 1, h t * (1 - t) ^ (((d : ℝ) - 3) / 2) =
      ProbabilityTheory.beta 1 ((3 * (d : ℝ) - 2) / 4) := by
    have hcongr : EqOn (fun t : ℝ ↦ h t * (1 - t) ^ (((d : ℝ) - 3) / 2))
        (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ (((3 * (d : ℝ) - 2) / 4) - 1))
        (Ioo (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only [h]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      rw [max_eq_left h1mt.le, sub_self, Real.rpow_zero, one_mul, ← Real.rpow_add h1mt]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow one_pos (by linarith)
  rw [hint_t, ProbabilityTheory.beta_one_left (by linarith)]
  have h2pow : (2 * (d : ℝ)) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ)) =
      ((d : ℝ) / 2) ^ ((d : ℝ) / 2) := by
    have h4 : (2 : ℝ) ^ (-(d : ℝ)) = (4 : ℝ) ^ (-((d : ℝ) / 2)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [h4, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; ring
  have hb_eq : (((d : ℝ) - 1) / 2) * (1 / ((3 * (d : ℝ) - 2) / 4)) = b_d d := by
    rw [b_d_def]; field_simp [show 3 * (d : ℝ) - 2 ≠ 0 by linarith]; ring
  calc
    (2 * (d : ℝ)) ^ ((d : ℝ) / 2) *
        ((((d : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(d : ℝ)) * TauCeti.roundSphereVolume d *
          (1 / ((3 * (d : ℝ) - 2) / 4)))
      = ((2 * (d : ℝ)) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ))) * TauCeti.roundSphereVolume d *
          ((((d : ℝ) - 1) / 2) * (1 / ((3 * (d : ℝ) - 2) / 4))) := by ring
    _ = _ := by rw [h2pow, hb_eq]

/-- Non-vanishing of `trialAzimExtDeriv d` for `d ≥ 3`. -/
theorem trialAzimExtDeriv_not_ae_zero {d : ℕ} (hd : 3 ≤ d) :
    ¬ (trialAzimExtDeriv d =ᵐ[volume] 0) := by
  intro hzero
  have hint := lpNorm_trialAzimExtDeriv_rpow hd
  have hlp : lpNorm ((d : ℝ) / 2) (trialAzimExtDeriv d) = 0 := by
    rw [lpNorm_congr_ae hzero, lpNorm_zero]
  rw [hlp, Real.zero_rpow (by positivity)] at hint
  have hS : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hb : 0 < b_d d := b_d_pos (by omega)
  have hpos : 0 < ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * TauCeti.roundSphereVolume d * b_d d :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hS) hb
  linarith

/-- Exact Rayleigh quotients `Q_d^v(A_{T,d})` and `R_d^v(A_{T,d})` for `d ≥ 3`. -/
theorem trialAzimD_exact_quotients {d : ℕ} (hd : 3 ≤ d) :
    MemCurlSpaceD d (trialAzimD d) ∧
      Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * b_d d * G_d d ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (TauCeti.roundSphereVolume d) ∧
      R_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
        2 * b_d d ^ (2 / (d : ℝ)) * G_d d ^ (-(1 / (d : ℝ))) *
          TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) := by
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hA_mem := memLp_trialAzimD hd
  have hB_mem := memLp_trialAzimExtDeriv hd
  have hB_ext := hasWeakExtDeriv_trialAzimD hd2
  have hmem : MemCurlSpaceD d (trialAzimD d) := by
    rw [memCurlSpaceD_def]
    exact ⟨hA_mem, trialAzimExtDeriv d, hB_ext, hB_mem⟩
  have hS : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hG : 0 < G_d d := G_d_pos d
  have hb : 0 < b_d d := b_d_pos hd2
  have hg : gaugeSeminormD d (trialAzimD d) ^ ((d : ℝ) / 2) =
      ((d : ℝ) / 4) ^ ((d : ℝ) / 2) * Real.sqrt (TauCeti.roundSphereVolume d) *
        Real.sqrt (G_d d) := by
    rw [gaugeSeminormD_trialAzimD hd]
    have hr := lpNorm_trialAzimD_rpow hd
    have hp := congrArg (fun t ↦ t ^ (1 / 2 : ℝ)) hr
    rw [← Real.rpow_mul (lpNorm_nonneg _ _), show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring,
      Real.mul_rpow (by positivity) hG.le,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hS.le,
      ← Real.rpow_mul (by positivity),
      show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hp
    exact hp
  have hQ : Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * b_d d * G_d d ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (TauCeti.roundSphereVolume d) := by
    rw [Q_d_v_def, R_d_v_def, curlNormD_def,
      Real.div_rpow (lpNorm_nonneg _ _) (by
        rw [gaugeSeminormD_def]; exact gaugeSeminorm_nonneg _ _ _),
      lpNorm_trialAzimExtDeriv_rpow hd, hg]
    have h2 : ((d : ℝ) / 2) ^ ((d : ℝ) / 2) / ((d : ℝ) / 4) ^ ((d : ℝ) / 2) =
        (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hd_pos.ne']; norm_num
    have hS_sq : TauCeti.roundSphereVolume d / Real.sqrt (TauCeti.roundSphereVolume d) =
        Real.sqrt (TauCeti.roundSphereVolume d) := by
      rw [div_eq_iff (Real.sqrt_pos.2 hS).ne', Real.mul_self_sqrt hS.le]
    have hG_inv : (Real.sqrt (G_d d))⁻¹ = G_d d ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hG.le, Real.sqrt_eq_rpow]
    calc
      ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * TauCeti.roundSphereVolume d * b_d d /
          (((d : ℝ) / 4) ^ ((d : ℝ) / 2) * Real.sqrt (TauCeti.roundSphereVolume d) *
            Real.sqrt (G_d d))
        = (((d : ℝ) / 2) ^ ((d : ℝ) / 2) / ((d : ℝ) / 4) ^ ((d : ℝ) / 2)) *
            b_d d * (Real.sqrt (G_d d))⁻¹ *
            (TauCeti.roundSphereVolume d / Real.sqrt (TauCeti.roundSphereVolume d)) := by ring
      _ = _ := by rw [h2, hS_sq, hG_inv]
  have hR : R_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      2 * b_d d ^ (2 / (d : ℝ)) * G_d d ^ (-(1 / (d : ℝ))) *
        TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) := by
    rw [R_d_v_eq_Q_d_v_rpow (by omega : 1 ≤ d), hQ,
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hG.le _),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hb.le,
      ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hG.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le]
    have e1 : ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
    have e2 : -(1 / 2 : ℝ) * (2 / (d : ℝ)) = -(1 / (d : ℝ)) := by ring
    have e3 : (1 / 2 : ℝ) * (2 / (d : ℝ)) = 1 / (d : ℝ) := by ring
    rw [e1, Real.rpow_one, e2, e3]
  exact ⟨hmem, hQ, hR⟩

end QuotientsAndTrialEvaluation

/-! ### 3. Comparison `Θ_d < 1` and main disproof `thm:FL-vector-all-d` -/

section ComparisonAndDisproof

private lemma trialAzimD_ratio_eq_ThetaQ_d {d : ℕ} (hd : 3 ≤ d) :
    (2 : ℝ) ^ ((d : ℝ) / 2) * b_d d * G_d d ^ (-(1 / 2 : ℝ)) /
      (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4) = ThetaQ_d d := by
  have hd2 : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hG : 0 < G_d d := G_d_pos d
  have hb : 0 < b_d d := b_d_pos hd2
  have hsq : ((2 : ℝ) ^ ((d : ℝ) / 2) * b_d d * G_d d ^ (-(1 / 2 : ℝ)) /
      (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4)) ^ 2 = Z_d d := by
    have hpow2 : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_mul zero_le_two, show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by
          push_cast; ring,
        Real.rpow_natCast]
    have hpowG : (G_d d ^ (-(1 / 2 : ℝ))) ^ 2 = (G_d d)⁻¹ := by
      rw [← Real.rpow_natCast (G_d d ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hG.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hpow4 : ((2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4)) ^ 2 =
        (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4)) 2,
        ← Real.rpow_mul (by linarith), show ((d : ℝ) / 4) * (2 : ℕ) = (d : ℝ) / 2 by ring]
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hch_ne : ((2 * d).choose d : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (Nat.choose_pos (by omega))).ne'
    rw [div_pow, mul_pow, mul_pow, hpow2, hpowG, hpow4, b_d_def, G_d_def, Z_d_def]
    field_simp [h2d_ne, hch_ne]
    ring
  rw [ThetaQ_d_def, ← hsq]
  exact (Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    hb.le) (Real.rpow_nonneg hG.le _)) (Real.rpow_nonneg (by linarith) _))).symm

/-- Energy-level ratio identity
`Q_d^v(A_{T,d}) = Θ_d^{d/2} (2(d - 1))^{d/4} |S^d|^{1/2}` for all `d ≥ 3`. -/
theorem Q_d_v_trialAzimD_eq_Theta_d_pow_mul {d : ℕ} (hd : 3 ≤ d) :
    Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      Theta_d d ^ ((d : ℝ) / 2) *
        ((2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4) * Real.sqrt (TauCeti.roundSphereVolume d)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := (trialAzimD_exact_quotients hd).2.1
  have hden_ne : (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith) _).ne'
  rw [Theta_d_rpow_eq_ThetaQ_d (by omega), hT, ← trialAzimD_ratio_eq_ThetaQ_d hd]
  field_simp [hden_ne]

/-- Normalized `R_d^v` ratio identity (`eq:Theta-d`):
`R_d^v(A_{T,d}) / (√(2(d - 1)) |S^d|^{1/d}) = Θ_d = Z_d^{1/d}` for all `d ≥ 3`. -/
theorem R_d_v_trialAzimD_div_eq_Theta_d {d : ℕ} (hd : 3 ≤ d) :
    R_d_v d (trialAzimD d) (trialAzimExtDeriv d) /
      (Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ))) =
      Theta_d d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hS : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hdm1 : 0 < 2 * ((d : ℝ) - 1) := by linarith
  have hTh : 0 ≤ Theta_d d := (Theta_d_pos (by omega)).le
  have hpow := congrArg (fun t ↦ t ^ (2 / (d : ℝ))) (Q_d_v_trialAzimD_eq_Theta_d_pow_mul hd)
  rw [← R_d_v_eq_Q_d_v_rpow (by omega : 1 ≤ d),
    Real.mul_rpow (Real.rpow_nonneg hTh _) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hdm1.le _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul hTh, ← Real.rpow_mul hdm1.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hS.le] at hpow
  have e1 : ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
  have e2 : ((d : ℝ) / 4) * (2 / (d : ℝ)) = 1 / 2 := by field_simp [hd_pos.ne']; ring
  have e3 : (1 / 2 : ℝ) * (2 / (d : ℝ)) = 1 / (d : ℝ) := by ring
  rw [e1, Real.rpow_one, e2, ← Real.sqrt_eq_rpow, e3] at hpow
  have hden_ne : Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 hdm1) (Real.rpow_pos_of_pos hS _)).ne'
  rw [hpow, mul_div_cancel_right₀ _ hden_ne]

/-- Ratio identity `R_d^v(A_{T,d}) = Θ_d · R_d^v(A_{LYDM,d})` (`d = 2m + 1`, `m ≥ 1`). -/
theorem R_d_v_trialAzimD_eq_Theta_d_mul {m : ℕ} (hm : 1 ≤ m) :
    let d := 2 * m + 1
    R_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      Theta_d d * R_d_v d (lydmPotD m) (lydmCurl m) := by
  intro d
  have hd3 : 3 ≤ d := by dsimp [d]; omega
  have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hS : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hden_ne : Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ)) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos hS _)).ne'
  have hdiv := R_d_v_trialAzimD_div_eq_Theta_d hd3
  rw [div_eq_iff hden_ne] at hdiv
  rw [hdiv, (lydm_exact_quotients hm).2.2.2.1]

/-- Ratio identity `Q_d^v(A_{T,d}) = Θ_d^{d/2} · Q_d^v(A_{LYDM,d})` (`d = 2m + 1`, `m ≥ 1`). -/
theorem Q_d_v_trialAzimD_eq_Theta_d_mul {m : ℕ} (hm : 1 ≤ m) :
    let d := 2 * m + 1
    Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      Theta_d d ^ ((d : ℝ) / 2) * Q_d_v d (lydmPotD m) (lydmCurl m) := by
  intro d
  have hd3 : 3 ≤ d := by dsimp [d]; omega
  rw [Q_d_v_trialAzimD_eq_Theta_d_pow_mul hd3, (lydm_exact_quotients hm).2.2.2.2]

/-- Energy-level ratio identity `Q_d^v(A_{T,d}) = Θ_{Q,d} · Q_d^v(A_{LYDM,d})`
(`d = 2m + 1`, `m ≥ 1`). -/
theorem Q_d_v_trialAzimD_eq_ThetaQ_d_mul {m : ℕ} (hm : 1 ≤ m) :
    let d := 2 * m + 1
    Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      ThetaQ_d d * Q_d_v d (lydmPotD m) (lydmCurl m) := by
  intro d
  have hd3 : 3 ≤ d := by dsimp [d]; omega
  rw [Q_d_v_trialAzimD_eq_Theta_d_mul hm, Theta_d_rpow_eq_ThetaQ_d (by omega)]

private lemma H_d_step {d : ℕ} (hd : 4 ≤ d) :
    (4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d + 1 : ℕ))) *
        (8 / (((d + 1 : ℕ) : ℝ) - 1)) ^ (((d + 1 : ℕ) : ℝ) / 2) <
      (4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
        (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdp1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hH_pos : 0 < (4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
      (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) :=
    mul_pos (mul_pos (by norm_num) (one_div_pos.2 (Real.sqrt_pos.2 (mul_pos Real.pi_pos hd_pos))))
      (Real.rpow_pos_of_pos (by positivity) _)
  rw [← div_lt_one hH_pos]
  have hrhs_cast : (((d + 1 : ℕ) : ℝ) - 1) = (d : ℝ) := by push_cast; ring
  have hrhs_exp : (((d + 1 : ℕ) : ℝ) / 2) = (d : ℝ) / 2 + 1 / 2 := by push_cast; ring
  have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hrhs_cast, hrhs_exp, hcast]
  have hsqrt : Real.sqrt (Real.pi * (d : ℝ)) / Real.sqrt (Real.pi * ((d : ℝ) + 1)) =
      Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) := by
    rw [← Real.sqrt_div (mul_nonneg Real.pi_pos.le hd_pos.le)]
    congr 1; field_simp [Real.pi_pos.ne', hdp1.ne']
  have hpow_split : (8 / (d : ℝ)) ^ ((d : ℝ) / 2 + 1 / 2) /
      (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) =
      Real.sqrt (8 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow,
      mul_div_right_comm, mul_comm, ← Real.div_rpow (by positivity) (by positivity)]
    congr 2
    field_simp [hd_pos.ne']
  have hsqrt_mul : Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (8 / (d : ℝ)) =
      Real.sqrt (8 / ((d : ℝ) + 1)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hd_pos.ne', hdp1.ne']
  have hpi_ne : Real.sqrt (Real.pi * (d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos Real.pi_pos hd_pos)).ne'
  have hpi1_ne : Real.sqrt (Real.pi * ((d : ℝ) + 1)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos Real.pi_pos hdp1)).ne'
  have hpow_ne : (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hratio_eq :
      ((4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * ((d : ℝ) + 1))) *
          (8 / (d : ℝ)) ^ ((d : ℝ) / 2 + 1 / 2)) /
        ((4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
          (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2)) =
        Real.sqrt (8 / ((d : ℝ) + 1)) * (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
    calc
      ((4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * ((d : ℝ) + 1))) *
          (8 / (d : ℝ)) ^ ((d : ℝ) / 2 + 1 / 2)) /
        ((4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
          (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2))
        = (Real.sqrt (Real.pi * (d : ℝ)) / Real.sqrt (Real.pi * ((d : ℝ) + 1))) *
            ((8 / (d : ℝ)) ^ ((d : ℝ) / 2 + 1 / 2) /
              (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2)) := by
          field_simp [hpi_ne, hpi1_ne, hpow_ne]
      _ = (Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (8 / (d : ℝ))) *
            (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2) := by rw [hsqrt, hpow_split]; ring
      _ = _ := by rw [hsqrt_mul]
  rw [hratio_eq]
  have hbase : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).2 (by linarith)
    linarith
  have hexp1 : 1 - 1 / (d : ℝ) < Real.exp (-(1 / (d : ℝ))) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr (one_div_ne_zero hd_pos.ne'))
    linarith
  have hexp_pow : (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_lt_rpow hbase.le hexp1 (by positivity : (0 : ℝ) < (d : ℝ) / 2)
    rw [← Real.exp_mul, show -(1 / (d : ℝ)) * ((d : ℝ) / 2) = -(1 / 2 : ℝ) by
      field_simp [hd_pos.ne']] at h
    exact h
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) < Real.sqrt (1 / 2 : ℝ) := by
    have hsq : Real.exp (-(1 / 2 : ℝ)) ^ 2 < Real.sqrt (1 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), pow_two, ← Real.exp_add,
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.exp_neg,
        inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  have hlt1 : Real.sqrt (8 / ((d : ℝ) + 1)) * Real.sqrt (1 / 2 : ℝ) < 1 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_lt' one_pos, one_pow,
      div_mul_div_comm, mul_one, div_lt_one (by positivity)]
    linarith
  calc
    Real.sqrt (8 / ((d : ℝ) + 1)) * (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2)
      < Real.sqrt (8 / ((d : ℝ) + 1)) * Real.exp (-(1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_left hexp_pow (Real.sqrt_pos.2 (by positivity))
    _ < Real.sqrt (8 / ((d : ℝ) + 1)) * Real.sqrt (1 / 2 : ℝ) :=
        mul_lt_mul_of_pos_left hexp_half (Real.sqrt_pos.2 (by positivity))
    _ < 1 := hlt1

private lemma H_d_lt_one {d : ℕ} (hd : 4 ≤ d) :
    (4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
      (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) < 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h4 : (8 / (((4 : ℕ) : ℝ) - 1)) ^ (((4 : ℕ) : ℝ) / 2) = 64 / 9 := by norm_num
    have hpi : Real.sqrt (Real.pi * (4 : ℕ)) = 2 * Real.sqrt Real.pi := by
      rw [Nat.cast_ofNat, mul_comm, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    rw [h4, hpi]
    have hnum : (4 / 9 : ℝ) * (1 / (2 * Real.sqrt Real.pi)) * (64 / 9) =
        128 / (81 * Real.sqrt Real.pi) := by ring
    rw [hnum, div_lt_one (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (128 : ℝ) ^ 2 < (81 * Real.sqrt Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  | succ k hk ih =>
    exact (H_d_step hk).trans ih

/-- Strict inequality `Z_d d < 1` for every dimension `d ≥ 3` (`eq:Theta-d`). -/
theorem Z_d_lt_one {d : ℕ} (hd : 3 ≤ d) : Z_d d < 1 := by
  by_cases hd3 : d = 3
  · subst hd3
    rw [Z_d_def]
    have hch : (2 * 3).choose 3 = 20 := by decide
    have hp : (2 * (((3 : ℕ) : ℝ) - 1)) ^ (((3 : ℕ) : ℝ) / 2) = 8 := by
      norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul zero_le_two]
    rw [hch, hp]
    norm_num
  · have hd4 : 4 ≤ d := by omega
    have hd4R : (4 : ℝ) ≤ d := by exact_mod_cast hd4
    have hd_pos : (0 : ℝ) < d := by linarith
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hden_pos : 0 < 3 * (d : ℝ) - 2 := by linarith
    have hrat : ((d : ℝ) - 1) ^ 2 / (3 * (d : ℝ) - 2) ^ 2 < (1 / 9 : ℝ) := by
      have h1 : ((d : ℝ) - 1) / (3 * (d : ℝ) - 2) < 1 / 3 := by
        rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
      have h2 := sq_lt_sq' (by linarith [div_nonneg hdm1.le hden_pos.le]) h1
      rw [div_pow] at h2
      linarith
    have hch : ((2 * d).choose d : ℝ) < 4 ^ d / Real.sqrt (Real.pi * (d : ℝ)) :=
      Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul (by omega : 1 ≤ d)
    have h4pow : (4 : ℝ) ^ d / (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) =
        (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
      have h4d : (4 : ℝ) ^ d = (16 : ℝ) ^ ((d : ℝ) / 2) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast (4 : ℝ) 2,
          ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by ring,
          Real.rpow_natCast]
      rw [h4d, ← Real.div_rpow (by norm_num) (by positivity)]
      congr 1; field_simp [hdm1.ne']; ring
    have hpow_ne : (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hbound : Z_d d < (4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
        (8 / ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
      rw [Z_d_def]
      calc
        4 * ((2 * d).choose d : ℝ) * ((d : ℝ) - 1) ^ 2 /
            ((3 * (d : ℝ) - 2) ^ 2 * (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2))
          = 4 * ((2 * d).choose d : ℝ) * (((d : ℝ) - 1) ^ 2 / (3 * (d : ℝ) - 2) ^ 2) /
              (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
            field_simp [hden_pos.ne', hpow_ne]
        _ < 4 * ((2 * d).choose d : ℝ) * (1 / 9 : ℝ) /
              (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
            gcongr
            exact mul_pos (by norm_num) (Nat.cast_pos.2 (Nat.choose_pos (by omega)))
        _ < 4 * (4 ^ d / Real.sqrt (Real.pi * (d : ℝ))) * (1 / 9 : ℝ) /
              (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2) := by
            gcongr
        _ = (4 / 9 : ℝ) * (1 / Real.sqrt (Real.pi * (d : ℝ))) *
              (4 ^ d / (2 * ((d : ℝ) - 1)) ^ ((d : ℝ) / 2)) := by ring
        _ = _ := by rw [h4pow]
    exact hbound.trans (H_d_lt_one hd4)

/-- Strict energy-level ratio `Θ_{Q,d} = √(Z_d) < 1` for every dimension `d ≥ 3`. -/
theorem ThetaQ_d_lt_one {d : ℕ} (hd : 3 ≤ d) : ThetaQ_d d < 1 := by
  rw [ThetaQ_d_def, Real.sqrt_lt' one_pos, one_pow]
  exact Z_d_lt_one hd

/-- Strict sub-optimality ratio `Θ_d = Z_d^{1/d} < 1` for every dimension `d ≥ 3`
(`eq:Theta-d`). -/
theorem Theta_d_lt_one {d : ℕ} (hd : 3 ≤ d) : Theta_d d < 1 := by
  rw [Theta_d_def]
  have hd_pos : (0 : ℝ) < d := by positivity
  exact Real.rpow_lt_one (Z_d_pos (by omega)).le (Z_d_lt_one hd) (by positivity)

/-- **Theorem `thm:FL-vector-all-d`**: for every dimension `d ≥ 3` (both even and odd), the
azimuthal trial field `A_{T,d}` satisfies `R_d^v(A_{T,d}) / (√(2(d - 1)) |S^d|^{1/d}) = Θ_d < 1`
(`eq:Theta-d`) and gives the upper bound `S_d^v ≤ Q_d^v(A_{T,d}) = 2^{d/2} |S^d|^{1/2} b_d / √G_d`.
In every odd dimension `d = 2m + 1` (`m ≥ 1`), `A_{T,d}` achieves a strictly smaller vector
Sobolev quotient than the entire conformal/gauge orbit
`{c F^* A_{LYDM,d} + ∇φ : c ≠ 0, F ∈ Möb(ℝ^d), φ ∈ Ẇ^{1,d}}`, disproving Frank--Loss's
higher-dimensional vector optimizer conjecture. -/
theorem thm_FL_vector_all_d {d : ℕ} (hd : 3 ≤ d) :
    MemCurlSpaceD d (trialAzimD d) ∧
    R_d_v d (trialAzimD d) (trialAzimExtDeriv d) /
      (Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ))) =
      Theta_d d ∧
    Theta_d d < 1 ∧
    Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt (TauCeti.roundSphereVolume d) * b_d d /
        Real.sqrt (G_d d) ∧
    sharpCurlSD d ≤ Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) ∧
    sharpCurlSD d ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt (TauCeti.roundSphereVolume d) * b_d d /
        Real.sqrt (G_d d) ∧
    (∀ {m : ℕ}, 1 ≤ m → d = 2 * m + 1 →
      let d' := 2 * m + 1
      MemCurlSpaceD d' (lydmPotD m) ∧
      R_d_v d' (trialAzimD d') (trialAzimExtDeriv d') =
        Theta_d d' * R_d_v d' (lydmPotD m) (lydmCurl m) ∧
      Q_d_v d' (trialAzimD d') (trialAzimExtDeriv d') =
        Theta_d d' ^ ((d' : ℝ) / 2) * Q_d_v d' (lydmPotD m) (lydmCurl m) ∧
      Q_d_v d' (trialAzimD d') (trialAzimExtDeriv d') < Q_d_v d' (lydmPotD m) (lydmCurl m) ∧
      (∀ (c : ℝ), c ≠ 0 → ∀ (F : MobiusTransform d')
         (φ : EuclideanSpace ℝ (Fin d') → ℝ)
         (G : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')),
         HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) →
         MemLp G (ENNReal.ofReal d') volume →
         let A := c • F.pullbackOneForm (lydmPotD m) + G
         let B := c • F.pullbackTwoForm (lydmCurl m)
         HasWeakExtDeriv A B ∧
           MemLp A (ENNReal.ofReal d') volume ∧
           MemLp B (ENNReal.ofReal ((d' : ℝ) / 2)) volume ∧
           ¬ (B =ᵐ[volume] 0) ∧
           Q_d_v d' A B = Q_d_v d' (lydmPotD m) (lydmCurl m) ∧
           sharpCurlSD d' < Q_d_v d' A B)) := by
  have hd2 : 2 ≤ d := by omega
  rcases trialAzimD_exact_quotients hd with ⟨hmemT, hQT, _⟩
  have hRdiv :
      R_d_v d (trialAzimD d) (trialAzimExtDeriv d) /
        (Real.sqrt (2 * ((d : ℝ) - 1)) * TauCeti.roundSphereVolume d ^ (1 / (d : ℝ))) =
        Theta_d d :=
    R_d_v_trialAzimD_div_eq_Theta_d hd
  have hTheta_lt : Theta_d d < 1 := Theta_d_lt_one hd
  have hG : 0 < G_d d := G_d_pos d
  have hQform : Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt (TauCeti.roundSphereVolume d) * b_d d /
        Real.sqrt (G_d d) := by
    rw [hQT, Real.rpow_neg hG.le, ← Real.sqrt_eq_rpow]
    ring
  have hle : sharpCurlSD d ≤ Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) :=
    sharpCurlSD_le (hasWeakExtDeriv_trialAzimD hd2) (memLp_trialAzimD hd)
      (memLp_trialAzimExtDeriv hd) (trialAzimExtDeriv_not_ae_zero hd)
  refine ⟨hmemT, hRdiv, hTheta_lt, hQform, hle, hQform ▸ hle, ?_⟩
  intro m hm hm_eq
  let d' := 2 * m + 1
  have hd3' : 3 ≤ d' := by dsimp [d']; exact hm_eq ▸ hd
  have hS' : 0 < TauCeti.roundSphereVolume d' := TauCeti.roundSphereVolume_pos d'
  rcases lydm_exact_quotients hm with ⟨hmemL, _, _, _, hQL⟩
  have hRratio : R_d_v d' (trialAzimD d') (trialAzimExtDeriv d') =
      Theta_d d' * R_d_v d' (lydmPotD m) (lydmCurl m) :=
    R_d_v_trialAzimD_eq_Theta_d_mul hm
  have hQratio : Q_d_v d' (trialAzimD d') (trialAzimExtDeriv d') =
      Theta_d d' ^ ((d' : ℝ) / 2) * Q_d_v d' (lydmPotD m) (lydmCurl m) :=
    Q_d_v_trialAzimD_eq_Theta_d_mul hm
  have hThetaQ_lt : ThetaQ_d d' < 1 := ThetaQ_d_lt_one hd3'
  have hle' : sharpCurlSD d' ≤ Q_d_v d' (trialAzimD d') (trialAzimExtDeriv d') := by
    dsimp [d']; exact hm_eq ▸ hle
  have hQL_pos : 0 < Q_d_v d' (lydmPotD m) (lydmCurl m) := by
    rw [hQL]
    have hd1 : (0 : ℝ) < (d' : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d' := by exact_mod_cast hd3'
      linarith
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 hS')
  have hstrict : Q_d_v d' (trialAzimD d') (trialAzimExtDeriv d') <
      Q_d_v d' (lydmPotD m) (lydmCurl m) := by
    rw [Q_d_v_trialAzimD_eq_ThetaQ_d_mul hm]
    exact mul_lt_of_lt_one_left hQL_pos hThetaQ_lt
  refine ⟨hmemL, hRratio, hQratio, hstrict, ?_⟩
  intro c hc F φ G hφ hG A B
  rcases lem_vector_conformal_invariance hd3' F with ⟨_, _, hinv⟩
  rcases hinv (hasWeakExtDeriv_lydmPotD m) (memLp_lydmPotD m) (memLp_lydmCurl m) with
    ⟨hFB_ext, hFA_mem, hFB_mem, hFB_ne, hcurlF, hgaugeF, _, _⟩
  have hFB_ne' : ¬ (F.pullbackTwoForm (lydmCurl m) =ᵐ[volume] 0) :=
    hFB_ne.2 (lydmCurl_not_ae_zero hm)
  have hG0 : HasWeakExtDeriv G 0 :=
    (hasWeakExtDeriv_zero_iff_isDistributionalCurlFree G).2
      (MeasureTheory.HasWeakFDerivOn.isDistributionalCurlFree hφ)
  have hB_ext : HasWeakExtDeriv A B := by
    simpa only [A, B, add_zero] using (hFB_ext.const_smul c).add hG0
  have hA_mem : MemLp A (ENNReal.ofReal d') volume := (hFA_mem.const_smul c).add hG
  have hB_mem : MemLp B (ENNReal.ofReal ((d' : ℝ) / 2)) volume := hFB_mem.const_smul c
  have hB_ne : ¬ (B =ᵐ[volume] 0) := by
    intro h0
    apply hFB_ne'
    filter_upwards [h0] with x hx
    exact smul_eq_zero.1 hx |>.resolve_left hc
  have hgA : gaugeSeminormD d' A = |c| * gaugeSeminormD d' (lydmPotD m) := by
    rw [show A = c • F.pullbackOneForm (lydmPotD m) + G from rfl,
      gaugeSeminormD_add_gradient _ hφ hG, gaugeSeminormD_smul, hgaugeF]
  have hcB : curlNormD d' B = |c| * curlNormD d' (lydmCurl m) := by
    rw [show B = c • F.pullbackTwoForm (lydmCurl m) from rfl, curlNormD_def, lpNorm_smul,
      ← curlNormD_def, hcurlF]
  have hR_eq : R_d_v d' A B = R_d_v d' (lydmPotD m) (lydmCurl m) := by
    rw [R_d_v_def, R_d_v_def, hcB, hgA]
    have hcpos : |c| ≠ 0 := (abs_pos.2 hc).ne'
    field_simp [hcpos]
  have hQ_eq : Q_d_v d' A B = Q_d_v d' (lydmPotD m) (lydmCurl m) := by
    rw [Q_d_v_def, Q_d_v_def, hR_eq]
  exact ⟨hB_ext, hA_mem, hB_mem, hB_ne, hQ_eq, hQ_eq ▸ hle'.trans_lt hstrict⟩

/-- Odd-dimensional (`d = 2m + 1`, `m ≥ 1`) orbit disproof specialization of
`thm_FL_vector_all_d`. -/
theorem thm_FL_vector_odd {m : ℕ} (hm : 1 ≤ m) :
    let d := 2 * m + 1
    MemCurlSpaceD d (lydmPotD m) ∧
    R_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      Theta_d d * R_d_v d (lydmPotD m) (lydmCurl m) ∧
    Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) =
      Theta_d d ^ ((d : ℝ) / 2) * Q_d_v d (lydmPotD m) (lydmCurl m) ∧
    Q_d_v d (trialAzimD d) (trialAzimExtDeriv d) < Q_d_v d (lydmPotD m) (lydmCurl m) ∧
    (∀ (c : ℝ), c ≠ 0 → ∀ (F : MobiusTransform d)
       (φ : EuclideanSpace ℝ (Fin d) → ℝ)
       (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
       HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) →
       MemLp G (ENNReal.ofReal d) volume →
       let A := c • F.pullbackOneForm (lydmPotD m) + G
       let B := c • F.pullbackTwoForm (lydmCurl m)
       HasWeakExtDeriv A B ∧
         MemLp A (ENNReal.ofReal d) volume ∧
         MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume ∧
         ¬ (B =ᵐ[volume] 0) ∧
         Q_d_v d A B = Q_d_v d (lydmPotD m) (lydmCurl m) ∧
         sharpCurlSD d < Q_d_v d A B) :=
  (thm_FL_vector_all_d (by omega : 3 ≤ 2 * m + 1)).2.2.2.2.2.2 hm rfl

end ComparisonAndDisproof

end Papers.arxiv_2610_15787
