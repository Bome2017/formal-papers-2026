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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2606_31059.Equilibrium

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Verification: Dimensional Conformation Equations

This module documents and verifies the scaling discrepancy between the preliminary dimensional
conformation-tensor equations (`PR-manuscript.tex`, Eqs. (3a–c), lines 198–207) and both the
quiescent thermodynamic equilibrium state (`PR-manuscript.tex`, line 275) and the dimensionless
constitutive equations (`PR-manuscript.tex`, Eqs. (5a–c), lines 226–238).

In Eqs. (3a–c), the reaction source/sink coefficients omit the spring-constant scaling factors
`H_B / H_A = q` and `H_C / H_A = p q` (along with `(p - 1)!` vs `p!` and `(q - 1)!` vs `q!`),
which are properly restored in the dimensionless Eqs. (5a–c).

## Main declarations

- `rawDimConformationResidualA`, `rawDimConformationResidualB`, `rawDimConformationResidualC`:
  full `3 × 3` matrix residuals `(LHS - RHS)` of Eqs. (3a–c) as written in `PR-manuscript.tex`
  (lines 198–207) at quiescent flow.
- `raw_dim_eq3_not_stationary_at_equilibrium`: counterexample on the paper's benchmark
  parameters (`p = 2, q = 3, α = 2, β = 2`) proving that all three raw equations Eqs. (3a–c)
  are non-stationary (`≠ 0`) at quiescent equilibrium.
- `scaledDimConformationResidualA`, `scaledDimConformationResidualB`,
  `scaledDimConformationResidualC`: spring-scaled dimensional conformation equations matching
  Eqs. (5a–c).
- `scaled_dim_eq3_stationary_at_equilibrium`: proves that the repaired Eqs. (3a–c) vanish
  identically at quiescent equilibrium for all valid parameters.

## Source correspondence

- `PR-manuscript.tex` (Eqs. (3a–c), lines 198–207; Eqs. (5a–c),
  lines 226–238; equilibrium relations, lines 257–276)
-/

namespace Papers.arxiv_2606_31059

open Matrix

public section

/-- Residual `(LHS - RHS)` of Eq. (3a) as written in `PR-manuscript.tex` (lines 199–200) under
homogeneous quiescent conditions (`v' = 0`, `∂_{t'} = 0`, `∇' = 0`). -/
noncomputable def rawDimConformationResidualA (q : ℕ) (k T ζA HA c2' c4' nA' nB' : ℝ)
    (QA QB : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 * HA / ζA) • QA - (4 * nA' * k * T / ζA) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    ((c2' * nB' ^ (q - 1) / (Nat.factorial q : ℝ)) • QB - c4' • QA)

/-- Residual `(LHS - RHS)` of Eq. (3b) as written in `PR-manuscript.tex` (lines 201–203) under
homogeneous quiescent conditions. -/
noncomputable def rawDimConformationResidualB (p q : ℕ)
    (α k T ζB HB c1' c2' c3' c4' nB' nC' : ℝ)
    (QA QB QC : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 * HB / ζB) • QB - (4 * nB' * k * T / ζB) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    ((-c1') • QB - (c2' * nB' ^ (q - 1) / (Nat.factorial (q - 1) : ℝ)) • QB +
      (c3' * nC' ^ (p - 1) / (Nat.factorial p : ℝ)) • QC + (α * c4') • QA)

/-- Residual `(LHS - RHS)` of Eq. (3c) as written in `PR-manuscript.tex` (lines 204–206) under
homogeneous quiescent conditions. -/
noncomputable def rawDimConformationResidualC (p : ℕ)
    (β k T ζC HC c1' c3' c4' nC' : ℝ)
    (QA QB QC : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 * HC / ζC) • QC - (4 * nC' * k * T / ζC) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (((p : ℝ) * c1') • QB - (c3' * nC' ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) • QC +
      (β * c4') • QA)

/-- **Counterexample to quiescent stationarity of raw Eqs. (3a–c)** (`PR-manuscript.tex`,
lines 198–207): on the paper's benchmark parameters `p = 2, q = 3, α = 2, β = 2` with
`H_B = 3 H_A`, `H_C = 6 H_A`, `c_{1,eq}' = c_{4,eq}' = 1`, `c_{2,eq}' = 6`, `c_{3,eq}' = 2`,
`n_A'^0 = n_B'^0 = 1`, `n_C'^0 = 2^{1/2}`, and equilibrium conformation tensors
`{Q'Q'}_{α,eq} = (n_α'^0 k T / H_α) I`, all three raw equations (3a–c) have nonzero residuals
`(2/3) (k T / H_A) I`, `-(k T / H_A) I`, and `-2 (k T / H_A) I`. -/
theorem raw_dim_eq3_not_stationary_at_equilibrium
    {k T ζA ζB ζC HA nA0' : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hζA : 0 < ζA) (hζB : 0 < ζB) (hζC : 0 < ζC)
    (hHA : 0 < HA) (hnA0 : 0 < nA0') :
    let nB0' := nA0'
    let nC0' := (2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0'
    let HB := (3 : ℝ) * HA
    let HC := (6 : ℝ) * HA
    let c1' := (1 : ℝ)
    let c2' := (6 : ℝ) / nA0' ^ 2
    let c3' := (2 : ℝ) / nA0'
    let c4' := (1 : ℝ)
    let QA : Matrix (Fin 3) (Fin 3) ℝ := (nA0' * k * T / HA) • 1
    let QB : Matrix (Fin 3) (Fin 3) ℝ := (nB0' * k * T / HB) • 1
    let QC : Matrix (Fin 3) (Fin 3) ℝ := (nC0' * k * T / HC) • 1
    rawDimConformationResidualA 3 k T ζA HA c2' c4' nA0' nB0' QA QB ≠ 0 ∧
    rawDimConformationResidualB 2 3 2 k T ζB HB c1' c2' c3' c4' nB0' nC0' QA QB QC ≠ 0 ∧
    rawDimConformationResidualC 2 2 k T ζC HC c1' c3' c4' nC0' QA QB QC ≠ 0 := by
  have hζA_ne : ζA ≠ 0 := ne_of_gt hζA
  have hζB_ne : ζB ≠ 0 := ne_of_gt hζB
  have hζC_ne : ζC ≠ 0 := ne_of_gt hζC
  have hHA_ne : HA ≠ 0 := ne_of_gt hHA
  have hnA0_ne : nA0' ≠ 0 := ne_of_gt hnA0
  have hsq2 : ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hA00 :
      rawDimConformationResidualA 3 k T ζA HA ((6 : ℝ) / nA0' ^ 2) 1 nA0' nA0'
        ((nA0' * k * T / HA) • 1) ((nA0' * k * T / ((3 : ℝ) * HA)) • 1) 0 0 =
      (2 / 3 : ℝ) * (nA0' * k * T / HA) := by
    simp only [rawDimConformationResidualA, Nat.factorial, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
    field_simp
    ring
  have hB00 :
      rawDimConformationResidualB 2 3 2 k T ζB ((3 : ℝ) * HA) 1 ((6 : ℝ) / nA0' ^ 2)
        ((2 : ℝ) / nA0') 1 nA0' ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0')
        ((nA0' * k * T / HA) • 1) ((nA0' * k * T / ((3 : ℝ) * HA)) • 1)
        ((((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0') * k * T / ((6 : ℝ) * HA)) • 1) 0 0 =
      -(nA0' * k * T / HA) := by
    simp only [rawDimConformationResidualB, Nat.factorial, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
    have hmul : (2 : ℝ) ^ ((2 : ℝ)⁻¹) * ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0') = 2 * nA0' := by
      calc (2 : ℝ) ^ ((2 : ℝ)⁻¹) * ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0')
          = ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ 2 * nA0' := by ring
        _ = 2 * nA0' := by rw [hsq2]
    have hsq2' : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    field_simp
    rw [hsq2']
    norm_num
    ring
  have hC00 :
      rawDimConformationResidualC 2 2 k T ζC ((6 : ℝ) * HA) 1 ((2 : ℝ) / nA0') 1
        ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0')
        ((nA0' * k * T / HA) • 1) ((nA0' * k * T / ((3 : ℝ) * HA)) • 1)
        ((((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0') * k * T / ((6 : ℝ) * HA)) • 1) 0 0 =
      -2 * (nA0' * k * T / HA) := by
    simp only [rawDimConformationResidualC, Nat.factorial, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
    have hmul : (2 : ℝ) ^ ((2 : ℝ)⁻¹) * ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0') = 2 * nA0' := by
      calc (2 : ℝ) ^ ((2 : ℝ)⁻¹) * ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * nA0')
          = ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ 2 * nA0' := by ring
        _ = 2 * nA0' := by rw [hsq2]
    field_simp
    nlinarith [hmul]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun (congr_fun h 0) 0
    rw [Matrix.zero_apply, hA00] at h0
    have hpos : 0 < (2 / 3 : ℝ) * (nA0' * k * T / HA) := by positivity
    linarith
  · intro h
    have h0 := congr_fun (congr_fun h 0) 0
    rw [Matrix.zero_apply, hB00] at h0
    have hpos : 0 < nA0' * k * T / HA := by positivity
    linarith
  · intro h
    have h0 := congr_fun (congr_fun h 0) 0
    rw [Matrix.zero_apply, hC00] at h0
    have hpos : 0 < 2 * (nA0' * k * T / HA) := by positivity
    linarith

/-- Spring-scaled dimensional conformation residual for Eq. (3a) matching Eq. (5a)
(`1 / (q - 1)!` in place of `1 / q!`). -/
noncomputable def scaledDimConformationResidualA (q : ℕ) (k T ζA HA c2' c4' nA' nB' : ℝ)
    (QA QB : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 * HA / ζA) • QA - (4 * nA' * k * T / ζA) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    ((c2' * nB' ^ (q - 1) / (Nat.factorial (q - 1) : ℝ)) • QB - c4' • QA)

/-- Spring-scaled dimensional conformation residual for Eq. (3b) matching Eq. (5b). -/
noncomputable def scaledDimConformationResidualB (p q : ℕ)
    (α k T ζB HB c1' c2' c3' c4' nB' nC' : ℝ)
    (QA QB QC : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 * HB / ζB) • QB - (4 * nB' * k * T / ζB) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    ((-(q : ℝ) * c1') • QB -
      ((q : ℝ) * c2' * nB' ^ (q - 1) / (Nat.factorial (q - 1) : ℝ)) • QB +
      ((q : ℝ) * c3' * nC' ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) • QC + (α * c4') • QA)

/-- Spring-scaled dimensional conformation residual for Eq. (3c) matching Eq. (5c). -/
noncomputable def scaledDimConformationResidualC (p q : ℕ)
    (β k T ζC HC c1' c3' c4' nC' : ℝ)
    (QA QB QC : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4 * HC / ζC) • QC - (4 * nC' * k * T / ζC) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (((p : ℝ) * (q : ℝ) * c1') • QB -
      ((p : ℝ) * (q : ℝ) * c3' * nC' ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) • QC +
      (β * c4') • QA)

/-- **Repaired dimensional conformation equations at quiescent equilibrium**: restoring the
spring-ratio scaling matching Eqs. (5a–c) makes all three dimensional conformation residuals
vanish identically at quiescent thermodynamic equilibrium `{Q'Q'}_{α,eq} = (n_α'^0 k T / H_α) I`
for all `p, q ≥ 1` and balanced `p α + β = p q`. -/
theorem scaled_dim_eq3_stationary_at_equilibrium (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α β k T ζA ζB ζC HA c1' c2' c3' c4' nA0' nB0' nC0' : ℝ}
    (hk : k ≠ 0) (hT : T ≠ 0) (hζA : ζA ≠ 0) (hζB : ζB ≠ 0) (hζC : ζC ≠ 0) (hHA : HA ≠ 0)
    (heq1 : c2' * nB0' ^ q / (Nat.factorial q : ℝ) - c4' * nA0' = 0)
    (heq2 : -c1' * nB0' - c2' * nB0' ^ q / (Nat.factorial (q - 1) : ℝ) +
      c3' * nC0' ^ p / (Nat.factorial p : ℝ) + α * c4' * nA0' = 0)
    (heq3 : (p : ℝ) * c1' * nB0' - c3' * nC0' ^ p / (Nat.factorial (p - 1) : ℝ) +
      β * c4' * nA0' = 0) :
    let HB := (q : ℝ) * HA
    let HC := (p : ℝ) * (q : ℝ) * HA
    let QA : Matrix (Fin 3) (Fin 3) ℝ := (nA0' * k * T / HA) • 1
    let QB : Matrix (Fin 3) (Fin 3) ℝ := (nB0' * k * T / HB) • 1
    let QC : Matrix (Fin 3) (Fin 3) ℝ := (nC0' * k * T / HC) • 1
    scaledDimConformationResidualA q k T ζA HA c2' c4' nA0' nB0' QA QB = 0 ∧
    scaledDimConformationResidualB p q α k T ζB HB c1' c2' c3' c4' nB0' nC0' QA QB QC = 0 ∧
    scaledDimConformationResidualC p q β k T ζC HC c1' c3' c4' nC0' QA QB QC = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hq_fac : (Nat.factorial q : ℝ) = (q : ℝ) * (Nat.factorial (q - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hq0).symm
  have hp_fac : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp0).symm
  have hq1_ne : (Nat.factorial (q - 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (q - 1)
  have hp1_ne : (Nat.factorial (p - 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (p - 1)
  have hq_pred : nB0' ^ (q - 1) * nB0' = nB0' ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  have hp_pred : nC0' ^ (p - 1) * nC0' = nC0' ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [scaledDimConformationResidualA, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hid : (4 * HA / ζA) * (nA0' * k * T / HA) - 4 * nA0' * k * T / ζA = 0 := by
        field_simp; ring
      rw [hid, zero_sub, neg_eq_zero]
      calc c2' * nB0' ^ (q - 1) / (Nat.factorial (q - 1) : ℝ) * (nB0' * k * T / ((q : ℝ) * HA)) -
            c4' * (nA0' * k * T / HA)
          = (c2' * (nB0' ^ (q - 1) * nB0') / ((q : ℝ) * (Nat.factorial (q - 1) : ℝ)) -
              c4' * nA0') * (k * T / HA) := by ring
        _ = (c2' * nB0' ^ q / (Nat.factorial q : ℝ) - c4' * nA0') * (k * T / HA) := by
            rw [hq_pred, ← hq_fac]
        _ = 0 := by rw [heq1, zero_mul]
    · simp [hij]
  · ext i j
    simp only [scaledDimConformationResidualB, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hid : (4 * ((q : ℝ) * HA) / ζB) * (nB0' * k * T / ((q : ℝ) * HA)) -
          4 * nB0' * k * T / ζB = 0 := by field_simp; ring
      rw [hid, zero_sub, neg_eq_zero]
      calc -(q : ℝ) * c1' * (nB0' * k * T / ((q : ℝ) * HA)) -
            (q : ℝ) * c2' * nB0' ^ (q - 1) / (Nat.factorial (q - 1) : ℝ) *
              (nB0' * k * T / ((q : ℝ) * HA)) +
            (q : ℝ) * c3' * nC0' ^ (p - 1) / (Nat.factorial (p - 1) : ℝ) *
              (nC0' * k * T / ((p : ℝ) * (q : ℝ) * HA)) +
            α * c4' * (nA0' * k * T / HA)
          = (-c1' * nB0' - c2' * (nB0' ^ (q - 1) * nB0') / (Nat.factorial (q - 1) : ℝ) +
              c3' * (nC0' ^ (p - 1) * nC0') / ((p : ℝ) * (Nat.factorial (p - 1) : ℝ)) +
              α * c4' * nA0') * (k * T / HA) := by field_simp
        _ = (-c1' * nB0' - c2' * nB0' ^ q / (Nat.factorial (q - 1) : ℝ) +
              c3' * nC0' ^ p / (Nat.factorial p : ℝ) + α * c4' * nA0') * (k * T / HA) := by
            rw [hq_pred, hp_pred, ← hp_fac]
        _ = 0 := by rw [heq2, zero_mul]
    · simp [hij]
  · ext i j
    simp only [scaledDimConformationResidualC, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hid : (4 * ((p : ℝ) * (q : ℝ) * HA) / ζC) *
          (nC0' * k * T / ((p : ℝ) * (q : ℝ) * HA)) - 4 * nC0' * k * T / ζC = 0 := by
        field_simp; ring
      rw [hid, zero_sub, neg_eq_zero]
      calc (p : ℝ) * (q : ℝ) * c1' * (nB0' * k * T / ((q : ℝ) * HA)) -
            (p : ℝ) * (q : ℝ) * c3' * nC0' ^ (p - 1) / (Nat.factorial (p - 1) : ℝ) *
              (nC0' * k * T / ((p : ℝ) * (q : ℝ) * HA)) +
            β * c4' * (nA0' * k * T / HA)
          = ((p : ℝ) * c1' * nB0' -
              c3' * (nC0' ^ (p - 1) * nC0') / (Nat.factorial (p - 1) : ℝ) +
              β * c4' * nA0') * (k * T / HA) := by field_simp
        _ = ((p : ℝ) * c1' * nB0' - c3' * nC0' ^ p / (Nat.factorial (p - 1) : ℝ) +
              β * c4' * nA0') * (k * T / HA) := by rw [hp_pred]
        _ = 0 := by rw [heq3, zero_mul]
    · simp [hij]

end

end Papers.arxiv_2606_31059
