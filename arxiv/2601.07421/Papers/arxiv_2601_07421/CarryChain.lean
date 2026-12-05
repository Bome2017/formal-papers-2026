module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Resolution of Erdős
   Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421,
   https://arxiv.org/abs/2601.07421. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.RadixCarry
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Carry-Chain Markov Analysis and Tilted Large-Deviation Bounds

This module formalizes the carry-chain lemma from the appendix on effective bounds of
`main.tex` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `carryTransition`, `tiltedCarryMatrix`, `perronEigenvalue`, `perronVec`, `carryChainConst`:
  the two-state carry Markov transition matrix $P_p$, its $\lambda$-tilted matrix $T_p(\lambda)$,
  the Perron–Frobenius eigenvalue $\rho_p(\lambda)$, strictly positive right eigenvector
  $v_{p,\lambda}$, and eigenvector ratio constant $R_{p,\lambda}^2$, with Perron–Frobenius
  certification (`tiltedCarryMatrix_pos`, `perronEigenvalue_pos`, `perronVec_pos`,
  `tiltedCarryMatrix_mulVec_perronVec`, `perronEigenvalue_isMaxEigenvalue`, `carryChainConst_pos`,
  `carryChainConst_bddAbove`).
* `carrySeq`, `carrySum`, `uniformModMeasure`: the base-$p$ doubling carry sequence $(C_i)$,
  partial carry sum $S_L = \sum_{i=1}^L C_i$, bridge to `Nat.radixCarry`, and uniform probability
  measure on $\mathrm{Fin}(p^L)$.
* `rateI`: the binary KL rate function $I(\delta) = D((1-\delta)/2 \,\|\, 1/2)$ with closed form,
  positivity, strict monotonicity on $[0, 1)$, continuity on $[0, 1]$, and limit $\log 2$ at $1^-$.
* `mgf_carrySum_eq_matrix_pow`, `mgf_carrySum_le`, `prob_carrySum_le_of_neg`,
  `prob_carrySum_le_uniform`, `prob_carrySum_le_fixed_prime`: all four parts of the carry-chain
  large-deviation lemma.

## Source correspondence

* `main.tex`:
  * Part (1): `carryTransition`, `tiltedCarryMatrix`, `perronEigenvalue`, `perronVec`,
    `carryChainConst`, `mgf_carrySum_eq_matrix_pow`, `mgf_carrySum_le`,
    `carryChainConst_bddAbove`.
  * Part (2): `prob_carrySum_le_of_neg`.
  * Part (3): `rateI`, `rateI_eq`, `prob_carrySum_le_uniform`.
  * Part (4): `prob_carrySum_le_fixed_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07421

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

/-! ### Carry Markov Transition Matrix and Tilted Perron–Frobenius Eigenpair -/

private noncomputable def aParam (p : ℕ) : ℝ :=
  1 / 2 + 1 / (2 * (p : ℝ))

private noncomputable def bParam (p : ℕ) : ℝ :=
  1 / 2 - 1 / (2 * (p : ℝ))

private lemma aParam_add_bParam (p : ℕ) : aParam p + bParam p = 1 := by
  dsimp [aParam, bParam]
  ring

private lemma aParam_pos (p : ℕ) : 0 < aParam p := by
  dsimp [aParam]
  positivity

private lemma bParam_pos {p : ℕ} (hp : 2 ≤ p) : 0 < bParam p := by
  dsimp [bParam]
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hlt : 1 / (2 * (p : ℝ)) < 1 / 2 := by
    rw [one_div_lt_one_div (by linarith) (by norm_num)]
    linarith
  linarith

private lemma aParam_sq_sub_bParam_sq {p : ℕ} (hp : 1 ≤ p) :
    aParam p ^ 2 - bParam p ^ 2 = (p : ℝ)⁻¹ := by
  dsimp [aParam, bParam]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Transition matrix `P_p` on `{0, 1}` of the base-`p` doubling carry chain. -/
@[expose] noncomputable def carryTransition (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun u v : Fin 2 ↦
    if p = 2 then (1 / 2 : ℝ)
    else if u = v then 1 / 2 + 1 / (2 * (p : ℝ))
    else 1 / 2 - 1 / (2 * (p : ℝ))

/-- Definitional expansion of `carryTransition`. -/
theorem carryTransition_def (p : ℕ) :
    carryTransition p =
      Matrix.of fun u v : Fin 2 ↦
        if p = 2 then (1 / 2 : ℝ)
        else if u = v then 1 / 2 + 1 / (2 * (p : ℝ))
        else 1 / 2 - 1 / (2 * (p : ℝ)) :=
  rfl

/-- Entrywise evaluation of `carryTransition`. -/
@[simp, grind =]
theorem carryTransition_apply (p : ℕ) (u v : Fin 2) :
    carryTransition p u v =
      if p = 2 then (1 / 2 : ℝ)
      else if u = v then 1 / 2 + 1 / (2 * (p : ℝ))
      else 1 / 2 - 1 / (2 * (p : ℝ)) :=
  rfl

/-- Exponentially tilted carry matrix `T_p(λ) = (P_p(u, v) * exp (λ * v))`. -/
@[expose] noncomputable def tiltedCarryMatrix (p : ℕ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun u v : Fin 2 ↦ carryTransition p u v * Real.exp (lam * (v : ℕ))

/-- Definitional expansion of `tiltedCarryMatrix`. -/
theorem tiltedCarryMatrix_def (p : ℕ) (lam : ℝ) :
    tiltedCarryMatrix p lam =
      Matrix.of fun u v : Fin 2 ↦ carryTransition p u v * Real.exp (lam * (v : ℕ)) :=
  rfl

/-- Entrywise evaluation of `tiltedCarryMatrix`. -/
@[simp, grind =]
theorem tiltedCarryMatrix_apply (p : ℕ) (lam : ℝ) (u v : Fin 2) :
    tiltedCarryMatrix p lam u v = carryTransition p u v * Real.exp (lam * (v : ℕ)) :=
  rfl

/-- Explicit Perron–Frobenius eigenvalue `ρ_p(λ)` of the tilted matrix `T_p(λ)`. -/
@[expose] noncomputable def perronEigenvalue (p : ℕ) (lam : ℝ) : ℝ :=
  if p = 2 then (1 + Real.exp lam) / 2
  else
    let a : ℝ := 1 / 2 + 1 / (2 * (p : ℝ))
    let b : ℝ := 1 / 2 - 1 / (2 * (p : ℝ))
    (a * (1 + Real.exp lam) +
      Real.sqrt ((a * (1 - Real.exp lam)) ^ 2 + 4 * b ^ 2 * Real.exp lam)) / 2

/-- Definitional expansion of `perronEigenvalue`. -/
theorem perronEigenvalue_def (p : ℕ) (lam : ℝ) :
    perronEigenvalue p lam =
      if p = 2 then (1 + Real.exp lam) / 2
      else
        let a : ℝ := 1 / 2 + 1 / (2 * (p : ℝ))
        let b : ℝ := 1 / 2 - 1 / (2 * (p : ℝ))
        (a * (1 + Real.exp lam) +
          Real.sqrt ((a * (1 - Real.exp lam)) ^ 2 + 4 * b ^ 2 * Real.exp lam)) / 2 :=
  rfl

/-- Strictly positive right Perron–Frobenius eigenvector `v_{p, λ}` of `T_p(λ)`. -/
@[expose] noncomputable def perronVec (p : ℕ) (lam : ℝ) : Fin 2 → ℝ :=
  if p = 2 then fun _ ↦ 1
  else
    let a : ℝ := 1 / 2 + 1 / (2 * (p : ℝ))
    let b : ℝ := 1 / 2 - 1 / (2 * (p : ℝ))
    fun u ↦ if u = 0 then b * Real.exp lam else perronEigenvalue p lam - a

/-- Definitional expansion of `perronVec`. -/
theorem perronVec_def (p : ℕ) (lam : ℝ) :
    perronVec p lam =
      if p = 2 then fun _ ↦ 1
      else
        let a : ℝ := 1 / 2 + 1 / (2 * (p : ℝ))
        let b : ℝ := 1 / 2 - 1 / (2 * (p : ℝ))
        fun u ↦ if u = 0 then b * Real.exp lam else perronEigenvalue p lam - a :=
  rfl

/-- Squared eigenvector-ratio constant `R_{p, λ}^2` bounding the tilted MGF. -/
@[expose] noncomputable def carryChainConst (p : ℕ) (lam : ℝ) : ℝ :=
  let v := perronVec p lam
  (max (v 0) (v 1) / min (v 0) (v 1)) ^ 2

/-- Definitional expansion of `carryChainConst`. -/
theorem carryChainConst_def (p : ℕ) (lam : ℝ) :
    carryChainConst p lam =
      let v := perronVec p lam
      (max (v 0) (v 1) / min (v 0) (v 1)) ^ 2 :=
  rfl

/-- Every entry of `tiltedCarryMatrix p lam` is strictly positive for `2 ≤ p`. -/
theorem tiltedCarryMatrix_pos {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) (u v : Fin 2) :
    0 < tiltedCarryMatrix p lam u v := by
  rw [tiltedCarryMatrix_apply]
  refine mul_pos ?_ (Real.exp_pos _)
  rw [carryTransition_apply]
  split_ifs
  · positivity
  · exact aParam_pos p
  · exact bParam_pos hp

/-- The Perron–Frobenius eigenvalue `perronEigenvalue p lam` is strictly positive. -/
theorem perronEigenvalue_pos (p : ℕ) (lam : ℝ) : 0 < perronEigenvalue p lam := by
  rw [perronEigenvalue_def]
  split_ifs
  · positivity
  · have ha : 0 < aParam p := aParam_pos p
    have hE : 0 < Real.exp lam := Real.exp_pos lam
    have hsq : 0 ≤ Real.sqrt ((aParam p * (1 - Real.exp lam)) ^ 2 +
        4 * (bParam p) ^ 2 * Real.exp lam) := Real.sqrt_nonneg _
    change 0 < (aParam p * (1 + Real.exp lam) +
      Real.sqrt ((aParam p * (1 - Real.exp lam)) ^ 2 +
        4 * (bParam p) ^ 2 * Real.exp lam)) / 2
    nlinarith

/-- Every coordinate of `perronVec p lam` is strictly positive for `2 ≤ p`. -/
theorem perronVec_pos {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) (u : Fin 2) :
    0 < perronVec p lam u := by
  rw [perronVec_def]
  by_cases hp2 : p = 2
  · simp [hp2]
  · simp only [hp2, ↓reduceIte]
    fin_cases u <;> dsimp only
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h (by decide))]
      exact mul_pos (bParam_pos hp) (Real.exp_pos lam)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      have hb : 0 < bParam p := bParam_pos hp
      have hE : 0 < Real.exp lam := Real.exp_pos lam
      have hlt : (aParam p * (1 - Real.exp lam)) ^ 2 <
          (aParam p * (1 - Real.exp lam)) ^ 2 + 4 * (bParam p) ^ 2 * Real.exp lam := by
        have h4 : 0 < 4 * (bParam p) ^ 2 * Real.exp lam := by positivity
        linarith
      have hsqrt : aParam p * (1 - Real.exp lam) <
          Real.sqrt ((aParam p * (1 - Real.exp lam)) ^ 2 + 4 * (bParam p) ^ 2 * Real.exp lam) :=
        Real.lt_sqrt_of_sq_lt hlt
      change 0 < perronEigenvalue p lam - aParam p
      rw [perronEigenvalue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
      change 0 < (aParam p * (1 + Real.exp lam) +
        Real.sqrt ((aParam p * (1 - Real.exp lam)) ^ 2 + 4 * (bParam p) ^ 2 * Real.exp lam)) / 2 -
        aParam p
      linarith

private lemma perronEigenvalue_quad {p : ℕ} (hp2 : p ≠ 2) (lam : ℝ) :
    perronEigenvalue p lam ^ 2 - aParam p * (1 + Real.exp lam) * perronEigenvalue p lam +
      (aParam p ^ 2 - bParam p ^ 2) * Real.exp lam = 0 := by
  set E := Real.exp lam
  set a := aParam p
  set b := bParam p
  set D := (a * (1 - E)) ^ 2 + 4 * b ^ 2 * E
  have hD : 0 ≤ D := by positivity
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have hρ : perronEigenvalue p lam = (a * (1 + E) + Real.sqrt D) / 2 := by
    rw [perronEigenvalue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
    rfl
  rw [hρ]
  linear_combination (1 / 4 : ℝ) * hsq

/-- `perronVec p lam` is a right eigenvector of `tiltedCarryMatrix p lam` with eigenvalue
`perronEigenvalue p lam`. -/
theorem tiltedCarryMatrix_mulVec_perronVec (p : ℕ) (lam : ℝ) :
    tiltedCarryMatrix p lam *ᵥ perronVec p lam = perronEigenvalue p lam • perronVec p lam := by
  ext u
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hp2 : p = 2
  · subst hp2
    fin_cases u <;>
      simp [tiltedCarryMatrix_apply, carryTransition_apply, perronVec_def, perronEigenvalue_def] <;>
      ring
  · have hq := perronEigenvalue_quad hp2 lam
    fin_cases u
    · simp [tiltedCarryMatrix_apply, carryTransition_apply, perronVec_def, hp2]
      ring
    · simp only [tiltedCarryMatrix_apply, carryTransition_apply, perronVec_def, hp2,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, Real.exp_zero,
        mul_one, Fin.one_eq_zero_iff, ↓reduceIte]
      change bParam p * (bParam p * Real.exp lam) +
          aParam p * Real.exp lam * (perronEigenvalue p lam - aParam p) =
        perronEigenvalue p lam * (perronEigenvalue p lam - aParam p)
      linear_combination -hq

/-- Every real eigenvalue `μ` of `tiltedCarryMatrix p lam` satisfies
`|μ| ≤ perronEigenvalue p lam` for `2 ≤ p`. -/
theorem perronEigenvalue_isMaxEigenvalue {p : ℕ} (hp : 2 ≤ p) (lam μ : ℝ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (tiltedCarryMatrix p lam)) μ) :
    |μ| ≤ perronEigenvalue p lam := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_mul : tiltedCarryMatrix p lam *ᵥ v = μ • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  have hr0 := congrFun hv_mul 0
  have hr1 := congrFun hv_mul 1
  by_cases hp2 : p = 2
  · subst hp2
    have hr0' : (1 / 2 : ℝ) * v 0 + (1 / 2 : ℝ) * Real.exp lam * v 1 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        tiltedCarryMatrix_apply, carryTransition_apply] using hr0
    have hr1' : (1 / 2 : ℝ) * v 0 + (1 / 2 : ℝ) * Real.exp lam * v 1 = μ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        tiltedCarryMatrix_apply, carryTransition_apply] using hr1
    rw [perronEigenvalue_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    by_cases hμ0 : μ = 0
    · rw [hμ0, abs_zero]
      positivity
    · have hv01 : v 0 = v 1 := mul_left_cancel₀ hμ0 (hr0'.symm.trans hr1')
      have hv0 : v 0 ≠ 0 := by rcases hv_or with h | h <;> [exact h; exact hv01 ▸ h]
      have hμ_eq : μ = (1 + Real.exp lam) / 2 := by
        apply mul_right_cancel₀ hv0
        calc μ * v 0 = 1 / 2 * v 0 + 1 / 2 * Real.exp lam * v 1 := hr0'.symm
          _ = 1 / 2 * v 0 + 1 / 2 * Real.exp lam * v 0 := by rw [← hv01]
          _ = (1 + Real.exp lam) / 2 * v 0 := by ring
      rw [hμ_eq, abs_of_pos (by positivity)]
  · set E := Real.exp lam
    set a := aParam p
    set b := bParam p
    have ha : 0 < a := aParam_pos p
    have hb : 0 < b := bParam_pos hp
    have hE : 0 < E := Real.exp_pos lam
    have hab : 0 < a ^ 2 - b ^ 2 := by
      rw [aParam_sq_sub_bParam_sq (by omega)]
      positivity
    have hr0' : a * v 0 + b * E * v 1 = μ * v 0 := by
      have h0 : a * v 0 + b * E * v 1 = (tiltedCarryMatrix p lam *ᵥ v) 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, tiltedCarryMatrix_apply,
          carryTransition_apply, hp2, ↓reduceIte, Fin.val_zero, Fin.val_one, Nat.cast_zero,
          Nat.cast_one, mul_zero, Real.exp_zero, mul_one, Fin.zero_eq_one_iff]
        dsimp [a, b, aParam, bParam, E]
      exact h0.trans hr0
    have hr1' : b * v 0 + a * E * v 1 = μ * v 1 := by
      have h1 : b * v 0 + a * E * v 1 = (tiltedCarryMatrix p lam *ᵥ v) 1 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, tiltedCarryMatrix_apply,
          carryTransition_apply, hp2, ↓reduceIte, Fin.val_zero, Fin.val_one, Nat.cast_zero,
          Nat.cast_one, mul_zero, Real.exp_zero, mul_one, Fin.one_eq_zero_iff]
        dsimp [a, b, aParam, bParam, E]
      exact h1.trans hr1
    have hv0 : v 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add, mul_zero] at hr0'
      rcases mul_eq_zero.mp hr0' with hbe | hv1
      · linarith [mul_pos hb hE]
      · exact hv_or.elim (absurd h0) (fun h ↦ h hv1)
    have hv1 : v 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero, add_zero, mul_zero] at hr1'
      rcases mul_eq_zero.mp hr1' with hb0 | h0'
      · linarith
      · exact hv0 h0'
    have hmul : (μ - a) * (μ - a * E) * (v 0 * v 1) = b ^ 2 * E * (v 0 * v 1) := by
      have h0' : (μ - a) * v 0 = b * E * v 1 := by linarith [hr0']
      have h1' : (μ - a * E) * v 1 = b * v 0 := by linarith [hr1']
      calc (μ - a) * (μ - a * E) * (v 0 * v 1)
          = ((μ - a) * v 0) * ((μ - a * E) * v 1) := by ring
        _ = (b * E * v 1) * (b * v 0) := by rw [h0', h1']
        _ = b ^ 2 * E * (v 0 * v 1) := by ring
    have hquad : μ ^ 2 - a * (1 + E) * μ + (a ^ 2 - b ^ 2) * E = 0 := by
      have h' := mul_right_cancel₀ (mul_ne_zero hv0 hv1) hmul
      linarith [show (μ - a) * (μ - a * E) - b ^ 2 * E =
        μ ^ 2 - a * (1 + E) * μ + (a ^ 2 - b ^ 2) * E by ring]
    have hμ_pos : 0 < μ := by
      by_contra hle
      push Not at hle
      have hpos1 : 0 ≤ -(a * (1 + E) * μ) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (by positivity)) hle)
      have hpos2 : 0 < (a ^ 2 - b ^ 2) * E := mul_pos hab hE
      nlinarith [sq_nonneg μ]
    have hsq : (2 * μ - a * (1 + E)) ^ 2 ≤ (a * (1 - E)) ^ 2 + 4 * b ^ 2 * E := by
      linarith [show (2 * μ - a * (1 + E)) ^ 2 =
        4 * (μ ^ 2 - a * (1 + E) * μ + (a ^ 2 - b ^ 2) * E) +
          ((a * (1 - E)) ^ 2 + 4 * b ^ 2 * E) by ring, hquad]
    have hle_sqrt := Real.le_sqrt_of_sq_le hsq
    rw [abs_of_pos hμ_pos, perronEigenvalue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
    change μ ≤ (a * (1 + E) + Real.sqrt ((a * (1 - E)) ^ 2 + 4 * b ^ 2 * E)) / 2
    linarith

/-- `perronEigenvalue p lam` is indeed an eigenvalue of `tiltedCarryMatrix p lam` for `2 ≤ p`. -/
theorem perronEigenvalue_hasEigenvalue {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (tiltedCarryMatrix p lam))
      (perronEigenvalue p lam) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := perronVec p lam) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact tiltedCarryMatrix_mulVec_perronVec p lam
  · intro h0
    have hpos := perronVec_pos hp lam 0
    rw [h0] at hpos
    exact lt_irrefl 0 hpos

/-- The constant `carryChainConst p lam` satisfies `1 ≤ carryChainConst p lam` for `2 ≤ p`. -/
theorem carryChainConst_ge_one {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) :
    1 ≤ carryChainConst p lam := by
  rw [carryChainConst_def]
  have hmin : 0 < min (perronVec p lam 0) (perronVec p lam 1) :=
    lt_min (perronVec_pos hp lam 0) (perronVec_pos hp lam 1)
  have hle : 1 ≤ max (perronVec p lam 0) (perronVec p lam 1) /
      min (perronVec p lam 0) (perronVec p lam 1) :=
    (one_le_div hmin).mpr (min_le_max)
  nlinarith

/-- The constant `carryChainConst p lam` is strictly positive for `2 ≤ p`. -/
theorem carryChainConst_pos {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) :
    0 < carryChainConst p lam :=
  lt_of_lt_of_le zero_lt_one (carryChainConst_ge_one hp lam)

private lemma tendsto_aParam : Tendsto aParam atTop (𝓝 (1 / 2 : ℝ)) := by
  unfold aParam
  have h0 : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (p : ℝ))) atTop (𝓝 (1 / 2 + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  simpa only [add_zero] using h0

private lemma tendsto_bParam : Tendsto bParam atTop (𝓝 (1 / 2 : ℝ)) := by
  unfold bParam
  have h0 : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (p : ℝ))) atTop (𝓝 (1 / 2 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  simpa only [sub_zero] using h0

/-- As `p → ∞`, the Perron–Frobenius eigenvalue `perronEigenvalue p lam` converges to the
independent-digit limit `(1 + Real.exp lam) / 2`. -/
theorem tendsto_perronEigenvalue_atTop (lam : ℝ) :
    Tendsto (fun p : ℕ ↦ perronEigenvalue p lam) atTop (𝓝 ((1 + Real.exp lam) / 2)) := by
  set E := Real.exp lam
  have hE : 0 < E := Real.exp_pos lam
  have hD : Tendsto (fun p : ℕ ↦ (aParam p * (1 - E)) ^ 2 + 4 * bParam p ^ 2 * E) atTop
      (𝓝 (((1 / 2 : ℝ) * (1 - E)) ^ 2 + 4 * (1 / 2 : ℝ) ^ 2 * E)) :=
    ((tendsto_aParam.mul_const _).pow 2).add
      (((tendsto_bParam.pow 2).const_mul 4).mul_const _)
  have hD_eq : ((1 / 2 : ℝ) * (1 - E)) ^ 2 + 4 * (1 / 2 : ℝ) ^ 2 * E = ((1 + E) / 2) ^ 2 := by
    ring
  have hsqrt : Tendsto (fun p : ℕ ↦
      Real.sqrt ((aParam p * (1 - E)) ^ 2 + 4 * bParam p ^ 2 * E)) atTop
      (𝓝 ((1 + E) / 2)) := by
    have h := (Real.continuous_sqrt.tendsto _).comp (hD_eq ▸ hD)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hlim : Tendsto (fun p : ℕ ↦ (aParam p * (1 + E) +
      Real.sqrt ((aParam p * (1 - E)) ^ 2 + 4 * bParam p ^ 2 * E)) / 2) atTop
      (𝓝 ((1 / 2 * (1 + E) + (1 + E) / 2) / 2)) :=
    ((tendsto_aParam.mul_const _).add hsqrt).div_const 2
  have hlim_eq : ((1 / 2 : ℝ) * (1 + E) + (1 + E) / 2) / 2 = (1 + E) / 2 := by ring
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with p hp
  rw [perronEigenvalue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rfl

/-- As `p → ∞`, the eigenvector ratio constant `carryChainConst p lam` converges to `1`. -/
theorem tendsto_carryChainConst_atTop (lam : ℝ) :
    Tendsto (fun p : ℕ ↦ carryChainConst p lam) atTop (𝓝 1) := by
  set E := Real.exp lam
  have hE : 0 < E := Real.exp_pos lam
  have hv0 : Tendsto (fun p : ℕ ↦ perronVec p lam 0) atTop (𝓝 ((1 / 2 : ℝ) * E)) := by
    have h := tendsto_bParam.mul_const E
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with p hp
    rw [perronVec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rfl
  have hv1 : Tendsto (fun p : ℕ ↦ perronVec p lam 1) atTop (𝓝 ((1 / 2 : ℝ) * E)) := by
    have h : Tendsto (fun p : ℕ ↦ perronEigenvalue p lam - aParam p) atTop
        (𝓝 ((1 + E) / 2 - 1 / 2)) :=
      (tendsto_perronEigenvalue_atTop lam).sub tendsto_aParam
    rw [show (1 + E) / 2 - 1 / 2 = (1 / 2 : ℝ) * E by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with p hp
    rw [perronVec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rfl
  have hmax : Tendsto (fun p : ℕ ↦ max (perronVec p lam 0) (perronVec p lam 1)) atTop
      (𝓝 ((1 / 2 : ℝ) * E)) := by
    simpa [max_self] using hv0.max hv1
  have hmin : Tendsto (fun p : ℕ ↦ min (perronVec p lam 0) (perronVec p lam 1)) atTop
      (𝓝 ((1 / 2 : ℝ) * E)) := by
    simpa [min_self] using hv0.min hv1
  have hdiv : Tendsto (fun p : ℕ ↦ max (perronVec p lam 0) (perronVec p lam 1) /
      min (perronVec p lam 0) (perronVec p lam 1)) atTop
      (𝓝 (((1 / 2 : ℝ) * E) / ((1 / 2 : ℝ) * E))) :=
    hmax.div hmin (by positivity)
  rw [div_self (by positivity)] at hdiv
  simpa [carryChainConst_def] using hdiv.pow 2

/-- For every fixed `lam : ℝ`, `carryChainConst p lam` is uniformly bounded for sufficiently
large primes `p`. -/
theorem carryChainConst_bddAbove (lam : ℝ) :
    ∃ p₁ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → p₁ ≤ p → carryChainConst p lam ≤ C := by
  have hev : ∀ᶠ p : ℕ in atTop, carryChainConst p lam < 2 :=
    (tendsto_carryChainConst_atTop lam).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.mp hev
  exact ⟨p₁, 2, by norm_num, fun p _ hp ↦ (hp₁ p hp).le⟩

/-! ### Carry Sequence, Radix Carry Bridge, and Uniform Residue Measure -/

/-- Recursive base-`p` doubling carry sequence `(C_i)_{i ≥ 0}` with `C_0 = 0` and
`C_{i+1} = 1` iff `2 * ((m / p ^ i) % p) + C_i ≥ p`. -/
@[expose] def carrySeq (p m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if p ≤ 2 * (m / p ^ i % p) + carrySeq p m i then 1 else 0

/-- At step `0`, the carry sequence vanishes. -/
@[simp, grind =]
theorem carrySeq_zero (p m : ℕ) : carrySeq p m 0 = 0 :=
  rfl

/-- Recursive step of `carrySeq`. -/
theorem carrySeq_succ (p m i : ℕ) :
    carrySeq p m (i + 1) = if p ≤ 2 * (m / p ^ i % p) + carrySeq p m i then 1 else 0 :=
  rfl

/-- Number of carries in the first `L` base-`p` digits of doubling `m`. -/
@[expose] def carrySum (p L m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 L, carrySeq p m i

/-- Definitional expansion of `carrySum`. -/
theorem carrySum_def (p L m : ℕ) :
    carrySum p L m = ∑ i ∈ Finset.Icc 1 L, carrySeq p m i :=
  rfl

private lemma carrySeq_eq_ite_mod {p : ℕ} (hp : 2 ≤ p) (m i : ℕ) :
    carrySeq p m i = if p ^ i ≤ m % p ^ i + m % p ^ i then 1 else 0 := by
  induction i with
  | zero => simp [carrySeq_zero, Nat.mod_one]
  | succ i ih =>
    rw [carrySeq_succ, ih]
    have hp0 : 0 < p := by omega
    have hpi : 0 < p ^ i := pow_pos hp0 i
    set r := m % p ^ i
    set d := m / p ^ i % p
    have hr : r < p ^ i := Nat.mod_lt m hpi
    have hd : d < p := Nat.mod_lt _ hp0
    have hmod : m % p ^ (i + 1) = r + p ^ i * d := by
      conv_lhs => rw [← Nat.mod_add_div (m % p ^ (i + 1)) (p ^ i)]
      rw [Nat.mod_mod_of_dvd m (pow_dvd_pow p (Nat.le_succ i)),
        pow_succ, Nat.mod_mul_right_div_self]
    have hpow : p ^ (i + 1) = p * p ^ i := pow_succ' p i
    rw [hmod, hpow]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    by_cases hci : p ^ i ≤ r + r
    · simp only [hci, ↓reduceIte]
      by_cases hstep : p ≤ 2 * d + 1
      · simp only [hstep, ↓reduceIte]
        split_ifs <;> first | rfl | exfalso; nlinarith
      · simp only [hstep, ↓reduceIte]
        split_ifs <;> first | rfl | exfalso; nlinarith
    · simp only [hci, ↓reduceIte, add_zero]
      by_cases hstep : p ≤ 2 * d
      · simp only [hstep, ↓reduceIte]
        split_ifs <;> first | rfl | exfalso; nlinarith
      · simp only [hstep, ↓reduceIte]
        split_ifs <;> first | rfl | exfalso; nlinarith

/-- For `2 ≤ p`, `carrySeq p m (i + 1)` detects overflow of `m % p ^ (i + 1) + m % p ^ (i + 1)`
modulo `p ^ (i + 1)`. -/
theorem carrySeq_succ_eq_ite_mod {p : ℕ} (hp : 2 ≤ p) (m i : ℕ) :
    carrySeq p m (i + 1) = if p ^ (i + 1) ≤ m % p ^ (i + 1) + m % p ^ (i + 1) then 1 else 0 :=
  carrySeq_eq_ite_mod hp m (i + 1)

/-- For `2 ≤ p`, the truncated carry sum `carrySum p L m` is at most `Nat.radixCarry p m m`. -/
theorem carrySum_le_radixCarry {p : ℕ} (hp : 2 ≤ p) (L m : ℕ) :
    carrySum p L m ≤ Nat.radixCarry p m m := by
  set B := max (L + 1) (Nat.log p (m + m) + 1)
  have hB : Nat.log p (m + m) < B := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [carrySum_def, Nat.radixCarry_eq_card_Ico hp hB]
  calc ∑ i ∈ Finset.Icc 1 L, carrySeq p m i
      = ∑ i ∈ Finset.Icc 1 L, (if p ^ i ≤ m % p ^ i + m % p ^ i then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ carrySeq_eq_ite_mod hp m i
    _ = ((Finset.Icc 1 L).filter fun i ↦ p ^ i ≤ m % p ^ i + m % p ^ i).card := by
          simp [Finset.sum_boole]
    _ ≤ ((Finset.Ico 1 B).filter fun i ↦ p ^ i ≤ m % p ^ i + m % p ^ i).card := by
          refine Finset.card_le_card (Finset.filter_subset_filter _ fun i hi ↦ ?_)
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_Ico]
          exact ⟨hi.1, lt_of_le_of_lt hi.2 (lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_left _ _))⟩

/-- For `2 ≤ p`, `carrySum p L m` depends only on `m % p ^ L`. -/
theorem carrySum_mod_pow {p : ℕ} (hp : 2 ≤ p) (L m : ℕ) :
    carrySum p L (m % p ^ L) = carrySum p L m := by
  rw [carrySum_def, carrySum_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [carrySeq_eq_ite_mod hp, carrySeq_eq_ite_mod hp,
    Nat.mod_mod_of_dvd m (pow_dvd_pow p hi.2)]

/-- Uniform probability measure on residues `Fin (p ^ L)` for `0 < p`. -/
@[expose] noncomputable def uniformModMeasure (p L : ℕ) (hp : 0 < p) :
    MeasureTheory.Measure (Fin (p ^ L)) :=
  (PMF.ofFintype (fun _ : Fin (p ^ L) ↦ ((p ^ L : ℕ) : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pow_pos hp L).ne')
      (ENNReal.natCast_ne_top _))).toMeasure

/-- `uniformModMeasure p L hp` is a probability measure. -/
instance isProbabilityMeasure_uniformModMeasure (p L : ℕ) (hp : 0 < p) :
    MeasureTheory.IsProbabilityMeasure (uniformModMeasure p L hp) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- `uniformModMeasure p L hp` coincides with `Measure.uniformOfFinset Finset.univ`. -/
theorem uniformModMeasure_eq_uniformOfFinset (p L : ℕ) (hp : 0 < p) :
    uniformModMeasure p L hp = MeasureTheory.Measure.uniformOfFinset Finset.univ := by
  classical
  ext s hs
  rw [uniformModMeasure, PMF.toMeasure_apply _ hs, Measure.uniformOfFinset_apply,
    ENNReal.div_eq_inv_mul, tsum_fintype, Finset.card_univ, Fintype.card_fin]
  simp only [Set.indicator_apply, PMF.ofFintype_apply, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `uniformModMeasure p L hp` coincides with `ProbabilityTheory.uniformOn Set.univ`. -/
theorem uniformModMeasure_eq_uniformOn (p L : ℕ) (hp : 0 < p) :
    uniformModMeasure p L hp = ProbabilityTheory.uniformOn Set.univ := by
  rw [uniformModMeasure_eq_uniformOfFinset, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset]

private lemma integral_uniformModMeasure (p L : ℕ) (hp : 0 < p) (f : Fin (p ^ L) → ℝ) :
    ∫ m : Fin (p ^ L), f m ∂(uniformModMeasure p L hp) =
      (p ^ L : ℝ)⁻¹ * ∑ m : Fin (p ^ L), f m := by
  rw [uniformModMeasure_eq_uniformOn, TauCeti.Probability.integral_uniformOn_univ,
    Fintype.card_fin, smul_eq_mul, Nat.cast_pow]

/-! ### Rate Function `rateI` -/

/-- Binary KL divergence rate function `I(δ) = D((1 - δ) / 2 ‖ 1 / 2)`. -/
@[expose] noncomputable def rateI (delta : ℝ) : ℝ :=
  InformationTheory.binaryKLDiv ((1 - delta) / 2) (1 / 2)

/-- Definitional expansion of `rateI`. -/
theorem rateI_def (delta : ℝ) :
    rateI delta = InformationTheory.binaryKLDiv ((1 - delta) / 2) (1 / 2) :=
  rfl

/-- Explicit logarithmic formula `I(δ) = ((1 - δ) log (1 - δ) + (1 + δ) log (1 + δ)) / 2`. -/
theorem rateI_eq (δ : ℝ) :
    rateI δ = ((1 - δ) * Real.log (1 - δ) + (1 + δ) * Real.log (1 + δ)) / 2 := by
  rw [rateI_def, InformationTheory.binaryKLDiv_def]
  have h1 : 1 - (1 - δ) / 2 = (1 + δ) / 2 := by ring
  have h2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h3 : ((1 - δ) / 2) / (1 / 2 : ℝ) = 1 - δ := by ring
  have h4 : ((1 + δ) / 2) / (1 / 2 : ℝ) = 1 + δ := by ring
  rw [h1, h2, h3, h4]
  ring

private lemma rateI_eq_log_two_sub_binEntropy (δ : ℝ) :
    rateI δ = Real.log 2 - Real.binEntropy ((1 - δ) / 2) := by
  rw [rateI_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  have h1s : 1 - (1 - δ) / 2 = (1 + δ) / 2 := by ring
  rw [h1s]
  by_cases h1 : 1 - δ = 0
  · have hδ : δ = 1 := by linarith
    subst hδ
    simp
    ring
  · by_cases h2 : 1 + δ = 0
    · have hδ : δ = -1 := by linarith
      subst hδ
      simp
      ring
    · rw [Real.log_div h1 (by norm_num), Real.log_div h2 (by norm_num)]
      ring

/-- At `δ = 0`, `rateI 0 = 0`. -/
@[simp, grind =]
theorem rateI_zero : rateI 0 = 0 := by
  simp [rateI_eq]

/-- At `δ = 1`, `rateI 1 = Real.log 2`. -/
@[simp, grind =]
theorem rateI_one : rateI 1 = Real.log 2 := by
  rw [rateI_eq_log_two_sub_binEntropy]
  simp

/-- Positivity of `rateI δ` for `δ ∈ Set.Ioo 0 1`. -/
theorem rateI_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) : 0 < rateI δ := by
  rw [rateI_def, InformationTheory.binaryKLDiv_pos_iff]
  · linarith [hδ.1]
  · constructor <;> linarith [hδ.1, hδ.2]
  · constructor <;> norm_num

/-- `rateI` is continuous everywhere on `ℝ`. -/
theorem rateI_continuous : Continuous rateI := by
  have heq : rateI = fun δ : ℝ ↦ Real.log 2 - Real.binEntropy ((1 - δ) / 2) :=
    funext rateI_eq_log_two_sub_binEntropy
  rw [heq]
  exact continuous_const.sub
    (Real.binEntropy_continuous.comp ((continuous_const.sub continuous_id).div_const 2))

/-- `rateI` is continuous on `Set.Icc 0 1`. -/
theorem rateI_continuousOn : ContinuousOn rateI (Set.Icc 0 1) :=
  rateI_continuous.continuousOn

/-- `rateI` is strictly increasing on `Set.Icc 0 1`. -/
theorem rateI_strictMonoOn_Icc : StrictMonoOn rateI (Set.Icc 0 1) := by
  intro δ₁ h₁ δ₂ h₂ hlt
  rw [rateI_eq_log_two_sub_binEntropy, rateI_eq_log_two_sub_binEntropy]
  have hp₁ : (1 - δ₁) / 2 ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  have hp₂ : (1 - δ₂) / 2 ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
  have hbent := Real.binEntropy_strictMonoOn hp₂ hp₁ (by linarith)
  linarith

/-- `rateI` is strictly increasing on `Set.Ico 0 1`. -/
theorem rateI_strictMonoOn : StrictMonoOn rateI (Set.Ico 0 1) :=
  rateI_strictMonoOn_Icc.mono Set.Ico_subset_Icc_self

/-- Left limit of `rateI δ` as `δ → 1⁻` equals `Real.log 2`. -/
theorem tendsto_rateI_nhdsWithin_one :
    Tendsto rateI (𝓝[<] 1) (𝓝 (Real.log 2)) := by
  rw [← rateI_one]
  exact (rateI_continuous.tendsto 1).mono_left nhdsWithin_le_nhds

/-! ### Carry-Chain Lemma (`lem:carry-chain`, Parts 1–4) -/

private def carrySeqFrom (p m : ℕ) (u : Fin 2) : ℕ → ℕ
  | 0 => u.val
  | i + 1 => if p ≤ 2 * (m / p ^ i % p) + carrySeqFrom p m u i then 1 else 0

private def carrySumFrom (p L m : ℕ) (u : Fin 2) : ℕ :=
  ∑ i ∈ Finset.Icc 1 L, carrySeqFrom p m u i

private lemma carrySeqFrom_zero (p m i : ℕ) : carrySeqFrom p m 0 i = carrySeq p m i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [carrySeqFrom, carrySeq_succ, ih]

private lemma carrySumFrom_zero (p L m : ℕ) : carrySumFrom p L m 0 = carrySum p L m := by
  simp only [carrySumFrom, carrySum_def, carrySeqFrom_zero]

private def nextCarry (p : ℕ) (u : Fin 2) (a : ℕ) : Fin 2 :=
  if p ≤ 2 * a + u.val then 1 else 0

private lemma carrySeqFrom_add_mul {p : ℕ} (hp : 0 < p) (a m' : ℕ) (ha : a < p) (u : Fin 2)
    (j : ℕ) :
    carrySeqFrom p (a + p * m') u (j + 1) = carrySeqFrom p m' (nextCarry p u a) j := by
  induction j with
  | zero =>
    simp only [carrySeqFrom, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, nextCarry]
    split_ifs <;> rfl
  | succ j ih =>
    have hdiv : (a + p * m') / p ^ (j + 1) = m' / p ^ j := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt ha, Nat.zero_add]
    have hstep : carrySeqFrom p (a + p * m') u (j + 2) =
        if p ≤ 2 * ((a + p * m') / p ^ (j + 1) % p) + carrySeqFrom p (a + p * m') u (j + 1) then 1
        else 0 := rfl
    rw [hstep, hdiv, ih]
    rfl

private lemma carrySumFrom_succ_add_mul {p : ℕ} (hp : 0 < p) (L a m' : ℕ) (ha : a < p)
    (u : Fin 2) :
    carrySumFrom p (L + 1) (a + p * m') u =
      (nextCarry p u a).val + carrySumFrom p L m' (nextCarry p u a) := by
  have hIcc : Finset.Icc 1 (L + 1) = insert 1 ((Finset.Icc 1 L).image (· + 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hk
      rcases eq_or_lt_of_le hk.1 with rfl | hgt
      · exact Or.inl rfl
      · refine Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
  have hnot : (1 : ℕ) ∉ (Finset.Icc 1 L).image (· + 1) := by
    simp only [Finset.mem_image, Finset.mem_Icc]
    rintro ⟨j, hj, h1⟩
    omega
  rw [carrySumFrom, hIcc, Finset.sum_insert hnot, Finset.sum_image (fun x _ y _ h ↦ by omega)]
  have hbot : carrySeqFrom p (a + p * m') u 1 = (nextCarry p u a).val := by
    simpa [carrySeqFrom] using carrySeqFrom_add_mul hp a m' ha u 0
  rw [hbot, carrySumFrom]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ carrySeqFrom_add_mul hp a m' ha u j

private lemma sum_range_mul_eq_double_sum {α : Type*} [AddCommMonoid α] (p N : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range (p * N), f m =
      ∑ a ∈ Finset.range p, ∑ m' ∈ Finset.range N, f (a + p * m') := by
  rw [Finset.sum_comm]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Nat.add_comm (p * N) a]

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private lemma nextCarry_zero_iff (p : ℕ) (u : Fin 2) (a : ℕ) :
    nextCarry p u a = 0 ↔ ¬ p ≤ 2 * a + u.val := by
  rw [nextCarry]
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd (congrArg Fin.val h0) (by decide), fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma nextCarry_one_iff (p : ℕ) (u : Fin 2) (a : ℕ) :
    nextCarry p u a = 1 ↔ p ≤ 2 * a + u.val := by
  rw [nextCarry]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd (congrArg Fin.val h1) (by decide), fun hl ↦ absurd hl h⟩

private lemma card_filter_nextCarry {p : ℕ} (hp : p.Prime) (u v : Fin 2) :
    ((((Finset.range p).filter fun a ↦ nextCarry p u a = v).card : ℕ) : ℝ) =
      (p : ℝ) * carryTransition p u v := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · rcases fin_two_cases u with rfl | rfl <;> rcases fin_two_cases v with rfl | rfl <;>
      (simp only [Nat.cast_ofNat, carryTransition_apply, ↓reduceIte, one_div, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀, Nat.cast_eq_one]; decide)
  · have hp2 : p ≠ 2 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have hp_real : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rcases fin_two_cases u with rfl | rfl <;> rcases fin_two_cases v with rfl | rfl
    · have hfilt : (Finset.range p).filter (fun a ↦ nextCarry p 0 a = 0) =
          Finset.range (k + 1) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, nextCarry_zero_iff, Fin.val_zero]
        omega
      rw [hfilt, Finset.card_range]
      simp only [carryTransition_apply, hp2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [hp_real]
      field_simp
      ring
    · have hfilt : (Finset.range p).filter (fun a ↦ nextCarry p 0 a = 1) =
          Finset.Ico (k + 1) p := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, nextCarry_one_iff,
          Fin.val_zero]
        omega
      rw [hfilt, Nat.card_Ico, show p - (k + 1) = k by omega]
      simp only [carryTransition_apply, hp2, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide]
      rw [hp_real]
      field_simp
      ring
    · have hfilt : (Finset.range p).filter (fun a ↦ nextCarry p 1 a = 0) = Finset.range k := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, nextCarry_zero_iff, Fin.val_one]
        omega
      rw [hfilt, Finset.card_range]
      simp only [carryTransition_apply, hp2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [hp_real]
      field_simp
      ring
    · have hfilt : (Finset.range p).filter (fun a ↦ nextCarry p 1 a = 1) = Finset.Ico k p := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, nextCarry_one_iff,
          Fin.val_one]
        omega
      rw [hfilt, Nat.card_Ico, show p - k = k + 1 by omega]
      simp only [carryTransition_apply, hp2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [hp_real]
      field_simp
      ring

private lemma avg_exp_carrySumFrom {p : ℕ} (hp : p.Prime) (L : ℕ) (lam : ℝ) (u : Fin 2) :
    (p ^ L : ℝ)⁻¹ * ∑ m ∈ Finset.range (p ^ L), Real.exp (lam * (carrySumFrom p L m u : ℝ)) =
      ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) u := by
  induction L generalizing u with
  | zero =>
    simp [carrySumFrom]
  | succ L ih =>
    conv_lhs => enter [2, 1]; rw [pow_succ']
    rw [sum_range_mul_eq_double_sum]
    have hsplit : ∀ a ∈ Finset.range p,
        ∑ m' ∈ Finset.range (p ^ L),
          Real.exp (lam * (carrySumFrom p (L + 1) (a + p * m') u : ℝ)) =
          Real.exp (lam * ((nextCarry p u a).val : ℝ)) *
            ∑ m' ∈ Finset.range (p ^ L),
              Real.exp (lam * (carrySumFrom p L m' (nextCarry p u a) : ℝ)) := by
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [carrySumFrom_succ_add_mul hp.pos L a m' (Finset.mem_range.mp ha) u, Nat.cast_add,
        mul_add, Real.exp_add]
    rw [Finset.sum_congr rfl hsplit]
    have hpull : (p ^ (L + 1) : ℝ)⁻¹ * ∑ a ∈ Finset.range p,
        Real.exp (lam * ((nextCarry p u a).val : ℝ)) *
          ∑ m' ∈ Finset.range (p ^ L),
            Real.exp (lam * (carrySumFrom p L m' (nextCarry p u a) : ℝ)) =
        (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p,
          Real.exp (lam * ((nextCarry p u a).val : ℝ)) *
            ((p ^ L : ℝ)⁻¹ * ∑ m' ∈ Finset.range (p ^ L),
              Real.exp (lam * (carrySumFrom p L m' (nextCarry p u a) : ℝ))) := by
      rw [pow_succ', mul_inv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hpull]
    have hstep : ∑ a ∈ Finset.range p,
        Real.exp (lam * ((nextCarry p u a).val : ℝ)) *
          ((p ^ L : ℝ)⁻¹ * ∑ m' ∈ Finset.range (p ^ L),
            Real.exp (lam * (carrySumFrom p L m' (nextCarry p u a) : ℝ))) =
        ∑ a ∈ Finset.range p,
          (fun v : Fin 2 ↦ Real.exp (lam * (v.val : ℝ)) *
            ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) v) (nextCarry p u a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ih (nextCarry p u a)]
    rw [hstep, ← Finset.sum_fiberwise_of_maps_to
      (fun a _ ↦ Finset.mem_univ (nextCarry p u a))]
    have hfib : ∑ v : Fin 2, ∑ a ∈ (Finset.range p).filter (fun a ↦ nextCarry p u a = v),
        (p : ℝ)⁻¹ * (Real.exp (lam * ((nextCarry p u a).val : ℝ)) *
          ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) (nextCarry p u a)) =
        ∑ v : Fin 2, (p : ℝ)⁻¹ *
          (((((Finset.range p).filter fun a ↦ nextCarry p u a = v).card : ℕ) : ℝ) *
            (Real.exp (lam * (v.val : ℝ)) *
              ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) v)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hin : ∑ a ∈ (Finset.range p).filter (fun a ↦ nextCarry p u a = v),
          (p : ℝ)⁻¹ * (Real.exp (lam * ((nextCarry p u a).val : ℝ)) *
            ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) (nextCarry p u a)) =
          ∑ _a ∈ (Finset.range p).filter (fun a ↦ nextCarry p u a = v),
            (p : ℝ)⁻¹ * (Real.exp (lam * (v.val : ℝ)) *
              ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) v) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [(Finset.mem_filter.mp ha).2]
      rw [hin, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [Finset.mul_sum]
    have hrow : ∑ v : Fin 2, (p : ℝ)⁻¹ *
        (((((Finset.range p).filter fun a ↦ nextCarry p u a = v).card : ℕ) : ℝ) *
          (Real.exp (lam * (v.val : ℝ)) * ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) v)) =
        ∑ v : Fin 2,
          tiltedCarryMatrix p lam u v * ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcard := card_filter_nextCarry hp u v
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [hcard, tiltedCarryMatrix_apply]
      field_simp
    rw [hfib, hrow]
    change (tiltedCarryMatrix p lam *ᵥ (tiltedCarryMatrix p lam ^ L *ᵥ fun _ ↦ 1)) u = _
    rw [Matrix.mulVec_mulVec, ← pow_succ']

/-- **Carry-Chain Lemma (Part 1a):** Exact matrix-power formula for the exponential moment
generating function of `carrySum p L` under the uniform measure on `Fin (p ^ L)`. -/
theorem mgf_carrySum_eq_matrix_pow {p : ℕ} (hp : p.Prime) (L : ℕ) (lam : ℝ) :
    ∫ m : Fin (p ^ L), Real.exp (lam * (carrySum p L m.val : ℝ)) ∂(uniformModMeasure p L hp.pos) =
      ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) 0 := by
  rw [integral_uniformModMeasure,
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ Real.exp (lam * (carrySum p L m : ℝ))) (p ^ L)]
  simpa [carrySumFrom_zero] using avg_exp_carrySumFrom hp L lam 0

private lemma tiltedCarryMatrix_pow_nonneg {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) (L : ℕ)
    (u v : Fin 2) : 0 ≤ (tiltedCarryMatrix p lam ^ L) u v := by
  induction L generalizing u v with
  | zero =>
    simp [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ L ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (tiltedCarryMatrix_pos hp lam u w).le (ih w v)

private lemma tiltedCarryMatrix_pow_mulVec_perronVec (p : ℕ) (lam : ℝ) (L : ℕ) :
    (tiltedCarryMatrix p lam ^ L) *ᵥ perronVec p lam =
      perronEigenvalue p lam ^ L • perronVec p lam := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      tiltedCarryMatrix_mulVec_perronVec, smul_smul, pow_succ]

/-- **Carry-Chain Lemma (Part 1b):** Upper bound on the MGF of `carrySum p L` in terms of
`carryChainConst p lam` and `perronEigenvalue p lam ^ L`. -/
theorem mgf_carrySum_le {p : ℕ} (hp : p.Prime) (L : ℕ) (lam : ℝ) :
    ∫ m : Fin (p ^ L), Real.exp (lam * (carrySum p L m.val : ℝ)) ∂(uniformModMeasure p L hp.pos) ≤
      carryChainConst p lam * (perronEigenvalue p lam) ^ L := by
  rw [mgf_carrySum_eq_matrix_pow hp L lam]
  set v := perronVec p lam
  set vmin := min (v 0) (v 1)
  set vmax := max (v 0) (v 1)
  have hvmin_pos : 0 < vmin :=
    lt_min (perronVec_pos hp.two_le lam 0) (perronVec_pos hp.two_le lam 1)
  have h1_le : ∀ w : Fin 2, (1 : ℝ) ≤ vmin⁻¹ * v w := fun w ↦ by
    rw [← div_eq_inv_mul, one_le_div hvmin_pos]
    fin_cases w <;> [exact min_le_left _ _; exact min_le_right _ _]
  have hmul_le : ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) 0 ≤
      ((tiltedCarryMatrix p lam ^ L) *ᵥ (vmin⁻¹ • v)) 0 := by
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (h1_le w) (tiltedCarryMatrix_pow_nonneg hp.two_le lam L 0 w)
  rw [Matrix.mulVec_smul, tiltedCarryMatrix_pow_mulVec_perronVec, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul] at hmul_le
  have hv0_le : v 0 ≤ vmax := le_max_left _ _
  have hρ_nn : 0 ≤ perronEigenvalue p lam ^ L := pow_nonneg (perronEigenvalue_pos p lam).le L
  have hbound1 : vmin⁻¹ * (perronEigenvalue p lam ^ L * v 0) ≤
      (vmax / vmin) * perronEigenvalue p lam ^ L := by
    rw [div_eq_mul_inv]
    calc vmin⁻¹ * (perronEigenvalue p lam ^ L * v 0)
        ≤ vmin⁻¹ * (perronEigenvalue p lam ^ L * vmax) := by
          gcongr
      _ = vmax * vmin⁻¹ * perronEigenvalue p lam ^ L := by ring
  have hR_ge_one : 1 ≤ vmax / vmin := (one_le_div hvmin_pos).mpr min_le_max
  have hR_le_sq : vmax / vmin ≤ carryChainConst p lam := by
    rw [carryChainConst_def]
    nlinarith
  calc ((tiltedCarryMatrix p lam ^ L) *ᵥ (fun _ ↦ 1)) 0
      ≤ vmin⁻¹ * (perronEigenvalue p lam ^ L * v 0) := hmul_le
    _ ≤ (vmax / vmin) * perronEigenvalue p lam ^ L := hbound1
    _ ≤ carryChainConst p lam * perronEigenvalue p lam ^ L :=
        mul_le_mul_of_nonneg_right hR_le_sq hρ_nn

/-- **Carry-Chain Lemma (Part 2):** Chernoff–Markov lower-tail probability bound for any negative
tilt `lam < 0`. -/
theorem prob_carrySum_le_of_neg {p : ℕ} (hp : p.Prime) (s : ℝ)
    {lam : ℝ} (hlam : lam < 0) (L : ℕ) :
    (uniformModMeasure p L hp.pos).real
        {m : Fin (p ^ L) | (carrySum p L m.val : ℝ) ≤ s * L} ≤
      carryChainConst p lam * Real.exp (L * (Real.log (perronEigenvalue p lam) - lam * s)) := by
  set μ := uniformModMeasure p L hp.pos
  set E : Set (Fin (p ^ L)) := {m : Fin (p ^ L) | (carrySum p L m.val : ℝ) ≤ s * L}
  have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
  have hpt : ∀ m : Fin (p ^ L),
      E.indicator (fun _ ↦ Real.exp (lam * (s * L))) m ≤
        Real.exp (lam * (carrySum p L m.val : ℝ)) := fun m ↦ by
    by_cases hm : m ∈ E
    · rw [Set.indicator_of_mem hm, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left hm hlam.le
    · rw [Set.indicator_of_notMem hm]
      exact (Real.exp_pos _).le
  have hint_le : Real.exp (lam * (s * L)) * μ.real E ≤
      ∫ m : Fin (p ^ L), Real.exp (lam * (carrySum p L m.val : ℝ)) ∂μ := by
    calc Real.exp (lam * (s * L)) * μ.real E
        = ∫ m : Fin (p ^ L), E.indicator (fun _ ↦ Real.exp (lam * (s * L))) m ∂μ := by
          rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ m : Fin (p ^ L), Real.exp (lam * (carrySum p L m.val : ℝ)) ∂μ :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite) hpt
  have hmgf := hint_le.trans (mgf_carrySum_le hp L lam)
  have hprob_le : μ.real E ≤
      carryChainConst p lam * (perronEigenvalue p lam) ^ L * Real.exp (-(lam * (s * L))) := by
    have hexp_pos : 0 < Real.exp (lam * (s * L)) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ hexp_pos).mpr (by linarith)
  have hpow_exp : (perronEigenvalue p lam) ^ L * Real.exp (-(lam * (s * L))) =
      Real.exp (L * (Real.log (perronEigenvalue p lam) - lam * s)) := by
    have hρ_pos : 0 < perronEigenvalue p lam := perronEigenvalue_pos p lam
    rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul, Real.exp_log hρ_pos,
      ← Real.exp_add]
    congr 1
    rw [← Real.exp_log hρ_pos, Real.log_exp]
    ring
  rwa [mul_assoc, hpow_exp] at hprob_le

/-- **Carry-Chain Lemma (Part 3):** Uniform large-deviation tail bound with optimal Bernoulli(1/2)
rate `rateI δ - ε` for all sufficiently large primes `p ≥ p₀(δ, ε)`. -/
theorem prob_carrySum_le_uniform {δ ε : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∃ C > 0, ∀ (p : ℕ) (hp : p.Prime), p₀ ≤ p → ∀ L : ℕ, 1 ≤ L →
      (uniformModMeasure p L hp.pos).real
          {m : Fin (p ^ L) | (carrySum p L m.val : ℝ) ≤ ((1 - δ) / 2) * L} ≤
        C * Real.exp (-(rateI δ - ε) * L) := by
  set s := (1 - δ) / 2
  set lam := Real.log ((1 - δ) / (1 + δ))
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1p : 0 < 1 + δ := by linarith [hδ.1]
  have hfrac_pos : 0 < (1 - δ) / (1 + δ) := div_pos h1m h1p
  have hfrac_lt1 : (1 - δ) / (1 + δ) < 1 := (div_lt_one h1p).mpr (by linarith [hδ.1])
  have hlam : lam < 0 := Real.log_neg hfrac_pos hfrac_lt1
  have hlim_val : (1 + Real.exp lam) / 2 = (1 + δ)⁻¹ := by
    rw [Real.exp_log hfrac_pos]
    field_simp
    ring
  have hrate_id : Real.log ((1 + Real.exp lam) / 2) - lam * s = -rateI δ := by
    rw [hlim_val, Real.log_inv]
    dsimp only [lam, s]
    rw [Real.log_div h1m.ne' h1p.ne', rateI_eq]
    ring
  obtain ⟨p₁, C, hC_pos, hC_bd⟩ := carryChainConst_bddAbove lam
  have hlog_tendsto : Tendsto (fun p : ℕ ↦ Real.log (perronEigenvalue p lam)) atTop
      (𝓝 (Real.log ((1 + Real.exp lam) / 2))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp (tendsto_perronEigenvalue_atTop lam)
  have hev : ∀ᶠ p : ℕ in atTop,
      Real.log (perronEigenvalue p lam) < Real.log ((1 + Real.exp lam) / 2) + ε :=
    hlog_tendsto.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨p₂, hp₂⟩ := eventually_atTop.mp hev
  refine ⟨max p₁ p₂, C, hC_pos, fun p hp hge L _ ↦ ?_⟩
  have hC_p : carryChainConst p lam ≤ C := hC_bd p hp ((le_max_left p₁ p₂).trans hge)
  have hlog_p : Real.log (perronEigenvalue p lam) ≤ Real.log ((1 + Real.exp lam) / 2) + ε :=
    (hp₂ p ((le_max_right p₁ p₂).trans hge)).le
  have hbase := prob_carrySum_le_of_neg hp s hlam L
  have hexp_arg : (L : ℝ) * (Real.log (perronEigenvalue p lam) - lam * s) ≤ -(rateI δ - ε) * L := by
    have hdiff : Real.log (perronEigenvalue p lam) - lam * s ≤ -(rateI δ - ε) := by
      linarith [hlog_p, hrate_id]
    calc (L : ℝ) * (Real.log (perronEigenvalue p lam) - lam * s)
        ≤ (L : ℝ) * -(rateI δ - ε) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg L)
      _ = -(rateI δ - ε) * L := by ring
  calc (uniformModMeasure p L hp.pos).real
        {m : Fin (p ^ L) | (carrySum p L m.val : ℝ) ≤ s * L}
      ≤ carryChainConst p lam * Real.exp (L * (Real.log (perronEigenvalue p lam) - lam * s)) :=
        hbase
    _ ≤ C * Real.exp (-(rateI δ - ε) * L) := by
        refine mul_le_mul hC_p (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le hC_pos.le

private lemma perronEigenvalue_zero (p : ℕ) : perronEigenvalue p 0 = 1 := by
  rw [perronEigenvalue_def]
  split_ifs with hp2
  · norm_num
  · simp only [Real.exp_zero, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, mul_one]
    have ha : aParam p + bParam p = 1 := aParam_add_bParam p
    by_cases hp0 : p = 0
    · subst hp0
      norm_num
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
      have hb : 0 ≤ bParam p := by
        dsimp [bParam]
        have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
        have : 1 / (2 * (p : ℝ)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hsq : Real.sqrt (4 * bParam p ^ 2) = 2 * bParam p := by
        rw [show (4 : ℝ) * bParam p ^ 2 = (2 * bParam p) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      change (aParam p * (1 + 1) + Real.sqrt (4 * bParam p ^ 2)) / 2 = 1
      rw [hsq]
      linarith

private lemma hasDerivAt_log_perronEigenvalue_zero {p : ℕ} (hp : 2 ≤ p) :
    HasDerivAt (fun lam ↦ Real.log (perronEigenvalue p lam)) (1 / 2) 0 := by
  have hρ0 : perronEigenvalue p 0 = 1 := perronEigenvalue_zero p
  suffices hρ : HasDerivAt (perronEigenvalue p) (1 / 2) 0 by
    simpa [hρ0] using hρ.log (by rw [hρ0]; exact one_ne_zero)
  by_cases hp2 : p = 2
  · subst hp2
    have heq : perronEigenvalue 2 = fun lam ↦ (1 + Real.exp lam) / 2 := by
      ext lam
      simp [perronEigenvalue_def]
    rw [heq]
    have h1 : HasDerivAt (fun lam : ℝ ↦ 1 + Real.exp lam) (0 + Real.exp 0) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).add (Real.hasDerivAt_exp 0)
    simpa using h1.div_const 2
  · set a := aParam p
    set b := bParam p
    have hb : 0 < b := bParam_pos hp
    have heq : perronEigenvalue p = fun lam ↦
        (a * (1 + Real.exp lam) +
          Real.sqrt ((a * (1 - Real.exp lam)) ^ 2 + 4 * b ^ 2 * Real.exp lam)) / 2 := by
      ext lam
      rw [perronEigenvalue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
      rfl
    rw [heq]
    have h1 : HasDerivAt (fun lam : ℝ ↦ a * (1 - Real.exp lam)) (a * (0 - Real.exp 0)) 0 :=
      ((hasDerivAt_const 0 (1 : ℝ)).sub (Real.hasDerivAt_exp 0)).const_mul a
    have h2 : HasDerivAt (fun lam : ℝ ↦ (a * (1 - Real.exp lam)) ^ 2)
        (2 * (a * (1 - Real.exp 0)) ^ (2 - 1) * (a * (0 - Real.exp 0))) 0 :=
      h1.pow 2
    simp only [Real.exp_zero, sub_self, mul_zero, Nat.add_one_sub_one, pow_one, zero_mul] at h2
    have h3 : HasDerivAt (fun lam : ℝ ↦ 4 * b ^ 2 * Real.exp lam) (4 * b ^ 2 * 1) 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul (4 * b ^ 2)
    have hD : HasDerivAt (fun lam : ℝ ↦ (a * (1 - Real.exp lam)) ^ 2 + 4 * b ^ 2 * Real.exp lam)
        (0 + 4 * b ^ 2 * 1) 0 := h2.add h3
    have hD0 : (a * (1 - Real.exp 0)) ^ 2 + 4 * b ^ 2 * Real.exp 0 = (2 * b) ^ 2 := by
      simp; ring
    have hD_ne : (a * (1 - Real.exp 0)) ^ 2 + 4 * b ^ 2 * Real.exp 0 ≠ 0 := by
      rw [hD0]
      positivity
    have hsqrt := hD.sqrt hD_ne
    have hsqrt_val : (0 + 4 * b ^ 2 * 1) /
        (2 * Real.sqrt ((a * (1 - Real.exp 0)) ^ 2 + 4 * b ^ 2 * Real.exp 0)) = b := by
      rw [hD0, Real.sqrt_sq (by linarith)]
      field_simp
      ring
    rw [hsqrt_val] at hsqrt
    have ha_lin : HasDerivAt (fun lam : ℝ ↦ a * (1 + Real.exp lam)) a 0 := by
      simpa using ((hasDerivAt_const 0 (1 : ℝ)).add (Real.hasDerivAt_exp 0)).const_mul a
    have htot := (ha_lin.add hsqrt).div_const 2
    rwa [aParam_add_bParam p] at htot

/-- **Carry-Chain Lemma (Part 4):** Exponential decay for every fixed prime `p` and every
`δ ∈ (0, 1)`. -/
theorem prob_carrySum_le_fixed_prime {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      (uniformModMeasure p L hp.pos).real
          {m : Fin (p ^ L) | (carrySum p L m.val : ℝ) ≤ ((1 - δ) / 2) * L} ≤
        C * Real.exp (-γ * L) := by
  set s := (1 - δ) / 2
  set Λ : ℝ → ℝ := fun lam ↦ Real.log (perronEigenvalue p lam) - lam * s
  have hΛ0 : Λ 0 = 0 := by simp [Λ, perronEigenvalue_zero]
  have hΛ_deriv : HasDerivAt Λ (1 / 2 - s) 0 := by
    have hs_deriv : HasDerivAt (fun lam : ℝ ↦ lam * s) (1 * s) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const s
    simpa [Λ] using (hasDerivAt_log_perronEigenvalue_zero hp.two_le).fun_sub hs_deriv
  have hslope := hΛ_deriv.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hx ↦ ne_of_lt hx))
  have hpos_slope : 0 < 1 / 2 - s := by dsimp only [s]; linarith [hδ.1]
  have hev : ∀ᶠ lam in 𝓝[<] (0 : ℝ), 0 < lam⁻¹ • (Λ (0 + lam) - Λ 0) :=
    hslope.eventually (Ioi_mem_nhds hpos_slope)
  have hev' : ∀ᶠ lam in 𝓝[<] (0 : ℝ), lam < 0 ∧ 0 < Λ lam / lam := by
    filter_upwards [self_mem_nhdsWithin, hev] with lam hlt hq
    simp only [zero_add, smul_eq_mul, hΛ0, sub_zero, inv_mul_eq_div] at hq
    exact ⟨hlt, hq⟩
  obtain ⟨lam₀, hlam₀, hq₀⟩ := hev'.exists
  have hΛ_neg : Λ lam₀ < 0 := by
    have hmul := mul_neg_of_pos_of_neg hq₀ hlam₀
    rwa [div_mul_cancel₀ _ hlam₀.ne] at hmul
  refine ⟨-(Λ lam₀), carryChainConst p lam₀, neg_pos.mpr hΛ_neg,
    carryChainConst_pos hp.two_le lam₀, fun L _ ↦ ?_⟩
  have hbd := prob_carrySum_le_of_neg hp s hlam₀ L
  have harg : (L : ℝ) * (Real.log (perronEigenvalue p lam₀) - lam₀ * s) = -(-Λ lam₀) * L := by
    dsimp only [Λ]
    ring
  rwa [harg] at hbd

end Papers.arxiv_2601_07421
