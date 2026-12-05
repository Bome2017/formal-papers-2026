module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07380.QuantumRealization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Two-Qubit Hardy Correlations and Clauser–Horne Nonlocality Violation

Bipartite quantum correlations arising from the Hardy paradox (`Section 4`, Eq. `\label{Eq: Born}`
and Eq. `\label{CH_func}`) in Bora Ulu, Mirjam Weilenmann, and Nicolas Brunner, *Multi-copy and
Catalytic Superactivation of Genuine Multipartite Nonlocality* (`arXiv:2609.07380v1`):

1. **Hardy two-qubit state (`hardyState`) and density matrix (`isDensityMatrix_hardyState`)**:
   Pure state `|ψ⟩ = (|00⟩ + t |11⟩) / √(1 + t^2)` on `(Fin 2 → Fin 2) → ℂ`, normalized for
   every `t : ℝ`.
2. **Projective qubit observables (`hardyObs₁`, `hardyObs₂`, `hardyObs`)**: Measurement angles
   `ξ_0 = γ_0 = arccos((t^3 - 1)/(t^3 + 1))` and `ξ_1 = γ_1 = -arccos((t - 1)/(t + 1))`, Pauli
   operators `σ_z` and `σ_x`, dichotomic observables `O_1^{(x_1)} = cos(ξ_{x_1}) σ_z + sin(ξ_{x_1})
   σ_x` and `O_2^{(x_2)} = cos(γ_{x_2}) σ_z - sin(γ_{x_2}) σ_x`, and rank-one projective POVMs
   `M_{A_i}^{x_i, a_i} = (I + (-1)^{a_i} O_i^{(x_i)}) / 2`.
3. **Hardy behaviour (`hardyBox`) and exact Born probabilities**: Quantum realizability
   (`isQuantumBehaviour_hardyBox`) and exact probabilities `P_H(0, 1 | 0, 1) = 0`,
   `P_H(1, 0 | 1, 0) = 0`, `P_H(0, 0 | 1, 1) = 0`, and
   `P_H(0, 0 | 0, 0) = p(t) = t^2 (1 - t^2)^2 / ((1 + t^2)(1 + t^3)^2) > 0` for `0 < t < 1`.
4. **Clauser–Horne / Hardy functional (`hardyFunctional`)**: Proof that `I(P_L) ≤ 0` for every
   local bipartite behaviour `P_L ∈ ℒ_2` (`hardyFunctional_le_zero_of_isLocal`), whereas
   `I(P_H) = p(t) > 0` (`hardyFunctional_hardyBox`, `not_isLocal_hardyBox`).

## Main declarations

- `Papers.arxiv_2609_07380.hardyState`, `Papers.arxiv_2609_07380.isDensityMatrix_hardyState`.
- `Papers.arxiv_2609_07380.hardyAngle`, `Papers.arxiv_2609_07380.hardyOperator₁`,
  `Papers.arxiv_2609_07380.hardyOperator₂`, `Papers.arxiv_2609_07380.hardyObs₁`,
  `Papers.arxiv_2609_07380.hardyObs₂`, `Papers.arxiv_2609_07380.hardyObs`.
- `Papers.arxiv_2609_07380.hardyProb`, `Papers.arxiv_2609_07380.hardyProb_pos`,
  `Papers.arxiv_2609_07380.hardyBox`, `Papers.arxiv_2609_07380.isQuantumBehaviour_hardyBox`,
  `Papers.arxiv_2609_07380.hardyBox_zero_one`, `Papers.arxiv_2609_07380.hardyBox_one_zero`,
  `Papers.arxiv_2609_07380.hardyBox_one_one`, `Papers.arxiv_2609_07380.hardyBox_zero_zero`.
- `Papers.arxiv_2609_07380.hardyFunctional`,
  `Papers.arxiv_2609_07380.hardyFunctional_le_zero_of_isLocal`,
  `Papers.arxiv_2609_07380.hardyFunctional_hardyBox`,
  `Papers.arxiv_2609_07380.not_isLocal_hardyBox`.

## Source correspondence

- `paper__.tex`, Section 4 (Eq. `\label{Eq: Born}`, lines 267–290,
  and Eq. `\label{CH_func}`, line 305).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_07380

/-! ### 1. Two-qubit Hardy state `|ψ⟩ = (|00⟩ + t |11⟩) / √(1 + t^2)` -/

section HardyState

/-- State vector `|ψ⟩ = (|00⟩ + t |11⟩) / √(1 + t^2)` on `(Fin 2 → Fin 2) → ℂ`
(Eq. `\label{Eq: Born}`). -/
def hardyState (t : ℝ) (u : Fin 2 → Fin 2) : ℂ :=
  if u 0 = u 1 then
    (((if u 0 = 0 then (1 : ℝ) else t) / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)
  else 0

/-- Definitional unfolding of `hardyState`. -/
theorem hardyState_def (t : ℝ) (u : Fin 2 → Fin 2) :
    hardyState t u = if u 0 = u 1 then
      (((if u 0 = 0 then (1 : ℝ) else t) / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) else 0 := by rfl

@[simp] theorem hardyState_zero_zero (t : ℝ) :
    hardyState t ![0, 0] = ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
  simp [hardyState]

@[simp] theorem hardyState_zero_one (t : ℝ) :
    hardyState t ![0, 1] = 0 := by
  simp [hardyState]

@[simp] theorem hardyState_one_zero (t : ℝ) :
    hardyState t ![1, 0] = 0 := by
  simp [hardyState]

@[simp] theorem hardyState_one_one (t : ℝ) :
    hardyState t ![1, 1] = ((t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
  simp [hardyState]

private lemma sum_pi_fin_two_fin_two {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Fin 2) → M) :
    ∑ u : Fin 2 → Fin 2, f u = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  dsimp [e]
  abel

/-- For every `t : ℝ`, `CStarMatrix.pureState (hardyState t)` is a valid density matrix. -/
theorem isDensityMatrix_hardyState (t : ℝ) :
    CStarMatrix.IsDensityMatrix (CStarMatrix.pureState (hardyState t)) := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  rw [sum_pi_fin_two_fin_two]
  simp only [hardyState_zero_zero, hardyState_zero_one, hardyState_one_zero, hardyState_one_one,
    star_zero, mul_zero, add_zero, Complex.star_def, Complex.conj_ofReal]
  norm_cast
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
    Real.mul_self_sqrt hpos.le
  calc (1 / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2)) +
        (t / Real.sqrt (1 + t ^ 2)) * (t / Real.sqrt (1 + t ^ 2))
      = (1 + t ^ 2) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
    _ = (1 + t ^ 2) / (1 + t ^ 2) := by rw [hsq]
    _ = 1 := div_self hpos.ne'

end HardyState

/-! ### 2. Qubit Pauli operators and projective Hardy measurements -/

section HardyObservables

/-- Measurement angle `ξ_x = γ_x` (`x : Fin 2`) in Eq. `\label{Eq: Born}`:
`ξ_0 = arccos((t^3 - 1) / (t^3 + 1))` and `ξ_1 = -arccos((t - 1) / (t + 1))`. -/
def hardyAngle (t : ℝ) (x : Fin 2) : ℝ :=
  if x = 0 then Real.arccos ((t ^ 3 - 1) / (t ^ 3 + 1))
  else -Real.arccos ((t - 1) / (t + 1))

/-- Pauli-`Z` matrix `σ_z = diag(1, -1)` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliZMatrix : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of ![![1, 0], ![0, -1]])

/-- Pauli-`X` matrix `σ_x = [[0, 1], [1, 0]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliXMatrix : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of ![![0, 1], ![1, 0]])

/-- Dichotomic observable `O_1^{(x)} = cos(ξ_x) σ_z + sin(ξ_x) σ_x` for party `A_1`
(Eq. `\label{Eq: Born}`). -/
def hardyOperator₁ (t : ℝ) (x : Fin 2) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (hardyAngle t x) : ℂ) • pauliZMatrix +
    (Real.sin (hardyAngle t x) : ℂ) • pauliXMatrix

/-- Dichotomic observable `O_2^{(x)} = cos(γ_x) σ_z - sin(γ_x) σ_x` for party `A_2`
(Eq. `\label{Eq: Born}`). -/
def hardyOperator₂ (t : ℝ) (x : Fin 2) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (hardyAngle t x) : ℂ) • pauliZMatrix -
    (Real.sin (hardyAngle t x) : ℂ) • pauliXMatrix

private def hardyEigenvec₁ (t : ℝ) (x a : Fin 2) : Fin 2 → ℂ :=
  if a = 0 then
    ![(Real.cos (hardyAngle t x / 2) : ℂ), (Real.sin (hardyAngle t x / 2) : ℂ)]
  else
    ![-(Real.sin (hardyAngle t x / 2) : ℂ), (Real.cos (hardyAngle t x / 2) : ℂ)]

private def hardyEigenvec₂ (t : ℝ) (x a : Fin 2) : Fin 2 → ℂ :=
  if a = 0 then
    ![(Real.cos (hardyAngle t x / 2) : ℂ), -(Real.sin (hardyAngle t x / 2) : ℂ)]
  else
    ![(Real.sin (hardyAngle t x / 2) : ℂ), (Real.cos (hardyAngle t x / 2) : ℂ)]

private lemma pureState_hardyEigenvec₁_eq (t : ℝ) (x a : Fin 2) :
    CStarMatrix.pureState (hardyEigenvec₁ t x a) =
      ((1 / 2 : ℂ)) • (1 + (if a = 0 then (1 : ℂ) else -1) • hardyOperator₁ t x) := by
  have hcosC : (Real.cos (hardyAngle t x) : ℂ) =
      2 * (Real.cos (hardyAngle t x / 2) : ℂ) ^ 2 - 1 := by
    have h := Real.cos_two_mul (hardyAngle t x / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact_mod_cast h
  have hsinC : (Real.sin (hardyAngle t x) : ℂ) =
      2 * (Real.sin (hardyAngle t x / 2) : ℂ) * (Real.cos (hardyAngle t x / 2) : ℂ) := by
    have h := Real.sin_two_mul (hardyAngle t x / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact_mod_cast h
  have hsinSq : (Real.sin (hardyAngle t x / 2) : ℂ) ^ 2 =
      1 - (Real.cos (hardyAngle t x / 2) : ℂ) ^ 2 := by
    have hpythC : (Real.sin (hardyAngle t x / 2) : ℂ) ^ 2 +
        (Real.cos (hardyAngle t x / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (hardyAngle t x / 2)
    linear_combination hpythC
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp only [hardyEigenvec₁, hardyOperator₁, pauliZMatrix, pauliXMatrix,
      CStarMatrix.pureState_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply,
      CStarMatrix.one_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, smul_eq_mul, star_neg, neg_mul_neg, Complex.star_def, Complex.conj_ofReal] <;>
    (rw [hcosC, hsinC]; try rw [← sq, hsinSq]) <;>
    ring

private lemma pureState_hardyEigenvec₂_eq (t : ℝ) (x a : Fin 2) :
    CStarMatrix.pureState (hardyEigenvec₂ t x a) =
      ((1 / 2 : ℂ)) • (1 + (if a = 0 then (1 : ℂ) else -1) • hardyOperator₂ t x) := by
  have hcosC : (Real.cos (hardyAngle t x) : ℂ) =
      2 * (Real.cos (hardyAngle t x / 2) : ℂ) ^ 2 - 1 := by
    have h := Real.cos_two_mul (hardyAngle t x / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact_mod_cast h
  have hsinC : (Real.sin (hardyAngle t x) : ℂ) =
      2 * (Real.sin (hardyAngle t x / 2) : ℂ) * (Real.cos (hardyAngle t x / 2) : ℂ) := by
    have h := Real.sin_two_mul (hardyAngle t x / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact_mod_cast h
  have hsinSq : (Real.sin (hardyAngle t x / 2) : ℂ) ^ 2 =
      1 - (Real.cos (hardyAngle t x / 2) : ℂ) ^ 2 := by
    have hpythC : (Real.sin (hardyAngle t x / 2) : ℂ) ^ 2 +
        (Real.cos (hardyAngle t x / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (hardyAngle t x / 2)
    linear_combination hpythC
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp only [hardyEigenvec₂, hardyOperator₂, pauliZMatrix, pauliXMatrix,
      CStarMatrix.pureState_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply,
      CStarMatrix.sub_apply, CStarMatrix.one_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, smul_eq_mul, star_neg, neg_mul_neg, Complex.star_def, Complex.conj_ofReal] <;>
    (rw [hcosC, hsinC]; try rw [← sq, hsinSq]) <;>
    ring

/-- Binary projective qubit observable `M_{A_1}^{x, a} = (I + (-1)^a O_1^{(x)}) / 2` for party
`A_1` on input `x : Fin 2` (Eq. `\label{Eq: Born}`). -/
def hardyObs₁ (t : ℝ) (x : Fin 2) : QuantumInformation.QuantumObservable (Fin 2) (Fin 2) :=
  ⟨fun a ↦ CStarMatrix.pureState (hardyEigenvec₁ t x a),
    fun a ↦ CStarMatrix.pureState_nonneg (hardyEigenvec₁ t x a),
    by
      rw [Fin.sum_univ_two, pureState_hardyEigenvec₁_eq, pureState_hardyEigenvec₁_eq]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_smul]
      ext i j
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul]
      ring⟩

/-- Binary projective qubit observable `M_{A_2}^{x, a} = (I + (-1)^a O_2^{(x)}) / 2` for party
`A_2` on input `x : Fin 2` (Eq. `\label{Eq: Born}`). -/
def hardyObs₂ (t : ℝ) (x : Fin 2) : QuantumInformation.QuantumObservable (Fin 2) (Fin 2) :=
  ⟨fun a ↦ CStarMatrix.pureState (hardyEigenvec₂ t x a),
    fun a ↦ CStarMatrix.pureState_nonneg (hardyEigenvec₂ t x a),
    by
      rw [Fin.sum_univ_two, pureState_hardyEigenvec₂_eq, pureState_hardyEigenvec₂_eq]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_smul]
      ext i j
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul]
      ring⟩

/-- Family of binary projective qubit observables `(i, x) ↦ M_{A_{i+1}}^{x, ·}` for the two
parties `i : Fin 2` and inputs `x : Fin 2` (Eq. `\label{Eq: Born}`). -/
def hardyObs (t : ℝ) (i : Fin 2) : Fin 2 → QuantumInformation.QuantumObservable (Fin 2) (Fin 2) :=
  if i = 0 then hardyObs₁ t else hardyObs₂ t

/-- Exact operator formula `M_{A_1}^{x, a} = (I + (-1)^a O_1^{(x)}) / 2`
(Eq. `\label{Eq: Born}`). -/
theorem hardyObs₁_apply (t : ℝ) (x a : Fin 2) :
    hardyObs₁ t x a =
      ((1 / 2 : ℂ)) • (1 + (if a = 0 then (1 : ℂ) else -1) • hardyOperator₁ t x) :=
  pureState_hardyEigenvec₁_eq t x a

/-- Exact operator formula `M_{A_2}^{x, a} = (I + (-1)^a O_2^{(x)}) / 2`
(Eq. `\label{Eq: Born}`). -/
theorem hardyObs₂_apply (t : ℝ) (x a : Fin 2) :
    hardyObs₂ t x a =
      ((1 / 2 : ℂ)) • (1 + (if a = 0 then (1 : ℂ) else -1) • hardyOperator₂ t x) :=
  pureState_hardyEigenvec₂_eq t x a

end HardyObservables

/-! ### 3. Hardy correlations `P_H` and exact Born probabilities -/

section HardyCorrelations

/-- Maximum Hardy violation probability `p(t) = t^2 (1 - t^2)^2 / ((1 + t^2)(1 + t^3)^2)`
(Section 4, line 285). -/
def hardyProb (t : ℝ) : ℝ :=
  t ^ 2 * (1 - t ^ 2) ^ 2 / ((1 + t ^ 2) * (1 + t ^ 3) ^ 2)

/-- Definitional unfolding of `hardyProb`. -/
theorem hardyProb_def (t : ℝ) :
    hardyProb t = t ^ 2 * (1 - t ^ 2) ^ 2 / ((1 + t ^ 2) * (1 + t ^ 3) ^ 2) := by rfl

/-- For `0 < t < 1`, the Hardy probability `p(t)` is strictly positive. -/
theorem hardyProb_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < hardyProb t := by
  rw [hardyProb_def]
  have ht2 : t ^ 2 < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
  have hnum : 0 < t ^ 2 * (1 - t ^ 2) ^ 2 :=
    mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos (by linarith))
  have hden : 0 < (1 + t ^ 2) * (1 + t ^ 3) ^ 2 := by positivity
  exact div_pos hnum hden

/-- Two-qubit Hardy correlation box `P_H(a_1, a_2 | x_1, x_2)` (Eq. `\label{Eq: Born}`). -/
def hardyBox (t : ℝ) : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
  quantumBehaviour (CStarMatrix.pureState (hardyState t)) (hardyObs t)

/-- Definitional unfolding of `hardyBox`. -/
theorem hardyBox_def (t : ℝ) :
    hardyBox t = quantumBehaviour (CStarMatrix.pureState (hardyState t)) (hardyObs t) := by rfl

private lemma isQuantumBehaviour_ulift.{u} {ι : Type*} {X A : ι → Type*} {d : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i)) :
    IsQuantumBehaviour.{u} (quantumBehaviour ρ M) := by
  let d' : ι → Type u := fun i ↦ ULift.{u} (d i)
  let e : (∀ i, d' i) ≃ ∀ i, d i := Equiv.piCongrRight fun _ ↦ Equiv.ulift
  let ρ' : CStarMatrix (∀ i, d' i) (∀ i, d' i) ℂ :=
    CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm ρ).submatrix e e)
  have hρ'_nonneg : 0 ≤ ρ' := by
    rw [CStarMatrix.nonneg_iff_posSemidef]
    exact (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).submatrix e
  have hρ'_tr : CStarMatrix.trace ρ' = 1 :=
    (Equiv.sum_comp e (fun w ↦ CStarMatrix.ofMatrix.symm ρ w w)).trans hρ.trace_eq_one
  let M' : ∀ i, X i → QuantumInformation.QuantumObservable (d' i) (A i) := fun i x ↦
    ⟨fun a ↦ CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (M i x a)).submatrix ULift.down ULift.down),
      fun a ↦ by
        dsimp only
        rw [CStarMatrix.nonneg_iff_posSemidef]
        exact (CStarMatrix.nonneg_iff_posSemidef.mp ((M i x).nonneg a)).submatrix ULift.down,
      by
        ext s r
        have h1 := congrArg (fun Z : CStarMatrix (d i) (d i) ℂ ↦ Z s.down r.down)
          (M i x).sum_eq_one
        rw [CStarMatrix.sum_apply, CStarMatrix.one_apply] at h1 ⊢
        by_cases hsr : s = r
        · subst hsr; simpa using h1
        · have hne : s.down ≠ r.down := fun h ↦ hsr (ULift.ext h)
          simpa [hsr, hne] using h1⟩
  refine (isQuantumBehaviour_iff.{u} _).mpr
    ⟨d', inferInstance, inferInstance, ρ', M',
      (CStarMatrix.isDensityMatrix_iff ρ').mpr ⟨hρ'_nonneg, hρ'_tr⟩, ?_⟩
  ext a x
  rw [quantumBehaviour_def, quantumBehaviour_def]
  congr 1
  have htrL : CStarMatrix.trace (ρ * piPOVMElement M a x) =
      ∑ u : ∀ i, d i, ∑ v : ∀ i, d i,
        CStarMatrix.ofMatrix.symm ρ u v * piPOVMElement M a x v u := rfl
  have htrR : CStarMatrix.trace (ρ' * piPOVMElement M' a x) =
      ∑ u : ∀ i, d' i, ∑ v : ∀ i, d' i,
        CStarMatrix.ofMatrix.symm ρ (e u) (e v) * piPOVMElement M' a x v u := rfl
  rw [htrL, htrR, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [piPOVMElement_apply, piPOVMElement_apply]
  rfl

/-- For every `t : ℝ`, `hardyBox t` is quantum-realizable (`hardyBox t ∈ 𝒬_2`). -/
theorem isQuantumBehaviour_hardyBox.{u} (t : ℝ) :
    IsQuantumBehaviour.{u} (hardyBox t) :=
  isQuantumBehaviour_ulift.{u} (isDensityMatrix_hardyState t) (hardyObs t)

private lemma cos_hardyAngle_zero {t : ℝ} (ht0 : 0 ≤ t) :
    Real.cos (hardyAngle t 0) = (t ^ 3 - 1) / (t ^ 3 + 1) := by
  have ht3_nonneg : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hden : 0 < t ^ 3 + 1 := by linarith
  simp only [hardyAngle, ↓reduceIte]
  exact Real.cos_arccos ((le_div_iff₀ hden).mpr (by linarith)) ((div_le_one hden).mpr (by linarith))

private lemma sin_hardyAngle_zero {t : ℝ} (ht0 : 0 ≤ t) :
    Real.sin (hardyAngle t 0) = 2 * t * Real.sqrt t / (t ^ 3 + 1) := by
  have ht3_nonneg : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hden : 0 < t ^ 3 + 1 := by linarith
  simp only [hardyAngle, ↓reduceIte, Real.sin_arccos]
  have hid : 1 - ((t ^ 3 - 1) / (t ^ 3 + 1)) ^ 2 = (2 * t * Real.sqrt t / (t ^ 3 + 1)) ^ 2 := by
    have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    field_simp [hden.ne']
    linear_combination -4 * t ^ 2 * hsqt
  rw [hid]
  exact Real.sqrt_sq (by positivity)

private lemma cos_hardyAngle_one {t : ℝ} (ht0 : 0 ≤ t) :
    Real.cos (hardyAngle t 1) = (t - 1) / (t + 1) := by
  have hden : 0 < t + 1 := by linarith
  simp only [hardyAngle, Fin.isValue, one_ne_zero, ↓reduceIte, Real.cos_neg]
  exact Real.cos_arccos ((le_div_iff₀ hden).mpr (by linarith)) ((div_le_one hden).mpr (by linarith))

private lemma sin_hardyAngle_one {t : ℝ} (ht0 : 0 ≤ t) :
    Real.sin (hardyAngle t 1) = -(2 * Real.sqrt t / (t + 1)) := by
  have hden : 0 < t + 1 := by linarith
  simp only [hardyAngle, Fin.isValue, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.sin_arccos]
  congr 1
  have hid : 1 - ((t - 1) / (t + 1)) ^ 2 = (2 * Real.sqrt t / (t + 1)) ^ 2 := by
    have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    field_simp [hden.ne']
    linear_combination -4 * hsqt
  rw [hid]
  exact Real.sqrt_sq (by positivity)

private lemma hardyBox_eval (t : ℝ) (a₁ a₂ x₁ x₂ : Fin 2) :
    hardyBox t ![a₁, a₂] ![x₁, x₂] =
      let ε₁ : ℝ := if a₁ = 0 then 1 else -1
      let ε₂ : ℝ := if a₂ = 0 then 1 else -1
      let c₁ : ℝ := Real.cos (hardyAngle t x₁)
      let s₁ : ℝ := Real.sin (hardyAngle t x₁)
      let c₂ : ℝ := Real.cos (hardyAngle t x₂)
      let s₂ : ℝ := Real.sin (hardyAngle t x₂)
      ((1 + ε₁ * c₁) * (1 + ε₂ * c₂) - 2 * t * (ε₁ * s₁) * (ε₂ * s₂) +
        t ^ 2 * (1 - ε₁ * c₁) * (1 - ε₂ * c₂)) / (4 * (1 + t ^ 2)) := by
  rw [hardyBox_def, quantumBehaviour_def]
  have htr : CStarMatrix.trace
      (CStarMatrix.pureState (hardyState t) * piPOVMElement (hardyObs t) ![a₁, a₂] ![x₁, x₂]) =
      ∑ u : Fin 2 → Fin 2, ∑ v : Fin 2 → Fin 2,
        CStarMatrix.pureState (hardyState t) u v *
          piPOVMElement (hardyObs t) ![a₁, a₂] ![x₁, x₂] v u := rfl
  rw [htr]
  simp_rw [sum_pi_fin_two_fin_two]
  simp only [CStarMatrix.pureState_apply, hardyState_zero_zero, hardyState_zero_one,
    hardyState_one_zero, hardyState_one_one, star_zero, mul_zero, zero_mul, add_zero,
    piPOVMElement_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hardyObs, Fin.isValue, ↓reduceIte, one_ne_zero,
    hardyObs₁_apply, hardyObs₂_apply]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hneg1 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  fin_cases a₁ <;> fin_cases a₂ <;>
    (simp only [hardyOperator₁, hardyOperator₂, pauliZMatrix, pauliXMatrix,
      CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.one_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hhalf, hneg1]
     simp only [← Complex.ofReal_one, ← Complex.ofReal_zero,
       ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
     have hden : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
     field_simp [hden]
     rw [hsq]
     ring)

/-- `P_H(0, 1 | 0, 1) = 0` (Section 4, line 285). -/
theorem hardyBox_zero_one {t : ℝ} (ht0 : 0 ≤ t) :
    hardyBox t ![0, 1] ![0, 1] = 0 := by
  rw [hardyBox_eval]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, cos_hardyAngle_zero ht0,
    sin_hardyAngle_zero ht0, cos_hardyAngle_one ht0, sin_hardyAngle_one ht0]
  have h1 : t + 1 ≠ 0 := by linarith
  have h2 : t ^ 3 + 1 ≠ 0 := by linarith [pow_nonneg ht0 3]
  have h3 : 1 + t ^ 2 ≠ 0 := by positivity
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  field_simp [h1, h2, h3]
  rw [hsqt]; ring

/-- `P_H(1, 0 | 1, 0) = 0` (Section 4, line 285). -/
theorem hardyBox_one_zero {t : ℝ} (ht0 : 0 ≤ t) :
    hardyBox t ![1, 0] ![1, 0] = 0 := by
  rw [hardyBox_eval]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, cos_hardyAngle_zero ht0,
    sin_hardyAngle_zero ht0, cos_hardyAngle_one ht0, sin_hardyAngle_one ht0]
  have h1 : t + 1 ≠ 0 := by linarith
  have h2 : t ^ 3 + 1 ≠ 0 := by linarith [pow_nonneg ht0 3]
  have h3 : 1 + t ^ 2 ≠ 0 := by positivity
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  field_simp [h1, h2, h3]
  rw [hsqt]; ring

/-- `P_H(0, 0 | 1, 1) = 0` (Section 4, line 285). -/
theorem hardyBox_one_one {t : ℝ} (ht0 : 0 ≤ t) :
    hardyBox t ![0, 0] ![1, 1] = 0 := by
  rw [hardyBox_eval]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, cos_hardyAngle_one ht0, sin_hardyAngle_one ht0]
  have h1 : t + 1 ≠ 0 := by linarith
  have h3 : 1 + t ^ 2 ≠ 0 := by positivity
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  field_simp [h1, h3]
  rw [hsqt]; ring

/-- `P_H(0, 0 | 0, 0) = p(t) = t^2 (1 - t^2)^2 / ((1 + t^2)(1 + t^3)^2)`
(Section 4, line 285). -/
theorem hardyBox_zero_zero {t : ℝ} (ht0 : 0 ≤ t) :
    hardyBox t ![0, 0] ![0, 0] = hardyProb t := by
  rw [hardyBox_eval, hardyProb_def]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, cos_hardyAngle_zero ht0, sin_hardyAngle_zero ht0]
  have h2 : t ^ 3 + 1 ≠ 0 := by linarith [pow_nonneg ht0 3]
  have h3 : 1 + t ^ 2 ≠ 0 := by positivity
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  field_simp [h2, h3]
  rw [hsqt]; ring

end HardyCorrelations

/-! ### 4. Two-party Clauser–Horne / Hardy functional `I(P) ≤ 0` on `ℒ_2` -/

section HardyFunctional

/-- Two-party Clauser–Horne (CH) / Hardy functional
`I(P) = P(00|00) - P(01|01) - P(10|10) - P(00|11)` (Section 4, line 287 & Eq. `\label{CH_func}`). -/
def hardyFunctional (P : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  P ![0, 0] ![0, 0] - P ![0, 1] ![0, 1] - P ![1, 0] ![1, 0] - P ![0, 0] ![1, 1]

/-- Definitional unfolding of `hardyFunctional`. -/
theorem hardyFunctional_def (P : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) :
    hardyFunctional P =
      P ![0, 0] ![0, 0] - P ![0, 1] ![0, 1] - P ![1, 0] ![1, 0] - P ![0, 0] ![1, 1] := by rfl

private lemma hardyFunctional_detBehaviour_le_zero
    (f : ∀ _ : Fin 2, Fin 2 → Fin 2) :
    hardyFunctional (detBehaviour f) ≤ 0 := by
  have hfin : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
  have hdet : ∀ (a₀ a₁ x₀ x₁ : Fin 2),
      detBehaviour f ![a₀, a₁] ![x₀, x₁] =
        if f 0 x₀ = a₀ ∧ f 1 x₁ = a₁ then (1 : ℝ) else 0 := by
    intro a₀ a₁ x₀ x₁
    rw [detBehaviour_def]
    have hiff : (![a₀, a₁] : Fin 2 → Fin 2) = (fun i ↦ f i (![x₀, x₁] i)) ↔
        f 0 x₀ = a₀ ∧ f 1 x₁ = a₁ := by
      constructor
      · intro h
        exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩
      · rintro ⟨h0, h1⟩
        ext i; fin_cases i <;> simp [h0, h1]
    by_cases hc : f 0 x₀ = a₀ ∧ f 1 x₁ = a₁
    · simp [hiff.mpr hc, hc]
    · simp [mt hiff.mp hc, hc]
  rw [hardyFunctional_def, hdet, hdet, hdet, hdet]
  rcases hfin (f 0 0) with ha | ha <;> rcases hfin (f 0 1) with hb | hb <;>
    rcases hfin (f 1 0) with hc | hc <;> rcases hfin (f 1 1) with hd | hd <;>
    simp [ha, hb, hc, hd]

/-- Every bipartite local behaviour `P_L ∈ ℒ_2` satisfies the Clauser–Horne / Hardy inequality
`I(P_L) ≤ 0` (Section 4, line 287). -/
theorem hardyFunctional_le_zero_of_isLocal
    {P : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)} (hP : IsLocal P) :
    hardyFunctional P ≤ 0 := by
  obtain ⟨m, q, f, hq, _, rfl⟩ := (isLocal_iff P).mp hP
  have haff : hardyFunctional (fun a x ↦ ∑ l, q l * detBehaviour (f l) a x) =
      ∑ l, q l * hardyFunctional (detBehaviour (f l)) := by
    simp_rw [hardyFunctional_def, mul_sub, Finset.sum_sub_distrib]
  rw [haff]
  exact Finset.sum_nonpos fun l _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hq l) (hardyFunctional_detBehaviour_le_zero (f l))

/-- For `0 ≤ t`, the Hardy correlation box evaluates on the CH functional to
`I(P_H) = p(t)` (Section 4, line 289). -/
theorem hardyFunctional_hardyBox {t : ℝ} (ht0 : 0 ≤ t) :
    hardyFunctional (hardyBox t) = hardyProb t := by
  rw [hardyFunctional_def, hardyBox_zero_zero ht0, hardyBox_zero_one ht0,
    hardyBox_one_zero ht0, hardyBox_one_one ht0]
  ring

/-- For `0 < t < 1`, `hardyBox t` is Bell nonlocal (`¬ IsLocal (hardyBox t)`). -/
theorem not_isLocal_hardyBox {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ IsLocal (hardyBox t) := by
  intro hloc
  have hle := hardyFunctional_le_zero_of_isLocal hloc
  rw [hardyFunctional_hardyBox ht0.le] at hle
  linarith [hardyProb_pos ht0 ht1]

end HardyFunctional

end Papers.arxiv_2609_07380
