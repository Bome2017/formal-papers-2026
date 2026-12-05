module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Papers.arxiv_2607_07572.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.Clifford
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.Pauli
import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_07572.LowerBounds
import Papers.arxiv_2607_07572.QuantumChernoff
import Papers.arxiv_2607_07572.TheoremLowerBound

/-!
# Quadratic Decay of `Λ_C(α)` and `Ω(1 / ε^2)` Sample Complexity (Proposition 7)

This module formalizes Proposition 7 (`Proposition_7`, `main.tex:365-380`, Appendix D
`main.tex:762-913`) of `arXiv:2607.07572`.

## Main definitions

* `ketPlusY`, `prop7Domain`, `prop7Class`: the four-state domain `{|0⟩, |+⟩, |+y⟩, |1⟩}` and
  concept class `{{|+⟩, |1⟩}, {|+y⟩, |1⟩}}`.

## Main results

* `proposition_quadratic_lambda`: **Proposition 7** (`Proposition_7`, `main.tex:365-375`),
  showing `prop7Class` is quantum PAC-learnable, satisfies `Λ_C(α) ≤ α^2` for `0 ≤ α < 1`,
  and requires `Ω(ln(1 / δ) / ε^2)` samples.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-- The `+1` eigenstate `|+y⟩ = (1 / √2)(|0⟩ + i |1⟩)` of Pauli `Y`. -/
noncomputable def ketPlusY : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem norm_ketPlusY : ‖ketPlusY‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_bool]
  simp only [ketPlusY, ite_true, Bool.false_eq_true, ite_false, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The four-state domain `{|0⟩, |+⟩, |+y⟩, |1⟩} ⊂ ℂ²` of Proposition 7 (`main.tex:776`). -/
noncomputable def prop7Domain : Set (EuclideanSpace ℂ Bool) :=
  {ketBool false, ketPlus, ketPlusY, ketBool true}

theorem prop7Domain_norm : ∀ ψ ∈ prop7Domain, ‖ψ‖ = 1 := by
  rintro ψ (rfl | rfl | rfl | rfl)
  · exact norm_ketBool false
  · exact norm_ketPlus
  · exact norm_ketPlusY
  · exact norm_ketBool true

/-- First concept `c₁ = {|+⟩, |1⟩}` of Proposition 7 (`main.tex:776`). -/
noncomputable def prop7Concept1 : prop7Domain → Bool :=
  fun x => decide (x.1 = ketPlus ∨ x.1 = ketBool true)

/-- Second concept `c₂ = {|+y⟩, |1⟩}` of Proposition 7 (`main.tex:776`). -/
noncomputable def prop7Concept2 : prop7Domain → Bool :=
  fun x => decide (x.1 = ketPlusY ∨ x.1 = ketBool true)

/-- The two-concept class `C = {c₁, c₂}` of Proposition 7 (`main.tex:776`). -/
noncomputable def prop7Class : ConceptClass prop7Domain Bool := {prop7Concept1, prop7Concept2}

private theorem prop7_states_ne :
    ketBool false ≠ ketPlus ∧ ketBool false ≠ ketPlusY ∧ ketBool false ≠ ketBool true ∧
    ketPlus ≠ ketPlusY ∧ ketPlus ≠ ketBool true ∧ ketPlusY ≠ ketBool true := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ketBool_false_ne_true, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp true).re) h
    simp [ketBool_apply, ketPlus_apply] at this; linarith
  · intro h; have := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp true).im) h
    simp [ketBool_apply, ketPlusY] at this; linarith
  · intro h; have := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp true).re) h
    simp [ketPlus_apply, ketPlusY] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp false).re) h
    simp [ketPlus_apply, ketBool_apply] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp false).re) h
    simp [ketPlusY, ketBool_apply] at this

private theorem inv_sqrt_two_mul_self :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem pureState_ketBool_false_pauli :
    pureState (ketBool false) = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + pauliZ) := by
  ext i j; cases i <;> cases j <;>
    simp [pauliZ_apply, Complex.real_smul]; norm_num

private theorem pureState_ketBool_true_pauli :
    pureState (ketBool true) = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) - pauliZ) := by
  ext i j; cases i <;> cases j <;>
    simp [pauliZ_apply, Complex.real_smul]; norm_num

private theorem pureState_ketPlus_pauli :
    pureState ketPlus = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + pauliX) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  ext i j; cases i <;> cases j <;>
    simp [pureState_apply, ketPlus_apply, pauliX_apply, Complex.real_smul, hsq]

private theorem pureState_ketPlusY_pauli :
    pureState ketPlusY = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + pauliY) := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ext i j
  cases i <;> cases j <;>
    simp only [pureState_apply, ketPlusY, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, pauliY_apply, Complex.real_smul, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      one_div]
  · linear_combination hsq
  · linear_combination -Complex.I * hsq
  · linear_combination Complex.I * hsq
  · linear_combination
      (-Complex.I * Complex.I) * hsq + (-(((2 : ℝ)⁻¹ : ℝ) : ℂ)) * Complex.I_sq

private theorem pauli_anticomm_YZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply, pauliY_apply, pauliZ_apply]

private theorem pauli_traces :
    pauliX.trace = 0 ∧ pauliY.trace = 0 ∧ pauliZ.trace = 0 ∧
    (pauliY * pauliX).trace = 0 ∧ (pauliY * pauliZ).trace = 0 ∧ (pauliZ * pauliX).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.trace, Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply]

private theorem prop7_bloch_chernoff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (D : FinDist prop7Domain),
      D.conceptDist prop7Concept1 prop7Concept2 = β ∧
      quantumChernoffDist (exampleState D prop7Concept1) (exampleState D prop7Concept2) ≤
        ENNReal.ofReal (β ^ 2) := by
  classical
  let x0 : prop7Domain := ⟨ketBool false, Or.inl rfl⟩
  let xp : prop7Domain := ⟨ketPlus, Or.inr (Or.inl rfl)⟩
  let xy : prop7Domain := ⟨ketPlusY, Or.inr (Or.inr (Or.inl rfl))⟩
  let x1 : prop7Domain := ⟨ketBool true, Or.inr (Or.inr (Or.inr rfl))⟩
  let W : Finset prop7Domain := {x0, xp, xy, x1}
  let w : prop7Domain → ℝ := fun x => if x = x0 ∨ x = x1 then (1 - β) / 2 else β / 2
  obtain ⟨h0p, h0y, h01, hpy, hp1, hy1⟩ := prop7_states_ne
  have hx0p : x0 ≠ xp := fun h => h0p (congrArg Subtype.val h)
  have hx0y : x0 ≠ xy := fun h => h0y (congrArg Subtype.val h)
  have hx01 : x0 ≠ x1 := fun h => h01 (congrArg Subtype.val h)
  have hxpy : xp ≠ xy := fun h => hpy (congrArg Subtype.val h)
  have hxp1 : xp ≠ x1 := fun h => hp1 (congrArg Subtype.val h)
  have hxy1 : xy ≠ x1 := fun h => hy1 (congrArg Subtype.val h)
  have hw_nn : ∀ x ∈ W, 0 ≤ w x := fun x _ => by dsimp only [w]; split_ifs <;> linarith
  have hw_sum : ∑ x ∈ W, w x = 1 := by
    simp only [W, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hx0p, hx0y, hx01,
      hxpy, or_self, not_false_eq_true, Finset.sum_singleton, w, hx0p.symm, hx0y.symm, hxp1,
      hxy1, true_or, or_true, ite_true, ite_false]
    ring
  let D : FinDist prop7Domain := FinDist.ofFinsetWeights W w hw_nn hw_sum
  have hsupp : D.supp ⊆ W := FinDist.ofFinsetWeights_supp_subset _ _
  have hprob : ∀ x ∈ W, D.prob x = w x := fun x hx => by
    dsimp only [D]; rw [FinDist.ofFinsetWeights_prob, ite_eq_left hx]
  have hc1_vals : prop7Concept1 x0 = false ∧ prop7Concept1 xp = true ∧
      prop7Concept1 xy = false ∧ prop7Concept1 x1 = true := by
    simp [prop7Concept1, x0, xp, xy, x1, h0p, h01, hpy.symm, hy1]
  have hc2_vals : prop7Concept2 x0 = false ∧ prop7Concept2 xp = false ∧
      prop7Concept2 xy = true ∧ prop7Concept2 x1 = true := by
    simp [prop7Concept2, x0, xp, xy, x1, h0y, h01, hpy, hp1]
  have hdist : D.conceptDist prop7Concept1 prop7Concept2 = β := by
    rw [D.conceptDist_eq_sum_of_subset hsupp]
    simp only [W, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hx0p, hx0y, hx01,
      hxpy, hxp1, hxy1, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hprob x0 (by simp [W]), hprob xp (by simp [W]), hprob xy (by simp [W]),
      hprob x1 (by simp [W]), hc1_vals.1, hc1_vals.2.1, hc1_vals.2.2.1, hc1_vals.2.2.2,
      hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]
    simp [w, hx0p.symm, hx0y.symm, hxp1, hxy1]
  refine ⟨D, hdist, ?_⟩
  let A : Matrix Bool Bool ℂ := (1 - β) • pureState (ketBool false) + β • pureState ketPlusY
  let B : Matrix Bool Bool ℂ := (1 - β) • pureState (ketBool false) + β • pureState ketPlus
  let A' : Matrix Bool Bool ℂ := β • pureState ketPlus + (1 - β) • pureState (ketBool true)
  let B' : Matrix Bool Bool ℂ := β • pureState ketPlusY + (1 - β) • pureState (ketBool true)
  have hA_pauli : A = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + β • pauliY + (1 - β) • pauliZ) := by
    simp only [A, pureState_ketBool_false_pauli, pureState_ketPlusY_pauli]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  have hB_pauli : B = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + β • pauliX + (1 - β) • pauliZ) := by
    simp only [B, pureState_ketBool_false_pauli, pureState_ketPlus_pauli]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  have hA'_pauli :
      A' = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + β • pauliX - (1 - β) • pauliZ) := by
    simp only [A', pureState_ketBool_true_pauli, pureState_ketPlus_pauli]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hB'_pauli :
      B' = (1 / 2 : ℝ) • ((1 : Matrix Bool Bool ℂ) + β • pauliY - (1 - β) • pauliZ) := by
    simp only [B', pureState_ketBool_true_pauli, pureState_ketPlusY_pauli]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hA_psd : A.PosSemidef :=
    ((posSemidef_pureState _).smul (by linarith)).add ((posSemidef_pureState _).smul hβ0.le)
  have hB_psd : B.PosSemidef :=
    ((posSemidef_pureState _).smul (by linarith)).add ((posSemidef_pureState _).smul hβ0.le)
  have hA'_psd : A'.PosSemidef :=
    ((posSemidef_pureState _).smul hβ0.le).add ((posSemidef_pureState _).smul (by linarith))
  have hB'_psd : B'.PosSemidef :=
    ((posSemidef_pureState _).smul hβ0.le).add ((posSemidef_pureState _).smul (by linarith))
  have hσ₁ : exampleState D prop7Concept1 =
      ((1 / 2 : ℝ) • A) ⊗ₖ pureState (ketBool false) +
      ((1 / 2 : ℝ) • A') ⊗ₖ pureState (ketBool true) := by
    rw [exampleState_eq_sum_of_subset D hsupp prop7Concept1]
    simp only [W, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hx0p, hx0y, hx01,
      hxpy, hxp1, hxy1, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hprob x0 (by simp [W]), hprob xp (by simp [W]), hprob xy (by simp [W]),
      hprob x1 (by simp [W]), hc1_vals.1, hc1_vals.2.1, hc1_vals.2.2.1, hc1_vals.2.2.2]
    simp only [w, hx0p.symm, hx0y.symm, hxp1, hxy1, true_or, or_true, false_or, ite_true, ite_false]
    ext ⟨i, b⟩ ⟨j, b'⟩
    simp only [A, A', Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Complex.real_smul, x0, xp, xy, x1]
    push_cast; ring
  have hσ₂ : exampleState D prop7Concept2 =
      ((1 / 2 : ℝ) • B) ⊗ₖ pureState (ketBool false) +
      ((1 / 2 : ℝ) • B') ⊗ₖ pureState (ketBool true) := by
    rw [exampleState_eq_sum_of_subset D hsupp prop7Concept2]
    simp only [W, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hx0p, hx0y, hx01,
      hxpy, hxp1, hxy1, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hprob x0 (by simp [W]), hprob xp (by simp [W]), hprob xy (by simp [W]),
      hprob x1 (by simp [W]), hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]
    simp only [w, hx0p.symm, hx0y.symm, hxp1, hxy1, true_or, or_true, false_or, ite_true, ite_false]
    ext ⟨i, b⟩ ⟨j, b'⟩
    simp only [B, B', Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Complex.real_smul, x0, xp, xy, x1]
    push_cast; ring
  -- Unitary `U = (1 / √2) (X + Y)` maps `(A, B) ↦ (A', B')`.
  let U : Matrix Bool Bool ℂ := (1 / Real.sqrt 2 : ℝ) • (pauliX + pauliY)
  have hUh : Uᴴ = U := by
    dsimp only [U]
    rw [conjTranspose_smul, conjTranspose_add, pauliX_isHermitian.eq, pauliY_isHermitian.eq]
    simp
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hU_mem : U ∈ unitaryGroup Bool ℂ := by
    rw [mem_unitaryGroup_iff']
    change Uᴴ * U = 1
    rw [hUh]
    ext i j
    cases i <;> cases j <;>
      simp [U, Matrix.mul_apply, pauliX_apply, pauliY_apply, Complex.real_smul]
    · ring_nf; rw [hsq, Complex.I_sq]; norm_num
    · ring_nf; rw [hsq, Complex.I_sq]; norm_num
  have hUXU : U * pauliX * Uᴴ = pauliY := by
    rw [hUh]
    have h1 : (pauliX + pauliY) * pauliX * (pauliX + pauliY) = (2 : ℝ) • pauliY := by
      have hYX : pauliY * pauliX = -(pauliX * pauliY) := by
        ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply, pauliX_apply, pauliY_apply]
      calc
        (pauliX + pauliY) * pauliX * (pauliX + pauliY)
          = pauliX * pauliX * pauliX + pauliX * pauliX * pauliY +
            pauliY * pauliX * pauliX + pauliY * pauliX * pauliY := by noncomm_ring
        _ = pauliX + pauliY + pauliY + (-(pauliX * pauliY)) * pauliY := by
            rw [pauliX_mul_self, Matrix.one_mul, Matrix.one_mul,
              Matrix.mul_assoc pauliY pauliX pauliX, pauliX_mul_self, Matrix.mul_one, hYX]
        _ = (2 : ℝ) • pauliY := by
            rw [Matrix.neg_mul, Matrix.mul_assoc, pauliY_mul_self, Matrix.mul_one]
            ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              Complex.real_smul]; push_cast; ring
    dsimp only [U]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, h1,
      smul_smul]
    norm_num
  have hUYU : U * pauliY * Uᴴ = pauliX := by
    rw [hUh]
    have h1 : (pauliX + pauliY) * pauliY * (pauliX + pauliY) = (2 : ℝ) • pauliX := by
      have hYX : pauliY * pauliX = -(pauliX * pauliY) := by
        ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply, pauliX_apply, pauliY_apply]
      calc
        (pauliX + pauliY) * pauliY * (pauliX + pauliY)
          = pauliX * pauliY * pauliX + pauliX * pauliY * pauliY +
            pauliY * pauliY * pauliX + pauliY * pauliY * pauliY := by noncomm_ring
        _ = pauliX * (-(pauliX * pauliY)) + pauliX + pauliX + pauliY := by
            rw [Matrix.mul_assoc pauliX pauliY pauliX, hYX,
              Matrix.mul_assoc pauliX pauliY pauliY, pauliY_mul_self, Matrix.mul_one,
              Matrix.one_mul, Matrix.one_mul]
        _ = (2 : ℝ) • pauliX := by
            rw [Matrix.mul_neg, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]
            ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              Complex.real_smul]; push_cast; ring
    dsimp only [U]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, h1,
      smul_smul]
    norm_num
  have hUZU : U * pauliZ * Uᴴ = -pauliZ := by
    rw [hUh]
    have h1 : (pauliX + pauliY) * pauliZ * (pauliX + pauliY) = -(2 : ℝ) • pauliZ := by
      have hXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by rw [pauliZ_mul_pauliX, neg_neg]
      have hYX : pauliY * pauliX = -(pauliX * pauliY) := by
        ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply, pauliX_apply, pauliY_apply]
      have hsqXY : (pauliX + pauliY) * (pauliX + pauliY) = (2 : ℝ) • (1 : Matrix Bool Bool ℂ) := by
        calc
          (pauliX + pauliY) * (pauliX + pauliY)
            = pauliX * pauliX + pauliX * pauliY + pauliY * pauliX + pauliY * pauliY := by
              noncomm_ring
          _ = 1 + pauliX * pauliY + -(pauliX * pauliY) + 1 := by
              rw [pauliX_mul_self, pauliY_mul_self, hYX]
          _ = (2 : ℝ) • (1 : Matrix Bool Bool ℂ) := by
              ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
                Complex.real_smul]; push_cast; ring
      have hcomm : (pauliX + pauliY) * pauliZ = -(pauliZ * (pauliX + pauliY)) := by
        rw [Matrix.add_mul, Matrix.mul_add, hXZ, pauli_anticomm_YZ]; abel
      rw [hcomm, Matrix.neg_mul, Matrix.mul_assoc, hsqXY, Matrix.mul_smul, Matrix.mul_one]
      rw [neg_smul]
    dsimp only [U]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, h1]
    ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  have hUU1 : U * Uᴴ = 1 := by
    have h' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU_mem
    rw [hUh] at h' ⊢; exact h'
  have hUAU : U * A * Uᴴ = A' := by
    rw [hA_pauli, hA'_pauli]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      hUU1, hUYU, hUZU, smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast; ring
  have hUBU : U * B * Uᴴ = B' := by
    rw [hB_pauli, hB'_pauli]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      hUU1, hUXU, hUZU, smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast; ring
  -- Phase gate `S = diag(1, I)` maps `(Aᵀ, Bᵀ) ↦ (B, A)` so `f(s) = f(1 - s)`.
  let S : Matrix Bool Bool ℂ := diagonal fun b => if b then Complex.I else 1
  have hS_mem : S ∈ unitaryGroup Bool ℂ := by
    rw [mem_unitaryGroup_iff']
    change Sᴴ * S = 1
    ext i j; cases i <;> cases j <;> simp [S, Matrix.mul_apply, diagonal_apply]
  have hSAt : S * Aᵀ * Sᴴ = B := by
    rw [hA_pauli, hB_pauli]
    ext i j; cases i <;> cases j <;>
      simp [S, Matrix.mul_apply, diagonal_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
        Complex.real_smul]
    · ring_nf; rw [Complex.I_sq]; ring
    · ring_nf; rw [Complex.I_sq]; ring
    · ring_nf; rw [Complex.I_sq]; ring
  have hSBt : S * Bᵀ * Sᴴ = A := by
    rw [hA_pauli, hB_pauli]
    ext i j; cases i <;> cases j <;>
      simp [S, Matrix.mul_apply, diagonal_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
        Complex.real_smul]
    · ring
    · ring
    · ring_nf; rw [Complex.I_sq]; ring
  have hfs_eq : ∀ s : ℝ,
      (posPow (exampleState D prop7Concept1) s *
        posPow (exampleState D prop7Concept2) (1 - s)).trace.re =
      (posPow A s * posPow B (1 - s)).trace.re := by
    intro s
    have hA_h := (hA_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).isHermitian
    have hA'_h := (hA'_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).isHermitian
    have hB_h := (hB_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).isHermitian
    have hB'_h := (hB'_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).isHermitian
    rw [hσ₁, hσ₂, re_trace_posPow_block_kronecker hA_h hA'_h hB_h hB'_h s,
      posPow_smul_pos hA_psd (by norm_num) s, posPow_smul_pos hB_psd (by norm_num) (1 - s),
      posPow_smul_pos hA'_psd (by norm_num) s, posPow_smul_pos hB'_psd (by norm_num) (1 - s)]
    have hfg : (posPow A' s * posPow B' (1 - s)).trace.re =
        (posPow A s * posPow B (1 - s)).trace.re := by
      rw [← hUAU, ← hUBU, posPow_conj_unitary hA_psd.isHermitian hU_mem s,
        posPow_conj_unitary hB_psd.isHermitian hU_mem (1 - s)]
      have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU_mem
      have hmul : (U * posPow A s * Uᴴ) * (U * posPow B (1 - s) * Uᴴ) =
          U * (posPow A s * posPow B (1 - s)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re,
      smul_eq_mul, hfg]
    have hpow : (1 / 2 : ℝ) ^ (1 - s) * (1 / 2 : ℝ) ^ s = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
    rw [hpow]; ring
  have hfs_symm : ∀ s : ℝ,
      (posPow A (1 - s) * posPow B s).trace.re = (posPow A s * posPow B (1 - s)).trace.re := by
    intro s
    have hSS : Sᴴ * S = 1 := mem_unitaryGroup_iff'.mp hS_mem
    have h1 : (posPow A s * posPow B (1 - s)).trace =
        (posPow Aᵀ s * posPow Bᵀ (1 - s)).trace := by
      rw [posPow_transpose hA_psd.isHermitian s, posPow_transpose hB_psd.isHermitian (1 - s),
        ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
    have hAt_h : Aᵀ.IsHermitian := by
      rw [IsHermitian]; ext i j
      simpa [conjTranspose_apply, transpose_apply] using
        congrFun (congrFun hA_psd.isHermitian.eq j) i
    have hBt_h : Bᵀ.IsHermitian := by
      rw [IsHermitian]; ext i j
      simpa [conjTranspose_apply, transpose_apply] using
        congrFun (congrFun hB_psd.isHermitian.eq j) i
    have h2 : (posPow Aᵀ s * posPow Bᵀ (1 - s)).trace =
        (posPow B s * posPow A (1 - s)).trace := by
      rw [show posPow B s = posPow (S * Aᵀ * Sᴴ) s from congrArg (posPow · s) hSAt.symm,
        show posPow A (1 - s) = posPow (S * Bᵀ * Sᴴ) (1 - s) from
          congrArg (posPow · (1 - s)) hSBt.symm,
        posPow_conj_unitary hAt_h hS_mem s, posPow_conj_unitary hBt_h hS_mem (1 - s)]
      have hmul : (S * posPow Aᵀ s * Sᴴ) * (S * posPow Bᵀ (1 - s) * Sᴴ) =
          S * (posPow Aᵀ s * posPow Bᵀ (1 - s)) * Sᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Sᴴ S, hSS, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hSS, Matrix.one_mul]
    rw [← Matrix.trace_mul_comm, ← h2, ← h1]
  have hQ_ge_half : (posPow A (1 / 2) * posPow B (1 / 2)).trace.re ≤
      quantumChernoffOverlap (exampleState D prop7Concept1) (exampleState D prop7Concept2) := by
    refine le_quantumChernoffOverlap fun s _ => ?_
    rw [hfs_eq s]
    have havg := re_trace_posPow_half_le_avg hA_psd.isHermitian hB_psd.isHermitian s
    rw [hfs_symm s] at havg
    linarith
  -- Compute explicit square roots `R_A = √A` and `R_B = √B`.
  let w0 : ℝ := Real.sqrt (β ^ 2 + (1 - β) ^ 2)
  let t0 : ℝ := Real.sqrt (2 * β * (1 - β))
  have hw0_pos : 0 < w0 := Real.sqrt_pos.mpr (by nlinarith)
  have ht0_nn : 0 ≤ t0 := Real.sqrt_nonneg _
  have hw0_sq : w0 ^ 2 = β ^ 2 + (1 - β) ^ 2 := Real.sq_sqrt (by nlinarith)
  have ht0_sq : t0 ^ 2 = 2 * β * (1 - β) := Real.sq_sqrt (by nlinarith)
  have hwt1 : w0 ^ 2 + t0 ^ 2 = 1 := by linarith
  have ht0_le1 : t0 ≤ 1 := by nlinarith
  let a0 : ℝ := Real.sqrt (1 + t0) / 2
  let b0 : ℝ := Real.sqrt (1 - t0) / (2 * w0)
  have ha0_sq : a0 ^ 2 + (b0 * w0) ^ 2 = 1 / 2 := by
    have hbw : b0 * w0 = Real.sqrt (1 - t0) / 2 := by dsimp only [b0]; field_simp
    rw [hbw]; dsimp only [a0]
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have hab2 : 2 * a0 * b0 = 1 / 2 := by
    dsimp only [a0, b0]
    have hprod : Real.sqrt (1 + t0) * Real.sqrt (1 - t0) = w0 := by
      rw [← Real.sqrt_mul (by linarith), show (1 + t0) * (1 - t0) = w0 ^ 2 by linarith,
        Real.sqrt_sq hw0_pos.le]
    have h1 : 2 * (Real.sqrt (1 + t0) / 2) * (Real.sqrt (1 - t0) / (2 * w0)) =
        (Real.sqrt (1 + t0) * Real.sqrt (1 - t0)) / (2 * w0) := by ring
    rw [h1, hprod]; field_simp
  let PA : Matrix Bool Bool ℂ := β • pauliY + (1 - β) • pauliZ
  let PB : Matrix Bool Bool ℂ := β • pauliX + (1 - β) • pauliZ
  have hPA_h : PA.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      pauliY_isHermitian.eq, pauliZ_isHermitian.eq]
    simp [PA]
  have hPB_h : PB.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      pauliX_isHermitian.eq, pauliZ_isHermitian.eq]
    simp [PB]
  have hPA_sq : PA * PA = (w0 ^ 2) • (1 : Matrix Bool Bool ℂ) := by
    simp only [PA, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      pauliY_mul_self, pauliZ_mul_self, pauli_anticomm_YZ, hw0_sq]
    ext i j; simp [Complex.real_smul]; ring
  have hPB_sq : PB * PB = (w0 ^ 2) • (1 : Matrix Bool Bool ℂ) := by
    simp only [PB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      pauliX_mul_self, pauliZ_mul_self, pauliZ_mul_pauliX, hw0_sq]
    ext i j; simp [Complex.real_smul]; ring
  let RA : Matrix Bool Bool ℂ := a0 • (1 : Matrix Bool Bool ℂ) + b0 • PA
  let RB : Matrix Bool Bool ℂ := a0 • (1 : Matrix Bool Bool ℂ) + b0 • PB
  have hR_psd : ∀ (P : Matrix Bool Bool ℂ), P.IsHermitian →
      P * P = (w0 ^ 2) • (1 : Matrix Bool Bool ℂ) →
      (a0 • (1 : Matrix Bool Bool ℂ) + b0 • P).PosSemidef := fun P hPh hPsq => by
    have hdecomp : a0 • (1 : Matrix Bool Bool ℂ) + b0 • P =
        (a0 - b0 * w0) • (1 : Matrix Bool Bool ℂ) +
        (b0 / (2 * w0)) • ((w0 • (1 : Matrix Bool Bool ℂ) + P)ᴴ *
          (w0 • (1 : Matrix Bool Bool ℂ) + P)) := by
      have hhh : (w0 • (1 : Matrix Bool Bool ℂ) + P)ᴴ = w0 • (1 : Matrix Bool Bool ℂ) + P := by
        rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hPh.eq]; simp
      rw [hhh]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hPsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      have hwne : (w0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0_pos.ne'
      push_cast; field_simp; ring
    rw [hdecomp]
    have hsub_nn : 0 ≤ a0 - b0 * w0 := by
      have hbw : b0 * w0 = Real.sqrt (1 - t0) / 2 := by dsimp only [b0]; field_simp
      rw [hbw]; dsimp only [a0]
      have : Real.sqrt (1 - t0) ≤ Real.sqrt (1 + t0) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hcoeff_nn : 0 ≤ b0 / (2 * w0) := by dsimp only [b0]; positivity
    exact (Matrix.PosSemidef.one.smul hsub_nn).add
      ((posSemidef_conjTranspose_mul_self _).smul hcoeff_nn)
  have hRA_psd : RA.PosSemidef := hR_psd PA hPA_h hPA_sq
  have hRB_psd : RB.PosSemidef := hR_psd PB hPB_h hPB_sq
  have hRA_sq : RA * RA = A := by
    rw [hA_pauli]
    simp only [RA, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hPA_sq]
    ext i j
    simp only [PA, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    have h1 : ((a0 ^ 2 + (b0 * w0) ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [ha0_sq]; norm_num
    have h2 : ((2 * a0 * b0 : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [hab2]; norm_num
    push_cast at h1 h2 ⊢
    linear_combination h1 * (1 : Matrix Bool Bool ℂ) i j +
      h2 * ((β : ℂ) * pauliY i j + (1 - (β : ℂ)) * pauliZ i j)
  have hRB_sq : RB * RB = B := by
    rw [hB_pauli]
    simp only [RB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hPB_sq]
    ext i j
    simp only [PB, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    have h1 : ((a0 ^ 2 + (b0 * w0) ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [ha0_sq]; norm_num
    have h2 : ((2 * a0 * b0 : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [hab2]; norm_num
    push_cast at h1 h2 ⊢
    linear_combination h1 * (1 : Matrix Bool Bool ℂ) i j +
      h2 * ((β : ℂ) * pauliX i j + (1 - (β : ℂ)) * pauliZ i j)
  have hsqrtA : posPow A (1 / 2) = RA := by
    rw [posPow_half_eq_sqrt hA_psd]
    exact CFC.sqrt_unique hRA_sq hRA_psd.nonneg
  have hsqrtB : posPow B (1 / 2) = RB := by
    rw [posPow_half_eq_sqrt hB_psd]
    exact CFC.sqrt_unique hRB_sq hRB_psd.nonneg
  have htr_RARB : (RA * RB).trace.re = 1 - β ^ 2 / (2 * (1 + t0)) := by
    obtain ⟨hX0, hY0, hZ0, hYX0, hYZ0, hZX0⟩ := pauli_traces
    have htr1 : (1 : Matrix Bool Bool ℂ).trace = 2 := by simp [Matrix.trace]
    have htr_prod : (PA * PB).trace = ((2 * (1 - β) ^ 2 : ℝ) : ℂ) := by
      simp only [PA, PB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_smul, pauliZ_mul_self, htr1, hYX0, hYZ0, hZX0, smul_zero,
        add_zero, zero_add]
      simp [Complex.real_smul]; ring
    have htrPA : PA.trace = 0 := by simp [PA, trace_add, trace_smul, hY0, hZ0]
    have htrPB : PB.trace = 0 := by simp [PB, trace_add, trace_smul, hX0, hZ0]
    have htr : (RA * RB).trace.re = 2 * a0 ^ 2 + 2 * b0 ^ 2 * (1 - β) ^ 2 := by
      simp only [RA, RB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, trace_add, trace_smul, htr1, htrPA, htrPB, htr_prod,
        smul_zero, add_zero, zero_add, Complex.add_re, Complex.smul_re, Complex.ofReal_re,
        Complex.re_ofNat, smul_eq_mul]
      ring
    rw [htr]
    have ha0_2 : 2 * a0 ^ 2 = (1 + t0) / 2 := by
      dsimp only [a0]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    have hb0_2 : 2 * b0 ^ 2 = 1 / (2 * (1 + t0)) := by
      dsimp only [b0]
      rw [div_pow, Real.sq_sqrt (by linarith), mul_pow]
      have h1t : 1 - t0 ^ 2 = w0 ^ 2 := by linarith
      have hden : 0 < 1 + t0 := by linarith
      have hw2_ne : w0 ^ 2 ≠ 0 := (pow_pos hw0_pos 2).ne'
      field_simp
      linear_combination h1t
    rw [ha0_2, hb0_2]
    have hden : 0 < 1 + t0 := by linarith
    field_simp
    linear_combination ht0_sq
  have hQ_ge : 1 - β ^ 2 / 2 ≤
      quantumChernoffOverlap (exampleState D prop7Concept1) (exampleState D prop7Concept2) := by
    refine le_trans ?_ hQ_ge_half
    rw [hsqrtA, hsqrtB, htr_RARB]
    have hden1 : (2 : ℝ) ≤ 2 * (1 + t0) := by linarith
    have hfrac : β ^ 2 / (2 * (1 + t0)) ≤ β ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg β) (by norm_num) hden1
    linarith
  have hpos : 0 < 1 - β ^ 2 / 2 := by nlinarith only [hβ0, hβ1]
  rw [quantumChernoffDist_eq_negLog]
  refine (negLogENNReal_antitone hQ_ge).trans ?_
  rw [negLogENNReal_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have halg : (1 - β ^ 2 / 2)⁻¹ - 1 ≤ β ^ 2 := by
    have h2ne : 2 - β ^ 2 ≠ 0 := by nlinarith only [hβ0, hβ1]
    have hrew : (1 - β ^ 2 / 2)⁻¹ - 1 = (β ^ 2 / 2) / (1 - β ^ 2 / 2) := by
      field_simp [hpos.ne', h2ne]; ring
    rw [hrew, div_le_iff₀ hpos]
    have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
    nlinarith only [hβ2, sq_nonneg β]
  exact hlog.trans halg

private theorem prop7_lambda_le_sq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    lambdaFunc prop7Class α ≤ ENNReal.ofReal (α ^ 2) := by
  have hle_beta : ∀ β : ℝ, α < β → β < 1 → lambdaFunc prop7Class α ≤ ENNReal.ofReal (β ^ 2) := by
    intro β hαβ hβ1
    obtain ⟨D, hdist, hcq⟩ := prop7_bloch_chernoff (by linarith) hβ1
    exact (lambdaFunc_le (C := prop7Class) (α := α) (D := D) (D' := D) (Or.inl rfl) (Or.inr rfl)
      (by rw [D.minConceptDist_self, hdist]; exact hαβ) (by rw [D.tvDist_self]; linarith)).trans hcq
  by_contra hnot
  push Not at hnot
  have hfin : lambdaFunc prop7Class α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hle_beta ((α + 1) / 2) (by linarith) (by linarith))
  set L := (lambdaFunc prop7Class α).toReal
  have hL_gt : α ^ 2 < L := (ENNReal.ofReal_lt_iff_lt_toReal (sq_nonneg α) hfin).mp hnot
  let β := min ((α + 1) / 2) (α + (L - α ^ 2) / 4)
  have hαβ : α < β := lt_min (by linarith) (by linarith)
  have hβ1 : β < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hβ_le : β ≤ α + (L - α ^ 2) / 4 := min_le_right _ _
  have hle_L : L ≤ β ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_beta β hαβ hβ1)
    rwa [ENNReal.toReal_ofReal (sq_nonneg β)] at this
  have hβ_sq : β ^ 2 < L := by
    have h1 : β - α ≤ (L - α ^ 2) / 4 := by linarith
    have h2 : β + α < 2 := by linarith
    nlinarith
  linarith

private theorem prop7Class_isQuantumPACLearnable :
    IsQuantumPACLearnable prop7Domain_norm prop7Class := by
  classical
  -- Construct the single-copy projective `±1` observable `W = (1 / √2) ((-X + Y) ⊗ Z)`.
  let W : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    (1 / Real.sqrt 2 : ℝ) • ((-pauliX + pauliY) ⊗ₖ pauliZ)
  have hWh : Wᴴ = W := by
    dsimp only [W]
    rw [conjTranspose_smul, conjTranspose_kronecker, conjTranspose_add, conjTranspose_neg,
      pauliX_isHermitian.eq, pauliY_isHermitian.eq, pauliZ_isHermitian.eq]
    simp
  have hWsq : W * W = 1 := by
    have hXY : (-pauliX + pauliY) * (-pauliX + pauliY) = (2 : ℝ) • (1 : Matrix Bool Bool ℂ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        pauliX_mul_self, pauliY_mul_self, pauliX_mul_pauliY]
      ext i j; simp [Complex.real_smul]; ring
    dsimp only [W]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, ← mul_kronecker_mul,
      hXY, pauliZ_mul_self, Matrix.smul_kronecker, smul_smul, one_kronecker_one]
    norm_num
  let E_true : Matrix (Bool × Bool) (Bool × Bool) ℂ := (1 / 2 : ℝ) • (1 + W)
  let E_false : Matrix (Bool × Bool) (Bool × Bool) ℂ := (1 / 2 : ℝ) • (1 - W)
  have hEt_psd : E_true.PosSemidef := by
    have heq : E_true = (1 / 4 : ℝ) • ((1 + W)ᴴ * (1 + W)) := by
      rw [conjTranspose_add, conjTranspose_one, hWh]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hWsq, E_true]
      ext i j; simp [Complex.real_smul]; ring
    rw [heq]; exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have hEf_psd : E_false.PosSemidef := by
    have heq : E_false = (1 / 4 : ℝ) • ((1 - W)ᴴ * (1 - W)) := by
      rw [conjTranspose_sub, conjTranspose_one, hWh]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hWsq, E_false]
      ext i j; simp [Complex.real_smul]; ring
    rw [heq]; exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  let M₁ : POVM Bool (Bool × Bool) :=
    { effect := fun b => if b then E_true else E_false
      posSemidef := fun b => by cases b <;> [exact hEf_psd; exact hEt_psd]
      sum_effect := by
        rw [Fintype.sum_bool]
        ext i j; simp [E_true, E_false, Complex.real_smul]; ring }
  have htr_W_pure : ∀ (ψ : EuclideanSpace ℂ Bool) (b : Bool),
      (W * (pureState ψ ⊗ₖ pureState (ketBool b))).trace.re =
        (1 / Real.sqrt 2) * ((-pauliX + pauliY) * pureState ψ).trace.re *
          (if b then -1 else 1) := by
    intro ψ b
    have hZ : (pauliZ * pureState (ketBool b)).trace = if b then -1 else 1 := by
      cases b <;> simp [Matrix.trace, Matrix.mul_apply, pauliZ_apply, pureState_ketBool]
    dsimp only [W]
    rw [Matrix.smul_mul, ← mul_kronecker_mul, trace_smul, Matrix.trace_kronecker, hZ,
      Complex.smul_re, smul_eq_mul]
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, mul_neg, mul_one,
      Complex.neg_re]
  have htr_0 : ((-pauliX + pauliY) * pureState (ketBool false)).trace.re = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, pauliX_apply, pauliY_apply, pureState_ketBool]
  have htr_1 : ((-pauliX + pauliY) * pureState (ketBool true)).trace.re = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, pauliX_apply, pauliY_apply, pureState_ketBool]
  have htr_p : ((-pauliX + pauliY) * pureState ketPlus).trace.re = -1 := by
    obtain ⟨hX0, hY0, _, hYX0, _, _⟩ := pauli_traces
    rw [pureState_ketPlus_pauli, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul, Matrix.neg_mul, pauliX_mul_self, trace_smul, trace_add, trace_add,
      trace_add, trace_neg, trace_neg, hX0, hY0, hYX0]
    simp [Matrix.trace]
  have htr_y : ((-pauliX + pauliY) * pureState ketPlusY).trace.re = 1 := by
    obtain ⟨hX0, hY0, _, hYX0, _, _⟩ := pauli_traces
    have hXY0 : (pauliX * pauliY).trace = 0 := by rw [Matrix.trace_mul_comm, hYX0]
    rw [pureState_ketPlusY_pauli, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul, Matrix.neg_mul, pauliY_mul_self, trace_smul, trace_add, trace_add,
      trace_add, trace_neg, trace_neg, hX0, hY0, hXY0]
    simp [Matrix.trace]
  obtain ⟨h0p, h0y, h01, hpy, hp1, hy1⟩ := prop7_states_ne
  have hprob_c1 : ∀ D : FinDist prop7Domain,
      M₁.densityProb (exampleState D prop7Concept1) true =
        1 / 2 + D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2) := by
    intro D
    have hρ := isDensityMatrix_exampleState prop7Domain_norm D prop7Concept1
    have hE : M₁.densityProb (exampleState D prop7Concept1) true =
        (1 + (W * exampleState D prop7Concept1).trace.re) / 2 := by
      simp only [POVM.densityProb, M₁, ite_true, E_true, Matrix.smul_mul, Matrix.add_mul,
        Matrix.one_mul, trace_smul, trace_add, hρ.trace_eq_one, Complex.smul_re, Complex.add_re,
        Complex.one_re, smul_eq_mul]
      ring
    rw [hE]
    have hW_tr : (W * exampleState D prop7Concept1).trace.re =
        D.conceptDist prop7Concept1 prop7Concept2 / Real.sqrt 2 := by
      rw [exampleState_eq_sum_of_subset D le_rfl, Matrix.mul_sum, trace_sum,
        Complex.re_sum, D.conceptDist_eq_sum_of_subset le_rfl, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, htr_W_pure]
      rcases x.2 with hx | hx | hx | hx
      · rw [hx, htr_0]
        have h1 : prop7Concept1 x = false := by simp [prop7Concept1, hx, h0p, h01]
        have h2 : prop7Concept2 x = false := by simp [prop7Concept2, hx, h0y, h01]
        simp [h1, h2]
      · rw [hx, htr_p]
        have h1 : prop7Concept1 x = true := by simp [prop7Concept1, hx]
        have h2 : prop7Concept2 x = false := by simp [prop7Concept2, hx, hpy, hp1]
        simp [h1, h2]; ring
      · rw [hx, htr_y]
        have h1 : prop7Concept1 x = false := by simp [prop7Concept1, hx, hpy.symm, hy1]
        have h2 : prop7Concept2 x = true := by simp [prop7Concept2, hx]
        simp [h1, h2]; ring
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, htr_1]
        have h1 : prop7Concept1 x = true := by simp [prop7Concept1, hx]
        have h2 : prop7Concept2 x = true := by simp [prop7Concept2, hx]
        simp [h1, h2]
    rw [hW_tr]; ring
  have hprob_c2 : ∀ D : FinDist prop7Domain,
      M₁.densityProb (exampleState D prop7Concept2) true =
        1 / 2 - D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2) := by
    intro D
    have hρ := isDensityMatrix_exampleState prop7Domain_norm D prop7Concept2
    have hE : M₁.densityProb (exampleState D prop7Concept2) true =
        (1 + (W * exampleState D prop7Concept2).trace.re) / 2 := by
      simp only [POVM.densityProb, M₁, ite_true, E_true, Matrix.smul_mul, Matrix.add_mul,
        Matrix.one_mul, trace_smul, trace_add, hρ.trace_eq_one, Complex.smul_re, Complex.add_re,
        Complex.one_re, smul_eq_mul]
      ring
    rw [hE]
    have hW_tr : (W * exampleState D prop7Concept2).trace.re =
        -(D.conceptDist prop7Concept1 prop7Concept2 / Real.sqrt 2) := by
      rw [exampleState_eq_sum_of_subset D le_rfl, Matrix.mul_sum, trace_sum,
        Complex.re_sum, D.conceptDist_eq_sum_of_subset le_rfl, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, htr_W_pure]
      rcases x.2 with hx | hx | hx | hx
      · rw [hx, htr_0]
        have h1 : prop7Concept1 x = false := by simp [prop7Concept1, hx, h0p, h01]
        have h2 : prop7Concept2 x = false := by simp [prop7Concept2, hx, h0y, h01]
        simp [h1, h2]
      · rw [hx, htr_p]
        have h1 : prop7Concept1 x = true := by simp [prop7Concept1, hx]
        have h2 : prop7Concept2 x = false := by simp [prop7Concept2, hx, hpy, hp1]
        simp [h1, h2]; ring
      · rw [hx, htr_y]
        have h1 : prop7Concept1 x = false := by simp [prop7Concept1, hx, hpy.symm, hy1]
        have h2 : prop7Concept2 x = true := by simp [prop7Concept2, hx]
        simp [h1, h2]; ring
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, htr_1]
        have h1 : prop7Concept1 x = true := by simp [prop7Concept1, hx]
        have h2 : prop7Concept2 x = true := by simp [prop7Concept2, hx]
        simp [h1, h2]
    rw [hW_tr]; ring
  rw [isQuantumPACLearnable_iff]
  intro ε δ hε0 _ hδ0 hδ1
  let t : ℕ := max 1 ⌈4 * Real.log (1 / δ) / ε ^ 2⌉₊
  have ht_ge : 4 * Real.log (1 / δ) / ε ^ 2 ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨t, ?_⟩
  rw [isQuantumPACLearnerFor_iff]
  let Mt : POVM (Fin t → Bool) (Fin t → Bool × Bool) :=
    { effect := fun b u v => ∏ j : Fin t, M₁.effect (b j) (u j) (v j)
      posSemidef := fun b => by
        let F : Fin t → Matrix (Bool × Bool) (Bool × Bool) ℂ := fun j =>
          CFC.sqrt (M₁.effect (b j))
        have hFF : ∀ j, (F j)ᴴ * F j = M₁.effect (b j) := fun j => by
          have hpsd := M₁.posSemidef (b j)
          have hFh : (F j)ᴴ = F j := by
            have hpsdF := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (a := M₁.effect (b j)))
            simpa [F] using hpsdF.isHermitian.eq
          rw [hFh]; exact CFC.sqrt_mul_sqrt_self (M₁.effect (b j)) hpsd.nonneg
        let G : Matrix (Fin t → Bool × Bool) (Fin t → Bool × Bool) ℂ :=
          fun u v => ∏ j : Fin t, F j (u j) (v j)
        have hG : Gᴴ * G = fun u v => ∏ j : Fin t, M₁.effect (b j) (u j) (v j) := by
          ext u v
          rw [Matrix.mul_apply]
          have hterm : ∀ w : Fin t → Bool × Bool,
              Gᴴ u w * G w v = ∏ j : Fin t, ((F j)ᴴ (u j) (w j) * F j (w j) (v j)) := fun w => by
            rw [Matrix.conjTranspose_apply]
            dsimp only [G]
            rw [star_prod, ← Finset.prod_mul_distrib]
            simp only [Matrix.conjTranspose_apply]
          simp_rw [hterm]
          rw [(Fintype.prod_sum (fun (j : Fin t) (x : Bool × Bool) =>
            (F j)ᴴ (u j) x * F j x (v j))).symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Matrix.mul_apply, hFF j]
        rw [← hG]
        exact posSemidef_conjTranspose_mul_self G
      sum_effect := by
        ext u v
        have hsum : (∑ a : Fin t → Bool,
            (fun u v => ∏ j : Fin t, M₁.effect (a j) (u j) (v j) :
              Matrix (Fin t → Bool × Bool) (Fin t → Bool × Bool) ℂ)) u v =
            ∑ a : Fin t → Bool, ∏ j : Fin t, M₁.effect (a j) (u j) (v j) :=
          Matrix.sum_apply u v Finset.univ _
        refine hsum.trans ?_
        rw [(Fintype.prod_sum (fun (j : Fin t) (x : Bool) => M₁.effect x (u j) (v j))).symm]
        have hrow : ∀ j : Fin t, ∑ x : Bool, M₁.effect x (u j) (v j) =
            (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (u j) (v j) := fun j => by
          rw [← Matrix.sum_apply, M₁.sum_effect]
        simp_rw [hrow]
        by_cases huv : u = v
        · subst huv; simp
        · rw [Matrix.one_apply_ne huv]
          have hex : ∃ j : Fin t, u j ≠ v j := by
            by_contra hall; push Not at hall; exact huv (funext hall)
          obtain ⟨j, hj⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj) }
  let decode : (Fin t → Bool) → prop7Domain → Bool := fun b =>
    if ((t : ℝ) / 2) < ∑ j : Fin t, if b j then (1 : ℝ) else 0
    then prop7Concept1 else prop7Concept2
  refine ⟨QuantumLearner.ofPOVM Mt decode, fun D c hc => ?_⟩
  have hprod_prob : ∀ (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hρ : IsDensityMatrix ρ)
      (b : Fin t → Bool),
      Mt.densityProb (matrixTensorPower t ρ) b = ∏ j : Fin t, M₁.densityProb ρ (b j) := by
    intro ρ hρ b
    have htr : (Mt.effect b * matrixTensorPower t ρ).trace =
        ∏ j : Fin t, (M₁.effect (b j) * ρ).trace := by
      rw [Matrix.trace]
      have hdiag : ∀ u : Fin t → Bool × Bool,
          (Mt.effect b * matrixTensorPower t ρ) u u =
            ∏ j : Fin t, (M₁.effect (b j) * ρ) (u j) (u j) := fun u => by
        rw [Matrix.mul_apply]
        have hterm : ∀ w : Fin t → Bool × Bool,
            Mt.effect b u w * matrixTensorPower t ρ w u =
              ∏ j : Fin t, (M₁.effect (b j) (u j) (w j) * ρ (w j) (u j)) := fun w => by
          simp only [Mt, matrixTensorPower_apply, ← Finset.prod_mul_distrib]
        simp_rw [hterm]
        rw [(Fintype.prod_sum (fun (j : Fin t) (x : Bool × Bool) =>
          M₁.effect (b j) (u j) x * ρ x (u j))).symm]
        exact Finset.prod_congr rfl fun j _ => (Matrix.mul_apply ..).symm
      simp_rw [Matrix.diag_apply, hdiag]
      rw [(Fintype.prod_sum (fun (j : Fin t) (x : Bool × Bool) =>
        (M₁.effect (b j) * ρ) x x)).symm]
      rfl
    have hreal : ∀ j : Fin t,
        (M₁.effect (b j) * ρ).trace = ((M₁.densityProb ρ (b j) : ℝ) : ℂ) := fun j =>
      Complex.ext rfl
        (Complex.nonneg_iff.mp ((M₁.posSemidef (b j)).trace_mul_nonneg hρ.posSemidef)).2.symm
    change (Mt.effect b * matrixTensorPower t ρ).trace.re = _
    rw [htr]; simp_rw [hreal]; rw [← Complex.ofReal_prod, Complex.ofReal_re]
  let ρ := exampleState D c
  have hρ : IsDensityMatrix ρ := isDensityMatrix_exampleState prop7Domain_norm D c
  have hsum_M1 : ∑ a : Bool, ENNReal.ofReal (M₁.densityProb ρ a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => M₁.densityProb_nonneg hρ.posSemidef a),
      M₁.sum_densityProb ρ, hρ.trace_eq_one, Complex.one_re, ENNReal.ofReal_one]
  let pD : PMF Bool := PMF.ofFintype (fun a => ENNReal.ofReal (M₁.densityProb ρ a)) hsum_M1
  have hpD_toReal : ∀ a : Bool, (pD a).toReal = M₁.densityProb ρ a := fun a => by
    simp [pD, ENNReal.toReal_ofReal (M₁.densityProb_nonneg hρ.posSemidef a)]
  have hprob_eq_pi : ∀ S : Set (Fin t → Bool),
      ((QuantumLearner.ofPOVM Mt decode).prob (matrixTensorPower t ρ)
          (isDensityMatrix_matrixTensorPower t hρ) S).toReal =
        ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure S).toReal := fun S => by
    refine (QuantumLearner.ofPOVM_prob_toReal Mt decode
      (isDensityMatrix_matrixTensorPower t hρ) S).trans ?_
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun b _ => by
        rw [Set.indicator_apply]; split_ifs
        · exact (Cslib.Probability.PMF.pi fun _ : Fin t => pD).apply_ne_top b
        · exact ENNReal.zero_ne_top)]
    have hsum_fin : ∑ b ∈ S.toFinite.toFinset, Mt.densityProb (matrixTensorPower t ρ) b =
        ∑ b : Fin t → Bool, if b ∈ S then Mt.densityProb (matrixTensorPower t ρ) b else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext b; simp) fun _ _ => rfl
    rw [hsum_fin]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Set.indicator_apply]
    split_ifs
    · rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, hprod_prob ρ hρ b]
      exact Finset.prod_congr rfl fun j _ => (hpD_toReal (b j)).symm
    · simp
  refine (hprob_eq_pi {b : Fin t → Bool | ε < D.conceptDist (decode b) c}).trans_le ?_
  by_cases hdist_le : D.conceptDist prop7Concept1 prop7Concept2 ≤ ε
  · have hempty : {b : Fin t → Bool | ε < D.conceptDist (decode b) c} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rcases hc with rfl | rfl <;> dsimp only [decode] <;> split_ifs
      · rw [D.conceptDist_self]; exact hε0.le
      · rw [D.conceptDist_comm]; exact hdist_le
      · exact hdist_le
      · rw [D.conceptDist_self]; exact hε0.le
    rw [hempty]; simp [hδ0.le]
  · push Not at hdist_le
    have hexp_δ : Real.exp (-2 * (Fintype.card (Fin t) : ℝ) * (ε / (2 * Real.sqrt 2)) ^ 2) ≤ δ := by
      have hsq : (ε / (2 * Real.sqrt 2)) ^ 2 = ε ^ 2 / 8 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [Fintype.card_fin, hsq]
      have hle_exp : -2 * (t : ℝ) * (ε ^ 2 / 8) ≤ -Real.log (1 / δ) := by
        have h1 : 4 * Real.log (1 / δ) ≤ (t : ℝ) * ε ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hε0)).mp ht_ge
        linarith
      calc
        Real.exp (-2 * (t : ℝ) * (ε ^ 2 / 8)) ≤ Real.exp (-Real.log (1 / δ)) :=
          Real.exp_le_exp.mpr hle_exp
        _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hγ_nn : 0 ≤ ε / (2 * Real.sqrt 2) := by positivity
    rcases hc with rfl | rfl
    · let sc : Fin t → Bool → ℝ := fun _ a => if a then 1 else 0
      have hsc_bnd : ∀ i a, a ∈ pD.support → sc i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ => by
        cases a <;> simp [sc]
      have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
        (fun _ : Fin t => pD) sc hsc_bnd hγ_nn
      have hmean : ∑ i : Fin t, ∑ a : Bool, (pD a).toReal * sc i a =
          (t : ℝ) * (1 / 2 + D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2)) := by
        simp only [Fintype.sum_bool, sc, ite_true, Bool.false_eq_true, ite_false, mul_one,
          mul_zero, add_zero, hpD_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ρ, hprob_c1]
      have hsub_ev : {b : Fin t → Bool | ε < D.conceptDist (decode b) prop7Concept1} ⊆
          {b : Fin t → Bool | ∑ i : Fin t, sc i (b i) ≤
            (∑ i : Fin t, ∑ a : Bool, (pD a).toReal * sc i a) -
              (Fintype.card (Fin t) : ℝ) * (ε / (2 * Real.sqrt 2))} := by
        intro b hb
        simp only [Set.mem_ofPred_eq] at hb ⊢
        have hnotgt : ¬ ((t : ℝ) / 2 < ∑ j : Fin t, if b j then (1 : ℝ) else 0) := by
          intro hgt
          have hdec : decode b = prop7Concept1 := by dsimp only [decode]; rw [ite_eq_left hgt]
          rw [hdec, D.conceptDist_self] at hb; linarith
        have hle_half : ∑ i : Fin t, sc i (b i) ≤ (t : ℝ) / 2 := not_lt.mp hnotgt
        rw [hmean, Fintype.card_fin]
        have hdiff : ε / (2 * Real.sqrt 2) ≤
            D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2) :=
          div_le_div_of_nonneg_right hdist_le.le (by positivity)
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      have hmono : ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure
            {b : Fin t → Bool | ε < D.conceptDist (decode b) prop7Concept1}).toReal ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure
            {b : Fin t → Bool | ∑ i : Fin t, sc i (b i) ≤
              (∑ i : Fin t, ∑ a : Bool, (pD a).toReal * sc i a) -
                (Fintype.card (Fin t) : ℝ) * (ε / (2 * Real.sqrt 2))}).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
          (((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure.mono
            (Set.subset_univ _)).trans_eq (by
              change (Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure Set.univ = 1
              rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe])))
          ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure.mono hsub_ev)
      exact hmono.trans (hhoeff.trans hexp_δ)
    · let sc : Fin t → Bool → ℝ := fun _ a => if a then 0 else 1
      have hsc_bnd : ∀ i a, a ∈ pD.support → sc i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ => by
        cases a <;> simp [sc]
      have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
        (fun _ : Fin t => pD) sc hsc_bnd hγ_nn
      have hprob_f : M₁.densityProb ρ false =
          1 / 2 + D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2) := by
        have hsum1 : ∑ o : Bool, M₁.densityProb ρ o = 1 := by
          rw [M₁.sum_densityProb ρ, hρ.trace_eq_one, Complex.one_re]
        rw [Fintype.sum_bool] at hsum1
        have ht2 := hprob_c2 D
        dsimp only [ρ] at hsum1 ⊢
        linarith
      have hmean : ∑ i : Fin t, ∑ a : Bool, (pD a).toReal * sc i a =
          (t : ℝ) * (1 / 2 + D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2)) := by
        simp only [Fintype.sum_bool, sc, ite_true, Bool.false_eq_true, ite_false, mul_one,
          mul_zero, zero_add, hpD_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hprob_f]
      have hsub_ev : {b : Fin t → Bool | ε < D.conceptDist (decode b) prop7Concept2} ⊆
          {b : Fin t → Bool | ∑ i : Fin t, sc i (b i) ≤
            (∑ i : Fin t, ∑ a : Bool, (pD a).toReal * sc i a) -
              (Fintype.card (Fin t) : ℝ) * (ε / (2 * Real.sqrt 2))} := by
        intro b hb
        simp only [Set.mem_ofPred_eq] at hb ⊢
        have hgt : (t : ℝ) / 2 < ∑ j : Fin t, if b j then (1 : ℝ) else 0 := by
          by_contra hnot
          have hdec : decode b = prop7Concept2 := by dsimp only [decode]; rw [ite_eq_right hnot]
          rw [hdec, D.conceptDist_self] at hb; linarith
        have hcomp : (∑ i : Fin t, sc i (b i)) + (∑ j : Fin t, if b j then (1 : ℝ) else 0) =
            (t : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ j : Fin t, sc j (b j) + (if b j then (1 : ℝ) else 0) = 1 := fun j => by
            cases b j <;> simp [sc]
          simp [h1]
        have hle_half : ∑ i : Fin t, sc i (b i) ≤ (t : ℝ) / 2 := by linarith
        rw [hmean, Fintype.card_fin]
        have hdiff : ε / (2 * Real.sqrt 2) ≤
            D.conceptDist prop7Concept1 prop7Concept2 / (2 * Real.sqrt 2) :=
          div_le_div_of_nonneg_right hdist_le.le (by positivity)
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      have hmono : ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure
            {b : Fin t → Bool | ε < D.conceptDist (decode b) prop7Concept2}).toReal ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure
            {b : Fin t → Bool | ∑ i : Fin t, sc i (b i) ≤
              (∑ i : Fin t, ∑ a : Bool, (pD a).toReal * sc i a) -
                (Fintype.card (Fin t) : ℝ) * (ε / (2 * Real.sqrt 2))}).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
          (((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure.mono
            (Set.subset_univ _)).trans_eq (by
              change (Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure Set.univ = 1
              rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe])))
          ((Cslib.Probability.PMF.pi fun _ : Fin t => pD).toOuterMeasure.mono hsub_ev)
      exact hmono.trans (hhoeff.trans hexp_δ)

/-- **Proposition 7 (`Proposition_7`, `main.tex:365-375`, Appendix D)**:
there exists a quantum PAC-learnable concept class `C` (`prop7Class` on `prop7Domain`) such that:
1. `Λ_C(α) ≤ α^2` for all `0 ≤ α < 1`, and
2. its sample complexity is lower bounded by `Ω(ln(1 / δ) / ε^2)` for `0 < ε ≤ 1 / 8`,
   `0 < δ ≤ 1 / 100`. -/
theorem proposition_quadratic_lambda :
    IsQuantumPACLearnable prop7Domain_norm prop7Class ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 → lambdaFunc prop7Class α ≤ ENNReal.ofReal (α ^ 2)) ∧
    (∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 100 →
      ENNReal.ofReal (1 / 36) * (ENNReal.ofReal (Real.log (1 / δ)) / ENNReal.ofReal (ε ^ 2)) ≤
        (quantumSampleComplexity prop7Domain_norm prop7Class ε δ : ℝ≥0∞)) := by
  refine ⟨prop7Class_isQuantumPACLearnable, fun α hα0 hα1 => prop7_lambda_le_sq hα0 hα1, ?_⟩
  intro ε δ hε0 hε_le hδ0 hδ_le
  have hlam_le : lambdaFunc prop7Class (3 * ε) ≤ ENNReal.ofReal ((3 * ε) ^ 2) :=
    prop7_lambda_le_sq (by linarith) (by linarith)
  have hlb := lambda_sample_complexity_lower_bound (hX := prop7Domain_norm) (C := prop7Class)
    (ε := ε) hδ0 (by linarith)
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hhalf : ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) ≤
      negLogENNReal (4 * δ * (1 - δ)) := by
    rw [negLogENNReal_pos h4pos]
    exact ENNReal.ofReal_le_ofReal (half_log_inv_le_negLog_four_delta hδ0 hδ_le)
  have h2lam : 2 * lambdaFunc prop7Class (3 * ε) ≤ ENNReal.ofReal (18 * ε ^ 2) := by
    calc
      2 * lambdaFunc prop7Class (3 * ε) ≤ 2 * ENNReal.ofReal ((3 * ε) ^ 2) :=
        mul_le_mul_right hlam_le 2
      _ = ENNReal.ofReal (18 * ε ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  calc
    ENNReal.ofReal (1 / 36) * (ENNReal.ofReal (Real.log (1 / δ)) / ENNReal.ofReal (ε ^ 2))
        = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) / ENNReal.ofReal (18 * ε ^ 2) := by
      rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε0), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 18 * ε ^ 2)]
      congr 1; ring
    _ ≤ negLogENNReal (4 * δ * (1 - δ)) / (2 * lambdaFunc prop7Class (3 * ε)) :=
      ENNReal.div_le_div hhalf h2lam
    _ ≤ (quantumSampleComplexity prop7Domain_norm prop7Class ε δ : ℝ≥0∞) := hlb

end Papers.arxiv_2607_07572
